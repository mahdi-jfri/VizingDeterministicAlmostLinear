module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Pairwise

/-!
# Abstract AVL trees

This file defines the abstract balanced binary search trees underlying the WordRAM library in
`VizingDet/DS/BST/`, together with their balance invariant, strict BST ordering, represented finite
map, and logarithmic height bound.

## Design choices

* **Choice of tree: iterative AVL tree with a path scratch array in the pool.**
  The final WordRAM program must have no recursion (`Program.IsNonRecursive`). A recursive AVL or
  red-black tree can reach height `≈ 1.44 log₂ s` or `2 log₂ s`, which exceeds the word size `w`
  when `s` is close to `2 ^ w`, so its recursion is not guarded for `derec_linear`. Rather than
  implementing a 2–3 tree (which has wider nodes, split/merge/borrow cases on 2- and 3-nodes, and
  requires a caller-supplied guard counter), we use an **iterative AVL tree**:
  - Every procedure (`find`, `insert`, `delete`, rotations, bottom-up rebalancing, pool operations)
    uses only loops and calls in a strict DAG, so the entire module is directly non-recursive
    without needing `derec_linear` at all.
  - Each node occupies **5 words**: `(key, val, left, right, height)`. No parent pointers are
    needed: `insert` and `delete` record the root-to-node path in a small scratch array of
    `stackCap` words owned by the pool (at most `2 * w` words suffice for every tree in memory;
    below `3 * w`).
  - Both `insert` and `delete` share a single bottom-up rebalancing procedure `rebalanceUp`, which
    determines left vs right child by comparing `mem[p + 2] == oldChild` using heap disjointness.

* **Representation of the finite map: `ℕ → Option ℕ` together with support size `s : ℕ`.**
  A tree `t` represents the function `t.toMap : ℕ → Option ℕ` defined by lookup in its in-order
  list `t.inorder`, and has key count `s = t.size`. For any valid BST `t`, `t.toMap` has finite
  support of cardinality `t.size` (`Tree.IsBST.support_card_eq_size`), and `t.size` is uniquely
  determined by `t.toMap` (`Tree.IsBST.size_eq_of_toMap_eq`). Using `ℕ → Option ℕ` avoids `Finmap`
  quotient boilerplate, integrates directly with `Function.update` in separation-logic proofs, and
  matches the per-prefix slices of `DictState := (ℕ × ℕ) → Option ℕ` used downstream.
-/

@[expose] public section

namespace VizingDet.BST

/-! ### Abstract binary trees -/

/-- A binary tree storing word keys, word values, and a cached height field at each node. -/
inductive Tree where
  | nil : Tree
  | node (key val : ℕ) (left right : Tree) (ht : ℕ) : Tree
  deriving DecidableEq

namespace Tree

/-- Number of nodes (keys) in the tree. -/
def size : Tree → ℕ
  | .nil => 0
  | .node _ _ l r _ => l.size + 1 + r.size

/-- Structural height of the tree (`0` for empty, `max l.height r.height + 1` for a node). -/
def height : Tree → ℕ
  | .nil => 0
  | .node _ _ l r _ => max l.height r.height + 1

/-- The height field stored at the root (`0` for empty). -/
def ht : Tree → ℕ
  | .nil => 0
  | .node _ _ _ _ h => h

/-- In-order traversal of `(key, val)` pairs. -/
def inorder : Tree → List (ℕ × ℕ)
  | .nil => []
  | .node k v l r _ => l.inorder ++ (k, v) :: r.inorder

/-- AVL structural balance invariant: every node caches its true structural height, and the heights
of its left and right subtrees differ by at most `1`. -/
def IsBalanced : Tree → Prop
  | .nil => True
  | .node _ _ l r h =>
      l.IsBalanced ∧ r.IsBalanced ∧
      h = max l.height r.height + 1 ∧
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1

/-- Strict binary search tree ordering: keys appear in strictly increasing order in `inorder`. -/
def IsBST (t : Tree) : Prop :=
  (t.inorder.map Prod.fst).Pairwise (· < ·)

/-- A valid AVL search tree: structurally balanced and strictly ordered. -/
def IsAVL (t : Tree) : Prop :=
  t.IsBalanced ∧ t.IsBST

@[simp] theorem size_nil : size .nil = 0 := rfl
@[simp] theorem size_node (k v : ℕ) (l r : Tree) (h : ℕ) :
    size (.node k v l r h) = l.size + 1 + r.size := rfl

@[simp] theorem height_nil : height .nil = 0 := rfl
@[simp] theorem height_node (k v : ℕ) (l r : Tree) (h : ℕ) :
    height (.node k v l r h) = max l.height r.height + 1 := rfl

@[simp] theorem ht_nil : ht .nil = 0 := rfl
@[simp] theorem ht_node (k v : ℕ) (l r : Tree) (h : ℕ) :
    ht (.node k v l r h) = h := rfl

@[simp] theorem inorder_nil : inorder .nil = [] := rfl
@[simp] theorem inorder_node (k v : ℕ) (l r : Tree) (h : ℕ) :
    inorder (.node k v l r h) = l.inorder ++ (k, v) :: r.inorder := rfl

@[simp] theorem isBalanced_nil : IsBalanced .nil := trivial
@[simp] theorem isBST_nil : IsBST .nil := List.Pairwise.nil
@[simp] theorem isAVL_nil : IsAVL .nil := ⟨trivial, List.Pairwise.nil⟩

theorem length_inorder (t : Tree) : t.inorder.length = t.size := by
  induction t with
  | nil => rfl
  | node k v l r h ihl ihr =>
    simp only [inorder, size, List.length_append, List.length_cons, ihl, ihr]
    omega

theorem height_eq_zero_iff (t : Tree) : t.height = 0 ↔ t = .nil := by
  cases t <;> simp [height]

theorem size_eq_zero_iff (t : Tree) : t.size = 0 ↔ t = .nil := by
  cases t with
  | nil => simp
  | node _ _ l r _ => simp [size]

theorem IsBalanced.ht_eq_height {t : Tree} (hb : t.IsBalanced) : t.ht = t.height := by
  cases t with
  | nil => rfl
  | node _ _ l r h => exact hb.2.2.1

/-! ### Height bound for balanced trees -/

/-- Every balanced tree of height `h` satisfies `2 ^ ((h + 1) / 2) ≤ size + 1`. -/
theorem IsBalanced.two_pow_le_size_succ {t : Tree} (hb : t.IsBalanced) :
    2 ^ ((t.height + 1) / 2) ≤ t.size + 1 := by
  induction t with
  | nil => simp [height, size]
  | node k v l r h ihl ihr =>
    obtain ⟨hbl, hbr, -, hlr, hrl⟩ := hb
    have hl := ihl hbl
    have hr := ihr hbr
    simp only [height, size]
    set m := max l.height r.height
    have hml : l.height ≤ m := le_max_left _ _
    have hmr : r.height ≤ m := le_max_right _ _
    rcases le_total l.height r.height with hle | hle
    · have hm : m = r.height := max_eq_right hle
      have hdiv_r : m / 2 ≤ (r.height + 1) / 2 := by omega
      have hdiv_l : m / 2 ≤ (l.height + 1) / 2 := by omega
      have h2r : 2 ^ (m / 2) ≤ r.size + 1 := le_trans (Nat.pow_le_pow_right (by omega) hdiv_r) hr
      have h2l : 2 ^ (m / 2) ≤ l.size + 1 := le_trans (Nat.pow_le_pow_right (by omega) hdiv_l) hl
      have hexp : (m + 1 + 1) / 2 = m / 2 + 1 := by omega
      rw [hexp, Nat.pow_succ]
      omega
    · have hm : m = l.height := max_eq_left hle
      have hdiv_l : m / 2 ≤ (l.height + 1) / 2 := by omega
      have hdiv_r : m / 2 ≤ (r.height + 1) / 2 := by omega
      have h2l : 2 ^ (m / 2) ≤ l.size + 1 := le_trans (Nat.pow_le_pow_right (by omega) hdiv_l) hl
      have h2r : 2 ^ (m / 2) ≤ r.size + 1 := le_trans (Nat.pow_le_pow_right (by omega) hdiv_r) hr
      have hexp : (m + 1 + 1) / 2 = m / 2 + 1 := by omega
      rw [hexp, Nat.pow_succ]
      omega

/-- **Height bound for AVL trees**: `t.height ≤ 2 * Nat.log 2 (t.size + 1)`. -/
theorem IsBalanced.height_le_two_log {t : Tree} (hb : t.IsBalanced) :
    t.height ≤ 2 * Nat.log 2 (t.size + 1) := by
  have h1 : (t.height + 1) / 2 ≤ Nat.log 2 (t.size + 1) :=
    Nat.le_log_of_pow_le (by omega) hb.two_pow_le_size_succ
  omega

/-- Auxiliary arithmetic bound: `2 * (w - 2) + 3 < 2 ^ w` for `w ≥ 3`. -/
private theorem two_mul_sub_add_lt_pow {w : ℕ} (hw : 5 < 2 ^ w) : 2 * (w - 2) + 3 < 2 ^ w := by
  have hw3 : 3 ≤ w := by
    by_contra h
    push Not at h
    have : 2 ^ w ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  induction w, hw3 using Nat.le_induction with
  | base => omega
  | succ k hk ih =>
    have hpow : 5 < 2 ^ k := by
      have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      omega
    have := ih hpow
    rw [Nat.pow_succ]
    omega

/-- Any balanced tree occupying `5 * t.size ≤ 2 ^ w` words (with `5 < 2 ^ w`) has height
strictly below `2 ^ w - 3`, so `t.height + 3 < 2 ^ w` and `t.height ≤ 2 * w`. -/
theorem IsBalanced.height_add_three_lt {w : ℕ} {t : Tree} (hb : t.IsBalanced)
    (hw : 5 < 2 ^ w) (hsz : 5 * t.size ≤ 2 ^ w) : t.height + 3 < 2 ^ w := by
  cases t with
  | nil => simp [height]; omega
  | node k v l r h =>
    have hpos : 1 ≤ (Tree.node k v l r h).size := by simp [size]; omega
    have hw1 : 1 ≤ w := by
      by_contra h0; push Not at h0
      have : w = 0 := by omega
      subst this; simp at hw
    have hstrict : (Tree.node k v l r h).size + 1 < 2 ^ (w - 1) := by
      have h2 : 2 * 2 ^ (w - 1) = 2 ^ w := by
        conv_rhs => rw [show w = (w - 1) + 1 by omega, Nat.pow_succ']
      omega
    have hlog : Nat.log 2 ((Tree.node k v l r h).size + 1) ≤ w - 2 := by
      have hlog' : Nat.log 2 ((Tree.node k v l r h).size + 1) < w - 1 :=
        Nat.log_lt_of_lt_pow (by omega) hstrict
      omega
    have hht := hb.height_le_two_log
    have h2w := two_mul_sub_add_lt_pow hw
    omega

/-! ### Finite map semantics via `inorder` -/

/-- Association-list lookup yielding a partial map `ℕ → Option ℕ`. -/
def listMap : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | (k', v) :: rest, k => if k = k' then some v else listMap rest k

@[simp] theorem listMap_nil (k : ℕ) : listMap [] k = none := rfl

@[simp] theorem listMap_cons (k' v : ℕ) (rest : List (ℕ × ℕ)) (k : ℕ) :
    listMap ((k', v) :: rest) k = if k = k' then some v else listMap rest k := rfl

theorem listMap_append (xs ys : List (ℕ × ℕ)) (k : ℕ) :
    listMap (xs ++ ys) k = match listMap xs k with | some v => some v | none => listMap ys k := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', v⟩
    simp only [List.cons_append, listMap_cons]
    split_ifs <;> simp [ih]

theorem listMap_eq_none_iff (xs : List (ℕ × ℕ)) (k : ℕ) :
    listMap xs k = none ↔ k ∉ xs.map Prod.fst := by
  induction xs with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k', v⟩
    simp only [listMap_cons, List.map_cons, List.mem_cons]
    split_ifs with h
    · subst h; simp
    · simp [ih, h]

theorem listMap_isSome_iff (xs : List (ℕ × ℕ)) (k : ℕ) :
    (listMap xs k).isSome ↔ k ∈ xs.map Prod.fst := by
  rw [Option.isSome_iff_ne_none, ne_eq, listMap_eq_none_iff, not_not]

theorem listMap_of_not_mem {xs : List (ℕ × ℕ)} {k : ℕ} (h : k ∉ xs.map Prod.fst) :
    listMap xs k = none :=
  (listMap_eq_none_iff xs k).mpr h

theorem listMap_append_of_lt {xs ys : List (ℕ × ℕ)} {k : ℕ}
    (hxs : ∀ p ∈ xs, p.1 < k) : listMap (xs ++ ys) k = listMap ys k := by
  rw [listMap_append, listMap_of_not_mem]
  intro hmem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
  exact Nat.lt_irrefl _ (hxs p hp)

theorem listMap_append_of_gt {xs ys : List (ℕ × ℕ)} {k : ℕ}
    (hys : ∀ p ∈ ys, k < p.1) : listMap (xs ++ ys) k = listMap xs k := by
  rw [listMap_append]
  cases hx : listMap xs k with
  | some v => rfl
  | none =>
    dsimp only
    apply listMap_of_not_mem
    intro hmem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hmem
    exact Nat.lt_irrefl _ (hys p hp)

/-- The finite partial map represented by a tree. -/
def toMap (t : Tree) : ℕ → Option ℕ := listMap t.inorder

@[simp] theorem toMap_nil : toMap .nil = fun _ => none := rfl

theorem toMap_eq_of_inorder_eq {t₁ t₂ : Tree} (h : t₁.inorder = t₂.inorder) :
    t₁.toMap = t₂.toMap :=
  congrArg listMap h

theorem size_eq_of_inorder_eq {t₁ t₂ : Tree} (h : t₁.inorder = t₂.inorder) :
    t₁.size = t₂.size := by
  rw [← length_inorder, ← length_inorder, h]

theorem isBST_iff_of_inorder_eq {t₁ t₂ : Tree} (h : t₁.inorder = t₂.inorder) :
    t₁.IsBST ↔ t₂.IsBST := by
  simp only [IsBST, h]

/-! ### Strict BST ordering helpers -/

theorem pairwise_lt_append_cons {xs ys : List ℕ} {k : ℕ} :
    (xs ++ k :: ys).Pairwise (· < ·) ↔
      xs.Pairwise (· < ·) ∧ ys.Pairwise (· < ·) ∧ (∀ a ∈ xs, a < k) ∧ (∀ b ∈ ys, k < b) := by
  rw [List.pairwise_append, List.pairwise_cons]
  constructor
  · rintro ⟨hxs, ⟨hk, hys⟩, hxy⟩
    exact ⟨hxs, hys, fun a ha => hxy a ha k List.mem_cons_self, hk⟩
  · rintro ⟨hxs, hys, hlt, hgt⟩
    refine ⟨hxs, ⟨hgt, hys⟩, fun a ha b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hlt a ha
    · exact Nat.lt_trans (hlt a ha) (hgt b hb')

theorem isBST_node_iff {k v : ℕ} {l r : Tree} {h : ℕ} :
    (Tree.node k v l r h).IsBST ↔
      l.IsBST ∧ r.IsBST ∧
      (∀ p ∈ l.inorder, p.1 < k) ∧ (∀ p ∈ r.inorder, k < p.1) := by
  simp only [IsBST, inorder_node, List.map_append, List.map_cons, pairwise_lt_append_cons]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

theorem IsBST.toMap_node_eq {k v : ℕ} {l r : Tree} {h : ℕ}
    (hbst : (Tree.node k v l r h).IsBST) : (Tree.node k v l r h).toMap k = some v := by
  obtain ⟨-, -, hlt, -⟩ := isBST_node_iff.mp hbst
  simp only [toMap, inorder_node]
  rw [listMap_append_of_lt hlt, listMap_cons]
  simp

theorem IsBST.toMap_node_lt {ck cv k : ℕ} {l r : Tree} {h : ℕ}
    (hbst : (Tree.node ck cv l r h).IsBST) (hk : k < ck) :
    (Tree.node ck cv l r h).toMap k = l.toMap k := by
  obtain ⟨-, -, -, hgt⟩ := isBST_node_iff.mp hbst
  simp only [toMap, inorder_node]
  apply listMap_append_of_gt
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp'
  · exact hk
  · exact Nat.lt_trans hk (hgt p hp')

theorem IsBST.toMap_node_gt {ck cv k : ℕ} {l r : Tree} {h : ℕ}
    (hbst : (Tree.node ck cv l r h).IsBST) (hk : ck < k) :
    (Tree.node ck cv l r h).toMap k = r.toMap k := by
  obtain ⟨-, -, hlt, -⟩ := isBST_node_iff.mp hbst
  simp only [toMap, inorder_node]
  rw [listMap_append_of_lt (fun p hp => Nat.lt_trans (hlt p hp) hk), listMap_cons]
  simp [Nat.ne_of_gt hk]

/-! ### Support finiteness and uniqueness of `size` -/

theorem nodup_keys_of_pairwise {xs : List (ℕ × ℕ)} (hp : (xs.map Prod.fst).Pairwise (· < ·)) :
    (xs.map Prod.fst).Nodup :=
  hp.imp fun h => Nat.ne_of_lt h

/-- For a BST `t`, the keys with `(t.toMap k).isSome` are exactly `(t.inorder.map Prod.fst).toFinset`,
and their cardinality equals `t.size`. -/
theorem IsBST.support_card_eq_size {t : Tree} (hbst : t.IsBST) :
    (t.inorder.map Prod.fst).toFinset.card = t.size ∧
      ∀ k, k ∈ (t.inorder.map Prod.fst).toFinset ↔ (t.toMap k).isSome := by
  refine ⟨?_, fun k => ?_⟩
  · rw [List.toFinset_card_of_nodup (nodup_keys_of_pairwise hbst), List.length_map, length_inorder]
  · rw [List.mem_toFinset, toMap, listMap_isSome_iff]

/-- Any two BSTs representing the same map have the same size. -/
theorem IsBST.size_eq_of_toMap_eq {t₁ t₂ : Tree} (h₁ : t₁.IsBST) (h₂ : t₂.IsBST)
    (hm : t₁.toMap = t₂.toMap) : t₁.size = t₂.size := by
  obtain ⟨hc₁, hm₁⟩ := h₁.support_card_eq_size
  obtain ⟨hc₂, hm₂⟩ := h₂.support_card_eq_size
  rw [← hc₁, ← hc₂]
  congr 1
  ext k
  rw [hm₁, hm₂, hm]

/-! ### List-level map update lemmas for `insert` and `delete` -/

/-- Replacing the value of an existing key `k` in a strictly sorted association list updates
`listMap` at `k` to `some v` and preserves strict sortedness. -/
theorem listMap_update_existing {xs ys : List (ℕ × ℕ)} {k vOld v : ℕ}
    (hp : ((xs ++ (k, vOld) :: ys).map Prod.fst).Pairwise (· < ·)) :
    ((xs ++ (k, v) :: ys).map Prod.fst).Pairwise (· < ·) ∧
      listMap (xs ++ (k, v) :: ys) = Function.update (listMap (xs ++ (k, vOld) :: ys)) k (some v) := by
  simp only [List.map_append, List.map_cons, pairwise_lt_append_cons] at hp ⊢
  obtain ⟨hxs, hys, hlt, hgt⟩ := hp
  refine ⟨⟨hxs, hys, hlt, hgt⟩, funext fun q => ?_⟩
  have hlt' : ∀ p ∈ xs, p.1 < k := fun p hp => hlt p.1 (List.mem_map_of_mem hp)
  have hgt' : ∀ p ∈ ys, k < p.1 := fun p hp => hgt p.1 (List.mem_map_of_mem hp)
  by_cases hqk : q = k
  · subst hqk
    rw [Function.update_self, listMap_append_of_lt hlt', listMap_cons]
    simp
  · rw [Function.update_of_ne hqk]
    rcases Nat.lt_or_gt_of_ne hqk with hltq | hgtq
    · rw [listMap_append_of_gt, listMap_append_of_gt]
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
        · exact hltq
        · exact Nat.lt_trans hltq (hgt' p hp')
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
        · exact hltq
        · exact Nat.lt_trans hltq (hgt' p hp')
    · rw [listMap_append_of_lt (fun p hp => Nat.lt_trans (hlt' p hp) hgtq),
        listMap_append_of_lt (fun p hp => Nat.lt_trans (hlt' p hp) hgtq),
        listMap_cons, listMap_cons]
      simp [hqk]

/-- Inserting a fresh key `(k, v)` between `xs` (all keys `< k`) and `ys` (all keys `> k`)
preserves strict sortedness and updates `listMap` at `k` to `some v`. -/
theorem listMap_insert_fresh {xs ys : List (ℕ × ℕ)} {k v : ℕ}
    (hp : ((xs ++ ys).map Prod.fst).Pairwise (· < ·))
    (hlt : ∀ p ∈ xs, p.1 < k) (hgt : ∀ p ∈ ys, k < p.1) :
    ((xs ++ (k, v) :: ys).map Prod.fst).Pairwise (· < ·) ∧
      listMap (xs ++ ys) k = none ∧
      listMap (xs ++ (k, v) :: ys) = Function.update (listMap (xs ++ ys)) k (some v) := by
  simp only [List.map_append, List.pairwise_append] at hp
  obtain ⟨hxs, hys, -⟩ := hp
  have hlt1 : ∀ a ∈ xs.map Prod.fst, a < k := by
    intro a ha; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha; exact hlt p hp
  have hgt1 : ∀ b ∈ ys.map Prod.fst, k < b := by
    intro b hb; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb; exact hgt p hp
  refine ⟨?_, ?_, funext fun q => ?_⟩
  · simp only [List.map_append, List.map_cons, pairwise_lt_append_cons]
    exact ⟨hxs, hys, hlt1, hgt1⟩
  · rw [listMap_append_of_lt hlt]
    exact listMap_of_not_mem fun h => Nat.lt_irrefl k (hgt1 k h)
  · by_cases hqk : q = k
    · subst hqk
      rw [Function.update_self, listMap_append_of_lt hlt, listMap_cons]
      simp
    · rw [Function.update_of_ne hqk]
      rcases Nat.lt_or_gt_of_ne hqk with hltq | hgtq
      · rw [listMap_append_of_gt, listMap_append_of_gt]
        · intro p hp; exact Nat.lt_trans hltq (hgt p hp)
        · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
          · exact hltq
          · exact Nat.lt_trans hltq (hgt p hp')
      · rw [listMap_append_of_lt (fun p hp => Nat.lt_trans (hlt p hp) hgtq),
          listMap_append_of_lt (fun p hp => Nat.lt_trans (hlt p hp) hgtq), listMap_cons]
        simp [hqk]

/-- Removing `(k, v)` from a strictly sorted association list `xs ++ (k, v) :: ys` preserves
strict sortedness and updates `listMap` at `k` to `none`. -/
theorem listMap_delete_existing {xs ys : List (ℕ × ℕ)} {k v : ℕ}
    (hp : ((xs ++ (k, v) :: ys).map Prod.fst).Pairwise (· < ·)) :
    ((xs ++ ys).map Prod.fst).Pairwise (· < ·) ∧
      listMap (xs ++ (k, v) :: ys) k = some v ∧
      listMap (xs ++ ys) = Function.update (listMap (xs ++ (k, v) :: ys)) k none := by
  simp only [List.map_append, List.map_cons, pairwise_lt_append_cons] at hp
  obtain ⟨hxs, hys, hlt, hgt⟩ := hp
  have hlt' : ∀ p ∈ xs, p.1 < k := fun p hp => hlt p.1 (List.mem_map_of_mem hp)
  have hgt' : ∀ p ∈ ys, k < p.1 := fun p hp => hgt p.1 (List.mem_map_of_mem hp)
  refine ⟨?_, ?_, funext fun q => ?_⟩
  · simp only [List.map_append, List.pairwise_append]
    exact ⟨hxs, hys, fun a ha b hb => Nat.lt_trans (hlt a ha) (hgt b hb)⟩
  · rw [listMap_append_of_lt hlt', listMap_cons]; simp
  · by_cases hqk : q = k
    · subst hqk
      rw [Function.update_self, listMap_append_of_lt hlt']
      exact listMap_of_not_mem fun h => Nat.lt_irrefl q (hgt q h)
    · rw [Function.update_of_ne hqk]
      rcases Nat.lt_or_gt_of_ne hqk with hltq | hgtq
      · rw [listMap_append_of_gt, listMap_append_of_gt]
        · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
          · exact hltq
          · exact Nat.lt_trans hltq (hgt' p hp')
        · intro p hp; exact Nat.lt_trans hltq (hgt' p hp)
      · rw [listMap_append_of_lt (fun p hp => Nat.lt_trans (hlt' p hp) hgtq),
          listMap_append_of_lt (fun p hp => Nat.lt_trans (hlt' p hp) hgtq), listMap_cons]
        simp [hqk]

end Tree

end VizingDet.BST
