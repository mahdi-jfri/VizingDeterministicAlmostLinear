module

public import VizingDet.DS.BST.Balance
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.Layouts

/-!
# Separation-logic memory representations for AVL trees and the node pool

This file defines the separation-logic assertions connecting abstract AVL trees (`Tree`) and
zippers (`List Frame`) to the WordRAM heap:

* **Node layout (5 words per node at nonzero address `a`)**:
  - `a + 0`: `key`
  - `a + 1`: `val`
  - `a + 2`: `left` (`0` for empty)
  - `a + 3`: `right` (`0` for empty)
  - `a + 4`: `height` (`≥ 1` for a node)
* `treeRep r t`: recursive ownership of every 5-word node of `t`, rooted at `r` (`r = 0` iff
  `t = .nil`).
* `treeAssn r m s`: public tree assertion — `r` is the root of a valid AVL tree representing
  `m : ℕ → Option ℕ` with `s` keys. Distinct trees combined with `*` automatically own disjoint
  sets of nodes. `treeAssn 0 (fun _ => none) 0 = 1`, so a zeroed array of roots represents a table
  of empty trees at zero initialization cost.
* **Pool layout (`3 + stackCap + 5 * cap` words at base `p`)**:
  - `p + 0`: `freeHead` (head of the singly-linked free list of released 5-word nodes, or `0`)
  - `p + 1`: `bump` (address of the next never-allocated 5-word slot; starts at `p + 2 + stackCap`)
  - `p + 2 .. p + 2 + stackCap - 1`: scratch array of `stackCap` words for the ancestor path
  - `p + 2 + stackCap .. p + 2 + stackCap + 5 * cap - 1`: `cap` node slots of 5 words each
  - `p + 2 + stackCap + 5 * cap`: 1 sentinel word, ensuring `bump + 5 * bumpLeft < 2 ^ w` via
    `WordFact.block` without parameterizing `poolAssn` on the word size `w`.
* `poolCore p avail`: pool header + free list + unused bump region (`avail` available slots).
* `poolAssn p avail stackCap := poolCore p avail * Assn.block (p + 2) stackCap`: full pool.
* `ctxRep root cur ctx`: zipper assertion owning the ancestor path from `root` to `cur` and all
  sibling subtrees, with `ctxRep_plug`, `ctxRep_append`, and heap-disjointness lemmas
  `pointsTo_star_ctxRep_ne` / `frameRep_star_ctxRep_ne`.
* `PathMatches pathBuf ctx`: relates the scratch array contents to the addresses of `ctx`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace VizingDet.BST

/-! ### Tree representation in memory -/

/-- Recursive separation-logic representation of an abstract `Tree` rooted at address `r`. -/
def treeRep : ℕ → Tree → Assn
  | r, .nil => ⌜r = 0⌝
  | r, .node k v l rt h =>
      ⨆ (lp : ℕ) (rp : ℕ), ⌜r ≠ 0⌝ *
        (r ↦ k) * (r + 1 ↦ v) * (r + 2 ↦ lp) * (r + 3 ↦ rp) * (r + 4 ↦ h) *
        treeRep lp l * treeRep rp rt

@[simp] theorem treeRep_nil (r : ℕ) : treeRep r .nil = ⌜r = 0⌝ := rfl

theorem treeRep_node (r k v : ℕ) (l rt : Tree) (h : ℕ) :
    treeRep r (.node k v l rt h) =
      ⨆ (lp : ℕ) (rp : ℕ), ⌜r ≠ 0⌝ *
        (r ↦ k) * (r + 1 ↦ v) * (r + 2 ↦ lp) * (r + 3 ↦ rp) * (r + 4 ↦ h) *
        treeRep lp l * treeRep rp rt := rfl

theorem noDebt_treeRep : ∀ (r : ℕ) (t : Tree), Assn.NoDebt (treeRep r t)
  | _, .nil => Assn.noDebt_pure _
  | _, .node _ _ l rt _ =>
      Assn.noDebt_iSup fun lp => Assn.noDebt_iSup fun rp =>
        (((((((Assn.noDebt_pure _).mul (Assn.noDebt_pointsTo _ _)).mul
          (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
          (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
          (noDebt_treeRep lp l)).mul (noDebt_treeRep rp rt)

instance Affine.treeRep {r : ℕ} {t : Tree} : Affine (treeRep r t) := ⟨noDebt_treeRep r t⟩

/-- A `treeRep` at `0` must be `.nil`. -/
theorem treeRep_zero_le {t : Tree} : treeRep 0 t ≤ ⌜t = .nil⌝ := by
  cases t with
  | nil => intro h c hx; simp [treeRep] at hx ⊢; exact hx
  | node k v l rt ht =>
    intro h c hx
    rw [treeRep_node] at hx
    simp only [Assn.iSup_apply] at hx
    obtain ⟨lp, rp, hx⟩ := hx
    obtain ⟨h1, -, c1, -, -, -, -, hx, -⟩ := hx
    obtain ⟨h2, -, c2, -, -, -, -, hx, -⟩ := hx
    obtain ⟨h3, -, c3, -, -, -, -, hx, -⟩ := hx
    obtain ⟨h4, -, c4, -, -, -, -, hx, -⟩ := hx
    obtain ⟨h5, -, c5, -, -, -, -, hx, -⟩ := hx
    obtain ⟨h6, -, c6, -, -, -, -, hx, -⟩ := hx
    obtain ⟨h7, -, c7, -, -, -, -, hx, -⟩ := hx
    exact absurd rfl hx.1

/-- `treeRep r .nil` contradicts `r ≠ 0`. -/
theorem treeRep_nil_contra {r : ℕ} (hr : r ≠ 0) : treeRep r .nil ≤ ⌜False⌝ := by
  intro h c hx
  simp [treeRep] at hx
  exact absurd hx.1 hr

/-- A `treeRep` at a nonzero address `r` has height at least `1`. -/
theorem treeRep_ne_zero_height_pos {r : ℕ} {t : Tree} (hr : r ≠ 0) :
    treeRep r t ≤ ⌜1 ≤ t.height⌝ * treeRep r t := by
  cases t with
  | nil =>
    intro h c hx
    simp [treeRep] at hx
    exact absurd hx.1 hr
  | node _ _ _ _ _ =>
    rw [Assn.pure_of_holds (by simp [Tree.height]), one_mul]

/-- Close a root node and its two child subtrees back into `treeRep`. -/
theorem treeRep_node_intro {r k v lp rp h : ℕ} {l rt : Tree} (hr : r ≠ 0) :
    (r ↦ k) * (r + 1 ↦ v) * (r + 2 ↦ lp) * (r + 3 ↦ rp) * (r + 4 ↦ h) *
      treeRep lp l * treeRep rp rt ≤ treeRep r (.node k v l rt h) := by
  rw [treeRep_node]
  refine Assn.le_iSup_of lp (Assn.le_iSup_of rp ?_)
  rw [Assn.pure_of_holds hr, one_mul]

/-- A `treeRep` owns a finite set of `5 * t.size` distinct word addresses and has `r < 2 ^ w`. -/
private theorem treeRep_dom_card {w : ℕ} :
    ∀ {r : ℕ} {t : Tree} {hp : Heap} {c : ℤ},
      treeRep r t hp c → hp.AddrOk w →
      r < 2 ^ w ∧
      ∃ S : Finset ℕ, S.card = 5 * t.size ∧ ∀ a ∈ S, a < 2 ^ w ∧ hp a ≠ none := by
  intro r t
  induction t generalizing r with
  | nil =>
    intro hp c hx _
    obtain ⟨rfl, rfl, -⟩ := hx
    exact ⟨Nat.two_pow_pos w, ∅, by simp, fun _ h => by cases h⟩
  | node k v l rt ht ihl ihr =>
    intro hp c hx hok
    rw [treeRep_node] at hx
    simp only [Assn.iSup_apply] at hx
    obtain ⟨lp, rp, hx⟩ := hx
    obtain ⟨h1, hr_h, _, _, hd_r, rfl, -, hx, hrt⟩ := hx
    obtain ⟨h2, hl_h, _, _, hd_l, rfl, -, hx, hlt⟩ := hx
    obtain ⟨h3, h4_h, _, _, hd_4, rfl, -, hx, h4⟩ := hx
    obtain ⟨h4, h3_h, _, _, hd_3, rfl, -, hx, h3⟩ := hx
    obtain ⟨h5, h2_h, _, _, hd_2, rfl, -, hx, h2⟩ := hx
    obtain ⟨h6, h1_h, _, _, hd_1, rfl, -, hx, h1'⟩ := hx
    obtain ⟨h7, h0_h, _, _, hd_0, rfl, -, hne, h0⟩ := hx
    obtain ⟨rfl, -⟩ := h0
    obtain ⟨rfl, -⟩ := h1'
    obtain ⟨rfl, -⟩ := h2
    obtain ⟨rfl, -⟩ := h3
    obtain ⟨rfl, -⟩ := h4
    obtain ⟨-, rfl, -⟩ := hne
    have hok_r := (Heap.addrOk_union.mp hok).2
    have hok1 := (Heap.addrOk_union.mp hok).1
    have hok_l := (Heap.addrOk_union.mp hok1).2
    have hok2 := (Heap.addrOk_union.mp hok1).1
    have hok_4 := (Heap.addrOk_union.mp hok2).2
    have hok3 := (Heap.addrOk_union.mp hok2).1
    have hok_3 := (Heap.addrOk_union.mp hok3).2
    have hok4 := (Heap.addrOk_union.mp hok3).1
    have hok_2 := (Heap.addrOk_union.mp hok4).2
    have hok5 := (Heap.addrOk_union.mp hok4).1
    have hok_1 := (Heap.addrOk_union.mp hok5).2
    have hok6 := (Heap.addrOk_union.mp hok5).1
    have hok_0 := (Heap.addrOk_union.mp hok6).2
    have hr0 : r < 2 ^ w := hok_0 r k (Heap.single_apply_self r k)
    have hr1 : r + 1 < 2 ^ w := hok_1 (r + 1) v (Heap.single_apply_self _ _)
    have hr2 : r + 2 < 2 ^ w := hok_2 (r + 2) lp (Heap.single_apply_self _ _)
    have hr3 : r + 3 < 2 ^ w := hok_3 (r + 3) rp (Heap.single_apply_self _ _)
    have hr4 : r + 4 < 2 ^ w := hok_4 (r + 4) ht (Heap.single_apply_self _ _)
    obtain ⟨-, Sl, hSl_card, hSl⟩ := ihl hlt hok_l
    obtain ⟨-, Sr, hSr_card, hSr⟩ := ihr hrt hok_r
    set S0 : Finset ℕ := {r, r + 1, r + 2, r + 3, r + 4}
    have hS0_card : S0.card = 5 := by
      simp only [S0]
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
    have hS0_mem : ∀ a ∈ S0, a < 2 ^ w ∧
        ((((Heap.empty.union (Heap.single r k)).union (Heap.single (r + 1) v)).union
          (Heap.single (r + 2) lp)).union (Heap.single (r + 3) rp)).union (Heap.single (r + 4) ht) a ≠ none := by
      intro a ha
      simp only [S0, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · refine ⟨hr0, ?_⟩
        simp [Heap.union, Heap.empty, Heap.single]
      · refine ⟨hr1, ?_⟩
        simp [Heap.union, Heap.empty, Heap.single]
      · refine ⟨hr2, ?_⟩
        simp [Heap.union, Heap.empty, Heap.single]
      · refine ⟨hr3, ?_⟩
        simp [Heap.union, Heap.empty, Heap.single]
      · refine ⟨hr4, ?_⟩
        simp [Heap.union, Heap.empty, Heap.single]
    have hdisj_0l : Disjoint S0 Sl := by
      rw [Finset.disjoint_left]
      intro a ha0 hal
      have h0ne := (hS0_mem a ha0).2
      have hlne := (hSl a hal).2
      rcases hd_l a with h | h
      · exact h0ne h
      · exact hlne h
    have hdisj_0l_r : Disjoint (S0 ∪ Sl) Sr := by
      rw [Finset.disjoint_left]
      intro a ha har
      have hrne := (hSr a har).2
      rcases hd_r a with h | h
      · rcases Finset.mem_union.mp ha with ha0 | hal
        · have h0ne := (hS0_mem a ha0).2
          have := (Heap.union_eq_none.mp h).1
          exact h0ne this
        · have hlne := (hSl a hal).2
          have := (Heap.union_eq_none.mp h).2
          exact hlne this
      · exact hrne h
    refine ⟨hr0, S0 ∪ Sl ∪ Sr, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj_0l_r, Finset.card_union_of_disjoint hdisj_0l,
        hS0_card, hSl_card, hSr_card, Tree.size_node]
      omega
    · intro a ha
      rcases Finset.mem_union.mp ha with ha0l | har
      · rcases Finset.mem_union.mp ha0l with ha0 | hal
        · refine ⟨(hS0_mem a ha0).1, fun hnone => (hS0_mem a ha0).2 ?_⟩
          exact (Heap.union_eq_none.mp (Heap.union_eq_none.mp hnone).1).1
        · refine ⟨(hSl a hal).1, fun hnone => (hSl a hal).2 ?_⟩
          exact (Heap.union_eq_none.mp (Heap.union_eq_none.mp hnone).1).2
      · refine ⟨(hSr a har).1, fun hnone => (hSr a har).2 ?_⟩
        exact (Heap.union_eq_none.mp hnone).2

/-- Helper for `treeRep_dom_card`: `r < 2 ^ w` and `5 * t.size ≤ 2 ^ w`. -/
theorem treeRep_size_bound {w r : ℕ} {t : Tree} {hp : Heap} {c : ℤ}
    (hx : treeRep r t hp c) (hok : hp.AddrOk w) :
    r < 2 ^ w ∧ 5 * t.size ≤ 2 ^ w := by
  obtain ⟨hr, S, hcard, hS⟩ := treeRep_dom_card hx hok
  refine ⟨hr, ?_⟩
  have hsub : S ⊆ Finset.range (2 ^ w) := fun a ha => Finset.mem_range.mpr (hS a ha).1
  have := Finset.card_le_card hsub
  rw [hcard, Finset.card_range] at this
  exact this

/-- Word facts of `treeRep r t`: root address is a word, `5 * t.size ≤ 2 ^ w`, and the stored
root height is a word. -/
theorem WordFact.treeRep {w : ℕ} (r : ℕ) (t : Tree) :
    WordFact w (treeRep r t) (r < 2 ^ w ∧ 5 * t.size ≤ 2 ^ w ∧ t.ht < 2 ^ w) := by
  intro hp c hx hok mem hin hmem
  obtain ⟨hr, hsz⟩ := treeRep_size_bound hx hok
  refine ⟨hr, hsz, ?_⟩
  cases t with
  | nil => exact Nat.two_pow_pos w
  | node k v l rt ht =>
    rw [treeRep_node] at hx
    simp only [Assn.iSup_apply] at hx
    obtain ⟨lp, rp, hx⟩ := hx
    obtain ⟨h1, hr_h, _, _, hd_r, rfl, -, hx, -⟩ := hx
    obtain ⟨h2, hl_h, _, _, hd_l, rfl, -, hx, -⟩ := hx
    obtain ⟨h3, h4_h, _, _, hd_4, rfl, -, -, h4⟩ := hx
    obtain ⟨rfl, -⟩ := h4
    have h4in : (Heap.single (r + 4) ht).In mem :=
      ((Heap.in_union hd_4).mp ((Heap.in_union hd_l).mp ((Heap.in_union hd_r).mp hin).1).1).2
    have hval := Heap.in_single.mp h4in
    rw [← hval]
    exact hmem (r + 4)

instance AtomWords.treeRep {w r : ℕ} {t : Tree} :
    AtomWords w (treeRep r t) (r < 2 ^ w ∧ 5 * t.size ≤ 2 ^ w ∧ t.ht < 2 ^ w) :=
  ⟨WordFact.treeRep r t⟩

/-! ### Public tree assertion `treeAssn` -/

/-- A balanced binary search tree rooted at `r` representing the finite map `m : ℕ → Option ℕ`
with `s` keys. Bundled under a single `⨆` binder over `Tree`. -/
def treeAssn (r : ℕ) (m : ℕ → Option ℕ) (s : ℕ) : Assn :=
  ⨆ (t : Tree), ⌜t.IsAVL ∧ t.toMap = m ∧ t.size = s⌝ * treeRep r t

theorem treeAssn_eq (r : ℕ) (m : ℕ → Option ℕ) (s : ℕ) :
    treeAssn r m s = ⨆ (t : Tree), ⌜t.IsAVL ∧ t.toMap = m ∧ t.size = s⌝ * treeRep r t := rfl

theorem noDebt_treeAssn (r : ℕ) (m : ℕ → Option ℕ) (s : ℕ) : Assn.NoDebt (treeAssn r m s) :=
  Assn.noDebt_iSup fun t => (Assn.noDebt_pure _).mul (noDebt_treeRep r t)

instance Affine.treeAssn {r : ℕ} {m : ℕ → Option ℕ} {s : ℕ} : Affine (treeAssn r m s) :=
  ⟨noDebt_treeAssn r m s⟩

theorem WordFact.treeAssn {w : ℕ} (r : ℕ) (m : ℕ → Option ℕ) (s : ℕ) :
    WordFact w (treeAssn r m s) (r < 2 ^ w ∧ 5 * s ≤ 2 ^ w) :=
  WordFact.iSup fun t =>
    ((WordFact.pure _).mul (WordFact.treeRep r t)).mono fun ⟨⟨_, _, hs⟩, hr, hsz, _⟩ =>
      ⟨hr, hs ▸ hsz⟩

instance AtomWords.treeAssn {w r : ℕ} {m : ℕ → Option ℕ} {s : ℕ} :
    AtomWords w (treeAssn r m s) (r < 2 ^ w ∧ 5 * s ≤ 2 ^ w) :=
  ⟨WordFact.treeAssn r m s⟩

/-- Introduce `treeAssn` from a valid AVL `treeRep`. -/
theorem treeAssn_intro {r : ℕ} {t : Tree} {m : ℕ → Option ℕ} {s : ℕ}
    (havl : t.IsAVL) (hm : t.toMap = m) (hs : t.size = s) :
    treeRep r t ≤ treeAssn r m s :=
  Assn.le_iSup_of t (Assn.le_pure_mul ⟨havl, hm, hs⟩ le_rfl)

/-- A tree rooted at `0` is empty (`m = fun _ => none` and `s = 0`). -/
theorem treeAssn_zero (m : ℕ → Option ℕ) (s : ℕ) :
    treeAssn 0 m s = ⌜m = (fun _ => none) ∧ s = 0⌝ := by
  refine le_antisymm ?_ ?_
  · refine Assn.iSup_le_iff'.mpr fun t => ?_
    rw [Assn.pure_mul_le]
    rintro ⟨-, hm, hs⟩
    refine le_trans treeRep_zero_le ?_
    intro h c hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact ⟨⟨hm.symm, hs.symm⟩, rfl, rfl⟩
  · intro h c hx
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hx
    exact treeAssn_intro Tree.isAVL_nil rfl rfl Heap.empty 0 ⟨rfl, rfl, rfl⟩

/-- An empty tree at root `0` owns no cells (`1 = emp`), so a zeroed table of roots represents a
table of empty trees with no initialization. -/
@[simp] theorem treeAssn_empty : treeAssn 0 (fun _ => none) 0 = 1 := by
  rw [treeAssn_zero]
  exact Assn.pure_of_holds ⟨rfl, rfl⟩

/-! ### Free list and node pool -/

/-- A singly-linked free list of `n` released 5-word nodes starting at `head`. Each node stores its
`next` pointer in word `0` and owns 4 arbitrary remaining words. -/
def freeList : ℕ → ℕ → Assn
  | head, 0 => ⌜head = 0⌝
  | head, n + 1 =>
      ⨆ (nxt : ℕ), ⌜head ≠ 0⌝ * (head ↦ nxt) * Assn.block (head + 1) 4 * freeList nxt n

@[simp] theorem freeList_zero (head : ℕ) : freeList head 0 = ⌜head = 0⌝ := rfl

theorem noDebt_freeList : ∀ (head n : ℕ), Assn.NoDebt (freeList head n)
  | _, 0 => Assn.noDebt_pure _
  | _, n + 1 =>
      Assn.noDebt_iSup fun nxt =>
        (((Assn.noDebt_pure _).mul (Assn.noDebt_pointsTo _ _)).mul
          (Assn.noDebt_block _ _)).mul (noDebt_freeList nxt n)

instance Affine.freeList {head n : ℕ} : Affine (freeList head n) := ⟨noDebt_freeList head n⟩

/-- A free list headed by `0` has length `0`. -/
theorem freeList_head_zero {n : ℕ} : freeList 0 n ≤ ⌜n = 0⌝ := by
  cases n with
  | zero => intro h c hx; simp [freeList] at hx ⊢; exact hx
  | succ m =>
    intro h c hx
    simp only [freeList, Assn.iSup_apply] at hx
    obtain ⟨nxt, hx⟩ := hx
    obtain ⟨h1, -, _, _, -, -, -, hx, -⟩ := hx
    obtain ⟨h2, -, _, _, -, -, -, hx, -⟩ := hx
    obtain ⟨h3, -, _, _, -, -, -, hx, -⟩ := hx
    exact absurd rfl hx.1

/-- Open the head node of a non-empty free list (`head ≠ 0`). -/
theorem freeList_open_ne {head n : ℕ} (hh : head ≠ 0) :
    freeList head n ≤ ⨆ (nxt : ℕ), ⌜0 < n⌝ * (head ↦ nxt) * Assn.block (head + 1) 4 * freeList nxt (n - 1) := by
  cases n with
  | zero =>
    intro h c hx
    simp [freeList] at hx
    exact absurd hx.1 hh
  | succ m =>
    simp only [freeList, Nat.add_sub_cancel]
    refine Assn.iSup_le_iff'.mpr fun nxt => Assn.le_iSup_of nxt ?_
    rw [Assn.pure_of_holds hh, Assn.pure_of_holds (Nat.zero_lt_succ m), one_mul]

/-- Push a freed 5-word node onto the front of the free list. -/
theorem freeList_push {a nxt n : ℕ} (ha : a ≠ 0) :
    (a ↦ nxt) * Assn.block (a + 1) 4 * freeList nxt n ≤ freeList a (n + 1) := by
  simp only [freeList]
  refine Assn.le_iSup_of nxt ?_
  rw [Assn.pure_of_holds ha, one_mul]

/-- Five contiguous single cells form `Assn.block a 5`. -/
theorem pointsTo5_le_block5 (a x0 x1 x2 x3 x4 : ℕ) :
    (a ↦ x0) * (a + 1 ↦ x1) * (a + 2 ↦ x2) * (a + 3 ↦ x3) * (a + 4 ↦ x4) ≤ Assn.block a 5 := by
  have h : Assn.list a [x0, x1, x2, x3, x4] =
      (a ↦ x0) * (a + 1 ↦ x1) * (a + 2 ↦ x2) * (a + 3 ↦ x3) * (a + 4 ↦ x4) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, ← mul_assoc]
  rw [← h]
  exact Assn.list_le_block rfl

/-- Open `Assn.block a 5` into 5 individual cells. -/
theorem block5_eq_pointsTo5 (a : ℕ) :
    Assn.block a 5 = ⨆ (x0 : ℕ) (x1 : ℕ) (x2 : ℕ) (x3 : ℕ) (x4 : ℕ),
      (a ↦ x0) * (a + 1 ↦ x1) * (a + 2 ↦ x2) * (a + 3 ↦ x3) * (a + 4 ↦ x4) := by
  rw [Assn.block_succ, Assn.block_succ, Assn.block_succ, Assn.block_succ, Assn.block_succ,
    Assn.block_zero]
  simp only [mul_one, Assn.mul_iSup, ← mul_assoc]

/-- Split `Assn.block a 5` into its first cell and remaining 4 cells. -/
theorem block5_split1 (a : ℕ) :
    Assn.block a 5 = ⨆ (x : ℕ), (a ↦ x) * Assn.block (a + 1) 4 :=
  Assn.block_succ a 4

/-- Combine a first cell and remaining 4 cells into `Assn.block a 5`. -/
theorem pointsTo_block4_le_block5 (a x : ℕ) :
    (a ↦ x) * Assn.block (a + 1) 4 ≤ Assn.block a 5 := by
  rw [block5_split1]
  exact Assn.le_iSup_of x le_rfl

/-- Internal state of a node pool, bundled into one structure so `poolCore` uses a single `⨆`
binder. -/
structure PoolRaw where
  freeHead : ℕ
  freeLen : ℕ
  bump : ℕ
  bumpLeft : ℕ

/-- The header, free list, and untouched bump region of a node pool at `p` with `avail` available
5-word node slots (excluding the scratch path array at `p + 2`). -/
def poolCore (p avail : ℕ) : Assn :=
  ⨆ (raw : PoolRaw),
    ⌜avail = raw.freeLen + raw.bumpLeft ∧ 0 < raw.bump⌝ *
    (p ↦ raw.freeHead) * (p + 1 ↦ raw.bump) *
    freeList raw.freeHead raw.freeLen *
    Assn.block raw.bump (5 * raw.bumpLeft + 1)

theorem poolCore_eq (p avail : ℕ) :
    poolCore p avail = ⨆ (raw : PoolRaw),
      ⌜avail = raw.freeLen + raw.bumpLeft ∧ 0 < raw.bump⌝ *
      (p ↦ raw.freeHead) * (p + 1 ↦ raw.bump) *
      freeList raw.freeHead raw.freeLen *
      Assn.block raw.bump (5 * raw.bumpLeft + 1) := rfl

theorem poolCore_intro {p avail : ℕ} (raw : PoolRaw)
    (hav : avail = raw.freeLen + raw.bumpLeft) (hb : 0 < raw.bump) :
    (p ↦ raw.freeHead) * (p + 1 ↦ raw.bump) *
      freeList raw.freeHead raw.freeLen *
      Assn.block raw.bump (5 * raw.bumpLeft + 1) ≤ poolCore p avail := by
  rw [poolCore_eq]
  refine Assn.le_iSup_of raw ?_
  rw [Assn.pure_of_holds (And.intro hav hb), one_mul]

theorem noDebt_poolCore (p avail : ℕ) : Assn.NoDebt (poolCore p avail) :=
  Assn.noDebt_iSup fun _ =>
    ((((Assn.noDebt_pure _).mul (Assn.noDebt_pointsTo _ _)).mul
      (Assn.noDebt_pointsTo _ _)).mul (noDebt_freeList _ _)).mul (Assn.noDebt_block _ _)

instance Affine.poolCore {p avail : ℕ} : Affine (poolCore p avail) := ⟨noDebt_poolCore p avail⟩

theorem WordFact.poolCore {w : ℕ} (p avail : ℕ) :
    WordFact w (poolCore p avail) (p + 1 < 2 ^ w) :=
  WordFact.iSup fun raw =>
    ((WordFact.pointsTo (p + 1) raw.bump).mono And.left
      |>.mul_left (⌜avail = raw.freeLen + raw.bumpLeft ∧ 0 < raw.bump⌝ * (p ↦ raw.freeHead))
      |>.mul_right (freeList raw.freeHead raw.freeLen)
      |>.mul_right (Assn.block raw.bump (5 * raw.bumpLeft + 1)))
    |>.of_le (le_of_eq (by ac_rfl))

instance AtomWords.poolCore {w p avail : ℕ} : AtomWords w (poolCore p avail) (p + 1 < 2 ^ w) :=
  ⟨WordFact.poolCore p avail⟩

/-- Full node pool at address `p` with `avail` available 5-word node slots and a scratch path
array of `stackCap` words at `p + 2`. -/
def poolAssn (p avail stackCap : ℕ) : Assn :=
  poolCore p avail * Assn.block (p + 2) stackCap

theorem poolAssn_eq (p avail stackCap : ℕ) :
    poolAssn p avail stackCap = poolCore p avail * Assn.block (p + 2) stackCap := rfl

theorem noDebt_poolAssn (p avail stackCap : ℕ) : Assn.NoDebt (poolAssn p avail stackCap) :=
  (noDebt_poolCore p avail).mul (Assn.noDebt_block _ _)

instance Affine.poolAssn {p avail stackCap : ℕ} : Affine (poolAssn p avail stackCap) :=
  ⟨noDebt_poolAssn p avail stackCap⟩

theorem WordFact.poolAssn {w : ℕ} (p avail stackCap : ℕ) :
    WordFact w (poolAssn p avail stackCap)
      (p + 1 < 2 ^ w ∧ (0 < stackCap → p + 2 + stackCap ≤ 2 ^ w)) :=
  (WordFact.poolCore p avail).mul (WordFact.block (p + 2) stackCap)

instance AtomWords.poolAssn {w p avail stackCap : ℕ} :
    AtomWords w (poolAssn p avail stackCap)
      (p + 1 < 2 ^ w ∧ (0 < stackCap → p + 2 + stackCap ≤ 2 ^ w)) :=
  ⟨WordFact.poolAssn p avail stackCap⟩

instance AtomWords.block {w a n : ℕ} : AtomWords w (Assn.block a n) (0 < n → a + n ≤ 2 ^ w) :=
  ⟨WordFact.block a n⟩

theorem block_open_list (a n : ℕ) :
    Assn.block a n = ⨆ (l : List ℕ), ⌜l.length = n⌝ * Assn.list a l := rfl

/-- Total memory region size (in words) needed to initialize a pool of capacity `cap` and scratch
array size `stackCap`: `3 + stackCap + 5 * cap`. -/
def poolRegionSize (cap stackCap : ℕ) : ℕ := 3 + stackCap + 5 * cap

/-! ### Zipper representation `ctxRep` and disjointness lemmas -/

/-- Separation-logic ownership of one ancestor frame `f` whose hole is currently at `childAddr`. -/
def Frame.rep (f : Frame) (childAddr : ℕ) : Assn :=
  match f.dir with
  | .left  => ⌜f.addr ≠ 0⌝ * (f.addr ↦ f.key) * (f.addr + 1 ↦ f.val) *
                (f.addr + 2 ↦ childAddr) * (f.addr + 3 ↦ f.sibAddr) * (f.addr + 4 ↦ f.ht) *
                treeRep f.sibAddr f.sib
  | .right => ⌜f.addr ≠ 0⌝ * (f.addr ↦ f.key) * (f.addr + 1 ↦ f.val) *
                (f.addr + 2 ↦ f.sibAddr) * (f.addr + 3 ↦ childAddr) * (f.addr + 4 ↦ f.ht) *
                treeRep f.sibAddr f.sib

theorem noDebt_frameRep (f : Frame) (childAddr : ℕ) : Assn.NoDebt (f.rep childAddr) := by
  cases hd : f.dir <;> simp only [Frame.rep, hd]
  · exact ((((((Assn.noDebt_pure _).mul (Assn.noDebt_pointsTo _ _)).mul
      (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
      (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul (noDebt_treeRep _ _)
  · exact ((((((Assn.noDebt_pure _).mul (Assn.noDebt_pointsTo _ _)).mul
      (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
      (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul (noDebt_treeRep _ _)

instance Affine.frameRep {f : Frame} {childAddr : ℕ} : Affine (f.rep childAddr) :=
  ⟨noDebt_frameRep f childAddr⟩

/-- Separation-logic ownership of a bottom-up zipper `ctx` from `root` down to hole `cur`. -/
def ctxRep : ℕ → ℕ → List Frame → Assn
  | root, cur, [] => ⌜root = cur⌝
  | root, cur, f :: fs => f.rep cur * ctxRep root f.addr fs

@[simp] theorem ctxRep_nil (root cur : ℕ) : ctxRep root cur [] = ⌜root = cur⌝ := rfl

theorem ctxRep_cons (root cur : ℕ) (f : Frame) (fs : List Frame) :
    ctxRep root cur (f :: fs) = f.rep cur * ctxRep root f.addr fs := rfl

theorem noDebt_ctxRep : ∀ (root cur : ℕ) (ctx : List Frame), Assn.NoDebt (ctxRep root cur ctx)
  | _, _, [] => Assn.noDebt_pure _
  | root, cur, f :: fs => (noDebt_frameRep f cur).mul (noDebt_ctxRep root f.addr fs)

instance Affine.ctxRep {root cur : ℕ} {ctx : List Frame} : Affine (ctxRep root cur ctx) :=
  ⟨noDebt_ctxRep root cur ctx⟩

/-- Plug a single frame into `treeRep`. -/
theorem frameRep_plug (f : Frame) (cur : ℕ) (t : Tree) :
    f.rep cur * treeRep cur t ≤ treeRep f.addr (f.plug t) := by
  cases hd : f.dir with
  | left =>
    simp only [Frame.rep, Frame.plug, hd, treeRep_node]
    refine Assn.le_iSup_of cur (Assn.le_iSup_of f.sibAddr ?_)
    exact le_of_eq (by ac_rfl)
  | right =>
    simp only [Frame.rep, Frame.plug, hd, treeRep_node]
    refine Assn.le_iSup_of f.sibAddr (Assn.le_iSup_of cur ?_)
    exact le_of_eq (by ac_rfl)

/-- Close an entire zipper `ctxRep root cur ctx` around `treeRep cur t` to obtain
`treeRep root (plug ctx t)`. -/
theorem ctxRep_plug : ∀ (root cur : ℕ) (ctx : List Frame) (t : Tree),
    ctxRep root cur ctx * treeRep cur t ≤ treeRep root (plug ctx t)
  | root, cur, [], t => by
    simp only [ctxRep_nil, plug_nil]
    rw [Assn.pure_mul_le]
    rintro rfl
    exact le_rfl
  | root, cur, f :: fs, t => by
    simp only [ctxRep_cons, plug_cons]
    calc f.rep cur * ctxRep root f.addr fs * treeRep cur t
        = ctxRep root f.addr fs * (f.rep cur * treeRep cur t) := by ac_rfl
      _ ≤ ctxRep root f.addr fs * treeRep f.addr (f.plug t) :=
          Assn.mul_le_mul_of_le le_rfl (frameRep_plug f cur t)
      _ ≤ treeRep root (plug fs (f.plug t)) := ctxRep_plug root f.addr fs (f.plug t)

/-- Concatenate two compatible zippers in memory. -/
theorem ctxRep_append : ∀ (root mid cur : ℕ) (ctx₁ ctx₂ : List Frame),
    ctxRep mid cur ctx₁ * ctxRep root mid ctx₂ ≤ ctxRep root cur (ctx₁ ++ ctx₂)
  | root, mid, cur, [], ctx₂ => by
    simp only [ctxRep_nil, List.nil_append]
    rw [Assn.pure_mul_le]
    rintro rfl
    exact le_rfl
  | root, mid, cur, f :: fs, ctx₂ => by
    simp only [ctxRep_cons, List.cons_append]
    calc f.rep cur * ctxRep mid f.addr fs * ctxRep root mid ctx₂
        = f.rep cur * (ctxRep mid f.addr fs * ctxRep root mid ctx₂) := by ac_rfl
      _ ≤ f.rep cur * ctxRep root f.addr (fs ++ ctx₂) :=
          Assn.mul_le_mul_of_le le_rfl (ctxRep_append root mid f.addr fs ctx₂)

/-- A cell `(a ↦ v)` separated from `treeRep b t` implies `a ≠ b` whenever `a ≠ 0`. -/
theorem pointsTo_star_treeRep_ne (a v b : ℕ) (t : Tree) :
    (a ↦ v) * treeRep b t ≤ ⌜a ≠ 0 → a ≠ b⌝ * (a ↦ v) * treeRep b t := by
  intro hp c hx
  obtain ⟨h1, h2, c1, c2, hdisj, rfl, rfl, hpt, htr⟩ := hx
  have hne : a ≠ 0 → a ≠ b := by
    intro ha0 hab
    subst hab
    cases t with
    | nil =>
      obtain ⟨rfl, -⟩ := htr
      exact ha0 rfl
    | node k v' l rt ht =>
      rw [treeRep_node] at htr
      simp only [Assn.iSup_apply] at htr
      obtain ⟨lp, rp, htr⟩ := htr
      obtain ⟨h_a, _, _, _, hd1, rfl, -, htr, -⟩ := htr
      obtain ⟨h_b, _, _, _, hd2, rfl, -, htr, -⟩ := htr
      obtain ⟨h_c, _, _, _, hd3, rfl, -, htr, -⟩ := htr
      obtain ⟨h_d, _, _, _, hd4, rfl, -, htr, -⟩ := htr
      obtain ⟨h_e, _, _, _, hd5, rfl, -, htr, -⟩ := htr
      obtain ⟨h_f, _, _, _, hd6, rfl, -, htr, -⟩ := htr
      obtain ⟨h_g, h_k, _, _, hd7, rfl, -, -, hk⟩ := htr
      obtain ⟨rfl, -⟩ := hpt
      obtain ⟨rfl, -⟩ := hk
      rcases hdisj a with h | h
      · rw [Heap.single_apply_self] at h; cases h
      · have hnone := (Heap.union_eq_none.mp (Heap.union_eq_none.mp (Heap.union_eq_none.mp
          (Heap.union_eq_none.mp (Heap.union_eq_none.mp (Heap.union_eq_none.mp
          (Heap.union_eq_none.mp h).1).1).1).1).1).1).2
        rw [Heap.single_apply_self] at hnone; cases hnone
  rw [Assn.pure_of_holds hne, one_mul]
  exact ⟨h1, h2, c1, c2, hdisj, rfl, rfl, hpt, htr⟩

/-- A cell `(a ↦ v)` separated from `f.rep cur` implies `a ≠ 0 → f.sibAddr ≠ a`. -/
theorem pointsTo_star_frameRep_ne (a v cur : ℕ) (f : Frame) :
    (a ↦ v) * f.rep cur ≤ ⌜a ≠ 0 → f.sibAddr ≠ a⌝ * (a ↦ v) * f.rep cur := by
  cases hd : f.dir <;> simp only [Frame.rep, hd]
  · calc (a ↦ v) * (⌜f.addr ≠ 0⌝ * (f.addr ↦ f.key) * (f.addr + 1 ↦ f.val) *
            (f.addr + 2 ↦ cur) * (f.addr + 3 ↦ f.sibAddr) * (f.addr + 4 ↦ f.ht) *
            treeRep f.sibAddr f.sib)
        = ((a ↦ v) * treeRep f.sibAddr f.sib) *
            (⌜f.addr ≠ 0⌝ * (f.addr ↦ f.key) * (f.addr + 1 ↦ f.val) *
            (f.addr + 2 ↦ cur) * (f.addr + 3 ↦ f.sibAddr) * (f.addr + 4 ↦ f.ht)) := by ac_rfl
      _ ≤ (⌜a ≠ 0 → a ≠ f.sibAddr⌝ * (a ↦ v) * treeRep f.sibAddr f.sib) *
            (⌜f.addr ≠ 0⌝ * (f.addr ↦ f.key) * (f.addr + 1 ↦ f.val) *
            (f.addr + 2 ↦ cur) * (f.addr + 3 ↦ f.sibAddr) * (f.addr + 4 ↦ f.ht)) :=
          Assn.mul_le_mul_of_le (pointsTo_star_treeRep_ne a v f.sibAddr f.sib) le_rfl
      _ ≤ _ := by
          rw [mul_assoc, mul_assoc, Assn.pure_mul_le]
          intro h
          rw [Assn.pure_of_holds (fun ha => Ne.symm (h ha)), one_mul]
          exact le_of_eq (by ac_rfl)
  · calc (a ↦ v) * (⌜f.addr ≠ 0⌝ * (f.addr ↦ f.key) * (f.addr + 1 ↦ f.val) *
            (f.addr + 2 ↦ f.sibAddr) * (f.addr + 3 ↦ cur) * (f.addr + 4 ↦ f.ht) *
            treeRep f.sibAddr f.sib)
        = ((a ↦ v) * treeRep f.sibAddr f.sib) *
            (⌜f.addr ≠ 0⌝ * (f.addr ↦ f.key) * (f.addr + 1 ↦ f.val) *
            (f.addr + 2 ↦ f.sibAddr) * (f.addr + 3 ↦ cur) * (f.addr + 4 ↦ f.ht)) := by ac_rfl
      _ ≤ (⌜a ≠ 0 → a ≠ f.sibAddr⌝ * (a ↦ v) * treeRep f.sibAddr f.sib) *
            (⌜f.addr ≠ 0⌝ * (f.addr ↦ f.key) * (f.addr + 1 ↦ f.val) *
            (f.addr + 2 ↦ f.sibAddr) * (f.addr + 3 ↦ cur) * (f.addr + 4 ↦ f.ht)) :=
          Assn.mul_le_mul_of_le (pointsTo_star_treeRep_ne a v f.sibAddr f.sib) le_rfl
      _ ≤ _ := by
          rw [mul_assoc, mul_assoc, Assn.pure_mul_le]
          intro h
          rw [Assn.pure_of_holds (fun ha => Ne.symm (h ha)), one_mul]
          exact le_of_eq (by ac_rfl)

/-- A cell `(a ↦ v)` separated from `ctxRep root cur ctx` implies that the top frame's sibling
address (if `ctx` is non-empty) differs from `a` whenever `a ≠ 0`. -/
def TopSibNe (a : ℕ) : List Frame → Prop
  | [] => True
  | f :: _ => f.dir = .right → f.sibAddr ≠ a

theorem pointsTo_star_ctxRep_topSibNe (a v root cur : ℕ) (ctx : List Frame) :
    (a ↦ v) * ctxRep root cur ctx ≤
      ⌜a ≠ 0 → TopSibNe a ctx⌝ * (a ↦ v) * ctxRep root cur ctx := by
  cases ctx with
  | nil =>
    have ht : (a ≠ 0 → TopSibNe a []) := fun _ => trivial
    rw [Assn.pure_of_holds ht, one_mul]
  | cons f fs =>
    simp only [ctxRep_cons, TopSibNe]
    calc (a ↦ v) * (f.rep cur * ctxRep root f.addr fs)
        = ((a ↦ v) * f.rep cur) * ctxRep root f.addr fs := by ac_rfl
      _ ≤ (⌜a ≠ 0 → f.sibAddr ≠ a⌝ * (a ↦ v) * f.rep cur) * ctxRep root f.addr fs :=
          Assn.mul_le_mul_of_le (pointsTo_star_frameRep_ne a v cur f) le_rfl
      _ ≤ _ := by
          rw [mul_assoc, mul_assoc, Assn.pure_mul_le]
          intro h
          rw [Assn.pure_of_holds (fun ha _ => h ha), one_mul]

/-- Extract `TopSibNe f.addr fs` directly from `f.rep cur * ctxRep root f.addr fs` (without even
opening `f.rep`). -/
theorem frameRep_star_ctxRep_topSibNe (root cur : ℕ) (f : Frame) (fs : List Frame) :
    f.rep cur * ctxRep root f.addr fs ≤
      ⌜TopSibNe f.addr fs⌝ * f.rep cur * ctxRep root f.addr fs := by
  cases hd : f.dir <;> simp only [Frame.rep, hd]
  · calc ⌜f.addr ≠ 0⌝ * (f.addr ↦ f.key) * (f.addr + 1 ↦ f.val) *
            (f.addr + 2 ↦ cur) * (f.addr + 3 ↦ f.sibAddr) * (f.addr + 4 ↦ f.ht) *
            treeRep f.sibAddr f.sib * ctxRep root f.addr fs
        = ⌜f.addr ≠ 0⌝ * ((f.addr ↦ f.key) * ctxRep root f.addr fs) *
            ((f.addr + 1 ↦ f.val) * (f.addr + 2 ↦ cur) * (f.addr + 3 ↦ f.sibAddr) *
              (f.addr + 4 ↦ f.ht) * treeRep f.sibAddr f.sib) := by ac_rfl
      _ ≤ ⌜f.addr ≠ 0⌝ * (⌜f.addr ≠ 0 → TopSibNe f.addr fs⌝ * (f.addr ↦ f.key) * ctxRep root f.addr fs) *
            ((f.addr + 1 ↦ f.val) * (f.addr + 2 ↦ cur) * (f.addr + 3 ↦ f.sibAddr) *
              (f.addr + 4 ↦ f.ht) * treeRep f.sibAddr f.sib) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl
            (pointsTo_star_ctxRep_topSibNe f.addr f.key root f.addr fs)) le_rfl
      _ ≤ _ := by
          rw [mul_assoc, Assn.pure_mul_le]
          intro hne
          rw [mul_assoc, mul_assoc, Assn.pure_mul_le]
          intro htop
          rw [Assn.pure_of_holds (htop hne), Assn.pure_of_holds hne, one_mul, one_mul]
          exact le_of_eq (by ac_rfl)
  · calc ⌜f.addr ≠ 0⌝ * (f.addr ↦ f.key) * (f.addr + 1 ↦ f.val) *
            (f.addr + 2 ↦ f.sibAddr) * (f.addr + 3 ↦ cur) * (f.addr + 4 ↦ f.ht) *
            treeRep f.sibAddr f.sib * ctxRep root f.addr fs
        = ⌜f.addr ≠ 0⌝ * ((f.addr ↦ f.key) * ctxRep root f.addr fs) *
            ((f.addr + 1 ↦ f.val) * (f.addr + 2 ↦ f.sibAddr) * (f.addr + 3 ↦ cur) *
              (f.addr + 4 ↦ f.ht) * treeRep f.sibAddr f.sib) := by ac_rfl
      _ ≤ ⌜f.addr ≠ 0⌝ * (⌜f.addr ≠ 0 → TopSibNe f.addr fs⌝ * (f.addr ↦ f.key) * ctxRep root f.addr fs) *
            ((f.addr + 1 ↦ f.val) * (f.addr + 2 ↦ f.sibAddr) * (f.addr + 3 ↦ cur) *
              (f.addr + 4 ↦ f.ht) * treeRep f.sibAddr f.sib) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl
            (pointsTo_star_ctxRep_topSibNe f.addr f.key root f.addr fs)) le_rfl
      _ ≤ _ := by
          rw [mul_assoc, Assn.pure_mul_le]
          intro hne
          rw [mul_assoc, mul_assoc, Assn.pure_mul_le]
          intro htop
          rw [Assn.pure_of_holds (htop hne), Assn.pure_of_holds hne, one_mul, one_mul]
          exact le_of_eq (by ac_rfl)

/-! ### Scratch path array matching a zipper -/

/-- `pathBuf` holds the node addresses of `ctx` in root-to-parent order at indices
`0, …, ctx.length - 1`. -/
def PathMatches (pathBuf : List ℕ) (ctx : List Frame) : Prop :=
  ∀ i (hi : i < ctx.length), pathBuf[i]? = some (ctx.reverse[i]'(by simpa using hi)).addr

@[simp] theorem pathMatches_nil (pathBuf : List ℕ) : PathMatches pathBuf [] :=
  fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- Pushing `f.addr` at index `ctx.length` extends `PathMatches` to `f :: ctx`. -/
theorem pathMatches_push {pathBuf : List ℕ} {ctx : List Frame} (f : Frame)
    (hm : PathMatches pathBuf ctx) (hcap : ctx.length < pathBuf.length) :
    PathMatches (pathBuf.set ctx.length f.addr) (f :: ctx) := by
  intro i hi
  simp only [List.length_cons] at hi
  rw [List.getElem?_set]
  by_cases heq : ctx.length = i
  · subst heq
    simp only [↓reduceIte, hcap]
    congr 1
    simp [List.reverse_cons]
  · simp only [heq, ↓reduceIte]
    have hilt : i < ctx.length := by omega
    rw [hm i hilt]
    congr 1
    simp only [List.reverse_cons]
    rw [List.getElem_append_left (by simpa using hilt)]

/-- Reading index `fs.length` from a buffer matching `f :: fs` returns `f.addr`, and the buffer
still matches `fs`. -/
theorem pathMatches_pop {pathBuf : List ℕ} {f : Frame} {fs : List Frame}
    (hm : PathMatches pathBuf (f :: fs)) (hcap : fs.length < pathBuf.length) :
    pathBuf[fs.length] = f.addr ∧ PathMatches pathBuf fs := by
  refine ⟨?_, fun i hi => ?_⟩
  · have h := hm fs.length (by simp)
    rw [List.getElem?_eq_getElem hcap] at h
    injection h with h'
    rw [h']
    simp [List.reverse_cons]
  · have h := hm i (by simp; omega)
    rw [h]
    congr 1
    simp only [List.reverse_cons]
    rw [List.getElem_append_left (by simpa using hi)]

end VizingDet.BST
