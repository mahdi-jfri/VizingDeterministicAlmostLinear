module

public import VizingDet.DS.BST.Tree

/-!
# Abstract AVL rotations, rebalancing, and zippers

This file defines the pure abstract operations corresponding to the WordRAM rebalancing and
traversal procedures:

* `fixHtTree`, `rotRightTree`, `rotLeftTree`, `rebalanceTree`: local height update, single
  rotations, and AVL rebalancing on `Tree`. Every one of them preserves `Tree.inorder`;
  `rebalanceTree` restores `Tree.IsBalanced` from children whose heights differ by at most `2` and
  changes the root's height by at most `1` relative to the original balanced height.
* `Dir`, `Frame`, `plug`, `CtxValid`, `rebalanceUpTree`: tree zippers representing the ancestor
  path stored in the pool's scratch array during iterative `insert` and `delete`.
* `ctxLeft`, `ctxRight`, and `inorder_plug`: express `(plug ctx t).inorder` directly as
  `ctxLeft ctx ++ t.inorder ++ ctxRight ctx`, giving short, uniform correctness proofs for key
  updates, fresh insertions, 0/1-child deletions, and 2-child successor-swap deletions.
-/

@[expose] public section

namespace VizingDet.BST

open Tree

/-! ### Local rotations and rebalancing -/

/-- Recompute the root height field from its two children's stored heights. -/
def fixHtTree : Tree → Tree
  | .nil => .nil
  | .node k v l r _ => .node k v l r (max l.ht r.ht + 1)

/-- Right rotation around a node whose left child is non-empty, updating the heights of both
rotated nodes. -/
def rotRightTree : Tree → Tree
  | .node ky vy (.node kx vx a b _) c _ =>
      let y' := fixHtTree (.node ky vy b c 0)
      fixHtTree (.node kx vx a y' 0)
  | t => t

/-- Left rotation around a node whose right child is non-empty, updating the heights of both
rotated nodes. -/
def rotLeftTree : Tree → Tree
  | .node kx vx a (.node ky vy b c _) _ =>
      let x' := fixHtTree (.node kx vx a b 0)
      fixHtTree (.node ky vy x' c 0)
  | t => t

/-- AVL local rebalancing at a node whose two children are balanced with heights differing by at
most `2`. -/
def rebalanceTree : Tree → Tree
  | .nil => .nil
  | .node k v l r h =>
      if r.ht + 2 = l.ht then
        match l with
        | .nil => fixHtTree (.node k v l r h)
        | .node lk lv ll lr lh =>
            let l' := if ll.ht < lr.ht then rotLeftTree (.node lk lv ll lr lh)
                      else .node lk lv ll lr lh
            rotRightTree (.node k v l' r h)
      else if l.ht + 2 = r.ht then
        match r with
        | .nil => fixHtTree (.node k v l r h)
        | .node rk rv rl rr rh =>
            let r' := if rr.ht < rl.ht then rotRightTree (.node rk rv rl rr rh)
                      else .node rk rv rl rr rh
            rotLeftTree (.node k v l r' h)
      else
        fixHtTree (.node k v l r h)

/-! ### `inorder` preservation -/

@[simp] theorem inorder_fixHtTree (t : Tree) : (fixHtTree t).inorder = t.inorder := by
  cases t <;> rfl

theorem inorder_rotRightTree (t : Tree) : (rotRightTree t).inorder = t.inorder := by
  cases t with
  | nil => rfl
  | node ky vy l c hy =>
    cases l with
    | nil => rfl
    | node kx vx a b hx =>
      simp [rotRightTree, fixHtTree, List.append_assoc]

theorem inorder_rotLeftTree (t : Tree) : (rotLeftTree t).inorder = t.inorder := by
  cases t with
  | nil => rfl
  | node kx vx a r hx =>
    cases r with
    | nil => rfl
    | node ky vy b c hy =>
      simp [rotLeftTree, fixHtTree, List.append_assoc]

theorem inorder_rebalanceTree (t : Tree) : (rebalanceTree t).inorder = t.inorder := by
  cases t with
  | nil => rfl
  | node k v l r h =>
    simp only [rebalanceTree]
    split_ifs with h1 h2
    · cases l with
      | nil => simp
      | node lk lv ll lr lh =>
        dsimp only
        rw [inorder_rotRightTree]
        split_ifs
        · simp [inorder_rotLeftTree]
        · rfl
    · cases r with
      | nil => simp
      | node rk rv rl rr rh =>
        dsimp only
        rw [inorder_rotLeftTree]
        split_ifs
        · simp [inorder_rotRightTree]
        · rfl
    · simp

/-! ### Balance and height-change guarantees of `rebalanceTree` -/

theorem fixHtTree_isBalanced {k v : ℕ} {l r : Tree} {h : ℕ}
    (hbl : l.IsBalanced) (hbr : r.IsBalanced)
    (hlr : l.height ≤ r.height + 1) (hrl : r.height ≤ l.height + 1) :
    (fixHtTree (.node k v l r h)).IsBalanced ∧
      (fixHtTree (.node k v l r h)).height = max l.height r.height + 1 := by
  simp only [fixHtTree, IsBalanced, height_node, hbl.ht_eq_height, hbr.ht_eq_height]
  exact ⟨⟨hbl, hbr, trivial, hlr, hrl⟩, trivial⟩

/-- `rebalanceTree` restores `IsBalanced` whenever `l` and `r` are balanced with heights differing
by at most `2`, and bounds the new height tightly. -/
theorem rebalanceTree_isBalanced {k v : ℕ} {l r : Tree} {h : ℕ}
    (hbl : l.IsBalanced) (hbr : r.IsBalanced)
    (hlr : l.height ≤ r.height + 2) (hrl : r.height ≤ l.height + 2) :
    (rebalanceTree (.node k v l r h)).IsBalanced ∧
      (r.height + 2 = l.height →
        (rebalanceTree (.node k v l r h)).height = r.height + 2 ∨
        (rebalanceTree (.node k v l r h)).height = r.height + 3) ∧
      (l.height + 2 = r.height →
        (rebalanceTree (.node k v l r h)).height = l.height + 2 ∨
        (rebalanceTree (.node k v l r h)).height = l.height + 3) ∧
      (l.height ≤ r.height + 1 → r.height ≤ l.height + 1 →
        (rebalanceTree (.node k v l r h)).height = max l.height r.height + 1) := by
  have htl := hbl.ht_eq_height
  have htr := hbr.ht_eq_height
  simp only [rebalanceTree, htl, htr]
  by_cases h1 : r.height + 2 = l.height
  · simp only [h1, ↓reduceIte]
    cases l with
    | nil => simp [height] at h1
    | node lk lv ll lr lh =>
      obtain ⟨hbll, hblr, hlh, hll_lr, hlr_ll⟩ := hbl
      have htll := hbll.ht_eq_height
      have htlr := hblr.ht_eq_height
      simp only [height] at h1
      dsimp only
      rw [htll, htlr]
      by_cases hcmp : ll.height < lr.height
      · simp only [hcmp, ↓reduceIte]
        cases lr with
        | nil => simp [height] at hcmp
        | node lrk lrv lrl lrr lrh =>
          obtain ⟨hblrl, hblrr, hlrh, hlrl_lrr, hlrr_lrl⟩ := hblr
          simp only [height] at h1 hcmp hll_lr hlr_ll
          have hll_eq : ll.height = r.height := by omega
          have hm_lr : max lrl.height lrr.height = r.height := by omega
          simp only [rotLeftTree, rotRightTree, fixHtTree, IsBalanced, height_node, ht_node,
            hbll.ht_eq_height, hblrl.ht_eq_height, hblrr.ht_eq_height, hbr.ht_eq_height]
          refine ⟨⟨⟨hbll, hblrl, trivial, by omega, by omega⟩,
            ⟨hblrr, hbr, trivial, by omega, by omega⟩, trivial, by omega, by omega⟩,
            fun _ => Or.inl (by omega), fun h2 => by omega, fun h2 _ => by omega⟩
      · simp only [hcmp, ↓reduceIte]
        simp only [rotRightTree, fixHtTree, IsBalanced, height_node, ht_node,
          hbll.ht_eq_height, hblr.ht_eq_height, hbr.ht_eq_height]
        refine ⟨⟨hbll, ⟨hblr, hbr, trivial, by omega, by omega⟩, trivial, by omega, by omega⟩,
          fun _ => by omega, fun h2 => by omega, fun h2 _ => by omega⟩
  · by_cases h2 : l.height + 2 = r.height
    · simp only [h1, h2, ↓reduceIte]
      cases r with
      | nil => simp [height] at h2
      | node rk rv rl rr rh =>
        obtain ⟨hbrl, hbrr, hrh, hrl_rr, hrr_rl⟩ := hbr
        have htrl := hbrl.ht_eq_height
        have htrr := hbrr.ht_eq_height
        simp only [height] at h2
        dsimp only
        rw [htrl, htrr]
        by_cases hcmp : rr.height < rl.height
        · simp only [hcmp, ↓reduceIte]
          cases rl with
          | nil => simp [height] at hcmp
          | node rlk rlv rll rlr rlh =>
            obtain ⟨hbrll, hbrlr, hrlh, hrll_rlr, hrlr_rll⟩ := hbrl
            simp only [height] at h2 hcmp hrl_rr hrr_rl
            have hrr_eq : rr.height = l.height := by omega
            have hm_rl : max rll.height rlr.height = l.height := by omega
            simp only [rotRightTree, rotLeftTree, fixHtTree, IsBalanced, height_node, ht_node,
              hbl.ht_eq_height, hbrll.ht_eq_height, hbrlr.ht_eq_height, hbrr.ht_eq_height]
            refine ⟨⟨⟨hbl, hbrll, trivial, by omega, by omega⟩,
              ⟨hbrlr, hbrr, trivial, by omega, by omega⟩, trivial, by omega, by omega⟩,
              fun h1' => False.elim h1', fun _ => Or.inl (by omega), fun _ h3 => by omega⟩
        · simp only [hcmp, ↓reduceIte]
          simp only [rotLeftTree, fixHtTree, IsBalanced, height_node, ht_node,
            hbl.ht_eq_height, hbrl.ht_eq_height, hbrr.ht_eq_height]
          refine ⟨⟨⟨hbl, hbrl, trivial, by omega, by omega⟩, hbrr, trivial, by omega, by omega⟩,
            fun h1' => False.elim h1', fun _ => by omega, fun _ h3 => by omega⟩
    · simp only [h1, h2, ↓reduceIte]
      obtain ⟨hb', hh'⟩ := fixHtTree_isBalanced (k := k) (v := v) (h := h) hbl hbr (by omega) (by omega)
      exact ⟨hb', fun h1' => False.elim h1', fun h2' => False.elim h2', fun _ _ => hh'⟩

/-- If one child's height changed by at most `1` from a balanced parent with original height `h₀`,
then `rebalanceTree` restores `IsBalanced` and its new height differs from `h₀` by at most `1`. -/
theorem rebalanceTree_height_diff_le_one {k v : ℕ} {l r : Tree} {h oldChildH sibH h₀ : ℕ}
    (hbl : l.IsBalanced) (hbr : r.IsBalanced)
    (hOrig : (l.height ≤ oldChildH + 1 ∧ oldChildH ≤ l.height + 1 ∧ r.height = sibH) ∨
             (r.height ≤ oldChildH + 1 ∧ oldChildH ≤ r.height + 1 ∧ l.height = sibH))
    (hsib : sibH ≤ oldChildH + 1 ∧ oldChildH ≤ sibH + 1)
    (hh0 : h₀ = max sibH oldChildH + 1) :
    (rebalanceTree (.node k v l r h)).IsBalanced ∧
      (rebalanceTree (.node k v l r h)).height ≤ h₀ + 1 ∧
      h₀ ≤ (rebalanceTree (.node k v l r h)).height + 1 := by
  have hlr : l.height ≤ r.height + 2 := by omega
  have hrl : r.height ≤ l.height + 2 := by omega
  obtain ⟨hb, hcase1, hcase2, hcase3⟩ := rebalanceTree_isBalanced (k := k) (v := v) (h := h) hbl hbr hlr hrl
  refine ⟨hb, ?_, ?_⟩
  · by_cases h1 : r.height + 2 = l.height
    · rcases hcase1 h1 with heq | heq <;> omega
    · by_cases h2 : l.height + 2 = r.height
      · rcases hcase2 h2 with heq | heq <;> omega
      · have heq := hcase3 (by omega) (by omega); omega
  · by_cases h1 : r.height + 2 = l.height
    · rcases hcase1 h1 with heq | heq <;> omega
    · by_cases h2 : l.height + 2 = r.height
      · rcases hcase2 h2 with heq | heq <;> omega
      · have heq := hcase3 (by omega) (by omega); omega

/-! ### Tree zippers -/

/-- Which child of a parent node the current subtree occupies. -/
inductive Dir where
  | left | right
  deriving DecidableEq

/-- One ancestor frame along the root-to-subtree path.
`addr` is the memory address of the parent node, and `sibAddr` is the memory address of the
sibling subtree `sib`. -/
structure Frame where
  dir : Dir
  addr : ℕ
  key : ℕ
  val : ℕ
  sib : Tree
  sibAddr : ℕ
  ht : ℕ

/-- Plug a subtree `t` into a single ancestor frame. -/
def Frame.plug (f : Frame) (t : Tree) : Tree :=
  match f.dir with
  | .left  => .node f.key f.val t f.sib f.ht
  | .right => .node f.key f.val f.sib t f.ht

/-- Plug a subtree `t` into a bottom-up zipper `ctx` (head = immediate parent). -/
def plug : List Frame → Tree → Tree
  | [], t => t
  | f :: fs, t => plug fs (f.plug t)

@[simp] theorem plug_nil (t : Tree) : plug [] t = t := rfl
@[simp] theorem plug_cons (f : Frame) (fs : List Frame) (t : Tree) :
    plug (f :: fs) t = plug fs (f.plug t) := rfl

theorem plug_append (ctx₁ ctx₂ : List Frame) (t : Tree) :
    plug (ctx₁ ++ ctx₂) t = plug ctx₂ (plug ctx₁ t) := by
  induction ctx₁ generalizing t with
  | nil => rfl
  | cons f fs ih => simp [ih]

/-- Structural balance validity of a bottom-up zipper whose hole originally had height `childH`. -/
def CtxValid : ℕ → List Frame → Prop
  | _, [] => True
  | childH, f :: fs =>
      f.sib.IsBalanced ∧
      f.sib.height ≤ childH + 1 ∧ childH ≤ f.sib.height + 1 ∧
      f.ht = max f.sib.height childH + 1 ∧
      CtxValid f.ht fs

@[simp] theorem ctxValid_nil (h : ℕ) : CtxValid h [] := trivial

/-- Overwriting `key` and `val` in a frame does not affect `CtxValid`. -/
theorem ctxValid_update_kv {childH : ℕ} {f : Frame} {fs : List Frame} (k' v' : ℕ)
    (hv : CtxValid childH (f :: fs)) :
    CtxValid childH ({ f with key := k', val := v' } :: fs) := hv

/-- Original height of the tree reconstructed by `plug ctx t` when `t` had height `childH`. -/
def ctxRootHeight : ℕ → List Frame → ℕ
  | childH, [] => childH
  | _, f :: fs => ctxRootHeight f.ht fs

theorem ctxValid_append_rootHeight {ctx₁ ctx₂ : List Frame} {h₁ : ℕ}
    (hv₁ : CtxValid h₁ ctx₁) (hv₂ : CtxValid (ctxRootHeight h₁ ctx₁) ctx₂) :
    CtxValid h₁ (ctx₁ ++ ctx₂) := by
  induction ctx₁ generalizing h₁ with
  | nil => exact hv₂
  | cons f fs ih =>
    obtain ⟨hsib, h1, h2, hht, hv_rest⟩ := hv₁
    exact ⟨hsib, h1, h2, hht, ih hv_rest hv₂⟩

/-- Every frame height in a valid zipper is at most `ctxRootHeight`, and each step down strictly
decreases the height: `ctx.length + childH ≤ ctxRootHeight childH ctx`. -/
theorem ctxValid_length_add_le {ctx : List Frame} {childH : ℕ} (hv : CtxValid childH ctx) :
    ctx.length + childH ≤ ctxRootHeight childH ctx := by
  induction ctx generalizing childH with
  | nil => simp [ctxRootHeight]
  | cons f fs ih =>
    obtain ⟨-, -, -, hht, hv_rest⟩ := hv
    have := ih hv_rest
    simp only [List.length_cons, ctxRootHeight] at this ⊢
    omega

/-- In a valid zipper, every frame height is at most `ctxRootHeight`. -/
theorem ctxValid_frame_ht_le {ctx : List Frame} {childH : ℕ} (hv : CtxValid childH ctx)
    {f : Frame} (hf : f ∈ ctx) : f.ht ≤ ctxRootHeight childH ctx := by
  induction ctx generalizing childH with
  | nil => cases hf
  | cons g gs ih =>
    obtain ⟨-, -, -, hht, hv_rest⟩ := hv
    rcases List.mem_cons.mp hf with rfl | hf'
    · have := ctxValid_length_add_le hv_rest
      simp only [ctxRootHeight]
      omega
    · exact ih hv_rest hf'

theorem ctxRootHeight_eq_height_plug {ctx : List Frame} {t : Tree}
    (hv : CtxValid t.height ctx) : ctxRootHeight t.height ctx = (plug ctx t).height := by
  induction ctx generalizing t with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨-, -, -, hht, hv_rest⟩ := hv
    have hplug : (f.plug t).height = f.ht := by
      cases hd : f.dir <;> simp [Frame.plug, hd, hht, max_comm]
    rw [ctxRootHeight, plug_cons, ← hplug]
    exact ih (hplug.symm ▸ hv_rest)

/-- Plugging a balanced tree `t` into a valid zipper for `t.height` yields a balanced tree. -/
theorem plug_isBalanced_of_ctxValid {ctx : List Frame} {t : Tree}
    (hv : CtxValid t.height ctx) (hb : t.IsBalanced) : (plug ctx t).IsBalanced := by
  induction ctx generalizing t with
  | nil => exact hb
  | cons f fs ih =>
    obtain ⟨hsib, h1, h2, hht, hv_rest⟩ := hv
    have hp : (f.plug t).IsBalanced ∧ (f.plug t).height = f.ht := by
      cases hd : f.dir with
      | left =>
        simp only [Frame.plug, hd, IsBalanced, height]
        exact ⟨⟨hb, hsib, by rw [hht, max_comm], h2, h1⟩, by rw [hht, max_comm]⟩
      | right =>
        simp only [Frame.plug, hd, IsBalanced, height]
        exact ⟨⟨hsib, hb, hht, h1, h2⟩, hht.symm⟩
    exact ih (hp.2.symm ▸ hv_rest) hp.1

/-! ### Bottom-up rebalancing on a zipper -/

/-- Pure model of `rebalanceUp`: fold `rebalanceTree` upward along the zipper `ctx`. -/
def rebalanceUpTree : List Frame → Tree → Tree
  | [], t => t
  | f :: fs, t => rebalanceUpTree fs (rebalanceTree (f.plug t))

@[simp] theorem rebalanceUpTree_nil (t : Tree) : rebalanceUpTree [] t = t := rfl
@[simp] theorem rebalanceUpTree_cons (f : Frame) (fs : List Frame) (t : Tree) :
    rebalanceUpTree (f :: fs) t = rebalanceUpTree fs (rebalanceTree (f.plug t)) := rfl

/-- `rebalanceUpTree` preserves the exact in-order traversal of `plug ctx t`. -/
theorem inorder_rebalanceUpTree (ctx : List Frame) (t : Tree) :
    (rebalanceUpTree ctx t).inorder = (plug ctx t).inorder := by
  induction ctx generalizing t with
  | nil => rfl
  | cons f fs ih =>
    rw [rebalanceUpTree_cons, plug_cons, ih]
    -- `plug fs` respects `inorder` equality
    have hstep : ∀ (ctx' : List Frame) (a b : Tree),
        a.inorder = b.inorder → (plug ctx' a).inorder = (plug ctx' b).inorder := by
      intro ctx'
      induction ctx' with
      | nil => intro a b h; exact h
      | cons g gs ih' =>
        intro a b h
        apply ih'
        cases hd : g.dir <;> simp [Frame.plug, hd, h]
    exact hstep fs _ _ (inorder_rebalanceTree _)

/-- `rebalanceUpTree` restores `IsBalanced` whenever `ctx` is a valid zipper for `oldH` and `t` is
balanced with `|t.height - oldH| ≤ 1`. -/
theorem rebalanceUpTree_isBalanced {ctx : List Frame} {t : Tree} {oldH : ℕ}
    (hv : CtxValid oldH ctx) (hbt : t.IsBalanced)
    (h1 : t.height ≤ oldH + 1) (h2 : oldH ≤ t.height + 1) :
    (rebalanceUpTree ctx t).IsBalanced ∧
      (rebalanceUpTree ctx t).height ≤ ctxRootHeight oldH ctx + 1 ∧
      ctxRootHeight oldH ctx ≤ (rebalanceUpTree ctx t).height + 1 := by
  induction ctx generalizing t oldH with
  | nil => exact ⟨hbt, h1, h2⟩
  | cons f fs ih =>
    obtain ⟨hsib, h1s, h2s, hht, hv_rest⟩ := hv
    have hreb : (rebalanceTree (f.plug t)).IsBalanced ∧
        (rebalanceTree (f.plug t)).height ≤ f.ht + 1 ∧
        f.ht ≤ (rebalanceTree (f.plug t)).height + 1 := by
      cases hd : f.dir with
      | left =>
        simp only [Frame.plug, hd]
        exact rebalanceTree_height_diff_le_one hbt hsib (Or.inl ⟨h1, h2, rfl⟩) ⟨h1s, h2s⟩ hht
      | right =>
        simp only [Frame.plug, hd]
        exact rebalanceTree_height_diff_le_one hsib hbt (Or.inr ⟨h1, h2, rfl⟩) ⟨h1s, h2s⟩ hht
    exact ih hv_rest hreb.1 hreb.2.1 hreb.2.2

/-! ### `inorder` decomposition of `plug ctx t` -/

/-- All `(key, val)` pairs strictly to the left of the zipper hole. -/
def ctxLeft : List Frame → List (ℕ × ℕ)
  | [] => []
  | f :: fs =>
      match f.dir with
      | .left  => ctxLeft fs
      | .right => ctxLeft fs ++ f.sib.inorder ++ [(f.key, f.val)]

/-- All `(key, val)` pairs strictly to the right of the zipper hole. -/
def ctxRight : List Frame → List (ℕ × ℕ)
  | [] => []
  | f :: fs =>
      match f.dir with
      | .left  => (f.key, f.val) :: f.sib.inorder ++ ctxRight fs
      | .right => ctxRight fs

/-- Fundamental zipper in-order identity: `(plug ctx t).inorder = ctxLeft ctx ++ t.inorder ++ ctxRight ctx`. -/
theorem inorder_plug (ctx : List Frame) (t : Tree) :
    (plug ctx t).inorder = ctxLeft ctx ++ t.inorder ++ ctxRight ctx := by
  induction ctx generalizing t with
  | nil => simp [ctxLeft, ctxRight]
  | cons f fs ih =>
    rw [plug_cons, ih]
    cases hd : f.dir with
    | left =>
      simp [Frame.plug, hd, ctxLeft, ctxRight, List.append_assoc]
    | right =>
      simp [Frame.plug, hd, ctxLeft, ctxRight, List.append_assoc]

/-- Every frame in `ctx` descends left (used for finding the minimum node of a right subtree). -/
def AllLeft : List Frame → Prop
  | [] => True
  | f :: fs => f.dir = .left ∧ AllLeft fs

theorem ctxLeft_eq_nil_of_allLeft {ctx : List Frame} (h : AllLeft ctx) : ctxLeft ctx = [] := by
  induction ctx with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨hd, hrest⟩ := h
    simp [ctxLeft, hd, ih hrest]

/-! ### BST bounds along a search path for key `k` -/

/-- Every key in `ctxLeft ctx` is `< k` and every key in `ctxRight ctx` is `> k`. -/
def CtxBounds (k : ℕ) (ctx : List Frame) : Prop :=
  (∀ p ∈ ctxLeft ctx, p.1 < k) ∧ (∀ p ∈ ctxRight ctx, k < p.1)

@[simp] theorem ctxBounds_nil (k : ℕ) : CtxBounds k [] :=
  ⟨fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil)⟩

theorem ctxBounds_cons_left {k ck cv : ℕ} {l r : Tree} {a rp h : ℕ} {ctx : List Frame}
    (hb : CtxBounds k ctx) (hbst : (Tree.node ck cv l r h).IsBST) (hk : k < ck) :
    CtxBounds k (⟨.left, a, ck, cv, r, rp, h⟩ :: ctx) := by
  obtain ⟨-, -, -, hgt⟩ := isBST_node_iff.mp hbst
  refine ⟨hb.1, fun p hp => ?_⟩
  simp only [ctxRight, List.mem_append, List.mem_cons] at hp
  rcases hp with (rfl | hp') | hp'
  · exact hk
  · exact Nat.lt_trans hk (hgt p hp')
  · exact hb.2 p hp'

theorem ctxBounds_cons_right {k ck cv : ℕ} {l r : Tree} {a lp h : ℕ} {ctx : List Frame}
    (hb : CtxBounds k ctx) (hbst : (Tree.node ck cv l r h).IsBST) (hk : ck < k) :
    CtxBounds k (⟨.right, a, ck, cv, l, lp, h⟩ :: ctx) := by
  obtain ⟨-, -, hlt, -⟩ := isBST_node_iff.mp hbst
  refine ⟨fun p hp => ?_, hb.2⟩
  simp only [ctxLeft, List.mem_append, List.mem_singleton] at hp
  rcases hp with (hp' | hp') | rfl
  · exact hb.1 p hp'
  · exact Nat.lt_trans (hlt p hp') hk
  · exact hk

/-! ### High-level correctness theorems for `insert` and `delete` via zippers -/

/-- **Update existing key**: replacing `(k, vOld)` by `(k, v)` at the hole preserves `IsBST`,
updates `toMap` at `k` to `some v`, and preserves `size`. -/
theorem plug_update_existing {ctx : List Frame} {k vOld v : ℕ} {l r : Tree} {h : ℕ}
    (hbst : (plug ctx (.node k vOld l r h)).IsBST) :
    let t' := plug ctx (.node k v l r h)
    t'.IsBST ∧ t'.toMap = Function.update (plug ctx (.node k vOld l r h)).toMap k (some v) ∧
      t'.size = (plug ctx (.node k vOld l r h)).size ∧
      ((plug ctx (.node k vOld l r h)).toMap k).isSome = true := by
  dsimp only
  have h1 : (plug ctx (.node k vOld l r h)).inorder =
      (ctxLeft ctx ++ l.inorder) ++ (k, vOld) :: (r.inorder ++ ctxRight ctx) := by
    rw [inorder_plug]; simp [List.append_assoc]
  have h2 : (plug ctx (.node k v l r h)).inorder =
      (ctxLeft ctx ++ l.inorder) ++ (k, v) :: (r.inorder ++ ctxRight ctx) := by
    rw [inorder_plug]; simp [List.append_assoc]
  have hbst' : (((ctxLeft ctx ++ l.inorder) ++ (k, vOld) :: (r.inorder ++ ctxRight ctx)).map Prod.fst).Pairwise (· < ·) := by
    rw [← h1]; exact hbst
  obtain ⟨hp', hmap⟩ := listMap_update_existing (v := v) hbst'
  have hsome : (listMap ((ctxLeft ctx ++ l.inorder) ++ (k, vOld) :: (r.inorder ++ ctxRight ctx)) k).isSome = true := by
    rw [listMap_isSome_iff]; simp
  refine ⟨by rw [IsBST, h2]; exact hp', ?_, ?_, ?_⟩
  · simp only [toMap, h1, h2]; exact hmap
  · rw [← length_inorder, ← length_inorder, h1, h2]; simp
  · rw [toMap, h1]; exact hsome

/-- **Insert fresh key**: inserting `(k, v)` into a `.nil` hole along a path bounded by `k`
produces a valid BST representing `Function.update m k (some v)` of size `s + 1`, and `m k = none`. -/
theorem plug_insert_fresh {ctx : List Frame} {k v : ℕ}
    (hbst : (plug ctx .nil).IsBST) (hb : CtxBounds k ctx) :
    let t' := plug ctx (.node k v .nil .nil 1)
    t'.IsBST ∧ (plug ctx .nil).toMap k = none ∧
      t'.toMap = Function.update (plug ctx .nil).toMap k (some v) ∧
      t'.size = (plug ctx .nil).size + 1 := by
  dsimp only
  have h1 : (plug ctx .nil).inorder = ctxLeft ctx ++ ctxRight ctx := by
    rw [inorder_plug]; simp
  have h2 : (plug ctx (.node k v .nil .nil 1)).inorder = ctxLeft ctx ++ (k, v) :: ctxRight ctx := by
    rw [inorder_plug]; simp
  have hbst' : ((ctxLeft ctx ++ ctxRight ctx).map Prod.fst).Pairwise (· < ·) := by
    rw [← h1]; exact hbst
  obtain ⟨hp', hnone, hmap⟩ := listMap_insert_fresh (v := v) hbst' hb.1 hb.2
  refine ⟨by rw [IsBST, h2]; exact hp', ?_, ?_, ?_⟩
  · rw [toMap, h1]; exact hnone
  · simp only [toMap, h1, h2]; exact hmap
  · rw [← length_inorder, ← length_inorder, h1, h2]; simp; omega

/-- **Delete 0/1-child node (left child empty)**: replacing `.node k v .nil r h` by `r` gives a
valid BST representing `Function.update m k none` of size `s - 1`, with `m k = some v`. -/
theorem plug_delete_left_nil {ctx : List Frame} {k v : ℕ} {r : Tree} {h : ℕ}
    (hbst : (plug ctx (.node k v .nil r h)).IsBST) :
    (plug ctx r).IsBST ∧ (plug ctx (.node k v .nil r h)).toMap k = some v ∧
      (plug ctx r).toMap = Function.update (plug ctx (.node k v .nil r h)).toMap k none ∧
      (plug ctx r).size = (plug ctx (.node k v .nil r h)).size - 1 := by
  have h1 : (plug ctx (.node k v .nil r h)).inorder =
      ctxLeft ctx ++ (k, v) :: (r.inorder ++ ctxRight ctx) := by
    rw [inorder_plug]; simp [List.append_assoc]
  have h2 : (plug ctx r).inorder = ctxLeft ctx ++ (r.inorder ++ ctxRight ctx) := by
    rw [inorder_plug]; simp [List.append_assoc]
  have hbst' : ((ctxLeft ctx ++ (k, v) :: (r.inorder ++ ctxRight ctx)).map Prod.fst).Pairwise (· < ·) := by
    rw [← h1]; exact hbst
  obtain ⟨hp', hsome, hmap⟩ := listMap_delete_existing hbst'
  refine ⟨by rw [IsBST, h2]; exact hp', ?_, ?_, ?_⟩
  · rw [toMap, h1]; exact hsome
  · simp only [toMap, h1, h2]; exact hmap
  · rw [← length_inorder, ← length_inorder, h1, h2]; simp

/-- **Delete 0/1-child node (right child empty)**: replacing `.node k v l .nil h` by `l` gives a
valid BST representing `Function.update m k none` of size `s - 1`, with `m k = some v`. -/
theorem plug_delete_right_nil {ctx : List Frame} {k v : ℕ} {l : Tree} {h : ℕ}
    (hbst : (plug ctx (.node k v l .nil h)).IsBST) :
    (plug ctx l).IsBST ∧ (plug ctx (.node k v l .nil h)).toMap k = some v ∧
      (plug ctx l).toMap = Function.update (plug ctx (.node k v l .nil h)).toMap k none ∧
      (plug ctx l).size = (plug ctx (.node k v l .nil h)).size - 1 := by
  have h1 : (plug ctx (.node k v l .nil h)).inorder =
      (ctxLeft ctx ++ l.inorder) ++ (k, v) :: ctxRight ctx := by
    rw [inorder_plug]; simp [List.append_assoc]
  have h2 : (plug ctx l).inorder = (ctxLeft ctx ++ l.inorder) ++ ctxRight ctx := by
    rw [inorder_plug]
  have hbst' : (((ctxLeft ctx ++ l.inorder) ++ (k, v) :: ctxRight ctx).map Prod.fst).Pairwise (· < ·) := by
    rw [← h1]; exact hbst
  obtain ⟨hp', hsome, hmap⟩ := listMap_delete_existing hbst'
  refine ⟨by rw [IsBST, h2]; exact hp', ?_, ?_, ?_⟩
  · rw [toMap, h1]; exact hsome
  · simp only [toMap, h1, h2]; exact hmap
  · rw [← length_inorder, ← length_inorder, h1, h2]; simp; omega

/-- **Delete 2-child node via leftmost successor**: when `r = plug ctxBelow (.node sk sv .nil sr sh)`
with `AllLeft ctxBelow`, overwriting `(k, v)` with `(sk, sv)` and replacing the successor node by
`sr` gives a valid BST representing `Function.update m k none` of size `s - 1`, with `m k = some v`. -/
theorem plug_delete_two_child {ctxAbove ctxBelow : List Frame}
    {a lp k v sk sv h sh : ℕ} {l sr : Tree}
    (hall : AllLeft ctxBelow)
    (hbst : (plug ctxAbove (.node k v l (plug ctxBelow (.node sk sv .nil sr sh)) h)).IsBST) :
    let ctxAll := ctxBelow ++ ⟨.right, a, sk, sv, l, lp, h⟩ :: ctxAbove
    let tOrig := plug ctxAbove (.node k v l (plug ctxBelow (.node sk sv .nil sr sh)) h)
    let tNew := plug ctxAll sr
    tNew.IsBST ∧ tOrig.toMap k = some v ∧
      tNew.toMap = Function.update tOrig.toMap k none ∧
      tNew.size = tOrig.size - 1 := by
  dsimp only
  have hcl : ctxLeft ctxBelow = [] := ctxLeft_eq_nil_of_allLeft hall
  have h1 : (plug ctxAbove (.node k v l (plug ctxBelow (.node sk sv .nil sr sh)) h)).inorder =
      (ctxLeft ctxAbove ++ l.inorder) ++ (k, v) :: ((sk, sv) :: sr.inorder ++ ctxRight ctxBelow ++ ctxRight ctxAbove) := by
    rw [inorder_plug, inorder_node, inorder_plug, hcl]
    simp [List.append_assoc]
  have h2 : (plug (ctxBelow ++ ⟨.right, a, sk, sv, l, lp, h⟩ :: ctxAbove) sr).inorder =
      (ctxLeft ctxAbove ++ l.inorder) ++ ((sk, sv) :: sr.inorder ++ ctxRight ctxBelow ++ ctxRight ctxAbove) := by
    rw [plug_append, plug_cons, Frame.plug, inorder_plug, inorder_node, inorder_plug, hcl]
    simp [List.append_assoc]
  have hbst' : (((ctxLeft ctxAbove ++ l.inorder) ++
      (k, v) :: ((sk, sv) :: sr.inorder ++ ctxRight ctxBelow ++ ctxRight ctxAbove)).map Prod.fst).Pairwise (· < ·) := by
    rw [← h1]; exact hbst
  obtain ⟨hp', hsome, hmap⟩ := listMap_delete_existing hbst'
  refine ⟨by rw [IsBST, h2]; exact hp', ?_, ?_, ?_⟩
  · rw [toMap, h1]; exact hsome
  · simp only [toMap, h1, h2]; exact hmap
  · rw [← length_inorder, ← length_inorder, h1, h2]; simp; omega

/-- **Key not found**: when searching down a BST for `k` reaches `.nil`, `toMap k = none`. -/
theorem toMap_eq_none_of_plug_nil {ctx : List Frame} {k : ℕ}
    (hbst : (plug ctx .nil).IsBST) (hb : CtxBounds k ctx) :
    (plug ctx .nil).toMap k = none :=
  (plug_insert_fresh (v := 0) hbst hb).2.1

end VizingDet.BST
