module

public import VizingDet.DS.BST.RotRight
public import VizingDet.DS.BST.RotLeft

/-!
# Local AVL rebalancing (`rebalance`)

Rebalances a node `p` whose left and right subtrees are structurally balanced with heights
differing by at most `2`, performing at most one single or double rotation via `rotLeft`,
`rotRight`, `fixHt`, and `nodeHt`. Matches `rebalanceTree` in `O(1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace VizingDet.BST

/-- Locally rebalance the AVL node at `p`, returning the new subtree root address. -/
wram_def rebalance (nodeHt fixHt rotLeft rotRight : ℕ) (p) {
  l := mem[p + 2]
  r := mem[p + 3]
  hl := nodeHt(l)
  hr := nodeHt(r)
  if hr + 2 == hl {
    ll := mem[l + 2]
    lr := mem[l + 3]
    hll := nodeHt(ll)
    hlr := nodeHt(lr)
    if hll < hlr {
      nl := rotLeft(l)
      mem[p + 2] := nl
      res := rotRight(p)
      return res
    } else {
      res := rotRight(p)
      return res
    }
  } else {
    if hl + 2 == hr {
      rl := mem[r + 2]
      rr := mem[r + 3]
      hrl := nodeHt(rl)
      hrr := nodeHt(rr)
      if hrr < hrl {
        nr := rotRight(r)
        mem[p + 3] := nr
        res := rotLeft(p)
        return res
      } else {
        res := rotLeft(p)
        return res
      }
    } else {
      d := fixHt(p)
      return p
    }
  }
}

/-- Parameters of `rebalance`: `(k, v, l, r, h0)`. -/
abbrev RebalanceArg := ℕ × ℕ × Tree × Tree × ℕ

/-- Specification of `rebalance`: given a node whose children are balanced with heights differing
by at most `2` and `max l.height r.height + 2 < 2 ^ w`, restores AVL balance according to
`rebalanceTree` and returns the new nonzero root address. -/
def rebalanceSpec (w : ℕ) : Spec RebalanceArg where
  pre := fun (k, v, l, rt, h0) args =>
    ⨆ (r : ℕ),
      ⌜args = [r] ∧ l.IsBalanced ∧ rt.IsBalanced ∧
        l.height ≤ rt.height + 2 ∧ rt.height ≤ l.height + 2 ∧
        max l.height rt.height + 2 < 2 ^ w⌝ *
      treeRep r (.node k v l rt h0)
  post := fun (k, v, l, rt, h0) args ret =>
    ⨆ (r : ℕ), ⌜args = [r] ∧ ret ≠ 0⌝ *
      treeRep ret (rebalanceTree (.node k v l rt h0))

/-- Explicit cost of `rebalance`. -/
def rebalanceCost : ℕ :=
  4 * nodeHtCost + rotLeftCost + rotRightCost + fixHtCost + 100

theorem rebalance_omeets {w : ℕ} {p : Program} {f nh fh rl rr : ℕ} {isPriv : ℕ → Bool}
    (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some (rebalance nh fh rl rr))
    (hnh : OMeets (Oracle.priv isPriv) w p nh ((nodeHtSpec.withCost fun _ _ => nodeHtCost).toOSpec Unit))
    (hfh : OMeets (Oracle.priv isPriv) w p fh (((fixHtSpec w).withCost fun _ _ => fixHtCost).toOSpec Unit))
    (hrl : OMeets (Oracle.priv isPriv) w p rl (((rotLeftSpec w).withCost fun _ _ => rotLeftCost).toOSpec Unit))
    (hrr : OMeets (Oracle.priv isPriv) w p rr (((rotRightSpec w).withCost fun _ _ => rotRightCost).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((rebalanceSpec w).withCost fun _ _ => rebalanceCost).toOSpec Unit) := by
  sep_enter ⟨k, v, l, rt, h0⟩ with hbl hbr hlr_b hrl_b hmax_lt
  have htl := hbl.ht_eq_height
  have htr := hbr.ht_eq_height
  sep_apply treeRep_node r k v l rt h0
  iterate 4 sep_step
  have hhr2 : rt.ht + 2 < 2 ^ w := by rw [htr]; omega
  sep_step
  · -- Branch 1: `hr + 2 == hl` (left-heavy by 2)
    have h1 : rt.height + 2 = l.height := by rw [← htr, ← htl]; exact hcond
    cases l with
    | nil => simp [Tree.height] at h1
    | node lk lv ll lr lh =>
      obtain ⟨hbll, hblr, hlh, hll_lr, hlr_ll⟩ := hbl
      have htll := hbll.ht_eq_height
      have htlr := hblr.ht_eq_height
      simp only [Tree.height] at h1 hmax_lt
      sep_apply treeRep_node lp lk lv ll lr lh
      iterate 4 sep_step
      sep_step
      · -- Subbranch 1a: `hll < hlr` (LR double rotation)
        have hcmp : ll.height < lr.height := by rw [← htll, ← htlr]; exact hcond_1
        cases lr with
        | nil => simp [Tree.height] at hcmp
        | node lrk lrv lrl lrr lrh =>
          obtain ⟨hblrl, hblrr, hlrh, -, -⟩ := hblr
          simp only [Tree.height] at h1 hcmp hll_lr hlr_ll
          have hll_w : ll.ht + 2 < 2 ^ w := by rw [htll]; omega
          have hlrl_w : lrl.ht + 2 < 2 ^ w := by rw [hblrl.ht_eq_height]; omega
          have hlrr_w : lrr.ht + 2 < 2 ^ w := by rw [hblrr.ht_eq_height]; omega
          sep_apply treeRep_node_intro (r := lp) (k := lk) (v := lv) (lp := lp_1) (rp := rp_1)
            (h := lh) (l := ll) (rt := .node lrk lrv lrl lrr lrh) h_1
          sep_step
          sep_step
          have hrotL_eq : rotLeftTree (.node lk lv ll (.node lrk lrv lrl lrr lrh) lh) =
              .node lrk lrv (fixHtTree (.node lk lv ll lrl 0)) lrr
                (max (fixHtTree (.node lk lv ll lrl 0)).ht lrr.ht + 1) := rfl
          have ha_w : (fixHtTree (.node lk lv ll lrl 0)).ht + 2 < 2 ^ w := by
            simp only [fixHtTree, Tree.ht_node, htll, hblrl.ht_eq_height]; omega
          have hrt_w : rt.ht + 2 < 2 ^ w := by rw [htr]; omega
          sep_apply treeRep_node_intro (r := r) (k := k) (v := v) (lp := nl) (rp := rp)
            (h := h0) (l := rotLeftTree (.node lk lv ll (.node lrk lrv lrl lrr lrh) lh)) (rt := rt) h
          rw [hrotL_eq]
          sep_run
          · simp only [rebalanceTree, hcond, ↓reduceIte, hcond_1, hrotL_eq]
          · simp [rebalanceCost]; omega
      · -- Subbranch 1b: `hlr ≤ hll` (LL single right rotation)
        have hcmp : ¬ (ll.ht < lr.ht) := by omega
        have hll_w : ll.ht + 2 < 2 ^ w := by rw [htll]; omega
        have hlr_w : lr.ht + 2 < 2 ^ w := by rw [htlr]; omega
        have hrt_w : rt.ht + 2 < 2 ^ w := by rw [htr]; omega
        sep_apply treeRep_node_intro (r := lp) (k := lk) (v := lv) (lp := lp_1) (rp := rp_1)
          (h := lh) (l := ll) (rt := lr) h_1
        sep_apply treeRep_node_intro (r := r) (k := k) (v := v) (lp := lp) (rp := rp)
          (h := h0) (l := .node lk lv ll lr lh) (rt := rt) h
        sep_run
        · simp only [rebalanceTree, hcond, ↓reduceIte, hcmp]
        · simp [rebalanceCost]; omega
  · -- Not left-heavy by 2: test `hl + 2 == hr`
    have hhl2 : l.ht + 2 < 2 ^ w := by rw [htl]; omega
    sep_step
    · -- Branch 2: `hl + 2 == hr` (right-heavy by 2)
      have h1 : rt.height + 2 ≠ l.height := by rw [← htr, ← htl]; exact hcond
      have h2 : l.height + 2 = rt.height := by rw [← htl, ← htr]; exact hcond_1
      cases rt with
      | nil => simp [Tree.height] at h2
      | node rk rv rl_t rr_t rh =>
        obtain ⟨hbrl, hbrr, hrh, hrl_rr, hrr_rl⟩ := hbr
        have htrl := hbrl.ht_eq_height
        have htrr := hbrr.ht_eq_height
        simp only [Tree.height] at h2 hmax_lt
        sep_apply treeRep_node rp rk rv rl_t rr_t rh
        iterate 4 sep_step
        sep_step
        · -- Subbranch 2a: `hrr < hrl` (RL double rotation)
          have hcmp : rr_t.height < rl_t.height := by rw [← htrr, ← htrl]; exact hcond_2
          cases rl_t with
          | nil => simp [Tree.height] at hcmp
          | node rlk rlv rll rlr rlh =>
            obtain ⟨hbrll, hbrlr, hrlh, -, -⟩ := hbrl
            simp only [Tree.height] at h2 hcmp hrl_rr hrr_rl
            have hrr_w : rr_t.ht + 2 < 2 ^ w := by rw [htrr]; omega
            have hrll_w : rll.ht + 2 < 2 ^ w := by rw [hbrll.ht_eq_height]; omega
            have hrlr_w : rlr.ht + 2 < 2 ^ w := by rw [hbrlr.ht_eq_height]; omega
            sep_apply treeRep_node_intro (r := rp) (k := rk) (v := rv) (lp := lp_1) (rp := rp_1)
              (h := rh) (l := .node rlk rlv rll rlr rlh) (rt := rr_t) h_1
            sep_step
            sep_step
            have hrotR_eq : rotRightTree (.node rk rv (.node rlk rlv rll rlr rlh) rr_t rh) =
                .node rlk rlv rll (fixHtTree (.node rk rv rlr rr_t 0))
                  (max rll.ht (fixHtTree (.node rk rv rlr rr_t 0)).ht + 1) := rfl
            have hc_w : (fixHtTree (.node rk rv rlr rr_t 0)).ht + 2 < 2 ^ w := by
              simp only [fixHtTree, Tree.ht_node, hbrlr.ht_eq_height, htrr]; omega
            have hl_w : l.ht + 2 < 2 ^ w := by rw [htl]; omega
            sep_apply treeRep_node_intro (r := r) (k := k) (v := v) (lp := lp) (rp := nr)
              (h := h0) (l := l) (rt := rotRightTree (.node rk rv (.node rlk rlv rll rlr rlh) rr_t rh)) h
            rw [hrotR_eq]
            sep_run
            · simp only [rebalanceTree, hcond, hcond_1, ↓reduceIte, hcond_2, hrotR_eq]
            · simp [rebalanceCost]; omega
        · -- Subbranch 2b: `hrl ≤ hrr` (RR single left rotation)
          have hcmp : ¬ (rr_t.ht < rl_t.ht) := by omega
          have hrl_w : rl_t.ht + 2 < 2 ^ w := by rw [htrl]; omega
          have hrr_w : rr_t.ht + 2 < 2 ^ w := by rw [htrr]; omega
          have hl_w : l.ht + 2 < 2 ^ w := by rw [htl]; omega
          sep_apply treeRep_node_intro (r := rp) (k := rk) (v := rv) (lp := lp_1) (rp := rp_1)
            (h := rh) (l := rl_t) (rt := rr_t) h_1
          sep_apply treeRep_node_intro (r := r) (k := k) (v := v) (lp := lp) (rp := rp)
            (h := h0) (l := l) (rt := .node rk rv rl_t rr_t rh) h
          sep_run
          · simp only [rebalanceTree, hcond, hcond_1, ↓reduceIte, hcmp]
          · simp [rebalanceCost]; omega
    · -- Branch 3: already balanced (`fixHt`)
      have hfx : max l.ht rt.ht + 1 < 2 ^ w := by rw [htl, htr]; omega
      sep_apply treeRep_node_intro (r := r) (k := k) (v := v) (lp := lp) (rp := rp)
        (h := h0) (l := l) (rt := rt) h
      sep_run
      · simp only [rebalanceTree, hcond, hcond_1, ↓reduceIte]
      · simp [rebalanceCost]; omega

theorem rebalance_meets {w : ℕ} {p : Program} {f nh fh rl rr : ℕ} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some (rebalance nh fh rl rr))
    (hnh : Meets w p nh (nodeHtSpec.withCost fun _ _ => nodeHtCost))
    (hfh : Meets w p fh ((fixHtSpec w).withCost fun _ _ => fixHtCost))
    (hrl : Meets w p rl ((rotLeftSpec w).withCost fun _ _ => rotLeftCost))
    (hrr : Meets w p rr ((rotRightSpec w).withCost fun _ _ => rotRightCost)) :
    Meets w p f ((rebalanceSpec w).withCost fun _ _ => rebalanceCost) :=
  meets_iff_omeets_none.mpr (rebalance_omeets hw hp
    (meets_iff_omeets_none.mp hnh) (meets_iff_omeets_none.mp hfh)
    (meets_iff_omeets_none.mp hrl) (meets_iff_omeets_none.mp hrr))

end VizingDet.BST
