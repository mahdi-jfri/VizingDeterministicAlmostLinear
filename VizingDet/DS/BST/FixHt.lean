module

public import VizingDet.DS.BST.NodeHt

/-!
# Recomputing a node's height field (`fixHt`)

Updates `mem[r + 4]` to `max l.ht r.ht + 1` on a non-empty tree node rooted at `r`, matching
`fixHtTree`, in `O(1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace VizingDet.BST

/-- Recompute and store `mem[r + 4] := max(ht(left), ht(right)) + 1`. -/
wram_def fixHt (nodeHt : ℕ) (r) {
  l := mem[r + 2]
  r_ch := mem[r + 3]
  hl := nodeHt(l)
  hr := nodeHt(r_ch)
  h := hl
  if h < hr {
    h := hr
  }
  mem[r + 4] := h + 1
  return h + 1
}

/-- Specification of `fixHt`: updates the root height field of `t = .node k v l rt h0` to
`max l.ht rt.ht + 1`, returning the new height. -/
def fixHtSpec (w : ℕ) : Spec (ℕ × ℕ × Tree × Tree × ℕ) where
  pre := fun (k, v, l, rt, h0) args =>
    ⨆ (r : ℕ), ⌜args = [r] ∧ max l.ht rt.ht + 1 < 2 ^ w⌝ * treeRep r (.node k v l rt h0)
  post := fun (k, v, l, rt, h0) args ret =>
    ⨆ (r : ℕ), ⌜args = [r] ∧ ret = max l.ht rt.ht + 1⌝ *
      treeRep r (fixHtTree (.node k v l rt h0))

/-- Explicit cost of `fixHt` given `nodeHtCost`. -/
def fixHtCost : ℕ := 2 * nodeHtCost + 45

theorem fixHt_omeets {w : ℕ} {p : Program} {f nh : ℕ} {isPriv : ℕ → Bool} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some (fixHt nh))
    (hnh : OMeets (Oracle.priv isPriv) w p nh ((nodeHtSpec.withCost fun _ _ => nodeHtCost).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((fixHtSpec w).withCost fun _ _ => fixHtCost).toOSpec Unit) := by
  sep_enter ⟨k, v, l, rt, h0⟩
  sep_apply treeRep_node r k v l rt h0
  sep_run
  · -- `hl < hr`
    have hmax : max l.ht rt.ht = rt.ht := max_eq_right (by omega)
    sep_apply treeRep_node_intro (r := r) (k := k) (v := v) (lp := lp) (rp := rp)
      (h := rt.ht + 1) (l := l) (rt := rt) h_1
    rw [fixHtTree, hmax]
    sep_entail
    simp [fixHtCost]; omega
  · -- `hr ≤ hl`
    have hmax : max l.ht rt.ht = l.ht := max_eq_left (by omega)
    sep_apply treeRep_node_intro (r := r) (k := k) (v := v) (lp := lp) (rp := rp)
      (h := l.ht + 1) (l := l) (rt := rt) h_1
    rw [fixHtTree, hmax]
    sep_entail
    simp [fixHtCost]; omega

theorem fixHt_meets {w : ℕ} {p : Program} {f nh : ℕ} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some (fixHt nh))
    (hnh : Meets w p nh (nodeHtSpec.withCost fun _ _ => nodeHtCost)) :
    Meets w p f ((fixHtSpec w).withCost fun _ _ => fixHtCost) :=
  meets_iff_omeets_none.mpr (fixHt_omeets hw hp (meets_iff_omeets_none.mp hnh))

end VizingDet.BST
