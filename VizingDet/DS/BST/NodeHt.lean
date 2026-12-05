module

public import VizingDet.DS.BST.Rep
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.OracleSpec
public import WordRAM.Syntax

/-!
# Node height lookup (`nodeHt`)

Reads the stored height field `t.ht` of a tree rooted at `r` (`0` when `r = 0`, else `mem[r + 4]`)
in `O(1)` steps without modifying memory.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace VizingDet.BST

/-- Return the stored height of the tree rooted at `r` (`0` if `r = 0`). -/
wram_def nodeHt (r) {
  if r {
    return mem[r + 4]
  } else {
    return 0
  }
}

/-- Specification of `nodeHt`: returns `t.ht` while keeping `treeRep r t` unchanged. -/
def nodeHtSpec : Spec Tree where
  pre t args := ⨆ (r : ℕ), ⌜args = [r]⌝ * treeRep r t
  post t args v := ⨆ (r : ℕ), ⌜args = [r] ∧ v = t.ht⌝ * treeRep r t

/-- Explicit cost of `nodeHt`. -/
def nodeHtCost : ℕ := 12

theorem nodeHt_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some nodeHt) :
    ∀ isPriv, OMeets (Oracle.priv isPriv) w p f ((nodeHtSpec.withCost fun _ _ => nodeHtCost).toOSpec Unit) := by
  intro isPriv
  sep_enter t
  sep_step
  · cases t with
    | nil =>
      sep_apply treeRep_nil_contra hcond
      exact False.elim h
    | node k v l rt h =>
      sep_apply treeRep_node r k v l rt h
      sep_run
      sep_apply treeRep_node_intro (k := k) (v := v) (lp := lp) (rp := rp) (h := h) (l := l) (rt := rt) hcond
      sep_entail
      simp [nodeHtCost]
  · subst hcond
    sep_apply treeRep_zero_le
    subst h
    sep_run
    rw [treeRep_nil]
    sep_entail
    simp [nodeHtCost]

theorem nodeHt_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some nodeHt) :
    Meets w p f (nodeHtSpec.withCost fun _ _ => nodeHtCost) :=
  meets_iff_omeets_none.mpr (nodeHt_meetsPriv hw hp (fun _ => false))

end VizingDet.BST
