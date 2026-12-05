module

public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.OracleSpec
public import WordRAM.Sep.Tactic
public import WordRAM.Syntax

/-!
# Deterministic dictionary clear (`detDictClear`)

Trivial `O(1)` no-op procedure matching the `rdictClear(D)` slot of `Vizing.DS9.RDictProcs`. The algorithm
opens the dictionary once per run and never calls clear (`hNoClear`), so `detDictClear` simply
returns `0`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace VizingDet.Dict

/-- No-op procedure for the `rdictClear(D)` slot of `RDictProcs`; returns `0`. -/
wram_def detDictClear (D) {
  return 0
}

/-- Specification of `detDictClear`. -/
def detDictClearSpec : Spec Unit where
  pre := fun _ args => ⨆ (D : ℕ), ⌜args = [D]⌝
  post := fun _ args ret => ⨆ (D : ℕ), ⌜args = [D] ∧ ret = 0⌝

/-- Explicit cost of `detDictClear`. -/
def detDictClearCost : ℕ := 10

theorem detDictClear_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some detDictClear) :
    ∀ isPriv, OMeets (Oracle.priv isPriv) w p f
      ((detDictClearSpec.withCost fun _ _ => detDictClearCost).toOSpec Unit) := by
  intro isPriv
  sep_enter _
  sep_run
  simp [detDictClearCost]

theorem detDictClear_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some detDictClear) :
    Meets w p f (detDictClearSpec.withCost fun _ _ => detDictClearCost) :=
  meets_iff_omeets_none.mpr (detDictClear_meetsPriv hp (fun _ => false))

end VizingDet.Dict
