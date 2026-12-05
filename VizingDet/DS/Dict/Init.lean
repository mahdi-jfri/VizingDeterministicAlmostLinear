module

public import VizingDet.DS.Dict.Rep
public import WordRAM.Syntax
import Mathlib.Tactic

/-!
# Deterministic dictionary initialization (`detDictInit`)

Initializes the deterministic dictionary in private memory `[D, D + detDictMemSize K)` in `O(1)`
steps: writes the capacity `K` to the header cell `D`, initializes the shared AVL node pool at
`D + 1 + K` with path-stack capacity `2 * K` via `bstPoolInit`, and returns `0`.

The `K`-word root table at `[D + 1, D + 1 + K)` starts zeroed from initial memory and is never
zeroed by `detDictInit`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 VizingDet.BST

namespace VizingDet.Dict

/-- Initialize the deterministic dictionary at handle `D` with capacity `K` (ignoring `bWord`). -/
wram_def detDictInit (poolInitP : ℕ) (D, K, bWord) {
  mem[D] := K
  pool := D + 1 + K
  stackCap := 2 * K
  d := poolInitP(pool, stackCap)
  return 0
}

/-- Specification of `detDictInit`: converts a zeroed private region `Assn.free D (detDictMemSize K)`
(with `2 ≤ K`) into `dictRep D K (dictSeed cb (dictOpenState D K bWord))` and returns `0`. -/
def detDictInitSpec : Spec (ℕ × ℕ × Option ℕ) where
  pre := fun (K, bWord, _) args =>
    ⨆ (D : ℕ), ⌜args = [D, K, bWord] ∧ 2 ≤ K⌝ * Assn.free D (detDictMemSize K)
  post := fun (K, bWord, cb) args ret =>
    ⨆ (D : ℕ), ⌜args = [D, K, bWord] ∧ ret = 0⌝ *
      dictRep D K (dictSeed cb (dictOpenState D K bWord))

/-- Explicit cost of `detDictInit`. -/
def detDictInitCost : ℕ := poolInitCost + 30

theorem detDictInit_omeets {w : ℕ} {p : Program} {f pi : ℕ} {isPriv : ℕ → Bool}
    (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (detDictInit pi))
    (hpi : OMeets (Oracle.priv isPriv) w p pi
      ((poolInitSpec.withCost fun _ _ => poolInitCost).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      ((detDictInitSpec.withCost fun _ _ => detDictInitCost).toOSpec Unit) := by
  sep_enter ⟨K, bWord, cb⟩ with hK2
  sep_apply free_split_detDict D K bWord cb
  sep_words
  have hpool_bd : detDictPoolBase D K + poolRegionSize (detDictPoolCap K) (detDictStackCap K) ≤ 2 ^ w :=
    hwords_2 (by simp [poolRegionSize])
  have hpool_lt : D + 1 + K < 2 ^ w := by
    simp only [detDictPoolBase, poolRegionSize] at hpool_bd; omega
  have h2K_lt : 2 * K < 2 ^ w := by
    simp only [detDictPoolBase, poolRegionSize, detDictStackCap] at hpool_bd; omega
  have hblk_unfold : Assn.block (detDictPoolBase D K) (poolRegionSize (detDictPoolCap K) (detDictStackCap K)) =
      Assn.block (D + 1 + K) (poolRegionSize (detDictPoolCap K) (2 * K)) := rfl
  sep_apply le_of_eq hblk_unfold
  sep_run
  have htot : dictTotalSize K (fun _ => 0) = 0 := by simp [dictTotalSize]
  have hsz_le : dictTotalSize K (fun _ => 0) ≤ detDictPoolCap K := by rw [htot]; omega
  have hsub : detDictPoolCap K - dictTotalSize K (fun _ => 0) = detDictPoolCap K := by
    rw [htot, Nat.sub_zero]
  have hpool_eq : poolAssn (D + 1 + K) (detDictPoolCap K) (2 * K) =
      poolAssn (detDictPoolBase D K) (detDictPoolCap K - dictTotalSize K (fun _ => 0)) (detDictStackCap K) := by
    rw [hsub]; rfl
  sep_apply le_of_eq hpool_eq
  sep_apply dictRep_intro (D := D) (K := K) (ds := dictSeed cb (dictOpenState D K bWord))
    ⟨fun _ => 0, fun _ => 0⟩ hK2 (dictKeysLt_seed cb D K bWord) hsz_le
  sep_entail
  simp [detDictInitCost]; omega

theorem detDictInit_meetsPriv {w : ℕ} {p : Program} {f pi : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (detDictInit pi))
    (hpi : ∀ isPriv, OMeets (Oracle.priv isPriv) w p pi
      ((poolInitSpec.withCost fun _ _ => poolInitCost).toOSpec Unit)) :
    ∀ isPriv, OMeets (Oracle.priv isPriv) w p f
      ((detDictInitSpec.withCost fun _ _ => detDictInitCost).toOSpec Unit) :=
  fun isPriv => detDictInit_omeets hw hp (hpi isPriv)

theorem detDictInit_meets {w : ℕ} {p : Program} {f pi : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some (detDictInit pi))
    (hpi : Meets w p pi (poolInitSpec.withCost fun _ _ => poolInitCost)) :
    Meets w p f (detDictInitSpec.withCost fun _ _ => detDictInitCost) :=
  meets_iff_omeets_none.mpr (detDictInit_omeets hw hp (meets_iff_omeets_none.mp hpi))

end VizingDet.Dict
