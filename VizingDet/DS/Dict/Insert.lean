module

public import VizingDet.DS.Dict.Rep
public import WordRAM.Syntax
import Mathlib.Tactic

/-!
# Deterministic dictionary insertion (`detDictInsert`)

Inserts `(k1, k2) ↦ v` into the deterministic dictionary at handle `D`: reads `K := mem[D]`; when
`k1 < K`, computes `pool := D + 1 + K`, loads `rt := mem[D + 1 + k1]`, calls
`newRt := bstInsert(pool, rt, k2, v)`, stores `mem[D + 1 + k1] := newRt`, and returns `0`.

When row `k1` satisfies `DictRowBounded ds k1 κ` and total live caller keys after insertion stay
at most `K / 2` (`LiveCallerCardLe`), the insertion preserves `dictRep D K (Function.update ds
(k1, k2) (some v))` in `detDictInsertCost κ = detDictInsertConst * (Nat.log 2 (κ + 1) + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 VizingDet.BST

namespace VizingDet.Dict

/-- Insert `(k1, k2) ↦ v` into the deterministic dictionary at handle `D`. -/
wram_def detDictInsert (insertP : ℕ) (D, k1, k2, v) {
  cap := mem[D]
  if k1 < cap {
    pool := D + 1 + cap
    rt := mem[D + 1 + k1]
    newRt := insertP(pool, rt, k2, v)
    mem[D + 1 + k1] := newRt
    return 0
  } else {
    return 0
  }
}

/-- Specification of `detDictInsert`: maps `(k1, k2) ↦ some v` (requiring `k1 < K`, `k1 % 4 < 3`,
row bound `κ`, and at most `K / 2` live caller keys after the update) and returns `0`. -/
def detDictInsertSpec : Spec (ℕ × Vizing.DS9.DictState × ℕ) where
  pre := fun (K, ds, κ) args =>
    ⨆ (D : ℕ) (k1 : ℕ) (k2 : ℕ) (v : ℕ),
      ⌜args = [D, k1, k2, v] ∧ k1 % 4 < 3 ∧ k1 < K ∧
        DictRowBounded ds k1 κ ∧
        LiveCallerCardLe (Function.update ds (k1, k2) (some v)) (K / 2)⌝ *
      dictRep D K ds
  post := fun (K, ds, _) args ret =>
    ⨆ (D : ℕ) (k1 : ℕ) (k2 : ℕ) (v : ℕ),
      ⌜args = [D, k1, k2, v] ∧ ret = 0⌝ *
      dictRep D K (Function.update ds (k1, k2) (some v))

/-- Explicit multiplicative constant of `detDictInsert`. -/
def detDictInsertConst : ℕ := 2 * insertConst + 50

/-- Explicit cost of `detDictInsert` when row `k1` has keys `≤ κ`. -/
def detDictInsertCost (κ : ℕ) : ℕ := detDictInsertConst * (Nat.log 2 (κ + 1) + 1)

theorem detDictInsert_omeets {w : ℕ} {p : Program} {f ins : ℕ} {isPriv : ℕ → Bool}
    (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some (detDictInsert ins))
    (hins : OMeets (Oracle.priv isPriv) w p ins
      ((insertSpec.withCost fun x _ => insertCost x.2.1).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      ((detDictInsertSpec.withCost fun x _ => detDictInsertCost x.2.2).toOSpec Unit) := by
  sep_enter ⟨K, ds, κ⟩ with htag hk1 hrow hlive
  sep_apply dictRep_eq D K ds
  have hK2 : 2 ≤ K := h
  have hkeys : DictKeysLt K ds := h_1
  have hsz_le : dictTotalSize K raw.sizes ≤ detDictPoolCap K := h_2
  sep_step
  sep_step
  · -- `k1 < K`
    sep_words
    have hpool_lt : D + 1 + K < 2 ^ w := by
      have : detDictPoolBase D K + 1 < 2 ^ w := hwords_2
      simp only [detDictPoolBase] at this; omega
    have haddr_lt : D + 1 + k1 < 2 ^ w := by omega
    have hstack : 2 * Nat.log 2 (raw.sizes k1 + 1) ≤ detDictStackCap K :=
      two_mul_log_le_detDictStackCap hK2 (le_trans (dictTotalSize_get_le hk1 raw.sizes) hsz_le)
    have hpool_unfold : poolAssn (detDictPoolBase D K) (detDictPoolCap K - dictTotalSize K raw.sizes)
        (detDictStackCap K) =
        poolAssn (D + 1 + K) (detDictPoolCap K - dictTotalSize K raw.sizes) (detDictStackCap K) := rfl
    sep_apply le_of_eq hpool_unfold
    by_cases hpres : (ds (k1, k2)).isSome = true
    · -- Key already present: no new node needed
      have hpres_c : (dictCallerState ds (k1, k2)).isSome = true := by
        rwa [dictCallerState_apply_of_lt htag]
      have hav_req : dictCallerState ds (k1, k2) = none →
          1 ≤ detDictPoolCap K - dictTotalSize K raw.sizes := fun hnone => by
        rw [hnone] at hpres_c; cases hpres_c
      sep_apply Assn.table_eq_mid hk1 raw.roots
      sep_apply dictTrees_extract hk1 raw.roots raw.sizes ds
      sep_apply treeAssn_size_le_of_rowBounded hrow
      sep_run
      have htot' : dictTotalSize K (Function.update raw.sizes k1 (raw.sizes k1)) =
          dictTotalSize K raw.sizes := dictTotalSize_update_same hk1 raw.sizes
      have hpool_fold : poolAssn (D + 1 + K)
          (if (dictCallerState ds (k1, k2)).isSome then detDictPoolCap K - dictTotalSize K raw.sizes
            else detDictPoolCap K - dictTotalSize K raw.sizes - 1) (detDictStackCap K) =
          poolAssn (detDictPoolBase D K)
            (detDictPoolCap K - dictTotalSize K (Function.update raw.sizes k1 (raw.sizes k1)))
            (detDictStackCap K) := by
        simp only [hpres_c, ↓reduceIte, htot', detDictPoolBase]
      have htree_fold : treeAssn newRt
          (Function.update (fun k2 => dictCallerState ds (k1, k2)) k2 (some v))
          (if (dictCallerState ds (k1, k2)).isSome then raw.sizes k1 else raw.sizes k1 + 1) =
          treeAssn newRt (Function.update (fun k2 => dictCallerState ds (k1, k2)) k2 (some v))
            (raw.sizes k1) := by
        simp only [hpres_c, ↓reduceIte]
      sep_apply le_of_eq hpool_fold
      sep_apply le_of_eq htree_fold
      sep_apply le_of_eq (Assn.table_update hk1 raw.roots newRt)
      sep_apply le_of_eq (dictTrees_update hk1 htag raw.roots raw.sizes ds newRt (raw.sizes k1) (some v))
      sep_apply dictRep_intro
        ⟨Function.update raw.roots k1 newRt, Function.update raw.sizes k1 (raw.sizes k1)⟩
        hK2 (dictKeysLt_update_some hkeys hk1) (by rw [htot']; exact hsz_le)
      sep_entail
      have hlog := log_succ_add_one_le_of_le_succ h_3
      have hic : insertCost (raw.sizes k1) ≤ 2 * insertConst * (Nat.log 2 (κ + 1) + 1) := by
        simp only [insertCost]
        calc insertConst * (Nat.log 2 (raw.sizes k1 + 1) + 1)
            ≤ insertConst * (2 * (Nat.log 2 (κ + 1) + 1)) := Nat.mul_le_mul_left _ hlog
          _ = 2 * insertConst * (Nat.log 2 (κ + 1) + 1) := by ring
      have htot_c : insertCost (raw.sizes k1) + 50 ≤ detDictInsertCost κ := by
        simp only [detDictInsertCost, detDictInsertConst]
        have hpos : 1 ≤ Nat.log 2 (κ + 1) + 1 := Nat.succ_le_succ (Nat.zero_le _)
        nlinarith
      omega
    · -- Fresh key: extract `dictTotalSize < detDictPoolCap K` from `hlive`
      have hnone : ds (k1, k2) = none := Option.not_isSome_iff_eq_none.mp hpres
      have hpres_c : (dictCallerState ds (k1, k2)).isSome = false := by
        rw [dictCallerState_apply_of_lt htag, hnone]; rfl
      sep_apply dictTrees_totalSize_lt_of_liveCallerCardLe htag hnone hlive
      have hav_req : dictCallerState ds (k1, k2) = none →
          1 ≤ detDictPoolCap K - dictTotalSize K raw.sizes := fun _ => by omega
      sep_apply Assn.table_eq_mid hk1 raw.roots
      sep_apply dictTrees_extract hk1 raw.roots raw.sizes ds
      sep_apply treeAssn_size_le_of_rowBounded hrow
      sep_run
      have htot' : dictTotalSize K (Function.update raw.sizes k1 (raw.sizes k1 + 1)) =
          dictTotalSize K raw.sizes + 1 := dictTotalSize_update_add_one hk1 raw.sizes
      have hpool_fold : poolAssn (D + 1 + K)
          (if (dictCallerState ds (k1, k2)).isSome then detDictPoolCap K - dictTotalSize K raw.sizes
            else detDictPoolCap K - dictTotalSize K raw.sizes - 1) (detDictStackCap K) =
          poolAssn (detDictPoolBase D K)
            (detDictPoolCap K - dictTotalSize K (Function.update raw.sizes k1 (raw.sizes k1 + 1)))
            (detDictStackCap K) := by
        simp only [hpres_c, Bool.false_eq_true, ↓reduceIte, htot', detDictPoolBase]
        congr 1
      have htree_fold : treeAssn newRt
          (Function.update (fun k2 => dictCallerState ds (k1, k2)) k2 (some v))
          (if (dictCallerState ds (k1, k2)).isSome then raw.sizes k1 else raw.sizes k1 + 1) =
          treeAssn newRt (Function.update (fun k2 => dictCallerState ds (k1, k2)) k2 (some v))
            (raw.sizes k1 + 1) := by
        simp only [hpres_c, Bool.false_eq_true, ↓reduceIte]
      sep_apply le_of_eq hpool_fold
      sep_apply le_of_eq htree_fold
      sep_apply le_of_eq (Assn.table_update hk1 raw.roots newRt)
      sep_apply le_of_eq (dictTrees_update hk1 htag raw.roots raw.sizes ds newRt (raw.sizes k1 + 1) (some v))
      sep_apply dictRep_intro
        ⟨Function.update raw.roots k1 newRt, Function.update raw.sizes k1 (raw.sizes k1 + 1)⟩
        hK2 (dictKeysLt_update_some hkeys hk1) (by rw [htot']; omega)
      sep_entail
      have hlog := log_succ_add_one_le_of_le_succ h_4
      have hic : insertCost (raw.sizes k1) ≤ 2 * insertConst * (Nat.log 2 (κ + 1) + 1) := by
        simp only [insertCost]
        calc insertConst * (Nat.log 2 (raw.sizes k1 + 1) + 1)
            ≤ insertConst * (2 * (Nat.log 2 (κ + 1) + 1)) := Nat.mul_le_mul_left _ hlog
          _ = 2 * insertConst * (Nat.log 2 (κ + 1) + 1) := by ring
      have htot_c : insertCost (raw.sizes k1) + 50 ≤ detDictInsertCost κ := by
        simp only [detDictInsertCost, detDictInsertConst]
        have hpos : 1 ≤ Nat.log 2 (κ + 1) + 1 := Nat.succ_le_succ (Nat.zero_le _)
        nlinarith
      omega

theorem detDictInsert_meetsPriv {w : ℕ} {p : Program} {f ins : ℕ} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some (detDictInsert ins))
    (hins : ∀ isPriv, OMeets (Oracle.priv isPriv) w p ins
      ((insertSpec.withCost fun x _ => insertCost x.2.1).toOSpec Unit)) :
    ∀ isPriv, OMeets (Oracle.priv isPriv) w p f
      ((detDictInsertSpec.withCost fun x _ => detDictInsertCost x.2.2).toOSpec Unit) :=
  fun isPriv => detDictInsert_omeets hw hp (hins isPriv)

theorem detDictInsert_meets {w : ℕ} {p : Program} {f ins : ℕ} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some (detDictInsert ins))
    (hins : Meets w p ins (insertSpec.withCost fun x _ => insertCost x.2.1)) :
    Meets w p f (detDictInsertSpec.withCost fun x _ => detDictInsertCost x.2.2) :=
  meets_iff_omeets_none.mpr (detDictInsert_omeets hw hp (meets_iff_omeets_none.mp hins))

end VizingDet.Dict
