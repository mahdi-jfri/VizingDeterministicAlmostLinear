module

public import VizingDet.DS.Dict.Rep
public import WordRAM.Syntax
import Mathlib.Tactic

/-!
# Deterministic dictionary deletion (`detDictDelete`)

Deletes `(k1, k2)` from the deterministic dictionary at handle `D`: reads `K := mem[D]`; if
`k1 < K`, computes `pool := D + 1 + K`, loads `rt := mem[D + 1 + k1]`, calls
`newRt := bstDelete(pool, rt, k2)`, stores `mem[D + 1 + k1] := newRt`, and returns `0`; if
`k1 ≥ K`, returns `0` immediately (sound by `DictKeysLt`).

When row `k1` satisfies `DictRowBounded ds k1 κ`, the deletion preserves
`dictRep D K (Function.update ds (k1, k2) none)` in
`detDictDeleteCost κ = detDictDeleteConst * (Nat.log 2 (κ + 1) + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 VizingDet.BST

namespace VizingDet.Dict

/-- Delete `(k1, k2)` from the deterministic dictionary at handle `D`. -/
wram_def detDictDelete (deleteP : ℕ) (D, k1, k2) {
  cap := mem[D]
  if k1 < cap {
    pool := D + 1 + cap
    rt := mem[D + 1 + k1]
    newRt := deleteP(pool, rt, k2)
    mem[D + 1 + k1] := newRt
    return 0
  } else {
    return 0
  }
}

/-- Specification of `detDictDelete`: removes `(k1, k2)` (for any `k1` with `k1 % 4 < 3`) and
returns `0`, preserving `dictRep`. -/
def detDictDeleteSpec : Spec (ℕ × Vizing.DS9.DictState × ℕ) where
  pre := fun (K, ds, κ) args =>
    ⨆ (D : ℕ) (k1 : ℕ) (k2 : ℕ),
      ⌜args = [D, k1, k2] ∧ k1 % 4 < 3 ∧ DictRowBounded ds k1 κ⌝ *
      dictRep D K ds
  post := fun (K, ds, _) args ret =>
    ⨆ (D : ℕ) (k1 : ℕ) (k2 : ℕ),
      ⌜args = [D, k1, k2] ∧ ret = 0⌝ *
      dictRep D K (Function.update ds (k1, k2) none)

/-- Explicit multiplicative constant of `detDictDelete`. -/
def detDictDeleteConst : ℕ := 2 * deleteConst + 50

/-- Explicit cost of `detDictDelete` when row `k1` has keys `≤ κ`. -/
def detDictDeleteCost (κ : ℕ) : ℕ := detDictDeleteConst * (Nat.log 2 (κ + 1) + 1)

theorem detDictDelete_omeets {w : ℕ} {p : Program} {f del : ℕ} {isPriv : ℕ → Bool}
    (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some (detDictDelete del))
    (hdel : OMeets (Oracle.priv isPriv) w p del
      ((deleteSpec.withCost fun x _ => deleteCost x.2.1).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      ((detDictDeleteSpec.withCost fun x _ => detDictDeleteCost x.2.2).toOSpec Unit) := by
  sep_enter ⟨K, ds, κ⟩ with htag hrow
  sep_apply dictRep_eq D K ds
  have hK2 : 2 ≤ K := h
  have hkeys : DictKeysLt K ds := h_1
  have hsz_le : dictTotalSize K raw.sizes ≤ detDictPoolCap K := h_2
  sep_step
  sep_step
  · -- `k1 < K`: delete from tree `k1`
    sep_words
    have hpool_lt : D + 1 + K < 2 ^ w := by
      have : detDictPoolBase D K + 1 < 2 ^ w := hwords_2
      simp only [detDictPoolBase] at this; omega
    have haddr_lt : D + 1 + k1 < 2 ^ w := by omega
    have hstack : 2 * Nat.log 2 (raw.sizes k1 + 1) ≤ detDictStackCap K :=
      two_mul_log_le_detDictStackCap hK2 (le_trans (dictTotalSize_get_le hcond raw.sizes) hsz_le)
    have hpool_unfold : poolAssn (detDictPoolBase D K) (detDictPoolCap K - dictTotalSize K raw.sizes)
        (detDictStackCap K) =
        poolAssn (D + 1 + K) (detDictPoolCap K - dictTotalSize K raw.sizes) (detDictStackCap K) := rfl
    sep_apply le_of_eq hpool_unfold
    sep_apply Assn.table_eq_mid hcond raw.roots
    sep_apply dictTrees_extract hcond raw.roots raw.sizes ds
    sep_apply treeAssn_size_le_of_rowBounded hrow
    by_cases hpres : (ds (k1, k2)).isSome = true
    · -- Key present: size drops by 1 and pool avail increases by 1
      have hpres_c : (dictCallerState ds (k1, k2)).isSome = true := by
        rwa [dictCallerState_apply_of_lt htag]
      sep_apply treeAssn_size_pos_of_isSome hpres_c
      sep_run
      have htot' : dictTotalSize K (Function.update raw.sizes k1 (raw.sizes k1 - 1)) =
          dictTotalSize K raw.sizes - 1 := dictTotalSize_update_sub_one hcond raw.sizes h_4
      have hget_le := dictTotalSize_get_le hcond raw.sizes
      have hpool_fold : poolAssn (D + 1 + K)
          (if (dictCallerState ds (k1, k2)).isSome then detDictPoolCap K - dictTotalSize K raw.sizes + 1
            else detDictPoolCap K - dictTotalSize K raw.sizes) (detDictStackCap K) =
          poolAssn (detDictPoolBase D K)
            (detDictPoolCap K - dictTotalSize K (Function.update raw.sizes k1 (raw.sizes k1 - 1)))
            (detDictStackCap K) := by
        simp only [hpres_c, ↓reduceIte, htot', detDictPoolBase]
        congr 1; omega
      have htree_fold : treeAssn newRt
          (Function.update (fun k2 => dictCallerState ds (k1, k2)) k2 none)
          (if (dictCallerState ds (k1, k2)).isSome then raw.sizes k1 - 1 else raw.sizes k1) =
          treeAssn newRt (Function.update (fun k2 => dictCallerState ds (k1, k2)) k2 none)
            (raw.sizes k1 - 1) := by
        simp only [hpres_c, ↓reduceIte]
      sep_apply le_of_eq hpool_fold
      sep_apply le_of_eq htree_fold
      sep_apply le_of_eq (Assn.table_update hcond raw.roots newRt)
      sep_apply le_of_eq (dictTrees_update hcond htag raw.roots raw.sizes ds newRt (raw.sizes k1 - 1) none)
      sep_apply dictRep_intro
        ⟨Function.update raw.roots k1 newRt, Function.update raw.sizes k1 (raw.sizes k1 - 1)⟩
        hK2 (dictKeysLt_update_none hkeys) (by rw [htot']; omega)
      sep_entail
      have hlog := log_succ_add_one_le_of_le_succ h_3
      have hdc : deleteCost (raw.sizes k1) ≤ 2 * deleteConst * (Nat.log 2 (κ + 1) + 1) := by
        simp only [deleteCost]
        calc deleteConst * (Nat.log 2 (raw.sizes k1 + 1) + 1)
            ≤ deleteConst * (2 * (Nat.log 2 (κ + 1) + 1)) := Nat.mul_le_mul_left _ hlog
          _ = 2 * deleteConst * (Nat.log 2 (κ + 1) + 1) := by ring
      have htot_c : deleteCost (raw.sizes k1) + 50 ≤ detDictDeleteCost κ := by
        simp only [detDictDeleteCost, detDictDeleteConst]
        have hpos : 1 ≤ Nat.log 2 (κ + 1) + 1 := Nat.succ_le_succ (Nat.zero_le _)
        nlinarith
      omega
    · -- Key absent: size and pool avail unchanged
      have hnone : ds (k1, k2) = none := Option.not_isSome_iff_eq_none.mp hpres
      have hpres_c : (dictCallerState ds (k1, k2)).isSome = false := by
        rw [dictCallerState_apply_of_lt htag, hnone]; rfl
      sep_run
      have htot' : dictTotalSize K (Function.update raw.sizes k1 (raw.sizes k1)) =
          dictTotalSize K raw.sizes := dictTotalSize_update_same hcond raw.sizes
      have hpool_fold : poolAssn (D + 1 + K)
          (if (dictCallerState ds (k1, k2)).isSome then detDictPoolCap K - dictTotalSize K raw.sizes + 1
            else detDictPoolCap K - dictTotalSize K raw.sizes) (detDictStackCap K) =
          poolAssn (detDictPoolBase D K)
            (detDictPoolCap K - dictTotalSize K (Function.update raw.sizes k1 (raw.sizes k1)))
            (detDictStackCap K) := by
        simp only [hpres_c, Bool.false_eq_true, ↓reduceIte, htot', detDictPoolBase]
      have htree_fold : treeAssn newRt
          (Function.update (fun k2 => dictCallerState ds (k1, k2)) k2 none)
          (if (dictCallerState ds (k1, k2)).isSome then raw.sizes k1 - 1 else raw.sizes k1) =
          treeAssn newRt (Function.update (fun k2 => dictCallerState ds (k1, k2)) k2 none)
            (raw.sizes k1) := by
        simp only [hpres_c, Bool.false_eq_true, ↓reduceIte]
      sep_apply le_of_eq hpool_fold
      sep_apply le_of_eq htree_fold
      sep_apply le_of_eq (Assn.table_update hcond raw.roots newRt)
      sep_apply le_of_eq (dictTrees_update hcond htag raw.roots raw.sizes ds newRt (raw.sizes k1) none)
      sep_apply dictRep_intro
        ⟨Function.update raw.roots k1 newRt, Function.update raw.sizes k1 (raw.sizes k1)⟩
        hK2 (dictKeysLt_update_none hkeys) (by rw [htot']; exact hsz_le)
      sep_entail
      have hlog := log_succ_add_one_le_of_le_succ h_3
      have hdc : deleteCost (raw.sizes k1) ≤ 2 * deleteConst * (Nat.log 2 (κ + 1) + 1) := by
        simp only [deleteCost]
        calc deleteConst * (Nat.log 2 (raw.sizes k1 + 1) + 1)
            ≤ deleteConst * (2 * (Nat.log 2 (κ + 1) + 1)) := Nat.mul_le_mul_left _ hlog
          _ = 2 * deleteConst * (Nat.log 2 (κ + 1) + 1) := by ring
      have htot_c : deleteCost (raw.sizes k1) + 50 ≤ detDictDeleteCost κ := by
        simp only [detDictDeleteCost, detDictDeleteConst]
        have hpos : 1 ≤ Nat.log 2 (κ + 1) + 1 := Nat.succ_le_succ (Nat.zero_le _)
        nlinarith
      omega
  · -- `K ≤ k1`: no-op, sound by `DictKeysLt`
    have hge : K ≤ k1 := by omega
    have hcs : dictCallerState (Function.update ds (k1, k2) none) = dictCallerState ds :=
      dictCallerState_update_none_of_ge hkeys hge
    have htrees_eq : dictTrees K raw.roots raw.sizes ds =
        dictTrees K raw.roots raw.sizes (Function.update ds (k1, k2) none) := by
      unfold dictTrees; rw [hcs]
    sep_run
    sep_apply le_of_eq htrees_eq
    sep_apply dictRep_intro raw hK2 (dictKeysLt_update_none hkeys) hsz_le
    sep_entail
    have htot_c : 50 ≤ detDictDeleteCost κ := by
      simp only [detDictDeleteCost, detDictDeleteConst]
      have hpos : 1 ≤ Nat.log 2 (κ + 1) + 1 := Nat.succ_le_succ (Nat.zero_le _)
      nlinarith
    omega

theorem detDictDelete_meetsPriv {w : ℕ} {p : Program} {f del : ℕ} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some (detDictDelete del))
    (hdel : ∀ isPriv, OMeets (Oracle.priv isPriv) w p del
      ((deleteSpec.withCost fun x _ => deleteCost x.2.1).toOSpec Unit)) :
    ∀ isPriv, OMeets (Oracle.priv isPriv) w p f
      ((detDictDeleteSpec.withCost fun x _ => detDictDeleteCost x.2.2).toOSpec Unit) :=
  fun isPriv => detDictDelete_omeets hw hp (hdel isPriv)

theorem detDictDelete_meets {w : ℕ} {p : Program} {f del : ℕ} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some (detDictDelete del))
    (hdel : Meets w p del (deleteSpec.withCost fun x _ => deleteCost x.2.1)) :
    Meets w p f (detDictDeleteSpec.withCost fun x _ => detDictDeleteCost x.2.2) :=
  meets_iff_omeets_none.mpr (detDictDelete_omeets hw hp (meets_iff_omeets_none.mp hdel))

end VizingDet.Dict
