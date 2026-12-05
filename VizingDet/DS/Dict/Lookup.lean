module

public import VizingDet.DS.Dict.Rep
public import WordRAM.Syntax
import Mathlib.Tactic

/-!
# Deterministic dictionary lookup (`detDictLookup`)

Looks up key `(k1, k2)` in the deterministic dictionary at handle `D`: reads `K := mem[D]`; if
`k1 < K`, reads root `mem[D + 1 + k1]` and delegates to `bstFind(root, k2)` (returning `v + 1` if
present and `0` if absent); if `k1 ≥ K`, returns `0` immediately (sound by `DictKeysLt`).

When row `k1` satisfies `DictRowBounded ds k1 κ`, its AVL tree has at most `κ + 1` keys, so the
lookup runs in `detDictLookupCost κ = detDictLookupConst * (Nat.log 2 (κ + 1) + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 VizingDet.BST

namespace VizingDet.Dict

/-- Lookup `(k1, k2)` in the deterministic dictionary at handle `D`. -/
wram_def detDictLookup (findP : ℕ) (D, k1, k2) {
  cap := mem[D]
  if k1 < cap {
    rt := mem[D + 1 + k1]
    res := findP(rt, k2)
    return res
  } else {
    return 0
  }
}

/-- Specification of `detDictLookup`: returns `findResult (fun q => ds (k1, q)) k2` (`0` if absent,
`v + 1` if `some v`) while preserving `dictRep D K ds`. -/
def detDictLookupSpec (w : ℕ) : Spec (ℕ × Vizing.DS9.DictState × ℕ) where
  pre := fun (K, ds, κ) args =>
    ⨆ (D : ℕ) (k1 : ℕ) (k2 : ℕ),
      ⌜args = [D, k1, k2] ∧ k1 % 4 < 3 ∧
        (∀ v, ds (k1, k2) = some v → v + 1 < 2 ^ w) ∧
        DictRowBounded ds k1 κ⌝ *
      dictRep D K ds
  post := fun (K, ds, _) args ret =>
    ⨆ (D : ℕ) (k1 : ℕ) (k2 : ℕ),
      ⌜args = [D, k1, k2] ∧ ret = findResult (fun q => ds (k1, q)) k2⌝ *
      dictRep D K ds

/-- Explicit multiplicative constant of `detDictLookup`. -/
def detDictLookupConst : ℕ := 2 * findConst + 30

/-- Explicit cost of `detDictLookup` when row `k1` has keys `≤ κ`. -/
def detDictLookupCost (κ : ℕ) : ℕ := detDictLookupConst * (Nat.log 2 (κ + 1) + 1)

theorem detDictLookup_omeets {w : ℕ} {p : Program} {f fd : ℕ} {isPriv : ℕ → Bool}
    (hw : 3 < 2 ^ w)
    (hp : p.procs[f]? = some (detDictLookup fd))
    (hfd : OMeets (Oracle.priv isPriv) w p fd
      (((findSpec w).withCost fun x _ => findCost x.2).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((detDictLookupSpec w).withCost fun x _ => detDictLookupCost x.2.2).toOSpec Unit) := by
  sep_enter ⟨K, ds, κ⟩ with htag hv_lt hrow
  sep_apply dictRep_eq D K ds
  have hK2 : 2 ≤ K := h
  have hkeys : DictKeysLt K ds := h_1
  have hsz_le : dictTotalSize K raw.sizes ≤ detDictPoolCap K := h_2
  sep_step
  sep_step
  · -- `k1 < K`: look up in tree `k1`
    sep_words
    have htab_bd : D + 1 + K ≤ 2 ^ w := by
      have : detDictPoolBase D K + 1 < 2 ^ w := hwords_2
      simp only [detDictPoolBase] at this; omega
    have haddr_lt : D + 1 + k1 < 2 ^ w := by omega
    sep_apply Assn.table_eq_mid hcond raw.roots
    sep_apply dictTrees_extract hcond raw.roots raw.sizes ds
    sep_apply treeAssn_size_le_of_rowBounded hrow
    have hv_lt' : ∀ v, dictCallerState ds (k1, k2) = some v → v + 1 < 2 ^ w := by
      intro v hv; rw [dictCallerState_apply_of_lt htag] at hv; exact hv_lt v hv
    sep_run
    sep_apply le_of_eq (Assn.table_eq_mid hcond raw.roots).symm
    sep_apply le_of_eq (dictTrees_extract hcond raw.roots raw.sizes ds).symm
    sep_apply dictRep_intro raw hK2 hkeys hsz_le
    sep_entail
    · have hlog := log_succ_add_one_le_of_le_succ h_3
      have hfc : findCost (raw.sizes k1) ≤ 2 * findConst * (Nat.log 2 (κ + 1) + 1) := by
        simp only [findCost]
        calc findConst * (Nat.log 2 (raw.sizes k1 + 1) + 1)
            ≤ findConst * (2 * (Nat.log 2 (κ + 1) + 1)) := Nat.mul_le_mul_left _ hlog
          _ = 2 * findConst * (Nat.log 2 (κ + 1) + 1) := by ring
      have htot_c : findCost (raw.sizes k1) + 30 ≤ detDictLookupCost κ := by
        simp only [detDictLookupCost, detDictLookupConst]
        have hpos : 1 ≤ Nat.log 2 (κ + 1) + 1 := Nat.succ_le_succ (Nat.zero_le _)
        nlinarith
      omega
    · simpa [findResult, dictCallerState_apply_of_lt (k := (k1, k2)) htag] using hres
  · -- `K ≤ k1`: absent by `DictKeysLt`
    have hge : K ≤ k1 := by omega
    have hnone : ds (k1, k2) = none := by
      have h0 := dictCallerState_eq_none_of_ge (k2 := k2) hkeys hge
      rwa [dictCallerState_apply_of_lt htag] at h0
    sep_run
    sep_apply dictRep_intro raw hK2 hkeys hsz_le
    sep_entail
    · have htot_c : 30 ≤ detDictLookupCost κ := by
        simp only [detDictLookupCost, detDictLookupConst]
        have hpos : 1 ≤ Nat.log 2 (κ + 1) + 1 := Nat.succ_le_succ (Nat.zero_le _)
        nlinarith
      omega
    · simp [findResult, hnone]

theorem detDictLookup_meetsPriv {w : ℕ} {p : Program} {f fd : ℕ} (hw : 3 < 2 ^ w)
    (hp : p.procs[f]? = some (detDictLookup fd))
    (hfd : ∀ isPriv, OMeets (Oracle.priv isPriv) w p fd
      (((findSpec w).withCost fun x _ => findCost x.2).toOSpec Unit)) :
    ∀ isPriv, OMeets (Oracle.priv isPriv) w p f
      (((detDictLookupSpec w).withCost fun x _ => detDictLookupCost x.2.2).toOSpec Unit) :=
  fun isPriv => detDictLookup_omeets hw hp (hfd isPriv)

theorem detDictLookup_meets {w : ℕ} {p : Program} {f fd : ℕ} (hw : 3 < 2 ^ w)
    (hp : p.procs[f]? = some (detDictLookup fd))
    (hfd : Meets w p fd ((findSpec w).withCost fun x _ => findCost x.2)) :
    Meets w p f ((detDictLookupSpec w).withCost fun x _ => detDictLookupCost x.2.2) :=
  meets_iff_omeets_none.mpr (detDictLookup_omeets hw hp (meets_iff_omeets_none.mp hfd))

end VizingDet.Dict
