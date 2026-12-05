module

public import VizingDet.DS.Dict.Init
public import VizingDet.DS.Dict.Lookup
public import VizingDet.DS.Dict.Insert
public import VizingDet.DS.Dict.Delete
public import VizingDet.DS.Dict.Clear
public import Vizing.Prob.DictFrame
public import Vizing.Prob.OracleLog
import Mathlib.Tactic

/-!
# Whole-sequence execution (`ExecDictSeq`) for the deterministic dictionary

Connects the per-operation `Oracle.priv` separation-logic specifications of `detDictInit`,
`detDictLookup`, `detDictInsert`, `detDictDelete`, and `detDictClear` to
`Vizing.ExecDictSeq w p isPriv (rdictModel w dp isPriv)` via `Vizing.ExecDictSeq.step_of_omeets_priv`
(`Vizing/Prob/DictFrame.lean`).

Main theorems:
* `detDict_execDictSeq` (`detDict_execDictSeq_of_mem`): for any operation sequence `ops` accepted by
  `rdictModel w dp isPriv` from a closed state (`ds₀ (3, 0) = none`) with `dp.colorBound = some κ`,
  no `dp.fClear` calls, and `OpsKeysInCap dp ops`, the real dictionary procedures execute `ops`
  deterministically (for every random tape `ωH : ℕ → Bool`) from any initial memory that is zero on
  `isPriv` and word-bounded, with total step count at most
  `detDictOpConst * ops.length * (Nat.log 2 (κ + 1) + 1)`.
* `opsKeysInCap_of_modelAccepts`, `detDict_execDictSeq_of_mem_keyBound`, and
  `detDict_execDictSeq_of_keyBound`: when `dp.keyBound = some B`, `OpsKeysInCap dp ops` is derived
  automatically from `ModelAccepts` via `rdictModel_accepts_dictKeysBounded` and
  `dictKeysBounded_seed`, removing the `OpsKeysInCap` hypothesis.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.BST

namespace VizingDet.Dict

/-! ### Placed deterministic-dictionary specification bundle -/

/-- The five deterministic dictionary procedures meet their `Oracle.priv (fun a => !isPriv a)`
specifications at the indices of `dp`, with `dp.Distinct` and `dp.memSize = detDictMemSize`. -/
structure DetDictSpecs (w : ℕ) (p : Program) (dp : RDictProcs) (isPriv : ℕ → Bool) : Prop where
  hDistinct : dp.Distinct
  hMemSize : dp.memSize = detDictMemSize
  hInit : OMeets (Oracle.priv fun a => !isPriv a) w p dp.fInit
    ((detDictInitSpec.withCost fun _ _ => detDictInitCost).toOSpec Unit)
  hLookup : OMeets (Oracle.priv fun a => !isPriv a) w p dp.fLookup
    (((detDictLookupSpec w).withCost fun x _ => detDictLookupCost x.2.2).toOSpec Unit)
  hInsert : OMeets (Oracle.priv fun a => !isPriv a) w p dp.fInsert
    ((detDictInsertSpec.withCost fun x _ => detDictInsertCost x.2.2).toOSpec Unit)
  hDelete : OMeets (Oracle.priv fun a => !isPriv a) w p dp.fDelete
    ((detDictDeleteSpec.withCost fun x _ => detDictDeleteCost x.2.2).toOSpec Unit)
  hClear : OMeets (Oracle.priv fun a => !isPriv a) w p dp.fClear
    ((detDictClearSpec.withCost fun _ _ => detDictClearCost).toOSpec Unit)

/-- Uniform per-operation multiplicative cost constant across all five dictionary procedures. -/
def detDictOpConst : ℕ :=
  max detDictInitCost (max detDictLookupConst (max detDictInsertConst detDictDeleteConst))

/-- Total step budget for executing `nOps` dictionary operations with color bound `κ`. -/
def detDictSeqCost (κ nOps : ℕ) : ℕ :=
  detDictOpConst * nOps * (Nat.log 2 (κ + 1) + 1)

theorem detDictOpConst_eq : detDictOpConst = 4390 := by
  decide

private theorem detDictInitCost_le (κ : ℕ) :
    detDictInitCost ≤ detDictOpConst * (Nat.log 2 (κ + 1) + 1) := by
  have h1 : detDictInitCost ≤ detDictOpConst := le_max_left _ _
  have hpos : 1 ≤ Nat.log 2 (κ + 1) + 1 := Nat.succ_le_succ (Nat.zero_le _)
  nlinarith

private theorem detDictLookupCost_le (κ : ℕ) :
    detDictLookupCost κ ≤ detDictOpConst * (Nat.log 2 (κ + 1) + 1) := by
  have h1 : detDictLookupConst ≤ detDictOpConst :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  exact Nat.mul_le_mul_right _ h1

private theorem detDictInsertCost_le (κ : ℕ) :
    detDictInsertCost κ ≤ detDictOpConst * (Nat.log 2 (κ + 1) + 1) := by
  have h1 : detDictInsertConst ≤ detDictOpConst :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  exact Nat.mul_le_mul_right _ h1

private theorem detDictDeleteCost_le (κ : ℕ) :
    detDictDeleteCost κ ≤ detDictOpConst * (Nat.log 2 (κ + 1) + 1) := by
  have h1 : detDictDeleteConst ≤ detDictOpConst :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  exact Nat.mul_le_mul_right _ h1

/-! ### Initial private heap construction from zeroed memory -/

private theorem exists_free_heap_priv {w : ℕ} {isPriv : ℕ → Bool} {mem : ℕ → ℕ} :
    ∀ (D n : ℕ),
      (∀ a, D ≤ a → a < D + n → mem a = 0) →
      D + n ≤ 2 ^ w →
      (∀ a, D ≤ a → a < D + n → isPriv a = true) →
      ∃ h : Heap, Assn.free D n h 0 ∧ h.In mem ∧ h.AddrOkO (fun a => !isPriv a) w ∧
        ∀ a, h a ≠ none → D ≤ a ∧ a < D + n := by
  intro D n
  induction n generalizing D with
  | zero =>
    intro _ _ _
    refine ⟨Heap.empty, ?_, (fun _ _ h => by cases h), (fun _ _ h => by cases h),
      fun _ h => absurd rfl h⟩
    simp only [Assn.free, List.replicate_zero, Assn.list_nil]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro hzero hbd hpriv
    obtain ⟨htail, hfree_t, hin_t, hok_t, hdom_t⟩ :=
      ih (D + 1)
        (fun a h1 h2 => hzero a (by omega) (by omega))
        (by omega)
        (fun a h1 h2 => hpriv a (by omega) (by omega))
    have hD_none : htail D = none := by
      by_contra hne
      have := (hdom_t D hne).1
      omega
    have hdisj : (Heap.single D 0).Disjoint htail := by
      intro a
      by_cases ha : a = D
      · subst ha; exact Or.inr hD_none
      · exact Or.inl (by simp [Heap.single, ha])
    refine ⟨(Heap.single D 0).union htail, ?_, ?_, ?_, ?_⟩
    · rw [Assn.free, List.replicate_succ, Assn.list_cons]
      exact ⟨Heap.single D 0, htail, 0, 0, hdisj, rfl, rfl, ⟨rfl, rfl⟩, hfree_t⟩
    · rw [Heap.in_union hdisj]
      refine ⟨?_, hin_t⟩
      intro a v hav
      simp only [Heap.single] at hav
      by_cases ha : a = D
      · subst ha
        simp only [↓reduceIte, Option.some.injEq] at hav
        subst hav
        exact hzero a le_rfl (by omega)
      · simp [ha] at hav
    · rw [Heap.addrOkO_union]
      refine ⟨?_, hok_t⟩
      intro a v hav
      simp only [Heap.single] at hav
      by_cases ha : a = D
      · subst ha
        exact ⟨by omega, by simp [hpriv a le_rfl (by omega)]⟩
      · simp [ha] at hav
    · intro a hne
      by_cases ha : a = D
      · subst ha; omega
      · have hne' : htail a ≠ none := by
          intro hnt
          apply hne
          simp [Heap.union, Heap.single, ha, hnt]
        have := hdom_t a hne'
        omega

/-- `initMem input` is word-bounded whenever every input word is `< 2 ^ w`. -/
theorem initMem_words_lt {w : ℕ} {input : List ℕ} (hwords : ∀ v ∈ input, v < 2 ^ w) (a : ℕ) :
    initMem input a < 2 ^ w := by
  unfold initMem
  by_cases ha : a < input.length
  · rw [List.getD_eq_getElem _ _ ha]
    exact hwords _ (List.getElem_mem ha)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt ha)]
    exact Nat.two_pow_pos w

/-- `initMem input` is zero on every private address when `isPriv` is disjoint from `[0, input.length)`. -/
theorem initMem_zero_of_priv {input : List ℕ} {isPriv : ℕ → Bool}
    (hpriv_in : ∀ a < input.length, isPriv a = false) {a : ℕ} (ha : isPriv a = true) :
    initMem input a = 0 := by
  have hge : input.length ≤ a := by
    by_contra hlt
    have := hpriv_in a (Nat.lt_of_not_ge hlt)
    rw [this] at ha; cases ha
  unfold initMem
  exact List.getD_eq_default _ _ hge

/-! ### Open-session model invariant -/

/-- Model-side invariant maintained by `rdictModel w dp isPriv` during an open session with
`dp.colorBound = some κ`. -/
structure DetOpenInv (w : ℕ) (dp : RDictProcs) (isPriv : ℕ → Bool)
    (D K bWord κ : ℕ) (ds : Vizing.DS9.DictState) : Prop where
  hInit : RDictInitOk w dp isPriv D K bWord
  hHandle : ds (3, 0) = some D
  hCap : ds (3, 1) = some K
  hColors : ds keyDictColors = some κ
  hColorsBounded : DictColorsBounded ds
  hTag0 : LiveTagCardLe ds 0 (K / 8)
  hTag1 : LiveTagCardLe ds 1 (K / 8)
  hTag2 : LiveTagCardLe ds 2 (K / 8)

private theorem detOpenInv_of_init {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {D K bWord κ : ℕ} (bK : Option ℕ) (hok : RDictInitOk w dp isPriv D K bWord) :
    DetOpenInv w dp isPriv D K bWord κ
      (dictSeedKeys bK (dictSeed (some κ) (dictOpenState D K bWord))) where
  hInit := hok
  hHandle := dictSeedKeys_handle bK (some κ) D K bWord
  hCap := dictSeedKeys_cap bK (some κ) D K bWord
  hColors := dictSeedKeys_colors bK (some κ) D K bWord
  hColorsBounded := dictColorsBounded_seedKeys bK (dictColorsBounded_seed (some κ) D K bWord)
  hTag0 := liveTagCardLe_of_empty fun _ hk =>
    dictSeedKeys_of_tag_lt_three bK (some κ) D K bWord (by omega)
  hTag1 := liveTagCardLe_of_empty fun _ hk =>
    dictSeedKeys_of_tag_lt_three bK (some κ) D K bWord (by omega)
  hTag2 := liveTagCardLe_of_empty fun _ hk =>
    dictSeedKeys_of_tag_lt_three bK (some κ) D K bWord (by omega)

private theorem detOpenInv_update_insert {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {D K bWord κ k1 k2 v : ℕ} {ds : Vizing.DS9.DictState}
    (hInv : DetOpenInv w dp isPriv D K bWord κ ds) (htag : k1 % 4 < 3)
    (hstep : rdictModel w dp isPriv ds dp.fInsert [D, k1, k2, v] =
      some (0, Function.update ds (k1, k2) (some v)))
    (hlive : LiveTagCardLe (Function.update ds (k1, k2) (some v)) (k1 % 4) (K / 8)) :
    DetOpenInv w dp isPriv D K bWord κ (Function.update ds (k1, k2) (some v)) := by
  have hne0 : (3, 0) ≠ (k1, k2) := fun h => by have := congrArg Prod.fst h; omega
  have hne1 : (3, 1) ≠ (k1, k2) := fun h => by have := congrArg Prod.fst h; omega
  have hne4 : keyDictColors ≠ (k1, k2) := fun h => by
    have := congrArg Prod.fst h; simp [keyDictColors] at this; omega
  refine ⟨hInv.hInit,
    by rw [Function.update_of_ne hne0, hInv.hHandle],
    by rw [Function.update_of_ne hne1, hInv.hCap],
    by rw [Function.update_of_ne hne4, hInv.hColors],
    rdictModel_dictColorsBounded hstep hInv.hColorsBounded, ?_, ?_, ?_⟩
  · by_cases h0 : k1 % 4 = 0
    · simpa [h0] using hlive
    · exact liveTagCardLe_update_other_tag h0 _ hInv.hTag0
  · by_cases h1 : k1 % 4 = 1
    · simpa [h1] using hlive
    · exact liveTagCardLe_update_other_tag h1 _ hInv.hTag1
  · by_cases h2 : k1 % 4 = 2
    · simpa [h2] using hlive
    · exact liveTagCardLe_update_other_tag h2 _ hInv.hTag2

private theorem detOpenInv_update_delete {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {D K bWord κ k1 k2 : ℕ} {ds : Vizing.DS9.DictState}
    (hInv : DetOpenInv w dp isPriv D K bWord κ ds) (htag : k1 % 4 < 3)
    (hstep : rdictModel w dp isPriv ds dp.fDelete [D, k1, k2] =
      some (0, Function.update ds (k1, k2) none)) :
    DetOpenInv w dp isPriv D K bWord κ (Function.update ds (k1, k2) none) := by
  have hne0 : (3, 0) ≠ (k1, k2) := fun h => by have := congrArg Prod.fst h; omega
  have hne1 : (3, 1) ≠ (k1, k2) := fun h => by have := congrArg Prod.fst h; omega
  have hne4 : keyDictColors ≠ (k1, k2) := fun h => by
    have := congrArg Prod.fst h; simp [keyDictColors] at this; omega
  exact ⟨hInv.hInit,
    by rw [Function.update_of_ne hne0, hInv.hHandle],
    by rw [Function.update_of_ne hne1, hInv.hCap],
    by rw [Function.update_of_ne hne4, hInv.hColors],
    rdictModel_dictColorsBounded hstep hInv.hColorsBounded,
    liveTagCardLe_update_none _ hInv.hTag0,
    liveTagCardLe_update_none _ hInv.hTag1,
    liveTagCardLe_update_none _ hInv.hTag2⟩

/-! ### Stepping a single open-session operation through `ExecDictSeq.step_of_omeets_priv` -/

private theorem unpack_dictRep_gc {D K : ℕ} {ds : Vizing.DS9.DictState}
    {isPriv : ℕ → Bool} {w : ℕ} {mem : ℕ → ℕ} {h : Heap} {c : ℤ}
    (hq : (dictRep D K ds * Assn.gc) h c)
    (hin : (h.union Heap.empty).In mem)
    (hok : h.AddrOkO (fun a => !isPriv a) w) :
    ∃ h₁ : Heap, dictRep D K ds h₁ 0 ∧ h₁.In mem ∧ h₁.AddrOkO (fun a => !isPriv a) w ∧ 0 ≤ c := by
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hrep, hgc⟩ := hq
  have hc1 : c₁ = 0 := dictRep_credits_zero hrep
  have hc2 : 0 ≤ c₂ := hgc
  rw [Heap.union_empty] at hin
  exact ⟨h₁, hc1 ▸ hrep, ((Heap.in_union hd).mp hin).1, (Heap.addrOkO_union.mp hok).1, by omega⟩

private theorem execDictSeq_open_aux {w : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (hS : DetDictSpecs w p dp isPriv) {D K bWord κ : ℕ} (ωH : ℕ → Bool) :
    ∀ (ops : List (ℕ × List ℕ)) {ds ds' : Vizing.DS9.DictState} {mem : ℕ → ℕ} {pos : ℕ} {h : Heap},
      DetOpenInv w dp isPriv D K bWord κ ds →
      dictRep D K ds h 0 →
      h.In mem →
      h.AddrOkO (fun a => !isPriv a) w →
      (∀ a, mem a < 2 ^ w) →
      ModelAccepts (rdictModel w dp isPriv) ds ops ds' →
      (∀ c ∈ ops, c.1 ≠ dp.fClear) →
      (∀ D' k1 k2 v, (dp.fInsert, [D', k1, k2, v]) ∈ ops → k1 < K) →
      ∃ memH' posH' cH,
        ExecDictSeq w p isPriv (rdictModel w dp isPriv) ωH ds ops mem pos memH' posH' cH ∧
        cH ≤ detDictOpConst * ops.length * (Nat.log 2 (κ + 1) + 1) := by
  intro ops
  induction ops with
  | nil =>
    intro ds ds' mem pos h _ _ _ _ _ _ _ _
    exact ⟨mem, pos, 0, .nil ds mem pos, by simp⟩
  | cons hd tl ih =>
    intro ds ds' mem pos h hInv hrep hin hok hmem hAcc hNoClear hKeys
    rcases hd with ⟨f, args⟩
    obtain ⟨u, ds₁, hstep, htl⟩ := ModelAccepts.cons_iff.mp hAcc
    have hNoClear_tl : ∀ c ∈ tl, c.1 ≠ dp.fClear :=
      fun c hc => hNoClear c (List.mem_cons_of_mem _ hc)
    have hKeys_tl : ∀ D' k1 k2 v, (dp.fInsert, [D', k1, k2, v]) ∈ tl → k1 < K :=
      fun D' k1 k2 v hm => hKeys D' k1 k2 v (List.mem_cons_of_mem _ hm)
    have hD_lt : D < 2 ^ w := hInv.hInit.2.2.2.2.2.2.2.1
    by_cases hfI : f = dp.fInit
    · subst hfI
      obtain ⟨_, _, _, _, hclosed, _, _, _⟩ := rdictModel_fInit_some_iff.mp hstep
      rw [hInv.hHandle] at hclosed; cases hclosed
    · by_cases hfL : f = dp.fLookup
      · subst hfL
        obtain ⟨D', k1, k2, rfl, hopen, htag, hk1_w, hk2_w, rfl, hres⟩ :=
          (rdictModel_fLookup_some_iff hS.hDistinct).mp hstep
        rw [hInv.hHandle] at hopen; rcases Option.some.inj hopen with rfl
        have hv_lt : ∀ v, ds₁ (k1, k2) = some v → v + 1 < 2 ^ w := fun v hv => by
          rw [hv] at hres; exact hres.1
        have hu_eq : u = findResult (fun q => ds₁ (k1, q)) k2 := by
          unfold findResult
          dsimp only
          cases hval : ds₁ (k1, k2) with
          | none => rw [hval] at hres; exact hres
          | some v => rw [hval] at hres; exact hres.2
        have hrow : DictRowBounded ds₁ k1 κ :=
          dictRowBounded_of_colorsBounded hInv.hColorsBounded hInv.hColors k1
        have hpre : (((detDictLookupSpec w).withCost fun x _ => detDictLookupCost x.2.2).toOSpec Unit).pre
            (K, ds₁, κ) [D, k1, k2] () h (detDictLookupCost κ : ℤ) := by
          refine ⟨h, Heap.empty, 0, (detDictLookupCost κ : ℤ), Heap.disjoint_empty_right h,
            (Heap.union_empty h).symm, by omega, ?_, rfl, rfl⟩
          exact (Assn.iSup_apply _ _ _).mpr ⟨D, (Assn.iSup_apply _ _ _).mpr ⟨k1,
            (Assn.iSup_apply _ _ _).mpr ⟨k2,
              Assn.pure_mul_apply.mpr ⟨⟨rfl, htag, hv_lt, hrow⟩, hrep⟩⟩⟩⟩
        have hpost : ∀ v, (((detDictLookupSpec w).withCost fun x _ => detDictLookupCost x.2.2).toOSpec Unit).post
            (K, ds₁, κ) [D, k1, k2] () v () ≤ ⌜v = u⌝ * dictRep D K ds₁ * Assn.gc := by
          intro v
          simp only [Spec.toOSpec, Spec.withCost, detDictLookupSpec]
          rw [Assn.pure_of_holds trivial, one_mul]
          refine Assn.iSup_le_iff'.mpr fun _ => Assn.iSup_le_iff'.mpr fun k1' =>
            Assn.iSup_le_iff'.mpr fun k2' => ?_
          rw [Assn.pure_mul_le]
          rintro ⟨hargs, hv_eq⟩
          rcases List.cons.inj hargs with ⟨rfl, h1⟩
          rcases List.cons.inj h1 with ⟨rfl, h2⟩
          rcases List.cons.inj h2 with ⟨rfl, _⟩
          rw [Assn.pure_of_holds (hv_eq.trans hu_eq.symm), one_mul]
          exact Assn.le_mul_gc _
        obtain ⟨st₁, c₁, h', c', hq', _, hin', hok', hc₁, hmem₁, _, hcons⟩ :=
          ExecDictSeq.step_of_omeets_priv hstep hS.hLookup hpre (Heap.disjoint_empty_right h)
            (by rwa [Heap.union_empty]) hok (by simp [hD_lt, hk1_w, hk2_w]) hmem hpost ωH
        obtain ⟨h₁, hrep₁, hin₁, hok₁, hc'0⟩ := unpack_dictRep_gc hq' hin' hok'
        obtain ⟨memH', posH', c₂, htail, hc₂⟩ := ih hInv hrep₁ hin₁ hok₁ hmem₁ htl hNoClear_tl hKeys_tl
        refine ⟨memH', posH', c₁ + c₂, hcons tl memH' posH' c₂ htail, ?_⟩
        have hc₁_le : c₁ ≤ detDictLookupCost κ := by omega
        have hstep_le := detDictLookupCost_le κ
        simp only [List.length_cons]
        have hmul : detDictOpConst * (tl.length + 1) * (Nat.log 2 (κ + 1) + 1) =
            detDictOpConst * (Nat.log 2 (κ + 1) + 1) +
            detDictOpConst * tl.length * (Nat.log 2 (κ + 1) + 1) := by ring
        omega
      · by_cases hfIn : f = dp.fInsert
        · subst hfIn
          obtain ⟨D', K', k1, k2, v, rfl, hopen, hcap, htag, hk1_w, hk2_w, hv_w, _, _, hlive, rfl, rfl⟩ :=
            (rdictModel_fInsert_some_iff hS.hDistinct).mp hstep
          rw [hInv.hHandle] at hopen; rcases Option.some.inj hopen with rfl
          rw [hInv.hCap] at hcap; rcases Option.some.inj hcap with rfl
          have hk1_lt : k1 < K := hKeys D k1 k2 v List.mem_cons_self
          have hInv₁ := detOpenInv_update_insert hInv htag hstep hlive
          have hcard : LiveCallerCardLe (Function.update ds (k1, k2) (some v)) (K / 2) :=
            liveCallerCardLe_of_tags hInv₁.hTag0 hInv₁.hTag1 hInv₁.hTag2
          have hrow : DictRowBounded ds k1 κ :=
            dictRowBounded_of_colorsBounded hInv.hColorsBounded hInv.hColors k1
          have hpre : ((detDictInsertSpec.withCost fun x _ => detDictInsertCost x.2.2).toOSpec Unit).pre
              (K, ds, κ) [D, k1, k2, v] () h (detDictInsertCost κ : ℤ) := by
            refine ⟨h, Heap.empty, 0, (detDictInsertCost κ : ℤ), Heap.disjoint_empty_right h,
              (Heap.union_empty h).symm, by omega, ?_, rfl, rfl⟩
            exact (Assn.iSup_apply _ _ _).mpr ⟨D, (Assn.iSup_apply _ _ _).mpr ⟨k1,
              (Assn.iSup_apply _ _ _).mpr ⟨k2, (Assn.iSup_apply _ _ _).mpr ⟨v,
                Assn.pure_mul_apply.mpr ⟨⟨rfl, htag, hk1_lt, hrow, hcard⟩, hrep⟩⟩⟩⟩⟩
          have hpost : ∀ ret, ((detDictInsertSpec.withCost fun x _ => detDictInsertCost x.2.2).toOSpec Unit).post
              (K, ds, κ) [D, k1, k2, v] () ret () ≤
              ⌜ret = 0⌝ * dictRep D K (Function.update ds (k1, k2) (some v)) * Assn.gc := by
            intro ret
            simp only [Spec.toOSpec, Spec.withCost, detDictInsertSpec]
            rw [Assn.pure_of_holds trivial, one_mul]
            refine Assn.iSup_le_iff'.mpr fun _ => Assn.iSup_le_iff'.mpr fun _ =>
              Assn.iSup_le_iff'.mpr fun _ => Assn.iSup_le_iff'.mpr fun _ => ?_
            rw [Assn.pure_mul_le]
            rintro ⟨hargs, hret⟩
            rcases List.cons.inj hargs with ⟨rfl, h1⟩
            rcases List.cons.inj h1 with ⟨rfl, h2⟩
            rcases List.cons.inj h2 with ⟨rfl, h3⟩
            rcases List.cons.inj h3 with ⟨rfl, _⟩
            rw [Assn.pure_of_holds hret, one_mul]
            exact Assn.le_mul_gc _
          obtain ⟨st₁, c₁, h', c', hq', _, hin', hok', hc₁, hmem₁, _, hcons⟩ :=
            ExecDictSeq.step_of_omeets_priv hstep hS.hInsert hpre (Heap.disjoint_empty_right h)
              (by rwa [Heap.union_empty]) hok (by simp [hD_lt, hk1_w, hk2_w, hv_w]) hmem hpost ωH
          obtain ⟨h₁, hrep₁, hin₁, hok₁, hc'0⟩ := unpack_dictRep_gc hq' hin' hok'
          obtain ⟨memH', posH', c₂, htail, hc₂⟩ := ih hInv₁ hrep₁ hin₁ hok₁ hmem₁ htl hNoClear_tl hKeys_tl
          refine ⟨memH', posH', c₁ + c₂, hcons tl memH' posH' c₂ htail, ?_⟩
          have hc₁_le : c₁ ≤ detDictInsertCost κ := by omega
          have hstep_le := detDictInsertCost_le κ
          simp only [List.length_cons]
          have hmul : detDictOpConst * (tl.length + 1) * (Nat.log 2 (κ + 1) + 1) =
              detDictOpConst * (Nat.log 2 (κ + 1) + 1) +
              detDictOpConst * tl.length * (Nat.log 2 (κ + 1) + 1) := by ring
          omega
        · by_cases hfD : f = dp.fDelete
          · subst hfD
            obtain ⟨D', k1, k2, rfl, hopen, htag, hk1_w, hk2_w, rfl, rfl⟩ :=
              (rdictModel_fDelete_some_iff hS.hDistinct).mp hstep
            rw [hInv.hHandle] at hopen; rcases Option.some.inj hopen with rfl
            have hInv₁ := detOpenInv_update_delete hInv htag hstep
            have hrow : DictRowBounded ds k1 κ :=
              dictRowBounded_of_colorsBounded hInv.hColorsBounded hInv.hColors k1
            have hpre : ((detDictDeleteSpec.withCost fun x _ => detDictDeleteCost x.2.2).toOSpec Unit).pre
                (K, ds, κ) [D, k1, k2] () h (detDictDeleteCost κ : ℤ) := by
              refine ⟨h, Heap.empty, 0, (detDictDeleteCost κ : ℤ), Heap.disjoint_empty_right h,
                (Heap.union_empty h).symm, by omega, ?_, rfl, rfl⟩
              exact (Assn.iSup_apply _ _ _).mpr ⟨D, (Assn.iSup_apply _ _ _).mpr ⟨k1,
                (Assn.iSup_apply _ _ _).mpr ⟨k2,
                  Assn.pure_mul_apply.mpr ⟨⟨rfl, htag, hrow⟩, hrep⟩⟩⟩⟩
            have hpost : ∀ ret, ((detDictDeleteSpec.withCost fun x _ => detDictDeleteCost x.2.2).toOSpec Unit).post
                (K, ds, κ) [D, k1, k2] () ret () ≤
                ⌜ret = 0⌝ * dictRep D K (Function.update ds (k1, k2) none) * Assn.gc := by
              intro ret
              simp only [Spec.toOSpec, Spec.withCost, detDictDeleteSpec]
              rw [Assn.pure_of_holds trivial, one_mul]
              refine Assn.iSup_le_iff'.mpr fun _ => Assn.iSup_le_iff'.mpr fun _ =>
                Assn.iSup_le_iff'.mpr fun _ => ?_
              rw [Assn.pure_mul_le]
              rintro ⟨hargs, hret⟩
              rcases List.cons.inj hargs with ⟨rfl, h1⟩
              rcases List.cons.inj h1 with ⟨rfl, h2⟩
              rcases List.cons.inj h2 with ⟨rfl, _⟩
              rw [Assn.pure_of_holds hret, one_mul]
              exact Assn.le_mul_gc _
            obtain ⟨st₁, c₁, h', c', hq', _, hin', hok', hc₁, hmem₁, _, hcons⟩ :=
              ExecDictSeq.step_of_omeets_priv hstep hS.hDelete hpre (Heap.disjoint_empty_right h)
                (by rwa [Heap.union_empty]) hok (by simp [hD_lt, hk1_w, hk2_w]) hmem hpost ωH
            obtain ⟨h₁, hrep₁, hin₁, hok₁, hc'0⟩ := unpack_dictRep_gc hq' hin' hok'
            obtain ⟨memH', posH', c₂, htail, hc₂⟩ := ih hInv₁ hrep₁ hin₁ hok₁ hmem₁ htl hNoClear_tl hKeys_tl
            refine ⟨memH', posH', c₁ + c₂, hcons tl memH' posH' c₂ htail, ?_⟩
            have hc₁_le : c₁ ≤ detDictDeleteCost κ := by omega
            have hstep_le := detDictDeleteCost_le κ
            simp only [List.length_cons]
            have hmul : detDictOpConst * (tl.length + 1) * (Nat.log 2 (κ + 1) + 1) =
                detDictOpConst * (Nat.log 2 (κ + 1) + 1) +
                detDictOpConst * tl.length * (Nat.log 2 (κ + 1) + 1) := by ring
            omega
          · by_cases hfC : f = dp.fClear
            · exact absurd hfC (hNoClear (f, args) List.mem_cons_self)
            · simp [rdictModel, hfI, hfL, hfIn, hfD, hfC] at hstep

/-! ### Main `ExecDictSeq` theorem (Item 3) -/

/-- **Whole-sequence execution of accepted dictionary logs (Item 3):**
for every operation sequence `ops` accepted by `rdictModel w dp isPriv` from a closed state
`ds₀` (`ds₀ (3, 0) = none`) with `dp.colorBound = some κ`, no `dp.fClear` calls, and
`OpsKeysInCap dp ops`, the real deterministic dictionary procedures execute `ops` from any
word-bounded initial memory `mem₀` that is zero on `isPriv`, for every tape `ωH : ℕ → Bool`, with
total step count `cH ≤ detDictOpConst * ops.length * (Nat.log 2 (κ + 1) + 1)`. -/
theorem detDict_execDictSeq_of_mem {w κ : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (hS : DetDictSpecs w p dp isPriv) (hcb : dp.colorBound = some κ)
    {ds₀ ds' : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    {mem₀ : ℕ → ℕ} (hmem : ∀ a, mem₀ a < 2 ^ w) (hzero : ∀ a, isPriv a = true → mem₀ a = 0)
    {ops : List (ℕ × List ℕ)}
    (hAcc : ModelAccepts (rdictModel w dp isPriv) ds₀ ops ds')
    (hNoClear : ∀ c ∈ ops, c.1 ≠ dp.fClear)
    (hKeys : OpsKeysInCap dp ops)
    (pos₀ : ℕ) (ωH : ℕ → Bool) :
    ∃ memH' posH' cH,
      ExecDictSeq w p isPriv (rdictModel w dp isPriv) ωH ds₀ ops mem₀ pos₀ memH' posH' cH ∧
      cH ≤ detDictSeqCost κ ops.length := by
  cases ops with
  | nil =>
    exact ⟨mem₀, pos₀, 0, .nil ds₀ mem₀ pos₀, by simp [detDictSeqCost]⟩
  | cons hd tl =>
    rcases hd with ⟨f, args⟩
    obtain ⟨u, ds₁, hstep, htl⟩ := ModelAccepts.cons_iff.mp hAcc
    have hfI : f = dp.fInit := by
      by_contra hne
      by_cases hfL : f = dp.fLookup
      · subst hfL; obtain ⟨_, _, _, _, hopen, _⟩ := (rdictModel_fLookup_some_iff hS.hDistinct).mp hstep
        rw [hclosed] at hopen; cases hopen
      · by_cases hfIn : f = dp.fInsert
        · subst hfIn; obtain ⟨_, _, _, _, _, _, hopen, _⟩ := (rdictModel_fInsert_some_iff hS.hDistinct).mp hstep
          rw [hclosed] at hopen; cases hopen
        · by_cases hfD : f = dp.fDelete
          · subst hfD; obtain ⟨_, _, _, _, hopen, _⟩ := (rdictModel_fDelete_some_iff hS.hDistinct).mp hstep
            rw [hclosed] at hopen; cases hopen
          · by_cases hfC : f = dp.fClear
            · subst hfC; obtain ⟨_, _, hopen, _⟩ := (rdictModel_fClear_some_iff hS.hDistinct).mp hstep
              rw [hclosed] at hopen; cases hopen
            · simp [rdictModel, hne, hfL, hfIn, hfD, hfC] at hstep
    subst hfI
    obtain ⟨D, K, bWord, rfl, _, hok, _, rfl, rfl⟩ := rdictModel_fInit_some_iff.mp hstep
    have hK2 : 2 ≤ K := hok.1
    have hD_lt : D < 2 ^ w := hok.2.2.2.2.2.2.2.1
    have hK_lt : K < 2 ^ w := hok.2.2.2.2.2.2.2.2.1
    have hbw_lt : bWord < 2 ^ w := hok.2.2.2.2.2.2.2.2.2.1
    have hbd : D + detDictMemSize K ≤ 2 ^ w := by
      have := hok.2.2.2.2.2.2.2.2.2.2.2.1; rwa [hS.hMemSize] at this
    have hpriv : ∀ a, D ≤ a → a < D + detDictMemSize K → isPriv a = true := by
      have := hok.2.2.2.2.2.2.2.2.2.2.2.2; rwa [hS.hMemSize] at this
    obtain ⟨h₀, hfree₀, hin₀, hok₀, _⟩ := exists_free_heap_priv (w := w) (isPriv := isPriv)
      (mem := mem₀) D (detDictMemSize K) (fun a h1 h2 => hzero a (hpriv a h1 h2)) hbd hpriv
    have hpre : ((detDictInitSpec.withCost fun _ _ => detDictInitCost).toOSpec Unit).pre
        (K, bWord, dp.colorBound) [D, K, bWord] () h₀ (detDictInitCost : ℤ) := by
      refine ⟨h₀, Heap.empty, 0, (detDictInitCost : ℤ), Heap.disjoint_empty_right h₀,
        (Heap.union_empty h₀).symm, by omega, ?_, rfl, rfl⟩
      exact (Assn.iSup_apply _ _ _).mpr ⟨D, Assn.pure_mul_apply.mpr ⟨⟨rfl, hK2⟩, hfree₀⟩⟩
    have hpost : ∀ ret, ((detDictInitSpec.withCost fun _ _ => detDictInitCost).toOSpec Unit).post
        (K, bWord, dp.colorBound) [D, K, bWord] () ret () ≤
        ⌜ret = 0⌝ * dictRep D K
          (dictSeedKeys dp.keyBound (dictSeed dp.colorBound (dictOpenState D K bWord))) *
          Assn.gc := by
      intro ret
      simp only [Spec.toOSpec, Spec.withCost, detDictInitSpec]
      rw [Assn.pure_of_holds trivial, one_mul]
      refine Assn.iSup_le_iff'.mpr fun _ => ?_
      rw [Assn.pure_mul_le]
      rintro ⟨hargs, hret⟩
      rcases List.cons.inj hargs with ⟨rfl, _⟩
      rw [Assn.pure_of_holds hret, one_mul]
      have hcaller : dictCallerState (dictSeed dp.colorBound (dictOpenState D K bWord)) =
          dictCallerState
            (dictSeedKeys dp.keyBound (dictSeed dp.colorBound (dictOpenState D K bWord))) := by
        rw [dictCallerState_seed, dictCallerState_seedKeys]
      rw [dictRep_congr_caller hcaller]
      exact Assn.le_mul_gc _
    obtain ⟨st₁, c₁, h', c', hq', _, hin', hok', hc₁, hmem₁, _, hcons⟩ :=
      ExecDictSeq.step_of_omeets_priv hstep hS.hInit hpre (Heap.disjoint_empty_right h₀)
        (by rwa [Heap.union_empty]) hok₀ (by simp [hD_lt, hK_lt, hbw_lt]) hmem hpost ωH
    obtain ⟨h₁, hrep₁, hin₁, hok₁, hc'0⟩ := unpack_dictRep_gc hq' hin' hok'
    have hInv₁ : DetOpenInv w dp isPriv D K bWord κ
        (dictSeedKeys dp.keyBound (dictSeed dp.colorBound (dictOpenState D K bWord))) := by
      rw [hcb]; exact detOpenInv_of_init dp.keyBound hok
    have hNoClear_tl : ∀ c ∈ tl, c.1 ≠ dp.fClear :=
      fun c hc => hNoClear c (List.mem_cons_of_mem _ hc)
    have hKeys_tl : ∀ D' k1 k2 v, (dp.fInsert, [D', k1, k2, v]) ∈ tl → k1 < K :=
      fun D' k1 k2 v hm => hKeys D K bWord List.mem_cons_self D' k1 k2 v (List.mem_cons_of_mem _ hm)
    obtain ⟨memH', posH', c₂, htail, hc₂⟩ :=
      execDictSeq_open_aux hS ωH tl hInv₁ hrep₁ hin₁ hok₁ hmem₁ htl hNoClear_tl hKeys_tl
    refine ⟨memH', posH', c₁ + c₂, hcons tl memH' posH' c₂ htail, ?_⟩
    have hc₁_le : c₁ ≤ detDictInitCost := by omega
    have hstep_le := detDictInitCost_le κ
    simp only [detDictSeqCost, List.length_cons]
    have hmul : detDictOpConst * (tl.length + 1) * (Nat.log 2 (κ + 1) + 1) =
        detDictOpConst * (Nat.log 2 (κ + 1) + 1) +
        detDictOpConst * tl.length * (Nat.log 2 (κ + 1) + 1) := by ring
    omega

/-- Specialization of `detDict_execDictSeq_of_mem` to `initMem input` at `pos₀ = 0`, matching the
exact signature consumed by `execOracle_sim_exec2`. -/
theorem detDict_execDictSeq {w κ : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (hS : DetDictSpecs w p dp isPriv) (hcb : dp.colorBound = some κ)
    {input : List ℕ} (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    {ds₀ ds' : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    {ops : List (ℕ × List ℕ)}
    (hAcc : ModelAccepts (rdictModel w dp isPriv) ds₀ ops ds')
    (hNoClear : ∀ c ∈ ops, c.1 ≠ dp.fClear)
    (hKeys : OpsKeysInCap dp ops)
    (ωH : ℕ → Bool) :
    ∃ memH' posH' cH,
      ExecDictSeq w p isPriv (rdictModel w dp isPriv) ωH ds₀ ops (initMem input) 0 memH' posH' cH ∧
      cH ≤ detDictSeqCost κ ops.length :=
  detDict_execDictSeq_of_mem hS hcb hclosed (initMem_words_lt hwords)
    (fun _ ha => initMem_zero_of_priv hpriv_in ha) hAcc hNoClear hKeys 0 ωH

/-! ### Deriving `OpsKeysInCap` from `dp.keyBound = some B` -/

private theorem rdictModel_accepts_init_ge_and_insert_lt {w B : ℕ} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (hdp : dp.Distinct) (hkb : dp.keyBound = some B) :
    ∀ {ops : List (ℕ × List ℕ)} {ds ds' : Vizing.DS9.DictState},
      (ds (3, 0) = none ∨ ds keyDictKeys = some B) →
      DictKeysBounded ds →
      ModelAccepts (rdictModel w dp isPriv) ds ops ds' →
      (∀ D K bWord, (dp.fInit, [D, K, bWord]) ∈ ops → B ≤ K) ∧
      (∀ D' k1 k2 v, (dp.fInsert, [D', k1, k2, v]) ∈ ops → k1 < B) := by
  intro ops
  induction ops with
  | nil =>
    intro _ _ _ _ _
    exact ⟨(fun _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h)⟩
  | cons hd tl ih =>
    intro ds ds' hstate hbd hAcc
    rcases hd with ⟨f, args⟩
    obtain ⟨u, ds₁, hstep, htl⟩ := ModelAccepts.cons_iff.mp hAcc
    have hbd₁ : DictKeysBounded ds₁ :=
      rdictModel_accepts_dictKeysBounded (.singleton hstep) hbd
    by_cases hfI : f = dp.fInit
    · subst hfI
      obtain ⟨D₀, K₀, bWord₀, rfl, _, _, hfits, rfl, rfl⟩ := rdictModel_fInit_some_iff.mp hstep
      have hkeys₁ : (dictSeedKeys dp.keyBound
          (dictSeed dp.colorBound (dictOpenState D₀ K₀ bWord₀))) keyDictKeys = some B := by
        rw [dictSeedKeys_keys, hkb]
      obtain ⟨hInit_tl, hIns_tl⟩ := ih (Or.inr hkeys₁) hbd₁ htl
      refine ⟨?_, ?_⟩
      · intro D K bWord hm
        rcases List.mem_cons.mp hm with heq | hm_tl
        · rcases Prod.mk.inj heq with ⟨_, hargs⟩
          rcases List.cons.inj hargs with ⟨_, h1⟩
          rcases List.cons.inj h1 with ⟨rfl, _⟩
          exact hfits B hkb
        · exact hInit_tl D K bWord hm_tl
      · intro D' k1 k2 v hm
        rcases List.mem_cons.mp hm with heq | hm_tl
        · exact absurd (Prod.mk.inj heq).1.symm hdp.2.1
        · exact hIns_tl D' k1 k2 v hm_tl
    · by_cases hfL : f = dp.fLookup
      · subst hfL
        obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := (rdictModel_fLookup_some_iff hdp).mp hstep
        obtain ⟨hInit_tl, hIns_tl⟩ := ih hstate hbd₁ htl
        refine ⟨?_, ?_⟩
        · intro D K bWord hm
          rcases List.mem_cons.mp hm with heq | hm_tl
          · exact absurd (Prod.mk.inj heq).1 hdp.1
          · exact hInit_tl D K bWord hm_tl
        · intro D' k1 k2 v hm
          rcases List.mem_cons.mp hm with heq | hm_tl
          · exact absurd (Prod.mk.inj heq).1.symm hdp.2.2.2.2.1
          · exact hIns_tl D' k1 k2 v hm_tl
      · by_cases hfIn : f = dp.fInsert
        · subst hfIn
          obtain ⟨D₀, K₀, k1₀, k2₀, v₀, rfl, hopen, _, htag, _, _, _, _, _, _, rfl, rfl⟩ :=
            (rdictModel_fInsert_some_iff hdp).mp hstep
          have hkeys : ds keyDictKeys = some B := by
            rcases hstate with hnone | hsome
            · rw [hnone] at hopen; cases hopen
            · exact hsome
          have hkeys₁ : (Function.update ds (k1₀, k2₀) (some v₀)) keyDictKeys = some B := by
            rw [rdictModel_fInsert_keys hdp hstep, hkeys]
          have hk1₀_lt : k1₀ < B := (hbd₁ B hkeys₁).2 (k1₀, k2₀) htag (by simp)
          obtain ⟨hInit_tl, hIns_tl⟩ := ih (Or.inr hkeys₁) hbd₁ htl
          refine ⟨?_, ?_⟩
          · intro D K bWord hm
            rcases List.mem_cons.mp hm with heq | hm_tl
            · exact absurd (Prod.mk.inj heq).1 hdp.2.1
            · exact hInit_tl D K bWord hm_tl
          · intro D' k1 k2 v hm
            rcases List.mem_cons.mp hm with heq | hm_tl
            · rcases Prod.mk.inj heq with ⟨_, hargs⟩
              rcases List.cons.inj hargs with ⟨_, h1⟩
              rcases List.cons.inj h1 with ⟨rfl, _⟩
              exact hk1₀_lt
            · exact hIns_tl D' k1 k2 v hm_tl
        · by_cases hfD : f = dp.fDelete
          · subst hfD
            obtain ⟨_, k1₀, k2₀, rfl, hopen, _, _, _, rfl, rfl⟩ :=
              (rdictModel_fDelete_some_iff hdp).mp hstep
            have hkeys : ds keyDictKeys = some B := by
              rcases hstate with hnone | hsome
              · rw [hnone] at hopen; cases hopen
              · exact hsome
            have hkeys₁ : (Function.update ds (k1₀, k2₀) none) keyDictKeys = some B := by
              rw [rdictModel_fDelete_keys hdp hstep, hkeys]
            obtain ⟨hInit_tl, hIns_tl⟩ := ih (Or.inr hkeys₁) hbd₁ htl
            refine ⟨?_, ?_⟩
            · intro D K bWord hm
              rcases List.mem_cons.mp hm with heq | hm_tl
              · exact absurd (Prod.mk.inj heq).1 hdp.2.2.1
              · exact hInit_tl D K bWord hm_tl
            · intro D' k1 k2 v hm
              rcases List.mem_cons.mp hm with heq | hm_tl
              · exact absurd (Prod.mk.inj heq).1 hdp.2.2.2.2.2.2.2.1
              · exact hIns_tl D' k1 k2 v hm_tl
          · by_cases hfC : f = dp.fClear
            · subst hfC
              obtain ⟨_, _, _, _, rfl⟩ := (rdictModel_fClear_some_iff hdp).mp hstep
              obtain ⟨hInit_tl, hIns_tl⟩ := ih (Or.inl rfl) hbd₁ htl
              refine ⟨?_, ?_⟩
              · intro D K bWord hm
                rcases List.mem_cons.mp hm with heq | hm_tl
                · exact absurd (Prod.mk.inj heq).1 hdp.2.2.2.1
                · exact hInit_tl D K bWord hm_tl
              · intro D' k1 k2 v hm
                rcases List.mem_cons.mp hm with heq | hm_tl
                · exact absurd (Prod.mk.inj heq).1 hdp.2.2.2.2.2.2.2.2.1
                · exact hIns_tl D' k1 k2 v hm_tl
            · simp [rdictModel, hfI, hfL, hfIn, hfD, hfC] at hstep

/-- When `dp.keyBound = some B`, every operation sequence accepted by `rdictModel w dp isPriv`
from a closed state `ds₀` (`ds₀ (3, 0) = none`) automatically satisfies `OpsKeysInCap dp ops`:
every `fInit` checks `B ≤ K` and every `fInsert` maintains `DictKeysBounded`, giving `k1 < B ≤ K`. -/
theorem opsKeysInCap_of_modelAccepts {w B : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (hdp : dp.Distinct) (hkb : dp.keyBound = some B)
    {ds₀ ds' : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    {ops : List (ℕ × List ℕ)}
    (hAcc : ModelAccepts (rdictModel w dp isPriv) ds₀ ops ds') :
    OpsKeysInCap dp ops := by
  cases ops with
  | nil =>
    intro _ _ _ h; cases h
  | cons hd tl =>
    rcases hd with ⟨f, args⟩
    obtain ⟨u, ds₁, hstep, htl⟩ := ModelAccepts.cons_iff.mp hAcc
    have hfI : f = dp.fInit := by
      by_contra hne
      by_cases hfL : f = dp.fLookup
      · subst hfL; obtain ⟨_, _, _, _, hopen, _⟩ := (rdictModel_fLookup_some_iff hdp).mp hstep
        rw [hclosed] at hopen; cases hopen
      · by_cases hfIn : f = dp.fInsert
        · subst hfIn; obtain ⟨_, _, _, _, _, _, hopen, _⟩ := (rdictModel_fInsert_some_iff hdp).mp hstep
          rw [hclosed] at hopen; cases hopen
        · by_cases hfD : f = dp.fDelete
          · subst hfD; obtain ⟨_, _, _, _, hopen, _⟩ := (rdictModel_fDelete_some_iff hdp).mp hstep
            rw [hclosed] at hopen; cases hopen
          · by_cases hfC : f = dp.fClear
            · subst hfC; obtain ⟨_, _, hopen, _⟩ := (rdictModel_fClear_some_iff hdp).mp hstep
              rw [hclosed] at hopen; cases hopen
            · simp [rdictModel, hne, hfL, hfIn, hfD, hfC] at hstep
    subst hfI
    obtain ⟨D₀, K₀, bWord₀, rfl, _, _, hfits, rfl, rfl⟩ := rdictModel_fInit_some_iff.mp hstep
    have hkeys₁ : (dictSeedKeys dp.keyBound
        (dictSeed dp.colorBound (dictOpenState D₀ K₀ bWord₀))) keyDictKeys = some B := by
      rw [dictSeedKeys_keys, hkb]
    have hbd₁ : DictKeysBounded (dictSeedKeys dp.keyBound
        (dictSeed dp.colorBound (dictOpenState D₀ K₀ bWord₀))) :=
      dictKeysBounded_seed hfits
    obtain ⟨hInit_tl, hIns_tl⟩ :=
      rdictModel_accepts_init_ge_and_insert_lt hdp hkb (Or.inr hkeys₁) hbd₁ htl
    intro D K bWord hI D' k1 k2 v hIn
    have hB_le_K : B ≤ K := by
      rcases List.mem_cons.mp hI with heq | hm_tl
      · rcases Prod.mk.inj heq with ⟨_, hargs⟩
        rcases List.cons.inj hargs with ⟨_, h1⟩
        rcases List.cons.inj h1 with ⟨rfl, _⟩
        exact hfits B hkb
      · exact hInit_tl D K bWord hm_tl
    have hk1_lt_B : k1 < B := by
      rcases List.mem_cons.mp hIn with heq | hm_tl
      · exact absurd (Prod.mk.inj heq).1.symm hdp.2.1
      · exact hIns_tl D' k1 k2 v hm_tl
    exact Nat.lt_of_lt_of_le hk1_lt_B hB_le_K

/-- Key-bound variant of `detDict_execDictSeq_of_mem`: when `dp.keyBound = some B`, `OpsKeysInCap`
is derived automatically from `ModelAccepts` via `opsKeysInCap_of_modelAccepts`. -/
theorem detDict_execDictSeq_of_mem_keyBound {w κ B : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool}
    (hS : DetDictSpecs w p dp isPriv) (hcb : dp.colorBound = some κ) (hkb : dp.keyBound = some B)
    {ds₀ ds' : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    {mem₀ : ℕ → ℕ} (hmem : ∀ a, mem₀ a < 2 ^ w) (hzero : ∀ a, isPriv a = true → mem₀ a = 0)
    {ops : List (ℕ × List ℕ)}
    (hAcc : ModelAccepts (rdictModel w dp isPriv) ds₀ ops ds')
    (hNoClear : ∀ c ∈ ops, c.1 ≠ dp.fClear)
    (pos₀ : ℕ) (ωH : ℕ → Bool) :
    ∃ memH' posH' cH,
      ExecDictSeq w p isPriv (rdictModel w dp isPriv) ωH ds₀ ops mem₀ pos₀ memH' posH' cH ∧
      cH ≤ detDictSeqCost κ ops.length :=
  detDict_execDictSeq_of_mem hS hcb hclosed hmem hzero hAcc hNoClear
    (opsKeysInCap_of_modelAccepts hS.hDistinct hkb hclosed hAcc) pos₀ ωH

/-- Key-bound variant of `detDict_execDictSeq`: when `dp.keyBound = some B`, `OpsKeysInCap` is
derived automatically from `ModelAccepts` via `opsKeysInCap_of_modelAccepts`. -/
theorem detDict_execDictSeq_of_keyBound {w κ B : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool}
    (hS : DetDictSpecs w p dp isPriv) (hcb : dp.colorBound = some κ) (hkb : dp.keyBound = some B)
    {input : List ℕ} (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    {ds₀ ds' : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    {ops : List (ℕ × List ℕ)}
    (hAcc : ModelAccepts (rdictModel w dp isPriv) ds₀ ops ds')
    (hNoClear : ∀ c ∈ ops, c.1 ≠ dp.fClear)
    (ωH : ℕ → Bool) :
    ∃ memH' posH' cH,
      ExecDictSeq w p isPriv (rdictModel w dp isPriv) ωH ds₀ ops (initMem input) 0 memH' posH' cH ∧
      cH ≤ detDictSeqCost κ ops.length :=
  detDict_execDictSeq hS hcb hwords hpriv_in hclosed hAcc hNoClear
    (opsKeysInCap_of_modelAccepts hS.hDistinct hkb hclosed hAcc) ωH

end VizingDet.Dict
