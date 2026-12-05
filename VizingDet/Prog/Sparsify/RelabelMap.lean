module

public import VizingDet.Prog.Sparsify.Common
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Claim 5.2 preprocessing, part 1: frequency counting and bucket sort (`RelabelMap`)

Implements the first half of Claim 5.2 (`lem:ignore last colors`, Section 5.3) in `O(m + 1)`
oracle steps and `O(m)` scratch space (no `O(μ)` array and no `O(m log m)` sort):

* `spRecordColor` and `spCountColorFreq`: scan the `|U|` active u-fans and count `colorFreq U c`
  for every occurring color `c ∈ usedColors U` using tag-`2` dictionary keys `(2, c) ↦ idx`,
  recording the `s = |usedColors U| ≤ 2|U| ≤ m` distinct colors in `usedCol[0..s-1]` and their
  frequencies in `freq[0..s-1]`.
* `spBucketCountAndPrefix` and `spBucketScatterAndZero`: counting-sort `usedCol[0..s-1]` by
  non-increasing frequency (`1 ≤ freq ≤ |U| < m`) into `sorted[0..s-1]` in `O(|U| + 1)` steps
  (`MeetsPriv`), returning `bucket` zeroed.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Invariant for tag-2 color-frequency counting -/

/-- State invariant during `spCountColorFreq`: `usedL[0..s-1]` lists the distinct colors seen so
far with positive counts `cnt`, `freqL[i] = cnt (usedL[i])`, and tag-`2` of `ds` maps `(2, c)` to
the index `idx < s` of `c` in `usedL` (with no other tag-`2` keys live). -/
structure ColorFreqTableInv (m μ cap s : ℕ) (usedL freqL : List ℕ)
    (cnt : ℕ → ℕ) (ds : DictState) : Prop where
  usedL_len : usedL.length = m
  freqL_len : freqL.length = m
  s_le : s ≤ cap
  cap_le : cap ≤ m
  nodup : (usedL.take s).Nodup
  mem_bounds : ∀ i (hi : i < s),
    1 ≤ usedL[i]'(by omega) ∧ usedL[i]'(by omega) ≤ μ ∧
    1 ≤ freqL[i]'(by omega) ∧ freqL[i]'(by omega) = cnt (usedL[i]'(by omega))
  cnt_pos_iff : ∀ c, 0 < cnt c ↔ c ∈ usedL.take s
  dict_some : ∀ c idx, ds (2, c) = some idx ↔ ∃ hi : idx < s, usedL[idx]'(by omega) = c
  tag2_only : ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k ≠ none →
    k.1 = 2 ∧ ∃ idx, ∃ hi : idx < s, usedL[idx]'(by omega) = k.2

theorem ColorFreqTableInv.empty {m μ cap : ℕ} (hcap : cap ≤ m) {ds : DictState}
    (hempty : DictTag2Empty ds) :
    ColorFreqTableInv m μ cap 0 (List.replicate m 0) (List.replicate m 0) (fun _ => 0) ds where
  usedL_len := List.length_replicate
  freqL_len := List.length_replicate
  s_le := Nat.zero_le _
  cap_le := hcap
  nodup := by simp
  mem_bounds := fun _ hi => absurd hi (Nat.not_lt_zero _)
  cnt_pos_iff := fun _ => by simp
  dict_some := fun c idx => by
    constructor
    · intro h; rw [hempty (2, c) rfl] at h; cases h
    · rintro ⟨hi, _⟩; exact absurd hi (Nat.not_lt_zero _)
  tag2_only := fun k hk hne => absurd (hempty k hk) hne

theorem ColorFreqTableInv.liveTag2_after_insert {m μ cap s : ℕ} {usedL freqL : List ℕ}
    {cnt : ℕ → ℕ} {ds : DictState} (hT : ColorFreqTableInv m μ cap s usedL freqL cnt ds)
    {M : ℕ} (hM : s + 1 ≤ M) (c v : ℕ) :
    LiveTagCardLe (Function.update ds (2, c) (some v)) 2 M := by
  let S : Finset (ℕ × ℕ) := insert (2, c) ((usedL.take s).toFinset.image fun d => (2, d))
  refine liveTagCardLe_of_finset S ?_ ?_
  · calc S.card ≤ ((usedL.take s).toFinset.image fun d => (2, d)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (usedL.take s).toFinset.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = (usedL.take s).length + 1 := by rw [List.toFinset_card_of_nodup hT.nodup]
      _ ≤ s + 1 := by simp
      _ ≤ M := hM
  · intro k hk hne
    by_cases hkc : k = (2, c)
    · subst hkc; exact Finset.mem_insert_self _ _
    · rw [Function.update_of_ne hkc] at hne
      obtain ⟨hk1, idx, hi, hget⟩ := hT.tag2_only k hk hne
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k.2, ?_, Prod.ext hk1.symm rfl⟩)
      rw [List.mem_toFinset, ← hget]
      have hlen : (usedL.take s).length = s := by
        have := hT.usedL_len; have := hT.s_le; have := hT.cap_le; rw [List.length_take]; omega
      have : usedL[idx]'(by have := hT.usedL_len; have := hT.s_le; have := hT.cap_le; omega) =
          (usedL.take s)[idx]'(by omega) := by simp
      rw [this]
      exact List.getElem_mem _

/-- Helper: `(xs.set s c).take (s + 1) = xs.take s ++ [c]` when `s < xs.length`. -/
theorem take_set_append_singleton {xs : List ℕ} {s c : ℕ} (hs : s < xs.length) :
    (xs.set s c).take (s + 1) = xs.take s ++ [c] := by
  refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
  simp only [List.getElem_take, List.getElem_set]
  by_cases hlt : j < s
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    simp [show s ≠ j by omega]
  · have hj_eq : j = s := by simp at hj1; omega
    subst hj_eq
    rw [List.getElem_append_right (by simp)]
    simp [Nat.le_of_lt hs]

/-- Helper: `(xs.set idx v).take s` keeps elements when `s ≤ xs.length` (length preservation). -/
theorem take_set_of_lt_eq {xs : List ℕ} {s idx v : ℕ} (_h : idx < s) (hs : s ≤ xs.length) :
    ((xs.set idx v).take s).length = s := by
  simp; omega

/-! ### Procedure 1: `spRecordColor` (increment frequency of one color `c`) -/

/-- Record one occurrence of color `c` in `(usedCol, freq, s)` and tag-`2` of dictionary `D`.
Returns the new distinct-color count `s' ∈ {s, s + 1}`. -/
wram_def spRecordColor (fDictLookup fDictIns : ℕ) (D, c, usedCol, freq, s) {
  r := fDictLookup(D, 2, c)
  if r == 0 {
    mem[usedCol + s] := c
    mem[freq + s] := 1
    z := fDictIns(D, 2, c, s)
    return s + 1
  } else {
    idx := r - 1
    old := mem[freq + idx]
    mem[freq + idx] := old + 1
    return s
  }
}

/-- Specification of `spRecordColor`. -/
def spRecordColorSpec (w : ℕ) :
    OSpec DictState (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × (ℕ → ℕ)) where
  pre := fun (D, K, m, μ, cap, s, usedL, freqL, cnt) args ds =>
    ⨆ (c : ℕ) (usedCol : ℕ) (freq : ℕ),
      ⌜args = [D, c, usedCol, freq, s] ∧
        ds (3, 0) = some D ∧ ds (3, 1) = some K ∧
        16 * m ≤ K ∧ SubDictColorsFit μ ds ∧ KeyInRange ds 2 ∧
        1 ≤ c ∧ c ≤ μ ∧ μ + 1 < 2 ^ w ∧ m + 1 < 2 ^ w ∧
        (cnt c = 0 → s < cap) ∧ cnt c + 1 < 2 ^ w ∧
        ColorFreqTableInv m μ cap s usedL freqL cnt ds⌝ *
      Assn.list usedCol usedL * Assn.list freq freqL
  post := fun (D, _, m, μ, cap, s, _, _, cnt) args ds s' ds' =>
    ⨆ (c : ℕ) (usedCol : ℕ) (freq : ℕ) (usedL' : List ℕ) (freqL' : List ℕ),
      ⌜args = [D, c, usedCol, freq, s] ∧
        s' = (if cnt c = 0 then s + 1 else s) ∧
        DictPreservesNonTag2 ds ds' ∧
        ColorFreqTableInv m μ cap s' usedL' freqL' (Function.update cnt c (cnt c + 1)) ds'⌝ *
      Assn.list usedCol usedL' * Assn.list freq freqL'

theorem spRecordColor_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ} (hw : 6 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (spRecordColor dp.fLookup dp.fInsert)) (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((spRecordColorSpec w).withCost fun _ _ => 110) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hLookup := rdictLookup_omeets (w := w) hdp (p := p) isPriv
  have hIns := rdictInsert_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨D, K, m, μ, cap, s, usedL, freqL, cnt⟩ with
    hopen hcap hKm hfit hkey2 hc1 hc2 hμw hmw hs_cap hcnt_w hT
  sep_words
  have hulen := hT.usedL_len
  have hflen := hT.freqL_len
  have hs_le := hT.s_le
  have hcap_le := hT.cap_le
  have h2_lt : 2 < 2 ^ w := by omega
  have h2_tag : (2 : ℕ) % 4 < 3 := by decide
  have hval_lt : ∀ v, ds (2, c) = some v → v + 1 < 2 ^ w := by
    intro v hv
    obtain ⟨hv_lt, _⟩ := (hT.dict_some c v).mp hv
    omega
  sep_step from (D, 2, c) with hr_none hr_some
  sep_step
  · -- `r == 0`: new color `c`
    have hds_none : ds (2, c) = none := hr_none.mp hcond
    have hc_not_mem : c ∉ usedL.take s := by
      intro hmem
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
      rw [List.length_take, hulen] at hj
      have hj_s : j < s := by omega
      have hget' : usedL[j]'(by omega) = c := by simpa using hget
      have hsome := (hT.dict_some c j).mpr ⟨hj_s, hget'⟩
      rw [hds_none] at hsome; cases hsome
    have hcnt0 : cnt c = 0 := by
      by_contra hne
      exact hc_not_mem ((hT.cnt_pos_iff c).mp (Nat.pos_of_ne_zero hne))
    have hs_lt_cap : s < cap := hs_cap hcnt0
    have hs_lt_m : s < m := lt_of_lt_of_le hs_lt_cap hcap_le
    have hcr : ColorInRange ds c := hfit.colorInRange_of_le hc2
    have hlive : ∃ K', ds (3, 1) = some K' ∧
        LiveTagCardLe (Function.update ds (2, c) (some s)) (2 % 4) (K' / 8) :=
      ⟨K, hcap, hT.liveTag2_after_insert (by omega) c s⟩
    sep_step; sep_step
    sep_step from (D, 2, c, s)
    let usedL' := usedL.set s c
    let freqL' := freqL.set s 1
    let ds' := Function.update ds (2, c) (some s)
    let cnt' := Function.update cnt c (cnt c + 1)
    have htake' : usedL'.take (s + 1) = usedL.take s ++ [c] :=
      take_set_append_singleton (by omega)
    have hT' : ColorFreqTableInv m μ cap (s + 1) usedL' freqL' cnt' ds' := {
      usedL_len := by simp [usedL', hulen]
      freqL_len := by simp [freqL', hflen]
      s_le := by omega
      cap_le := hcap_le
      nodup := by rw [htake']; exact List.nodup_append.mpr ⟨hT.nodup, List.nodup_singleton c,
        fun a ha b hb => by simp at hb; subst hb; exact fun heq => hc_not_mem (heq ▸ ha)⟩
      mem_bounds := fun i hi => by
        by_cases his : i = s
        · subst his
          simp only [usedL', freqL', List.getElem_set_self, cnt', Function.update_self, hcnt0]
          exact ⟨hc1, hc2, le_rfl, trivial⟩
        · have hi_s : i < s := by omega
          have hne_c : usedL[i]'(by omega) ≠ c := fun heq => by
            apply hc_not_mem
            rw [← heq]
            have : usedL[i]'(by omega) = (usedL.take s)[i]'(by simp [hulen]; omega) := by simp
            rw [this]; exact List.getElem_mem _
          have hb := hT.mem_bounds i hi_s
          simp only [usedL', freqL', List.getElem_set_ne (Ne.symm his), cnt',
            Function.update_of_ne hne_c]
          exact hb
      cnt_pos_iff := fun d => by
        rw [htake', List.mem_append, List.mem_singleton]
        by_cases hdc : d = c
        · subst hdc; simp [cnt']
        · simp [cnt', hT.cnt_pos_iff d, hdc]
      dict_some := fun d idx => by
        by_cases hdc : d = c
        · subst hdc
          simp only [ds', Function.update_self, Option.some.injEq]
          constructor
          · rintro rfl; exact ⟨by omega, by simp [usedL']⟩
          · rintro ⟨hi, hget⟩
            by_cases his : idx = s
            · exact his.symm
            · exfalso
              have hi_s : idx < s := by omega
              simp only [usedL', List.getElem_set_ne (Ne.symm his)] at hget
              apply hc_not_mem
              rw [← hget]
              have : usedL[idx]'(by omega) = (usedL.take s)[idx]'(by simp [hulen]; omega) := by simp
              rw [this]; exact List.getElem_mem _
        · have hne_k : (2, d) ≠ (2, c) := fun h => hdc (congrArg Prod.snd h)
          rw [show ds' (2, d) = ds (2, d) from Function.update_of_ne hne_k _ ds, hT.dict_some d idx]
          constructor
          · rintro ⟨hi_s, hget⟩
            exact ⟨by omega, by simp [usedL', List.getElem_set_ne (by omega : s ≠ idx), hget]⟩
          · rintro ⟨hi, hget⟩
            by_cases his : idx = s
            · subst his; simp [usedL'] at hget; exact absurd hget.symm hdc
            · exact ⟨by omega, by simpa [usedL', List.getElem_set_ne (Ne.symm his)] using hget⟩
      tag2_only := fun k hk hne => by
        by_cases hkc : k = (2, c)
        · subst hkc; exact ⟨rfl, s, by omega, by simp [usedL']⟩
        · rw [show ds' k = ds k from Function.update_of_ne hkc _ ds] at hne
          obtain ⟨hk1, idx, hi_s, hget⟩ := hT.tag2_only k hk hne
          exact ⟨hk1, idx, by omega, by simp [usedL', List.getElem_set_ne (by omega : s ≠ idx), hget]⟩
    }
    sep_run
    exact DictPreservesNonTag2.update_tag2 ds (by decide) (some s)
  · -- `r ≠ 0`: existing color `c` at `idx = r - 1`
    have hds_some : ds (2, c) = some (r - 1) := (hr_some (r - 1)).mp (by omega)
    obtain ⟨hidx_lt, hused_idx⟩ := (hT.dict_some c (r - 1)).mp hds_some
    have hb_idx := hT.mem_bounds (r - 1) hidx_lt
    have hcnt_pos : 0 < cnt c := by rw [← hused_idx]; omega
    have hcnt_ne0 : cnt c ≠ 0 := by omega
    have hfreq_eq : freqL[r - 1]'(by omega) = cnt c := by rw [← hused_idx]; exact hb_idx.2.2.2
    have hidx_lt_m : r - 1 < m := lt_of_lt_of_le (lt_of_lt_of_le hidx_lt hs_le) hcap_le
    sep_step; sep_step
    have hold_lt : freqL[r - 1]'(by omega) + 1 < 2 ^ w := by rw [hfreq_eq]; exact hcnt_w
    sep_step
    let freqL' := freqL.set (r - 1) (freqL[r - 1]'(by omega) + 1)
    let cnt' := Function.update cnt c (cnt c + 1)
    have hT' : ColorFreqTableInv m μ cap s usedL freqL' cnt' ds := {
      usedL_len := hulen
      freqL_len := by simp [freqL', hflen]
      s_le := hs_le
      cap_le := hcap_le
      nodup := hT.nodup
      mem_bounds := fun i hi => by
        by_cases hri : i = r - 1
        · subst hri
          simp only [freqL', List.getElem_set_self, hused_idx, cnt', Function.update_self]
          exact ⟨hc1, hc2, by omega, by rw [hfreq_eq]⟩
        · have hne_c : usedL[i]'(by omega) ≠ c := fun heq => by
            have hget1 : (usedL.take s)[i]'(by simp [hulen]; omega) =
                (usedL.take s)[r - 1]'(by simp [hulen]; omega) := by
              simp [heq, hused_idx]
            have hfin : (⟨i, by simp [hulen]; omega⟩ : Fin (usedL.take s).length) =
                ⟨r - 1, by simp [hulen]; omega⟩ :=
              List.nodup_iff_injective_getElem.mp hT.nodup hget1
            cases hfin; exact hri rfl
          have hb := hT.mem_bounds i hi
          simp only [freqL', List.getElem_set_ne (Ne.symm hri), cnt', Function.update_of_ne hne_c]
          exact hb
      cnt_pos_iff := fun d => by
        by_cases hdc : d = c
        · subst hdc
          have hmemd : d ∈ usedL.take s := (hT.cnt_pos_iff d).mp hcnt_pos
          simp [cnt', hmemd]
        · simp [cnt', Function.update_of_ne hdc, hT.cnt_pos_iff d]
      dict_some := hT.dict_some
      tag2_only := hT.tag2_only
    }
    sep_run

/-! ### Procedure 2: `spCountColorFreq` (count `colorFreq U` across `ids[0..sz-1]`) -/

/-- Exact prefix color count for the first `t` active u-fans in `idsL`. -/
def prefixColorCount (idMap : ℕ → Option (UFan3 ℕ ℕ)) (idsL : List ℕ) (t : ℕ) (c : ℕ) : ℕ :=
  (idsL.take t).countP fun id =>
    match idMap id with
    | some f => decide (c = f.colorCenter ∨ c = f.colorLeaf₁)
    | none => false

theorem prefixColorCount_zero (idMap : ℕ → Option (UFan3 ℕ ℕ)) (idsL : List ℕ) :
    prefixColorCount idMap idsL 0 = fun _ => 0 := by
  funext c; simp [prefixColorCount]

theorem prefixColorCount_le (idMap : ℕ → Option (UFan3 ℕ ℕ)) (idsL : List ℕ) (t c : ℕ) :
    prefixColorCount idMap idsL t c ≤ t := by
  unfold prefixColorCount
  exact le_trans List.countP_le_length (by simp)

theorem prefixColorCount_step {idMap : ℕ → Option (UFan3 ℕ ℕ)} {idsL : List ℕ} {t : ℕ}
    (ht : t < idsL.length) {f0 : UFan3 ℕ ℕ} (hslot : idMap (idsL[t]'ht) = some f0)
    (hne : f0.colorCenter ≠ f0.colorLeaf₁) :
    Function.update
      (Function.update (prefixColorCount idMap idsL t) f0.colorCenter
        (prefixColorCount idMap idsL t f0.colorCenter + 1))
      f0.colorLeaf₁
      (Function.update (prefixColorCount idMap idsL t) f0.colorCenter
        (prefixColorCount idMap idsL t f0.colorCenter + 1) f0.colorLeaf₁ + 1) =
    prefixColorCount idMap idsL (t + 1) := by
  funext c
  unfold prefixColorCount
  rw [countP_take_succ _ ht, hslot]
  by_cases h1 : c = f0.colorCenter
  · subst h1
    rw [Function.update_of_ne hne, Function.update_self]; simp
  · by_cases h2 : c = f0.colorLeaf₁
    · subst h2
      rw [Function.update_self, Function.update_of_ne hne.symm]; simp
    · rw [Function.update_of_ne h2, Function.update_of_ne h1]; simp [h1, h2]

theorem prefixColorCount_full {m : ℕ} {G : EdgeGraph ℕ ℕ} {μ : ℕ} {χ : ℕ → Option ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {idsL : List ℕ}
    (hU : IsSeparableUFans G μ χ U)
    (hnd : idsL.Nodup) (hfin : idsL.toFinset = ufan3IdSet m idMap)
    (hmemU : ∀ id f, idMap id = some f → f ∈ U)
    (hUid : ∀ f ∈ U, ∃ id < m, idMap id = some f)
    (hinj : ∀ id₁ id₂ f, idMap id₁ = some f → idMap id₂ = some f → id₁ = id₂) (c : ℕ) :
    prefixColorCount idMap idsL idsL.length c = colorFreq U c := by
  have h1 := count_ids_eq_card_filter hnd hfin hmemU hUid hinj
    (fun f => decide (c = f.colorCenter ∨ c = f.colorLeaf₁))
  change (idsL.take idsL.length).countP _ = colorFreq U c
  rw [List.take_length]
  refine h1.trans (congrArg Finset.card ?_)
  ext f
  simp only [Finset.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hfU, hc⟩
    refine ⟨hfU, ?_⟩
    rw [(hU.mem_ufan f hfU).type_eq]; simp [hc]
  · rintro ⟨hfU, hc⟩
    rw [(hU.mem_ufan f hfU).type_eq] at hc
    exact ⟨hfU, by simpa using hc⟩

/-- Scan `ids[0 .. sz - 1]` and populate `usedCol[0..s-1]`, `freq[0..s-1]`, and tag-`2` of `D`
with the color frequencies of `U`, returning `s = |usedColors U|`. -/
wram_def spCountColorFreq (fReadRec fRecordColor : ℕ) (uH, D, ids, sz, usedCol, freq, recBuf) {
  s := 0
  for t in 0 .. sz {
    id := mem[ids + t]
    lv := fReadRec(uH, id, recBuf)
    cu := mem[recBuf + 6]
    cv := mem[recBuf + 7]
    s := fRecordColor(D, cu, usedCol, freq, s)
    s := fRecordColor(D, cv, usedCol, freq, s)
    d := 0
  }
  return s
}

/-- Specification of `spCountColorFreq`. -/
def spCountColorFreqSpec (w : ℕ) :
    OSpec DictState (UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × List ℕ) where
  pre := fun (uCfg, G, χ, U, idMap, idsL) args ds =>
    ⨆ (uH : ℕ) (ids : ℕ) (usedCol : ℕ) (freq : ℕ) (recBuf : ℕ),
      ⌜args = [uH, uCfg.dictH, ids, U.card, usedCol, freq, recBuf] ∧
        IsSeparableUFans G uCfg.μ χ U ∧
        DictTag2Empty ds ∧ KeyInRange ds 2 ∧
        idsL.Nodup ∧ idsL.toFinset = ufan3IdSet uCfg.m idMap⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list ids idsL *
      Assn.free usedCol uCfg.m * Assn.free freq uCfg.m * Assn.free recBuf 9
  post := fun (uCfg, G, _, U, idMap, idsL) args ds s ds' =>
    ⨆ (uH : ℕ) (ids : ℕ) (usedCol : ℕ) (freq : ℕ) (recBuf : ℕ)
      (usedL : List ℕ) (freqL : List ℕ) (recOut : List ℕ),
      ⌜args = [uH, uCfg.dictH, ids, U.card, usedCol, freq, recBuf] ∧
        s = (usedColors U).card ∧
        DictPreservesNonTag2 ds ds' ∧
        ColorFreqTableInv uCfg.m uCfg.μ (2 * U.card) s usedL freqL (colorFreq U) ds' ∧
        recOut.length = 9⌝ *
      ufan3DS w uH uCfg G U idMap ds' *
      Assn.list ids idsL *
      Assn.list usedCol usedL * Assn.list freq freqL * Assn.list recBuf recOut

theorem spCountColorFreq_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadRec fRecordColor : ℕ} (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (spCountColorFreq fReadRec fRecordColor)) (isPriv : ℕ → Bool)
    (hRead : OMeets (rdictOracle w dp isPriv) w p fReadRec
      (((u3ReadRecSpec w).withCost fun _ _ => 135).toOSpec DictState))
    (hRec : OMeets (rdictOracle w dp isPriv) w p fRecordColor
      ((spRecordColorSpec w).withCost fun _ _ => 110)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((spCountColorFreqSpec w).withCost fun x _ => 430 * x.2.2.2.1.card + 40) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨uCfg, G, χ, U, idMap, idsL⟩ with hU htag2 hkey2 hnd hfin
  sep_words
  have hlen : idsL.length = U.card := ids_length_eq_card hwords_9 hnd hfin
  have h2U : 2 * U.card ≤ uCfg.m := by
    have := hwords_1.two_mul_card_le_edges; rw [hwords, Finset.card_range] at this; exact this
  have hμw : uCfg.μ + 1 < 2 ^ w := hwords_2.μ_lt
  have hmw : uCfg.m + 1 < 2 ^ w := by have := hwords_2.rec_lt; wr_omega
  sep_apply (show Assn.free usedCol uCfg.m = Assn.list usedCol (List.replicate uCfg.m 0) by rfl)
  sep_apply (show Assn.free freq uCfg.m = Assn.list freq (List.replicate uCfg.m 0) by rfl)
  sep_apply (show Assn.free recBuf 9 = Assn.list recBuf (List.replicate 9 0) by rfl)
  sep_step
  sep_for
    (fun t (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × DictState) =>
      let (sv, idv, lvv, cuv, cvv, dv, uL, fL, rL, dsCur) := st
      ⟨[uH, uCfg.dictH, ids, U.card, usedCol, freq, recBuf, sv, t, idv, lvv, cuv, cvv, dv], dsCur,
       t ≤ U.card ∧ sv ≤ 2 * t ∧ rL.length = 9 ∧
         DictPreservesNonTag2 ds dsCur ∧
         ColorFreqTableInv uCfg.m uCfg.μ (2 * U.card) sv uL fL (prefixColorCount idMap idsL t) dsCur,
       400 * (U.card - t) + 10,
       [ufan3DS w uH uCfg G U idMap dsCur, Assn.list ids idsL,
        Assn.list usedCol uL, Assn.list freq fL, Assn.list recBuf rL]⟩)
    with ⟨sv, idv, lvv, cuv, cvv, dv, uL, fL, rL, dsCur⟩
  · have ht_lt : t < idsL.length := by wr_omega
    obtain ⟨hid_lt, f0, hslot⟩ := ids_mem_spec hfin (List.getElem_mem ht_lt)
    have hfU : f0 ∈ U := hwords_10 (idsL[t]'ht_lt) f0 hslot
    have huf := hU.mem_ufan f0 hfU
    have hvf := hwords_1.mem_valid f0 hfU
    have hcu1 : 1 ≤ f0.colorCenter := hvf.colorCenter_pos
    have hcu2 : f0.colorCenter ≤ uCfg.μ := hvf.colorCenter_le
    have hcv1 : 1 ≤ f0.colorLeaf₁ := hvf.colorLeaf₁_pos
    have hcv2 : f0.colorLeaf₁ ≤ uCfg.μ := hvf.colorLeaf₁_le
    have hopenCur : dsCur (3, 0) = some uCfg.dictH := (hinv_3 (3, 0) (by decide)).trans hwords_4
    have hcapCur : dsCur (3, 1) = some uCfg.dictK := (hinv_3 (3, 1) (by decide)).trans hwords_5
    have hfitCur : SubDictColorsFit uCfg.μ dsCur :=
      hwords_7.of_eq_colors (hinv_3 keyDictColors (by decide))
    have hkey2Cur : KeyInRange dsCur 2 := fun B hB =>
      hkey2 B ((hinv_3 keyDictKeys (by decide)).symm.trans hB)
    have hcnt1_w : prefixColorCount idMap idsL t f0.colorCenter + 1 < 2 ^ w := by
      have := prefixColorCount_le idMap idsL t f0.colorCenter; wr_omega
    sep_step
    sep_step from (uCfg, G, U, idMap, dsCur, rL)
    sep_step; simp [hslot, ufan3Record] at hcu; subst hcu
    sep_step; simp [hslot, ufan3Record] at hcv; subst hcv
    sep_step from (uCfg.dictH, uCfg.dictK, uCfg.m, uCfg.μ, 2 * U.card, sv, uL, fL,
      prefixColorCount idMap idsL t) with hpres1 hT1
    sep_apply ufan3DS_of_preservesNonTag2 hpres1
    have hopen1 : ds_1 (3, 0) = some uCfg.dictH := (hpres1 (3, 0) (by decide)).trans hopenCur
    have hcap1 : ds_1 (3, 1) = some uCfg.dictK := (hpres1 (3, 1) (by decide)).trans hcapCur
    have hfit1 : SubDictColorsFit uCfg.μ ds_1 := hfitCur.of_eq_colors (hpres1 keyDictColors (by decide))
    have hkey2_1 : KeyInRange ds_1 2 := fun B hB =>
      hkey2Cur B ((hpres1 keyDictKeys (by decide)).symm.trans hB)
    set s1 := if prefixColorCount idMap idsL t f0.colorCenter = 0 then sv + 1 else sv
    have hs1_le : s1 ≤ 2 * t + 1 := by dsimp only [s1]; split_ifs <;> omega
    have hcnt2_w : Function.update (prefixColorCount idMap idsL t) f0.colorCenter
        (prefixColorCount idMap idsL t f0.colorCenter + 1) f0.colorLeaf₁ + 1 < 2 ^ w := by
      rw [Function.update_of_ne huf.colorCenter_ne_leaf₁.symm]
      have := prefixColorCount_le idMap idsL t f0.colorLeaf₁; wr_omega
    sep_step from (uCfg.dictH, uCfg.dictK, uCfg.m, uCfg.μ, 2 * U.card, s1, usedL', freqL',
      Function.update (prefixColorCount idMap idsL t) f0.colorCenter
        (prefixColorCount idMap idsL t f0.colorCenter + 1)) with _ hpres2 hT2
    sep_apply ufan3DS_of_preservesNonTag2 hpres2
    have hupd_eq := prefixColorCount_step ht_lt hslot huf.colorCenter_ne_leaf₁
    rw [hupd_eq] at hT2
    sep_run
    · rw [hs_1]; split_ifs <;> omega
    · exact (hinv_3.trans hpres1).trans hpres2
  · have hcnt_eq : prefixColorCount idMap idsL U.card = colorFreq U := by
      funext c; rw [← hlen]; exact prefixColorCount_full hU hnd hfin hwords_10 hwords_11 hwords_12 c
    rw [hcnt_eq] at hinv_4
    have hs_eq : sv = (usedColors U).card := by
      have hset : (uL.take sv).toFinset = usedColors U := by
        ext c
        rw [List.mem_toFinset, ← hinv_4.cnt_pos_iff c, colorFreq_pos_iff_mem_usedColors]
      rw [← hset, List.toFinset_card_of_nodup hinv_4.nodup, List.length_take, hinv_4.usedL_len]
      have := hinv_4.s_le; omega
    sep_run
  · rw [prefixColorCount_zero]; exact ColorFreqTableInv.empty h2U htag2

/-! ### Bucket sort (`spBucketCountAndPrefix` and `spBucketScatterAndZero`) -/

/-- Number of entries among `0 .. i - 1` of `freqL` equal to `g`. -/
def freqCountPrefix (freqL : List ℕ) (i g : ℕ) : ℕ :=
  (freqL.take i).count g

/-- Starting position in `sorted` for frequency bucket `g` (1-based `1 ≤ g ≤ sz`):
sum of counts of all strictly larger frequencies `h ∈ (g, sz]`. -/
def bucketStart (freqL : List ℕ) (s sz g : ℕ) : ℕ :=
  ∑ h ∈ Finset.Ioc g sz, freqCountPrefix freqL s h

theorem freqCountPrefix_zero (freqL : List ℕ) (g : ℕ) : freqCountPrefix freqL 0 g = 0 := by
  simp [freqCountPrefix]

theorem freqCountPrefix_step {freqL : List ℕ} {i : ℕ} (hi : i < freqL.length) (g : ℕ) :
    freqCountPrefix freqL (i + 1) g =
      freqCountPrefix freqL i g + if freqL[i]'hi = g then 1 else 0 := by
  unfold freqCountPrefix
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.count_append,
    List.count_singleton]
  simp only [beq_iff_eq]

theorem sum_freqCountPrefix {freqL : List ℕ} {s sz : ℕ} (hs : s ≤ freqL.length)
    (hfb : ∀ i (hi : i < s), 1 ≤ freqL[i]'(by omega) ∧ freqL[i]'(by omega) ≤ sz) :
    ∑ h ∈ Finset.Icc 1 sz, freqCountPrefix freqL s h = s := by
  induction s with
  | zero => simp [freqCountPrefix]
  | succ s ih =>
    have hs' : s ≤ freqL.length := by omega
    have hfb' : ∀ i (hi : i < s), 1 ≤ freqL[i]'(by omega) ∧ freqL[i]'(by omega) ≤ sz :=
      fun i hi => hfb i (by omega)
    have hstep : ∀ h ∈ Finset.Icc 1 sz,
        freqCountPrefix freqL (s + 1) h =
          freqCountPrefix freqL s h + if freqL[s]'(by omega) = h then 1 else 0 :=
      fun h _ => freqCountPrefix_step (by omega) h
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ih hs' hfb']
    have hmem : freqL[s]'(by omega) ∈ Finset.Icc 1 sz := Finset.mem_Icc.mpr (hfb s (by omega))
    rw [Finset.sum_ite_eq (Finset.Icc 1 sz) (freqL[s]'(by omega))]
    simp [hmem]

theorem bucketStart_add_count_le {freqL : List ℕ} {s sz : ℕ} (hs : s ≤ freqL.length)
    (hfb : ∀ i (hi : i < s), 1 ≤ freqL[i]'(by omega) ∧ freqL[i]'(by omega) ≤ sz)
    {g : ℕ} (hg1 : 1 ≤ g) (hg2 : g ≤ sz) :
    bucketStart freqL s sz g + freqCountPrefix freqL s g ≤ s := by
  unfold bucketStart
  have hsub : insert g (Finset.Ioc g sz) ⊆ Finset.Icc 1 sz := by
    intro h hh
    simp only [Finset.mem_insert, Finset.mem_Ioc, Finset.mem_Icc] at hh ⊢
    rcases hh with rfl | ⟨h1, h2⟩ <;> omega
  have hnot : g ∉ Finset.Ioc g sz := by simp
  calc (∑ h ∈ Finset.Ioc g sz, freqCountPrefix freqL s h) + freqCountPrefix freqL s g
      = ∑ h ∈ insert g (Finset.Ioc g sz), freqCountPrefix freqL s h := by
          rw [Finset.sum_insert hnot]; omega
    _ ≤ ∑ h ∈ Finset.Icc 1 sz, freqCountPrefix freqL s h :=
          Finset.sum_le_sum_of_subset hsub
    _ = s := sum_freqCountPrefix hs hfb

theorem bucketStart_step {freqL : List ℕ} {s sz g : ℕ} (hg : g < sz) :
    bucketStart freqL s sz g = bucketStart freqL s sz (g + 1) + freqCountPrefix freqL s (g + 1) := by
  unfold bucketStart
  have hunion : Finset.Ioc g sz = insert (g + 1) (Finset.Ioc (g + 1) sz) := by
    ext h; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [hunion, Finset.sum_insert (by simp)]
  omega

theorem bucketStart_top (freqL : List ℕ) (s sz : ℕ) : bucketStart freqL s sz sz = 0 := by
  simp [bucketStart]

theorem bucketStart_add_le_bucketStart {freqL : List ℕ} {s sz g₁ g₂ : ℕ}
    (hlt : g₁ < g₂) (hg2 : g₂ ≤ sz) :
    bucketStart freqL s sz g₂ + freqCountPrefix freqL s g₂ ≤ bucketStart freqL s sz g₁ := by
  unfold bucketStart
  have hsub : insert g₂ (Finset.Ioc g₂ sz) ⊆ Finset.Ioc g₁ sz := by
    intro h hh
    simp only [Finset.mem_insert, Finset.mem_Ioc] at hh ⊢
    rcases hh with rfl | ⟨h1, h2⟩ <;> omega
  have hnot : g₂ ∉ Finset.Ioc g₂ sz := by simp
  calc (∑ h ∈ Finset.Ioc g₂ sz, freqCountPrefix freqL s h) + freqCountPrefix freqL s g₂
      = ∑ h ∈ insert g₂ (Finset.Ioc g₂ sz), freqCountPrefix freqL s h := by
          rw [Finset.sum_insert hnot]; omega
    _ ≤ ∑ h ∈ Finset.Ioc g₁ sz, freqCountPrefix freqL s h :=
          Finset.sum_le_sum_of_subset hsub

/-- Bucket-sort part 1: count frequencies `freq[0..s-1]` in `bucket[1..sz]` and compute reverse
prefix sums `bucket[g] = bucketStart freqL s sz g` for `1 ≤ g ≤ sz` (`MeetsPriv`). -/
wram_def spBucketCountAndPrefix (freq, bucket, sz, s) {
  for i in 0 .. s {
    fv := mem[freq + i]
    mem[bucket + fv] := mem[bucket + fv] + 1
  }
  acc := 0
  for step in 0 .. sz {
    fv := sz - step
    cnt := mem[bucket + fv]
    mem[bucket + fv] := acc
    acc := acc + cnt
  }
  return 0
}

/-- Specification of `spBucketCountAndPrefix`. -/
def spBucketCountAndPrefixSpec : Spec (ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (m, sz, s, freqL) args =>
    ⨆ (freq : ℕ) (bucket : ℕ),
      ⌜args = [freq, bucket, sz, s] ∧
        freqL.length = m ∧ sz < m ∧ s ≤ m ∧
        (∀ i < s, 1 ≤ freqL.getD i 0 ∧ freqL.getD i 0 ≤ sz)⌝ *
      Assn.list freq freqL * Assn.free bucket m
  post := fun (m, sz, s, freqL) args r =>
    ⨆ (freq : ℕ) (bucket : ℕ) (bL : List ℕ),
      ⌜args = [freq, bucket, sz, s] ∧ r = 0 ∧
        bL.length = m ∧
        (∀ g, 1 ≤ g → g ≤ sz → bL.getD g 0 = bucketStart freqL s sz g) ∧
        (∀ g, sz < g → g < m → bL.getD g 0 = 0) ∧ bL.getD 0 0 = 0⌝ *
      Assn.list freq freqL * Assn.list bucket bL

private structure PrefixSumInv (m sz s : ℕ) (freqL : List ℕ) (step accv : ℕ) (bL2 : List ℕ) : Prop where
  step_le : step ≤ sz
  b_len : bL2.length = m
  acc_eq : accv = bucketStart freqL s sz (sz - step)
  b_lo : ∀ g, 1 ≤ g → g ≤ sz - step → bL2.getD g 0 = freqCountPrefix freqL s g
  b_mid : ∀ g, sz - step < g → g ≤ sz → bL2.getD g 0 = bucketStart freqL s sz g
  b_hi : ∀ g, sz < g → g < m → bL2.getD g 0 = 0
  b_zero : bL2.getD 0 0 = 0

theorem spBucketCountAndPrefix_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 6 < 2 ^ w)
    (hp : p.procs[f]? = some spBucketCountAndPrefix) :
    MeetsPriv w p f (spBucketCountAndPrefixSpec.withCost fun x _ => 35 * x.2.2.1 + 35 * x.2.1 + 40) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨m, sz, s, freqL⟩ with hflen hszm hsm hfb
  rw [Assn.free]
  sep_words
  have hs_lt : s < 2 ^ w := hwords_6
  have hfb' : ∀ i (hi : i < s), 1 ≤ freqL[i]'(by omega) ∧ freqL[i]'(by omega) ≤ sz :=
    fun i hi => by rw [← List.getD_eq_getElem _ _ (by omega)]; exact hfb i hi
  -- Loop 1: count frequencies
  sep_for
    (fun i (st : ℕ × List ℕ) =>
      let (fvv, bL) := st
      ⟨[freq, bucket, sz, s, i, fvv, 0, 0, 0], (),
       i ≤ s ∧ bL.length = m ∧
         (∀ g, 1 ≤ g → g ≤ sz → bL.getD g 0 = freqCountPrefix freqL i g) ∧
         (∀ g, sz < g → g < m → bL.getD g 0 = 0) ∧ bL.getD 0 0 = 0,
       25 * (s - i) + 35 * sz + 25,
       [Assn.list freq freqL, Assn.list bucket bL]⟩)
    with ⟨fvv, bL⟩
  · have hi_len : i < freqL.length := by omega
    have hbi := hfb' i hhi
    have hfv_lt_b : freqL[i]'hi_len < bL.length := by omega
    have hval_lt : bL[freqL[i]'hi_len]'hfv_lt_b + 1 < 2 ^ w := by
      have heq : bL[freqL[i]'hi_len]'hfv_lt_b = freqCountPrefix freqL i (freqL[i]'hi_len) := by
        rw [← List.getD_eq_getElem _ _ hfv_lt_b]; exact hinv_2 _ hbi.1 hbi.2
      have hle : freqCountPrefix freqL i (freqL[i]'hi_len) ≤ i :=
        le_trans List.count_le_length (by simp)
      omega
    sep_run
    · intro g hg1 hg2
      rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; omega), List.getElem_set]
      rw [freqCountPrefix_step hi_len g]
      by_cases heq : freqL[i]'hi_len = g
      · subst heq; simp only [↓reduceIte]
        rw [← List.getD_eq_getElem _ _ hfv_lt_b, hinv_2 _ hbi.1 hbi.2]
      · simp only [heq, ↓reduceIte, add_zero]
        rw [← List.getD_eq_getElem _ _ (by omega), hinv_2 g hg1 hg2]
    · intro g hg1 hg2
      rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; omega),
        List.getElem_set_ne (by omega : freqL[i]'hi_len ≠ g),
        ← List.getD_eq_getElem _ _ (by omega)]
      exact hinv_3 g hg1 hg2
    · rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; omega),
        List.getElem_set_ne (by omega : freqL[i]'hi_len ≠ 0),
        ← List.getD_eq_getElem _ _ (by omega)]
      exact hinv_4
  · -- Loop 2: reverse prefix sums
    sep_step
    sep_for
      (fun step (st : ℕ × ℕ × ℕ × List ℕ) =>
        let (accv, fv2, cntv, bL2) := st
        ⟨[freq, bucket, sz, s, s, fv2, accv, step, cntv], (),
         PrefixSumInv m sz s freqL step accv bL2,
         25 * (sz - step) + 10,
         [Assn.list freq freqL, Assn.list bucket bL2]⟩)
      with ⟨accv, fv2, cntv, bL2⟩
    · have hfv_pos : 1 ≤ sz - step := by omega
      have hfv_le : sz - step ≤ sz := by omega
      have hfv_lt : sz - step < bL2.length := by have := hinv_5.b_len; omega
      have hacc_eq : accv = bucketStart freqL s sz (sz - step) := hinv_5.acc_eq
      have hcnt_eq : bL2[sz - step]'hfv_lt = freqCountPrefix freqL s (sz - step) := by
        rw [← List.getD_eq_getElem _ _ hfv_lt]; exact hinv_5.b_lo _ hfv_pos le_rfl
      have hsum_le : accv + bL2[sz - step]'hfv_lt ≤ s := by
        rw [hacc_eq, hcnt_eq]
        exact bucketStart_add_count_le (by omega) hfb' hfv_pos hfv_le
      sep_step; sep_step; sep_step; sep_step
      exact {
        step_le := by omega
        b_len := by simp [hinv_5.b_len]
        acc_eq := by
          have hb := bucketStart_step (freqL := freqL) (s := s) (sz := sz) (g := sz - (step + 1)) (by omega)
          have hsub : sz - (step + 1) + 1 = sz - step := by omega
          rw [hsub] at hb
          rw [hcnt, hacc_eq, hcnt_eq, hb]
        b_lo := fun g hg1 hg2 => by
          rw [List.getD_eq_getElem _ _ (by simp [hinv_5.b_len]; omega),
            List.getElem_set_ne (by omega : sz - step ≠ g),
            ← List.getD_eq_getElem _ _ (by have := hinv_5.b_len; omega)]
          exact hinv_5.b_lo g hg1 (by omega)
        b_mid := fun g hg1 hg2 => by
          rw [List.getD_eq_getElem _ _ (by simp [hinv_5.b_len]; omega), List.getElem_set]
          by_cases heq : sz - step = g
          · subst heq; simp [hacc_eq]
          · simp only [heq, ↓reduceIte]
            rw [← List.getD_eq_getElem _ _ (by have := hinv_5.b_len; omega)]
            exact hinv_5.b_mid g (by omega) hg2
        b_hi := fun g hg1 hg2 => by
          rw [List.getD_eq_getElem _ _ (by simp [hinv_5.b_len]; omega),
            List.getElem_set_ne (by omega : sz - step ≠ g),
            ← List.getD_eq_getElem _ _ (by have := hinv_5.b_len; omega)]
          exact hinv_5.b_hi g hg1 hg2
        b_zero := by
          rw [List.getD_eq_getElem _ _ (by simp [hinv_5.b_len]; omega),
            List.getElem_set_ne (by omega : sz - step ≠ 0),
            ← List.getD_eq_getElem _ _ (by have := hinv_5.b_len; omega)]
          exact hinv_5.b_zero
      }
    · sep_run
      · exact hinv_5.b_len
      · intro g hg1 hg2; exact hinv_5.b_mid g (by omega) hg2
      · exact hinv_5.b_hi
      · exact hinv_5.b_zero
    · exact {
        step_le := Nat.zero_le _
        b_len := hinv_1
        acc_eq := by simp [bucketStart_top]
        b_lo := fun g hg1 hg2 => hinv_2 g hg1 (by omega)
        b_mid := fun _ hg1 hg2 => by omega
        b_hi := hinv_3
        b_zero := hinv_4
      }
  · intro _ _ _; simp [freqCountPrefix]

/-! ### Bucket-sort part 2: `spBucketScatterAndZero` -/

/-- Set of filled output positions in `sorted[0..s-1]` after scattering the first `i` entries of
`usedL[0..s-1]`. -/
def filledBucketPos (freqL : List ℕ) (s sz i : ℕ) : Finset ℕ :=
  (Finset.Icc 1 sz).biUnion fun g =>
    Finset.Ico (bucketStart freqL s sz g) (bucketStart freqL s sz g + freqCountPrefix freqL i g)

theorem mem_filledBucketPos {freqL : List ℕ} {s sz i p : ℕ} :
    p ∈ filledBucketPos freqL s sz i ↔
      ∃ g ∈ Finset.Icc 1 sz,
        bucketStart freqL s sz g ≤ p ∧ p < bucketStart freqL s sz g + freqCountPrefix freqL i g := by
  simp [filledBucketPos, Finset.mem_biUnion, Finset.mem_Ico]

theorem bucket_interval_disjoint {freqL : List ℕ} {s sz g₁ g₂ p : ℕ}
    (hg₁ : g₁ ∈ Finset.Icc 1 sz) (hg₂ : g₂ ∈ Finset.Icc 1 sz)
    (h1a : bucketStart freqL s sz g₁ ≤ p) (h1b : p < bucketStart freqL s sz g₁ + freqCountPrefix freqL s g₁)
    (h2a : bucketStart freqL s sz g₂ ≤ p) (h2b : p < bucketStart freqL s sz g₂ + freqCountPrefix freqL s g₂) :
    g₁ = g₂ := by
  rcases lt_trichotomy g₁ g₂ with hlt | heq | hgt
  · have := bucketStart_add_le_bucketStart (freqL := freqL) (s := s) (sz := sz) hlt (Finset.mem_Icc.mp hg₂).2
    omega
  · exact heq
  · have := bucketStart_add_le_bucketStart (freqL := freqL) (s := s) (sz := sz) hgt (Finset.mem_Icc.mp hg₁).2
    omega

theorem freqCountPrefix_mono (freqL : List ℕ) {i₁ i₂ : ℕ} (hle : i₁ ≤ i₂) (g : ℕ) :
    freqCountPrefix freqL i₁ g ≤ freqCountPrefix freqL i₂ g := by
  unfold freqCountPrefix
  have htake : freqL.take i₂ = freqL.take i₁ ++ (freqL.drop i₁).take (i₂ - i₁) := by
    rw [← List.take_add, show i₁ + (i₂ - i₁) = i₂ by omega]
  rw [htake, List.count_append]
  omega

theorem filledBucketPos_full {freqL : List ℕ} {s sz : ℕ} (hs : s ≤ freqL.length)
    (hfb : ∀ i (hi : i < s), 1 ≤ freqL[i]'(by omega) ∧ freqL[i]'(by omega) ≤ sz) :
    filledBucketPos freqL s sz s = Finset.range s := by
  have hsub : filledBucketPos freqL s sz s ⊆ Finset.range s := by
    intro p hp
    obtain ⟨g, hg, _, hlt⟩ := mem_filledBucketPos.mp hp
    have hle := bucketStart_add_count_le hs hfb (Finset.mem_Icc.mp hg).1 (Finset.mem_Icc.mp hg).2
    exact Finset.mem_range.mpr (by omega)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 sz : Set ℕ) fun g =>
      Finset.Ico (bucketStart freqL s sz g) (bucketStart freqL s sz g + freqCountPrefix freqL s g) := by
    intro g₁ hg₁ g₂ hg₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_Ico] at hp1 hp2
    exact hne (bucket_interval_disjoint hg₁ hg₂ hp1.1 hp1.2 hp2.1 hp2.2)
  have hcard : (filledBucketPos freqL s sz s).card = s := by
    unfold filledBucketPos
    rw [Finset.card_biUnion hdisj]
    have hsum : ∀ g ∈ Finset.Icc 1 sz,
        (Finset.Ico (bucketStart freqL s sz g) (bucketStart freqL s sz g + freqCountPrefix freqL s g)).card =
        freqCountPrefix freqL s g := fun g _ => by simp
    rw [Finset.sum_congr rfl hsum, sum_freqCountPrefix hs hfb]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, hcard])

/-- Scatter `usedCol[0..s-1]` into `sorted[0..s-1]` by decreasing frequency and zero `bucket[0..sz]`
(`MeetsPriv`). -/
wram_def spBucketScatterAndZero (usedCol, freq, bucket, sorted, sz, s) {
  for i in 0 .. s {
    c := mem[usedCol + i]
    fv := mem[freq + i]
    pos := mem[bucket + fv]
    mem[sorted + pos] := c
    mem[bucket + fv] := pos + 1
  }
  for fv in 0 .. sz + 1 {
    mem[bucket + fv] := 0
  }
  return 0
}

/-- Specification of `spBucketScatterAndZero`: produces `sortedL` whose first `s` elements are
duplicate-free, equal as a set to `(usedL.take s).toFinset`, and sorted in non-increasing order of
`cnt`, while returning `bucket` completely zeroed (`Assn.free bucket m`). -/
def spBucketScatterAndZeroSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × (ℕ → ℕ)) where
  pre := fun (m, sz, s, usedL, freqL, bL, cnt) args =>
    ⨆ (usedCol : ℕ) (freq : ℕ) (bucket : ℕ) (sorted : ℕ),
      ⌜args = [usedCol, freq, bucket, sorted, sz, s] ∧
        usedL.length = m ∧ freqL.length = m ∧ bL.length = m ∧ sz < m ∧ s ≤ m ∧ m < 2 ^ w ∧
        (usedL.take s).Nodup ∧
        (∀ i < s, 1 ≤ freqL.getD i 0 ∧ freqL.getD i 0 ≤ sz ∧
          freqL.getD i 0 = cnt (usedL.getD i 0)) ∧
        (∀ g, 1 ≤ g → g ≤ sz → bL.getD g 0 = bucketStart freqL s sz g) ∧
        (∀ g, sz < g → g < m → bL.getD g 0 = 0) ∧ bL.getD 0 0 = 0⌝ *
      Assn.list usedCol usedL * Assn.list freq freqL * Assn.list bucket bL * Assn.free sorted m
  post := fun (m, sz, s, usedL, freqL, _, cnt) args r =>
    ⨆ (usedCol : ℕ) (freq : ℕ) (bucket : ℕ) (sorted : ℕ) (sortedL : List ℕ),
      ⌜args = [usedCol, freq, bucket, sorted, sz, s] ∧ r = 0 ∧
        sortedL.length = m ∧
        (sortedL.take s).Nodup ∧
        (sortedL.take s).toFinset = (usedL.take s).toFinset ∧
        (∀ p₁ p₂, p₁ ≤ p₂ → p₂ < s →
          cnt (sortedL.getD p₂ 0) ≤ cnt (sortedL.getD p₁ 0))⌝ *
      Assn.list usedCol usedL * Assn.list freq freqL * Assn.free bucket m * Assn.list sorted sortedL

private structure ScatterInv (m sz s : ℕ) (usedL freqL : List ℕ) (cnt : ℕ → ℕ)
    (i : ℕ) (bCur sCur : List ℕ) : Prop where
  i_le : i ≤ s
  b_len : bCur.length = m
  s_len : sCur.length = m
  b_eq : ∀ g, 1 ≤ g → g ≤ sz → bCur.getD g 0 = bucketStart freqL s sz g + freqCountPrefix freqL i g
  b_hi : ∀ g, sz < g → g < m → bCur.getD g 0 = 0
  b_zero : bCur.getD 0 0 = 0
  pos_bucket : ∀ p ∈ filledBucketPos freqL s sz i, ∀ g ∈ Finset.Icc 1 sz,
    bucketStart freqL s sz g ≤ p → p < bucketStart freqL s sz g + freqCountPrefix freqL i g →
    cnt (sCur.getD p 0) = g
  image_eq : (filledBucketPos freqL s sz i).image (fun p => sCur.getD p 0) = (usedL.take i).toFinset
  injOn : Set.InjOn (fun p => sCur.getD p 0) (filledBucketPos freqL s sz i : Set ℕ)

theorem spBucketScatterAndZero_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 6 < 2 ^ w)
    (hp : p.procs[f]? = some spBucketScatterAndZero) :
    MeetsPriv w p f ((spBucketScatterAndZeroSpec w).withCost fun x _ => 45 * x.2.2.1 + 35 * x.2.1 + 80) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨m, sz, s, usedL, freqL, bL, cnt⟩ with
    hulen hflen hblen hszm hsm hm_lt hnd hfb hbStart hbHi hb0
  rw [Assn.free]
  sep_words
  have hfb' : ∀ i (hi : i < s), 1 ≤ freqL[i]'(by omega) ∧ freqL[i]'(by omega) ≤ sz ∧
      freqL[i]'(by omega) = cnt (usedL[i]'(by omega)) := fun i hi => by
    rw [← List.getD_eq_getElem freqL 0 (by omega), ← List.getD_eq_getElem usedL 0 (by omega)]
    exact hfb i hi
  have hfb2 : ∀ i (hi : i < s), 1 ≤ freqL[i]'(by omega) ∧ freqL[i]'(by omega) ≤ sz :=
    fun i hi => ⟨(hfb' i hi).1, (hfb' i hi).2.1⟩
  -- Loop 1: scatter
  sep_for
    (fun i (st : ℕ × ℕ × ℕ × List ℕ × List ℕ) =>
      let (cv, fvv, posv, bCur, sCur) := st
      ⟨[usedCol, freq, bucket, sorted, sz, s, i, cv, fvv, posv], (),
       ScatterInv m sz s usedL freqL cnt i bCur sCur,
       35 * (s - i) + 30 * sz + 60,
       [Assn.list usedCol usedL, Assn.list freq freqL, Assn.list bucket bCur, Assn.list sorted sCur]⟩)
    with ⟨cv, fvv, posv, bCur, sCur⟩
  · have hi_u : i < usedL.length := by omega
    have hi_f : i < freqL.length := by omega
    obtain ⟨hf1, hf2, hfcnt⟩ := hfb' i hhi
    have hg_lt_b : freqL[i]'hi_f < bCur.length := by have := hinv.b_len; omega
    have hpos_eq : bCur[freqL[i]'hi_f]'hg_lt_b =
        bucketStart freqL s sz (freqL[i]'hi_f) + freqCountPrefix freqL i (freqL[i]'hi_f) := by
      rw [← List.getD_eq_getElem _ _ hg_lt_b]; exact hinv.b_eq _ hf1 hf2
    have hcnt_lt_full : freqCountPrefix freqL i (freqL[i]'hi_f) < freqCountPrefix freqL s (freqL[i]'hi_f) := by
      have h1 : freqCountPrefix freqL (i + 1) (freqL[i]'hi_f) ≤ freqCountPrefix freqL s (freqL[i]'hi_f) :=
        freqCountPrefix_mono freqL (by omega) _
      have h2 := freqCountPrefix_step hi_f (freqL[i]'hi_f)
      simp only [↓reduceIte] at h2
      omega
    have hpos_lt_s : bCur[freqL[i]'hi_f]'hg_lt_b < s := by
      have hle := bucketStart_add_count_le (by omega) hfb2 hf1 hf2
      omega
    have hpos_lt_m : bCur[freqL[i]'hi_f]'hg_lt_b < m := lt_of_lt_of_le hpos_lt_s hsm
    have hpos_lt_sCur : bCur[freqL[i]'hi_f]'hg_lt_b < sCur.length := by have := hinv.s_len; omega
    have hpos_not_mem : bCur[freqL[i]'hi_f]'hg_lt_b ∉ filledBucketPos freqL s sz i := by
      intro hmem
      obtain ⟨g', hg', h1a, h1b⟩ := mem_filledBucketPos.mp hmem
      have hmono := freqCountPrefix_mono freqL (by omega : i ≤ s) g'
      have heq := bucket_interval_disjoint (Finset.mem_Icc.mpr ⟨hf1, hf2⟩) hg'
        (by omega) (by omega) h1a (by omega)
      rw [← heq] at h1b; omega
    have hfilled_step : filledBucketPos freqL s sz (i + 1) =
        insert (bCur[freqL[i]'hi_f]'hg_lt_b) (filledBucketPos freqL s sz i) := by
      ext p
      rw [Finset.mem_insert, mem_filledBucketPos, mem_filledBucketPos]
      constructor
      · rintro ⟨g', hg', h1a, h1b⟩
        rw [freqCountPrefix_step hi_f g'] at h1b
        by_cases hgg : freqL[i]'hi_f = g'
        · rw [← hgg] at h1a h1b
          simp only [↓reduceIte] at h1b
          by_cases hpe : p = bCur[freqL[i]'hi_f]'hg_lt_b
          · exact Or.inl hpe
          · exact Or.inr ⟨freqL[i]'hi_f, Finset.mem_Icc.mpr ⟨hf1, hf2⟩, h1a, by omega⟩
        · simp only [hgg, ↓reduceIte, add_zero] at h1b
          exact Or.inr ⟨g', hg', h1a, h1b⟩
      · rintro (rfl | ⟨g', hg', h1a, h1b⟩)
        · refine ⟨freqL[i]'hi_f, Finset.mem_Icc.mpr ⟨hf1, hf2⟩, by omega, ?_⟩
          rw [freqCountPrefix_step hi_f (freqL[i]'hi_f)]; simp only [↓reduceIte]; omega
        · refine ⟨g', hg', h1a, ?_⟩
          have := freqCountPrefix_mono freqL (by omega : i ≤ i + 1) g'
          omega
    have hc_not_prev : usedL[i]'hi_u ∉ (usedL.take i).toFinset := by
      rw [List.mem_toFinset]
      intro hmem
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
      rw [List.length_take, hulen] at hj
      have hget' : (usedL.take s)[j]'(by simp [hulen]; omega) =
          (usedL.take s)[i]'(by simp [hulen]; omega) := by
        simpa using hget
      have hfin : (⟨j, by simp [hulen]; omega⟩ : Fin (usedL.take s).length) =
          ⟨i, by simp [hulen]; omega⟩ :=
        List.nodup_iff_injective_getElem.mp hnd hget'
      cases hfin; omega
    have hp_lt_sCur : ∀ p ∈ filledBucketPos freqL s sz i, p < sCur.length := fun p hp => by
      obtain ⟨g0, hg0, _, h0b⟩ := mem_filledBucketPos.mp hp
      have hmono := freqCountPrefix_mono freqL (by omega : i ≤ s) g0
      have hle := bucketStart_add_count_le (by omega) hfb2 (Finset.mem_Icc.mp hg0).1 (Finset.mem_Icc.mp hg0).2
      have := hinv.s_len; omega
    have hpos_val_lt : bCur[freqL[i]'hi_f]'hg_lt_b + 1 < 2 ^ w := by omega
    sep_step; sep_step; sep_step; sep_step; sep_step
    subst hpos
    have hget_old : ∀ p ∈ filledBucketPos freqL s sz i,
        (sCur.set (bCur[freqL[i]'hi_f]'hg_lt_b) (usedL[i]'hi_u)).getD p 0 = sCur.getD p 0 := fun p hp => by
      have hp_ne : p ≠ bCur[freqL[i]'hi_f]'hg_lt_b := fun h => hpos_not_mem (h ▸ hp)
      have hp_lt := hp_lt_sCur p hp
      rw [List.getD_eq_getElem _ _ (by simp; exact hp_lt), List.getElem_set_ne hp_ne.symm,
        ← List.getD_eq_getElem _ _ hp_lt]
    have hget_new : (sCur.set (bCur[freqL[i]'hi_f]'hg_lt_b) (usedL[i]'hi_u)).getD
        (bCur[freqL[i]'hi_f]'hg_lt_b) 0 = usedL[i]'hi_u := by
      rw [List.getD_eq_getElem _ _ (by simp; exact hpos_lt_sCur), List.getElem_set_self]
    exact {
      i_le := by omega
      b_len := by simp [hinv.b_len]
      s_len := by simp [hinv.s_len]
      b_eq := fun g' hg1 hg2 => by
        rw [List.getD_eq_getElem _ _ (by simp [hinv.b_len]; omega), List.getElem_set]
        rw [freqCountPrefix_step hi_f g']
        by_cases hgg : freqL[i]'hi_f = g'
        · simp only [hgg, ↓reduceIte]
          rw [← List.getD_eq_getElem _ _ (by have := hinv.b_len; omega), hinv.b_eq g' hg1 hg2]; omega
        · simp only [hgg, ↓reduceIte, add_zero]
          rw [← List.getD_eq_getElem _ _ (by have := hinv.b_len; omega)]
          exact hinv.b_eq g' hg1 hg2
      b_hi := fun g' hg1 hg2 => by
        rw [List.getD_eq_getElem _ _ (by simp [hinv.b_len]; omega),
          List.getElem_set_ne (by omega : freqL[i]'hi_f ≠ g'),
          ← List.getD_eq_getElem _ _ (by have := hinv.b_len; omega)]
        exact hinv.b_hi g' hg1 hg2
      b_zero := by
        rw [List.getD_eq_getElem _ _ (by simp [hinv.b_len]; omega),
          List.getElem_set_ne (by omega : freqL[i]'hi_f ≠ 0),
          ← List.getD_eq_getElem _ _ (by have := hinv.b_len; omega)]
        exact hinv.b_zero
      pos_bucket := fun p hp g' hg' h1a h1b => by
        rw [hfilled_step, Finset.mem_insert] at hp
        rcases hp with rfl | hp0
        · rw [hget_new]
          have hmono := freqCountPrefix_mono freqL (by omega : i + 1 ≤ s) g'
          have hgg : freqL[i]'hi_f = g' := bucket_interval_disjoint (Finset.mem_Icc.mpr ⟨hf1, hf2⟩) hg'
            (by omega) (by omega) h1a (by omega)
          rw [← hgg]; exact hfcnt.symm
        · rw [hget_old p hp0]
          obtain ⟨g0, hg0, h0a, h0b⟩ := mem_filledBucketPos.mp hp0
          have hmono0 := freqCountPrefix_mono freqL (by omega : i ≤ s) g0
          have hmono' := freqCountPrefix_mono freqL (by omega : i + 1 ≤ s) g'
          have hgg : g0 = g' := bucket_interval_disjoint hg0 hg' h0a (by omega) h1a (by omega)
          subst hgg
          exact hinv.pos_bucket p hp0 g0 hg0 h0a h0b
      image_eq := by
        rw [hfilled_step, Finset.image_insert, hget_new]
        have himg : (filledBucketPos freqL s sz i).image
            (fun p => (sCur.set (bCur[freqL[i]'hi_f]'hg_lt_b) (usedL[i]'hi_u)).getD p 0) =
            (filledBucketPos freqL s sz i).image (fun p => sCur.getD p 0) :=
          Finset.image_congr hget_old
        rw [himg, hinv.image_eq, List.take_add_one, List.getElem?_eq_getElem hi_u,
          Option.toList_some, List.toFinset_append]
        ext x; simp [or_comm]
      injOn := by
        intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_coe, hfilled_step, Finset.mem_insert] at hp₁ hp₂
        dsimp only at heq
        rcases hp₁ with rfl | hp₁ <;> rcases hp₂ with rfl | hp₂
        · rfl
        · exfalso
          rw [hget_new, hget_old p₂ hp₂] at heq
          apply hc_not_prev
          rw [← hinv.image_eq, heq]
          exact Finset.mem_image_of_mem _ hp₂
        · exfalso
          rw [hget_old p₁ hp₁, hget_new] at heq
          apply hc_not_prev
          rw [← hinv.image_eq, ← heq]
          exact Finset.mem_image_of_mem _ hp₁
        · rw [hget_old p₁ hp₁, hget_old p₂ hp₂] at heq
          exact hinv.injOn hp₁ hp₂ heq
    }
  · -- Loop 2: zero `bucket[0..sz]`
    sep_for
      (fun fv (bZ : List ℕ) =>
        ⟨[usedCol, freq, bucket, sorted, sz, s, s, cv, fv, posv], (),
         fv ≤ sz + 1 ∧ bZ.length = m ∧
           (∀ j, j < fv → bZ.getD j 0 = 0) ∧
           (∀ j, sz < j → j < m → bZ.getD j 0 = 0),
         15 * (sz + 1 - fv) + 10,
         [Assn.list usedCol usedL, Assn.list freq freqL, Assn.list bucket bZ, Assn.list sorted sCur]⟩)
      with bZ
    · have hfv_lt : fv < bZ.length := by omega
      sep_run
      · intro j hj
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set]
        split_ifs with hfj
        · rfl
        · rw [← List.getD_eq_getElem _ _ (by omega)]; exact hinv_1_2 j (by omega)
      · intro j hj1 hj2
        rw [List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_set_ne (by omega : fv ≠ j),
          ← List.getD_eq_getElem _ _ (by omega)]
        exact hinv_1_3 j hj1 hj2
    · have hbZ_zero : bZ = List.replicate m 0 := by
        refine List.ext_getElem (by simp; exact hinv_1_1) fun j hj1 hj2 => ?_
        rw [List.getElem_replicate, ← List.getD_eq_getElem _ _ hj1]
        by_cases hjs : j < sz + 1
        · exact hinv_1_2 j hjs
        · exact hinv_1_3 j (by omega) (by omega)
      sep_apply (show Assn.list bucket bZ = Assn.free bucket m by rw [hbZ_zero, Assn.free])
      have hfull := filledBucketPos_full (by omega) hfb2
      have hsCur_len : sCur.length = m := hinv.s_len
      have htake_len : (sCur.take s).length = s := by rw [List.length_take, hsCur_len]; omega
      have hnodup_out : (sCur.take s).Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro a b hab
        have ha : a.1 ∈ filledBucketPos freqL s sz s := hfull ▸ Finset.mem_range.mpr (by omega)
        have hb : b.1 ∈ filledBucketPos freqL s sz s := hfull ▸ Finset.mem_range.mpr (by omega)
        have heq : sCur.getD a.1 0 = sCur.getD b.1 0 := by
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
          simpa using hab
        exact Fin.ext (hinv.injOn ha hb heq)
      have htoFinset_out : (sCur.take s).toFinset = (usedL.take s).toFinset := by
        rw [← hinv.image_eq, hfull]
        ext x
        simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_range]
        constructor
        · intro hx
          obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx
          refine ⟨j, by omega, ?_⟩
          rw [List.getD_eq_getElem _ _ (by omega)]
          simpa using hget
        · rintro ⟨j, hj, rfl⟩
          rw [List.getD_eq_getElem _ _ (by omega)]
          have : sCur[j]'(by omega) = (sCur.take s)[j]'(by omega) := by simp
          rw [this]; exact List.getElem_mem _
      have hanti_out : ∀ p₁ p₂, p₁ ≤ p₂ → p₂ < s →
          cnt (sCur.getD p₂ 0) ≤ cnt (sCur.getD p₁ 0) := by
        intro p₁ p₂ h1 h2
        obtain ⟨g₁, hg₁, ha₁, hb₁⟩ := mem_filledBucketPos.mp (hfull ▸ Finset.mem_range.mpr (by omega : p₁ < s))
        obtain ⟨g₂, hg₂, ha₂, hb₂⟩ := mem_filledBucketPos.mp (hfull ▸ Finset.mem_range.mpr (by omega : p₂ < s))
        have hc₁ : cnt (sCur.getD p₁ 0) = g₁ :=
          hinv.pos_bucket p₁ (hfull ▸ Finset.mem_range.mpr (by omega)) g₁ hg₁ ha₁ hb₁
        have hc₂ : cnt (sCur.getD p₂ 0) = g₂ :=
          hinv.pos_bucket p₂ (hfull ▸ Finset.mem_range.mpr (by omega)) g₂ hg₂ ha₂ hb₂
        rw [hc₁, hc₂]
        by_contra hlt
        have hgt : g₁ < g₂ := by omega
        have := bucketStart_add_le_bucketStart (freqL := freqL) (s := s) (sz := sz) hgt (Finset.mem_Icc.mp hg₂).2
        omega
      sep_run
    · exact hinv.b_len
    · exact hinv.b_hi
  · exact {
      i_le := Nat.zero_le _
      b_len := hblen
      s_len := List.length_replicate
      b_eq := fun g hg1 hg2 => by rw [hbStart g hg1 hg2]; simp [freqCountPrefix]
      b_hi := hbHi
      b_zero := hb0
      pos_bucket := fun p hp => by simp [filledBucketPos, freqCountPrefix] at hp
      image_eq := by ext x; simp [filledBucketPos, freqCountPrefix]
      injOn := by intro p hp; simp [filledBucketPos, freqCountPrefix] at hp
    }

end VizingDet.Prog
