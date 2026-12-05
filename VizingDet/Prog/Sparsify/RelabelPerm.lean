module

public import VizingDet.Prog.Sparsify.RelabelMap

/-!
# Claim 5.2 preprocessing, part 2: building, querying, and cleaning the tag-2 permutation

Builds the frequency-sorting color bijection `π : [1, μ] → [1, μ]` inside tag-`2` of the shared
dictionary from the bucket-sorted color list `sorted[0..s-1]` (`RelabelMap`), in `O(s + 1)`
oracle steps and `O(m)` scratch space:

* `permOfSorted`, `permOfSorted_mem_Icc`, `permOfSorted_inj`, and `claim_5_2_of_permOfSorted`:
  pure bijection and Claim 5.2 proof (via `claim_5_2_of_antitone`).
* `spReplaceTag2WithRank`: deletes the `s` counting entries `(2, usedCol[i])`, inserts
  `(2, sorted[i]) ↦ i + 1`, and collects `highUsed = [c ∈ sorted[0..s-1] | s < c]`.
* `spFillLowUnused`: scans `c ∈ [1, s]`, maps each `c ∉ usedColors U` to the next color in
  `highUsed` via `(2, c) ↦ highUsed[ptr]`, and records `lowUnused[ptr] := c`.
* `spLookupPerm`: queries `π(c)` (with `0 ↦ 0`) in `O(1)` oracle time.
* `spCleanPermDict`: deletes all `s + t` tag-`2` entries, restoring `DictTag2Empty`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Pure bijection `permOfSorted` and Claim 5.2 bridge -/

/-- The color bijection `π : ℕ → ℕ` induced by `sorted[0..s-1]`, `low[0..t-1]`, and `high[0..t-1]`:
maps `sorted[i] ↦ i + 1`, `low[j] ↦ high[j]`, and fixes all other numbers. -/
def permOfSorted (sortedL lowL highL : List ℕ) (s t : ℕ) (c : ℕ) : ℕ :=
  if c ∈ sortedL.take s then
    (sortedL.take s).idxOf c + 1
  else if c ∈ lowL.take t then
    (highL.take t).getD ((lowL.take t).idxOf c) c
  else
    c

/-- Structural specification of `(sortedL, lowL, highL, s, t)` for `permOfSorted`. -/
structure SortedPermLists (μ s t : ℕ) (A : Finset ℕ) (sortedL lowL highL : List ℕ) : Prop where
  s_le_sorted : s ≤ sortedL.length
  t_le_low : t ≤ lowL.length
  t_le_high : t ≤ highL.length
  A_sub : A ⊆ Finset.Icc 1 μ
  sorted_nodup : (sortedL.take s).Nodup
  sorted_finset : (sortedL.take s).toFinset = A
  high_nodup : (highL.take t).Nodup
  high_finset : (highL.take t).toFinset = A.filter fun c => s < c
  low_nodup : (lowL.take t).Nodup
  low_finset : (lowL.take t).toFinset = (Finset.Icc 1 s).filter fun c => c ∉ A

private lemma list_idxOf_getElem_of_nodup {α : Type*} [BEq α] [LawfulBEq α]
    {l : List α} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.idxOf (l[i]'hi) = i := by
  have hlt : l.idxOf (l[i]'hi) < l.length := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
  have hget : l[l.idxOf (l[i]'hi)]'hlt = l[i]'hi := List.getElem_idxOf hlt
  have hfin : (⟨l.idxOf (l[i]'hi), hlt⟩ : Fin l.length) = ⟨i, hi⟩ :=
    List.nodup_iff_injective_getElem.mp hnd hget
  exact congrArg Fin.val hfin

theorem SortedPermLists.s_eq_card {μ s t : ℕ} {A : Finset ℕ} {sortedL lowL highL : List ℕ}
    (h : SortedPermLists μ s t A sortedL lowL highL) : s = A.card := by
  have := h.s_le_sorted
  rw [← h.sorted_finset, List.toFinset_card_of_nodup h.sorted_nodup, List.length_take]
  omega

theorem SortedPermLists.s_le_mu {μ s t : ℕ} {A : Finset ℕ} {sortedL lowL highL : List ℕ}
    (h : SortedPermLists μ s t A sortedL lowL highL) : s ≤ μ := by
  rw [h.s_eq_card]
  calc A.card ≤ (Finset.Icc 1 μ).card := Finset.card_le_card h.A_sub
    _ = μ := by simp

theorem SortedPermLists.card_high_eq_low {μ s : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 μ) (hs : s = A.card) :
    (A.filter fun c => s < c).card = ((Finset.Icc 1 s).filter fun c => c ∉ A).card := by
  have h1 : A.filter (fun c => s < c) = A \ Finset.Icc 1 s := by
    ext c; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · rintro ⟨hcA, hgt⟩; exact ⟨hcA, by omega⟩
    · rintro ⟨hcA, hnot⟩
      have hc1 := (Finset.mem_Icc.mp (hsub hcA)).1
      exact ⟨hcA, by omega⟩
  have h2 : (Finset.Icc 1 s).filter (fun c => c ∉ A) = Finset.Icc 1 s \ A := by
    ext c; simp [Finset.mem_sdiff]
  rw [h1, h2]
  have hca := Finset.card_sdiff_add_card_inter A (Finset.Icc 1 s)
  have hcb := Finset.card_sdiff_add_card_inter (Finset.Icc 1 s) A
  rw [Finset.inter_comm (Finset.Icc 1 s) A] at hcb
  have hicc : (Finset.Icc 1 s).card = s := by simp
  omega

theorem SortedPermLists.perm_of_mem_sorted {μ s t : ℕ} {A : Finset ℕ} {sortedL lowL highL : List ℕ}
    (h : SortedPermLists μ s t A sortedL lowL highL) {i : ℕ} (hi : i < s) :
    permOfSorted sortedL lowL highL s t (sortedL.getD i 0) = i + 1 := by
  have hs := h.s_le_sorted
  have hi' : i < (sortedL.take s).length := by rw [List.length_take]; omega
  have hget : sortedL.getD i 0 = (sortedL.take s)[i]'hi' := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_take]
  rw [hget]
  unfold permOfSorted
  have hmem : (sortedL.take s)[i]'hi' ∈ sortedL.take s := List.getElem_mem hi'
  simp only [hmem, ↓reduceIte, list_idxOf_getElem_of_nodup h.sorted_nodup hi']

theorem SortedPermLists.perm_of_mem_low {μ s t : ℕ} {A : Finset ℕ} {sortedL lowL highL : List ℕ}
    (h : SortedPermLists μ s t A sortedL lowL highL) {j : ℕ} (hj : j < t) :
    permOfSorted sortedL lowL highL s t (lowL.getD j 0) = highL.getD j 0 := by
  have htl := h.t_le_low
  have hth := h.t_le_high
  have hj_low : j < (lowL.take t).length := by rw [List.length_take]; omega
  have hj_high : j < (highL.take t).length := by rw [List.length_take]; omega
  have hgetL : lowL.getD j 0 = (lowL.take t)[j]'hj_low := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_take]
  have hmemL : lowL.getD j 0 ∈ lowL.take t := hgetL ▸ List.getElem_mem hj_low
  have hmemF : lowL.getD j 0 ∈ (Finset.Icc 1 s).filter (fun c => c ∉ A) :=
    h.low_finset ▸ List.mem_toFinset.mpr hmemL
  have hnotA : lowL.getD j 0 ∉ A := (Finset.mem_filter.mp hmemF).2
  have hnotS : lowL.getD j 0 ∉ sortedL.take s := fun hm =>
    hnotA (h.sorted_finset ▸ List.mem_toFinset.mpr hm)
  unfold permOfSorted
  simp only [hnotS, hmemL, ↓reduceIte]
  rw [hgetL, list_idxOf_getElem_of_nodup h.low_nodup hj_low, List.getD_eq_getElem _ _ hj_high,
    List.getElem_take, List.getD_eq_getElem _ _ (by omega)]

theorem SortedPermLists.perm_mem_Icc {μ s t : ℕ} {A : Finset ℕ} {sortedL lowL highL : List ℕ}
    (h : SortedPermLists μ s t A sortedL lowL highL) {c : ℕ} (hc : c ∈ Finset.Icc 1 μ) :
    permOfSorted sortedL lowL highL s t c ∈ Finset.Icc 1 μ := by
  have hs := h.s_le_sorted
  have htl := h.t_le_low
  have hth := h.t_le_high
  unfold permOfSorted
  split_ifs with h1 h2
  · have hlt : (sortedL.take s).idxOf c < (sortedL.take s).length := List.idxOf_lt_length_of_mem h1
    have hlen : (sortedL.take s).length = s := by rw [List.length_take]; omega
    have hsμ := h.s_le_mu
    rw [Finset.mem_Icc]; omega
  · have hlt : (lowL.take t).idxOf c < (lowL.take t).length := List.idxOf_lt_length_of_mem h2
    have hlenL : (lowL.take t).length = t := by rw [List.length_take]; omega
    have hlenH : (highL.take t).length = t := by rw [List.length_take]; omega
    rw [List.getD_eq_getElem _ _ (by omega)]
    have hmemH : (highL.take t)[(lowL.take t).idxOf c]'(by omega) ∈ highL.take t :=
      List.getElem_mem _
    have hmemA : (highL.take t)[(lowL.take t).idxOf c]'(by omega) ∈ A :=
      (Finset.mem_filter.mp (h.high_finset ▸ List.mem_toFinset.mpr hmemH)).1
    exact h.A_sub hmemA
  · exact hc

theorem SortedPermLists.perm_injective {μ s t : ℕ} {A : Finset ℕ} {sortedL lowL highL : List ℕ}
    (h : SortedPermLists μ s t A sortedL lowL highL) :
    Function.Injective (permOfSorted sortedL lowL highL s t) := by
  have hs := h.s_le_sorted
  have htl := h.t_le_low
  have hth := h.t_le_high
  have hlenS : (sortedL.take s).length = s := by rw [List.length_take]; omega
  have hlenL : (lowL.take t).length = t := by rw [List.length_take]; omega
  have hlenH : (highL.take t).length = t := by rw [List.length_take]; omega
  have hmem_range_S : ∀ c ∈ sortedL.take s, 1 ≤ (sortedL.take s).idxOf c + 1 ∧
      (sortedL.take s).idxOf c + 1 ≤ s := fun c hc => by
    have := List.idxOf_lt_length_of_mem hc; omega
  have hmem_range_L : ∀ c ∈ lowL.take t,
      let y := (highL.take t).getD ((lowL.take t).idxOf c) c
      y ∈ A ∧ s < y := fun c hc => by
    have hlt := List.idxOf_lt_length_of_mem hc
    dsimp only
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact Finset.mem_filter.mp (h.high_finset ▸ List.mem_toFinset.mpr (List.getElem_mem _))
  have hfixed_prop : ∀ c, c ∉ sortedL.take s → c ∉ lowL.take t →
      c ∉ A ∧ ¬ (1 ≤ c ∧ c ≤ s) := fun c h1 h2 => by
    have hnA : c ∉ A := fun hA => h1 (List.mem_toFinset.mp (h.sorted_finset.symm ▸ hA))
    refine ⟨hnA, fun ⟨hc1, hcs⟩ => h2 ?_⟩
    exact List.mem_toFinset.mp (h.low_finset.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, hcs⟩, hnA⟩)
  intro c₁ c₂ heq
  unfold permOfSorted at heq
  split_ifs at heq with h1s h2s h2l h1l h2s' h2l' h2s'' h2l''
  · have hi : (sortedL.take s).idxOf c₁ = (sortedL.take s).idxOf c₂ := by omega
    have hlt1 := List.idxOf_lt_length_of_mem h1s
    have hlt2 := List.idxOf_lt_length_of_mem h2s
    rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]
    congr 1
  · have h1 := hmem_range_S c₁ h1s; have h2 := hmem_range_L c₂ h2l; omega
  · have h1 := hmem_range_S c₁ h1s; have h2 := hfixed_prop c₂ h2s h2l; omega
  · have h1 := hmem_range_L c₁ h1l; have h2 := hmem_range_S c₂ h2s'; omega
  · have hlt1 := List.idxOf_lt_length_of_mem h1l
    have hlt2 := List.idxOf_lt_length_of_mem h2l'
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at heq
    have hfin : (⟨(lowL.take t).idxOf c₁, by omega⟩ : Fin (highL.take t).length) =
        ⟨(lowL.take t).idxOf c₂, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp h.high_nodup heq
    have hi : (lowL.take t).idxOf c₁ = (lowL.take t).idxOf c₂ := congrArg Fin.val hfin
    rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]
    congr 1
  · have h1 := hmem_range_L c₁ h1l; have h2 := hfixed_prop c₂ h2s' h2l'; exact absurd (heq ▸ h1.1) h2.1
  · have h1 := hfixed_prop c₁ h1s h1l; have h2 := hmem_range_S c₂ h2s''; omega
  · have h1 := hfixed_prop c₁ h1s h1l; have h2 := hmem_range_L c₂ h2l''; exact absurd (heq.symm ▸ h2.1) h1.1
  · exact heq

/-- **Claim 5.2 for `permOfSorted`**: when `sortedL[0..s-1]` is sorted in non-increasing order
of `colorFreq U`, relabeling `(χ, U)` by `π := permOfSorted sortedL lowL highL s t` and filtering
to `[q] × [q]` satisfies all conclusions of Claim 5.2 (`amplify.tex:174-186`). -/
theorem claim_5_2_of_permOfSorted {G : EdgeGraph ℕ ℕ} {μ η s t : ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UFan3 ℕ ℕ)} {sortedL lowL highL : List ℕ}
    (hχ : G.IsPartialColoring μ χ) (hU : IsSeparableUFans G μ χ U)
    (hη : 1 ≤ η) (hμ : 10 * η ≤ μ)
    (hP : SortedPermLists μ s t (usedColors U) sortedL lowL highL)
    (hanti : ∀ p₁ p₂, p₁ ≤ p₂ → p₂ < s →
      colorFreq U (sortedL.getD p₂ 0) ≤ colorFreq U (sortedL.getD p₁ 0)) :
    let π := permOfSorted sortedL lowL highL s t
    let χ' := relabelColoring π χ
    let U' := activeFilter μ η (relabelUFans π U)
    G.IsPartialColoring μ χ' ∧
    (∀ e ∈ G.edges, χ' e = none ↔ χ e = none) ∧
    IsSeparableUFans G μ χ' U' ∧
    TypesInActive μ η U' ∧
    3 * U.card ≤ 5 * U'.card := by
  let π := permOfSorted sortedL lowL highL s t
  let χ' := relabelColoring π χ
  let U_rel := relabelUFans π U
  let U' := activeFilter μ η U_rel
  have hmap : ∀ c ∈ Finset.Icc 1 μ, π c ∈ Finset.Icc 1 μ := fun _ hc => hP.perm_mem_Icc hc
  have hinj : Set.InjOn π (Finset.Icc 1 μ : Set ℕ) := hP.perm_injective.injOn
  have hχ' : G.IsPartialColoring μ χ' := isPartialColoring_relabel hχ hmap hinj
  have hU_rel : IsSeparableUFans G μ χ' U_rel := hU.relabel hχ hmap hinj
  have hU' : IsSeparableUFans G μ χ' U' := hU_rel.subset (Finset.filter_subset _ _)
  have hanti_rel : ∀ d₁ d₂, 1 ≤ d₁ → d₁ ≤ d₂ → d₂ ≤ μ →
      colorFreq U_rel d₂ ≤ colorFreq U_rel d₁ := by
    intro d₁ d₂ hd1 hle hd2
    by_cases h2s : d₂ ≤ s
    · have h1s : d₁ ≤ s := le_trans hle h2s
      have hc1 : sortedL.getD (d₁ - 1) 0 ∈ Finset.Icc 1 μ := by
        have hi : d₁ - 1 < (sortedL.take s).length := by rw [List.length_take]; have := hP.s_le_sorted; omega
        have hget : sortedL.getD (d₁ - 1) 0 = (sortedL.take s)[d₁ - 1]'hi := by
          rw [List.getD_eq_getElem _ _ (by have := hP.s_le_sorted; omega), List.getElem_take]
        exact hP.A_sub (hP.sorted_finset ▸ List.mem_toFinset.mpr (hget ▸ List.getElem_mem hi))
      have hc2 : sortedL.getD (d₂ - 1) 0 ∈ Finset.Icc 1 μ := by
        have hi : d₂ - 1 < (sortedL.take s).length := by rw [List.length_take]; have := hP.s_le_sorted; omega
        have hget : sortedL.getD (d₂ - 1) 0 = (sortedL.take s)[d₂ - 1]'hi := by
          rw [List.getD_eq_getElem _ _ (by have := hP.s_le_sorted; omega), List.getElem_take]
        exact hP.A_sub (hP.sorted_finset ▸ List.mem_toFinset.mpr (hget ▸ List.getElem_mem hi))
      have hπ1 : π (sortedL.getD (d₁ - 1) 0) = d₁ := by
        dsimp only [π]; rw [hP.perm_of_mem_sorted (i := d₁ - 1) (by omega)]; omega
      have hπ2 : π (sortedL.getD (d₂ - 1) 0) = d₂ := by
        dsimp only [π]; rw [hP.perm_of_mem_sorted (i := d₂ - 1) (by omega)]; omega
      have heq1 : colorFreq U_rel d₁ = colorFreq U (sortedL.getD (d₁ - 1) 0) := by
        have h1 := colorFreq_relabelUFans hU.toIsSeparable hinj hc1
        rw [hπ1] at h1; exact h1
      have heq2 : colorFreq U_rel d₂ = colorFreq U (sortedL.getD (d₂ - 1) 0) := by
        have h2 := colorFreq_relabelUFans hU.toIsSeparable hinj hc2
        rw [hπ2] at h2; exact h2
      rw [heq1, heq2]
      exact hanti (d₁ - 1) (d₂ - 1) (by omega) (by omega)
    · have hnot : d₂ ∉ usedColors U_rel := by
        intro hmem
        obtain ⟨g, hg, hd2g⟩ := mem_usedColors_iff.mp hmem
        obtain ⟨f, hfU, rfl⟩ := Finset.mem_image.mp hg
        rw [relabelUFan3_type, Finset.mem_image] at hd2g
        obtain ⟨c, hcf, hπc⟩ := hd2g
        have hcA : c ∈ usedColors U := mem_usedColors_iff.mpr ⟨f, hfU, hcf⟩
        have hcS : c ∈ sortedL.take s := List.mem_toFinset.mp (hP.sorted_finset.symm ▸ hcA)
        have hlt : (sortedL.take s).idxOf c < (sortedL.take s).length := List.idxOf_lt_length_of_mem hcS
        have hlenS : (sortedL.take s).length = s := by rw [List.length_take]; have := hP.s_le_sorted; omega
        have hπval : π c = (sortedL.take s).idxOf c + 1 := by simp [π, permOfSorted, hcS]
        omega
      rw [colorFreq_eq_zero_of_not_mem_usedColors hnot]
      exact Nat.zero_le _
  have hcard_rel : U_rel.card = U.card := card_relabelUFans hU.toIsSeparable hinj
  have h35 : 3 * U.card ≤ 5 * U'.card := by
    rw [← hcard_rel]
    exact claim_5_2_of_antitone hU_rel hη hμ hanti_rel
  exact ⟨hχ', fun e _ => relabelColoring_eq_none_iff π χ e, hU',
    activeFilter_typesInActive μ η U_rel, h35⟩

/-! ### Tag-2 dictionary invariant for `π` -/

/-- Dictionary invariant once tag-`2` holds the permutation `π`: every live `(2, c)` maps to
`π c`, every absent `(2, c)` satisfies `π c = c`, and every live tag-`2` key has `k1 = 2` and
`k2 ∈ sortedL.take s ∪ lowL.take t`. -/
structure PermDictInv (sortedL lowL : List ℕ) (s t : ℕ) (π : ℕ → ℕ) (ds : DictState) : Prop where
  some_eq : ∀ c v, ds (2, c) = some v → v = π c
  none_eq : ∀ c, ds (2, c) = none → π c = c
  tag2_only : ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k ≠ none →
    k.1 = 2 ∧ (k.2 ∈ sortedL.take s ∨ k.2 ∈ lowL.take t)

theorem PermDictInv.of_eq_tag2 {sortedL lowL : List ℕ} {s t : ℕ} {π : ℕ → ℕ}
    {ds ds' : DictState}
    (h : PermDictInv sortedL lowL s t π ds)
    (heq2 : ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds' k = ds k) :
    PermDictInv sortedL lowL s t π ds' where
  some_eq := fun c v hv => h.some_eq c v ((heq2 (2, c) rfl).symm.trans hv)
  none_eq := fun c h0 => h.none_eq c ((heq2 (2, c) rfl).symm.trans h0)
  tag2_only := fun k hk hne => h.tag2_only k hk (by rw [← heq2 k hk]; exact hne)

theorem PermDictInv.of_preservesNonPhi {sortedL lowL : List ℕ} {s t : ℕ} {π : ℕ → ℕ}
    {ds ds' : DictState} (hpres : DictPreservesNonPhi ds ds')
    (h : PermDictInv sortedL lowL s t π ds) :
    PermDictInv sortedL lowL s t π ds' where
  some_eq := fun c v hv => h.some_eq c v ((hpres (2, c) (by simp)).symm.trans hv)
  none_eq := fun c h0 => h.none_eq c ((hpres (2, c) (by simp)).symm.trans h0)
  tag2_only := fun k hk hne => h.tag2_only k hk (by rw [← hpres k (by omega)]; exact hne)

theorem PermDictInv.of_preservesNonPsi {sortedL lowL : List ℕ} {s t : ℕ} {π : ℕ → ℕ}
    {ds ds' : DictState} (hpres : DictPreservesNonPsi ds ds')
    (h : PermDictInv sortedL lowL s t π ds) :
    PermDictInv sortedL lowL s t π ds' where
  some_eq := fun c v hv => h.some_eq c v ((hpres (2, c) (by simp)).trans hv)
  none_eq := fun c h0 => h.none_eq c ((hpres (2, c) (by simp)).trans h0)
  tag2_only := fun k hk hne => h.tag2_only k hk (by rw [hpres k (by omega)]; exact hne)

/-! ### Procedure 1: `spReplaceTag2WithRank` -/

/-- Delete the `s` counting entries `(2, usedCol[i])`, insert `(2, sorted[i]) ↦ i + 1` for
`0 ≤ i < s`, and collect all `sorted[i] > s` into `highUsed[0..t-1]`. Returns `t`. -/
wram_def spReplaceTag2WithRank (fDictDel fDictIns : ℕ) (D, usedCol, sorted, highUsed, s) {
  for i in 0 .. s {
    c := mem[usedCol + i]
    z := fDictDel(D, 2, c)
  }
  t := 0
  for i in 0 .. s {
    c := mem[sorted + i]
    z := fDictIns(D, 2, c, i + 1)
    if s < c {
      mem[highUsed + t] := c
      t := t + 1
    }
  }
  return t
}

/-- Specification of `spReplaceTag2WithRank`. -/
def spReplaceTag2WithRankSpec (w : ℕ) :
    OSpec DictState (ℕ × ℕ × ℕ × ℕ × ℕ × Finset ℕ × List ℕ × List ℕ) where
  pre := fun (D, K, m, μ, s, A, usedL, sortedL) args ds =>
    ⨆ (usedCol : ℕ) (sorted : ℕ) (highUsed : ℕ),
      ⌜args = [D, usedCol, sorted, highUsed, s] ∧
        ds (3, 0) = some D ∧ ds (3, 1) = some K ∧
        16 * m ≤ K ∧ SubDictColorsFit μ ds ∧ KeyInRange ds 2 ∧
        usedL.length = m ∧ sortedL.length = m ∧ s ≤ m ∧
        m + 1 < 2 ^ w ∧ μ + 1 < 2 ^ w ∧
        A ⊆ Finset.Icc 1 μ ∧
        (usedL.take s).Nodup ∧ (usedL.take s).toFinset = A ∧
        (sortedL.take s).Nodup ∧ (sortedL.take s).toFinset = A ∧
        (∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k ≠ none → k.1 = 2 ∧ k.2 ∈ usedL.take s)⌝ *
      Assn.list usedCol usedL * Assn.list sorted sortedL * Assn.free highUsed m
  post := fun (D, _, m, _, s, A, usedL, sortedL) args ds t ds' =>
    ⨆ (usedCol : ℕ) (sorted : ℕ) (highUsed : ℕ) (highL : List ℕ),
      ⌜args = [D, usedCol, sorted, highUsed, s] ∧
        t ≤ s ∧ highL.length = m ∧
        DictPreservesNonTag2 ds ds' ∧
        (highL.take t).Nodup ∧
        (highL.take t).toFinset = (A.filter fun c => s < c) ∧
        (∀ c, ds' (2, c) = if c ∈ sortedL.take s then some ((sortedL.take s).idxOf c + 1) else none) ∧
        (∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds' k ≠ none → k.1 = 2 ∧ k.2 ∈ sortedL.take s)⌝ *
      Assn.list usedCol usedL * Assn.list sorted sortedL * Assn.list highUsed highL

private structure RankLoopInv (m s : ℕ) (sortedL : List ℕ) (ds0 : DictState)
    (i t : ℕ) (highL : List ℕ) (dsCur : DictState) : Prop where
  i_le : i ≤ s
  t_le : t ≤ i
  high_len : highL.length = m
  pres : DictPreservesNonTag2 ds0 dsCur
  high_nodup : (highL.take t).Nodup
  high_finset : (highL.take t).toFinset = (sortedL.take i).toFinset.filter fun c => s < c
  dict_eq : ∀ c, dsCur (2, c) =
    if c ∈ sortedL.take i then some ((sortedL.take i).idxOf c + 1) else none
  tag2_only : ∀ k : ℕ × ℕ, k.1 % 4 = 2 → dsCur k ≠ none → k.1 = 2 ∧ k.2 ∈ sortedL.take i

theorem spReplaceTag2WithRank_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ} (hw : 6 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (spReplaceTag2WithRank dp.fDelete dp.fInsert)) (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((spReplaceTag2WithRankSpec w).withCost fun x _ => 125 * x.2.2.2.2.1 + 60) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hDel := rdictDelete_omeets (w := w) hdp (p := p) isPriv
  have hIns := rdictInsert_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨D, K, m, μ, s, A, usedL, sortedL⟩ with
    hopen hcap hKm hfit hkey2 hulen hslen hsm hmw hμw hAsub hund hufin hsnd hsfin htag2
  rw [Assn.free]
  sep_words
  have h2_lt : 2 < 2 ^ w := by omega
  have h2_tag : (2 : ℕ) % 4 < 3 := by decide
  have h2_ne3 : (2 : ℕ) % 4 ≠ 3 := by decide
  -- Loop 1: delete all `s` old tag-2 entries `(2, usedL[i])`
  sep_for
    (fun i (st : ℕ × ℕ × DictState) =>
      let (cv, zv, dsCur) := st
      ⟨[D, usedCol, sorted, highUsed, s, i, cv, zv, 0], dsCur,
       i ≤ s ∧ DictPreservesNonTag2 ds dsCur ∧
         (∀ k : ℕ × ℕ, k.1 % 4 = 2 → dsCur k ≠ none →
           k.1 = 2 ∧ k.2 ∈ usedL.take s ∧ k.2 ∉ usedL.take i),
       40 * (s - i) + 70 * s + 40,
       [Assn.list usedCol usedL, Assn.list sorted sortedL, Assn.list highUsed (List.replicate m 0)]⟩)
    with ⟨cv, zv, dsCur⟩
  · have hi_u : i < usedL.length := by omega
    have hopenCur : dsCur (3, 0) = some D := (hinv_1 (3, 0) (by decide)).trans hopen
    sep_step
    sep_step from (D, 2, usedL[i]'hi_u)
    · subst h_1; exact hinv_1.trans (DictPreservesNonTag2.update_tag2 dsCur (by decide) none)
    · subst h_1
      intro k hk hne
      have hne_i : k ≠ (2, usedL[i]'hi_u) := by rintro rfl; simp at hne
      rw [Function.update_of_ne hne_i] at hne
      obtain ⟨hk1, hms, hnmi⟩ := hinv_2 k hk hne
      refine ⟨hk1, hms, ?_⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hi_u, Option.toList_some, List.mem_append,
        List.mem_singleton]
      rintro (h1 | h2)
      · exact hnmi h1
      · exact hne_i (Prod.ext hk1 h2)
  · -- Loop 1 exit: tag 2 is now completely empty!
    have hds1_empty : DictTag2Empty dsCur := fun k hk => by
      by_contra hne
      obtain ⟨_, hms, hnms⟩ := hinv_2 k hk hne
      exact hnms hms
    have hpres1 : DictPreservesNonTag2 ds dsCur := hinv_1
    sep_step
    -- Loop 2: insert `(2, sortedL[i]) ↦ i + 1` and collect `highUsed`
    sep_for
      (fun i (st : ℕ × ℕ × ℕ × List ℕ × DictState) =>
        let (tv, cv2, zv2, hL, ds2) := st
        ⟨[D, usedCol, sorted, highUsed, s, i, cv2, zv2, tv], ds2,
         RankLoopInv m s sortedL dsCur i tv hL ds2,
         55 * (s - i) + 15,
         [Assn.list usedCol usedL, Assn.list sorted sortedL, Assn.list highUsed hL]⟩)
      with ⟨tv, cv2, zv2, hL, ds2⟩
    · have hi_s : i < sortedL.length := by omega
      have hci_mem_take : sortedL[i]'hi_s ∈ sortedL.take s := by
        have hlenS : (sortedL.take s).length = s := by rw [List.length_take]; omega
        have : sortedL[i]'hi_s = (sortedL.take s)[i]'(by omega) := by simp
        rw [this]; exact List.getElem_mem _
      have hci_mem_A : sortedL[i]'hi_s ∈ A := hsfin ▸ List.mem_toFinset.mpr hci_mem_take
      have hci_Icc := Finset.mem_Icc.mp (hAsub hci_mem_A)
      have hci_not_prev : sortedL[i]'hi_s ∉ sortedL.take i := by
        intro hmem
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
        rw [List.length_take, hslen] at hj
        have hget' : (sortedL.take s)[j]'(by simp [hslen]; omega) =
            (sortedL.take s)[i]'(by simp [hslen]; omega) := by simpa using hget
        have hfin : (⟨j, by simp [hslen]; omega⟩ : Fin (sortedL.take s).length) =
            ⟨i, by simp [hslen]; omega⟩ := List.nodup_iff_injective_getElem.mp hsnd hget'
        cases hfin; omega
      have hopen2 : ds2 (3, 0) = some D := ((hpres1.trans hinv_3.pres) (3, 0) (by decide)).trans hopen
      have hcap2 : ds2 (3, 1) = some K := ((hpres1.trans hinv_3.pres) (3, 1) (by decide)).trans hcap
      have hfit2 : SubDictColorsFit μ ds2 :=
        hfit.of_eq_colors ((hpres1.trans hinv_3.pres) keyDictColors (by decide))
      have hkey2_2 : KeyInRange ds2 2 := fun B hB =>
        hkey2 B (((hpres1.trans hinv_3.pres) keyDictKeys (by decide)).symm.trans hB)
      have hcr2 : ColorInRange ds2 (sortedL[i]'hi_s) := hfit2.colorInRange_of_le hci_Icc.2
      have hlive2 : ∃ K', ds2 (3, 1) = some K' ∧
          LiveTagCardLe (Function.update ds2 (2, sortedL[i]'hi_s) (some (i + 1))) (2 % 4) (K' / 8) := by
        refine ⟨K, hcap2, ?_⟩
        let S : Finset (ℕ × ℕ) := (sortedL.take (i + 1)).toFinset.image fun d => (2, d)
        refine liveTagCardLe_of_finset S ?_ ?_
        · calc S.card ≤ (sortedL.take (i + 1)).toFinset.card := Finset.card_image_le
            _ ≤ (sortedL.take (i + 1)).length := List.toFinset_card_le _
            _ ≤ i + 1 := by simp
            _ ≤ K / 8 := by omega
        · intro k hk hne
          by_cases hkc : k = (2, sortedL[i]'hi_s)
          · subst hkc
            refine Finset.mem_image.mpr ⟨sortedL[i]'hi_s, ?_, rfl⟩
            rw [List.mem_toFinset, List.take_add_one, List.getElem?_eq_getElem hi_s,
              Option.toList_some, List.mem_append, List.mem_singleton]
            exact Or.inr rfl
          · rw [Function.update_of_ne hkc] at hne
            obtain ⟨hk1, hmem⟩ := hinv_3.tag2_only k hk hne
            refine Finset.mem_image.mpr ⟨k.2, ?_, Prod.ext hk1.symm rfl⟩
            rw [List.mem_toFinset, List.take_add_one, List.getElem?_eq_getElem hi_s,
              Option.toList_some, List.mem_append]
            exact Or.inl hmem
      have hi1_w : i + 1 < 2 ^ w := by omega
      have htake_succ : sortedL.take (i + 1) = sortedL.take i ++ [sortedL[i]'hi_s] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi_s, Option.toList_some]
      have hdict_step : ∀ c, Function.update ds2 (2, sortedL[i]'hi_s) (some (i + 1)) (2, c) =
          if c ∈ sortedL.take (i + 1) then some ((sortedL.take (i + 1)).idxOf c + 1) else none := by
        intro c
        rw [htake_succ]
        by_cases hci : c = sortedL[i]'hi_s
        · subst hci
          simp only [Function.update_self, List.mem_append, List.mem_singleton, or_true, ↓reduceIte]
          rw [List.idxOf_append_of_notMem hci_not_prev, List.idxOf_cons_self, List.length_take]
          congr 1; omega
        · have hne : (2, c) ≠ (2, sortedL[i]'hi_s) := fun h => hci (congrArg Prod.snd h)
          rw [Function.update_of_ne hne, hinv_3.dict_eq c]
          by_cases hm : c ∈ sortedL.take i
          · simp only [hm, List.mem_append, List.mem_singleton, true_or, ↓reduceIte,
              List.idxOf_append_of_mem hm]
          · simp only [hm, List.mem_append, List.mem_singleton, hci, or_self, ↓reduceIte]
      have htag2_step : ∀ k : ℕ × ℕ, k.1 % 4 = 2 →
          Function.update ds2 (2, sortedL[i]'hi_s) (some (i + 1)) k ≠ none →
          k.1 = 2 ∧ k.2 ∈ sortedL.take (i + 1) := by
        intro k hk hne
        rw [htake_succ, List.mem_append, List.mem_singleton]
        by_cases hkc : k = (2, sortedL[i]'hi_s)
        · subst hkc; exact ⟨rfl, Or.inr rfl⟩
        · rw [Function.update_of_ne hkc] at hne
          obtain ⟨hk1, hm⟩ := hinv_3.tag2_only k hk hne
          exact ⟨hk1, Or.inl hm⟩
      have hpres_step : DictPreservesNonTag2 dsCur
          (Function.update ds2 (2, sortedL[i]'hi_s) (some (i + 1))) :=
        hinv_3.pres.trans (DictPreservesNonTag2.update_tag2 ds2 (by decide) (some (i + 1)))
      sep_step
      sep_step from (D, 2, sortedL[i]'hi_s, i + 1)
      sep_step
      · -- `s < sortedL[i]`: append to `highUsed`
        have ht_lt_hL : tv < hL.length := by have := hinv_3.high_len; have := hinv_3.t_le; omega
        have ht1_w : tv + 1 < 2 ^ w := by have := hinv_3.t_le; omega
        sep_run
        have htake_h : (hL.set tv (sortedL[i]'hi_s)).take (tv + 1) = hL.take tv ++ [sortedL[i]'hi_s] :=
          take_set_append_singleton ht_lt_hL
        have hnot_hL : sortedL[i]'hi_s ∉ hL.take tv := fun hm => by
          have hm' := hinv_3.high_finset ▸ List.mem_toFinset.mpr hm
          exact hci_not_prev (List.mem_toFinset.mp (Finset.mem_filter.mp hm').1)
        exact {
          i_le := by omega
          t_le := by have := hinv_3.t_le; omega
          high_len := by simp [hinv_3.high_len]
          pres := hpres_step
          high_nodup := by
            rw [htake_h]
            exact List.nodup_append.mpr ⟨hinv_3.high_nodup, List.nodup_singleton _,
              fun a ha b hb => by simp at hb; subst hb; exact fun heq => hnot_hL (heq ▸ ha)⟩
          high_finset := by
            rw [htake_h, List.toFinset_append, hinv_3.high_finset, htake_succ, List.toFinset_append]
            ext x; simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset, List.mem_singleton]
            constructor
            · rintro (⟨hx, hgt⟩ | rfl)
              · exact ⟨Or.inl hx, hgt⟩
              · exact ⟨Or.inr rfl, hcond⟩
            · rintro ⟨hx | rfl, hgt⟩
              · exact Or.inl ⟨hx, hgt⟩
              · exact Or.inr rfl
          dict_eq := hdict_step
          tag2_only := htag2_step
        }
      · -- `sortedL[i] ≤ s`: skip
        sep_run
        exact {
          i_le := by omega
          t_le := by have := hinv_3.t_le; omega
          high_len := hinv_3.high_len
          pres := hpres_step
          high_nodup := hinv_3.high_nodup
          high_finset := by
            rw [hinv_3.high_finset, htake_succ, List.toFinset_append]
            ext x; simp only [Finset.mem_filter, Finset.mem_union, List.mem_toFinset, List.mem_singleton]
            constructor
            · rintro ⟨hx, hgt⟩; exact ⟨Or.inl hx, hgt⟩
            · rintro ⟨hx | rfl, hgt⟩
              · exact ⟨hx, hgt⟩
              · omega
          dict_eq := hdict_step
          tag2_only := htag2_step
        }
    · -- Loop 2 exit
      have hpres_all : DictPreservesNonTag2 ds ds2 := hpres1.trans hinv_3.pres
      have hfin_h : (hL.take tv).toFinset = A.filter fun c => s < c := by
        rw [hinv_3.high_finset, hsfin]
      have ht_le := hinv_3.t_le
      have hh_len := hinv_3.high_len
      have hh_nd := hinv_3.high_nodup
      have hdict := hinv_3.dict_eq
      have htag := hinv_3.tag2_only
      sep_run
    · -- Loop 2 entry
      exact {
        i_le := Nat.zero_le _
        t_le := le_rfl
        high_len := List.length_replicate
        pres := DictPreservesNonTag2.refl dsCur
        high_nodup := by simp
        high_finset := by simp
        dict_eq := fun c => by simp [hds1_empty (2, c) rfl]
        tag2_only := fun k hk hne => absurd (hds1_empty k hk) hne
      }

/-! ### Procedure 2: `spFillLowUnused` -/

/-- Scan `c ∈ [1, s]`: for each `c ∉ sorted[0..s-1]`, insert `(2, c) ↦ highUsed[ptr]` and record
`lowUnused[ptr] := c`. Returns `ptr` (`= t`). -/
wram_def spFillLowUnused (fDictLookup fDictIns : ℕ) (D, highUsed, lowUnused, s, t) {
  ptr := 0
  for cIdx in 0 .. s {
    c := cIdx + 1
    r := fDictLookup(D, 2, c)
    if r == 0 {
      d := mem[highUsed + ptr]
      mem[lowUnused + ptr] := c
      z := fDictIns(D, 2, c, d)
      ptr := ptr + 1
    }
  }
  return ptr
}

/-- Specification of `spFillLowUnused`: completes the bijection `permOfSorted` in tag-`2` of `D`. -/
def spFillLowUnusedSpec (w : ℕ) :
    OSpec DictState (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Finset ℕ × List ℕ × List ℕ) where
  pre := fun (D, K, m, μ, s, t, A, sortedL, highL) args ds =>
    ⨆ (highUsed : ℕ) (lowUnused : ℕ),
      ⌜args = [D, highUsed, lowUnused, s, t] ∧
        ds (3, 0) = some D ∧ ds (3, 1) = some K ∧
        16 * m ≤ K ∧ SubDictColorsFit μ ds ∧ KeyInRange ds 2 ∧
        sortedL.length = m ∧ highL.length = m ∧ s ≤ m ∧ t ≤ s ∧
        m + 1 < 2 ^ w ∧ μ + 1 < 2 ^ w ∧
        A ⊆ Finset.Icc 1 μ ∧
        (sortedL.take s).Nodup ∧ (sortedL.take s).toFinset = A ∧
        (highL.take t).Nodup ∧ (highL.take t).toFinset = (A.filter fun c => s < c) ∧
        (∀ c, ds (2, c) = if c ∈ sortedL.take s then some ((sortedL.take s).idxOf c + 1) else none) ∧
        (∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k ≠ none → k.1 = 2 ∧ k.2 ∈ sortedL.take s)⌝ *
      Assn.list highUsed highL * Assn.free lowUnused m
  post := fun (D, _, m, μ, s, t, A, sortedL, highL) args ds r ds' =>
    ⨆ (highUsed : ℕ) (lowUnused : ℕ) (lowL : List ℕ),
      ⌜args = [D, highUsed, lowUnused, s, t] ∧ r = t ∧
        lowL.length = m ∧
        DictPreservesNonTag2 ds ds' ∧
        SortedPermLists μ s t A sortedL lowL highL ∧
        PermDictInv sortedL lowL s t (permOfSorted sortedL lowL highL s t) ds'⌝ *
      Assn.list highUsed highL * Assn.list lowUnused lowL

private structure FillLowInv (m s t : ℕ) (A : Finset ℕ) (sortedL highL : List ℕ) (ds0 : DictState)
    (cIdx ptr : ℕ) (lowL : List ℕ) (dsCur : DictState) : Prop where
  cIdx_le : cIdx ≤ s
  ptr_le : ptr ≤ t
  low_len : lowL.length = m
  pres : DictPreservesNonTag2 ds0 dsCur
  low_nodup : (lowL.take ptr).Nodup
  low_finset : (lowL.take ptr).toFinset = (Finset.Icc 1 cIdx).filter fun c => c ∉ A
  dict_eq : ∀ c, dsCur (2, c) =
    if c ∈ sortedL.take s then some ((sortedL.take s).idxOf c + 1)
    else if c ∈ lowL.take ptr then some ((highL.take t).getD ((lowL.take ptr).idxOf c) c)
    else none
  tag2_only : ∀ k : ℕ × ℕ, k.1 % 4 = 2 → dsCur k ≠ none →
    k.1 = 2 ∧ (k.2 ∈ sortedL.take s ∨ k.2 ∈ lowL.take ptr)

private lemma permDictInv_of_fillLow {s t : ℕ} {sortedL lowL highL : List ℕ} {dsCur : DictState}
    (hdict : ∀ c, dsCur (2, c) =
      if c ∈ sortedL.take s then some ((sortedL.take s).idxOf c + 1)
      else if c ∈ lowL.take t then some ((highL.take t).getD ((lowL.take t).idxOf c) c)
      else none)
    (htag : ∀ k : ℕ × ℕ, k.1 % 4 = 2 → dsCur k ≠ none →
      k.1 = 2 ∧ (k.2 ∈ sortedL.take s ∨ k.2 ∈ lowL.take t)) :
    PermDictInv sortedL lowL s t (permOfSorted sortedL lowL highL s t) dsCur where
  some_eq := fun c v hv => by
    rw [hdict c] at hv
    unfold permOfSorted
    by_cases h1 : c ∈ sortedL.take s
    · simp only [h1, ↓reduceIte] at hv ⊢; cases hv; rfl
    · by_cases h2 : c ∈ lowL.take t
      · simp only [h1, h2, ↓reduceIte] at hv ⊢; cases hv; rfl
      · simp only [h1, h2, ↓reduceIte] at hv; cases hv
  none_eq := fun c h0 => by
    rw [hdict c] at h0
    unfold permOfSorted
    by_cases h1 : c ∈ sortedL.take s
    · simp only [h1, ↓reduceIte] at h0; cases h0
    · by_cases h2 : c ∈ lowL.take t
      · simp only [h1, h2, ↓reduceIte] at h0; cases h0
      · simp only [h1, h2, ↓reduceIte]
  tag2_only := htag

theorem spFillLowUnused_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ} (hw : 6 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (spFillLowUnused dp.fLookup dp.fInsert)) (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((spFillLowUnusedSpec w).withCost fun x _ => 110 * x.2.2.2.2.1 + 50) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hLookup := rdictLookup_omeets (w := w) hdp (p := p) isPriv
  have hIns := rdictInsert_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨D, K, m, μ, s, t, A, sortedL, highL⟩ with
    hopen hcap hKm hfit hkey2 hslen hhlen hsm hts hmw hμw hAsub hsnd hsfin hhnd hhfin hds0 htag0
  rw [Assn.free]
  sep_words
  have h2_lt : 2 < 2 ^ w := by omega
  have h2_tag : (2 : ℕ) % 4 < 3 := by decide
  have hs_eq_A : s = A.card := by
    rw [← hsfin, List.toFinset_card_of_nodup hsnd, List.length_take]; omega
  have hs_le_mu : s ≤ μ := by
    rw [hs_eq_A]; calc A.card ≤ (Finset.Icc 1 μ).card := Finset.card_le_card hAsub
      _ = μ := by simp
  have ht_eq_lowCard : t = ((Finset.Icc 1 s).filter fun c => c ∉ A).card := by
    have h1 : t = (A.filter fun c => s < c).card := by
      rw [← hhfin, List.toFinset_card_of_nodup hhnd, List.length_take]; omega
    rw [h1, SortedPermLists.card_high_eq_low hAsub hs_eq_A]
  sep_step
  sep_for
    (fun cIdx (st : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × DictState) =>
      let (ptrv, cv, rv, dv, zv, lowL, dsCur) := st
      ⟨[D, highUsed, lowUnused, s, t, ptrv, cIdx, cv, rv, dv, zv], dsCur,
       FillLowInv m s t A sortedL highL ds cIdx ptrv lowL dsCur,
       95 * (s - cIdx) + 15,
       [Assn.list highUsed highL, Assn.list lowUnused lowL]⟩)
    with ⟨ptrv, cv, rv, dv, zv, lowL, dsCur⟩
  · have hc_w : cIdx + 1 < 2 ^ w := by omega
    have hopenCur : dsCur (3, 0) = some D := (hinv.pres (3, 0) (by decide)).trans hopen
    have hcapCur : dsCur (3, 1) = some K := (hinv.pres (3, 1) (by decide)).trans hcap
    have hfitCur : SubDictColorsFit μ dsCur := hfit.of_eq_colors (hinv.pres keyDictColors (by decide))
    have hkey2Cur : KeyInRange dsCur 2 := fun B hB =>
      hkey2 B ((hinv.pres keyDictKeys (by decide)).symm.trans hB)
    have hval_lt : ∀ v, dsCur (2, cIdx + 1) = some v → v + 1 < 2 ^ w := by
      intro v hv
      rw [hinv.dict_eq (cIdx + 1)] at hv
      split_ifs at hv with h1 h2
      · cases hv
        have hlt := List.idxOf_lt_length_of_mem h1
        have hlenS : (sortedL.take s).length = s := by rw [List.length_take]; omega
        omega
      · cases hv
        have hlt := List.idxOf_lt_length_of_mem h2
        have hple := hinv.ptr_le
        have hlenL : (lowL.take ptrv).length = ptrv := by rw [List.length_take, hinv.low_len]; omega
        have hlenH : (highL.take t).length = t := by rw [List.length_take]; omega
        have hidx_lt : (lowL.take ptrv).idxOf (cIdx + 1) < (highL.take t).length := by omega
        rw [List.getD_eq_getElem _ _ hidx_lt]
        have hmemH : (highL.take t)[(lowL.take ptrv).idxOf (cIdx + 1)]'hidx_lt ∈ highL.take t :=
          List.getElem_mem hidx_lt
        have hm := Finset.mem_filter.mp (hhfin ▸ List.mem_toFinset.mpr hmemH)
        have hIcc := Finset.mem_Icc.mp (hAsub hm.1)
        omega
    have hnot_low_prev : cIdx + 1 ∉ lowL.take ptrv := fun hm => by
      have hm' := hinv.low_finset ▸ List.mem_toFinset.mpr hm
      have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1
      omega
    sep_step
    sep_step from (D, 2, cIdx + 1) with hr_none hr_some
    sep_step
    · -- `r == 0`: `cIdx + 1 ∉ A`
      have hds_none : dsCur (2, cIdx + 1) = none := hr_none.mp hcond
      have hnot_S : cIdx + 1 ∉ sortedL.take s := fun hm => by
        rw [hinv.dict_eq (cIdx + 1)] at hds_none
        simp only [hm, ↓reduceIte] at hds_none
        cases hds_none
      have hnot_A : cIdx + 1 ∉ A := fun hm =>
        hnot_S (List.mem_toFinset.mp (hsfin.symm ▸ hm))
      have hptr_lt_t : ptrv < t := by
        have hcard_ptr : ptrv = ((Finset.Icc 1 cIdx).filter fun c => c ∉ A).card := by
          rw [← hinv.low_finset, List.toFinset_card_of_nodup hinv.low_nodup, List.length_take,
            hinv.low_len]; have := hinv.ptr_le; omega
        have hsub : insert (cIdx + 1) ((Finset.Icc 1 cIdx).filter fun c => c ∉ A) ⊆
            (Finset.Icc 1 s).filter fun c => c ∉ A := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
          rcases hx with rfl | ⟨⟨h1, h2⟩, hna⟩
          · exact ⟨⟨by omega, by omega⟩, hnot_A⟩
          · exact ⟨⟨h1, by omega⟩, hna⟩
        have hnot_in : cIdx + 1 ∉ (Finset.Icc 1 cIdx).filter fun c => c ∉ A := by
          simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot_in] at hle
        omega
      have hptr_lt_h : ptrv < highL.length := by omega
      have hptr_lt_l : ptrv < lowL.length := by rw [hinv.low_len]; omega
      have hd_mem_A : highL[ptrv]'hptr_lt_h ∈ A := by
        have hlenH : (highL.take t).length = t := by rw [List.length_take]; omega
        have hltH : ptrv < (highL.take t).length := by omega
        have hmemH : (highL.take t)[ptrv]'hltH ∈ highL.take t := List.getElem_mem hltH
        have heqH : highL[ptrv]'hptr_lt_h = (highL.take t)[ptrv]'hltH := by simp
        rw [heqH]
        exact (Finset.mem_filter.mp (hhfin ▸ List.mem_toFinset.mpr hmemH)).1
      have hd_Icc := Finset.mem_Icc.mp (hAsub hd_mem_A)
      have hcr : ColorInRange dsCur (cIdx + 1) := hfitCur.colorInRange_of_le (by omega)
      have hlive : ∃ K', dsCur (3, 1) = some K' ∧
          LiveTagCardLe (Function.update dsCur (2, cIdx + 1) (some (highL[ptrv]'hptr_lt_h)))
            (2 % 4) (K' / 8) := by
        refine ⟨K, hcapCur, ?_⟩
        let S : Finset (ℕ × ℕ) :=
          insert (2, cIdx + 1) (((sortedL.take s).toFinset ∪ (lowL.take ptrv).toFinset).image fun x => (2, x))
        refine liveTagCardLe_of_finset S ?_ ?_
        · calc S.card ≤ (((sortedL.take s).toFinset ∪ (lowL.take ptrv).toFinset).image fun x => (2, x)).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ ((sortedL.take s).toFinset ∪ (lowL.take ptrv).toFinset).card + 1 :=
                Nat.add_le_add_right Finset.card_image_le 1
            _ ≤ (sortedL.take s).toFinset.card + (lowL.take ptrv).toFinset.card + 1 :=
                Nat.add_le_add_right (Finset.card_union_le _ _) 1
            _ ≤ (sortedL.take s).length + (lowL.take ptrv).length + 1 :=
                Nat.add_le_add_right (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)) 1
            _ ≤ s + ptrv + 1 := by simp; omega
            _ ≤ K / 8 := by omega
        · intro k hk hne
          by_cases hkc : k = (2, cIdx + 1)
          · subst hkc; exact Finset.mem_insert_self _ _
          · rw [Function.update_of_ne hkc] at hne
            obtain ⟨hk1, h1 | h2⟩ := hinv.tag2_only k hk hne
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨k.2, Finset.mem_union_left _ (List.mem_toFinset.mpr h1), Prod.ext hk1.symm rfl⟩)
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
                ⟨k.2, Finset.mem_union_right _ (List.mem_toFinset.mpr h2), Prod.ext hk1.symm rfl⟩)
      have hptr1_w : ptrv + 1 < 2 ^ w := by omega
      sep_step; sep_step
      sep_step from (D, 2, cIdx + 1, highL[ptrv]'hptr_lt_h)
      sep_run
      have htake_l : (lowL.set ptrv (cIdx + 1)).take (ptrv + 1) = lowL.take ptrv ++ [cIdx + 1] :=
        take_set_append_singleton hptr_lt_l
      exact {
        cIdx_le := by omega
        ptr_le := by omega
        low_len := by simp [hinv.low_len]
        pres := hinv.pres.trans (DictPreservesNonTag2.update_tag2 dsCur (by decide) _)
        low_nodup := by
          rw [htake_l]
          exact List.nodup_append.mpr ⟨hinv.low_nodup, List.nodup_singleton _,
            fun a ha b hb => by simp at hb; subst hb; exact fun heq => hnot_low_prev (heq ▸ ha)⟩
        low_finset := by
          rw [htake_l, List.toFinset_append, hinv.low_finset]
          ext x
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset,
            List.mem_singleton]
          constructor
          · rintro (⟨⟨h1, h2⟩, hna⟩ | rfl)
            · exact ⟨⟨h1, by omega⟩, hna⟩
            · exact ⟨⟨by omega, le_rfl⟩, hnot_A⟩
          · rintro ⟨⟨h1, h2⟩, hna⟩
            by_cases hx : x = cIdx + 1
            · exact Or.inr hx
            · exact Or.inl ⟨⟨h1, by omega⟩, hna⟩
        dict_eq := fun c => by
          rw [htake_l]
          by_cases hcc : c = cIdx + 1
          · subst hcc
            simp only [Function.update_self, hnot_S, List.mem_append, List.mem_singleton, or_true, ↓reduceIte]
            rw [List.idxOf_append_of_notMem hnot_low_prev, List.idxOf_cons_self, List.length_take,
              hinv.low_len, min_eq_left (by omega : ptrv ≤ m), Nat.add_zero,
              List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take]
          · have hne : (2, c) ≠ (2, cIdx + 1) := fun h => hcc (congrArg Prod.snd h)
            rw [Function.update_of_ne hne, hinv.dict_eq c]
            by_cases hcs : c ∈ sortedL.take s
            · simp only [hcs, ↓reduceIte]
            · simp only [hcs, ↓reduceIte]
              by_cases hcl : c ∈ lowL.take ptrv
              · simp only [hcl, List.mem_append, List.mem_singleton, true_or, ↓reduceIte,
                  List.idxOf_append_of_mem hcl]
              · simp only [hcl, List.mem_append, List.mem_singleton, hcc, or_self, ↓reduceIte]
        tag2_only := fun k hk hne => by
          rw [htake_l, List.mem_append, List.mem_singleton]
          by_cases hkc : k = (2, cIdx + 1)
          · subst hkc; exact ⟨rfl, Or.inr (Or.inr rfl)⟩
          · rw [Function.update_of_ne hkc] at hne
            obtain ⟨hk1, h1 | h2⟩ := hinv.tag2_only k hk hne
            · exact ⟨hk1, Or.inl h1⟩
            · exact ⟨hk1, Or.inr (Or.inl h2)⟩
      }
    · -- `r ≠ 0`: `cIdx + 1 ∈ A` (already in `sortedL.take s`)
      have hds_ne : dsCur (2, cIdx + 1) ≠ none := fun h0 => hcond (hr_none.mpr h0)
      have hmem_S : cIdx + 1 ∈ sortedL.take s := by
        obtain ⟨_, h1 | h2⟩ := hinv.tag2_only (2, cIdx + 1) rfl hds_ne
        · exact h1
        · exact absurd h2 hnot_low_prev
      have hmem_A : cIdx + 1 ∈ A := hsfin ▸ List.mem_toFinset.mpr hmem_S
      sep_run
      exact {
        cIdx_le := by omega
        ptr_le := hinv.ptr_le
        low_len := hinv.low_len
        pres := hinv.pres
        low_nodup := hinv.low_nodup
        low_finset := by
          rw [hinv.low_finset]
          ext x
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hna⟩; exact ⟨⟨h1, by omega⟩, hna⟩
          · rintro ⟨⟨h1, h2⟩, hna⟩
            have hne : x ≠ cIdx + 1 := fun hx => hna (hx ▸ hmem_A)
            exact ⟨⟨h1, by omega⟩, hna⟩
        dict_eq := hinv.dict_eq
        tag2_only := hinv.tag2_only
      }
  · -- Loop exit: `cIdx = s`
    have hptr_eq_t : ptrv = t := by
      have h1 : ptrv = ((Finset.Icc 1 s).filter fun c => c ∉ A).card := by
        rw [← hinv.low_finset, List.toFinset_card_of_nodup hinv.low_nodup, List.length_take,
          hinv.low_len]; have := hinv.ptr_le; omega
      rw [h1, ← ht_eq_lowCard]
    subst hptr_eq_t
    have hSPL : SortedPermLists μ s ptrv A sortedL lowL highL := {
      s_le_sorted := by omega
      t_le_low := by rw [hinv.low_len]; omega
      t_le_high := by omega
      A_sub := hAsub
      sorted_nodup := hsnd
      sorted_finset := hsfin
      high_nodup := hhnd
      high_finset := hhfin
      low_nodup := hinv.low_nodup
      low_finset := hinv.low_finset
    }
    have hPD : PermDictInv sortedL lowL s ptrv (permOfSorted sortedL lowL highL s ptrv) dsCur :=
      permDictInv_of_fillLow hinv.dict_eq hinv.tag2_only
    have hlow_len := hinv.low_len
    have hpres := hinv.pres
    sep_run
  · -- Loop entry
    exact {
      cIdx_le := Nat.zero_le _
      ptr_le := Nat.zero_le _
      low_len := List.length_replicate
      pres := DictPreservesNonTag2.refl ds
      low_nodup := by simp
      low_finset := by simp
      dict_eq := fun c => by rw [hds0 c]; by_cases hc : c ∈ sortedL.take s <;> simp [hc]
      tag2_only := fun k hk hne => let ⟨hk1, hm⟩ := htag0 k hk hne; ⟨hk1, Or.inl hm⟩
    }

/-! ### Procedure 3: `spLookupPerm` (`O(1)` query for `π(c)`, with `0 ↦ 0`) -/

/-- Evaluate `π(c)` via tag-`2` lookup (`0 ↦ 0`) in `O(1)` oracle time. -/
wram_def spLookupPerm (fDictLookup : ℕ) (D, c) {
  if c == 0 {
    return 0
  }
  r := fDictLookup(D, 2, c)
  if r == 0 {
    return c
  } else {
    return r - 1
  }
}

/-- Specification of `spLookupPerm`: returns `0` when `c = 0`, and `π c` when `1 ≤ c ≤ μ`. -/
def spLookupPermSpec (w : ℕ) :
    OSpec DictState (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × (ℕ → ℕ)) where
  pre := fun (D, μ, s, t, sortedL, lowL, π) args ds =>
    ⨆ (c : ℕ),
      ⌜args = [D, c] ∧
        ds (3, 0) = some D ∧ μ + 1 < 2 ^ w ∧ c ≤ μ ∧
        (∀ d, 1 ≤ d → d ≤ μ → π d ≤ μ) ∧
        PermDictInv sortedL lowL s t π ds⌝
  post := fun (D, _, _, _, _, _, π) args ds v ds' =>
    ⨆ (c : ℕ),
      ⌜args = [D, c] ∧ ds' = ds ∧ v = (if c = 0 then 0 else π c)⌝

theorem spLookupPerm_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ} (hw : 6 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (spLookupPerm dp.fLookup)) (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((spLookupPermSpec w).withCost fun _ _ => 50) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hLookup := rdictLookup_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨D, μ, s, t, sortedL, lowL, π⟩ with hopen hμw hcμ hπμ hPD
  sep_words
  sep_step
  · sep_run
  · have h2_lt : 2 < 2 ^ w := by omega
    have h2_tag : (2 : ℕ) % 4 < 3 := by decide
    have hval_lt : ∀ v, ds (2, c) = some v → v + 1 < 2 ^ w := fun v hv => by
      have heq := hPD.some_eq c v hv
      have := hπμ c (by omega) hcμ
      omega
    sep_step
    sep_step from (D, 2, c) with hr_none hr_some
    sep_step
    · have hπc := hPD.none_eq c (hr_none.mp hcond_1)
      sep_run
    · have hds_some := (hr_some (r - 1)).mp (by omega)
      have hπc := hPD.some_eq c (r - 1) hds_some
      sep_run

/-! ### Procedure 4: `spCleanPermDict` (delete all `s + t` tag-2 keys) -/

/-- Delete all tag-`2` permutation entries `(2, sorted[0..s-1])` and `(2, lowUnused[0..t-1])`,
restoring `DictTag2Empty` in `O(s + t + 1)` oracle time. -/
wram_def spCleanPermDict (fDictDel : ℕ) (D, sorted, lowUnused, s, t) {
  for i in 0 .. s {
    c := mem[sorted + i]
    z := fDictDel(D, 2, c)
  }
  for j in 0 .. t {
    c := mem[lowUnused + j]
    z := fDictDel(D, 2, c)
  }
  return 0
}

/-- Specification of `spCleanPermDict`: restores `DictTag2Empty ds'` and preserves all keys outside
tag `2`. -/
def spCleanPermDictSpec :
    OSpec DictState (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (D, m, s, t, sortedL, lowL) args ds =>
    ⨆ (sorted : ℕ) (lowUnused : ℕ),
      ⌜args = [D, sorted, lowUnused, s, t] ∧
        ds (3, 0) = some D ∧
        sortedL.length = m ∧ lowL.length = m ∧ s ≤ m ∧ t ≤ m ∧
        (∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k ≠ none →
          k.1 = 2 ∧ (k.2 ∈ sortedL.take s ∨ k.2 ∈ lowL.take t))⌝ *
      Assn.list sorted sortedL * Assn.list lowUnused lowL
  post := fun (D, _, s, t, sortedL, lowL) args ds r ds' =>
    ⨆ (sorted : ℕ) (lowUnused : ℕ),
      ⌜args = [D, sorted, lowUnused, s, t] ∧ r = 0 ∧
        DictPreservesNonTag2 ds ds' ∧ DictTag2Empty ds'⌝ *
      Assn.list sorted sortedL * Assn.list lowUnused lowL

theorem spCleanPermDict_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ} (hw : 6 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (spCleanPermDict dp.fDelete)) (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p f
      (spCleanPermDictSpec.withCost fun x _ => 45 * x.2.2.1 + 45 * x.2.2.2.1 + 50) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hDel := rdictDelete_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨D, m, s, t, sortedL, lowL⟩ with hopen hslen hllen hsm htm htag2
  sep_words
  have h2_lt : 2 < 2 ^ w := by omega
  have h2_tag : (2 : ℕ) % 4 < 3 := by decide
  -- Loop 1: delete `(2, sortedL[i])`
  sep_for
    (fun i (st : ℕ × ℕ × DictState) =>
      let (cv, zv, dsCur) := st
      ⟨[D, sorted, lowUnused, s, t, i, cv, zv, 0], dsCur,
       i ≤ s ∧ DictPreservesNonTag2 ds dsCur ∧
         (∀ k : ℕ × ℕ, k.1 % 4 = 2 → dsCur k ≠ none →
           k.1 = 2 ∧ ((k.2 ∈ sortedL.take s ∧ k.2 ∉ sortedL.take i) ∨ k.2 ∈ lowL.take t)),
       35 * (s - i) + 45 * t + 30,
       [Assn.list sorted sortedL, Assn.list lowUnused lowL]⟩)
    with ⟨cv, zv, dsCur⟩
  · have hi_s : i < sortedL.length := by omega
    have hopenCur : dsCur (3, 0) = some D := (hinv_1 (3, 0) (by decide)).trans hopen
    sep_step
    sep_step from (D, 2, sortedL[i]'hi_s)
    · subst h_1; exact hinv_1.trans (DictPreservesNonTag2.update_tag2 dsCur (by decide) none)
    · subst h_1
      intro k hk hne
      have hne_i : k ≠ (2, sortedL[i]'hi_s) := by rintro rfl; simp at hne
      rw [Function.update_of_ne hne_i] at hne
      obtain ⟨hk1, ⟨hms, hnmi⟩ | hml⟩ := hinv_2 k hk hne
      · refine ⟨hk1, Or.inl ⟨hms, ?_⟩⟩
        rw [List.take_add_one, List.getElem?_eq_getElem hi_s, Option.toList_some, List.mem_append,
          List.mem_singleton]
        rintro (h1 | h2)
        · exact hnmi h1
        · exact hne_i (Prod.ext hk1 h2)
      · exact ⟨hk1, Or.inr hml⟩
  · -- Loop 2: delete `(2, lowL[j])`
    have hpres1 : DictPreservesNonTag2 ds dsCur := hinv_1
    have hrem1 : ∀ k : ℕ × ℕ, k.1 % 4 = 2 → dsCur k ≠ none → k.1 = 2 ∧ k.2 ∈ lowL.take t := by
      intro k hk hne
      obtain ⟨hk1, ⟨hms, hnms⟩ | hml⟩ := hinv_2 k hk hne
      · exact absurd hms hnms
      · exact ⟨hk1, hml⟩
    sep_for
      (fun j (st : ℕ × ℕ × DictState) =>
        let (cv2, zv2, ds2) := st
        ⟨[D, sorted, lowUnused, s, t, s, cv2, zv2, j], ds2,
         j ≤ t ∧ DictPreservesNonTag2 dsCur ds2 ∧
           (∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds2 k ≠ none →
             k.1 = 2 ∧ k.2 ∈ lowL.take t ∧ k.2 ∉ lowL.take j),
         35 * (t - j) + 10,
         [Assn.list sorted sortedL, Assn.list lowUnused lowL]⟩)
      with ⟨cv2, zv2, ds2⟩
    · have hj_l : j < lowL.length := by omega
      have hopen2 : ds2 (3, 0) = some D := ((hpres1.trans hinv_3_1) (3, 0) (by decide)).trans hopen
      sep_step
      sep_step from (D, 2, lowL[j]'hj_l)
      · subst h_1; exact hinv_3_1.trans (DictPreservesNonTag2.update_tag2 ds2 (by decide) none)
      · subst h_1
        intro k hk hne
        have hne_j : k ≠ (2, lowL[j]'hj_l) := by rintro rfl; simp at hne
        rw [Function.update_of_ne hne_j] at hne
        obtain ⟨hk1, hmt, hnmj⟩ := hinv_3_2 k hk hne
        refine ⟨hk1, hmt, ?_⟩
        rw [List.take_add_one, List.getElem?_eq_getElem hj_l, Option.toList_some, List.mem_append,
          List.mem_singleton]
        rintro (h1 | h2)
        · exact hnmj h1
        · exact hne_j (Prod.ext hk1 h2)
    · have hempty : DictTag2Empty ds2 := fun k hk => by
        by_contra hne
        obtain ⟨_, hmt, hnmt⟩ := hinv_3_2 k hk hne
        exact hnmt hmt
      have hpres_all : DictPreservesNonTag2 ds ds2 := hpres1.trans hinv_3_1
      sep_run

end VizingDet.Prog
