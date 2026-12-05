module

public import VizingDet.Prog.Extend.PackEdges

/-!
# Packing Renumbered Subproblem U-Fans (`Extend-Coloring`)

After `extPackLightEdges` and `extBuildSwapB` have populated `edgeNewIdx[e]` with the local edge
index for every edge `e` belonging to any non-empty subproblem (both light and heavy), this file
renumbers and packs all `lam = |Ũ|` extracted u-fans from `rawFans` into `starFans` (for `kStar`)
and `lightFans` (for every light non-empty `k ≠ kStar`, placed at `8 * fanOff[k]`).

Main definitions and theorems:
* `subFanList`, `renumSubUFan`, `renumSubFanList`: deterministic per-subproblem u-fan lists whose
  `toFinset` equals `renumUFans (subUFans sp k) toLocal_k`.
* `list_slice_eq_flatFans`: converts the pointwise 8-word array invariant into an exact
  `flatFans (renumSubFanList ...)` slice equality for `extBuildSubDS`.
* `extPackFans` and `extPackFans_meetsPriv`: single-loop `O(lam + 1)` procedure packing both
  `starFans` and `lightFans`.
-/

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

@[expose] public section

/-! ### 8-word block update helper `listSet8` and slice bridge -/

/-- Update 8 consecutive cells `xs[p .. p+7]` to `[v0, …, v7]`. -/
def listSet8 (xs : List ℕ) (p v0 v1 v2 v3 v4 v5 v6 v7 : ℕ) : List ℕ :=
  (((((((xs.set p v0).set (p + 1) v1).set (p + 2) v2).set (p + 3) v3).set (p + 4) v4).set
    (p + 5) v5).set (p + 6) v6).set (p + 7) v7

@[simp] theorem listSet8_length (xs : List ℕ) (p v0 v1 v2 v3 v4 v5 v6 v7 : ℕ) :
    (listSet8 xs p v0 v1 v2 v3 v4 v5 v6 v7).length = xs.length := by
  simp [listSet8]

theorem listSet8_getD_eq {xs : List ℕ} {p v0 v1 v2 v3 v4 v5 v6 v7 j : ℕ}
    (hp : p + 7 < xs.length) (hj : j < 8) :
    (listSet8 xs p v0 v1 v2 v3 v4 v5 v6 v7).getD (p + j) 0 =
      [v0, v1, v2, v3, v4, v5, v6, v7].getD j 0 := by
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [listSet8, Nat.add_zero]
    rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega),
      getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega),
      getD_set_ne (by omega), getD_set_eq (by omega)]; rfl
  · simp only [listSet8]
    rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega),
      getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega),
      getD_set_eq (by simp; omega)]; rfl
  · simp only [listSet8]
    rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega),
      getD_set_ne (by omega), getD_set_ne (by omega), getD_set_eq (by simp; omega)]; rfl
  · simp only [listSet8]
    rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega),
      getD_set_ne (by omega), getD_set_eq (by simp; omega)]; rfl
  · simp only [listSet8]
    rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega),
      getD_set_eq (by simp; omega)]; rfl
  · simp only [listSet8]
    rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_eq (by simp; omega)]; rfl
  · simp only [listSet8]
    rw [getD_set_ne (by omega), getD_set_eq (by simp; omega)]; rfl
  · simp only [listSet8]
    rw [getD_set_eq (by simp; omega)]; rfl

theorem listSet8_getD_ne {xs : List ℕ} {p v0 v1 v2 v3 v4 v5 v6 v7 a : ℕ}
    (hdisj : a < p ∨ p + 7 < a) :
    (listSet8 xs p v0 v1 v2 v3 v4 v5 v6 v7).getD a 0 = xs.getD a 0 := by
  simp only [listSet8]
  rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega),
    getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega),
    getD_set_ne (by omega), getD_set_ne (by omega)]

/-- Convert a pointwise 8-word invariant on `buf` at offset `8 * off` into an exact slice equality
with `flatFans fs`. -/
theorem list_slice_eq_flatFans {buf : List ℕ} {fs : List (UFan3 ℕ ℕ)} {off : ℕ}
    (hlen : 8 * (off + fs.length) ≤ buf.length)
    (hpt : ∀ idx (hidx : idx < fs.length), ∀ j < 8,
      buf.getD (8 * (off + idx) + j) 0 = (ufan8 (fs[idx]'hidx)).getD j 0) :
    (buf.drop (8 * off)).take (8 * fs.length) = flatFans fs := by
  refine List.ext_getElem (by simp [flatFans_length]; omega) fun t ht1 ht2 => ?_
  have ht_lt : t < 8 * fs.length := by rw [flatFans_length] at ht2; exact ht2
  have hidx : t / 8 < fs.length := by omega
  have hj : t % 8 < 8 := Nat.mod_lt t (by omega)
  have ht_split : 8 * (t / 8) + t % 8 = t := by omega
  rw [List.getElem_take, List.getElem_drop]
  have hL : buf[8 * off + t]'(by omega) = buf.getD (8 * (off + t / 8) + t % 8) 0 := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    congr 1; omega
  have hR : (flatFans fs)[t]'ht2 = (ufan8 (fs[t / 8]'hidx)).getD (t % 8) 0 := by
    have h1 := flatFans_getElem (fs := fs) hidx hj
    have h2 : (flatFans fs)[t]'ht2 = (flatFans fs)[8 * (t / 8) + t % 8]'(by rw [flatFans_length]; omega) := by
      congr 1; omega
    rw [h2, h1, List.getD_eq_getElem _ _ (by simp [ufan8]; omega)]; rfl
  rw [hL, hR, hpt (t / 8) hidx (t % 8) hj]

/-! ### Deterministic per-subproblem u-fan lists and `renumUFans` bridge -/

/-- Renumber one u-fan `f` of subproblem `k`: encode its three colors via `encodeColor` and map
its two edges via `toLocal`. -/
def renumSubUFan {η : ℕ} (toLocal : ℕ → ℕ) (sp : SparsifyResult ℕ ℕ η) (k : Fin η)
    (f : UFan3 ℕ ℕ) : UFan3 ℕ ℕ :=
  mapUFanEdges toLocal (UFan3.mapColors (encodeColor (sp.colorSets k)) f)

/-- Ordered list of u-fans among `fanList.take n` belonging to subproblem `k`. -/
def subFanList {η : ℕ} (fanList : List (UFan3 ℕ ℕ)) (sp : SparsifyResult ℕ ℕ η) (k : Fin η)
    (n : ℕ) : List (UFan3 ℕ ℕ) :=
  (fanList.take n).filter (fun f => decide (f ∈ subUFansRaw sp k))

@[simp] theorem subFanList_zero {η : ℕ} (fanList : List (UFan3 ℕ ℕ))
    (sp : SparsifyResult ℕ ℕ η) (k : Fin η) :
    subFanList fanList sp k 0 = [] := rfl

theorem subFanList_succ {η : ℕ} (fanList : List (UFan3 ℕ ℕ))
    (sp : SparsifyResult ℕ ℕ η) (k : Fin η) {i : ℕ} (hi : i < fanList.length) :
    subFanList fanList sp k (i + 1) =
      if fanList[i]'hi ∈ subUFansRaw sp k then subFanList fanList sp k i ++ [fanList[i]'hi]
      else subFanList fanList sp k i := by
  unfold subFanList
  rw [List.take_succ_eq_append_getElem hi, List.filter_append]
  simp only [List.filter_cons, List.filter_nil]
  by_cases h : fanList[i]'hi ∈ subUFansRaw sp k
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]

theorem subFanList_prefix {η : ℕ} (fanList : List (UFan3 ℕ ℕ))
    (sp : SparsifyResult ℕ ℕ η) (k : Fin η) {a b : ℕ} (hab : a ≤ b) :
    subFanList fanList sp k a <+: subFanList fanList sp k b := by
  unfold subFanList
  have hpre : fanList.take a <+: fanList.take b := by
    have h : (fanList.take b).take a = fanList.take a := by
      rw [List.take_take, Nat.min_eq_left hab]
    rw [← h]
    exact List.take_prefix a (fanList.take b)
  obtain ⟨t, ht⟩ := hpre
  rw [← ht, List.filter_append]
  exact List.prefix_append _ _

theorem subFanList_length_le_full {η : ℕ} (fanList : List (UFan3 ℕ ℕ))
    (sp : SparsifyResult ℕ ℕ η) (k : Fin η) (i : ℕ) :
    (subFanList fanList sp k i).length ≤ (subFanList fanList sp k fanList.length).length := by
  by_cases hi : i ≤ fanList.length
  · exact (subFanList_prefix fanList sp k hi).length_le
  · have h1 : fanList.take i = fanList.take fanList.length := by
      rw [List.take_of_length_le (by omega), List.take_length]
    simp [subFanList, h1]

theorem subFanList_length_mono {η : ℕ} (fanList : List (UFan3 ℕ ℕ))
    (sp : SparsifyResult ℕ ℕ η) (k : Fin η) {a b : ℕ} (hab : a ≤ b) :
    (subFanList fanList sp k a).length ≤ (subFanList fanList sp k b).length :=
  (subFanList_prefix fanList sp k hab).length_le

theorem subFanList_nodup {η : ℕ} {fanList : List (UFan3 ℕ ℕ)} (hnd : fanList.Nodup)
    (sp : SparsifyResult ℕ ℕ η) (k : Fin η) (n : ℕ) :
    (subFanList fanList sp k n).Nodup :=
  List.Nodup.filter _ (hnd.sublist (List.take_sublist n fanList))

theorem subFanList_toFinset {η : ℕ} {fanList : List (UFan3 ℕ ℕ)} {sp : SparsifyResult ℕ ℕ η}
    (hfin : fanList.toFinset = sp.ufans) (k : Fin η) :
    (subFanList fanList sp k fanList.length).toFinset = subUFansRaw sp k := by
  ext f
  simp only [subFanList, List.take_length, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro hf; exact ⟨List.mem_toFinset.mp (hfin.symm ▸ (mem_subUFansRaw.mp hf).1), hf⟩

theorem subFanList_length_eq_card {η : ℕ} {fanList : List (UFan3 ℕ ℕ)} {sp : SparsifyResult ℕ ℕ η}
    (hnd : fanList.Nodup) (hfin : fanList.toFinset = sp.ufans) (k : Fin η) :
    (subFanList fanList sp k fanList.length).length = (subUFansRaw sp k).card := by
  rw [← List.toFinset_card_of_nodup (subFanList_nodup hnd sp k fanList.length),
    subFanList_toFinset hfin k]

theorem subFanList_getElem_of_mem {η : ℕ} {fanList : List (UFan3 ℕ ℕ)}
    {sp : SparsifyResult ℕ ℕ η} {k : Fin η} {i : ℕ} (hi : i < fanList.length)
    (hmem : fanList[i]'hi ∈ subUFansRaw sp k) :
    let idx := (subFanList fanList sp k i).length
    have hlt : idx < (subFanList fanList sp k fanList.length).length := by
      have h1 : idx + 1 = (subFanList fanList sp k (i + 1)).length := by
        rw [subFanList_succ fanList sp k hi]
        simp only [hmem, ↓reduceIte, List.length_append, List.length_singleton]; rfl
      have h2 := subFanList_length_mono fanList sp k (show i + 1 ≤ fanList.length by omega)
      omega
    (subFanList fanList sp k fanList.length)[idx]'hlt = fanList[i]'hi := by
  intro idx hlt
  have hpre := subFanList_prefix fanList sp k (show i + 1 ≤ fanList.length by omega)
  have hlt1 : idx < (subFanList fanList sp k (i + 1)).length := by
    rw [subFanList_succ fanList sp k hi]
    simp only [hmem, ↓reduceIte, List.length_append, List.length_singleton]; omega
  rw [← hpre.getElem hlt1]
  simp only [subFanList_succ fanList sp k hi, hmem, ↓reduceIte]
  rw [List.getElem_append_right (le_refl _)]
  simp

/-- Renumbered list of u-fans for subproblem `k` under local edge map `toLocal`. -/
def renumSubFanList {η : ℕ} (toLocal : ℕ → ℕ) (fanList : List (UFan3 ℕ ℕ))
    (sp : SparsifyResult ℕ ℕ η) (k : Fin η) : List (UFan3 ℕ ℕ) :=
  (subFanList fanList sp k fanList.length).map (renumSubUFan toLocal sp k)

theorem renumSubFanList_toFinset {η : ℕ} {fanList : List (UFan3 ℕ ℕ)} {sp : SparsifyResult ℕ ℕ η}
    (hfin : fanList.toFinset = sp.ufans) (toLocal : ℕ → ℕ) (k : Fin η) :
    (renumSubFanList toLocal fanList sp k).toFinset = renumUFans (subUFans sp k) toLocal := by
  ext g
  simp only [renumSubFanList, renumUFans, subUFans, renumSubUFan, List.mem_toFinset, List.mem_map,
    Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨UFan3.mapColors (encodeColor (sp.colorSets k)) f, ⟨f, ?_, rfl⟩, rfl⟩
    rw [← subFanList_toFinset hfin k]
    exact List.mem_toFinset.mpr hf
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨f, ?_, rfl⟩
    exact List.mem_toFinset.mp (subFanList_toFinset hfin k ▸ hf)

theorem renumSubFanList_nodup {η : ℕ} {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {fanList : List (UFan3 ℕ ℕ)} {sp : SparsifyResult ℕ ℕ η}
    (hnd : fanList.Nodup) (hfin : fanList.toFinset = sp.ufans)
    (hU : IsSeparableUFans G μ sp.coloring sp.ufans)
    {toLocal : ℕ → ℕ} {k : Fin η}
    (hinj : ∀ e₁ ∈ subEdges G sp k, ∀ e₂ ∈ subEdges G sp k, toLocal e₁ = toLocal e₂ → e₁ = e₂) :
    (renumSubFanList toLocal fanList sp k).Nodup := by
  unfold renumSubFanList
  refine List.Nodup.map_on ?_ (subFanList_nodup hnd sp k fanList.length)
  intro f₁ hf₁ f₂ hf₂ heq
  have hf1_raw : f₁ ∈ subUFansRaw sp k :=
    subFanList_toFinset hfin k ▸ List.mem_toFinset.mpr hf₁
  have hf2_raw : f₂ ∈ subUFansRaw sp k :=
    subFanList_toFinset hfin k ▸ List.mem_toFinset.mpr hf₂
  have hf1_mem : f₁ ∈ sp.ufans := (mem_subUFansRaw.mp hf1_raw).1
  have hf2_mem : f₂ ∈ sp.ufans := (mem_subUFansRaw.mp hf2_raw).1
  have he1_sub : f₁.edge₁ ∈ subEdges G sp k :=
    mem_subEdges.mpr (Or.inr ⟨f₁, hf1_raw, by simp [UFan3.edges]⟩)
  have he2_sub : f₂.edge₁ ∈ subEdges G sp k :=
    mem_subEdges.mpr (Or.inr ⟨f₂, hf2_raw, by simp [UFan3.edges]⟩)
  have he1_eq : f₁.edge₁ = f₂.edge₁ :=
    hinj f₁.edge₁ he1_sub f₂.edge₁ he2_sub (congrArg UFan3.edge₁ heq)
  by_contra hne
  have hdisj := hU.edge_disjoint f₁ hf1_mem f₂ hf2_mem hne
  exact (Finset.disjoint_left.mp hdisj) (show f₁.edge₁ ∈ f₁.edges by simp [UFan3.edges])
    (show f₁.edge₁ ∈ f₂.edges by simp [UFan3.edges, he1_eq])

theorem lightFanSumPrefix_mono_add (fanCntL : List ℕ) (kStar : ℕ)
    {k1 k2 : ℕ} (h12 : k1 < k2) (hlight1 : k1 ≠ kStar ∧ 0 < fanCntL.getD k1 0) :
    lightFanSumPrefix fanCntL kStar k1 + fanCntL.getD k1 0 ≤ lightFanSumPrefix fanCntL kStar k2 := by
  induction k2 with
  | zero => omega
  | succ k2 ih =>
    by_cases heq : k1 = k2
    · subst heq
      rw [lightFanSumPrefix_succ]; simp only [eq_true hlight1, ↓reduceIte]; exact le_refl _
    · have h1 := ih (by omega)
      rw [lightFanSumPrefix_succ]
      split_ifs <;> omega

theorem lightFanSumPrefix_disjoint {fanCntL : List ℕ} {kStar k1 k2 loc1 loc2 : ℕ}
    (hne : k1 ≠ k2)
    (hlight1 : k1 ≠ kStar ∧ 0 < fanCntL.getD k1 0)
    (hlight2 : k2 ≠ kStar ∧ 0 < fanCntL.getD k2 0)
    (hl1 : loc1 < fanCntL.getD k1 0) (hl2 : loc2 < fanCntL.getD k2 0) :
    lightFanSumPrefix fanCntL kStar k1 + loc1 ≠ lightFanSumPrefix fanCntL kStar k2 + loc2 := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := lightFanSumPrefix_mono_add fanCntL kStar hlt hlight1; omega
  · have := lightFanSumPrefix_mono_add fanCntL kStar hgt hlight2; omega

theorem two_mul_ufans_le_m {G : EdgeGraph ℕ ℕ} {μ m : ℕ} {χ : ℕ → Option ℕ}
    {U : Finset (UFan3 ℕ ℕ)} (hE : G.edges = Finset.range m)
    (hU : IsSeparableUFans G μ χ U) :
    2 * U.card ≤ m := by
  have hdisj : (U : Set (UFan3 ℕ ℕ)).PairwiseDisjoint UFan3.edges := fun f₁ hf₁ f₂ hf₂ hne =>
    hU.edge_disjoint f₁ hf₁ f₂ hf₂ hne
  have hsub : U.biUnion UFan3.edges ⊆ G.edges := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨f, hf, hef⟩ := he
    exact (EdgeGraph.mem_uncolored.mp ((hU.mem_damaged f hf).edges_subset_uncolored hef)).1
  have hcard : (U.biUnion UFan3.edges).card = ∑ f ∈ U, f.edges.card :=
    Finset.card_biUnion (fun f₁ hf₁ f₂ hf₂ hne => hdisj hf₁ hf₂ hne)
  have htwo : ∀ f ∈ U, f.edges.card = 2 := by
    intro f hf
    have hd := (isDamagedUFan_iff G μ χ f).mp (hU.mem_ufan f hf).toIsDamagedUFan
    have hne : f.edge₁ ≠ f.edge₂ := by
      intro heq
      have h1 : s(f.center, f.leaf₁) = s(f.center, f.leaf₂) := by
        rw [← hd.2.2.2.2.1, heq, hd.2.2.2.2.2.2.2.1]
      have h2 := Sym2.eq_iff.mp h1
      rcases h2 with ⟨_, hll⟩ | ⟨hcl, _⟩
      · exact hd.2.2.1 hll
      · exact hd.2.1 hcl
    exact Finset.card_pair hne
  have hsum : ∑ f ∈ U, f.edges.card = 2 * U.card := by
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle := Finset.card_le_card hsub
  rw [hcard, hsum, hE, Finset.card_range] at hle
  exact hle

/-! ### `extPackFans`: renumber and pack u-fans into `starFans` and `lightFans` -/

/-- Renumber edges (via `edgeNewIdx`) and encode colors (`c - k * twoR`) for all `lam` extracted
u-fans in `rawFans`, packing `kStar`'s u-fans into `starFans` and every light subproblem `k`'s
u-fans into `lightFans` starting at `8 * fanOff[k]`. Mutates `fanOff[k]` as write cursor and
returns `|Ũ_{kStar}|`, in `O(lam + 1)` steps. -/
wram_def extPackFans (lam, kStar, twoR, rawFans, edgeNewIdx, fanOff, lightFans, starFans) {
  stIdx := 0
  for i in 0 .. lam {
    src := 8 * i
    u := mem[rawFans + src]
    v := mem[rawFans + src + 1]
    wv := mem[rawFans + src + 2]
    e1 := mem[edgeNewIdx + mem[rawFans + src + 3]]
    e2 := mem[edgeNewIdx + mem[rawFans + src + 4]]
    cu := mem[rawFans + src + 5]
    cv := mem[rawFans + src + 6]
    cw := mem[rawFans + src + 7]
    k := (cu - 1) / twoR
    off := k * twoR
    cu := cu - off
    cv := cv - off
    cw := cw - off
    if k == kStar {
      dst := 8 * stIdx
      mem[starFans + dst] := u
      mem[starFans + dst + 1] := v
      mem[starFans + dst + 2] := wv
      mem[starFans + dst + 3] := e1
      mem[starFans + dst + 4] := e2
      mem[starFans + dst + 5] := cu
      mem[starFans + dst + 6] := cv
      mem[starFans + dst + 7] := cw
      stIdx := stIdx + 1
    } else {
      fIdx := mem[fanOff + k]
      mem[fanOff + k] := fIdx + 1
      dst := 8 * fIdx
      mem[lightFans + dst] := u
      mem[lightFans + dst + 1] := v
      mem[lightFans + dst + 2] := wv
      mem[lightFans + dst + 3] := e1
      mem[lightFans + dst + 4] := e2
      mem[lightFans + dst + 5] := cu
      mem[lightFans + dst + 6] := cv
      mem[lightFans + dst + 7] := cw
    }
  }
  return stIdx
}

/-- Input bundle for `extPackFans`. -/
structure ExtPackFansInput where
  x : ExtClassifyInput
  edgeNewIdxL : List ℕ
  fanCntL : List ℕ
  fanOffInit : List ℕ
  kStar : ℕ
  bufLen : ℕ

/-- Postcondition predicate of `extPackFans` (parameterized by `hkStar : p.kStar < p.x.η`). -/
def ExtPackFansPost (p : ExtPackFansInput) (hkStar : p.kStar < p.x.η)
    (fanOffOut lightFansOut starFansOut : List ℕ) (uStarRet : ℕ) : Prop :=
  let toLocal := fun e => p.edgeNewIdxL.getD e 0
  fanOffOut.length = p.x.η ∧
  lightFansOut.length = p.bufLen ∧
  starFansOut.length = p.bufLen ∧
  uStarRet = (subFanList p.x.fanList p.x.sp ⟨p.kStar, hkStar⟩ p.x.fanList.length).length ∧
  starFansOut.take (8 * uStarRet) =
    flatFans (renumSubFanList toLocal p.x.fanList p.x.sp ⟨p.kStar, hkStar⟩) ∧
  (∀ k : Fin p.x.η, k.val ≠ p.kStar → 0 < p.fanCntL.getD k.val 0 →
    (lightFansOut.drop (8 * p.fanOffInit.getD k.val 0)).take (8 * p.fanCntL.getD k.val 0) =
      flatFans (renumSubFanList toLocal p.x.fanList p.x.sp k))

/-- Specification of `extPackFans`. -/
def extPackFansSpec (w : ℕ) : Spec ExtPackFansInput where
  pre := fun p args =>
    let twoR := 2 * blockSize p.x.μ p.x.η
    ⨆ (rawFans : ℕ) (edgeNewIdx : ℕ) (fanOff : ℕ) (lightFans : ℕ) (starFans : ℕ),
      ⌜args = [p.x.fanList.length, p.kStar, twoR, rawFans, edgeNewIdx, fanOff, lightFans, starFans] ∧
        p.x.G.edges = Finset.range p.x.m ∧
        10 ≤ p.x.η ∧ 10 * p.x.η < p.x.μ ∧
        p.x.sp.colorSets = (fun k : Fin p.x.η => colorPairBlock p.x.μ p.x.η (k.val + 1)) ∧
        SparsifyPost p.x.G p.x.μ p.x.χ p.x.U p.x.η p.x.sp p.x.K₁ ∧
        p.x.fanList.Nodup ∧ p.x.fanList.toFinset = p.x.sp.ufans ∧
        p.edgeNewIdxL.length = p.x.m ∧
        p.fanCntL.length = p.x.η ∧ p.fanOffInit.length = p.x.η ∧
        p.kStar < p.x.η ∧
        (∀ k : Fin p.x.η, p.fanCntL.getD k.val 0 = (subUFansRaw p.x.sp k).card) ∧
        (∀ k < p.x.η, p.fanOffInit.getD k 0 =
          if k ≠ p.kStar ∧ 0 < p.fanCntL.getD k 0
          then lightFanSumPrefix p.fanCntL p.kStar k else 0) ∧
        8 * p.x.fanList.length ≤ p.bufLen ∧
        p.bufLen + 4 < 2 ^ w ∧ p.x.m + 2 < 2 ^ w ∧ p.x.μ + 1 < 2 ^ w ∧ p.x.η + 2 < 2 ^ w ∧
        rawFans + 8 * p.x.fanList.length ≤ 2 ^ w ∧
        edgeNewIdx + p.x.m ≤ 2 ^ w ∧
        fanOff + p.x.η ≤ 2 ^ w ∧
        lightFans + p.bufLen ≤ 2 ^ w ∧
        starFans + p.bufLen ≤ 2 ^ w⌝ *
      Assn.list rawFans (flatFans p.x.fanList) *
      Assn.list edgeNewIdx p.edgeNewIdxL *
      Assn.list fanOff p.fanOffInit *
      Assn.free lightFans p.bufLen *
      Assn.free starFans p.bufLen
  post := fun p args uStarRet =>
    let twoR := 2 * blockSize p.x.μ p.x.η
    ⨆ (rawFans : ℕ) (edgeNewIdx : ℕ) (fanOff : ℕ) (lightFans : ℕ) (starFans : ℕ)
      (fanOffOut : List ℕ) (lightFansOut : List ℕ) (starFansOut : List ℕ),
      ⌜args = [p.x.fanList.length, p.kStar, twoR, rawFans, edgeNewIdx, fanOff, lightFans, starFans] ∧
        ∃ hkStar : p.kStar < p.x.η,
          ExtPackFansPost p hkStar fanOffOut lightFansOut starFansOut uStarRet⌝ *
      Assn.list rawFans (flatFans p.x.fanList) *
      Assn.list edgeNewIdx p.edgeNewIdxL *
      Assn.list fanOff fanOffOut *
      Assn.list lightFans lightFansOut *
      Assn.list starFans starFansOut

private theorem renumSubUFan_ufan8 {x : ExtClassifyInput}
    (hη : 10 ≤ x.η) (hμ : 10 * x.η < x.μ)
    (hcs : x.sp.colorSets = fun k : Fin x.η => colorPairBlock x.μ x.η (k.val + 1))
    (hsp : SparsifyPost x.G x.μ x.χ x.U x.η x.sp x.K₁)
    {toLocal : ℕ → ℕ} {k : Fin x.η} {f : UFan3 ℕ ℕ} (hfk : f ∈ subUFansRaw x.sp k) :
    let twoR := 2 * blockSize x.μ x.η
    ufan8 (renumSubUFan toLocal x.sp k f) =
      [f.center, f.leaf₁, f.leaf₂, toLocal f.edge₁, toLocal f.edge₂,
        f.colorCenter - k.val * twoR, f.colorLeaf₁ - k.val * twoR, f.colorLeaf₂ - k.val * twoR] := by
  have hspec := ufan_subIdx_spec hη hμ hcs hsp (mem_subUFansRaw.mp hfk).1
  obtain ⟨hcc, hcl1, hcl2⟩ := hspec.2.2.2.2 k hfk
  simp only [ufan8, renumSubUFan, mapUFanEdges, UFan3.mapColors, hcs,
    encodeColor_colorPairBlock hcc, encodeColor_colorPairBlock hcl1, encodeColor_colorPairBlock hcl2]

set_option maxHeartbeats 350000 in
theorem extPackFans_meetsPriv {w : ℕ} {prog : Program} {f : ℕ} (hw : 15 < 2 ^ w)
    (hp : prog.procs[f]? = some extPackFans) :
    MeetsPriv w prog f ((extPackFansSpec w).withCost fun p _ => 310 * p.x.fanList.length + 50) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter p with hE hη hμ hcs hsp hnd hfin heNewL hfCntL hfOffL hkStar hfCntEq hfOffEq
    hbufLe hbufW hmW hμW hηW hrawW heNewW hfOffW hlFW hsFW
  let kStarFin : Fin p.x.η := ⟨p.kStar, hkStar⟩
  let toLocal : ℕ → ℕ := fun e => p.edgeNewIdxL.getD e 0
  set twoR := 2 * blockSize p.x.μ p.x.η with htwoR_def
  have htwoR_pos : 0 < twoR := by
    have := blockSize_pos (by omega : 0 < p.x.η) (by omega : 2 * p.x.η ≤ p.x.μ); omega
  have hfSumEq : p.fanCntL.sum = p.x.fanList.length := by
    rw [list_sum_eq_fin_sum hfCntL]
    have hsum : (∑ k : Fin p.x.η, p.fanCntL.getD k.val 0) =
        ∑ k : Fin p.x.η, (subUFansRaw p.x.sp k).card :=
      Finset.sum_congr rfl fun k _ => hfCntEq k
    rw [hsum, sum_card_subUFansRaw hsp.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2.1, ← hfin,
      List.toFinset_card_of_nodup hnd]
  rw [Assn.free, Assn.free]
  sep_words
  sep_step
  have hlight0 : ∀ k : Fin p.x.η, k.val ≠ p.kStar → 0 < p.fanCntL.getD k.val 0 →
      ∀ idx (hidx : idx < (subFanList p.x.fanList p.x.sp k 0).length), ∀ j < 8,
        (List.replicate p.bufLen 0).getD (8 * (p.fanOffInit.getD k.val 0 + idx) + j) 0 =
          (ufan8 (renumSubUFan toLocal p.x.sp k
            ((subFanList p.x.fanList p.x.sp k p.x.fanList.length)[idx]'(by
              have := subFanList_length_le_full p.x.fanList p.x.sp k 0; omega)))).getD j 0 := by
    intro _ _ _ _ hidx; simp [subFanList] at hidx
  sep_for
    (fun i (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) =>
      let (srcv, uv, vv, wvv, e1v, e2v, cuv, cvv, cwv, kv, offv, dstv, fidxv,
           fOffC, lFansC, sFansC) := st
      let stI := (subFanList p.x.fanList p.x.sp kStarFin i).length
      ⟨[p.x.fanList.length, p.kStar, twoR, rawFans, edgeNewIdx, fanOff, lightFans, starFans,
        stI, i, srcv, uv, vv, wvv, e1v, e2v, cuv, cvv, cwv, kv, offv, dstv, fidxv],
       (),
       i ≤ p.x.fanList.length ∧ fOffC.length = p.x.η ∧ lFansC.length = p.bufLen ∧ sFansC.length = p.bufLen ∧
       (∀ k : Fin p.x.η, k.val ≠ p.kStar → 0 < p.fanCntL.getD k.val 0 →
         fOffC.getD k.val 0 = p.fanOffInit.getD k.val 0 + (subFanList p.x.fanList p.x.sp k i).length) ∧
       (∀ idx (hidx : idx < stI), ∀ j < 8,
         sFansC.getD (8 * idx + j) 0 =
           (ufan8 (renumSubUFan toLocal p.x.sp kStarFin
             ((subFanList p.x.fanList p.x.sp kStarFin p.x.fanList.length)[idx]'(by
               have := subFanList_length_le_full p.x.fanList p.x.sp kStarFin i
               omega)))).getD j 0) ∧
       (∀ k : Fin p.x.η, k.val ≠ p.kStar → 0 < p.fanCntL.getD k.val 0 →
         ∀ idx (hidx : idx < (subFanList p.x.fanList p.x.sp k i).length), ∀ j < 8,
           lFansC.getD (8 * (p.fanOffInit.getD k.val 0 + idx) + j) 0 =
             (ufan8 (renumSubUFan toLocal p.x.sp k
               ((subFanList p.x.fanList p.x.sp k p.x.fanList.length)[idx]'(by
                 have := subFanList_length_le_full p.x.fanList p.x.sp k i
                 omega)))).getD j 0),
       290 * (p.x.fanList.length - i) + 25,
       [Assn.list rawFans (flatFans p.x.fanList), Assn.list edgeNewIdx p.edgeNewIdxL,
        Assn.list fanOff fOffC, Assn.list lightFans lFansC, Assn.list starFans sFansC]⟩)
    with ⟨srcv, uv, vv, wvv, e1v, e2v, cuv, cvv, cwv, kv, offv, dstv, fidxv,
          fOffC, lFansC, sFansC⟩
  · have hfOffLen := hinv_1; have hlFLen := hinv_2; have hsFLen := hinv_3
    have hinvOff := hinv_4; have hinvStar := hinv_5; have hinvLight := hinv_6
    let fi := p.x.fanList[i]'hhi
    have hfi_def : p.x.fanList[i]'hhi = fi := rfl
    have hfi_mem : fi ∈ p.x.sp.ufans := hfin ▸ List.mem_toFinset.mpr (List.getElem_mem hhi)
    have hfi_uf := hsp.2.2.1.mem_ufan fi hfi_mem
    have he1_lt : fi.edge₁ < p.x.m := Finset.mem_range.mp (hE ▸ hfi_uf.edge₁_mem)
    have he2_lt : fi.edge₂ < p.x.m := Finset.mem_range.mp (hE ▸ hfi_uf.edge₂_mem)
    have hspec := ufan_subIdx_spec hη hμ hcs hsp hfi_mem
    dsimp only at hspec
    rw [← htwoR_def] at hspec
    have hcu1 : 1 ≤ fi.colorCenter := hspec.1
    have hk0_lt : (fi.colorCenter - 1) / twoR < p.x.η := hspec.2.2.1
    let k0 : Fin p.x.η := ⟨(fi.colorCenter - 1) / twoR, hk0_lt⟩
    have hfi_k0 : fi ∈ subUFansRaw p.x.sp k0 := (hspec.2.2.2.1 k0).mpr rfl
    obtain ⟨hcc_blk, hcl1_blk, hcl2_blk⟩ := hspec.2.2.2.2 k0 hfi_k0
    have hcc_b := (mem_colorPairBlock_iff (by omega)).mp hcc_blk
    have hcl1_b := (mem_colorPairBlock_iff (by omega)).mp hcl1_blk
    have hcl2_b := (mem_colorPairBlock_iff (by omega)).mp hcl2_blk
    simp only [Nat.add_sub_cancel] at hcc_b hcl1_b hcl2_b
    have hoff_w : k0.val * twoR < 2 ^ w := by
      have h1 : k0.val * twoR ≤ p.x.η * twoR := Nat.mul_le_mul_right _ (Nat.le_of_lt k0.isLt)
      have h2 := activeColors_le p.x.μ p.x.η
      rw [activeColors_eq_mul_twoR, ← htwoR_def] at h2; omega
    have h8i_w : rawFans + 8 * i + 7 < 2 ^ w := by wr_omega
    -- Flat-array element facts for `fi`
    have hg0 : (flatFans p.x.fanList)[8 * i]'(by rw [flatFans_length]; omega) = fi.center :=
      flatFans_getElem (j := 0) hhi (by omega)
    have hg1 : (flatFans p.x.fanList)[8 * i + 1]'(by rw [flatFans_length]; omega) = fi.leaf₁ :=
      flatFans_getElem (j := 1) hhi (by omega)
    have hg2 : (flatFans p.x.fanList)[8 * i + 2]'(by rw [flatFans_length]; omega) = fi.leaf₂ :=
      flatFans_getElem (j := 2) hhi (by omega)
    have hg3 : (flatFans p.x.fanList)[8 * i + 3]'(by rw [flatFans_length]; omega) = fi.edge₁ :=
      flatFans_getElem (j := 3) hhi (by omega)
    have hg4 : (flatFans p.x.fanList)[8 * i + 4]'(by rw [flatFans_length]; omega) = fi.edge₂ :=
      flatFans_getElem (j := 4) hhi (by omega)
    have hg5 : (flatFans p.x.fanList)[8 * i + 5]'(by rw [flatFans_length]; omega) = fi.colorCenter :=
      flatFans_getElem (j := 5) hhi (by omega)
    have hg6 : (flatFans p.x.fanList)[8 * i + 6]'(by rw [flatFans_length]; omega) = fi.colorLeaf₁ :=
      flatFans_getElem (j := 6) hhi (by omega)
    have hg7 : (flatFans p.x.fanList)[8 * i + 7]'(by rw [flatFans_length]; omega) = fi.colorLeaf₂ :=
      flatFans_getElem (j := 7) hhi (by omega)
    have hne1 : p.edgeNewIdxL[fi.edge₁]'(by wr_omega) = toLocal fi.edge₁ :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hne2 : p.edgeNewIdxL[fi.edge₂]'(by wr_omega) = toLocal fi.edge₂ :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have huf8_k0 := renumSubUFan_ufan8 hη hμ hcs hsp (toLocal := toLocal) hfi_k0
    -- Step through loading and encoding `fi`
    sep_step
    sep_step; rw [hg0] at hu; subst hu
    sep_step; rw [hg1] at hv; subst hv
    sep_step; rw [hg2] at hwv; subst hwv
    sep_step; simp only [hg3] at he1; rw [hne1] at he1; subst he1
    sep_step; simp only [hg4] at he2; rw [hne2] at he2; subst he2
    sep_step; rw [hg5] at hcu; subst hcu
    sep_step; rw [hg6] at hcv; subst hcv
    sep_step; rw [hg7] at hcw; subst hcw
    sep_step; subst hk
    sep_step; subst hoff
    sep_step; subst hcu
    sep_step; subst hcv
    sep_step; subst hcw
    sep_step
    · -- Branch 1: `k0 = kStarFin` (pack into `starFans`)
      have hk0_eq : k0 = kStarFin := Fin.ext hcond
      have hfi_star : fi ∈ subUFansRaw p.x.sp kStarFin := hk0_eq ▸ hfi_k0
      have hstar_succ : (subFanList p.x.fanList p.x.sp kStarFin (i + 1)).length =
          (subFanList p.x.fanList p.x.sp kStarFin i).length + 1 := by
        rw [subFanList_succ p.x.fanList p.x.sp kStarFin hhi]
        simp only [hfi_def, hfi_star, ↓reduceIte, List.length_append, List.length_singleton]
      have hstar_le : (subFanList p.x.fanList p.x.sp kStarFin (i + 1)).length ≤ p.x.fanList.length := by
        have h1 := subFanList_length_mono p.x.fanList p.x.sp kStarFin (show i + 1 ≤ p.x.fanList.length by omega)
        rw [subFanList_length_eq_card hnd hfin kStarFin] at h1
        have h2 : (subUFansRaw p.x.sp kStarFin).card ≤ p.x.fanList.length := by
          rw [← List.toFinset_card_of_nodup hnd, hfin]
          exact Finset.card_le_card fun _ h => (mem_subUFansRaw.mp h).1
        omega
      have hdst_lt : 8 * (subFanList p.x.fanList p.x.sp kStarFin i).length + 7 < p.bufLen := by omega
      have hnot_other : ∀ k : Fin p.x.η, k.val ≠ p.kStar → fi ∉ subUFansRaw p.x.sp k := by
        intro k hne hmem
        have hdiv := (hspec.2.2.2.1 k).mp hmem
        exact hne (by omega)
      sep_step; subst hdst
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      sep_step
      · intro k hne hfc
        rw [subFanList_succ p.x.fanList p.x.sp k hhi]
        simp only [hfi_def, hnot_other k hne, ↓reduceIte]
        exact hinvOff k hne hfc
      · intro idx hidx j hj
        change (listSet8 sFansC (8 * (subFanList p.x.fanList p.x.sp kStarFin i).length)
          fi.center fi.leaf₁ fi.leaf₂ (toLocal fi.edge₁) (toLocal fi.edge₂)
          (fi.colorCenter - k0.val * twoR) (fi.colorLeaf₁ - k0.val * twoR) (fi.colorLeaf₂ - k0.val * twoR)).getD
          (8 * idx + j) 0 = _
        by_cases hcur : idx = (subFanList p.x.fanList p.x.sp kStarFin i).length
        · subst hcur
          rw [listSet8_getD_eq (by omega) hj]
          have hget := subFanList_getElem_of_mem hhi hfi_star
          dsimp only at hget
          rw [hget]
          rw [← hk0_eq, huf8_k0]
        · have hidx_lt : idx < (subFanList p.x.fanList p.x.sp kStarFin i).length := by omega
          rw [listSet8_getD_ne (Or.inl (by omega))]
          exact hinvStar idx hidx_lt j hj
      · intro k hne hfc idx hidx j hj
        rw [subFanList_succ p.x.fanList p.x.sp k hhi] at hidx
        simp only [hfi_def, hnot_other k hne, ↓reduceIte] at hidx
        exact hinvLight k hne hfc idx hidx j hj
    · -- Branch 2: `k0 ≠ kStarFin` (pack into `lightFans` at `fanOff[k0]`)
      have hk0_ne : k0.val ≠ p.kStar := hcond
      have hk0_fc : 0 < p.fanCntL.getD k0.val 0 := by
        rw [hfCntEq k0]; exact Finset.card_pos.mpr ⟨fi, hfi_k0⟩
      have hstar_same : (subFanList p.x.fanList p.x.sp kStarFin (i + 1)).length =
          (subFanList p.x.fanList p.x.sp kStarFin i).length := by
        have hnot_s : fi ∉ subUFansRaw p.x.sp kStarFin := fun hm =>
          hk0_ne ((hspec.2.2.2.1 kStarFin).mp hm)
        rw [subFanList_succ p.x.fanList p.x.sp kStarFin hhi]; simp only [hfi_def, hnot_s, ↓reduceIte]
      have hk0_succ : (subFanList p.x.fanList p.x.sp k0 (i + 1)).length =
          (subFanList p.x.fanList p.x.sp k0 i).length + 1 := by
        rw [subFanList_succ p.x.fanList p.x.sp k0 hhi]
        simp only [hfi_def, hfi_k0, ↓reduceIte, List.length_append, List.length_singleton]
      have hidx0_lt_cnt : (subFanList p.x.fanList p.x.sp k0 i).length < p.fanCntL.getD k0.val 0 := by
        rw [hfCntEq k0, ← subFanList_length_eq_card hnd hfin k0]
        have h2 := subFanList_length_mono p.x.fanList p.x.sp k0 (show i + 1 ≤ p.x.fanList.length by omega)
        omega
      have hk0_light : k0.val ≠ p.kStar ∧ 0 < p.fanCntL.getD k0.val 0 := ⟨hk0_ne, hk0_fc⟩
      have hoff0_val : p.fanOffInit.getD k0.val 0 = lightFanSumPrefix p.fanCntL p.kStar k0.val := by
        rw [hfOffEq k0.val k0.isLt]; simp only [eq_true hk0_light, ↓reduceIte]
      have hfIdx_bound : p.fanOffInit.getD k0.val 0 + (subFanList p.x.fanList p.x.sp k0 i).length <
          p.x.fanList.length := by
        have h1 := lightFanSumPrefix_mono_add p.fanCntL p.kStar k0.isLt hk0_light
        have h2 := lightFanSumPrefix_le_sum p.fanCntL p.kStar p.x.η (by omega)
        omega
      have hdst_lt : 8 * (p.fanOffInit.getD k0.val 0 + (subFanList p.x.fanList p.x.sp k0 i).length) + 7 <
          p.bufLen := by omega
      have hfOff_get : fOffC[k0.val]'(by wr_omega) =
          p.fanOffInit.getD k0.val 0 + (subFanList p.x.fanList p.x.sp k0 i).length := by
        have := hinvOff k0 hk0_ne hk0_fc
        rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
      sep_step
      change fOffC[(fi.colorCenter - 1) / twoR]'(by wr_omega) = _ at hfOff_get
      rw [hfOff_get] at hfIdx; subst hfIdx
      sep_step
      sep_step; subst hdst
      sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
      · intro k hne hfc
        by_cases hkk : k = k0
        · subst k
          rw [getD_set_eq (by wr_omega), hk0_succ]; omega
        · have hne_val : k0.val ≠ k.val := fun h => hkk (Fin.ext h.symm)
          have hnot_k : fi ∉ subUFansRaw p.x.sp k := fun hm =>
            hne_val ((hspec.2.2.2.1 k).mp hm)
          rw [getD_set_ne hne_val, subFanList_succ p.x.fanList p.x.sp k hhi]
          simp only [hfi_def, hnot_k, ↓reduceIte]
          exact hinvOff k hne hfc
      · intro idx hidx j hj
        exact hinvStar idx (by omega) j hj
      · intro k hne hfc idx hidx j hj
        change (listSet8 lFansC
          (8 * (p.fanOffInit.getD k0.val 0 + (subFanList p.x.fanList p.x.sp k0 i).length))
          fi.center fi.leaf₁ fi.leaf₂ (toLocal fi.edge₁) (toLocal fi.edge₂)
          (fi.colorCenter - k0.val * twoR) (fi.colorLeaf₁ - k0.val * twoR) (fi.colorLeaf₂ - k0.val * twoR)).getD
          (8 * (p.fanOffInit.getD k.val 0 + idx) + j) 0 = _
        by_cases hkk : k = k0
        · subst k
          by_cases hcur : idx = (subFanList p.x.fanList p.x.sp k0 i).length
          · subst hcur
            rw [listSet8_getD_eq (by omega) hj]
            have hget := subFanList_getElem_of_mem hhi hfi_k0
            dsimp only at hget
            rw [hget, huf8_k0]
          · have hidx_lt : idx < (subFanList p.x.fanList p.x.sp k0 i).length := by omega
            rw [listSet8_getD_ne (Or.inl (by omega))]
            exact hinvLight k0 hk0_ne hk0_fc idx hidx_lt j hj
        · have hnot_k : fi ∉ subUFansRaw p.x.sp k := fun hm =>
            hkk (Fin.ext ((hspec.2.2.2.1 k).mp hm).symm)
          rw [subFanList_succ p.x.fanList p.x.sp k hhi] at hidx
          simp only [hfi_def, hnot_k, ↓reduceIte] at hidx
          have hidx_lt_cnt : idx < p.fanCntL.getD k.val 0 := by
            rw [hfCntEq k, ← subFanList_length_eq_card hnd hfin k]
            exact lt_of_lt_of_le hidx (subFanList_length_mono p.x.fanList p.x.sp k (by omega))
          have hk_light : k.val ≠ p.kStar ∧ 0 < p.fanCntL.getD k.val 0 := ⟨hne, hfc⟩
          have hoff_k : p.fanOffInit.getD k.val 0 = lightFanSumPrefix p.fanCntL p.kStar k.val := by
            rw [hfOffEq k.val k.isLt]; simp only [eq_true hk_light, ↓reduceIte]
          have hdisj := lightFanSumPrefix_disjoint
            (fun h => hkk (Fin.ext h.symm)) hk0_light hk_light hidx0_lt_cnt hidx_lt_cnt
          have hslot_ne : p.fanOffInit.getD k0.val 0 + (subFanList p.x.fanList p.x.sp k0 i).length ≠
              p.fanOffInit.getD k.val 0 + idx := by rw [hoff0_val, hoff_k]; exact hdisj
          rw [listSet8_getD_ne (by omega)]
          exact hinvLight k hne hfc idx hidx j hj
  · have hfOffLen := hinv_1; have hlFLen := hinv_2; have hsFLen := hinv_3
    have hinvStar := hinv_5; have hinvLight := hinv_6
    have hstar_slice : sFansC.take (8 * (subFanList p.x.fanList p.x.sp kStarFin p.x.fanList.length).length) =
        flatFans (renumSubFanList toLocal p.x.fanList p.x.sp kStarFin) := by
      have hlen_st : (renumSubFanList toLocal p.x.fanList p.x.sp kStarFin).length =
          (subFanList p.x.fanList p.x.sp kStarFin p.x.fanList.length).length := by
        simp [renumSubFanList]
      have hle_buf : 8 * (0 + (renumSubFanList toLocal p.x.fanList p.x.sp kStarFin).length) ≤ sFansC.length := by
        rw [hlen_st, hsFLen, subFanList_length_eq_card hnd hfin kStarFin]
        have h1 : (subUFansRaw p.x.sp kStarFin).card ≤ p.x.fanList.length := by
          rw [← List.toFinset_card_of_nodup hnd, hfin]
          exact Finset.card_le_card fun _ h => (mem_subUFansRaw.mp h).1
        omega
      have h1 := list_slice_eq_flatFans (buf := sFansC) (off := 0)
        (fs := renumSubFanList toLocal p.x.fanList p.x.sp kStarFin) hle_buf (by
          intro idx hidx j hj
          have hidx' : idx < (subFanList p.x.fanList p.x.sp kStarFin p.x.fanList.length).length := by
            simpa [renumSubFanList] using hidx
          have hget : (renumSubFanList toLocal p.x.fanList p.x.sp kStarFin)[idx]'hidx =
              renumSubUFan toLocal p.x.sp kStarFin
                ((subFanList p.x.fanList p.x.sp kStarFin p.x.fanList.length)[idx]'hidx') := by
            simp [renumSubFanList]
          rw [hget, Nat.zero_add]
          exact hinvStar idx hidx' j hj)
      simpa [hlen_st] using h1
    have hlight_slices : ∀ k : Fin p.x.η, k.val ≠ p.kStar → 0 < p.fanCntL.getD k.val 0 →
        (lFansC.drop (8 * p.fanOffInit.getD k.val 0)).take (8 * p.fanCntL.getD k.val 0) =
          flatFans (renumSubFanList toLocal p.x.fanList p.x.sp k) := by
      intro k hne hfc
      have hlen_k : (renumSubFanList toLocal p.x.fanList p.x.sp k).length = p.fanCntL.getD k.val 0 := by
        simp only [renumSubFanList, List.length_map, subFanList_length_eq_card hnd hfin k, hfCntEq k]
      have hk_light : k.val ≠ p.kStar ∧ 0 < p.fanCntL.getD k.val 0 := ⟨hne, hfc⟩
      have hoff_k : p.fanOffInit.getD k.val 0 = lightFanSumPrefix p.fanCntL p.kStar k.val := by
        rw [hfOffEq k.val k.isLt]; simp only [eq_true hk_light, ↓reduceIte]
      have hle_buf : 8 * (p.fanOffInit.getD k.val 0 + (renumSubFanList toLocal p.x.fanList p.x.sp k).length) ≤
          lFansC.length := by
        have h1 := lightFanSumPrefix_mono_add p.fanCntL p.kStar k.isLt hk_light
        have h2 := lightFanSumPrefix_le_sum p.fanCntL p.kStar p.x.η (by omega)
        omega
      have h1 := list_slice_eq_flatFans (buf := lFansC) (off := p.fanOffInit.getD k.val 0)
        (fs := renumSubFanList toLocal p.x.fanList p.x.sp k) hle_buf (by
          intro idx hidx j hj
          have hidx' : idx < (subFanList p.x.fanList p.x.sp k p.x.fanList.length).length := by
            simpa [renumSubFanList] using hidx
          have hget : (renumSubFanList toLocal p.x.fanList p.x.sp k)[idx]'hidx =
              renumSubUFan toLocal p.x.sp k
                ((subFanList p.x.fanList p.x.sp k p.x.fanList.length)[idx]'hidx') := by
            simp [renumSubFanList]
          rw [hget]
          exact hinvLight k hne hfc idx hidx' j hj)
      rwa [hlen_k] at h1
    sep_run
    exact ⟨hkStar, hfOffLen, hlFLen, hsFLen, rfl, hstar_slice, hlight_slices⟩
  · simp [subFanList_zero]

end

end VizingDet.Prog
