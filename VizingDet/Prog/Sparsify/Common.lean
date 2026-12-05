module

public import VizingDet.Amplify.Sparsify
public import VizingDet.Prog.Specs
public import VizingDet.Sec8.Bundle
import Mathlib.Tactic.Ring

/-!
# Shared definitions, block arithmetic, and scan helpers for the `Sparsify-Types` program

Provides the shared vocabulary and small utility procedures used across the Word-RAM implementation
of Algorithm 4 (`Sparsify-Types`, Section 5):

* `sparsifyScratchSize m := 7 * m + 16`: linear scratch-memory budget (returned completely zeroed).
* `DictTag2Empty`, `DictPreservesNonTag2`, and `SubColUFan3Compat`: clean dictionary tag-`2`
  discipline and configuration compatibility between `SubColoringDS` and `UFan3DS`.
* Block-arithmetic characterizations (`pairBlockOfColor`, `isSocial_iff_pairBlock_eq`,
  `mem_socialUFansAt_iff_pairBlock`, `mem_ufansOfBlockPair_iff_minmax`,
  `isUFan_iff_of_isDamagedUFan`) connecting the RAM's integer division tests to `IsSocial`,
  `socialUFansAt`, `ufansOfBlockPair`, and `IsUFan`.
* Scan/filter lemmas relating duplicate-free active-ID lists `l` (`l.toFinset = ufan3IdSet m idMap`)
  to `Finset` filters and counts over `U`.
* Small verified Word-RAM helpers: `subColCopyArrays` (`MeetsPriv`), `spCountSocialOfIds`
  (`MeetsPriv`), `spRemoveDamaged` (`OMeets`), and `spFilterSocial` (`OMeets`).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Scratch budget, tag-2 discipline, and configuration compatibility -/

/-- Scratch memory size required by the `Sparsify-Types` program: `7 * m + 16` zeroed words
(strictly `O(m)` with no `O(n)`, `O(μ)`, or `O(η²)` terms). -/
def sparsifyScratchSize (m : ℕ) : ℕ := 7 * m + 16

/-- Every key outside tag `2` (`k1 % 4 ≠ 2`) is unchanged between `ds` and `ds'`. -/
def DictPreservesNonTag2 (ds ds' : DictState) : Prop :=
  ∀ k : ℕ × ℕ, k.1 % 4 ≠ 2 → ds' k = ds k

/-- Compatibility between a `SubColoringDS` configuration and a `UFan3DS` configuration on the
same subgraph, palette, and shared dictionary. -/
structure SubColUFan3Compat (cCfg : SubColCfg) (uCfg : UFan3Cfg) : Prop where
  n_eq : uCfg.n = cCfg.n
  m_eq : uCfg.m = cCfg.m
  μ_eq : uCfg.μ = cCfg.μ
  dictH_eq : uCfg.dictH = cCfg.dictH
  dictK_eq : uCfg.dictK = cCfg.dictK

theorem SubColUFan3Compat.of_cfgMatch {cCfg : SubColCfg} {uCfg : UFan3Cfg}
    (h : CfgMatch cCfg uCfg) : SubColUFan3Compat cCfg uCfg :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem DictTag2Empty.of_preservesNon01 {ds ds' : DictState}
    (hpres : ∀ k : ℕ × ℕ, k.1 % 4 ≠ 0 → k.1 % 4 ≠ 1 → ds' k = ds k)
    (h : DictTag2Empty ds) : DictTag2Empty ds' :=
  fun k hk => (hpres k (by omega) (by omega)).trans (h k hk)

theorem DictPreservesNonTag2.refl (ds : DictState) : DictPreservesNonTag2 ds ds :=
  fun _ _ => rfl

theorem DictPreservesNonTag2.trans {ds₁ ds₂ ds₃ : DictState}
    (h₁ : DictPreservesNonTag2 ds₁ ds₂) (h₂ : DictPreservesNonTag2 ds₂ ds₃) :
    DictPreservesNonTag2 ds₁ ds₃ :=
  fun k hk => (h₂ k hk).trans (h₁ k hk)

theorem DictPreservesNonTag2.update_tag2 (ds : DictState) {k1 k2 : ℕ} (hk : k1 % 4 = 2)
    (v : Option ℕ) : DictPreservesNonTag2 ds (Function.update ds (k1, k2) v) := by
  intro p hp
  have hne : p ≠ (k1, k2) := fun heq => hp (by rw [heq]; exact hk)
  exact Function.update_of_ne hne v ds

theorem DictPreservesNonTag2.toNonPhi {ds ds' : DictState} (h : DictPreservesNonTag2 ds ds') :
    ∀ k : ℕ × ℕ, k.1 % 4 ≠ 2 → ds' k = ds k := h

theorem subColoringDS_of_preservesNonTag2 {w cH : ℕ} {cfg : SubColCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds ds' : DictState} (hpres : DictPreservesNonTag2 ds ds') :
    subColoringDS w cH cfg G χ ds ≤ subColoringDS w cH cfg G χ ds' * Assn.gc := by
  rw [subColoringDS_eq]
  refine Assn.iSup_le_iff'.mpr fun uL => Assn.iSup_le_iff'.mpr fun vL =>
    Assn.iSup_le_iff'.mpr fun phiL => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨hG, hS, hW⟩ => ?_
  have hS' : SubColStateInv cfg G χ phiL ds' :=
    { hS with
      phiDict := fun u c => by
        have hk : (keyPhi u c).1 % 4 ≠ 2 := by simp [keyPhi]
        rw [hpres (keyPhi u c) hk]
        exact hS.phiDict u c
      dictOpen := (hpres (3, 0) (by decide)).trans hS.dictOpen
      dictCap := (hpres (3, 1) (by decide)).trans hS.dictCap
      dictColorsFit := hS.dictColorsFit.of_eq_colors (hpres keyDictColors (by decide))
      dictKeysFit := hS.dictKeysFit.of_eq_keys (hpres keyDictKeys (by decide)) }
  simpa only [mul_assoc] using subColoringDS_intro (w := w) (cH := cH) hG hS' hW

theorem ufan3DS_of_preservesNonTag2 {w uH : ℕ} {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds ds' : DictState}
    (hpres : DictPreservesNonTag2 ds ds') :
    ufan3DS w uH uCfg G U idMap ds ≤ ufan3DS w uH uCfg G U idMap ds' * Assn.gc := by
  rw [ufan3DS_eq]
  refine Assn.iSup_le_iff'.mpr fun freshId => Assn.iSup_le_iff'.mpr fun freeTop =>
    Assn.iSup_le_iff'.mpr fun recL => Assn.iSup_le_iff'.mpr fun freeL =>
    Assn.iSup_le_iff'.mpr fun ownerL => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨hI, hW⟩ => ?_
  have hI' : UFan3Inv uCfg G U idMap ds' freshId freeTop recL freeL ownerL :=
    { hI with
      psiDict := fun x c => by
        have hk : (keyPsi x c).1 % 4 ≠ 2 := by simp [keyPsi]
        rw [hpres (keyPsi x c) hk]
        exact hI.psiDict x c
      dictOpen := (hpres (3, 0) (by decide)).trans hI.dictOpen
      dictCap := (hpres (3, 1) (by decide)).trans hI.dictCap
      dictColorsFit := hI.dictColorsFit.of_eq_colors (hpres keyDictColors (by decide))
      dictKeysFit := hI.dictKeysFit.of_eq_keys (hpres keyDictKeys (by decide)) }
  simpa only [mul_assoc] using ufan3DS_intro (w := w) (uH := uH) hI' hW

/-! ### Block-arithmetic characterizations for RAM procedures -/

/-- Pair-block index `k ∈ [1, η]` of a color `c ∈ [1, q]` for block size `r = blockSize μ η`:
`((c - 1) / r) / 2 + 1`. -/
def pairBlockOfColor (r c : ℕ) : ℕ :=
  ((c - 1) / r) / 2 + 1

theorem pairBlockOfColor_eq_colorBlockIdx (μ η c : ℕ) :
    pairBlockOfColor (blockSize μ η) c = (colorBlockIdx μ η c + 1) / 2 := by
  unfold pairBlockOfColor colorBlockIdx
  omega

theorem mem_colorPairBlock_iff_pairBlock {μ η k c : ℕ}
    (hr : 0 < blockSize μ η) (hk : 1 ≤ k) (hc : 1 ≤ c) :
    c ∈ colorPairBlock μ η k ↔ pairBlockOfColor (blockSize μ η) c = k := by
  rw [mem_colorPairBlock_iff hr hk hc, pairBlockOfColor_eq_colorBlockIdx]
  have hpos : 1 ≤ colorBlockIdx μ η c := Nat.succ_pos _
  set i := colorBlockIdx μ η c
  omega

theorem pairBlockOfColor_mem_Icc {μ η c : ℕ} (hr : 0 < blockSize μ η)
    (hc : c ∈ Finset.Icc 1 (activeColors μ η)) :
    pairBlockOfColor (blockSize μ η) c ∈ Finset.Icc 1 η := by
  have hi := Finset.mem_Icc.mp (colorBlockIdx_mem_of_mem_activeColors hr hc)
  rw [pairBlockOfColor_eq_colorBlockIdx, Finset.mem_Icc]
  omega

theorem isSocial_iff_pairBlock_eq {G : EdgeGraph ℕ ℕ} {μ η : ℕ}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ) {χ : ℕ → Option ℕ} {f : UFan3 ℕ ℕ}
    (hf : IsUFan G μ χ f)
    (hact : f.type ∈ colorTypes (Finset.Icc 1 (activeColors μ η)) (Finset.Icc 1 (activeColors μ η))) :
    IsSocial μ η f ↔
      pairBlockOfColor (blockSize μ η) f.colorCenter =
      pairBlockOfColor (blockSize μ η) f.colorLeaf₁ := by
  have hr : 0 < blockSize μ η := blockSize_pos hη hμ
  have hsub : f.type ⊆ Finset.Icc 1 (activeColors μ η) := hf.type_mem_colorTypes_self_iff.mp hact
  have hc1 : f.colorCenter ∈ Finset.Icc 1 (activeColors μ η) := hsub (by simp [UFan3.type])
  have hc2 : f.colorLeaf₁ ∈ Finset.Icc 1 (activeColors μ η) := hsub (by simp [UFan3.type])
  have hk1 := pairBlockOfColor_mem_Icc hr hc1
  have hk2 := pairBlockOfColor_mem_Icc hr hc2
  rw [isSocial_iff_exists_colorPairBlock hf]
  constructor
  · rintro ⟨k, hk, ht⟩
    have hsubk : f.type ⊆ colorPairBlock μ η k := hf.type_mem_colorTypes_self_iff.mp ht
    have h1 := (mem_colorPairBlock_iff_pairBlock hr (Finset.mem_Icc.mp hk).1
      (Finset.mem_Icc.mp hc1).1).mp (hsubk (by simp [UFan3.type]))
    have h2 := (mem_colorPairBlock_iff_pairBlock hr (Finset.mem_Icc.mp hk).1
      (Finset.mem_Icc.mp hc2).1).mp (hsubk (by simp [UFan3.type]))
    exact h1.trans h2.symm
  · intro heq
    refine ⟨pairBlockOfColor (blockSize μ η) f.colorCenter, hk1,
      hf.type_mem_colorTypes_self_iff.mpr ?_⟩
    intro c hc
    rw [hf.type_eq, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact (mem_colorPairBlock_iff_pairBlock hr (Finset.mem_Icc.mp hk1).1
        (Finset.mem_Icc.mp hc1).1).mpr rfl
    · exact (mem_colorPairBlock_iff_pairBlock hr (Finset.mem_Icc.mp hk1).1
        (Finset.mem_Icc.mp hc2).1).mpr heq.symm

theorem mem_socialUFansAt_iff_pairBlock {G : EdgeGraph ℕ ℕ} {μ η k : ℕ}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ) (hk : k ∈ Finset.Icc 1 η)
    {χ : ℕ → Option ℕ} {U : Finset (UFan3 ℕ ℕ)}
    (hU : IsSeparableUFans G μ χ U) (hact : TypesInActive μ η U) {f : UFan3 ℕ ℕ} (hfU : f ∈ U) :
    f ∈ socialUFansAt μ η k U ↔
      pairBlockOfColor (blockSize μ η) f.colorCenter = k ∧
      pairBlockOfColor (blockSize μ η) f.colorLeaf₁ = k := by
  have hr : 0 < blockSize μ η := blockSize_pos hη hμ
  have hf := hU.mem_ufan f hfU
  have hsub : f.type ⊆ Finset.Icc 1 (activeColors μ η) := hf.type_mem_colorTypes_self_iff.mp (hact f hfU)
  have hc1_mem : f.colorCenter ∈ Finset.Icc 1 (activeColors μ η) := hsub (by simp [UFan3.type])
  have hc2_mem : f.colorLeaf₁ ∈ Finset.Icc 1 (activeColors μ η) := hsub (by simp [UFan3.type])
  have hc1 := Finset.mem_Icc.mp hc1_mem
  have hc2 := Finset.mem_Icc.mp hc2_mem
  rw [mem_socialUFansAt_iff_colorPairBlock hU, and_iff_right hfU, hf.type_mem_colorTypes_self_iff]
  constructor
  · intro hsubk
    exact ⟨(mem_colorPairBlock_iff_pairBlock hr (Finset.mem_Icc.mp hk).1 hc1.1).mp
        (hsubk (by simp [UFan3.type])),
      (mem_colorPairBlock_iff_pairBlock hr (Finset.mem_Icc.mp hk).1 hc2.1).mp
        (hsubk (by simp [UFan3.type]))⟩
  · rintro ⟨h1, h2⟩ c hc
    rw [hf.type_eq, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact (mem_colorPairBlock_iff_pairBlock hr (Finset.mem_Icc.mp hk).1 hc1.1).mpr h1
    · exact (mem_colorPairBlock_iff_pairBlock hr (Finset.mem_Icc.mp hk).1 hc2.1).mpr h2

theorem mem_ufansOfBlockPair_iff_minmax {G : EdgeGraph ℕ ℕ} {μ η i i' : ℕ}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ) (hi : 1 ≤ i) (hi' : 1 ≤ i') (hii' : i < i')
    {χ : ℕ → Option ℕ} {U : Finset (UFan3 ℕ ℕ)}
    (hU : IsSeparableUFans G μ χ U) {f : UFan3 ℕ ℕ} (hfU : f ∈ U) :
    f ∈ ufansOfBlockPair μ η i i' U ↔
      min (colorBlockIdx μ η f.colorCenter) (colorBlockIdx μ η f.colorLeaf₁) = i ∧
      max (colorBlockIdx μ η f.colorCenter) (colorBlockIdx μ η f.colorLeaf₁) = i' := by
  have hr : 0 < blockSize μ η := blockSize_pos hη hμ
  have hf := hU.mem_ufan f hfU
  have hc1 : 1 ≤ f.colorCenter := (EdgeGraph.mem_miss.mp hf.colorCenter_miss).1.1
  have hc2 : 1 ≤ f.colorLeaf₁ := (EdgeGraph.mem_miss.mp hf.colorLeaf₁_miss).1.1
  rw [ufansOfBlockPair, Finset.mem_filter, and_iff_right hfU, hf.type_mem_colorTypes_iff,
    mem_colorBlock_iff_idx_eq hr hi hc1, mem_colorBlock_iff_idx_eq hr hi' hc2,
    mem_colorBlock_iff_idx_eq hr hi' hc1, mem_colorBlock_iff_idx_eq hr hi hc2]
  omega

theorem isUFan_iff_of_isDamagedUFan {G : EdgeGraph ℕ ℕ} {μ : ℕ} {χ : ℕ → Option ℕ}
    {f : UFan3 ℕ ℕ} (hd : IsDamagedUFan G μ χ f) :
    IsUFan G μ χ f ↔ f.colorCenter ≠ f.colorLeaf₁ ∧ f.colorLeaf₁ = f.colorLeaf₂ :=
  ⟨fun h => ⟨h.colorCenter_ne_leaf₁, h.colorLeaf₁_eq_leaf₂⟩,
   fun ⟨h1, h2⟩ => ⟨hd, h1, h2⟩⟩

theorem n_ge_three_of_ufan_nonempty {G : EdgeGraph ℕ ℕ} {n m μ : ℕ} {U : Finset (UFan3 ℕ ℕ)}
    (hE : G.edges = Finset.range m) (hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < n)
    (hS : IsStructurallySeparable3 G μ U) (hpos : 0 < U.card) :
    3 ≤ n ∧ 2 ≤ m := by
  obtain ⟨f, hfU⟩ := Finset.card_pos.mp hpos
  have hv := hS.mem_valid f hfU
  have hu : f.center < n := hends f.edge₁ hv.edge₁_mem f.center (hv.ends_edge₁ ▸ Sym2.mem_mk_left _ _)
  have hv1 : f.leaf₁ < n := hends f.edge₁ hv.edge₁_mem f.leaf₁ (hv.ends_edge₁ ▸ Sym2.mem_mk_right _ _)
  have hw1 : f.leaf₂ < n := hends f.edge₂ hv.edge₂_mem f.leaf₂ (hv.ends_edge₂ ▸ Sym2.mem_mk_right _ _)
  have h1 := hv.center_ne_leaf₁
  have h2 := hv.center_ne_leaf₂
  have h3 := hv.leaf₁_ne_leaf₂
  have h2U := hS.two_mul_card_le_edges
  rw [hE, Finset.card_range] at h2U
  omega

/-! ### Active-ID list scan lemmas -/

/-- Exact length of a duplicate-free list `l` enumerating `ufan3IdSet m idMap`. -/
theorem ids_length_eq_card {m : ℕ} {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)}
    {l : List ℕ} (hcard : (ufan3IdSet m idMap).card = U.card)
    (hnd : l.Nodup) (hfin : l.toFinset = ufan3IdSet m idMap) :
    l.length = U.card := by
  rw [← hcard, ← hfin, List.toFinset_card_of_nodup hnd]

/-- Every element of a list `l` with `l.toFinset = ufan3IdSet m idMap` is a live slot `< m`. -/
theorem ids_mem_spec {m : ℕ} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {l : List ℕ}
    (hfin : l.toFinset = ufan3IdSet m idMap) {id : ℕ} (hid : id ∈ l) :
    id < m ∧ ∃ f, idMap id = some f := by
  have hmem : id ∈ ufan3IdSet m idMap := hfin ▸ List.mem_toFinset.mpr hid
  exact mem_ufan3IdSet.mp hmem

/-- Bijection between a prefix-scanned count over `l` (enumerating `ufan3IdSet m idMap`) and
`(U.filter P).card`. -/
theorem count_ids_eq_card_filter {m : ℕ} {U : Finset (UFan3 ℕ ℕ)}
    {idMap : ℕ → Option (UFan3 ℕ ℕ)} {l : List ℕ}
    (hnd : l.Nodup) (hfin : l.toFinset = ufan3IdSet m idMap)
    (hmemU : ∀ id f, idMap id = some f → f ∈ U)
    (hUid : ∀ f ∈ U, ∃ id < m, idMap id = some f)
    (hinj : ∀ id₁ id₂ f, idMap id₁ = some f → idMap id₂ = some f → id₁ = id₂)
    (P : UFan3 ℕ ℕ → Bool) :
    (l.countP fun id => match idMap id with | some f => P f | none => false) =
      (U.filter fun f => P f = true).card := by
  have h1 : (l.countP fun id => match idMap id with | some f => P f | none => false) =
      ((ufan3IdSet m idMap).filter fun id =>
        (match idMap id with | some f => P f | none => false) = true).card := by
    rw [← hfin, List.countP_eq_length_filter]
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext id
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter]
  rw [h1]
  refine Finset.card_bij
    (fun id hid => (mem_ufan3IdSet.mp (Finset.mem_filter.mp hid).1).2.choose) ?_ ?_ ?_
  · intro id hid
    have hmem := (Finset.mem_filter.mp hid).1
    have hP := (Finset.mem_filter.mp hid).2
    have hspec := (mem_ufan3IdSet.mp hmem).2.choose_spec
    rw [hspec] at hP
    exact Finset.mem_filter.mpr ⟨hmemU id _ hspec, hP⟩
  · intro id₁ hid₁ id₂ hid₂ heq
    have h1 := (mem_ufan3IdSet.mp (Finset.mem_filter.mp hid₁).1).2.choose_spec
    have h2 := (mem_ufan3IdSet.mp (Finset.mem_filter.mp hid₂).1).2.choose_spec
    exact hinj id₁ id₂ _ h1 (heq ▸ h2)
  · intro f hf
    obtain ⟨hfU, hPf⟩ := Finset.mem_filter.mp hf
    obtain ⟨id, hid_lt, hslot⟩ := hUid f hfU
    have hid_set : id ∈ ufan3IdSet m idMap := mem_ufan3IdSet.mpr ⟨hid_lt, f, hslot⟩
    refine ⟨id, Finset.mem_filter.mpr ⟨hid_set, by rw [hslot]; exact hPf⟩, ?_⟩
    have hspec := (mem_ufan3IdSet.mp hid_set).2.choose_spec
    exact Option.some.inj (hspec.symm.trans hslot)

/-- Prefix count step lemma for `List.countP`. -/
theorem countP_take_succ {α : Type*} (p : α → Bool) {l : List α} {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).countP p = (l.take i).countP p + if p (l[i]'hi) then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.countP_append,
    List.countP_cons, List.countP_nil]
  split_ifs <;> omega

/-- Partial-deletion state after scanning the first `t` entries of `ids` and deleting every `id`
matching `delP`. -/
def delPrefixMap (idMap₀ : ℕ → Option (UFan3 ℕ ℕ)) (delP : UFan3 ℕ ℕ → Bool)
    (ids : List ℕ) (t : ℕ) : ℕ → Option (UFan3 ℕ ℕ) :=
  fun id =>
    if id ∈ ids.take t then
      match idMap₀ id with
      | some f => if delP f then none else some f
      | none => none
    else idMap₀ id

/-- Partial-deletion collection after scanning the first `t` entries of `ids`. -/
def delPrefixSet (U₀ : Finset (UFan3 ℕ ℕ)) (idMap₀ : ℕ → Option (UFan3 ℕ ℕ))
    (delP : UFan3 ℕ ℕ → Bool) (ids : List ℕ) (t : ℕ) : Finset (UFan3 ℕ ℕ) :=
  U₀.filter fun f =>
    ¬ (∃ id ∈ ids.take t, idMap₀ id = some f ∧ delP f = true)

theorem delPrefixMap_zero (idMap₀ : ℕ → Option (UFan3 ℕ ℕ)) (delP : UFan3 ℕ ℕ → Bool)
    (ids : List ℕ) : delPrefixMap idMap₀ delP ids 0 = idMap₀ := by
  funext id; simp [delPrefixMap]

theorem delPrefixSet_zero (U₀ : Finset (UFan3 ℕ ℕ)) (idMap₀ : ℕ → Option (UFan3 ℕ ℕ))
    (delP : UFan3 ℕ ℕ → Bool) (ids : List ℕ) : delPrefixSet U₀ idMap₀ delP ids 0 = U₀ := by
  ext f; simp [delPrefixSet]

theorem delPrefixMap_at_ge {idMap₀ : ℕ → Option (UFan3 ℕ ℕ)} {delP : UFan3 ℕ ℕ → Bool}
    {ids : List ℕ} (hnd : ids.Nodup) {t : ℕ} (ht : t < ids.length) :
    delPrefixMap idMap₀ delP ids t (ids[t]'ht) = idMap₀ (ids[t]'ht) := by
  have hnot : ids[t]'ht ∉ ids.take t := by
    intro hmem
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
    rw [List.length_take] at hj
    rw [List.getElem_take] at heq
    have hjt : (⟨j, by omega⟩ : Fin ids.length) = ⟨t, ht⟩ :=
      List.nodup_iff_injective_getElem.mp hnd heq
    cases hjt; omega
  simp [delPrefixMap, hnot]

theorem delPrefixMap_step_keep {idMap₀ : ℕ → Option (UFan3 ℕ ℕ)} {delP : UFan3 ℕ ℕ → Bool}
    {ids : List ℕ} {t : ℕ} (ht : t < ids.length) {f0 : UFan3 ℕ ℕ}
    (hslot : idMap₀ (ids[t]'ht) = some f0) (hkeep : delP f0 = false) :
    delPrefixMap idMap₀ delP ids (t + 1) = delPrefixMap idMap₀ delP ids t := by
  funext id
  simp only [delPrefixMap, List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
    List.mem_append, List.mem_singleton]
  by_cases h1 : id ∈ ids.take t
  · simp [h1]
  · by_cases h2 : id = ids[t]'ht
    · subst h2; simp [h1, hslot, hkeep]
    · simp [h1, h2]

theorem delPrefixSet_step_keep {U₀ : Finset (UFan3 ℕ ℕ)} {idMap₀ : ℕ → Option (UFan3 ℕ ℕ)}
    {delP : UFan3 ℕ ℕ → Bool} {ids : List ℕ} {t : ℕ} (ht : t < ids.length) {f0 : UFan3 ℕ ℕ}
    (hslot : idMap₀ (ids[t]'ht) = some f0) (hkeep : delP f0 = false) :
    delPrefixSet U₀ idMap₀ delP ids (t + 1) = delPrefixSet U₀ idMap₀ delP ids t := by
  ext f
  simp only [delPrefixSet, Finset.mem_filter, List.take_add_one, List.getElem?_eq_getElem ht,
    Option.toList_some, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨hfU, hno⟩
    exact ⟨hfU, fun ⟨id, h1, h2, h3⟩ => hno ⟨id, Or.inl h1, h2, h3⟩⟩
  · rintro ⟨hfU, hno⟩
    refine ⟨hfU, ?_⟩
    rintro ⟨id, h1 | rfl, h2, h3⟩
    · exact hno ⟨id, h1, h2, h3⟩
    · rw [hslot, Option.some.injEq] at h2; subst h2; simp [hkeep] at h3

theorem delPrefixMap_step_del {idMap₀ : ℕ → Option (UFan3 ℕ ℕ)} {delP : UFan3 ℕ ℕ → Bool}
    {ids : List ℕ} {t : ℕ} (ht : t < ids.length) {f0 : UFan3 ℕ ℕ}
    (hslot : idMap₀ (ids[t]'ht) = some f0) (hdel : delP f0 = true) :
    Function.update (delPrefixMap idMap₀ delP ids t) (ids[t]'ht) none =
      delPrefixMap idMap₀ delP ids (t + 1) := by
  funext id
  simp only [delPrefixMap, List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
    List.mem_append, List.mem_singleton]
  by_cases h2 : id = ids[t]'ht
  · subst h2; simp [hslot, hdel]
  · rw [Function.update_of_ne h2]
    unfold delPrefixMap; simp [h2]

theorem delPrefixSet_step_del {U₀ : Finset (UFan3 ℕ ℕ)} {idMap₀ : ℕ → Option (UFan3 ℕ ℕ)}
    {delP : UFan3 ℕ ℕ → Bool} {ids : List ℕ} {t : ℕ} (ht : t < ids.length) {f0 : UFan3 ℕ ℕ}
    (hslot : idMap₀ (ids[t]'ht) = some f0) (hdel : delP f0 = true) :
    (delPrefixSet U₀ idMap₀ delP ids t).erase f0 = delPrefixSet U₀ idMap₀ delP ids (t + 1) := by
  ext f
  simp only [Finset.mem_erase, delPrefixSet, Finset.mem_filter, List.take_add_one,
    List.getElem?_eq_getElem ht, Option.toList_some, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨hne, hfU, hno⟩
    refine ⟨hfU, ?_⟩
    rintro ⟨id, h1 | rfl, h2, h3⟩
    · exact hno ⟨id, h1, h2, h3⟩
    · rw [hslot, Option.some.injEq] at h2; exact hne h2.symm
  · rintro ⟨hfU, hno⟩
    refine ⟨?_, hfU, fun ⟨id, h1, h2, h3⟩ => hno ⟨id, Or.inl h1, h2, h3⟩⟩
    rintro rfl
    exact hno ⟨ids[t]'ht, Or.inr rfl, hslot, hdel⟩

theorem delPrefixSet_full {m : ℕ} {U₀ : Finset (UFan3 ℕ ℕ)} {idMap₀ : ℕ → Option (UFan3 ℕ ℕ)}
    {delP : UFan3 ℕ ℕ → Bool} {ids : List ℕ}
    (hfin : ids.toFinset = ufan3IdSet m idMap₀)
    (hUid : ∀ f ∈ U₀, ∃ id < m, idMap₀ id = some f) :
    delPrefixSet U₀ idMap₀ delP ids ids.length = U₀.filter fun f => delP f = false := by
  ext f
  simp only [delPrefixSet, Finset.mem_filter, List.take_length]
  constructor
  · rintro ⟨hfU, hno⟩
    refine ⟨hfU, ?_⟩
    cases hP : delP f with
    | false => rfl
    | true =>
      obtain ⟨id, hid_lt, hslot⟩ := hUid f hfU
      have hid_mem : id ∈ ids := List.mem_toFinset.mp (hfin ▸ mem_ufan3IdSet.mpr ⟨hid_lt, f, hslot⟩)
      exact absurd ⟨id, hid_mem, hslot, hP⟩ hno
  · rintro ⟨hfU, hkeep⟩
    refine ⟨hfU, ?_⟩
    rintro ⟨_, _, _, hdel⟩
    rw [hkeep] at hdel; cases hdel

/-! ### Helper procedure 1: `subColCopyArrays` -/

/-- Copy `uArr`, `vArr`, and `phiArr` (each of length `m`) out of `SubColoringDS` into caller
buffers `uDst`, `vDst`, `phiDst` in `O(m + 1)` time (`MeetsPriv`). -/
wram_def subColCopyArrays (cH, uDst, vDst, phiDst) {
  m := mem[cH + 1]
  uArr := mem[cH + 3]
  vArr := mem[cH + 4]
  phiArr := mem[cH + 5]
  for j in 0 .. m {
    mem[uDst + j] := mem[uArr + j]
    mem[vDst + j] := mem[vArr + j]
    mem[phiDst + j] := mem[phiArr + j]
  }
  return 0
}

/-- Specification of `subColCopyArrays`: fills `uDst`, `vDst`, `phiDst` with lists matching `G`
and `χ` while keeping `subColoringDS` intact. -/
def subColCopyArraysSpec (w : ℕ) :
    Spec (SubColCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState) where
  pre := fun (cfg, G, χ, ds) args =>
    ⨆ (cH : ℕ) (uDst : ℕ) (vDst : ℕ) (phiDst : ℕ),
      ⌜args = [cH, uDst, vDst, phiDst]⌝ *
      subColoringDS w cH cfg G χ ds *
      Assn.free uDst cfg.m * Assn.free vDst cfg.m * Assn.free phiDst cfg.m
  post := fun (cfg, G, χ, ds) args r =>
    ⨆ (cH : ℕ) (uDst : ℕ) (vDst : ℕ) (phiDst : ℕ)
      (uOut : List ℕ) (vOut : List ℕ) (phiOut : List ℕ),
      ⌜args = [cH, uDst, vDst, phiDst] ∧ r = 0 ∧
        uOut.length = cfg.m ∧ vOut.length = cfg.m ∧ phiOut.length = cfg.m ∧
        (∀ e < cfg.m,
          uOut.getD e 0 < cfg.n ∧ vOut.getD e 0 < cfg.n ∧
          G.ends e = s(uOut.getD e 0, vOut.getD e 0) ∧
          phiOut.getD e 0 = (χ e).getD 0)⌝ *
      subColoringDS w cH cfg G χ ds *
      Assn.list uDst uOut * Assn.list vDst vOut * Assn.list phiDst phiOut

theorem subColCopyArrays_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 6 < 2 ^ w)
    (hp : p.procs[f]? = some subColCopyArrays) :
    MeetsPriv w p f ((subColCopyArraysSpec w).withCost fun x _ => 50 * x.1.m + 60) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, χ, ds⟩
  rw [Assn.free, Assn.free, Assn.free]
  sep_words
  sep_apply subColoringDS_eq w cH cfg G χ ds
  have hG := h; have hS := h_1; have hW := h_2
  have hul : uL.length = cfg.m := hG.uL_len
  have hvl : vL.length = cfg.m := hG.vL_len
  have hpl : phiL.length = cfg.m := hS.phiL_len
  sep_step; dsimp [SubColCfg.header] at hm; subst hm
  sep_step; dsimp [SubColCfg.header] at huArr; subst huArr
  sep_step; dsimp [SubColCfg.header] at hvArr; subst hvArr
  sep_step; dsimp [SubColCfg.header] at hphiArr; subst hphiArr
  sep_apply (show Assn.list uDst (List.replicate cfg.m 0) =
      Assn.list uDst (copyPrefix uL 0) by rw [copyPrefix_zero, hul])
  sep_apply (show Assn.list vDst (List.replicate cfg.m 0) =
      Assn.list vDst (copyPrefix vL 0) by rw [copyPrefix_zero, hvl])
  sep_apply (show Assn.list phiDst (List.replicate cfg.m 0) =
      Assn.list phiDst (copyPrefix phiL 0) by rw [copyPrefix_zero, hpl])
  sep_for fun j =>
    ⟨[cH, uDst, vDst, phiDst, cfg.m, cfg.uArr, cfg.vArr, cfg.phiArr, j], (),
     j ≤ cfg.m, 35 * (cfg.m - j) + 10,
     [Assn.list cH cfg.header, Assn.list cfg.uArr uL, Assn.list cfg.vArr vL,
      Assn.list cfg.phiArr phiL,
      Assn.list uDst (copyPrefix uL j),
      Assn.list vDst (copyPrefix vL j),
      Assn.list phiDst (copyPrefix phiL j)]⟩
  · have hlu : (copyPrefix uL j).length = cfg.m := by rw [length_copyPrefix (by wr_omega), hul]
    have hlv : (copyPrefix vL j).length = cfg.m := by rw [length_copyPrefix (by wr_omega), hvl]
    have hlp : (copyPrefix phiL j).length = cfg.m := by rw [length_copyPrefix (by wr_omega), hpl]
    sep_run
    · exact set_copyPrefix (by wr_omega : j < uL.length)
    · exact set_copyPrefix (by wr_omega : j < vL.length)
    · exact set_copyPrefix (by wr_omega : j < phiL.length)
  · sep_apply (show Assn.list uDst (copyPrefix uL cfg.m) = Assn.list uDst uL by
      rw [← hul, copyPrefix_full])
    sep_apply (show Assn.list vDst (copyPrefix vL cfg.m) = Assn.list vDst vL by
      rw [← hvl, copyPrefix_full])
    sep_apply (show Assn.list phiDst (copyPrefix phiL cfg.m) = Assn.list phiDst phiL by
      rw [← hpl, copyPrefix_full])
    sep_apply subColoringDS_intro hG hS hW
    sep_run
    intro e he
    obtain ⟨hu, hv, hend⟩ := hG.ends_eq e he
    exact ⟨hu, hv, hend, hS.phiL_eq e he⟩

/-! ### Helper procedure 2: `spCountSocialOfIds` -/

/-- Given a duplicate-free list `ids[0 .. sz - 1]` of all live u-fan IDs, return `|Û|` (the
number of social u-fans in `U`) in `O(|U| + 1)` time (`MeetsPriv`). -/
wram_def spCountSocialOfIds (fReadRec : ℕ) (uH, r, ids, sz, recBuf) {
  cnt := 0
  for t in 0 .. sz {
    id := mem[ids + t]
    lv := fReadRec(uH, id, recBuf)
    cu := mem[recBuf + 6]
    cv := mem[recBuf + 7]
    ku := ((cu - 1) / r) / 2 + 1
    kv := ((cv - 1) / r) / 2 + 1
    if ku == kv {
      cnt := cnt + 1
    }
  }
  return cnt
}

/-- Specification of `spCountSocialOfIds`: returns `(socialUFans uCfg.μ η U).card`. -/
def spCountSocialOfIdsSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × DictState × ℕ × List ℕ × List ℕ) where
  pre := fun (uCfg, G, χ, U, idMap, ds, η, idsL, recL) args =>
    ⨆ (uH : ℕ) (ids : ℕ) (recBuf : ℕ),
      ⌜args = [uH, blockSize uCfg.μ η, ids, U.card, recBuf] ∧
        1 ≤ η ∧ 2 * η ≤ uCfg.μ ∧
        IsSeparableUFans G uCfg.μ χ U ∧ TypesInActive uCfg.μ η U ∧
        idsL.Nodup ∧ idsL.toFinset = ufan3IdSet uCfg.m idMap ∧ recL.length = 9⌝ *
      ufan3DS w uH uCfg G U idMap ds * Assn.list ids idsL * Assn.list recBuf recL
  post := fun (uCfg, G, _, U, idMap, ds, η, idsL, _) args cnt =>
    ⨆ (uH : ℕ) (ids : ℕ) (recBuf : ℕ) (recOut : List ℕ),
      ⌜args = [uH, blockSize uCfg.μ η, ids, U.card, recBuf] ∧
        cnt = (socialUFans uCfg.μ η U).card ∧ recOut.length = 9⌝ *
      ufan3DS w uH uCfg G U idMap ds * Assn.list ids idsL * Assn.list recBuf recOut

theorem spCountSocialOfIds_meetsPriv {w : ℕ} {p : Program} {f fReadRec : ℕ} (hw : 15 < 2 ^ w)
    (hp : p.procs[f]? = some (spCountSocialOfIds fReadRec))
    (hRead : MeetsPriv w p fReadRec ((u3ReadRecSpec w).withCost fun _ _ => 135)) :
    MeetsPriv w p f ((spCountSocialOfIdsSpec w).withCost fun x _ => 220 * x.2.2.2.1.card + 40) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hR := hRead isPriv
  sep_enter ⟨uCfg, G, χ, U, idMap, ds, η, idsL, recL⟩ with hη hμ hU hact hnd hfin hrec
  sep_words
  have hlen : idsL.length = U.card := ids_length_eq_card hwords_9 hnd hfin
  have hr_pos : 0 < blockSize uCfg.μ η := blockSize_pos hη hμ
  have hμ_w : uCfg.μ + 1 < 2 ^ w := hwords_2.μ_lt
  have hr_w : blockSize uCfg.μ η < 2 ^ w := by
    have : blockSize uCfg.μ η ≤ uCfg.μ := Nat.div_le_self _ _
    wr_omega
  let P : UFan3 ℕ ℕ → Bool := fun f =>
    decide (pairBlockOfColor (blockSize uCfg.μ η) f.colorCenter =
      pairBlockOfColor (blockSize uCfg.μ η) f.colorLeaf₁)
  let pId : ℕ → Bool := fun id => match idMap id with | some f => P f | none => false
  sep_step
  sep_for
    (fun t (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) =>
      let (idv, lvv, cuv, cvv, kuv, kvv, rL) := s
      ⟨[uH, blockSize uCfg.μ η, ids, U.card, recBuf, (idsL.take t).countP pId,
        t, idv, lvv, cuv, cvv, kuv, kvv], (),
       t ≤ U.card ∧ rL.length = 9,
       200 * (U.card - t) + 10,
       [ufan3DS w uH uCfg G U idMap ds, Assn.list ids idsL, Assn.list recBuf rL]⟩)
    with ⟨idv, lvv, cuv, cvv, kuv, kvv, rL⟩
  · have ht_lt : t < idsL.length := by wr_omega
    obtain ⟨hid_lt, f0, hslot⟩ := ids_mem_spec hfin (List.getElem_mem ht_lt)
    have hfU : f0 ∈ U := hwords_10 (idsL[t]'ht_lt) f0 hslot
    have hvf := hwords_1.mem_valid f0 hfU
    have hcu1 : 1 ≤ f0.colorCenter := hvf.colorCenter_pos
    have hcu2 : f0.colorCenter ≤ uCfg.μ := hvf.colorCenter_le
    have hcv1 : 1 ≤ f0.colorLeaf₁ := hvf.colorLeaf₁_pos
    have hcv2 : f0.colorLeaf₁ ≤ uCfg.μ := hvf.colorLeaf₁_le
    have hku_lt : ((f0.colorCenter - 1) / blockSize uCfg.μ η) / 2 + 1 < 2 ^ w := by
      have h1 : (f0.colorCenter - 1) / blockSize uCfg.μ η ≤ f0.colorCenter - 1 := Nat.div_le_self _ _
      have h2 : ((f0.colorCenter - 1) / blockSize uCfg.μ η) / 2 ≤
          (f0.colorCenter - 1) / blockSize uCfg.μ η := Nat.div_le_self _ _
      wr_omega
    have hkv_lt : ((f0.colorLeaf₁ - 1) / blockSize uCfg.μ η) / 2 + 1 < 2 ^ w := by
      have h1 : (f0.colorLeaf₁ - 1) / blockSize uCfg.μ η ≤ f0.colorLeaf₁ - 1 := Nat.div_le_self _ _
      have h2 : ((f0.colorLeaf₁ - 1) / blockSize uCfg.μ η) / 2 ≤
          (f0.colorLeaf₁ - 1) / blockSize uCfg.μ η := Nat.div_le_self _ _
      wr_omega
    have hstep_cnt := countP_take_succ pId ht_lt
    have hp_val : pId (idsL[t]'ht_lt) = P f0 := by simp [pId, hslot]
    sep_step
    sep_step from (uCfg, G, U, idMap, ds, rL)
    sep_step; simp [hslot, ufan3Record] at hcu; subst hcu
    sep_step; simp [hslot, ufan3Record] at hcv; subst hcv
    sep_step; sep_step
    have hcnt_lt : (idsL.take t).countP pId + 1 < 2 ^ w := by
      have hle : (idsL.take t).countP pId ≤ (idsL.take t).length := List.countP_le_length
      have h2 : (idsL.take t).length ≤ U.card := by simp [hlen]
      have h3 : 2 * U.card ≤ uCfg.m := by
        have := hwords_1.two_mul_card_le_edges; rw [hwords, Finset.card_range] at this; exact this
      have h4 := hwords_2.rec_lt
      wr_omega
    sep_step
    · have hPtrue : P f0 = true := by
        rw [hku, hkv] at hcond
        simp only [P, pairBlockOfColor]
        exact decide_eq_true hcond
      rw [hstep_cnt, hp_val, hPtrue] at *
      sep_run
    · have hPfalse : P f0 = false := by
        rw [hku, hkv] at hcond
        simp only [P, pairBlockOfColor]
        exact decide_eq_false hcond
      rw [hstep_cnt, hp_val, hPfalse] at *
      sep_run
  · have hfull : (idsL.take U.card).countP pId = (socialUFans uCfg.μ η U).card := by
      rw [← hlen, List.take_length,
        count_ids_eq_card_filter hnd hfin hwords_10 hwords_11 hwords_12 P]
      congr 1
      ext f
      simp only [socialUFans, Finset.mem_filter, P, decide_eq_true_eq]
      constructor
      · rintro ⟨hfU, heq⟩
        exact ⟨hfU, (isSocial_iff_pairBlock_eq hη hμ (hU.mem_ufan f hfU) (hact f hfU)).mpr heq⟩
      · rintro ⟨hfU, hsoc⟩
        exact ⟨hfU, (isSocial_iff_pairBlock_eq hη hμ (hU.mem_ufan f hfU) (hact f hfU)).mp hsoc⟩
    sep_run

/-! ### Helper procedure 3: `spRemoveDamaged` -/

/-- Given a duplicate-free list `ids[0 .. sz - 1]` of all live u-fan IDs under `IsSeparable G μ χ U`,
delete every damaged u-fan (`cu == cv ∨ cv ≠ cw`) from `UFan3DS` in `O(|U| + 1)` oracle time. -/
wram_def spRemoveDamaged (fReadRec fDeleteById : ℕ) (uH, ids, sz, recBuf) {
  for t in 0 .. sz {
    id := mem[ids + t]
    lv := fReadRec(uH, id, recBuf)
    cu := mem[recBuf + 6]
    cv := mem[recBuf + 7]
    cw := mem[recBuf + 8]
    if cu == cv {
      r := fDeleteById(uH, id)
    } else {
      if cv == cw {
        skip
      } else {
        r := fDeleteById(uH, id)
      }
    }
  }
  return 0
}

/-- Specification of `spRemoveDamaged`: updates `U` to `U.filter (IsUFan G uCfg.μ χ)`, preserving
all non-tag-`1` dictionary keys. -/
def spRemoveDamagedSpec (w : ℕ) :
    OSpec DictState (UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × List ℕ × List ℕ) where
  pre := fun (uCfg, G, χ, U, idMap, idsL, recL) args ds =>
    ⨆ (uH : ℕ) (ids : ℕ) (recBuf : ℕ),
      ⌜args = [uH, ids, U.card, recBuf] ∧
        IsSeparable G uCfg.μ χ U ∧
        idsL.Nodup ∧ idsL.toFinset = ufan3IdSet uCfg.m idMap ∧ recL.length = 9⌝ *
      ufan3DS w uH uCfg G U idMap ds * Assn.list ids idsL * Assn.list recBuf recL
  post := fun (uCfg, G, χ, U, _, idsL, _) args ds r ds' =>
    ⨆ (uH : ℕ) (ids : ℕ) (recBuf : ℕ) (idMap' : ℕ → Option (UFan3 ℕ ℕ)) (recOut : List ℕ),
      ⌜args = [uH, ids, U.card, recBuf] ∧ r = 0 ∧
        DictPreservesNonPsi ds ds' ∧ recOut.length = 9⌝ *
      ufan3DS w uH uCfg G (U.filter fun f => IsUFan G uCfg.μ χ f) idMap' ds' *
      Assn.list ids idsL * Assn.list recBuf recOut

theorem spRemoveDamaged_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadRec fDeleteById : ℕ} (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (spRemoveDamaged fReadRec fDeleteById))
    (isPriv : ℕ → Bool)
    (hRead : OMeets (rdictOracle w dp isPriv) w p fReadRec
      (((u3ReadRecSpec w).withCost fun _ _ => 135).toOSpec DictState))
    (hDel : OMeets (rdictOracle w dp isPriv) w p fDeleteById
      ((u3DeleteByIdSpec w).withCost fun _ _ => 420)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((spRemoveDamagedSpec w).withCost fun x _ => 630 * x.2.2.2.1.card + 40) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨uCfg, G, χ, U, idMap, idsL, recL⟩ with hSep hnd hfin hrec
  sep_words
  have hlen : idsL.length = U.card := ids_length_eq_card hwords_9 hnd hfin
  let delP : UFan3 ℕ ℕ → Bool := fun f => decide (f.colorCenter = f.colorLeaf₁ ∨ f.colorLeaf₁ ≠ f.colorLeaf₂)
  have hInitMap : idMap = delPrefixMap idMap delP idsL 0 := (delPrefixMap_zero idMap delP idsL).symm
  have hInitSet : U = delPrefixSet U idMap delP idsL 0 := (delPrefixSet_zero U idMap delP idsL).symm
  sep_apply (show ufan3DS w uH uCfg G U idMap ds =
      ufan3DS w uH uCfg G (delPrefixSet U idMap delP idsL 0) (delPrefixMap idMap delP idsL 0) ds by
    rw [← hInitSet, ← hInitMap])
  sep_for
    (fun t (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × DictState) =>
      let (idv, lvv, cuv, cvv, cwv, rv, rL, dsCur) := s
      ⟨[uH, ids, U.card, recBuf, t, idv, lvv, cuv, cvv, cwv, rv], dsCur,
       t ≤ U.card ∧ rL.length = 9 ∧ DictPreservesNonPsi ds dsCur,
       610 * (U.card - t) + 10,
       [ufan3DS w uH uCfg G (delPrefixSet U idMap delP idsL t) (delPrefixMap idMap delP idsL t) dsCur,
        Assn.list ids idsL, Assn.list recBuf rL]⟩)
    with ⟨idv, lvv, cuv, cvv, cwv, rv, rL, dsCur⟩
  · have ht_lt : t < idsL.length := by wr_omega
    obtain ⟨hid_lt, f0, hslot0⟩ := ids_mem_spec hfin (List.getElem_mem ht_lt)
    have hslotCur : delPrefixMap idMap delP idsL t (idsL[t]'ht_lt) = some f0 := by
      rw [delPrefixMap_at_ge hnd ht_lt, hslot0]
    sep_step
    sep_step from (uCfg, G, delPrefixSet U idMap delP idsL t, delPrefixMap idMap delP idsL t, dsCur, rL)
    sep_step; simp [hslotCur, ufan3Record] at hcu; subst hcu
    sep_step; simp [hslotCur, ufan3Record] at hcv; subst hcv
    sep_step; simp [hslotCur, ufan3Record] at hcw; subst hcw
    sep_step
    · -- `cu == cv`: damaged → delete
      have hdel : delP f0 = true := by simp [delP, hcond]
      sep_step from (uCfg, G, delPrefixSet U idMap delP idsL t, delPrefixMap idMap delP idsL t, f0)
      · rw [delPrefixSet_step_del ht_lt hslot0 hdel]
      · rw [delPrefixMap_step_del ht_lt hslot0 hdel]
      · exact hinv_2.trans h_1
    · sep_step
      · -- `cv == cw` and `cu ≠ cv`: undamaged → keep
        have hkeep : delP f0 = false := by simp [delP]; exact ⟨hcond, hcond_1⟩
        rw [← delPrefixSet_step_keep ht_lt hslot0 hkeep, ← delPrefixMap_step_keep ht_lt hslot0 hkeep]
        sep_run
      · -- `cv ≠ cw`: damaged → delete
        have hdel : delP f0 = true := by simp [delP, hcond_1]
        sep_step from (uCfg, G, delPrefixSet U idMap delP idsL t, delPrefixMap idMap delP idsL t, f0)
        · rw [delPrefixSet_step_del ht_lt hslot0 hdel]
        · rw [delPrefixMap_step_del ht_lt hslot0 hdel]
        · exact hinv_2.trans h_1
  · have hfull : delPrefixSet U idMap delP idsL U.card = U.filter fun f => IsUFan G uCfg.μ χ f := by
      rw [← hlen, delPrefixSet_full hfin hwords_11]
      ext f
      simp only [Finset.mem_filter, delP, decide_eq_false_iff_not, not_or, not_not]
      constructor
      · rintro ⟨hfU, hne, heq⟩
        exact ⟨hfU, (isUFan_iff_of_isDamagedUFan (hSep.mem_damaged f hfU)).mpr ⟨hne, heq⟩⟩
      · rintro ⟨hfU, huf⟩
        exact ⟨hfU, (isUFan_iff_of_isDamagedUFan (hSep.mem_damaged f hfU)).mp huf⟩
    rw [hfull]
    sep_run
  · exact DictPreservesNonPsi.refl ds

/-! ### Helper procedure 4: `spFilterSocial` -/

/-- Delete all non-social u-fans from `UFan3DS` (Algorithm 4, line 9: `U ← Û`), using `ids` (`m`
words) and `recBuf` (`9` words) of zeroed scratch and returning both completely zeroed, in
`O(m + 1)` oracle time. -/
wram_def spFilterSocial (fCopyIds fReadRec fDeleteById fZero : ℕ) (uH, r, ids, recBuf) {
  sz := fCopyIds(uH, ids)
  for t in 0 .. sz {
    id := mem[ids + t]
    lv := fReadRec(uH, id, recBuf)
    cu := mem[recBuf + 6]
    cv := mem[recBuf + 7]
    ku := ((cu - 1) / r) / 2 + 1
    kv := ((cv - 1) / r) / 2 + 1
    if ku == kv {
      skip
    } else {
      rv := fDeleteById(uH, id)
    }
  }
  z := fZero(ids, sz)
  z := fZero(recBuf, 9)
  return 0
}

/-- Specification of `spFilterSocial`: leaves `socialUFans uCfg.μ η U` in `UFan3DS` and returns
the `m + 9` scratch cells zeroed. -/
def spFilterSocialSpec (w : ℕ) :
    OSpec DictState (UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × ℕ) where
  pre := fun (uCfg, G, χ, U, idMap, η) args ds =>
    ⨆ (uH : ℕ) (ids : ℕ) (recBuf : ℕ),
      ⌜args = [uH, blockSize uCfg.μ η, ids, recBuf] ∧
        1 ≤ η ∧ 2 * η ≤ uCfg.μ ∧
        IsSeparableUFans G uCfg.μ χ U ∧ TypesInActive uCfg.μ η U⌝ *
      ufan3DS w uH uCfg G U idMap ds * Assn.free ids uCfg.m * Assn.free recBuf 9
  post := fun (uCfg, G, _, U, _, η) args ds r ds' =>
    ⨆ (uH : ℕ) (ids : ℕ) (recBuf : ℕ) (idMap' : ℕ → Option (UFan3 ℕ ℕ)),
      ⌜args = [uH, blockSize uCfg.μ η, ids, recBuf] ∧ r = 0 ∧
        DictPreservesNonPsi ds ds'⌝ *
      ufan3DS w uH uCfg G (socialUFans uCfg.μ η U) idMap' ds' *
      Assn.free ids uCfg.m * Assn.free recBuf 9

theorem spFilterSocial_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyIds fReadRec fDeleteById fZero : ℕ} (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (spFilterSocial fCopyIds fReadRec fDeleteById fZero))
    (isPriv : ℕ → Bool)
    (hCopy : OMeets (rdictOracle w dp isPriv) w p fCopyIds
      (((u3CopyActiveIdsSpec w).withCost fun x _ => 30 * x.2.2.1.card + 55).toOSpec DictState))
    (hRead : OMeets (rdictOracle w dp isPriv) w p fReadRec
      (((u3ReadRecSpec w).withCost fun _ _ => 135).toOSpec DictState))
    (hDel : OMeets (rdictOracle w dp isPriv) w p fDeleteById
      ((u3DeleteByIdSpec w).withCost fun _ _ => 420))
    (hZero : OMeets (rdictOracle w dp isPriv) w p fZero
      ((arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((spFilterSocialSpec w).withCost fun x _ => 700 * x.2.2.2.1.card + 350) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨uCfg, G, χ, U, idMap, η⟩ with hη hμ hU hact
  sep_words
  have hU_le_m : U.card ≤ uCfg.m := by
    have := hwords_1.two_mul_card_le_edges; rw [hwords, Finset.card_range] at this; omega
  have hr_pos : 0 < blockSize uCfg.μ η := blockSize_pos hη hμ
  have hμ_w : uCfg.μ + 1 < 2 ^ w := hwords_2.μ_lt
  have hr_w : blockSize uCfg.μ η < 2 ^ w := by
    have : blockSize uCfg.μ η ≤ uCfg.μ := Nat.div_le_self _ _
    wr_omega
  sep_apply (show Assn.free ids uCfg.m =
      Assn.list ids (List.replicate U.card 0) * Assn.free (ids + U.card) (uCfg.m - U.card) by
    have hsplit : uCfg.m = U.card + (uCfg.m - U.card) := by omega
    conv_lhs => rw [hsplit, Assn.free_add])
  sep_apply (show Assn.free recBuf 9 = Assn.list recBuf (List.replicate 9 0) by rfl)
  sep_step from (uCfg, G, U, idMap, ds, List.replicate U.card 0) with hnd hfin
  have hlen : l.length = U.card := ids_length_eq_card hwords_9 hnd hfin
  let delP : UFan3 ℕ ℕ → Bool := fun f =>
    decide (pairBlockOfColor (blockSize uCfg.μ η) f.colorCenter ≠
      pairBlockOfColor (blockSize uCfg.μ η) f.colorLeaf₁)
  sep_apply (show ufan3DS w uH uCfg G U idMap ds =
      ufan3DS w uH uCfg G (delPrefixSet U idMap delP l 0) (delPrefixMap idMap delP l 0) ds by
    rw [delPrefixSet_zero, delPrefixMap_zero])
  sep_for
    (fun t (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × DictState) =>
      let (idv, lvv, cuv, cvv, kuv, kvv, rvv, rL, dsCur) := s
      ⟨[uH, blockSize uCfg.μ η, ids, recBuf, U.card, t, idv, lvv, cuv, cvv, kuv, kvv, rvv, 0],
       dsCur,
       t ≤ U.card ∧ rL.length = 9 ∧ DictPreservesNonPsi ds dsCur,
       620 * (U.card - t) + 250 + 18 * U.card,
       [ufan3DS w uH uCfg G (delPrefixSet U idMap delP l t) (delPrefixMap idMap delP l t) dsCur,
        Assn.list ids l, Assn.free (ids + U.card) (uCfg.m - U.card), Assn.list recBuf rL]⟩)
    with ⟨idv, lvv, cuv, cvv, kuv, kvv, rvv, rL, dsCur⟩
  · have ht_lt : t < l.length := by wr_omega
    obtain ⟨hid_lt, f0, hslot0⟩ := ids_mem_spec hfin (List.getElem_mem ht_lt)
    have hslotCur : delPrefixMap idMap delP l t (l[t]'ht_lt) = some f0 := by
      rw [delPrefixMap_at_ge hnd ht_lt, hslot0]
    have hfU : f0 ∈ U := hwords_10 (l[t]'ht_lt) f0 hslot0
    have hvf := hwords_1.mem_valid f0 hfU
    have hcu1 : 1 ≤ f0.colorCenter := hvf.colorCenter_pos
    have hcu2 : f0.colorCenter ≤ uCfg.μ := hvf.colorCenter_le
    have hcv1 : 1 ≤ f0.colorLeaf₁ := hvf.colorLeaf₁_pos
    have hcv2 : f0.colorLeaf₁ ≤ uCfg.μ := hvf.colorLeaf₁_le
    have hku_lt : ((f0.colorCenter - 1) / blockSize uCfg.μ η) / 2 + 1 < 2 ^ w := by
      have h1 : (f0.colorCenter - 1) / blockSize uCfg.μ η ≤ f0.colorCenter - 1 := Nat.div_le_self _ _
      have h2 : ((f0.colorCenter - 1) / blockSize uCfg.μ η) / 2 ≤
          (f0.colorCenter - 1) / blockSize uCfg.μ η := Nat.div_le_self _ _
      wr_omega
    have hkv_lt : ((f0.colorLeaf₁ - 1) / blockSize uCfg.μ η) / 2 + 1 < 2 ^ w := by
      have h1 : (f0.colorLeaf₁ - 1) / blockSize uCfg.μ η ≤ f0.colorLeaf₁ - 1 := Nat.div_le_self _ _
      have h2 : ((f0.colorLeaf₁ - 1) / blockSize uCfg.μ η) / 2 ≤
          (f0.colorLeaf₁ - 1) / blockSize uCfg.μ η := Nat.div_le_self _ _
      wr_omega
    sep_step
    sep_step from (uCfg, G, delPrefixSet U idMap delP l t, delPrefixMap idMap delP l t, dsCur, rL)
    sep_step; simp [hslotCur, ufan3Record] at hcu; subst hcu
    sep_step; simp [hslotCur, ufan3Record] at hcv; subst hcv
    sep_step; sep_step; sep_step
    · rw [hku, hkv] at hcond
      have hkeep : delP f0 = false := by
        simp only [delP, pairBlockOfColor]; exact decide_eq_false (not_not.mpr hcond)
      rw [← delPrefixSet_step_keep ht_lt hslot0 hkeep, ← delPrefixMap_step_keep ht_lt hslot0 hkeep]
      sep_run
    · rw [hku, hkv] at hcond
      have hdel : delP f0 = true := by
        simp only [delP, pairBlockOfColor]; exact decide_eq_true hcond
      sep_step from (uCfg, G, delPrefixSet U idMap delP l t, delPrefixMap idMap delP l t, f0)
      · rw [delPrefixSet_step_del ht_lt hslot0 hdel]
      · rw [delPrefixMap_step_del ht_lt hslot0 hdel]
      · exact hinv_2.trans h_1
  · sep_step from l
    sep_step from rL
    sep_apply (show Assn.free ids l.length * Assn.free (ids + U.card) (uCfg.m - U.card) =
        Assn.free ids uCfg.m by
      rw [hlen]
      have h1 : Assn.free ids (U.card + (uCfg.m - U.card)) =
          Assn.free ids U.card * Assn.free (ids + U.card) (uCfg.m - U.card) :=
        Assn.free_add ids U.card (uCfg.m - U.card)
      rw [← h1, show U.card + (uCfg.m - U.card) = uCfg.m by omega])
    rw [hinv_1]
    have hfull : delPrefixSet U idMap delP l U.card = socialUFans uCfg.μ η U := by
      rw [← hlen, delPrefixSet_full hfin hwords_11]
      ext f
      simp only [socialUFans, Finset.mem_filter, delP, decide_eq_false_iff_not, not_not]
      constructor
      · rintro ⟨hfU, heq⟩
        exact ⟨hfU, (isSocial_iff_pairBlock_eq hη hμ (hU.mem_ufan f hfU) (hact f hfU)).mpr heq⟩
      · rintro ⟨hfU, hsoc⟩
        exact ⟨hfU, (isSocial_iff_pairBlock_eq hη hμ (hU.mem_ufan f hfU) (hact f hfU)).mp hsoc⟩
    rw [hfull]
    sep_run

end VizingDet.Prog
