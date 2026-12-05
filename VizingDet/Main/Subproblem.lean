module

public import Mathlib.Data.Finset.Sort
public import VizingDet.Coloring.Activate
public import VizingDet.Main.Specs

/-!
# Subproblems of `Extend-Coloring`, color renumbering, and Claim 7.1 (Section 7)

This file formalizes the subproblem construction of `Extend-Coloring` (Section 7.1,
`extend.tex`, lines 31–40) and **Claim 7.1** (`claim:feasible sp`, Section 7.2, `extend.tex`,
lines 63–71) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2):

* **Order-preserving color renumbering** (see `README.md`, "Where the proof departs from the
  paper"): `encodeColor C` maps a finite set
  of colors `C` bijectively and strictly monotonically onto `Finset.Icc 1 C.card`, with inverse
  `decodeColor C`; `UFan3.mapColors` applies a color map to the three assigned colors of a u-fan.
* **Subproblem construction**: from the output `sp` of `Sparsify-Types(G, μ, χ, U, η)`, for each
  `k : Fin η`:
  - `subUFansRaw sp k` (`Ũ_k`): u-fans in `sp.ufans` with type in `𝒞_k × 𝒞_k`;
  - `subEdges G sp k` (`E_k`): colored edges with color in `𝒞_k` together with the uncolored edges
    of `Ũ_k`;
  - `subGraph G sp k hE` (`G_k = G.restrict E_k hE`);
  - `subColoring sp k` (`χ̃_k`, renumbered to `1, …, |𝒞_k|` via `encodeColor (sp.colorSets k)`);
  - `subUFans sp k` (`Ũ_k`, renumbered to `1, …, |𝒞_k|`);
  - `combineColorings G sp χ_sub` (`χ*`, mapping each `χ*_k` back to `𝒞_k` via `decodeColor` and
    keeping `sp.coloring` on `E_{η + 1} = E(G) \ ⋃_k E_k`).
* **Claim 7.1 (`claim_7_1`)**: each subproblem `(G_k, |𝒞_k|, χ̃_k, Ũ_k, η)` is a valid instance
  (`IsPartialColoring` and `IsSeparableUFans`), the subgraphs `G_k` are pairwise edge-disjoint,
  `∑_k |E_k| ≤ |E(G)|`, and `∑_k |Ũ_k| = |sp.ufans|`.
* **Combining subproblem extensions (`combineColorings_extends`)**: if each `χ_sub k` extends
  `subColoring sp k` to `S_k ⊆ G_k.uncolored (subColoring sp k)`, then
  `combineColorings G sp χ_sub` extends `χ` to the disjoint union `S = ⋃_k S_k ⊆ G.uncolored χ`
  with `|S| = ∑_k |S_k|`.
-/

@[expose] public section

namespace VizingDet

open Vizing

/-! ### Order-preserving color renumbering between `C` and `Finset.Icc 1 C.card` -/

/-- Order-preserving bijection from a finite color set `C : Finset ℕ` onto `1, …, C.card`
(see `README.md`, "Where the proof departs from the paper"), returning `0` outside `C`. -/
def encodeColor (C : Finset ℕ) (c : ℕ) : ℕ :=
  if h : c ∈ C then ((C.orderIsoOfFin rfl).symm ⟨c, h⟩).1 + 1 else 0

/-- Inverse of `encodeColor C`: order-preserving bijection from `1, …, C.card` onto `C`, returning
`0` outside `1, …, C.card`. -/
def decodeColor (C : Finset ℕ) (d : ℕ) : ℕ :=
  if h : 1 ≤ d ∧ d ≤ C.card then (C.orderIsoOfFin rfl ⟨d - 1, by omega⟩).1 else 0

theorem encodeColor_bounds {C : Finset ℕ} {c : ℕ} (hc : c ∈ C) :
    1 ≤ encodeColor C c ∧ encodeColor C c ≤ C.card := by
  simp only [encodeColor, hc, ↓reduceDIte]
  have hlt := ((C.orderIsoOfFin rfl).symm ⟨c, hc⟩).2
  omega

theorem encodeColor_mem_Icc {C : Finset ℕ} {c : ℕ} (hc : c ∈ C) :
    encodeColor C c ∈ Finset.Icc 1 C.card :=
  Finset.mem_Icc.mpr (encodeColor_bounds hc)

theorem decodeColor_mem {C : Finset ℕ} {d : ℕ} (hd : 1 ≤ d ∧ d ≤ C.card) :
    decodeColor C d ∈ C := by
  simp only [decodeColor, hd, and_self, ↓reduceDIte]
  exact (C.orderIsoOfFin rfl ⟨d - 1, by omega⟩).2

theorem decodeColor_encodeColor {C : Finset ℕ} {c : ℕ} (hc : c ∈ C) :
    decodeColor C (encodeColor C c) = c := by
  have hb := encodeColor_bounds hc
  rw [decodeColor, dite_eq_left_of_eq_true (eq_true hb)]
  have hfin : (⟨encodeColor C c - 1, by omega⟩ : Fin C.card) =
      (C.orderIsoOfFin rfl).symm ⟨c, hc⟩ := by
    apply Fin.ext
    simp only [encodeColor, hc, ↓reduceDIte]
    omega
  rw [hfin]
  simp

theorem encodeColor_decodeColor {C : Finset ℕ} {d : ℕ} (hd : 1 ≤ d ∧ d ≤ C.card) :
    encodeColor C (decodeColor C d) = d := by
  have hmem := decodeColor_mem hd
  rw [encodeColor, dite_eq_left_of_eq_true (eq_true hmem)]
  have hsub : (⟨decodeColor C d, hmem⟩ : C) = C.orderIsoOfFin rfl ⟨d - 1, by omega⟩ := by
    apply Subtype.ext
    simp only [decodeColor, hd, and_self, ↓reduceDIte]
  rw [hsub, OrderIso.symm_apply_apply]
  dsimp only
  omega

theorem encodeColor_injOn {C : Finset ℕ} {c₁ c₂ : ℕ} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (heq : encodeColor C c₁ = encodeColor C c₂) : c₁ = c₂ := by
  have := congrArg (decodeColor C) heq
  rwa [decodeColor_encodeColor hc₁, decodeColor_encodeColor hc₂] at this

theorem decodeColor_injOn {C : Finset ℕ} {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁ ∧ d₁ ≤ C.card) (hd₂ : 1 ≤ d₂ ∧ d₂ ≤ C.card)
    (heq : decodeColor C d₁ = decodeColor C d₂) : d₁ = d₂ := by
  have := congrArg (encodeColor C) heq
  rwa [encodeColor_decodeColor hd₁, encodeColor_decodeColor hd₂] at this

theorem encodeColor_strictMono {C : Finset ℕ} {c₁ c₂ : ℕ} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hlt : c₁ < c₂) : encodeColor C c₁ < encodeColor C c₂ := by
  simp only [encodeColor, hc₁, hc₂, ↓reduceDIte]
  have hsub : (⟨c₁, hc₁⟩ : C) < ⟨c₂, hc₂⟩ := hlt
  have hiso := (C.orderIsoOfFin rfl).symm.strictMono hsub
  exact Nat.add_lt_add_right hiso 1

theorem decodeColor_strictMono {C : Finset ℕ} {d₁ d₂ : ℕ}
    (h1 : 1 ≤ d₁) (hlt : d₁ < d₂) (h2 : d₂ ≤ C.card) :
    decodeColor C d₁ < decodeColor C d₂ := by
  have hd₁ : 1 ≤ d₁ ∧ d₁ ≤ C.card := ⟨h1, by omega⟩
  have hd₂ : 1 ≤ d₂ ∧ d₂ ≤ C.card := ⟨by omega, h2⟩
  simp only [decodeColor, hd₁, hd₂, and_self, ↓reduceDIte]
  have hfin : (⟨d₁ - 1, by omega⟩ : Fin C.card) < ⟨d₂ - 1, by omega⟩ := by
    change d₁ - 1 < d₂ - 1
    omega
  exact (C.orderIsoOfFin rfl).strictMono hfin

/-! ### Renumbering the colors of a `UFan3` -/

namespace UFan3

/-- Apply a color map `g : ℕ → ℕ` to the three colors assigned by a u-fan `f`, leaving its
vertices and edges unchanged. -/
def mapColors {V E : Type*} (g : ℕ → ℕ) (f : UFan3 V E) : UFan3 V E where
  center := f.center
  leaf₁ := f.leaf₁
  leaf₂ := f.leaf₂
  edge₁ := f.edge₁
  edge₂ := f.edge₂
  colorCenter := g f.colorCenter
  colorLeaf₁ := g f.colorLeaf₁
  colorLeaf₂ := g f.colorLeaf₂

@[simp]
theorem mapColors_center {V E : Type*} (g : ℕ → ℕ) (f : UFan3 V E) :
    (f.mapColors g).center = f.center := rfl

@[simp]
theorem mapColors_leaf₁ {V E : Type*} (g : ℕ → ℕ) (f : UFan3 V E) :
    (f.mapColors g).leaf₁ = f.leaf₁ := rfl

@[simp]
theorem mapColors_leaf₂ {V E : Type*} (g : ℕ → ℕ) (f : UFan3 V E) :
    (f.mapColors g).leaf₂ = f.leaf₂ := rfl

@[simp]
theorem mapColors_edge₁ {V E : Type*} (g : ℕ → ℕ) (f : UFan3 V E) :
    (f.mapColors g).edge₁ = f.edge₁ := rfl

@[simp]
theorem mapColors_edge₂ {V E : Type*} (g : ℕ → ℕ) (f : UFan3 V E) :
    (f.mapColors g).edge₂ = f.edge₂ := rfl

@[simp]
theorem mapColors_edges {V E : Type*} [DecidableEq E] (g : ℕ → ℕ) (f : UFan3 V E) :
    (f.mapColors g).edges = f.edges := rfl

@[simp]
theorem mapColors_vertices {V E : Type*} [DecidableEq V] (g : ℕ → ℕ) (f : UFan3 V E) :
    (f.mapColors g).vertices = f.vertices := rfl

theorem colorAt_mapColors {V E : Type*} [DecidableEq V] (g : ℕ → ℕ) (f : UFan3 V E) (x : V) :
    (f.mapColors g).colorAt x = (f.colorAt x).map g := by
  simp only [colorAt, mapColors]
  by_cases h1 : x = f.center
  · simp [h1]
  · by_cases h2 : x = f.leaf₁
    · subst h2; simp [h1]
    · by_cases h3 : x = f.leaf₂
      · subst h3; simp [h1, h2]
      · simp [h1, h2, h3]

theorem mapColors_decode_encode {V E : Type*} {C : Finset ℕ} {f : UFan3 V E}
    (htype : f.type ⊆ C) :
    (f.mapColors (encodeColor C)).mapColors (decodeColor C) = f := by
  have hc : f.colorCenter ∈ C := htype (by simp [type])
  have hl₁ : f.colorLeaf₁ ∈ C := htype (by simp [type])
  have hl₂ : f.colorLeaf₂ ∈ C := htype (by simp [type])
  cases f
  simp only [mapColors, UFan3.mk.injEq, true_and] at hc hl₁ hl₂ ⊢
  exact ⟨decodeColor_encodeColor hc, decodeColor_encodeColor hl₁, decodeColor_encodeColor hl₂⟩

end UFan3

/-! ### Subproblem definitions for `Extend-Coloring` (Section 7.1) -/

variable {V E : Type*}

/-- The subset `Ũ_k ⊆ sp.ufans` of u-fans whose type belongs to `𝒞_k × 𝒞_k` (before color
renumbering). -/
def subUFansRaw [DecidableEq V] [DecidableEq E] {η : ℕ}
    (sp : SparsifyResult V E η) (k : Fin η) : Finset (UFan3 V E) :=
  sp.ufans.filter fun f => f.type ∈ colorTypes (sp.colorSets k) (sp.colorSets k)

/-- The edge set `E_k := χ̃⁻¹(𝒞_k) ∪ E(Ũ_k)` of the `k`-th subproblem (Section 7.1,
`extend.tex:33`). -/
def subEdges [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) {η : ℕ}
    (sp : SparsifyResult V E η) (k : Fin η) : Finset E :=
  (G.edges.filter fun e => ∃ c ∈ sp.colorSets k, sp.coloring e = some c) ∪
    (subUFansRaw sp k).biUnion UFan3.edges

/-- The `k`-th subgraph `G_k := (V, E_k)` (`G.restrict (subEdges G sp k) hE`). -/
def subGraph [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) {η : ℕ}
    (sp : SparsifyResult V E η) (k : Fin η) (hE : subEdges G sp k ⊆ G.edges) : EdgeGraph V E :=
  G.restrict (subEdges G sp k) hE

/-- The partial coloring `χ̃_k` of subproblem `k`, with colors in `𝒞_k` renumbered to
`1, …, |𝒞_k|` via `encodeColor (sp.colorSets k)` (see `README.md`, "Where the proof departs from
the paper"). -/
def subColoring {η : ℕ} (sp : SparsifyResult V E η) (k : Fin η) : E → Option ℕ :=
  fun e => (sp.coloring e).map (encodeColor (sp.colorSets k))

/-- The separable collection `Ũ_k` of subproblem `k`, with colors in `𝒞_k` renumbered to
`1, …, |𝒞_k|` via `encodeColor (sp.colorSets k)` (see `README.md`, "Where the proof departs from
the paper"). -/
def subUFans [DecidableEq V] [DecidableEq E] {η : ℕ}
    (sp : SparsifyResult V E η) (k : Fin η) : Finset (UFan3 V E) :=
  (subUFansRaw sp k).image (UFan3.mapColors (encodeColor (sp.colorSets k)))

/-- Locate the unique subproblem index `k : Fin η` containing edge `e` (if any). -/
def findSubproblemIndex [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) {η : ℕ}
    (sp : SparsifyResult V E η) (e : E) : Option (Fin η) :=
  (List.finRange η).find? fun k => decide (e ∈ subEdges G sp k)

/-- The union of the subproblem colorings `χ*_1, …, χ*_η` (mapped back from `1, …, |𝒞_k|` to `𝒞_k`
via `decodeColor`) together with `χ̃_{η+1}` on `E(G) \ ⋃_k E_k` (Section 7.1, `extend.tex:40`). -/
def combineColorings [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) {η : ℕ}
    (sp : SparsifyResult V E η) (χ_sub : Fin η → E → Option ℕ) (e : E) : Option ℕ :=
  match findSubproblemIndex G sp e with
  | some k => (χ_sub k e).map (decodeColor (sp.colorSets k))
  | none => sp.coloring e

/-! ### Basic lemmas on `subUFansRaw`, `subEdges`, and `findSubproblemIndex` -/

theorem mem_subUFansRaw [DecidableEq V] [DecidableEq E] {η : ℕ}
    {sp : SparsifyResult V E η} {k : Fin η} {f : UFan3 V E} :
    f ∈ subUFansRaw sp k ↔
      f ∈ sp.ufans ∧ f.type ∈ colorTypes (sp.colorSets k) (sp.colorSets k) := by
  simp [subUFansRaw]

theorem mem_subEdges [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {η : ℕ}
    {sp : SparsifyResult V E η} {k : Fin η} {e : E} :
    e ∈ subEdges G sp k ↔
      (e ∈ G.edges ∧ ∃ c ∈ sp.colorSets k, sp.coloring e = some c) ∨
      ∃ f ∈ subUFansRaw sp k, e ∈ f.edges := by
  simp [subEdges]

/-- Every edge of `subEdges G sp k` is an edge of `G`. -/
theorem subEdges_subset_edges [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ η : ℕ}
    {sp : SparsifyResult V E η} (hU : IsSeparableUFans G μ sp.coloring sp.ufans) (k : Fin η) :
    subEdges G sp k ⊆ G.edges := by
  intro e he
  rcases mem_subEdges.mp he with ⟨heG, _⟩ | ⟨f, hf, hef⟩
  · exact heG
  · have hf_mem := (mem_subUFansRaw.mp hf).1
    exact (EdgeGraph.mem_uncolored.mp ((hU.mem_damaged f hf_mem).edges_subset_uncolored hef)).1

/-- Any colored edge in `subEdges G sp k` has its color under `sp.coloring` in `sp.colorSets k`. -/
theorem color_mem_colorSets_of_mem_subEdges [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {μ η : ℕ} {sp : SparsifyResult V E η} (hU : IsSeparableUFans G μ sp.coloring sp.ufans)
    {k : Fin η} {e : E} (he : e ∈ subEdges G sp k) {c : ℕ} (hc : sp.coloring e = some c) :
    c ∈ sp.colorSets k := by
  rcases mem_subEdges.mp he with ⟨_, c', hc', heq⟩ | ⟨f, hf, hef⟩
  · rw [hc] at heq
    exact Option.some.inj heq ▸ hc'
  · have hf_mem := (mem_subUFansRaw.mp hf).1
    have hnone := (EdgeGraph.mem_uncolored.mp ((hU.mem_damaged f hf_mem).edges_subset_uncolored hef)).2
    rw [hc] at hnone
    simp at hnone

/-- The subsets `{Ũ_k}_{k : Fin η}` are pairwise disjoint when `{𝒞_k}` are pairwise disjoint. -/
theorem pairwise_disjoint_subUFansRaw [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {μ η : ℕ} {sp : SparsifyResult V E η}
    (hU : IsSeparableUFans G μ sp.coloring sp.ufans)
    (hC_disj : Pairwise fun k₁ k₂ : Fin η => Disjoint (sp.colorSets k₁) (sp.colorSets k₂)) :
    Pairwise fun k₁ k₂ : Fin η => Disjoint (subUFansRaw sp k₁) (subUFansRaw sp k₂) := by
  intro k₁ k₂ hne
  rw [Finset.disjoint_left]
  intro f hf₁ hf₂
  obtain ⟨hfU, ht₁⟩ := mem_subUFansRaw.mp hf₁
  obtain ⟨_, ht₂⟩ := mem_subUFansRaw.mp hf₂
  have huf := hU.mem_ufan f hfU
  have hs₁ : f.type ⊆ sp.colorSets k₁ := huf.type_mem_colorTypes_self_iff.mp ht₁
  have hs₂ : f.type ⊆ sp.colorSets k₂ := huf.type_mem_colorTypes_self_iff.mp ht₂
  have hc : f.colorCenter ∈ f.type := by simp [UFan3.type]
  exact Finset.disjoint_left.mp (hC_disj hne) (hs₁ hc) (hs₂ hc)

/-- The sets `{Ũ_k}_{k : Fin η}` partition `sp.ufans`, so their cardinalities sum to `|sp.ufans|`. -/
theorem sum_card_subUFansRaw [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {μ η : ℕ} {sp : SparsifyResult V E η}
    (hU : IsSeparableUFans G μ sp.coloring sp.ufans)
    (hC_disj : Pairwise fun k₁ k₂ : Fin η => Disjoint (sp.colorSets k₁) (sp.colorSets k₂))
    (hU_types : ∀ f ∈ sp.ufans, ∃ k : Fin η,
      f.type ∈ colorTypes (sp.colorSets k) (sp.colorSets k)) :
    ∑ k : Fin η, (subUFansRaw sp k).card = sp.ufans.card := by
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin η)) : Set (Fin η)) (subUFansRaw sp) := by
    intro k₁ _ k₂ _ hne
    exact pairwise_disjoint_subUFansRaw hU hC_disj hne
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext f
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_subUFansRaw]
  constructor
  · rintro ⟨_, hf, _⟩; exact hf
  · intro hf
    obtain ⟨k, hk⟩ := hU_types f hf
    exact ⟨k, hf, hk⟩

/-- The edge sets `{E_k}_{k : Fin η}` are pairwise disjoint. -/
theorem pairwise_disjoint_subEdges [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {μ η : ℕ} {sp : SparsifyResult V E η}
    (hU : IsSeparableUFans G μ sp.coloring sp.ufans)
    (hC_disj : Pairwise fun k₁ k₂ : Fin η => Disjoint (sp.colorSets k₁) (sp.colorSets k₂)) :
    Pairwise fun k₁ k₂ : Fin η => Disjoint (subEdges G sp k₁) (subEdges G sp k₂) := by
  intro k₁ k₂ hne
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rcases Option.eq_none_or_eq_some (sp.coloring e) with hnone | ⟨c, hc⟩
  · rcases mem_subEdges.mp he₁ with ⟨_, c₁, _, heq⟩ | ⟨f₁, hf₁, hef₁⟩
    · rw [hnone] at heq; simp at heq
    · rcases mem_subEdges.mp he₂ with ⟨_, c₂, _, heq⟩ | ⟨f₂, hf₂, hef₂⟩
      · rw [hnone] at heq; simp at heq
      · have hdisjU := pairwise_disjoint_subUFansRaw hU hC_disj hne
        have hfne : f₁ ≠ f₂ := fun h =>
          Finset.disjoint_left.mp hdisjU hf₁ (h ▸ hf₂)
        have hdisjE := hU.edge_disjoint f₁ (mem_subUFansRaw.mp hf₁).1
          f₂ (mem_subUFansRaw.mp hf₂).1 hfne
        exact Finset.disjoint_left.mp hdisjE hef₁ hef₂
  · have hc₁ := color_mem_colorSets_of_mem_subEdges hU he₁ hc
    have hc₂ := color_mem_colorSets_of_mem_subEdges hU he₂ hc
    exact Finset.disjoint_left.mp (hC_disj hne) hc₁ hc₂

/-- The cardinalities of the subproblem edge sets sum to at most `|E(G)|`. -/
theorem sum_card_subEdges_le [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {μ η : ℕ} {sp : SparsifyResult V E η}
    (hU : IsSeparableUFans G μ sp.coloring sp.ufans)
    (hC_disj : Pairwise fun k₁ k₂ : Fin η => Disjoint (sp.colorSets k₁) (sp.colorSets k₂)) :
    ∑ k : Fin η, (subEdges G sp k).card ≤ G.edges.card := by
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin η)) : Set (Fin η)) (subEdges G sp) := by
    intro k₁ _ k₂ _ hne
    exact pairwise_disjoint_subEdges hU hC_disj hne
  rw [← Finset.card_biUnion hdisj]
  refine Finset.card_le_card ?_
  intro e he
  obtain ⟨k, _, hek⟩ := Finset.mem_biUnion.mp he
  exact subEdges_subset_edges hU k hek

theorem card_subUFans_eq [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {μ η : ℕ} {sp : SparsifyResult V E η}
    (hU : IsSeparableUFans G μ sp.coloring sp.ufans) (k : Fin η) :
    (subUFans sp k).card = (subUFansRaw sp k).card := by
  unfold subUFans
  refine Finset.card_image_of_injOn ?_
  intro f₁ hf₁ f₂ hf₂ heq
  have ht₁ : f₁.type ⊆ sp.colorSets k :=
    (hU.mem_ufan f₁ (mem_subUFansRaw.mp hf₁).1).type_mem_colorTypes_self_iff.mp
      (mem_subUFansRaw.mp hf₁).2
  have ht₂ : f₂.type ⊆ sp.colorSets k :=
    (hU.mem_ufan f₂ (mem_subUFansRaw.mp hf₂).1).type_mem_colorTypes_self_iff.mp
      (mem_subUFansRaw.mp hf₂).2
  have := congrArg (UFan3.mapColors (decodeColor (sp.colorSets k))) heq
  rwa [UFan3.mapColors_decode_encode ht₁, UFan3.mapColors_decode_encode ht₂] at this

/-! ### Claim 7.1 (`claim_7_1`) -/

/-- **Claim 7.1** (Section 7.2, `claim:feasible sp`):
Given the output `sp` of `Sparsify-Types` (satisfing Lemma 4.1's conditions on a partial
`μ`-coloring), each subproblem `(G_k, |𝒞_k|, χ̃_k, Ũ_k, η)` is a valid instance:
1. `subEdges G sp k ⊆ G.edges` so `G_k = G.restrict (subEdges G sp k) hE` is well-defined;
2. `subColoring sp k` is a proper partial `|𝒞_k|`-coloring of `G_k`;
3. `subUFans sp k` is a separable collection of u-fans (`IsSeparableUFans`) in `G_k` under
   `subColoring sp k`, with `|subUFans sp k| = |subUFansRaw sp k|`;
4. the subgraphs `G_k` are pairwise edge-disjoint (`Pairwise (Disjoint (subEdges G sp ·))`),
   so `∑_k |E_k| ≤ |E(G)|` and `∑_k |subUFans sp k| = |sp.ufans|`. -/
theorem claim_7_1 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ η : ℕ}
    {sp : SparsifyResult V E η}
    (hχ : G.IsPartialColoring μ sp.coloring)
    (hU : IsSeparableUFans G μ sp.coloring sp.ufans)
    (hC_disj : Pairwise fun k₁ k₂ : Fin η => Disjoint (sp.colorSets k₁) (sp.colorSets k₂))
    (hU_types : ∀ f ∈ sp.ufans, ∃ k : Fin η,
      f.type ∈ colorTypes (sp.colorSets k) (sp.colorSets k)) :
    (∀ k : Fin η,
      ∃ hE : subEdges G sp k ⊆ G.edges,
        let Gk := subGraph G sp k hE
        let μk := (sp.colorSets k).card
        Gk.IsPartialColoring μk (subColoring sp k) ∧
        IsSeparableUFans Gk μk (subColoring sp k) (subUFans sp k) ∧
        (subUFans sp k).card = (subUFansRaw sp k).card) ∧
    (Pairwise fun k₁ k₂ : Fin η => Disjoint (subEdges G sp k₁) (subEdges G sp k₂)) ∧
    (∑ k : Fin η, (subEdges G sp k).card ≤ G.edges.card) ∧
    (∑ k : Fin η, (subUFans sp k).card = sp.ufans.card) := by
  have hsub_valid : ∀ k : Fin η,
      ∃ hE : subEdges G sp k ⊆ G.edges,
        let Gk := subGraph G sp k hE
        let μk := (sp.colorSets k).card
        Gk.IsPartialColoring μk (subColoring sp k) ∧
        IsSeparableUFans Gk μk (subColoring sp k) (subUFans sp k) ∧
        (subUFans sp k).card = (subUFansRaw sp k).card := by
    intro k
    have hE : subEdges G sp k ⊆ G.edges := subEdges_subset_edges hU k
    refine ⟨hE, ?_, ?_, card_subUFans_eq hU k⟩
    · -- 1. `subColoring sp k` is a partial `|𝒞_k|`-coloring of `G_k`.
      refine ⟨?_, ?_⟩
      · intro e he d hd
        simp only [subGraph, EdgeGraph.restrict] at he
        simp only [subColoring, Option.map_eq_some_iff] at hd
        obtain ⟨c, hc, rfl⟩ := hd
        exact encodeColor_bounds (color_mem_colorSets_of_mem_subEdges hU he hc)
      · intro e₁ he₁ e₂ he₂ hne hadj d hd₁ hd₂
        simp only [subGraph, EdgeGraph.restrict] at he₁ he₂ hadj
        simp only [subColoring, Option.map_eq_some_iff] at hd₁ hd₂
        obtain ⟨c₁, hc₁, rfl⟩ := hd₁
        obtain ⟨c₂, hc₂, heq⟩ := hd₂
        have hc₁C := color_mem_colorSets_of_mem_subEdges hU he₁ hc₁
        have hc₂C := color_mem_colorSets_of_mem_subEdges hU he₂ hc₂
        have hceq : c₂ = c₁ := encodeColor_injOn hc₂C hc₁C heq
        subst hceq
        exact hχ.2 e₁ (hE he₁) e₂ (hE he₂) hne hadj c₂ hc₁ hc₂
    · -- 2. `subUFans sp k` is a separable collection of u-fans in `G_k`.
      have hmiss_encode : ∀ (x : V) (c : ℕ), c ∈ sp.colorSets k →
          c ∈ G.miss μ sp.coloring x →
          encodeColor (sp.colorSets k) c ∈
            (subGraph G sp k hE).miss (sp.colorSets k).card (subColoring sp k) x := by
        intro x c hcC hcmiss
        rw [EdgeGraph.mem_miss]
        refine ⟨encodeColor_bounds hcC, ?_⟩
        intro e he hxe hd
        simp only [subGraph, EdgeGraph.restrict] at he hxe
        simp only [subColoring, Option.map_eq_some_iff] at hd
        obtain ⟨c', hc', heq⟩ := hd
        have hc'C := color_mem_colorSets_of_mem_subEdges hU he hc'
        have hceq : c' = c := encodeColor_injOn hc'C hcC heq
        subst hceq
        exact (EdgeGraph.mem_miss.mp hcmiss).2 e (hE he) hxe hc'
      have hmem_ufan : ∀ f' ∈ subUFans sp k,
          IsUFan (subGraph G sp k hE) (sp.colorSets k).card (subColoring sp k) f' := by
        intro f' hf'
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf'
        obtain ⟨hfU, hft⟩ := mem_subUFansRaw.mp hf
        have huf := hU.mem_ufan f hfU
        have htsub : f.type ⊆ sp.colorSets k := huf.type_mem_colorTypes_self_iff.mp hft
        have hcC : f.colorCenter ∈ sp.colorSets k := htsub (by simp [UFan3.type])
        have hl₁C : f.colorLeaf₁ ∈ sp.colorSets k := htsub (by simp [UFan3.type])
        have hl₂C : f.colorLeaf₂ ∈ sp.colorSets k := htsub (by simp [UFan3.type])
        refine ⟨⟨huf.center_ne_leaf₁, huf.center_ne_leaf₂, huf.leaf₁_ne_leaf₂, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · exact mem_subEdges.mpr (Or.inr ⟨f, hf, by simp [UFan3.edges]⟩)
        · exact huf.ends_edge₁
        · simp [subColoring, huf.uncolored_edge₁]
        · exact mem_subEdges.mpr (Or.inr ⟨f, hf, by simp [UFan3.edges]⟩)
        · exact huf.ends_edge₂
        · simp [subColoring, huf.uncolored_edge₂]
        · exact hmiss_encode f.center f.colorCenter hcC huf.colorCenter_miss
        · exact hmiss_encode f.leaf₁ f.colorLeaf₁ hl₁C huf.colorLeaf₁_miss
        · exact hmiss_encode f.leaf₂ f.colorLeaf₂ hl₂C huf.colorLeaf₂_miss
        · intro heq
          exact huf.colorCenter_ne_leaf₁ (encodeColor_injOn hcC hl₁C heq)
        · exact congrArg (encodeColor (sp.colorSets k)) huf.colorLeaf₁_eq_leaf₂
      refine ⟨⟨fun f' hf' => (hmem_ufan f' hf').toIsDamagedUFan, ?_, ?_⟩, hmem_ufan⟩
      · intro f₁' hf₁' f₂' hf₂' hne
        obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hf₁'
        obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp hf₂'
        have hne' : f₁ ≠ f₂ := fun h => hne (by rw [h])
        simpa only [UFan3.mapColors_edges] using
          hU.edge_disjoint f₁ (mem_subUFansRaw.mp hf₁).1 f₂ (mem_subUFansRaw.mp hf₂).1 hne'
      · intro x f₁' hf₁' f₂' hf₂' d hd₁ hd₂
        obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hf₁'
        obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp hf₂'
        rw [UFan3.colorAt_mapColors, Option.map_eq_some_iff] at hd₁ hd₂
        obtain ⟨c₁, hc₁, rfl⟩ := hd₁
        obtain ⟨c₂, hc₂, heq⟩ := hd₂
        have hf₁U := (mem_subUFansRaw.mp hf₁).1
        have hf₂U := (mem_subUFansRaw.mp hf₂).1
        have ht₁ : f₁.type ⊆ sp.colorSets k :=
          (hU.mem_ufan f₁ hf₁U).type_mem_colorTypes_self_iff.mp (mem_subUFansRaw.mp hf₁).2
        have ht₂ : f₂.type ⊆ sp.colorSets k :=
          (hU.mem_ufan f₂ hf₂U).type_mem_colorTypes_self_iff.mp (mem_subUFansRaw.mp hf₂).2
        have hc₁C : c₁ ∈ sp.colorSets k := by
          have hd₁' := hU.mem_damaged f₁ hf₁U
          rw [UFan3.type_eq_biUnion_colorAt hd₁'.center_ne_leaf₁ hd₁'.center_ne_leaf₂
            hd₁'.leaf₁_ne_leaf₂] at ht₁
          exact ht₁ (Finset.mem_biUnion.mpr ⟨x, UFan3.mem_vertices_of_colorAt_eq_some hc₁,
            by simp [hc₁]⟩)
        have hc₂C : c₂ ∈ sp.colorSets k := by
          have hd₂' := hU.mem_damaged f₂ hf₂U
          rw [UFan3.type_eq_biUnion_colorAt hd₂'.center_ne_leaf₁ hd₂'.center_ne_leaf₂
            hd₂'.leaf₁_ne_leaf₂] at ht₂
          exact ht₂ (Finset.mem_biUnion.mpr ⟨x, UFan3.mem_vertices_of_colorAt_eq_some hc₂,
            by simp [hc₂]⟩)
        have hceq : c₂ = c₁ := encodeColor_injOn hc₂C hc₁C heq
        subst hceq
        rw [hU.color_inj x f₁ hf₁U f₂ hf₂U c₂ hc₁ hc₂]
  refine ⟨hsub_valid, pairwise_disjoint_subEdges hU hC_disj, sum_card_subEdges_le hU hC_disj, ?_⟩
  calc ∑ k : Fin η, (subUFans sp k).card
      = ∑ k : Fin η, (subUFansRaw sp k).card :=
        Finset.sum_congr rfl fun k _ => card_subUFans_eq hU k
    _ = sp.ufans.card := sum_card_subUFansRaw hU hC_disj hU_types

/-! ### Combining subproblem extensions back into a partial coloring of `G` -/

theorem findSubproblemIndex_eq_some_of_mem [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {η : ℕ} {sp : SparsifyResult V E η}
    (hE_disj : Pairwise fun k₁ k₂ : Fin η => Disjoint (subEdges G sp k₁) (subEdges G sp k₂))
    {k : Fin η} {e : E} (he : e ∈ subEdges G sp k) :
    findSubproblemIndex G sp e = some k := by
  unfold findSubproblemIndex
  rcases hfind : (List.finRange η).find? (fun j => decide (e ∈ subEdges G sp j)) with _ | j
  · have hnone := List.find?_eq_none.mp hfind k (List.mem_finRange k)
    simp [he] at hnone
  · have hj : e ∈ subEdges G sp j := by
      simpa using List.find?_some hfind
    by_cases hjk : j = k
    · rw [hjk]
    · exact absurd he (Finset.disjoint_left.mp (hE_disj hjk) hj)

theorem findSubproblemIndex_eq_none_of_forall_notMem [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {η : ℕ} {sp : SparsifyResult V E η} {e : E}
    (hnot : ∀ k : Fin η, e ∉ subEdges G sp k) :
    findSubproblemIndex G sp e = none := by
  unfold findSubproblemIndex
  rw [List.find?_eq_none]
  intro k _
  simp [hnot k]

theorem combineColorings_of_mem [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {η : ℕ} {sp : SparsifyResult V E η}
    (hE_disj : Pairwise fun k₁ k₂ : Fin η => Disjoint (subEdges G sp k₁) (subEdges G sp k₂))
    (χ_sub : Fin η → E → Option ℕ) {k : Fin η} {e : E} (he : e ∈ subEdges G sp k) :
    combineColorings G sp χ_sub e = (χ_sub k e).map (decodeColor (sp.colorSets k)) := by
  simp [combineColorings, findSubproblemIndex_eq_some_of_mem hE_disj he]

theorem combineColorings_of_notMem [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {η : ℕ} {sp : SparsifyResult V E η} (χ_sub : Fin η → E → Option ℕ) {e : E}
    (hnot : ∀ k : Fin η, e ∉ subEdges G sp k) :
    combineColorings G sp χ_sub e = sp.coloring e := by
  simp [combineColorings, findSubproblemIndex_eq_none_of_forall_notMem hnot]

/-- Combining valid extensions `χ_sub k` of the subproblems `(G_k, |𝒞_k|, χ̃_k)` produces a valid
partial `μ`-coloring of `G` that extends `χ` to the disjoint union `S := ⋃_k S_k ⊆ G.uncolored χ`,
with `|S| = ∑_k |S_k|`. -/
theorem combineColorings_extends [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {μ η : ℕ} {χ : E → Option ℕ} {sp : SparsifyResult V E η}
    (hχ_tilde : G.IsPartialColoring μ sp.coloring)
    (huncol_eq : ∀ e ∈ G.edges, sp.coloring e = none ↔ χ e = none)
    (hU_tilde : IsSeparableUFans G μ sp.coloring sp.ufans)
    (hC_sub : ∀ k : Fin η, sp.colorSets k ⊆ Finset.Icc 1 μ)
    (hC_disj : Pairwise fun k₁ k₂ : Fin η => Disjoint (sp.colorSets k₁) (sp.colorSets k₂))
    {χ_sub : Fin η → E → Option ℕ} {S_sub : Fin η → Finset E}
    (hsub : ∀ k : Fin η,
      let hE := subEdges_subset_edges hU_tilde k
      S_sub k ⊆ (subGraph G sp k hE).uncolored (subColoring sp k) ∧
      (subGraph G sp k hE).ExtendsTo (sp.colorSets k).card (subColoring sp k) (χ_sub k) (S_sub k)) :
    let S := Finset.univ.biUnion S_sub
    S ⊆ G.uncolored χ ∧
    G.ExtendsTo μ χ (combineColorings G sp χ_sub) S ∧
    S.card = ∑ k : Fin η, (S_sub k).card := by
  have hE_disj := pairwise_disjoint_subEdges hU_tilde hC_disj
  have hSk_sub_Ek : ∀ k : Fin η, S_sub k ⊆ subEdges G sp k := by
    intro k e he
    exact (EdgeGraph.mem_uncolored.mp ((hsub k).1 he)).1
  -- 1. `S ⊆ G.uncolored χ`.
  have hS_uncol : Finset.univ.biUnion S_sub ⊆ G.uncolored χ := by
    intro e he
    obtain ⟨k, _, hek⟩ := Finset.mem_biUnion.mp he
    have hu := EdgeGraph.mem_uncolored.mp ((hsub k).1 hek)
    have heG : e ∈ G.edges := subEdges_subset_edges hU_tilde k hu.1
    have hnone_tilde : sp.coloring e = none := by
      simpa [subColoring] using hu.2
    exact EdgeGraph.mem_uncolored.mpr ⟨heG, (huncol_eq e heG).mp hnone_tilde⟩
  -- 2. Cardinality `|S| = ∑_k |S_k|` by pairwise disjointness of `E_k`.
  have hS_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin η)) : Set (Fin η)) S_sub := by
    intro k₁ _ k₂ _ hne
    exact Disjoint.mono (hSk_sub_Ek k₁) (hSk_sub_Ek k₂) (hE_disj hne)
  have hS_card : (Finset.univ.biUnion S_sub).card = ∑ k : Fin η, (S_sub k).card :=
    Finset.card_biUnion hS_disj
  -- 3. `combineColorings G sp χ_sub` is a partial `μ`-coloring of `G`.
  have hpart : G.IsPartialColoring μ (combineColorings G sp χ_sub) := by
    refine ⟨?_, ?_⟩
    · intro e he c hc
      by_cases hex : ∃ k : Fin η, e ∈ subEdges G sp k
      · obtain ⟨k, hek⟩ := hex
        rw [combineColorings_of_mem hE_disj χ_sub hek, Option.map_eq_some_iff] at hc
        obtain ⟨d, hd, rfl⟩ := hc
        have hd_bounds := (hsub k).2.1.1 e hek d hd
        exact Finset.mem_Icc.mp (hC_sub k (decodeColor_mem hd_bounds))
      · push Not at hex
        rw [combineColorings_of_notMem χ_sub hex] at hc
        exact hχ_tilde.1 e he c hc
    · intro e₁ he₁ e₂ he₂ hne hadj c hc₁ hc₂
      by_cases hex₁ : ∃ k₁ : Fin η, e₁ ∈ subEdges G sp k₁
      · obtain ⟨k₁, he₁k⟩ := hex₁
        rw [combineColorings_of_mem hE_disj χ_sub he₁k, Option.map_eq_some_iff] at hc₁
        obtain ⟨d₁, hd₁, rfl⟩ := hc₁
        have hd₁_b := (hsub k₁).2.1.1 e₁ he₁k d₁ hd₁
        have hc₁C : decodeColor (sp.colorSets k₁) d₁ ∈ sp.colorSets k₁ := decodeColor_mem hd₁_b
        by_cases hex₂ : ∃ k₂ : Fin η, e₂ ∈ subEdges G sp k₂
        · obtain ⟨k₂, he₂k⟩ := hex₂
          rw [combineColorings_of_mem hE_disj χ_sub he₂k, Option.map_eq_some_iff] at hc₂
          obtain ⟨d₂, hd₂, heq⟩ := hc₂
          have hd₂_b := (hsub k₂).2.1.1 e₂ he₂k d₂ hd₂
          have hc₂C : decodeColor (sp.colorSets k₂) d₂ ∈ sp.colorSets k₂ := decodeColor_mem hd₂_b
          by_cases hk : k₁ = k₂
          · subst hk
            have hdeq : d₂ = d₁ := decodeColor_injOn hd₂_b hd₁_b heq
            subst hdeq
            exact (hsub k₁).2.1.2 e₁ he₁k e₂ he₂k hne hadj d₂ hd₁ hd₂
          · exact Finset.disjoint_left.mp (hC_disj hk) hc₁C (heq ▸ hc₂C)
        · push Not at hex₂
          rw [combineColorings_of_notMem χ_sub hex₂] at hc₂
          exact hex₂ k₁ (mem_subEdges.mpr (Or.inl ⟨he₂, decodeColor (sp.colorSets k₁) d₁, hc₁C, hc₂⟩))
      · push Not at hex₁
        rw [combineColorings_of_notMem χ_sub hex₁] at hc₁
        by_cases hex₂ : ∃ k₂ : Fin η, e₂ ∈ subEdges G sp k₂
        · obtain ⟨k₂, he₂k⟩ := hex₂
          rw [combineColorings_of_mem hE_disj χ_sub he₂k, Option.map_eq_some_iff] at hc₂
          obtain ⟨d₂, hd₂, rfl⟩ := hc₂
          have hd₂_b := (hsub k₂).2.1.1 e₂ he₂k d₂ hd₂
          have hc₂C : decodeColor (sp.colorSets k₂) d₂ ∈ sp.colorSets k₂ := decodeColor_mem hd₂_b
          exact hex₁ k₂ (mem_subEdges.mpr (Or.inl ⟨he₁, decodeColor (sp.colorSets k₂) d₂, hc₂C, hc₁⟩))
        · push Not at hex₂
          rw [combineColorings_of_notMem χ_sub hex₂] at hc₂
          exact hχ_tilde.2 e₁ he₁ e₂ he₂ hne hadj c hc₁ hc₂
  -- 4. Every edge in `S` is colored, and every previously colored edge stays colored.
  refine ⟨hS_uncol, ⟨hpart, ?_, ?_⟩, hS_card⟩
  · intro e he
    obtain ⟨k, _, hek⟩ := Finset.mem_biUnion.mp he
    rw [combineColorings_of_mem hE_disj χ_sub (hSk_sub_Ek k hek)]
    have hne := (hsub k).2.2.1 e hek
    simp [hne]
  · intro e he hne
    have hne_tilde : sp.coloring e ≠ none := fun h => hne ((huncol_eq e he).mp h)
    by_cases hex : ∃ k : Fin η, e ∈ subEdges G sp k
    · obtain ⟨k, hek⟩ := hex
      rw [combineColorings_of_mem hE_disj χ_sub hek]
      have hne_sub : subColoring sp k e ≠ none := by simp [subColoring, hne_tilde]
      have hne' := (hsub k).2.2.2 e hek hne_sub
      simp [hne']
    · push Not at hex
      rw [combineColorings_of_notMem χ_sub hex]
      exact hne_tilde

end VizingDet
