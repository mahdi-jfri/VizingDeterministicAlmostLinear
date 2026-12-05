module

public import VizingDet.Amplify.Defs
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Color relabeling and Claim 5.2 (Section 5.3)

This file formalizes the preprocessing relabeling and **Claim 5.2** (`lem:ignore last colors`,
`amplify.tex`, lines 174–186) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon
and T. Zhang, *Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2):

* **Relabeling colorings and u-fans** (`relabelColoring`, `relabelUFan3`, `relabelUFans`,
  `activeFilter`): any bijection `π` of `[μ]` preserves `IsPartialColoring μ`, the uncolored edge
  set, `miss`, `IsUFan`, and `IsSeparableUFans`.
* **Frequency-sorting permutation without scanning `[μ]`** (`colorFreq`, `usedColors`,
  `sortedUsedColors`, `relabelColor`, `relabelColorInv`): sorts only the colors in
  `usedColors U` (at most `2λ` colors) in non-increasing order of frequency `X_c` onto
  `1, …, s`, maps the remaining colors in `[s] \ usedColors U` bijectively onto
  `usedColors U \ [s]`, and fixes all other colors (`c > s`, `c ∉ usedColors U`). Thus computing
  and applying `relabelColor` depends only on `m` and `λ` (not on `μ`).
* **Claim 5.2** (`claim_5_2_of_antitone` and `claim_5_2`): after relabeling by `relabelColor U`
  and keeping only u-fans with types in `[q] × [q]` (`q = 2η⌊μ/(2η)⌋`), at least `3λ/5` u-fans
  remain (`3 * U.card ≤ 5 * U'.card`), and the resulting coloring and collection remain a partial
  `μ`-coloring and a separable collection of u-fans.
-/

@[expose] public section

namespace VizingDet

open Vizing

variable {V E : Type*}

/-! ### Relabeling a coloring and a collection of u-fans by a color permutation -/

/-- Apply a color map `π : ℕ → ℕ` to a partial edge coloring `χ` (written `π ∘ χ`; the paper
writes `χ ∘ π` in Claim 5.2 as a notation slip for relabeling the color values of `χ`). -/
def relabelColoring (π : ℕ → ℕ) (χ : E → Option ℕ) : E → Option ℕ :=
  fun e => (χ e).map π

/-- Apply a color map `π : ℕ → ℕ` to the three colors of a u-fan tuple `f`. -/
def relabelUFan3 (π : ℕ → ℕ) (f : UFan3 V E) : UFan3 V E where
  center := f.center
  leaf₁ := f.leaf₁
  leaf₂ := f.leaf₂
  edge₁ := f.edge₁
  edge₂ := f.edge₂
  colorCenter := π f.colorCenter
  colorLeaf₁ := π f.colorLeaf₁
  colorLeaf₂ := π f.colorLeaf₂

/-- Apply a color map `π : ℕ → ℕ` to every u-fan in a collection `U`. -/
def relabelUFans [DecidableEq V] [DecidableEq E] (π : ℕ → ℕ) (U : Finset (UFan3 V E)) :
    Finset (UFan3 V E) :=
  U.image (relabelUFan3 π)

/-- Filter `U` to the u-fans whose type lies in `[q] × [q]`, where `q = activeColors μ η`
(Algorithm 4, line 1 / `line:remove types`). -/
def activeFilter (μ η : ℕ) (U : Finset (UFan3 V E)) : Finset (UFan3 V E) :=
  U.filter fun f =>
    f.type ∈ colorTypes (Finset.Icc 1 (activeColors μ η)) (Finset.Icc 1 (activeColors μ η))

@[simp]
theorem relabelColoring_eq_none_iff (π : ℕ → ℕ) (χ : E → Option ℕ) (e : E) :
    relabelColoring π χ e = none ↔ χ e = none := by
  simp [relabelColoring]

@[simp]
theorem relabelUFan3_edges [DecidableEq E] (π : ℕ → ℕ) (f : UFan3 V E) :
    (relabelUFan3 π f).edges = f.edges := rfl

@[simp]
theorem relabelUFan3_vertices [DecidableEq V] (π : ℕ → ℕ) (f : UFan3 V E) :
    (relabelUFan3 π f).vertices = f.vertices := rfl

theorem relabelUFan3_colorAt [DecidableEq V] (π : ℕ → ℕ) (f : UFan3 V E) (x : V) :
    (relabelUFan3 π f).colorAt x = (f.colorAt x).map π := by
  simp only [UFan3.colorAt, relabelUFan3]
  by_cases h1 : x = f.center
  · simp only [h1, ↓reduceIte, Option.map_some]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : x = f.leaf₁
    · simp only [h2, ↓reduceIte, Option.map_some]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : x = f.leaf₂ <;> simp only [h3, ↓reduceIte, Option.map_some, Option.map_none]

theorem relabelUFan3_type (π : ℕ → ℕ) (f : UFan3 V E) :
    (relabelUFan3 π f).type = f.type.image π := by
  ext c
  simp [UFan3.type, relabelUFan3]

theorem relabelUFan3_injOn {π : ℕ → ℕ} {S : Set ℕ} (hinj : Set.InjOn π S)
    {f₁ f₂ : UFan3 V E}
    (hc₁ : f₁.colorCenter ∈ S) (hl₁₁ : f₁.colorLeaf₁ ∈ S) (hl₁₂ : f₁.colorLeaf₂ ∈ S)
    (hc₂ : f₂.colorCenter ∈ S) (hl₂₁ : f₂.colorLeaf₁ ∈ S) (hl₂₂ : f₂.colorLeaf₂ ∈ S)
    (heq : relabelUFan3 π f₁ = relabelUFan3 π f₂) : f₁ = f₂ := by
  cases f₁; cases f₂
  simp only [relabelUFan3, UFan3.mk.injEq] at heq
  dsimp only at hc₁ hl₁₁ hl₁₂ hc₂ hl₂₁ hl₂₂
  rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, h1, h2, h3⟩
  rw [hinj hc₁ hc₂ h1, hinj hl₁₁ hl₂₁ h2, hinj hl₁₂ hl₂₂ h3]

theorem activeFilter_typesInActive (μ η : ℕ) (U : Finset (UFan3 V E)) :
    TypesInActive μ η (activeFilter μ η U) := by
  intro f hf
  exact (Finset.mem_filter.mp hf).2

theorem isPartialColoring_relabel {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring μ χ) {π : ℕ → ℕ}
    (hmap : ∀ c ∈ Finset.Icc 1 μ, π c ∈ Finset.Icc 1 μ)
    (hinj : Set.InjOn π (Finset.Icc 1 μ : Set ℕ)) :
    G.IsPartialColoring μ (relabelColoring π χ) := by
  refine ⟨?_, ?_⟩
  · intro e he c' hc'
    simp only [relabelColoring, Option.map_eq_some_iff] at hc'
    obtain ⟨c, hc, rfl⟩ := hc'
    exact Finset.mem_Icc.mp (hmap c (hχ.color_mem_Icc he hc))
  · intro e₁ he₁ e₂ he₂ hne hshare c' hc₁' hc₂'
    simp only [relabelColoring, Option.map_eq_some_iff] at hc₁' hc₂'
    obtain ⟨c₁, hc₁, rfl⟩ := hc₁'
    obtain ⟨c₂, hc₂, heq⟩ := hc₂'
    have hc_eq : c₁ = c₂ :=
      hinj (Finset.mem_coe.mpr (hχ.color_mem_Icc he₁ hc₁))
           (Finset.mem_coe.mpr (hχ.color_mem_Icc he₂ hc₂)) heq.symm
    subst hc_eq
    exact hχ.2 e₁ he₁ e₂ he₂ hne hshare c₁ hc₁ hc₂

theorem mem_miss_relabelColoring_iff [DecidableEq V] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ) {π : ℕ → ℕ}
    (hmap : ∀ c ∈ Finset.Icc 1 μ, π c ∈ Finset.Icc 1 μ)
    (hinj : Set.InjOn π (Finset.Icc 1 μ : Set ℕ))
    {x : V} {c : ℕ} (hc : c ∈ Finset.Icc 1 μ) :
    π c ∈ G.miss μ (relabelColoring π χ) x ↔ c ∈ G.miss μ χ x := by
  simp only [EdgeGraph.mem_miss, Finset.mem_Icc.mp (hmap c hc), Finset.mem_Icc.mp hc,
    and_self, true_and, relabelColoring]
  constructor
  · intro h e he hxe hce
    exact h e he hxe (by simp [hce])
  · intro h e he hxe hce
    rw [Option.map_eq_some_iff] at hce
    obtain ⟨c₀, hc₀, heq⟩ := hce
    have hEq : c₀ = c :=
      hinj (Finset.mem_coe.mpr (hχ.color_mem_Icc he hc₀)) (Finset.mem_coe.mpr hc) heq
    exact h e he hxe (hEq ▸ hc₀)

theorem IsDamagedUFan.relabel [DecidableEq V] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ) {π : ℕ → ℕ}
    (hmap : ∀ c ∈ Finset.Icc 1 μ, π c ∈ Finset.Icc 1 μ)
    (hinj : Set.InjOn π (Finset.Icc 1 μ : Set ℕ))
    {f : UFan3 V E} (hf : IsDamagedUFan G μ χ f) :
    IsDamagedUFan G μ (relabelColoring π χ) (relabelUFan3 π f) where
  center_ne_leaf₁ := hf.center_ne_leaf₁
  center_ne_leaf₂ := hf.center_ne_leaf₂
  leaf₁_ne_leaf₂ := hf.leaf₁_ne_leaf₂
  edge₁_mem := hf.edge₁_mem
  ends_edge₁ := hf.ends_edge₁
  uncolored_edge₁ := by simp [relabelUFan3, hf.uncolored_edge₁]
  edge₂_mem := hf.edge₂_mem
  ends_edge₂ := hf.ends_edge₂
  uncolored_edge₂ := by simp [relabelUFan3, hf.uncolored_edge₂]
  colorCenter_miss :=
    (mem_miss_relabelColoring_iff hχ hmap hinj
      (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hf.colorCenter_miss).1)).mpr hf.colorCenter_miss
  colorLeaf₁_miss :=
    (mem_miss_relabelColoring_iff hχ hmap hinj
      (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hf.colorLeaf₁_miss).1)).mpr hf.colorLeaf₁_miss
  colorLeaf₂_miss :=
    (mem_miss_relabelColoring_iff hχ hmap hinj
      (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hf.colorLeaf₂_miss).1)).mpr hf.colorLeaf₂_miss

theorem IsUFan.relabel [DecidableEq V] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ) {π : ℕ → ℕ}
    (hmap : ∀ c ∈ Finset.Icc 1 μ, π c ∈ Finset.Icc 1 μ)
    (hinj : Set.InjOn π (Finset.Icc 1 μ : Set ℕ))
    {f : UFan3 V E} (hf : IsUFan G μ χ f) :
    IsUFan G μ (relabelColoring π χ) (relabelUFan3 π f) where
  toIsDamagedUFan := hf.toIsDamagedUFan.relabel hχ hmap hinj
  colorCenter_ne_leaf₁ := fun heq =>
    hf.colorCenter_ne_leaf₁
      (hinj (Finset.mem_coe.mpr (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hf.colorCenter_miss).1))
            (Finset.mem_coe.mpr (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hf.colorLeaf₁_miss).1))
            heq)
  colorLeaf₁_eq_leaf₂ := congrArg π hf.colorLeaf₁_eq_leaf₂

theorem IsSeparable.relabel [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ) {π : ℕ → ℕ}
    (hmap : ∀ c ∈ Finset.Icc 1 μ, π c ∈ Finset.Icc 1 μ)
    (hinj : Set.InjOn π (Finset.Icc 1 μ : Set ℕ))
    {U : Finset (UFan3 V E)} (hU : IsSeparable G μ χ U) :
    IsSeparable G μ (relabelColoring π χ) (relabelUFans π U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f' hf'
    obtain ⟨f, hfU, rfl⟩ := Finset.mem_image.mp hf'
    exact (hU.mem_damaged f hfU).relabel hχ hmap hinj
  · intro f₁' hf₁' f₂' hf₂' hne
    obtain ⟨f₁, hf₁U, rfl⟩ := Finset.mem_image.mp hf₁'
    obtain ⟨f₂, hf₂U, rfl⟩ := Finset.mem_image.mp hf₂'
    have hne' : f₁ ≠ f₂ := fun h => hne (by rw [h])
    simpa only [relabelUFan3_edges] using hU.edge_disjoint f₁ hf₁U f₂ hf₂U hne'
  · intro x f₁' hf₁' f₂' hf₂' c' hc₁' hc₂'
    obtain ⟨f₁, hf₁U, rfl⟩ := Finset.mem_image.mp hf₁'
    obtain ⟨f₂, hf₂U, rfl⟩ := Finset.mem_image.mp hf₂'
    rw [relabelUFan3_colorAt, Option.map_eq_some_iff] at hc₁' hc₂'
    obtain ⟨c₁, hc₁, rfl⟩ := hc₁'
    obtain ⟨c₂, hc₂, heq⟩ := hc₂'
    have hEq : c₁ = c₂ :=
      hinj (Finset.mem_coe.mpr ((hU.mem_damaged f₁ hf₁U).colorAt_mem_Icc hc₁))
           (Finset.mem_coe.mpr ((hU.mem_damaged f₂ hf₂U).colorAt_mem_Icc hc₂)) heq.symm
    subst hEq
    rw [hU.color_inj x f₁ hf₁U f₂ hf₂U c₁ hc₁ hc₂]

theorem IsSeparableUFans.relabel [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ) {π : ℕ → ℕ}
    (hmap : ∀ c ∈ Finset.Icc 1 μ, π c ∈ Finset.Icc 1 μ)
    (hinj : Set.InjOn π (Finset.Icc 1 μ : Set ℕ))
    {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U) :
    IsSeparableUFans G μ (relabelColoring π χ) (relabelUFans π U) := by
  refine ⟨hU.toIsSeparable.relabel hχ hmap hinj, ?_⟩
  intro f' hf'
  obtain ⟨f, hfU, rfl⟩ := Finset.mem_image.mp hf'
  exact (hU.mem_ufan f hfU).relabel hχ hmap hinj

theorem card_relabelUFans [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan3 V E)} (hU : IsSeparable G μ χ U) {π : ℕ → ℕ}
    (hinj : Set.InjOn π (Finset.Icc 1 μ : Set ℕ)) :
    (relabelUFans π U).card = U.card := by
  refine Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq => ?_
  have hd₁ := hU.mem_damaged f₁ hf₁
  have hd₂ := hU.mem_damaged f₂ hf₂
  exact relabelUFan3_injOn hinj
    (Finset.mem_coe.mpr (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hd₁.colorCenter_miss).1))
    (Finset.mem_coe.mpr (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hd₁.colorLeaf₁_miss).1))
    (Finset.mem_coe.mpr (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hd₁.colorLeaf₂_miss).1))
    (Finset.mem_coe.mpr (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hd₂.colorCenter_miss).1))
    (Finset.mem_coe.mpr (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hd₂.colorLeaf₁_miss).1))
    (Finset.mem_coe.mpr (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hd₂.colorLeaf₂_miss).1))
    heq

/-! ### Color frequencies and the frequency-sorting permutation `relabelColor` -/

/-- The number `X_c := ∑_{f ∈ U} 1[c ∈ τ(f)]` of u-fans in `U` whose type contains color `c`
(Claim 5.2, `amplify.tex:179`). -/
def colorFreq (U : Finset (UFan3 V E)) (c : ℕ) : ℕ :=
  (U.filter fun f => c ∈ f.type).card

/-- The set of colors occurring in the type of at least one u-fan in `U` (size at most `2|U|`). -/
def usedColors (U : Finset (UFan3 V E)) : Finset ℕ :=
  U.biUnion UFan3.type

theorem mem_usedColors_iff {U : Finset (UFan3 V E)} {c : ℕ} :
    c ∈ usedColors U ↔ ∃ f ∈ U, c ∈ f.type := by
  simp [usedColors]

theorem colorFreq_pos_iff_mem_usedColors {U : Finset (UFan3 V E)} {c : ℕ} :
    0 < colorFreq U c ↔ c ∈ usedColors U := by
  simp only [colorFreq, Finset.card_pos, Finset.Nonempty, Finset.mem_filter, mem_usedColors_iff]

theorem colorFreq_eq_zero_of_not_mem_usedColors {U : Finset (UFan3 V E)} {c : ℕ}
    (hc : c ∉ usedColors U) : colorFreq U c = 0 := by
  by_contra h
  exact hc (colorFreq_pos_iff_mem_usedColors.mp (Nat.pos_of_ne_zero h))

theorem usedColors_subset_Icc [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan3 V E)} (hU : IsSeparable G μ χ U) :
    usedColors U ⊆ Finset.Icc 1 μ := by
  intro c hc
  obtain ⟨f, hfU, hcf⟩ := mem_usedColors_iff.mp hc
  have hd := hU.mem_damaged f hfU
  simp only [UFan3.type, Finset.mem_insert, Finset.mem_singleton] at hcf
  rcases hcf with rfl | rfl | rfl
  · exact Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hd.colorCenter_miss).1
  · exact Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hd.colorLeaf₁_miss).1
  · exact Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hd.colorLeaf₂_miss).1

theorem card_usedColors_le_two_mul [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U) :
    (usedColors U).card ≤ 2 * U.card := by
  calc (usedColors U).card
      ≤ ∑ f ∈ U, f.type.card := Finset.card_biUnion_le
    _ = ∑ _f ∈ U, 2 := Finset.sum_congr rfl fun f hf => (hU.mem_ufan f hf).card_type_eq_two
    _ = 2 * U.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

theorem colorFreq_relabelUFans [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan3 V E)} (hU : IsSeparable G μ χ U) {π : ℕ → ℕ}
    (hinj : Set.InjOn π (Finset.Icc 1 μ : Set ℕ)) {c : ℕ} (hc : c ∈ Finset.Icc 1 μ) :
    colorFreq (relabelUFans π U) (π c) = colorFreq U c := by
  unfold colorFreq relabelUFans
  have hsub := usedColors_subset_Icc hU
  have heq :
      ((U.image (relabelUFan3 π)).filter fun g => π c ∈ g.type) =
      (U.filter fun f => c ∈ f.type).image (relabelUFan3 π) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨f, hfU, rfl⟩, hmem⟩
      rw [relabelUFan3_type, Finset.mem_image] at hmem
      obtain ⟨c₀, hc₀, hπeq⟩ := hmem
      have hc₀_mem : c₀ ∈ Finset.Icc 1 μ := hsub (mem_usedColors_iff.mpr ⟨f, hfU, hc₀⟩)
      have hc_eq : c₀ = c := hinj (Finset.mem_coe.mpr hc₀_mem) (Finset.mem_coe.mpr hc) hπeq
      exact ⟨f, ⟨hfU, hc_eq ▸ hc₀⟩, rfl⟩
    · rintro ⟨f, ⟨hfU, hcf⟩, rfl⟩
      refine ⟨⟨f, hfU, rfl⟩, ?_⟩
      rw [relabelUFan3_type]
      exact Finset.mem_image_of_mem π hcf
  rw [heq]
  refine Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq' => ?_
  have hf₁U := (Finset.mem_filter.mp hf₁).1
  have hf₂U := (Finset.mem_filter.mp hf₂).1
  have hd₁ := hU.mem_damaged f₁ hf₁U
  have hd₂ := hU.mem_damaged f₂ hf₂U
  exact relabelUFan3_injOn hinj
    (Finset.mem_coe.mpr (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hd₁.colorCenter_miss).1))
    (Finset.mem_coe.mpr (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hd₁.colorLeaf₁_miss).1))
    (Finset.mem_coe.mpr (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hd₁.colorLeaf₂_miss).1))
    (Finset.mem_coe.mpr (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hd₂.colorCenter_miss).1))
    (Finset.mem_coe.mpr (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hd₂.colorLeaf₁_miss).1))
    (Finset.mem_coe.mpr (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hd₂.colorLeaf₂_miss).1))
    heq'

/-- Total linear order on colors sorting by decreasing `colorFreq U` (ties broken by `≤`). -/
def freqLe (U : Finset (UFan3 V E)) (c₁ c₂ : ℕ) : Prop :=
  colorFreq U c₂ < colorFreq U c₁ ∨ (colorFreq U c₁ = colorFreq U c₂ ∧ c₁ ≤ c₂)

instance instDecidableRelFreqLe (U : Finset (UFan3 V E)) : DecidableRel (freqLe U) := by
  intro c₁ c₂; unfold freqLe; infer_instance

instance instIsTotalFreqLe (U : Finset (UFan3 V E)) : Std.Total (freqLe U) where
  total c₁ c₂ := by
    unfold freqLe
    omega

instance instIsTransFreqLe (U : Finset (UFan3 V E)) : IsTrans ℕ (freqLe U) where
  trans a b c h1 h2 := by
    unfold freqLe at h1 h2 ⊢
    omega

instance instIsAntisymmFreqLe (U : Finset (UFan3 V E)) : Std.Antisymm (freqLe U) where
  antisymm a b h1 h2 := by
    unfold freqLe at h1 h2
    omega

/-- The colors occurring in `U`, sorted in non-increasing order of frequency `colorFreq U`. -/
def sortedUsedColors (U : Finset (UFan3 V E)) : List ℕ :=
  (usedColors U).sort (freqLe U)

/-- Occurring colors outside `[1, s]` (where `s = (usedColors U).card`): when `usedColors U ⊆ [μ]`,
these are precisely the occurring colors strictly greater than `s`. -/
def relabelOverflow (U : Finset (UFan3 V E)) : List ℕ :=
  let L := sortedUsedColors U
  L.filter fun c => decide (¬ (1 ≤ c ∧ c ≤ L.length))

/-- Non-occurring colors in `[1, s]` (where `s = (usedColors U).card`), in increasing order. -/
def relabelGaps (U : Finset (UFan3 V E)) : List ℕ :=
  let s := (usedColors U).card
  (List.range' 1 s).filter fun d => decide (d ∉ usedColors U)

/-- **Computable frequency-sorting permutation `π`** (Claim 5.2):
* maps the `s = |usedColors U| ≤ 2λ` occurring colors `sortedUsedColors U` to `1, …, s` in
  decreasing order of frequency `X_c`;
* maps the `|relabelGaps U|` non-occurring colors in `[1, s]` bijectively onto the occurring colors
  outside `[1, s]` (`relabelOverflow U`);
* fixes every other color `c` (`c > s`, `c ∉ usedColors U`).

Computing this permutation touches only `usedColors U ∪ [1, s]` (at most `4λ` colors) and does
not scan `[1, μ]`. -/
def relabelColor (U : Finset (UFan3 V E)) (c : ℕ) : ℕ :=
  let L := sortedUsedColors U
  let s := L.length
  if c ∈ L then
    L.idxOf c + 1
  else if 1 ≤ c ∧ c ≤ s then
    (relabelOverflow U)[(relabelGaps U).idxOf c]?.getD c
  else
    c

/-- Explicit inverse of `relabelColor U`. -/
def relabelColorInv (U : Finset (UFan3 V E)) (d : ℕ) : ℕ :=
  let L := sortedUsedColors U
  let s := L.length
  if 1 ≤ d ∧ d ≤ s then
    L[d - 1]?.getD d
  else if d ∈ relabelOverflow U then
    (relabelGaps U)[(relabelOverflow U).idxOf d]?.getD d
  else
    d

private theorem sortedUsedColors_nodup (U : Finset (UFan3 V E)) :
    (sortedUsedColors U).Nodup :=
  Finset.sort_nodup (usedColors U) (freqLe U)

private theorem mem_sortedUsedColors_iff (U : Finset (UFan3 V E)) (c : ℕ) :
    c ∈ sortedUsedColors U ↔ c ∈ usedColors U :=
  Finset.mem_sort (s := usedColors U) (freqLe U)

private theorem sortedUsedColors_length (U : Finset (UFan3 V E)) :
    (sortedUsedColors U).length = (usedColors U).card :=
  Finset.length_sort (s := usedColors U) (freqLe U)

private theorem relabelOverflow_nodup (U : Finset (UFan3 V E)) :
    (relabelOverflow U).Nodup :=
  (sortedUsedColors_nodup U).filter _

private theorem relabelGaps_nodup (U : Finset (UFan3 V E)) :
    (relabelGaps U).Nodup :=
  List.Nodup.filter _ List.nodup_range'

private theorem mem_relabelOverflow_iff (U : Finset (UFan3 V E)) (c : ℕ) :
    c ∈ relabelOverflow U ↔ c ∈ usedColors U ∧ ¬ (1 ≤ c ∧ c ≤ (usedColors U).card) := by
  simp only [relabelOverflow, List.mem_filter, mem_sortedUsedColors_iff, sortedUsedColors_length,
    decide_eq_true_eq]

private theorem mem_relabelGaps_iff (U : Finset (UFan3 V E)) (d : ℕ) :
    d ∈ relabelGaps U ↔ (1 ≤ d ∧ d ≤ (usedColors U).card) ∧ d ∉ usedColors U := by
  simp only [relabelGaps, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, by omega⟩, h3⟩

private theorem relabelOverflow_length_eq_relabelGaps_length (U : Finset (UFan3 V E)) :
    (relabelOverflow U).length = (relabelGaps U).length := by
  let s := (usedColors U).card
  have h1 : (relabelOverflow U).toFinset = usedColors U \ Finset.Icc 1 s := by
    ext c
    simp only [List.mem_toFinset, mem_relabelOverflow_iff, Finset.mem_sdiff, Finset.mem_Icc]
    rfl
  have h2 : (relabelGaps U).toFinset = Finset.Icc 1 s \ usedColors U := by
    ext d
    simp only [List.mem_toFinset, mem_relabelGaps_iff, Finset.mem_sdiff, Finset.mem_Icc]
    tauto
  rw [← List.toFinset_card_of_nodup (relabelOverflow_nodup U),
      ← List.toFinset_card_of_nodup (relabelGaps_nodup U), h1, h2]
  have ha := Finset.card_sdiff_add_card_inter (usedColors U) (Finset.Icc 1 s)
  have hb := Finset.card_sdiff_add_card_inter (Finset.Icc 1 s) (usedColors U)
  have hcomm : (usedColors U ∩ Finset.Icc 1 s).card = (Finset.Icc 1 s ∩ usedColors U).card := by
    rw [Finset.inter_comm]
  have hIcc : (Finset.Icc 1 s).card = s := by simp
  omega

private theorem relabelColor_of_mem (U : Finset (UFan3 V E)) {c : ℕ}
    (hc : c ∈ sortedUsedColors U) :
    relabelColor U c = (sortedUsedColors U).idxOf c + 1 := by
  unfold relabelColor
  simp only [hc, ↓reduceIte]

private theorem relabelColor_of_gap (U : Finset (UFan3 V E)) {c : ℕ}
    (hcL : c ∉ sortedUsedColors U) (hcs : 1 ≤ c ∧ c ≤ (sortedUsedColors U).length) :
    relabelColor U c = (relabelOverflow U)[(relabelGaps U).idxOf c]?.getD c := by
  unfold relabelColor
  simp only [hcL, ↓reduceIte, hcs, and_self]

private theorem relabelColor_of_fixed (U : Finset (UFan3 V E)) {c : ℕ}
    (hcL : c ∉ sortedUsedColors U) (hcs : ¬ (1 ≤ c ∧ c ≤ (sortedUsedColors U).length)) :
    relabelColor U c = c := by
  unfold relabelColor
  simp only [hcL, ↓reduceIte, hcs]

private theorem relabelColorInv_of_le (U : Finset (UFan3 V E)) {d : ℕ}
    (hds : 1 ≤ d ∧ d ≤ (sortedUsedColors U).length) :
    relabelColorInv U d = (sortedUsedColors U)[d - 1]?.getD d := by
  unfold relabelColorInv
  simp only [hds, and_self, ↓reduceIte]

private theorem relabelColorInv_of_overflow (U : Finset (UFan3 V E)) {d : ℕ}
    (hds : ¬ (1 ≤ d ∧ d ≤ (sortedUsedColors U).length)) (hdo : d ∈ relabelOverflow U) :
    relabelColorInv U d = (relabelGaps U)[(relabelOverflow U).idxOf d]?.getD d := by
  unfold relabelColorInv
  simp only [hds, ↓reduceIte, hdo]

private theorem relabelColorInv_of_fixed (U : Finset (UFan3 V E)) {d : ℕ}
    (hds : ¬ (1 ≤ d ∧ d ≤ (sortedUsedColors U).length)) (hdo : d ∉ relabelOverflow U) :
    relabelColorInv U d = d := by
  unfold relabelColorInv
  simp only [hds, ↓reduceIte, hdo]

theorem relabelColorInv_relabelColor (U : Finset (UFan3 V E)) (c : ℕ) :
    relabelColorInv U (relabelColor U c) = c := by
  have hs : (sortedUsedColors U).length = (usedColors U).card := sortedUsedColors_length U
  have hlen : (relabelOverflow U).length = (relabelGaps U).length :=
    relabelOverflow_length_eq_relabelGaps_length U
  by_cases hcL : c ∈ sortedUsedColors U
  · rw [relabelColor_of_mem U hcL]
    have hidx : (sortedUsedColors U).idxOf c < (sortedUsedColors U).length :=
      List.idxOf_lt_length_of_mem hcL
    rw [relabelColorInv_of_le U ⟨by omega, by omega⟩, Nat.add_sub_cancel,
      List.getElem?_eq_getElem hidx, Option.getD_some, List.getElem_idxOf]
  · have hc_nmem : c ∉ usedColors U := fun h => hcL ((mem_sortedUsedColors_iff U c).mpr h)
    by_cases hcs : 1 ≤ c ∧ c ≤ (sortedUsedColors U).length
    · rw [relabelColor_of_gap U hcL hcs]
      have hcg : c ∈ relabelGaps U := (mem_relabelGaps_iff U c).mpr ⟨⟨hcs.1, hs ▸ hcs.2⟩, hc_nmem⟩
      have hidx_g : (relabelGaps U).idxOf c < (relabelGaps U).length :=
        List.idxOf_lt_length_of_mem hcg
      have hidx_o : (relabelGaps U).idxOf c < (relabelOverflow U).length := by omega
      rw [List.getElem?_eq_getElem hidx_o, Option.getD_some]
      set y := (relabelOverflow U)[(relabelGaps U).idxOf c]'hidx_o
      have hy_mem : y ∈ relabelOverflow U := List.getElem_mem hidx_o
      have hy_not_s : ¬ (1 ≤ y ∧ y ≤ (sortedUsedColors U).length) := by
        have h := ((mem_relabelOverflow_iff U y).mp hy_mem).2
        rwa [← hs] at h
      have hidx_y : (relabelOverflow U).idxOf y = (relabelGaps U).idxOf c :=
        List.Nodup.idxOf_getElem (relabelOverflow_nodup U) _ hidx_o
      rw [relabelColorInv_of_overflow U hy_not_s hy_mem, hidx_y,
        List.getElem?_eq_getElem hidx_g, Option.getD_some, List.getElem_idxOf]
    · rw [relabelColor_of_fixed U hcL hcs]
      have hc_not_ov : c ∉ relabelOverflow U := fun h =>
        hc_nmem ((mem_relabelOverflow_iff U c).mp h).1
      exact relabelColorInv_of_fixed U hcs hc_not_ov

theorem relabelColor_relabelColorInv (U : Finset (UFan3 V E)) (d : ℕ) :
    relabelColor U (relabelColorInv U d) = d := by
  have hs : (sortedUsedColors U).length = (usedColors U).card := sortedUsedColors_length U
  have hlen : (relabelOverflow U).length = (relabelGaps U).length :=
    relabelOverflow_length_eq_relabelGaps_length U
  by_cases hds : 1 ≤ d ∧ d ≤ (sortedUsedColors U).length
  · have hlt : d - 1 < (sortedUsedColors U).length := by omega
    rw [relabelColorInv_of_le U hds, List.getElem?_eq_getElem hlt, Option.getD_some]
    set x := (sortedUsedColors U)[d - 1]'hlt
    have hxL : x ∈ sortedUsedColors U := List.getElem_mem hlt
    have hidx : (sortedUsedColors U).idxOf x = d - 1 :=
      List.Nodup.idxOf_getElem (sortedUsedColors_nodup U) _ hlt
    rw [relabelColor_of_mem U hxL, hidx]
    omega
  · by_cases hdo : d ∈ relabelOverflow U
    · rw [relabelColorInv_of_overflow U hds hdo]
      have hidx_o : (relabelOverflow U).idxOf d < (relabelOverflow U).length :=
        List.idxOf_lt_length_of_mem hdo
      have hidx_g : (relabelOverflow U).idxOf d < (relabelGaps U).length := by omega
      rw [List.getElem?_eq_getElem hidx_g, Option.getD_some]
      set x := (relabelGaps U)[(relabelOverflow U).idxOf d]'hidx_g
      have hxg : x ∈ relabelGaps U := List.getElem_mem hidx_g
      have hx_info := (mem_relabelGaps_iff U x).mp hxg
      have hx_not_L : x ∉ sortedUsedColors U := fun h =>
        hx_info.2 ((mem_sortedUsedColors_iff U x).mp h)
      have hxs : 1 ≤ x ∧ x ≤ (sortedUsedColors U).length := ⟨hx_info.1.1, hs.symm ▸ hx_info.1.2⟩
      have hidx_x : (relabelGaps U).idxOf x = (relabelOverflow U).idxOf d :=
        List.Nodup.idxOf_getElem (relabelGaps_nodup U) _ hidx_g
      rw [relabelColor_of_gap U hx_not_L hxs, hidx_x,
        List.getElem?_eq_getElem hidx_o, Option.getD_some, List.getElem_idxOf]
    · rw [relabelColorInv_of_fixed U hds hdo]
      have hd_not_L : d ∉ sortedUsedColors U := fun h => by
        have hmem := (mem_sortedUsedColors_iff U d).mp h
        exact hdo ((mem_relabelOverflow_iff U d).mpr ⟨hmem, by rwa [← hs]⟩)
      exact relabelColor_of_fixed U hd_not_L hds

theorem relabelColor_injective (U : Finset (UFan3 V E)) :
    Function.Injective (relabelColor U) :=
  Function.LeftInverse.injective (relabelColorInv_relabelColor U)

theorem relabelColor_mem_Icc {U : Finset (UFan3 V E)} {μ : ℕ}
    (hsub : usedColors U ⊆ Finset.Icc 1 μ) {c : ℕ} (hc : c ∈ Finset.Icc 1 μ) :
    relabelColor U c ∈ Finset.Icc 1 μ := by
  have hs_le : (usedColors U).card ≤ μ := by
    calc (usedColors U).card ≤ (Finset.Icc 1 μ).card := Finset.card_le_card hsub
      _ = μ := by simp
  have hs : (sortedUsedColors U).length = (usedColors U).card := sortedUsedColors_length U
  have hlen := relabelOverflow_length_eq_relabelGaps_length U
  unfold relabelColor
  by_cases hcL : c ∈ sortedUsedColors U
  · simp only [hcL, ↓reduceIte, Finset.mem_Icc]
    have hidx := List.idxOf_lt_length_of_mem hcL
    omega
  · simp only [hcL, ↓reduceIte]
    by_cases hcs : 1 ≤ c ∧ c ≤ (sortedUsedColors U).length
    · simp only [hcs, and_self, ↓reduceIte]
      have hc_nmem : c ∉ usedColors U := fun h => hcL ((mem_sortedUsedColors_iff U c).mpr h)
      have hcg : c ∈ relabelGaps U := (mem_relabelGaps_iff U c).mpr ⟨⟨hcs.1, hs ▸ hcs.2⟩, hc_nmem⟩
      have hidx_g := List.idxOf_lt_length_of_mem hcg
      have hidx_o : (relabelGaps U).idxOf c < (relabelOverflow U).length := by omega
      rw [List.getElem?_eq_getElem hidx_o, Option.getD_some]
      exact hsub ((mem_relabelOverflow_iff U _).mp (List.getElem_mem hidx_o)).1
    · simp only [hcs, ↓reduceIte]
      exact hc

theorem relabelColorInv_mem_Icc {U : Finset (UFan3 V E)} {μ : ℕ}
    (hsub : usedColors U ⊆ Finset.Icc 1 μ) {d : ℕ} (hd : d ∈ Finset.Icc 1 μ) :
    relabelColorInv U d ∈ Finset.Icc 1 μ := by
  have hs_le : (usedColors U).card ≤ μ := by
    calc (usedColors U).card ≤ (Finset.Icc 1 μ).card := Finset.card_le_card hsub
      _ = μ := by simp
  have hs : (sortedUsedColors U).length = (usedColors U).card := sortedUsedColors_length U
  have hlen := relabelOverflow_length_eq_relabelGaps_length U
  unfold relabelColorInv
  by_cases hds : 1 ≤ d ∧ d ≤ (sortedUsedColors U).length
  · have hlt : d - 1 < (sortedUsedColors U).length := by omega
    simp only [hds, and_self, ↓reduceIte, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact hsub ((mem_sortedUsedColors_iff U _).mp (List.getElem_mem hlt))
  · simp only [hds, ↓reduceIte]
    by_cases hdo : d ∈ relabelOverflow U
    · simp only [hdo, ↓reduceIte]
      have hidx_o := List.idxOf_lt_length_of_mem hdo
      have hidx_g : (relabelOverflow U).idxOf d < (relabelGaps U).length := by omega
      rw [List.getElem?_eq_getElem hidx_g, Option.getD_some]
      have hmem := (mem_relabelGaps_iff U _).mp (List.getElem_mem hidx_g)
      exact Finset.mem_Icc.mpr ⟨hmem.1.1, le_trans hmem.1.2 hs_le⟩
    · simp only [hdo, ↓reduceIte]
      exact hd

/-- `relabelColor U` fixes every color outside `usedColors U ∪ [1, |usedColors U|]`. -/
theorem relabelColor_eq_self_of_not_mem (U : Finset (UFan3 V E)) {c : ℕ}
    (h1 : c ∉ usedColors U) (h2 : ¬ (1 ≤ c ∧ c ≤ (usedColors U).card)) :
    relabelColor U c = c := by
  have hL : c ∉ sortedUsedColors U := fun h => h1 ((mem_sortedUsedColors_iff U c).mp h)
  have hs := sortedUsedColors_length U
  unfold relabelColor
  simp only [hL, ↓reduceIte, hs, h2]

theorem colorFreq_relabelUFans_relabelColor_antitone [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparable G μ χ U) {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂) (hd₂ : d₂ ≤ μ) :
    colorFreq (relabelUFans (relabelColor U) U) d₂ ≤
      colorFreq (relabelUFans (relabelColor U) U) d₁ := by
  have hsub := usedColors_subset_Icc hU
  have hinj : Set.InjOn (relabelColor U) (Finset.Icc 1 μ : Set ℕ) :=
    (relabelColor_injective U).injOn
  have hc₁ : relabelColorInv U d₁ ∈ Finset.Icc 1 μ :=
    relabelColorInv_mem_Icc hsub (Finset.mem_Icc.mpr ⟨hd₁, by omega⟩)
  have hc₂ : relabelColorInv U d₂ ∈ Finset.Icc 1 μ :=
    relabelColorInv_mem_Icc hsub (Finset.mem_Icc.mpr ⟨by omega, hd₂⟩)
  have heq₁ : colorFreq (relabelUFans (relabelColor U) U) d₁ =
      colorFreq U (relabelColorInv U d₁) := by
    have h := colorFreq_relabelUFans hU hinj hc₁
    rwa [relabelColor_relabelColorInv] at h
  have heq₂ : colorFreq (relabelUFans (relabelColor U) U) d₂ =
      colorFreq U (relabelColorInv U d₂) := by
    have h := colorFreq_relabelUFans hU hinj hc₂
    rwa [relabelColor_relabelColorInv] at h
  rw [heq₁, heq₂]
  by_cases h2s : d₂ ≤ (sortedUsedColors U).length
  · have h1s : d₁ ≤ (sortedUsedColors U).length := le_trans hle h2s
    have hlt₁ : d₁ - 1 < (sortedUsedColors U).length := by omega
    have hlt₂ : d₂ - 1 < (sortedUsedColors U).length := by omega
    have hi₁ : relabelColorInv U d₁ = (sortedUsedColors U)[d₁ - 1]'hlt₁ := by
      rw [relabelColorInv_of_le U ⟨hd₁, h1s⟩, List.getElem?_eq_getElem hlt₁, Option.getD_some]
    have hi₂ : relabelColorInv U d₂ = (sortedUsedColors U)[d₂ - 1]'hlt₂ := by
      rw [relabelColorInv_of_le U ⟨by omega, h2s⟩, List.getElem?_eq_getElem hlt₂, Option.getD_some]
    rw [hi₁, hi₂]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hpair : (sortedUsedColors U).Pairwise (freqLe U) :=
        Finset.pairwise_sort (usedColors U) (freqLe U)
      have hrel : freqLe U ((sortedUsedColors U)[d₁ - 1]'hlt₁)
          ((sortedUsedColors U)[d₂ - 1]'hlt₂) :=
        List.pairwise_iff_getElem.mp hpair (d₁ - 1) (d₂ - 1) hlt₁ hlt₂ (by omega)
      unfold freqLe at hrel
      omega
  · have hnot : relabelColorInv U d₂ ∉ usedColors U := by
      intro hmem
      have hmemL : relabelColorInv U d₂ ∈ sortedUsedColors U := (mem_sortedUsedColors_iff U _).mpr hmem
      have hπ : relabelColor U (relabelColorInv U d₂) =
          (sortedUsedColors U).idxOf (relabelColorInv U d₂) + 1 :=
        relabelColor_of_mem U hmemL
      rw [relabelColor_relabelColorInv] at hπ
      have hidx := List.idxOf_lt_length_of_mem hmemL
      omega
    rw [colorFreq_eq_zero_of_not_mem_usedColors hnot]
    exact Nat.zero_le _

/-! ### Prefix-average inequality and Claim 5.2 -/

/-- Exact sum of color frequencies: `∑_{c=1}^μ X_c = 2 |U|` for a separable collection of u-fans
(Claim 5.2, `amplify.tex:179`). -/
theorem sum_colorFreq_eq_two_mul_card [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U) :
    ∑ c ∈ Finset.Icc 1 μ, colorFreq U c = 2 * U.card := by
  have hsub := usedColors_subset_Icc hU.toIsSeparable
  have h1 : ∀ c, colorFreq U c = ∑ f ∈ U, if c ∈ f.type then 1 else 0 := fun c => by
    unfold colorFreq
    exact Finset.card_filter _ _
  calc ∑ c ∈ Finset.Icc 1 μ, colorFreq U c
      = ∑ c ∈ Finset.Icc 1 μ, ∑ f ∈ U, (if c ∈ f.type then 1 else 0) :=
        Finset.sum_congr rfl fun c _ => h1 c
    _ = ∑ f ∈ U, ∑ c ∈ Finset.Icc 1 μ, (if c ∈ f.type then 1 else 0) := Finset.sum_comm
    _ = ∑ f ∈ U, ((Finset.Icc 1 μ).filter fun c => c ∈ f.type).card := by
        refine Finset.sum_congr rfl fun f _ => (Finset.card_filter _ _).symm
    _ = ∑ f ∈ U, f.type.card := by
        refine Finset.sum_congr rfl fun f hf => congrArg Finset.card ?_
        ext c
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        intro hcf
        exact hsub (mem_usedColors_iff.mpr ⟨f, hf, hcf⟩)
    _ = ∑ _f ∈ U, 2 := Finset.sum_congr rfl fun f hf => (hU.mem_ufan f hf).card_type_eq_two
    _ = 2 * U.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Prefix-average / tail bound for an antitone sequence `f` on `1, …, μ`:
`μ * ∑_{c = q + 1}^μ f c ≤ (μ - q) * ∑_{c = 1}^μ f c` (Claim 5.2, `amplify.tex:182-183`). -/
theorem sum_Icc_tail_mul_le {f : ℕ → ℕ} {μ q : ℕ} (hq : q ≤ μ)
    (hanti : ∀ c₁ c₂, 1 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ μ → f c₂ ≤ f c₁) :
    μ * (∑ c ∈ Finset.Icc (q + 1) μ, f c) ≤ (μ - q) * (∑ c ∈ Finset.Icc 1 μ, f c) := by
  have hsplit : ∑ c ∈ Finset.Icc 1 μ, f c =
      (∑ c ∈ Finset.Icc 1 q, f c) + (∑ c ∈ Finset.Icc (q + 1) μ, f c) := by
    have hunion : Finset.Icc 1 μ = Finset.Icc 1 q ∪ Finset.Icc (q + 1) μ := by
      ext c
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 q) (Finset.Icc (q + 1) μ) := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      rw [Finset.mem_Icc] at h1 h2
      omega
    rw [hunion, Finset.sum_union hdisj]
  rw [hsplit]
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · rcases eq_or_lt_of_le hq with rfl | hqlt
    · simp
    · have hhead : q * f q ≤ ∑ c ∈ Finset.Icc 1 q, f c := by
        calc q * f q = ∑ _c ∈ Finset.Icc 1 q, f q := by simp
          _ ≤ ∑ c ∈ Finset.Icc 1 q, f c :=
            Finset.sum_le_sum fun c hc => by
              rw [Finset.mem_Icc] at hc
              exact hanti c q hc.1 hc.2 hq
      have htail : ∑ c ∈ Finset.Icc (q + 1) μ, f c ≤ (μ - q) * f q := by
        calc ∑ c ∈ Finset.Icc (q + 1) μ, f c
            ≤ ∑ _c ∈ Finset.Icc (q + 1) μ, f q :=
              Finset.sum_le_sum fun c hc => by
                rw [Finset.mem_Icc] at hc
                exact hanti q c (by omega) (by omega) hc.2
          _ = (μ - q) * f q := by
              rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
              congr 1; omega
      have hcross : q * (∑ c ∈ Finset.Icc (q + 1) μ, f c) ≤
          (μ - q) * (∑ c ∈ Finset.Icc 1 q, f c) := by
        calc q * (∑ c ∈ Finset.Icc (q + 1) μ, f c)
            ≤ q * ((μ - q) * f q) := Nat.mul_le_mul_left q htail
          _ = (μ - q) * (q * f q) := by ring
          _ ≤ (μ - q) * (∑ c ∈ Finset.Icc 1 q, f c) := Nat.mul_le_mul_left (μ - q) hhead
      have hμ_eq : μ = (μ - q) + q := by omega
      let S₁ := ∑ c ∈ Finset.Icc 1 q, f c
      let S₂ := ∑ c ∈ Finset.Icc (q + 1) μ, f c
      calc μ * S₂ = ((μ - q) + q) * S₂ := by rw [← hμ_eq]
        _ = (μ - q) * S₂ + q * S₂ := Nat.add_mul _ _ _
        _ ≤ (μ - q) * S₂ + (μ - q) * S₁ := Nat.add_le_add_left hcross _
        _ = (μ - q) * (S₁ + S₂) := by ring

/-- **Claim 5.2 (general antitone form, `lem:ignore last colors`, `amplify.tex:174-186`):**
For any separable collection `U` of u-fans whose color frequencies `X_c` are non-increasing on
`[1, μ]`, and any `1 ≤ η` with `10 * η ≤ μ`, at least `3|U|/5` u-fans in `U` have types in
`[q] × [q]` (`3 * U.card ≤ 5 * (activeFilter μ η U).card`). -/
theorem claim_5_2_of_antitone [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ η : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U)
    (hη : 1 ≤ η) (hμ : 10 * η ≤ μ)
    (hanti : ∀ c₁ c₂, 1 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ μ → colorFreq U c₂ ≤ colorFreq U c₁) :
    3 * U.card ≤ 5 * (activeFilter μ η U).card := by
  let q := activeColors μ η
  have hq_le : q ≤ μ := activeColors_le μ η
  have htail_mul := sum_Icc_tail_mul_le (f := colorFreq U) hq_le hanti
  rw [sum_colorFreq_eq_two_mul_card hU] at htail_mul
  -- `μ - q = μ % (2 * η) < 2 * η`, so `5 * (μ - q) ≤ 10 * η ≤ μ`.
  have hmod : μ - q < 2 * η := by
    have hdm := Nat.div_add_mod μ (2 * η)
    have hlt := Nat.mod_lt μ (show 0 < 2 * η by omega)
    have hq_eq : q = 2 * η * (μ / (2 * η)) := rfl
    omega
  have h5sub : 5 * (μ - q) ≤ μ := by omega
  have hμ_pos : 0 < μ := by omega
  have htail_bound : 5 * (∑ c ∈ Finset.Icc (q + 1) μ, colorFreq U c) ≤ 2 * U.card := by
    have h1 : μ * (5 * ∑ c ∈ Finset.Icc (q + 1) μ, colorFreq U c) ≤ μ * (2 * U.card) := by
      calc μ * (5 * ∑ c ∈ Finset.Icc (q + 1) μ, colorFreq U c)
          = 5 * (μ * ∑ c ∈ Finset.Icc (q + 1) μ, colorFreq U c) := by ring
        _ ≤ 5 * ((μ - q) * (2 * U.card)) := Nat.mul_le_mul_left 5 htail_mul
        _ = (5 * (μ - q)) * (2 * U.card) := by ring
        _ ≤ μ * (2 * U.card) := Nat.mul_le_mul_right (2 * U.card) h5sub
    exact Nat.le_of_mul_le_mul_left h1 hμ_pos
  -- Every u-fan not in `activeFilter μ η U` contributes at least `1` to the tail sum.
  let bad := U.filter fun f =>
    f.type ∉ colorTypes (Finset.Icc 1 q) (Finset.Icc 1 q)
  have hbad_le_tail : bad.card ≤ ∑ c ∈ Finset.Icc (q + 1) μ, colorFreq U c := by
    have h1 : ∀ c, colorFreq U c = ∑ f ∈ U, if c ∈ f.type then 1 else 0 := fun c => by
      unfold colorFreq
      exact Finset.card_filter _ _
    have htail_eq : ∑ c ∈ Finset.Icc (q + 1) μ, colorFreq U c =
        ∑ f ∈ U, ((Finset.Icc (q + 1) μ).filter fun c => c ∈ f.type).card := by
      calc ∑ c ∈ Finset.Icc (q + 1) μ, colorFreq U c
          = ∑ c ∈ Finset.Icc (q + 1) μ, ∑ f ∈ U, (if c ∈ f.type then 1 else 0) :=
            Finset.sum_congr rfl fun c _ => h1 c
        _ = ∑ f ∈ U, ∑ c ∈ Finset.Icc (q + 1) μ, (if c ∈ f.type then 1 else 0) := Finset.sum_comm
        _ = ∑ f ∈ U, ((Finset.Icc (q + 1) μ).filter fun c => c ∈ f.type).card := by
            refine Finset.sum_congr rfl fun f _ => (Finset.card_filter _ _).symm
    rw [htail_eq]
    have hbad_sub : bad ⊆ U := Finset.filter_subset _ _
    have hpos : ∀ f ∈ bad, 1 ≤ ((Finset.Icc (q + 1) μ).filter fun c => c ∈ f.type).card := by
      intro f hf
      rw [Finset.mem_filter] at hf
      have huf := hU.mem_ufan f hf.1
      have hc1 := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp huf.colorCenter_miss).1
      have hc2 := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp huf.colorLeaf₁_miss).1
      have hnot : ¬ (f.colorCenter ∈ Finset.Icc 1 q ∧ f.colorLeaf₁ ∈ Finset.Icc 1 q) := by
        intro hboth
        exact hf.2 (huf.type_mem_colorTypes_iff.mpr (Or.inl hboth))
      rw [Finset.one_le_card]
      by_cases h1q : f.colorCenter ≤ q
      · have h2q : q < f.colorLeaf₁ := by
          by_contra hle
          exact hnot ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hc1).1, h1q⟩,
                      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hc2).1, by omega⟩⟩
        refine ⟨f.colorLeaf₁, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hc2).2⟩, ?_⟩⟩
        rw [huf.type_eq]; simp
      · refine ⟨f.colorCenter, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hc1).2⟩, ?_⟩⟩
        rw [huf.type_eq]; simp
    calc bad.card = ∑ _f ∈ bad, 1 := by simp
      _ ≤ ∑ f ∈ bad, ((Finset.Icc (q + 1) μ).filter fun c => c ∈ f.type).card :=
          Finset.sum_le_sum hpos
      _ ≤ ∑ f ∈ U, ((Finset.Icc (q + 1) μ).filter fun c => c ∈ f.type).card :=
          Finset.sum_le_sum_of_subset hbad_sub
  have hpart : (activeFilter μ η U).card + bad.card = U.card := by
    have hunion : activeFilter μ η U ∪ bad = U := by
      ext f
      simp only [activeFilter, bad, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint (activeFilter μ η U) bad := by
      rw [Finset.disjoint_left]
      intro f h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

/-- **Claim 5.2** (`lem:ignore last colors`, Section 5.3, `amplify.tex:174-186`):
Relabeling `χ` and `U` by `π := relabelColor U` (which sorts only the occurring colors by
decreasing frequency and leaves all colors outside `usedColors U ∪ [1, |usedColors U|]` fixed)
and filtering to types in `[q] × [q]` yields:
1. a partial `μ`-coloring `χ'` with the exact same uncolored edges as `χ`,
2. a separable collection `U'` of u-fans with all types in `[q] × [q]`,
3. at least `3|U|/5` u-fans remaining (`3 * U.card ≤ 5 * U'.card`). -/
theorem claim_5_2 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ η : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hχ : G.IsPartialColoring μ χ) (hU : IsSeparableUFans G μ χ U)
    (hη : 1 ≤ η) (hμ : 10 * η ≤ μ) :
    let π := relabelColor U
    let χ' := relabelColoring π χ
    let U' := activeFilter μ η (relabelUFans π U)
    G.IsPartialColoring μ χ' ∧
    (∀ e ∈ G.edges, χ' e = none ↔ χ e = none) ∧
    IsSeparableUFans G μ χ' U' ∧
    TypesInActive μ η U' ∧
    3 * U.card ≤ 5 * U'.card := by
  let π := relabelColor U
  let χ' := relabelColoring π χ
  let U_rel := relabelUFans π U
  let U' := activeFilter μ η U_rel
  have hsub := usedColors_subset_Icc hU.toIsSeparable
  have hmap : ∀ c ∈ Finset.Icc 1 μ, π c ∈ Finset.Icc 1 μ := fun _ hc =>
    relabelColor_mem_Icc hsub hc
  have hinj : Set.InjOn π (Finset.Icc 1 μ : Set ℕ) := (relabelColor_injective U).injOn
  have hχ' : G.IsPartialColoring μ χ' := isPartialColoring_relabel hχ hmap hinj
  have hU_rel : IsSeparableUFans G μ χ' U_rel := hU.relabel hχ hmap hinj
  have hU' : IsSeparableUFans G μ χ' U' := hU_rel.subset (Finset.filter_subset _ _)
  have hanti : ∀ c₁ c₂, 1 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ μ →
      colorFreq U_rel c₂ ≤ colorFreq U_rel c₁ := fun _ _ h1 hle h2 =>
    colorFreq_relabelUFans_relabelColor_antitone hU.toIsSeparable h1 hle h2
  have hcard_rel : U_rel.card = U.card := card_relabelUFans hU.toIsSeparable hinj
  have h35 : 3 * U.card ≤ 5 * U'.card := by
    rw [← hcard_rel]
    exact claim_5_2_of_antitone hU_rel hη hμ hanti
  exact ⟨hχ', fun e _ => relabelColoring_eq_none_iff π χ e, hU',
    activeFilter_typesInActive μ η U_rel, h35⟩

end VizingDet
