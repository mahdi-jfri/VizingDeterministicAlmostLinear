module

public import VizingDet.Coloring.Activate

/-!
# Algorithm 1 (`Flip`) and Lemma 3.4 (Section 3.4)

This file formalizes Section 3.4 (`prelim.tex`, lines 91–123) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2):

* `swapNat`, `UFan3.swapColorAt`, and `flipUFan3`: updating the missing colors assigned by a u-fan
  at the endpoints `{x, y}` of an `{α, β}`-alternating path.
* **Algorithm 1 (`Flip`)** (`flipCollection`, `flip`): flips a maximal `{α, β}`-alternating path
  `P` with endpoints `x, y` and updates `c_f(z)` for every `z ∈ {x, y}` and `f ∈ U` with
  `c_f(z) ∈ {α, β}` to the other color in `{α, β}`.
* **Lemma 3.4 (`lemma_3_4`)**: for every maximal alternating path `P` and every separable
  collection `U` (whose members may already be damaged), `Flip(P)` preserves `IsPartialColoring`
  and `IsSeparable`, modifies at most `2` members of `U`, and damages at most `2` u-fans (members
  that were u-fans before the flip and are no longer u-fans after).
-/

@[expose] public section

namespace VizingDet

open Vizing

variable {V E : Type*}

/-! ### Swapping two colors on `ℕ` and on `UFan3` -/

/-- Swap colors `α` and `β`, leaving all other colors unchanged. -/
def swapNat (α β c : ℕ) : ℕ :=
  if c = α then β else if c = β then α else c

@[simp]
theorem swapNat_left (α β : ℕ) : swapNat α β α = β := by
  simp [swapNat]

theorem swapNat_right (α β : ℕ) : swapNat α β β = α := by
  by_cases h : β = α
  · subst h; simp [swapNat]
  · simp [swapNat, h]

theorem swapNat_of_ne {α β c : ℕ} (hα : c ≠ α) (hβ : c ≠ β) : swapNat α β c = c := by
  simp [swapNat, hα, hβ]

theorem swapNat_self (α c : ℕ) : swapNat α α c = c := by
  by_cases h : c = α
  · subst h; simp [swapNat]
  · simp [swapNat, h]

theorem swapNat_symm (α β c : ℕ) : swapNat α β c = swapNat β α c := by
  dsimp only [swapNat]
  by_cases h1 : c = α
  · subst h1; by_cases h2 : c = β <;> simp [h2]
  · by_cases h2 : c = β
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem swapNat_invol (α β c : ℕ) : swapNat α β (swapNat α β c) = c := by
  dsimp only [swapNat]
  by_cases h1 : c = α
  · subst h1; by_cases h2 : β = c <;> simp [h2]
  · by_cases h2 : c = β
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem swapNat_injective (α β : ℕ) : Function.Injective (swapNat α β) :=
  Function.LeftInverse.injective (swapNat_invol α β)

theorem swapColor_some_eq_some_swapNat (α β c : ℕ) :
    swapColor α β (some c) = some (swapNat α β c) := by
  dsimp only [swapColor, swapNat]
  split_ifs <;> rfl

namespace UFan3

/-- Swap the color assigned to vertex `z` in `f` between `α` and `β` (if `z ∈ f.vertices` and
`c_f(z) ∈ {α, β}`), leaving all other vertices and edges unchanged. -/
def swapColorAt [DecidableEq V] (f : UFan3 V E) (z : V) (α β : ℕ) : UFan3 V E where
  center := f.center
  leaf₁ := f.leaf₁
  leaf₂ := f.leaf₂
  edge₁ := f.edge₁
  edge₂ := f.edge₂
  colorCenter := if z = f.center then swapNat α β f.colorCenter else f.colorCenter
  colorLeaf₁ := if z = f.leaf₁ then swapNat α β f.colorLeaf₁ else f.colorLeaf₁
  colorLeaf₂ := if z = f.leaf₂ then swapNat α β f.colorLeaf₂ else f.colorLeaf₂

@[simp]
theorem swapColorAt_edges [DecidableEq V] [DecidableEq E] (f : UFan3 V E) (z : V) (α β : ℕ) :
    (f.swapColorAt z α β).edges = f.edges := rfl

@[simp]
theorem swapColorAt_vertices [DecidableEq V] (f : UFan3 V E) (z : V) (α β : ℕ) :
    (f.swapColorAt z α β).vertices = f.vertices := rfl

theorem swapColorAt_symm [DecidableEq V] (f : UFan3 V E) (z : V) (α β : ℕ) :
    f.swapColorAt z α β = f.swapColorAt z β α := by
  cases f
  simp only [swapColorAt, UFan3.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | exact swapNat_symm _ _ _ | rfl

theorem swapColorAt_invol [DecidableEq V] (f : UFan3 V E) (z : V) (α β : ℕ) :
    (f.swapColorAt z α β).swapColorAt z α β = f := by
  cases f
  simp only [swapColorAt, UFan3.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | exact swapNat_invol _ _ _ | rfl

theorem swapColorAt_comm [DecidableEq V] (f : UFan3 V E) (x y : V) (α β : ℕ) :
    (f.swapColorAt x α β).swapColorAt y α β = (f.swapColorAt y α β).swapColorAt x α β := by
  cases f
  simp only [swapColorAt, UFan3.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> rfl

theorem colorAt_swapColorAt_self [DecidableEq V] (f : UFan3 V E) (z : V) (α β : ℕ) :
    (f.swapColorAt z α β).colorAt z = swapColor α β (f.colorAt z) := by
  simp only [colorAt, swapColorAt]
  by_cases h1 : z = f.center
  · simp [h1, swapColor_some_eq_some_swapNat]
  · by_cases h2 : z = f.leaf₁
    · subst h2; simp [h1, swapColor_some_eq_some_swapNat]
    · by_cases h3 : z = f.leaf₂
      · subst h3; simp [h1, h2, swapColor_some_eq_some_swapNat]
      · simp [h1, h2, h3]

theorem colorAt_swapColorAt_of_ne [DecidableEq V] (f : UFan3 V E) {z x : V} (hxz : x ≠ z)
    (α β : ℕ) : (f.swapColorAt z α β).colorAt x = f.colorAt x := by
  simp only [colorAt, swapColorAt]
  by_cases h1 : x = f.center
  · subst h1; simp [hxz.symm]
  · by_cases h2 : x = f.leaf₁
    · subst h2; simp [h1, hxz.symm]
    · by_cases h3 : x = f.leaf₂
      · subst h3; simp [h1, h2, hxz.symm]
      · simp [h1, h2, h3]

theorem swapColorAt_eq_self_of_not_mem [DecidableEq V] {f : UFan3 V E} {z : V}
    (hz : z ∉ f.vertices) (α β : ℕ) : f.swapColorAt z α β = f := by
  simp only [vertices, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  cases f
  simp only [swapColorAt, UFan3.mk.injEq, true_and] at hz ⊢
  simp [hz.1, hz.2.1, hz.2.2]

theorem swapColorAt_eq_self_of_colorAt_ne [DecidableEq V] {f : UFan3 V E}
    (huv : f.center ≠ f.leaf₁) (huw : f.center ≠ f.leaf₂) (hvw : f.leaf₁ ≠ f.leaf₂)
    {z : V} {α β : ℕ} (hα : f.colorAt z ≠ some α) (hβ : f.colorAt z ≠ some β) :
    f.swapColorAt z α β = f := by
  by_cases hz1 : z = f.center
  · subst hz1
    rw [colorAt_center] at hα hβ
    have hα' : f.colorCenter ≠ α := fun h => hα (congrArg some h)
    have hβ' : f.colorCenter ≠ β := fun h => hβ (congrArg some h)
    cases f
    simp only [swapColorAt, UFan3.mk.injEq, true_and] at huv huw hα' hβ' ⊢
    simp [huv, huw, swapNat_of_ne hα' hβ']
  · by_cases hz2 : z = f.leaf₁
    · subst hz2
      rw [colorAt_leaf₁ huv] at hα hβ
      have hα' : f.colorLeaf₁ ≠ α := fun h => hα (congrArg some h)
      have hβ' : f.colorLeaf₁ ≠ β := fun h => hβ (congrArg some h)
      cases f
      simp only [swapColorAt, UFan3.mk.injEq, true_and] at huv hvw hα' hβ' ⊢
      simp [huv.symm, hvw, swapNat_of_ne hα' hβ']
    · by_cases hz3 : z = f.leaf₂
      · subst hz3
        rw [colorAt_leaf₂ huw hvw] at hα hβ
        have hα' : f.colorLeaf₂ ≠ α := fun h => hα (congrArg some h)
        have hβ' : f.colorLeaf₂ ≠ β := fun h => hβ (congrArg some h)
        cases f
        simp only [swapColorAt, UFan3.mk.injEq, true_and] at huw hvw hα' hβ' ⊢
        simp [huw.symm, hvw.symm, swapNat_of_ne hα' hβ']
      · exact swapColorAt_eq_self_of_not_mem (by simp [vertices, hz1, hz2, hz3]) α β

end UFan3

/-! ### Algorithm 1 (`Flip`) -/

/-- Update the assigned colors of a u-fan `f` at the set of endpoints `{x, y}` of an
`{α, β}`-alternating path: for each distinct `z ∈ {x, y}`, if `c_f(z) ∈ {α, β}`, replace `c_f(z)`
with the other color in `{α, β}`. -/
def flipUFan3 [DecidableEq V] (α β : ℕ) (x y : V) (f : UFan3 V E) : UFan3 V E :=
  if x = y then
    f.swapColorAt x α β
  else
    (f.swapColorAt x α β).swapColorAt y α β

@[simp]
theorem flipUFan3_edges [DecidableEq V] [DecidableEq E] (α β : ℕ) (x y : V) (f : UFan3 V E) :
    (flipUFan3 α β x y f).edges = f.edges := by
  unfold flipUFan3; split_ifs <;> rfl

@[simp]
theorem flipUFan3_vertices [DecidableEq V] (α β : ℕ) (x y : V) (f : UFan3 V E) :
    (flipUFan3 α β x y f).vertices = f.vertices := by
  unfold flipUFan3; split_ifs <;> rfl

theorem flipUFan3_symm [DecidableEq V] (α β : ℕ) (x y : V) (f : UFan3 V E) :
    flipUFan3 α β x y f = flipUFan3 β α x y f := by
  unfold flipUFan3
  split_ifs
  · exact f.swapColorAt_symm x α β
  · rw [f.swapColorAt_symm x α β, UFan3.swapColorAt_symm]

theorem flipUFan3_comm_ends [DecidableEq V] (α β : ℕ) (x y : V) (f : UFan3 V E) :
    flipUFan3 α β x y f = flipUFan3 α β y x f := by
  unfold flipUFan3
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp only [h, h', ↓reduceIte]
    exact f.swapColorAt_comm x y α β

theorem flipUFan3_invol [DecidableEq V] (α β : ℕ) (x y : V) (f : UFan3 V E) :
    flipUFan3 α β x y (flipUFan3 α β x y f) = f := by
  unfold flipUFan3
  split_ifs
  · exact f.swapColorAt_invol x α β
  · rw [UFan3.swapColorAt_comm _ x y, UFan3.swapColorAt_invol, UFan3.swapColorAt_invol]

theorem flipUFan3_injective [DecidableEq V] (α β : ℕ) (x y : V) :
    Function.Injective (flipUFan3 (E := E) α β x y) :=
  Function.LeftInverse.injective (flipUFan3_invol α β x y)

theorem colorAt_flipUFan3_of_mem [DecidableEq V] (α β : ℕ) (x y : V) (f : UFan3 V E)
    {z : V} (hz : z = x ∨ z = y) :
    (flipUFan3 α β x y f).colorAt z = swapColor α β (f.colorAt z) := by
  unfold flipUFan3
  by_cases hxy : x = y
  · subst hxy
    have hzx : z = x := hz.elim id id
    subst hzx
    simp only [↓reduceIte, UFan3.colorAt_swapColorAt_self]
  · simp only [hxy, ↓reduceIte]
    rcases hz with rfl | rfl
    · rw [UFan3.colorAt_swapColorAt_of_ne _ hxy, UFan3.colorAt_swapColorAt_self]
    · rw [UFan3.colorAt_swapColorAt_self, UFan3.colorAt_swapColorAt_of_ne _ (Ne.symm hxy)]

theorem colorAt_flipUFan3_of_ne [DecidableEq V] (α β : ℕ) (x y : V) (f : UFan3 V E)
    {z : V} (hzx : z ≠ x) (hzy : z ≠ y) :
    (flipUFan3 α β x y f).colorAt z = f.colorAt z := by
  unfold flipUFan3
  split_ifs
  · exact f.colorAt_swapColorAt_of_ne hzx α β
  · rw [UFan3.colorAt_swapColorAt_of_ne _ hzy, UFan3.colorAt_swapColorAt_of_ne _ hzx]

theorem flipUFan3_eq_self_of_not_mem [DecidableEq V] {α β : ℕ} {x y : V} {f : UFan3 V E}
    (hx : x ∉ f.vertices) (hy : y ∉ f.vertices) :
    flipUFan3 α β x y f = f := by
  unfold flipUFan3
  split_ifs
  · exact UFan3.swapColorAt_eq_self_of_not_mem hx α β
  · rw [UFan3.swapColorAt_eq_self_of_not_mem hx α β,
        UFan3.swapColorAt_eq_self_of_not_mem hy α β]

/-- The updated collection of (possibly damaged) u-fans after Algorithm 1 (`Flip`). -/
def flipCollection [DecidableEq V] [DecidableEq E] (α β : ℕ) (x y : V)
    (U : Finset (UFan3 V E)) : Finset (UFan3 V E) :=
  U.image (flipUFan3 α β x y)

/-- **Algorithm 1 (`Flip(P)`, Section 3.4, `alg:flip`):**
Given a partial coloring `χ`, a collection `U` of (possibly damaged) u-fans, colors `α, β`, and a
maximal `{α, β}`-alternating path `P` with endpoints `x` and `y`:
1. Flips the colors of `P` (`flipPath χ α β P`).
2. For each `z ∈ {x, y}` and each `f ∈ U` with `c_f(z) ∈ {α, β}`, replaces `c_f(z)` by the other
   color in `{α, β}` (`flipCollection α β x y U`).

When `P ≠ []`, at each endpoint `z ∈ {x, y}` only one of `α, β` is missing at `z`, so by
separability at most one `f ∈ U` has `c_f(z) ∈ {α, β}`. When `P = []` (`x = y`, both `α` and `β`
are missing at `x`), up to two u-fans in `U` can have `c_f(x) ∈ {α, β}` (one with `α` and one with
`β`); swapping both keeps `U` separable and still modifies (hence damages) at most `2` u-fans. -/
def flip [DecidableEq V] [DecidableEq E] (χ : E → Option ℕ) (U : Finset (UFan3 V E))
    (α β : ℕ) (x y : V) (P : List E) : (E → Option ℕ) × Finset (UFan3 V E) :=
  (flipPath χ α β P, flipCollection α β x y U)

@[simp]
theorem card_flipCollection [DecidableEq V] [DecidableEq E] (α β : ℕ) (x y : V)
    (U : Finset (UFan3 V E)) : (flipCollection α β x y U).card = U.card :=
  Finset.card_image_of_injective U (flipUFan3_injective α β x y)

theorem flipCollection_symm [DecidableEq V] [DecidableEq E] (α β : ℕ) (x y : V)
    (U : Finset (UFan3 V E)) :
    flipCollection α β x y U = flipCollection β α x y U := by
  ext f'
  simp only [flipCollection, Finset.mem_image]
  constructor <;> rintro ⟨f, hf, rfl⟩
  · exact ⟨f, hf, flipUFan3_symm α β x y f |>.symm⟩
  · exact ⟨f, hf, flipUFan3_symm α β x y f⟩

theorem flipCollection_comm_ends [DecidableEq V] [DecidableEq E] (α β : ℕ) (x y : V)
    (U : Finset (UFan3 V E)) :
    flipCollection α β x y U = flipCollection α β y x U := by
  ext f'
  simp only [flipCollection, Finset.mem_image]
  constructor <;> rintro ⟨f, hf, rfl⟩
  · exact ⟨f, hf, (flipUFan3_comm_ends α β x y f).symm⟩
  · exact ⟨f, hf, flipUFan3_comm_ends α β x y f⟩

theorem flipCollection_invol [DecidableEq V] [DecidableEq E] (α β : ℕ) (x y : V)
    (U : Finset (UFan3 V E)) :
    flipCollection α β x y (flipCollection α β x y U) = U := by
  ext f
  simp only [flipCollection, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨f₀, hf₀, rfl⟩, rfl⟩
    rwa [flipUFan3_invol]
  · intro hf
    exact ⟨flipUFan3 α β x y f, ⟨f, hf, rfl⟩, flipUFan3_invol α β x y f⟩

/-! ### Lemma 3.4 (`Flip` preserves separability and damages at most 2 u-fans) -/

/-- At an endpoint `z ∈ {x, y}` of a maximal `{α, β}`-alternating path `P`, swapping a color
`c ∈ miss_χ(z)` via `swapNat α β` yields a color in `miss_{flipPath χ α β P}(z)`. -/
private theorem swapNat_mem_miss_flipPath_of_end [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {α β : ℕ} {x y : V} {P : List E} (hP : G.IsMaxAltPathFrom μ χ α β x y P)
    {z : V} (hz : z = x ∨ z = y) {c : ℕ} (hc : c ∈ G.miss μ χ z) :
    swapNat α β c ∈ G.miss μ (flipPath χ α β P) z := by
  obtain ⟨hα, hβ⟩ := isMaxAltPathFrom_colors_mem_Icc hχ hP
  by_cases hnil : P = []
  · subst hnil
    have hxy := hP.1.1.eq_of_nil
    have hzx : z = x := hz.elim id (·.trans hxy.symm)
    subst hzx
    have hm := hP.2.1 rfl
    simp only [flipPath_nil]
    dsimp only [swapNat]
    split_ifs
    · exact hm.2
    · exact hm.1
    · exact hc
  · by_cases hcα : c = α
    · subst hcα
      rw [swapNat_left]
      rcases hz with rfl | rfl
      · exact hP.miss_flipPath_start_mem_right hχ hβ hc
      · rw [← flipPath_reverse]
        exact hP.reverse.miss_flipPath_start_mem_right hχ hβ hc
    · by_cases hcβ : c = β
      · subst hcβ
        rw [swapNat_right]
        rcases hz with rfl | rfl
        · exact hP.miss_flipPath_start_mem_left hχ hα hc
        · rw [← flipPath_reverse]
          exact hP.reverse.miss_flipPath_start_mem_left hχ hα hc
      · rw [swapNat_of_ne hcα hcβ]
        by_contra hnot
        obtain ⟨_, _, hcab⟩ := hP.mem_sdiff_miss_flipPath hχ hα hβ hc hnot
        exact hcab.elim hcα hcβ

/-- `flipUFan3` preserves `IsDamagedUFan` when `P` is a maximal `{α, β}`-alternating path
between `x` and `y`. -/
theorem IsDamagedUFan.flip [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {α β : ℕ} {x y : V} {P : List E} (hP : G.IsMaxAltPathFrom μ χ α β x y P)
    {f : UFan3 V E} (hf : IsDamagedUFan G μ χ f) :
    IsDamagedUFan G μ (flipPath χ α β P) (flipUFan3 α β x y f) := by
  let f' := flipUFan3 α β x y f
  have hmiss : ∀ z c', f'.colorAt z = some c' → c' ∈ G.miss μ (flipPath χ α β P) z := by
    intro z c' hc'
    by_cases hz : z = x ∨ z = y
    · rw [colorAt_flipUFan3_of_mem α β x y f hz] at hc'
      rcases Option.eq_none_or_eq_some (f.colorAt z) with hnone | ⟨c, hc⟩
      · rw [hnone] at hc'; simp at hc'
      · rw [hc, swapColor_some_eq_some_swapNat, Option.some.injEq] at hc'
        subst hc'
        exact swapNat_mem_miss_flipPath_of_end hχ hP hz (hf.colorAt_mem_miss hc)
    · push Not at hz
      rw [colorAt_flipUFan3_of_ne α β x y f hz.1 hz.2] at hc'
      rw [hP.miss_flipPath_of_ne hz.1 hz.2]
      exact hf.colorAt_mem_miss hc'
  have hcen : f'.center = f.center := by unfold f' flipUFan3; split_ifs <;> rfl
  have hl₁ : f'.leaf₁ = f.leaf₁ := by unfold f' flipUFan3; split_ifs <;> rfl
  have hl₂ : f'.leaf₂ = f.leaf₂ := by unfold f' flipUFan3; split_ifs <;> rfl
  have he₁ : f'.edge₁ = f.edge₁ := by unfold f' flipUFan3; split_ifs <;> rfl
  have he₂ : f'.edge₂ = f.edge₂ := by unfold f' flipUFan3; split_ifs <;> rfl
  have huv' : f'.center ≠ f'.leaf₁ := by rw [hcen, hl₁]; exact hf.center_ne_leaf₁
  have huw' : f'.center ≠ f'.leaf₂ := by rw [hcen, hl₂]; exact hf.center_ne_leaf₂
  have hvw' : f'.leaf₁ ≠ f'.leaf₂ := by rw [hl₁, hl₂]; exact hf.leaf₁_ne_leaf₂
  exact {
    center_ne_leaf₁ := huv'
    center_ne_leaf₂ := huw'
    leaf₁_ne_leaf₂ := hvw'
    edge₁_mem := he₁ ▸ hf.edge₁_mem
    ends_edge₁ := by rw [he₁, hcen, hl₁]; exact hf.ends_edge₁
    uncolored_edge₁ := by rw [he₁, flipPath_eq_none_iff]; exact hf.uncolored_edge₁
    edge₂_mem := he₂ ▸ hf.edge₂_mem
    ends_edge₂ := by rw [he₂, hcen, hl₂]; exact hf.ends_edge₂
    uncolored_edge₂ := by rw [he₂, flipPath_eq_none_iff]; exact hf.uncolored_edge₂
    colorCenter_miss := hmiss f'.center f'.colorCenter (UFan3.colorAt_center f')
    colorLeaf₁_miss := hmiss f'.leaf₁ f'.colorLeaf₁ (UFan3.colorAt_leaf₁ huv')
    colorLeaf₂_miss := hmiss f'.leaf₂ f'.colorLeaf₂ (UFan3.colorAt_leaf₂ huw' hvw')
  }

/-- `Flip` preserves `IsSeparable` (even when members of `U` are already damaged). -/
theorem IsSeparable.flip [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U : Finset (UFan3 V E)} (hU : IsSeparable G μ χ U)
    {α β : ℕ} {x y : V} {P : List E} (hP : G.IsMaxAltPathFrom μ χ α β x y P) :
    IsSeparable G μ (flipPath χ α β P) (flipCollection α β x y U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f' hf'
    obtain ⟨f, hfU, rfl⟩ := Finset.mem_image.mp hf'
    exact (hU.mem_damaged f hfU).flip hχ hP
  · intro f₁' hf₁' f₂' hf₂' hne
    obtain ⟨f₁, hf₁U, rfl⟩ := Finset.mem_image.mp hf₁'
    obtain ⟨f₂, hf₂U, rfl⟩ := Finset.mem_image.mp hf₂'
    have hne' : f₁ ≠ f₂ := fun h => hne (by rw [h])
    simpa only [flipUFan3_edges] using hU.edge_disjoint f₁ hf₁U f₂ hf₂U hne'
  · intro z f₁' hf₁' f₂' hf₂' c hc₁ hc₂
    obtain ⟨f₁, hf₁U, rfl⟩ := Finset.mem_image.mp hf₁'
    obtain ⟨f₂, hf₂U, rfl⟩ := Finset.mem_image.mp hf₂'
    by_cases hz : z = x ∨ z = y
    · rw [colorAt_flipUFan3_of_mem α β x y f₁ hz] at hc₁
      rw [colorAt_flipUFan3_of_mem α β x y f₂ hz] at hc₂
      have h1 : f₁.colorAt z = some (swapNat α β c) := by
        rw [← swapColor_invol α β (f₁.colorAt z), hc₁, swapColor_some_eq_some_swapNat]
      have h2 : f₂.colorAt z = some (swapNat α β c) := by
        rw [← swapColor_invol α β (f₂.colorAt z), hc₂, swapColor_some_eq_some_swapNat]
      rw [hU.color_inj z f₁ hf₁U f₂ hf₂U (swapNat α β c) h1 h2]
    · push Not at hz
      rw [colorAt_flipUFan3_of_ne α β x y f₁ hz.1 hz.2] at hc₁
      rw [colorAt_flipUFan3_of_ne α β x y f₂ hz.1 hz.2] at hc₂
      rw [hU.color_inj z f₁ hf₁U f₂ hf₂U c hc₁ hc₂]

/-- Helper: at an endpoint `z` of a non-empty maximal `{α, β}`-alternating path, at most one
member of a separable collection `U` assigns `α` or `β` to `z`. -/
private theorem card_filter_colorAt_ab_le_one [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparable G μ χ U) {α β : ℕ} {z y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom μ χ α β z y P) (hne : P ≠ []) :
    (U.filter fun f => f.colorAt z = some α ∨ f.colorAt z = some β).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro f₁ hf₁ f₂ hf₂
  rw [Finset.mem_filter] at hf₁ hf₂
  rcases (hP.2.2 hne).1 with hαz | hβz
  · have hβ_not : β ∉ G.miss μ χ z := (hP.first_altColors_of_miss hαz hne).2
    have hc₁ : f₁.colorAt z = some α :=
      hf₁.2.resolve_right fun h => hβ_not ((hU.mem_damaged f₁ hf₁.1).colorAt_mem_miss h)
    have hc₂ : f₂.colorAt z = some α :=
      hf₂.2.resolve_right fun h => hβ_not ((hU.mem_damaged f₂ hf₂.1).colorAt_mem_miss h)
    exact hU.color_inj z f₁ hf₁.1 f₂ hf₂.1 α hc₁ hc₂
  · have hα_not : α ∉ G.miss μ χ z := (hP.symm.first_altColors_of_miss hβz hne).2
    have hc₁ : f₁.colorAt z = some β :=
      hf₁.2.resolve_left fun h => hα_not ((hU.mem_damaged f₁ hf₁.1).colorAt_mem_miss h)
    have hc₂ : f₂.colorAt z = some β :=
      hf₂.2.resolve_left fun h => hα_not ((hU.mem_damaged f₂ hf₂.1).colorAt_mem_miss h)
    exact hU.color_inj z f₁ hf₁.1 f₂ hf₂.1 β hc₁ hc₂

/-- At most `2` members of a separable collection `U` are modified by `Flip(P)`. -/
theorem card_modified_by_flip_le_two [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparable G μ χ U) {α β : ℕ} {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom μ χ α β x y P) :
    (U.filter fun f => flipUFan3 α β x y f ≠ f).card ≤ 2 := by
  by_cases hnil : P = []
  · subst hnil
    have hxy := hP.1.1.eq_of_nil
    subst hxy
    let Sα := U.filter fun f => f.colorAt x = some α
    let Sβ := U.filter fun f => f.colorAt x = some β
    have hsub : (U.filter fun f => flipUFan3 α β x x f ≠ f) ⊆ Sα ∪ Sβ := by
      intro f hf
      rw [Finset.mem_filter] at hf
      rw [Finset.mem_union]
      by_contra hnot
      rw [not_or] at hnot
      have hα : f.colorAt x ≠ some α := fun h => hnot.1 (Finset.mem_filter.mpr ⟨hf.1, h⟩)
      have hβ : f.colorAt x ≠ some β := fun h => hnot.2 (Finset.mem_filter.mpr ⟨hf.1, h⟩)
      have hd := hU.mem_damaged f hf.1
      have heq : flipUFan3 α β x x f = f := by
        simp only [flipUFan3, ↓reduceIte]
        exact UFan3.swapColorAt_eq_self_of_colorAt_ne
          hd.center_ne_leaf₁ hd.center_ne_leaf₂ hd.leaf₁_ne_leaf₂ hα hβ
      exact hf.2 heq
    have hα_le : Sα.card ≤ 1 := Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ => by
      rw [Finset.mem_filter] at hf₁ hf₂
      exact hU.color_inj x f₁ hf₁.1 f₂ hf₂.1 α hf₁.2 hf₂.2
    have hβ_le : Sβ.card ≤ 1 := Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ => by
      rw [Finset.mem_filter] at hf₁ hf₂
      exact hU.color_inj x f₁ hf₁.1 f₂ hf₂.1 β hf₁.2 hf₂.2
    calc (U.filter fun f => flipUFan3 α β x x f ≠ f).card
        ≤ (Sα ∪ Sβ).card := Finset.card_le_card hsub
      _ ≤ Sα.card + Sβ.card := Finset.card_union_le Sα Sβ
      _ ≤ 1 + 1 := Nat.add_le_add hα_le hβ_le
      _ = 2 := rfl
  · have hxy : x ≠ y := hP.1.1.ne_of_ne_nil hnil
    let Sx := U.filter fun f => f.colorAt x = some α ∨ f.colorAt x = some β
    let Sy := U.filter fun f => f.colorAt y = some α ∨ f.colorAt y = some β
    have hsub : (U.filter fun f => flipUFan3 α β x y f ≠ f) ⊆ Sx ∪ Sy := by
      intro f hf
      rw [Finset.mem_filter] at hf
      rw [Finset.mem_union]
      by_contra hnot
      rw [not_or] at hnot
      have hx : f.colorAt x ≠ some α ∧ f.colorAt x ≠ some β := by
        constructor <;> intro h <;> exact hnot.1 (Finset.mem_filter.mpr ⟨hf.1, by simp [h]⟩)
      have hy : f.colorAt y ≠ some α ∧ f.colorAt y ≠ some β := by
        constructor <;> intro h <;> exact hnot.2 (Finset.mem_filter.mpr ⟨hf.1, by simp [h]⟩)
      have hd := hU.mem_damaged f hf.1
      have heq : flipUFan3 α β x y f = f := by
        simp only [flipUFan3, hxy, ↓reduceIte]
        rw [UFan3.swapColorAt_eq_self_of_colorAt_ne
              hd.center_ne_leaf₁ hd.center_ne_leaf₂ hd.leaf₁_ne_leaf₂ hx.1 hx.2,
            UFan3.swapColorAt_eq_self_of_colorAt_ne
              hd.center_ne_leaf₁ hd.center_ne_leaf₂ hd.leaf₁_ne_leaf₂ hy.1 hy.2]
      exact hf.2 heq
    have hx_le : Sx.card ≤ 1 := card_filter_colorAt_ab_le_one hU hP hnil
    have hy_le : Sy.card ≤ 1 := card_filter_colorAt_ab_le_one hU hP.reverse (by simp [hnil])
    calc (U.filter fun f => flipUFan3 α β x y f ≠ f).card
        ≤ (Sx ∪ Sy).card := Finset.card_le_card hsub
      _ ≤ Sx.card + Sy.card := Finset.card_union_le Sx Sy
      _ ≤ 1 + 1 := Nat.add_le_add hx_le hy_le
      _ = 2 := rfl

/-- **Lemma 3.4** (Section 3.4, [ABBC2025, Lemma 5.4]):
For any maximal `{α, β}`-alternating path `P` with endpoints `x, y` and any separable collection
`U` (whose members may already be damaged), applying `Flip(P)`:
1. keeps `χ'` a proper partial `μ`-edge coloring,
2. keeps the updated collection `U'` separable (`IsSeparable`),
3. modifies at most `2` members of `U`, and
4. damages at most `2` u-fans (members `f ∈ U` that were u-fans under `χ` and whose updated tuple
   `flipUFan3 α β x y f` is no longer a u-fan under `χ'`). -/
theorem lemma_3_4 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U : Finset (UFan3 V E)} (hU : IsSeparable G μ χ U)
    {α β : ℕ} {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom μ χ α β x y P) :
    let res := flip χ U α β x y P
    G.IsPartialColoring μ res.1 ∧
    IsSeparable G μ res.1 res.2 ∧
    (U.filter fun f => flipUFan3 α β x y f ≠ f).card ≤ 2 ∧
    (U.filter fun f => IsUFan G μ χ f ∧ ¬ IsUFan G μ res.1 (flipUFan3 α β x y f)).card ≤ 2 := by
  obtain ⟨hα, hβ⟩ := isMaxAltPathFrom_colors_mem_Icc hχ hP
  have hχ' : G.IsPartialColoring μ (flipPath χ α β P) :=
    hP.flipPath_isPartialColoring hχ hα hβ
  have hsep' : IsSeparable G μ (flipPath χ α β P) (flipCollection α β x y U) :=
    hU.flip hχ hP
  have hmod : (U.filter fun f => flipUFan3 α β x y f ≠ f).card ≤ 2 :=
    card_modified_by_flip_le_two hU hP
  have hdmg_sub :
      (U.filter fun f =>
          IsUFan G μ χ f ∧ ¬ IsUFan G μ (flipPath χ α β P) (flipUFan3 α β x y f)) ⊆
      (U.filter fun f => flipUFan3 α β x y f ≠ f) := by
    intro f hf
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨hf.1, fun heq => hf.2.2 ?_⟩
    have hd' : IsDamagedUFan G μ (flipPath χ α β P) (flipUFan3 α β x y f) :=
      (hU.mem_damaged f hf.1).flip hχ hP
    rw [heq] at hd' ⊢
    exact ⟨hd', hf.2.1.colorCenter_ne_leaf₁, hf.2.1.colorLeaf₁_eq_leaf₂⟩
  exact ⟨hχ', hsep', hmod, le_trans (Finset.card_le_card hdmg_sub) hmod⟩

/-- Corollary of Lemma 3.4: applying `Flip(P)` to a separable collection `U` reduces the number of
non-damaged u-fans by at most `2`. -/
theorem lemma_3_4_card_ufans [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U : Finset (UFan3 V E)} (hU : IsSeparable G μ χ U)
    {α β : ℕ} {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom μ χ α β x y P) :
    let res := flip χ U α β x y P
    (U.filter fun f => IsUFan G μ χ f).card ≤
      (res.2.filter fun f' => IsUFan G μ res.1 f').card + 2 := by
  have h34 := lemma_3_4 hχ hU hP
  let χ' := flipPath χ α β P
  let U' := flipCollection α β x y U
  let kept := U.filter fun f => IsUFan G μ χ' (flipUFan3 α β x y f)
  let dmg := U.filter fun f => IsUFan G μ χ f ∧ ¬ IsUFan G μ χ' (flipUFan3 α β x y f)
  have hsub : (U.filter fun f => IsUFan G μ χ f) ⊆ kept ∪ dmg := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [Finset.mem_union]
    by_cases h' : IsUFan G μ χ' (flipUFan3 α β x y f)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hf.1, h'⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hf.1, hf.2, h'⟩)
  have hkept_eq : (U'.filter fun f' => IsUFan G μ χ' f') = kept.image (flipUFan3 α β x y) := by
    ext f'
    simp only [U', kept, flipCollection, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨f, hfU, rfl⟩, huf⟩
      exact ⟨f, ⟨hfU, huf⟩, rfl⟩
    · rintro ⟨f, ⟨hfU, huf⟩, rfl⟩
      exact ⟨⟨f, hfU, rfl⟩, huf⟩
  have hkept_card : kept.card = (U'.filter fun f' => IsUFan G μ χ' f').card := by
    rw [hkept_eq, Finset.card_image_of_injective _ (flipUFan3_injective α β x y)]
  calc (U.filter fun f => IsUFan G μ χ f).card
      ≤ (kept ∪ dmg).card := Finset.card_le_card hsub
    _ ≤ kept.card + dmg.card := Finset.card_union_le kept dmg
    _ ≤ (U'.filter fun f' => IsUFan G μ χ' f').card + 2 := by
        rw [hkept_card]; exact Nat.add_le_add_left h34.2.2.2 _

/-- Special case of Lemma 3.4 when every member of `U` starts out as a u-fan
(`IsSeparableUFans`): at most `2` members of the resulting collection `U'` fail `IsUFan`. -/
theorem lemma_3_4_of_isSeparableUFans [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U)
    {α β : ℕ} {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom μ χ α β x y P) :
    let res := flip χ U α β x y P
    (res.2.filter fun f' => ¬ IsUFan G μ res.1 f').card ≤ 2 := by
  have h34 := lemma_3_4 hχ hU.toIsSeparable hP
  let χ' := flipPath χ α β P
  let U' := flipCollection α β x y U
  let dmg := U.filter fun f => IsUFan G μ χ f ∧ ¬ IsUFan G μ χ' (flipUFan3 α β x y f)
  have heq : (U'.filter fun f' => ¬ IsUFan G μ χ' f') = dmg.image (flipUFan3 α β x y) := by
    ext f'
    simp only [U', dmg, flipCollection, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨f, hfU, rfl⟩, hnot⟩
      exact ⟨f, ⟨hfU, hU.mem_ufan f hfU, hnot⟩, rfl⟩
    · rintro ⟨f, ⟨hfU, _, hnot⟩, rfl⟩
      exact ⟨⟨f, hfU, rfl⟩, hnot⟩
  show (U'.filter fun f' => ¬ IsUFan G μ χ' f').card ≤ 2
  rw [heq, Finset.card_image_of_injective _ (flipUFan3_injective α β x y)]
  exact h34.2.2.2

end VizingDet
