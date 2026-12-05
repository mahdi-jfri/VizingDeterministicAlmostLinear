module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Vizing.Coloring.UComponent

/-!
# U-fans, damaged u-fans, color types, and separable collections (Section 3.2)

This file defines the core Section 3.2 (`prelim.tex`, lines 21–70) objects of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2):

* `UFan3 V E`: a u-fan tuple `f = (u, v, w, c_f(u), c_f(v), c_f(w))` carrying the identities of
  the two uncolored edges `edge₁` (between `center` and `leaf₁`) and `edge₂` (between `center` and
  `leaf₂`), and the three colors `colorCenter`, `colorLeaf₁`, `colorLeaf₂`. Unlike `Vizing.UFan`
  (which shares one color `β` between both leaves), `UFan3` stores separate colors for `leaf₁` and
  `leaf₂` so that damaged u-fans produced by `Flip` can be represented directly.
* `UFan3.colorAt` (`c_f(x)`), `UFan3.setColorAt`, `UFan3.edges`, `UFan3.vertices`, and `UFan3.type`
  (`τ(f) = {c_f(x) | x ∈ f}`).
* `colorTypes A B` (`A × B = {{α, β} | α ∈ A, β ∈ B}`), and `assignedColors3 U x` (`C_U(x)`).
* **Definition 3.1**: `IsDamagedUFan` (conditions 1 and 2 only, so every u-fan is a damaged u-fan)
  and `IsUFan` (conditions 1 to 3).
* **Definition 3.2**: `IsSeparable` (for a collection of `UFan3` whose members may be damaged, as
  required by Lemma 3.4 after `Flip`) and `IsSeparableUFans` (separable and every member is a
  u-fan, which is the input to the paper's algorithms and lemmas).
* `activateUFan3` (Section 3.2, "Activating U-Fans"): activates a u-fan on a partial coloring.
* Bridges `UFan3.ofUFan`, `UFan3.toUFan`, and `ofUComponents` between `Vizing.UFan` /
  `Vizing.UComponent` (from `VizingNearLinear`) and `UFan3`, preserving `IsUFan` and `IsSeparable`.
-/

@[expose] public section

namespace VizingDet

open Vizing

/-! ### U-fan tuples (Definition 3.1, Section 3.2) -/

/-- A u-fan tuple `f = (u, v, w, c_f(u), c_f(v), c_f(w))` (Definition 3.1, Section 3.2), carrying
the edge identities `edge₁` (between `center` and `leaf₁`) and `edge₂` (between `center` and
`leaf₂`), together with separate colors for the center and both leaves.

Unlike `Vizing.UFan` (from `VizingNearLinear`), which stores only two colors `α` and `β` (forcing
`c_f(v) = c_f(w)`), `UFan3` stores all three colors `c_f(u)`, `c_f(v)`, `c_f(w)` so that damaged
u-fans (where Condition 3 of Definition 3.1 may fail) belong to the same type. -/
structure UFan3 (V E : Type*) where
  center : V
  leaf₁ : V
  leaf₂ : V
  edge₁ : E
  edge₂ : E
  colorCenter : ℕ
  colorLeaf₁ : ℕ
  colorLeaf₂ : ℕ
  deriving DecidableEq

namespace UFan3

variable {V E : Type*}

/-- The available color `c_f(x)` that a u-fan `f = (u, v, w, c_f(u), c_f(v), c_f(w))` assigns to
vertex `x` (Section 3.2), returning `none` when `x ∉ {u, v, w}`. -/
def colorAt [DecidableEq V] (f : UFan3 V E) (x : V) : Option ℕ :=
  if x = f.center then some f.colorCenter
  else if x = f.leaf₁ then some f.colorLeaf₁
  else if x = f.leaf₂ then some f.colorLeaf₂
  else none

/-- Replace the color assigned to vertex `z` in `f` by `c`, leaving all other vertices (and edges)
unchanged. When `z ∉ f.vertices`, `f` is returned unchanged. -/
def setColorAt [DecidableEq V] (f : UFan3 V E) (z : V) (c : ℕ) : UFan3 V E where
  center := f.center
  leaf₁ := f.leaf₁
  leaf₂ := f.leaf₂
  edge₁ := f.edge₁
  edge₂ := f.edge₂
  colorCenter := if z = f.center then c else f.colorCenter
  colorLeaf₁ := if z = f.leaf₁ then c else f.colorLeaf₁
  colorLeaf₂ := if z = f.leaf₂ then c else f.colorLeaf₂

/-- The two edges `{edge₁, edge₂}` of a u-fan `f`. -/
def edges [DecidableEq E] (f : UFan3 V E) : Finset E :=
  {f.edge₁, f.edge₂}

/-- The three vertices `{u, v, w}` of a u-fan `f`. -/
def vertices [DecidableEq V] (f : UFan3 V E) : Finset V :=
  {f.center, f.leaf₁, f.leaf₂}

/-- **The type of a u-fan** `τ(f) := {c_f(x)}_{x ∈ f}` (Section 3.2, "Color Types").
For a (non-damaged) u-fan `|τ(f)| = 2`; for a damaged u-fan, `|τ(f)|` may be `1`, `2`, or `3`. -/
def type (f : UFan3 V E) : Finset ℕ :=
  {f.colorCenter, f.colorLeaf₁, f.colorLeaf₂}

/-- Embed a `Vizing.UFan` `(u, v, w, α, β)` into `UFan3` by setting `c_f(u) = α` and
`c_f(v) = c_f(w) = β`. -/
def ofUFan (f : Vizing.UFan V E) : UFan3 V E where
  center := f.center
  leaf₁ := f.leaf₁
  leaf₂ := f.leaf₂
  edge₁ := f.edge₁
  edge₂ := f.edge₂
  colorCenter := f.alpha
  colorLeaf₁ := f.beta
  colorLeaf₂ := f.beta

/-- Project a `UFan3` to a `Vizing.UFan` using `alpha := f.colorCenter` and `beta := f.colorLeaf₁`.
When `f` is a non-damaged u-fan (`f.colorLeaf₁ = f.colorLeaf₂`), `ofUFan (toUFan f) = f`. -/
def toUFan (f : UFan3 V E) : Vizing.UFan V E where
  center := f.center
  leaf₁ := f.leaf₁
  leaf₂ := f.leaf₂
  edge₁ := f.edge₁
  edge₂ := f.edge₂
  alpha := f.colorCenter
  beta := f.colorLeaf₁

/-! ### Basic properties of `UFan3` operations -/

@[simp]
theorem colorAt_center [DecidableEq V] (f : UFan3 V E) :
    f.colorAt f.center = some f.colorCenter := by
  simp [colorAt]

theorem colorAt_leaf₁ [DecidableEq V] {f : UFan3 V E} (h : f.center ≠ f.leaf₁) :
    f.colorAt f.leaf₁ = some f.colorLeaf₁ := by
  simp [colorAt, h.symm]

theorem colorAt_leaf₂ [DecidableEq V] {f : UFan3 V E} (h₁ : f.center ≠ f.leaf₂)
    (h₂ : f.leaf₁ ≠ f.leaf₂) : f.colorAt f.leaf₂ = some f.colorLeaf₂ := by
  simp [colorAt, h₁.symm, h₂.symm]

theorem colorAt_eq_none_of_not_mem [DecidableEq V] {f : UFan3 V E} {x : V}
    (hx : x ∉ f.vertices) : f.colorAt x = none := by
  simp only [vertices, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  simp [colorAt, hx.1, hx.2.1, hx.2.2]

theorem mem_vertices_of_colorAt_eq_some [DecidableEq V] {f : UFan3 V E} {x : V} {c : ℕ}
    (h : f.colorAt x = some c) : x ∈ f.vertices := by
  by_contra hx
  rw [colorAt_eq_none_of_not_mem hx] at h
  simp at h

theorem colorAt_isSome_iff [DecidableEq V] {f : UFan3 V E} {x : V} :
    (f.colorAt x).isSome ↔ x ∈ f.vertices := by
  simp only [colorAt, vertices, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : x = f.center
  · simp [h1]
  · by_cases h2 : x = f.leaf₁
    · subst h2; simp [h1]
    · by_cases h3 : x = f.leaf₂
      · subst h3; simp [h1, h2]
      · simp [h1, h2, h3]

@[simp]
theorem setColorAt_edges [DecidableEq V] [DecidableEq E] (f : UFan3 V E) (z : V) (c : ℕ) :
    (f.setColorAt z c).edges = f.edges := rfl

@[simp]
theorem setColorAt_vertices [DecidableEq V] (f : UFan3 V E) (z : V) (c : ℕ) :
    (f.setColorAt z c).vertices = f.vertices := rfl

theorem colorAt_setColorAt_self [DecidableEq V] {f : UFan3 V E} {z : V} (hz : z ∈ f.vertices)
    (c : ℕ) : (f.setColorAt z c).colorAt z = some c := by
  simp only [vertices, Finset.mem_insert, Finset.mem_singleton] at hz
  simp only [colorAt, setColorAt]
  rcases hz with rfl | rfl | rfl
  · simp
  · by_cases h : f.leaf₁ = f.center <;> simp [h]
  · by_cases h1 : f.leaf₂ = f.center
    · simp [h1]
    · by_cases h2 : f.leaf₂ = f.leaf₁
      · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]

theorem colorAt_setColorAt_of_ne [DecidableEq V] (f : UFan3 V E) {z x : V} (hxz : x ≠ z)
    (c : ℕ) : (f.setColorAt z c).colorAt x = f.colorAt x := by
  simp only [colorAt, setColorAt]
  by_cases h1 : x = f.center
  · subst h1; simp [hxz.symm]
  · by_cases h2 : x = f.leaf₁
    · subst h2; simp [h1, hxz.symm]
    · by_cases h3 : x = f.leaf₂
      · subst h3; simp [h1, h2, hxz.symm]
      · simp [h1, h2, h3]

theorem type_eq_pair {f : UFan3 V E} (h : f.colorLeaf₁ = f.colorLeaf₂) :
    f.type = {f.colorCenter, f.colorLeaf₁} := by
  ext c
  simp [type, h]

theorem type_eq_biUnion_colorAt [DecidableEq V] {f : UFan3 V E}
    (huv : f.center ≠ f.leaf₁) (huw : f.center ≠ f.leaf₂) (hvw : f.leaf₁ ≠ f.leaf₂) :
    f.type = f.vertices.biUnion fun x => (f.colorAt x).toFinset := by
  ext c
  simp only [type, vertices, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
    Option.mem_toFinset]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨f.center, Or.inl rfl, colorAt_center f⟩
    · exact ⟨f.leaf₁, Or.inr (Or.inl rfl), colorAt_leaf₁ huv⟩
    · exact ⟨f.leaf₂, Or.inr (Or.inr rfl), colorAt_leaf₂ huw hvw⟩
  · rintro ⟨x, rfl | rfl | rfl, hx⟩
    · rw [colorAt_center] at hx; exact Or.inl (Option.some.inj hx).symm
    · rw [colorAt_leaf₁ huv] at hx; exact Or.inr (Or.inl (Option.some.inj hx).symm)
    · rw [colorAt_leaf₂ huw hvw] at hx; exact Or.inr (Or.inr (Option.some.inj hx).symm)

theorem ofUFan_injective : Function.Injective (@ofUFan V E) := by
  intro f₁ f₂ h
  cases f₁; cases f₂
  simp only [ofUFan, UFan3.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩
  rfl

@[simp]
theorem toUFan_ofUFan (f : Vizing.UFan V E) : (ofUFan f).toUFan = f := by
  cases f; rfl

theorem ofUFan_toUFan {f : UFan3 V E} (h : f.colorLeaf₁ = f.colorLeaf₂) :
    ofUFan f.toUFan = f := by
  cases f
  simp only [ofUFan, toUFan, UFan3.mk.injEq] at h ⊢
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, h⟩

@[simp]
theorem colorAt_ofUFan [DecidableEq V] (f : Vizing.UFan V E) (x : V) :
    (ofUFan f).colorAt x = f.colorAt x := by
  simp only [colorAt, ofUFan, Vizing.UFan.colorAt]
  by_cases h1 : x = f.center
  · simp [h1]
  · by_cases h2 : x = f.leaf₁
    · simp [h2]
    · by_cases h3 : x = f.leaf₂ <;> simp [h2, h3]

theorem colorAt_toUFan [DecidableEq V] {f : UFan3 V E} (h : f.colorLeaf₁ = f.colorLeaf₂) (x : V) :
    f.toUFan.colorAt x = f.colorAt x := by
  rw [← colorAt_ofUFan, ofUFan_toUFan h]

@[simp]
theorem edges_ofUFan [DecidableEq E] (f : Vizing.UFan V E) :
    (ofUFan f).edges = f.edges := rfl

@[simp]
theorem edges_toUFan [DecidableEq E] (f : UFan3 V E) :
    f.toUFan.edges = f.edges := rfl

@[simp]
theorem vertices_ofUFan [DecidableEq V] (f : Vizing.UFan V E) :
    (ofUFan f).vertices = f.vertices := rfl

@[simp]
theorem vertices_toUFan [DecidableEq V] (f : UFan3 V E) :
    f.toUFan.vertices = f.vertices := rfl

end UFan3

/-! ### Color types `A × B` and assigned colors `C_U(x)` (Section 3.2) -/

/-- **Color types `A × B`** (Section 3.2, "Color Types"):
given subsets of colors `A, B`, the set of unordered pairs `{{α, β} | α ∈ A, β ∈ B}` with one
color in `A` and one color in `B`. -/
def colorTypes (A B : Finset ℕ) : Finset (Finset ℕ) :=
  (A ×ˢ B).image fun p => ({p.1, p.2} : Finset ℕ)

theorem mem_colorTypes {A B t : Finset ℕ} :
    t ∈ colorTypes A B ↔ ∃ α ∈ A, ∃ β ∈ B, t = {α, β} := by
  simp only [colorTypes, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨α, β, ⟨hα, hβ⟩, rfl⟩; exact ⟨α, hα, β, hβ, rfl⟩
  · rintro ⟨α, hα, β, hβ, rfl⟩; exact ⟨α, β, ⟨hα, hβ⟩, rfl⟩

theorem colorTypes_comm (A B : Finset ℕ) : colorTypes A B = colorTypes B A := by
  ext t
  simp only [mem_colorTypes]
  constructor
  · rintro ⟨α, hα, β, hβ, rfl⟩; exact ⟨β, hβ, α, hα, Finset.pair_comm α β⟩
  · rintro ⟨β, hβ, α, hα, rfl⟩; exact ⟨α, hα, β, hβ, Finset.pair_comm β α⟩

theorem colorTypes_mono {A₁ A₂ B₁ B₂ : Finset ℕ} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    colorTypes A₁ B₁ ⊆ colorTypes A₂ B₂ := by
  intro t ht
  rcases mem_colorTypes.mp ht with ⟨α, hα, β, hβ, rfl⟩
  exact mem_colorTypes.mpr ⟨α, hA hα, β, hB hβ, rfl⟩

/-- The set `C_U(x) := { c_f(x) | f ∈ U, x ∈ f }` of colors assigned to vertex `x` by the u-fans
in `U` (Definition 3.2, Section 3.2). -/
def assignedColors3 {V E : Type*} [DecidableEq V] (U : Finset (UFan3 V E)) (x : V) : Finset ℕ :=
  U.biUnion fun f => (f.colorAt x).toFinset

theorem mem_assignedColors3 {V E : Type*} [DecidableEq V] {U : Finset (UFan3 V E)}
    {x : V} {c : ℕ} : c ∈ assignedColors3 U x ↔ ∃ f ∈ U, f.colorAt x = some c := by
  simp [assignedColors3]

/-! ### Definition 3.1 (u-fan and damaged u-fan) and Definition 3.2 (separable collection) -/

variable {V E : Type*}

/-- **Damaged u-fan** (Section 3.2, after Definition 3.1):
a tuple `f = (u, v, w, c_f(u), c_f(v), c_f(w))` satisfying Definition 3.1 except Condition 3:
`u, v, w` are distinct vertices, `(u, v)` (`f.edge₁`) and `(u, w)` (`f.edge₂`) are uncolored edges
of `G`, and `c_f(u) ∈ miss_χ(u)`, `c_f(v) ∈ miss_χ(v)`, `c_f(w) ∈ miss_χ(w)`.
Every u-fan (`IsUFan`) is a damaged u-fan in this sense. -/
structure IsDamagedUFan [DecidableEq V] (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ)
    (f : UFan3 V E) : Prop where
  center_ne_leaf₁ : f.center ≠ f.leaf₁
  center_ne_leaf₂ : f.center ≠ f.leaf₂
  leaf₁_ne_leaf₂ : f.leaf₁ ≠ f.leaf₂
  edge₁_mem : f.edge₁ ∈ G.edges
  ends_edge₁ : G.ends f.edge₁ = s(f.center, f.leaf₁)
  uncolored_edge₁ : χ f.edge₁ = none
  edge₂_mem : f.edge₂ ∈ G.edges
  ends_edge₂ : G.ends f.edge₂ = s(f.center, f.leaf₂)
  uncolored_edge₂ : χ f.edge₂ = none
  colorCenter_miss : f.colorCenter ∈ G.miss μ χ f.center
  colorLeaf₁_miss : f.colorLeaf₁ ∈ G.miss μ χ f.leaf₁
  colorLeaf₂_miss : f.colorLeaf₂ ∈ G.miss μ χ f.leaf₂

/-- **Definition 3.1 (u-fan, Section 3.2, `def:u-fan`):**
a tuple `f = (u, v, w, c_f(u), c_f(v), c_f(w))` where `u, v, w` are distinct vertices and:
1. `(u, v)` and `(u, w)` are uncolored edges of `G`.
2. `c_f(u) ∈ miss_χ(u)`, `c_f(v) ∈ miss_χ(v)`, and `c_f(w) ∈ miss_χ(w)`.
3. `c_f(u) ≠ c_f(v)` and `c_f(v) = c_f(w)`. -/
structure IsUFan [DecidableEq V] (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ)
    (f : UFan3 V E) : Prop extends IsDamagedUFan G μ χ f where
  colorCenter_ne_leaf₁ : f.colorCenter ≠ f.colorLeaf₁
  colorLeaf₁_eq_leaf₂ : f.colorLeaf₁ = f.colorLeaf₂

theorem isDamagedUFan_iff [DecidableEq V] (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ)
    (f : UFan3 V E) :
    IsDamagedUFan G μ χ f ↔
      f.center ≠ f.leaf₁ ∧ f.center ≠ f.leaf₂ ∧ f.leaf₁ ≠ f.leaf₂ ∧
      f.edge₁ ∈ G.edges ∧ G.ends f.edge₁ = s(f.center, f.leaf₁) ∧ χ f.edge₁ = none ∧
      f.edge₂ ∈ G.edges ∧ G.ends f.edge₂ = s(f.center, f.leaf₂) ∧ χ f.edge₂ = none ∧
      f.colorCenter ∈ G.miss μ χ f.center ∧
      f.colorLeaf₁ ∈ G.miss μ χ f.leaf₁ ∧
      f.colorLeaf₂ ∈ G.miss μ χ f.leaf₂ := by
  constructor
  · intro h
    exact ⟨h.center_ne_leaf₁, h.center_ne_leaf₂, h.leaf₁_ne_leaf₂, h.edge₁_mem, h.ends_edge₁,
      h.uncolored_edge₁, h.edge₂_mem, h.ends_edge₂, h.uncolored_edge₂, h.colorCenter_miss,
      h.colorLeaf₁_miss, h.colorLeaf₂_miss⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem isUFan_iff [DecidableEq V] (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ)
    (f : UFan3 V E) :
    IsUFan G μ χ f ↔
      IsDamagedUFan G μ χ f ∧ f.colorCenter ≠ f.colorLeaf₁ ∧ f.colorLeaf₁ = f.colorLeaf₂ := by
  constructor
  · intro h; exact ⟨h.toIsDamagedUFan, h.colorCenter_ne_leaf₁, h.colorLeaf₁_eq_leaf₂⟩
  · rintro ⟨h, hne, heq⟩; exact ⟨h, hne, heq⟩

instance instDecidableIsDamagedUFan [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (μ : ℕ)
    (χ : E → Option ℕ) (f : UFan3 V E) : Decidable (IsDamagedUFan G μ χ f) :=
  decidable_of_iff _ (isDamagedUFan_iff G μ χ f).symm

instance instDecidableIsUFan [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (μ : ℕ)
    (χ : E → Option ℕ) (f : UFan3 V E) : Decidable (IsUFan G μ χ f) :=
  decidable_of_iff _ (isUFan_iff G μ χ f).symm

/-- **Definition 3.2 (Separable Collection, Section 3.2):**
a finite collection `U` of (possibly damaged) u-fans such that:
0. Every `f ∈ U` is a (possibly damaged) u-fan with respect to `χ` (`IsDamagedUFan`).
1. All u-fans in `U` are pairwise edge-disjoint.
2. For each `x ∈ V`, the colors in the multi-set `C_U(x) = {c_f(x) | f ∈ U, x ∈ f}` are distinct
   (distinct members of `U` never assign the same color to `x`).

Allowing damaged members matches Lemma 3.4 ("the collection `U` remains separable after applying
`Flip(P)`. Furthermore, this damages at most 2 u-fans") and Section 5 (which calls `Flip` across a
batch before removing damaged u-fans). Use `IsSeparableUFans` when every member is a u-fan. -/
structure IsSeparable [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (μ : ℕ)
    (χ : E → Option ℕ) (U : Finset (UFan3 V E)) : Prop where
  mem_damaged : ∀ f ∈ U, IsDamagedUFan G μ χ f
  edge_disjoint : ∀ f₁ ∈ U, ∀ f₂ ∈ U, f₁ ≠ f₂ → Disjoint f₁.edges f₂.edges
  color_inj : ∀ x : V, ∀ f₁ ∈ U, ∀ f₂ ∈ U, ∀ c : ℕ,
    f₁.colorAt x = some c → f₂.colorAt x = some c → f₁ = f₂

/-- A **separable collection of u-fans**: `U` is separable (`IsSeparable`) and every member of `U`
is a (non-damaged) u-fan (`IsUFan`, Definition 3.1). This is the standard input/output invariant of
the paper's lemmas (Lemmas 3.3, 4.1, 4.2, 4.3). -/
structure IsSeparableUFans [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (μ : ℕ)
    (χ : E → Option ℕ) (U : Finset (UFan3 V E)) : Prop extends IsSeparable G μ χ U where
  mem_ufan : ∀ f ∈ U, IsUFan G μ χ f

/-! ### Activating u-fans (Section 3.2, "Activating U-Fans") -/

/-- **Activating a u-fan** `f = (u, v, w, α, β, β)` (Section 3.2, "Activating U-Fans"):
if the maximal `{α, β}`-alternating path starting at `v` does not end at `u`, flip that path and
assign `χ(u, v) ← α`; otherwise flip the maximal `{α, β}`-alternating path starting at `w` and
assign `χ(u, w) ← α`. -/
noncomputable def activateUFan3 [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (μ : ℕ)
    (χ : E → Option ℕ) (f : UFan3 V E) : E → Option ℕ :=
  if G.maxAltPathEnd μ χ f.colorCenter f.colorLeaf₁ f.leaf₁ ≠ f.center then
    let P := G.maxAltPath μ χ f.colorCenter f.colorLeaf₁ f.leaf₁
    Function.update (flipPath χ f.colorCenter f.colorLeaf₁ P) f.edge₁ (some f.colorCenter)
  else
    let P := G.maxAltPath μ χ f.colorCenter f.colorLeaf₂ f.leaf₂
    Function.update (flipPath χ f.colorCenter f.colorLeaf₂ P) f.edge₂ (some f.colorCenter)

theorem activateUFan3_eq_activateUFan [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {f : UFan3 V E} (h : f.colorLeaf₁ = f.colorLeaf₂) :
    activateUFan3 G μ χ f = G.activateUFan μ χ f.toUFan := by
  simp only [activateUFan3, EdgeGraph.activateUFan, UFan3.toUFan, h]

/-! ### Basic lemmas on `IsDamagedUFan`, `IsUFan`, and types -/

theorem IsDamagedUFan.edge₁_ne_edge₂ [DecidableEq V] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {f : UFan3 V E} (hf : IsDamagedUFan G μ χ f) :
    f.edge₁ ≠ f.edge₂ := by
  intro heq
  have h := hf.ends_edge₁.symm.trans (heq ▸ hf.ends_edge₂)
  exact hf.leaf₁_ne_leaf₂ (Sym2.congr_right.mp h)

theorem IsDamagedUFan.colorAt_mem_miss [DecidableEq V] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {f : UFan3 V E} (hf : IsDamagedUFan G μ χ f) {x : V} {c : ℕ}
    (hc : f.colorAt x = some c) : c ∈ G.miss μ χ x := by
  simp only [UFan3.colorAt] at hc
  split_ifs at hc with h1 h2 h3
  · subst h1; simp only [Option.some.injEq] at hc; subst hc; exact hf.colorCenter_miss
  · subst h2; simp only [Option.some.injEq] at hc; subst hc; exact hf.colorLeaf₁_miss
  · subst h3; simp only [Option.some.injEq] at hc; subst hc; exact hf.colorLeaf₂_miss

theorem IsDamagedUFan.colorAt_mem_Icc [DecidableEq V] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {f : UFan3 V E} (hf : IsDamagedUFan G μ χ f) {x : V} {c : ℕ}
    (hc : f.colorAt x = some c) : c ∈ Finset.Icc 1 μ :=
  Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp (hf.colorAt_mem_miss hc)).1

theorem IsDamagedUFan.exists_uncolored_incident_of_colorAt [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {f : UFan3 V E}
    (hf : IsDamagedUFan G μ χ f) {x : V} {c : ℕ} (hc : f.colorAt x = some c) :
    ∃ e ∈ f.edges, e ∈ G.uncoloredIncident χ x := by
  simp only [UFan3.colorAt] at hc
  split_ifs at hc with h1 h2 h3
  · subst h1
    refine ⟨f.edge₁, by simp [UFan3.edges], EdgeGraph.mem_uncoloredIncident.mpr
      ⟨hf.edge₁_mem, by rw [hf.ends_edge₁]; exact Sym2.mem_mk_left _ _, hf.uncolored_edge₁⟩⟩
  · subst h2
    refine ⟨f.edge₁, by simp [UFan3.edges], EdgeGraph.mem_uncoloredIncident.mpr
      ⟨hf.edge₁_mem, by rw [hf.ends_edge₁]; exact Sym2.mem_mk_right _ _, hf.uncolored_edge₁⟩⟩
  · subst h3
    refine ⟨f.edge₂, by simp [UFan3.edges], EdgeGraph.mem_uncoloredIncident.mpr
      ⟨hf.edge₂_mem, by rw [hf.ends_edge₂]; exact Sym2.mem_mk_right _ _, hf.uncolored_edge₂⟩⟩

theorem IsDamagedUFan.eq_of_isSimple [DecidableEq V] {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {μ : ℕ} {χ : E → Option ℕ} {f₁ f₂ : UFan3 V E}
    (hf₁ : IsDamagedUFan G μ χ f₁) (hf₂ : IsDamagedUFan G μ χ f₂)
    (hc : f₁.center = f₂.center) (hl₁ : f₁.leaf₁ = f₂.leaf₁) (hl₂ : f₁.leaf₂ = f₂.leaf₂)
    (hcc : f₁.colorCenter = f₂.colorCenter) (hcl₁ : f₁.colorLeaf₁ = f₂.colorLeaf₁)
    (hcl₂ : f₁.colorLeaf₂ = f₂.colorLeaf₂) : f₁ = f₂ := by
  have he₁ : f₁.edge₁ = f₂.edge₁ :=
    hsimp _ hf₁.edge₁_mem _ hf₂.edge₁_mem (by rw [hf₁.ends_edge₁, hf₂.ends_edge₁, hc, hl₁])
  have he₂ : f₁.edge₂ = f₂.edge₂ :=
    hsimp _ hf₁.edge₂_mem _ hf₂.edge₂_mem (by rw [hf₁.ends_edge₂, hf₂.ends_edge₂, hc, hl₂])
  cases f₁; cases f₂
  simp only at hc hl₁ hl₂ hcc hcl₁ hcl₂ he₁ he₂
  subst hc; subst hl₁; subst hl₂; subst hcc; subst hcl₁; subst hcl₂; subst he₁; subst he₂; rfl

theorem IsUFan.type_eq [DecidableEq V] {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ}
    {f : UFan3 V E} (hf : IsUFan G μ χ f) :
    f.type = {f.colorCenter, f.colorLeaf₁} :=
  UFan3.type_eq_pair hf.colorLeaf₁_eq_leaf₂

/-- For any (non-damaged) u-fan `f`, its type `τ(f)` has cardinality `2` (Section 3.2). -/
theorem IsUFan.card_type_eq_two [DecidableEq V] {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ}
    {f : UFan3 V E} (hf : IsUFan G μ χ f) : f.type.card = 2 := by
  rw [hf.type_eq, Finset.card_pair hf.colorCenter_ne_leaf₁]

theorem IsUFan.type_mem_colorTypes_iff [DecidableEq V] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {f : UFan3 V E} (hf : IsUFan G μ χ f) {A B : Finset ℕ} :
    f.type ∈ colorTypes A B ↔
      (f.colorCenter ∈ A ∧ f.colorLeaf₁ ∈ B) ∨ (f.colorCenter ∈ B ∧ f.colorLeaf₁ ∈ A) := by
  rw [hf.type_eq, mem_colorTypes]
  constructor
  · rintro ⟨α, hα, β, hβ, heq⟩
    have h1 : f.colorCenter ∈ ({α, β} : Finset ℕ) := by
      rw [← heq]; simp
    have h2 : f.colorLeaf₁ ∈ ({α, β} : Finset ℕ) := by
      rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hf.colorCenter_ne_leaf₁
    · exact Or.inl ⟨h1 ▸ hα, h2 ▸ hβ⟩
    · exact Or.inr ⟨h1 ▸ hβ, h2 ▸ hα⟩
    · exact absurd (h1.trans h2.symm) hf.colorCenter_ne_leaf₁
  · rintro (⟨hA, hB⟩ | ⟨hB, hA⟩)
    · exact ⟨f.colorCenter, hA, f.colorLeaf₁, hB, rfl⟩
    · exact ⟨f.colorLeaf₁, hA, f.colorCenter, hB, Finset.pair_comm _ _⟩

theorem IsUFan.type_mem_colorTypes_self_iff [DecidableEq V] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {f : UFan3 V E} (hf : IsUFan G μ χ f) {A : Finset ℕ} :
    f.type ∈ colorTypes A A ↔ f.type ⊆ A := by
  rw [hf.type_mem_colorTypes_iff, or_self, hf.type_eq, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]

/-! ### Basic properties of `IsSeparable` and `IsSeparableUFans` -/

theorem IsSeparable.empty [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (μ : ℕ)
    (χ : E → Option ℕ) : IsSeparable G μ χ ∅ :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _),
   fun _ h => absurd h (Finset.notMem_empty _),
   fun _ _ h => absurd h (Finset.notMem_empty _)⟩

theorem IsSeparable.subset [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {U₁ U₂ : Finset (UFan3 V E)}
    (hU : IsSeparable G μ χ U₂) (hsub : U₁ ⊆ U₂) : IsSeparable G μ χ U₁ :=
  ⟨fun f hf => hU.mem_damaged f (hsub hf),
   fun f₁ hf₁ f₂ hf₂ => hU.edge_disjoint f₁ (hsub hf₁) f₂ (hsub hf₂),
   fun x f₁ hf₁ f₂ hf₂ => hU.color_inj x f₁ (hsub hf₁) f₂ (hsub hf₂)⟩

theorem IsSeparableUFans.empty [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (μ : ℕ)
    (χ : E → Option ℕ) : IsSeparableUFans G μ χ ∅ :=
  ⟨IsSeparable.empty G μ χ, fun _ h => absurd h (Finset.notMem_empty _)⟩

theorem IsSeparableUFans.subset [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {U₁ U₂ : Finset (UFan3 V E)}
    (hU : IsSeparableUFans G μ χ U₂) (hsub : U₁ ⊆ U₂) : IsSeparableUFans G μ χ U₁ :=
  ⟨hU.toIsSeparable.subset hsub, fun f hf => hU.mem_ufan f (hsub hf)⟩

/-- Filtering a separable collection to its non-damaged u-fans yields a separable collection of
u-fans (`IsSeparableUFans`). -/
theorem IsSeparable.filter_isUFan [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan3 V E)} (hU : IsSeparable G μ χ U) :
    IsSeparableUFans G μ χ (U.filter fun f => IsUFan G μ χ f) :=
  ⟨hU.subset (Finset.filter_subset _ _), fun _ hf => (Finset.mem_filter.mp hf).2⟩

/-! ### Bridges between `Vizing.UFan` / `Vizing.UComponent` and `UFan3` -/

theorem isUFan_ofUFan_iff [DecidableEq V] {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ}
    {f : Vizing.UFan V E} :
    IsUFan G μ χ (UFan3.ofUFan f) ↔ G.IsUFan μ χ f := by
  rw [isUFan_iff, isDamagedUFan_iff]
  simp only [UFan3.ofUFan, EdgeGraph.IsUFan, and_true]
  tauto

theorem isUFan_ofUFan [DecidableEq V] {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ}
    {f : Vizing.UFan V E} (hf : G.IsUFan μ χ f) :
    IsUFan G μ χ (UFan3.ofUFan f) :=
  isUFan_ofUFan_iff.mpr hf

theorem IsUFan.toUFan_isUFan [DecidableEq V] {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ}
    {f : UFan3 V E} (hf : IsUFan G μ χ f) :
    G.IsUFan μ χ f.toUFan := by
  rw [← isUFan_ofUFan_iff, UFan3.ofUFan_toUFan hf.colorLeaf₁_eq_leaf₂]
  exact hf

/-- Extract the u-fans from a `Vizing.UComponent` collection and map each `Vizing.UFan` to
`UFan3` via `UFan3.ofUFan`. -/
def ofUComponents [DecidableEq V] [DecidableEq E]
    (U : Finset (Vizing.UComponent V E)) : Finset (UFan3 V E) :=
  U.biUnion fun
    | .fan f => {UFan3.ofUFan f}
    | .edge _ => ∅

theorem mem_ofUComponents [DecidableEq V] [DecidableEq E] {U : Finset (Vizing.UComponent V E)}
    {f : UFan3 V E} :
    f ∈ ofUComponents U ↔ ∃ f₀ : Vizing.UFan V E, Vizing.UComponent.fan f₀ ∈ U ∧
      UFan3.ofUFan f₀ = f := by
  simp only [ofUComponents, Finset.mem_biUnion]
  constructor
  · rintro ⟨g, hgU, hfg⟩
    cases g with
    | fan f₀ =>
      simp only [Finset.mem_singleton] at hfg
      exact ⟨f₀, hgU, hfg.symm⟩
    | edge _ => simp at hfg
  · rintro ⟨f₀, hf₀U, rfl⟩
    exact ⟨.fan f₀, hf₀U, Finset.mem_singleton_self _⟩

/-- Mapping a separable collection of `Vizing.UComponent`s (ignoring any u-edges) via
`ofUComponents` produces a separable collection of `UFan3` u-fans (`IsSeparableUFans`). -/
theorem isSeparableUFans_ofUComponents [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {μ : ℕ} {χ : E → Option ℕ} {U : Finset (Vizing.UComponent V E)}
    (hU : G.IsSeparable μ χ U) :
    IsSeparableUFans G μ χ (ofUComponents U) := by
  have hmem : ∀ f ∈ ofUComponents U, IsUFan G μ χ f := by
    intro f hf
    obtain ⟨f₀, hf₀U, rfl⟩ := mem_ofUComponents.mp hf
    exact isUFan_ofUFan (hU.1 (.fan f₀) hf₀U)
  refine ⟨⟨fun f hf => (hmem f hf).toIsDamagedUFan, ?_, ?_⟩, hmem⟩
  · intro f₁ hf₁ f₂ hf₂ hne
    obtain ⟨g₁, hg₁U, rfl⟩ := mem_ofUComponents.mp hf₁
    obtain ⟨g₂, hg₂U, rfl⟩ := mem_ofUComponents.mp hf₂
    have hne' : Vizing.UComponent.fan g₁ ≠ Vizing.UComponent.fan g₂ := by
      intro h; exact hne (by injection h with h'; rw [h'])
    exact hU.2.1 (.fan g₁) hg₁U (.fan g₂) hg₂U hne'
  · intro x f₁ hf₁ f₂ hf₂ c hc₁ hc₂
    obtain ⟨g₁, hg₁U, rfl⟩ := mem_ofUComponents.mp hf₁
    obtain ⟨g₂, hg₂U, rfl⟩ := mem_ofUComponents.mp hf₂
    rw [UFan3.colorAt_ofUFan] at hc₁ hc₂
    have heq := hU.2.2 x (.fan g₁) hg₁U (.fan g₂) hg₂U c hc₁ hc₂
    injection heq with h'
    rw [h']

/-- If every element of `U : Finset (Vizing.UComponent V E)` is a `.fan`, then `ofUComponents U`
has the same cardinality as `U`. -/
theorem card_ofUComponents_eq [DecidableEq V] [DecidableEq E]
    {U : Finset (Vizing.UComponent V E)} (hfans : ∀ g ∈ U, ∃ f, g = .fan f) :
    (ofUComponents U).card = U.card := by
  symm
  refine Finset.card_bij
    (fun g hg =>
      match g, hg with
      | .fan f, _ => UFan3.ofUFan f
      | .edge e, hg => absurd (hfans (.edge e) hg) (by rintro ⟨_, h'⟩; cases h'))
    ?_ ?_ ?_
  · intro g hg
    obtain ⟨f, rfl⟩ := hfans g hg
    exact mem_ofUComponents.mpr ⟨f, hg, rfl⟩
  · intro g₁ hg₁ g₂ hg₂ heq
    obtain ⟨f₁, rfl⟩ := hfans g₁ hg₁
    obtain ⟨f₂, rfl⟩ := hfans g₂ hg₂
    dsimp only at heq
    rw [UFan3.ofUFan_injective heq]
  · intro f hf
    obtain ⟨f₀, hf₀U, rfl⟩ := mem_ofUComponents.mp hf
    exact ⟨.fan f₀, hf₀U, rfl⟩

/-- Mapping a separable collection of `UFan3` u-fans to `Vizing.UComponent.fan` via `UFan3.toUFan`
preserves separability (`Vizing.EdgeGraph.IsSeparable`). -/
theorem IsSeparableUFans.toUComponents_isSeparable [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparableUFans G μ χ U) :
    G.IsSeparable μ χ (U.image fun f => Vizing.UComponent.fan f.toUFan) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨f, hfU, rfl⟩ := Finset.mem_image.mp hg
    exact (hU.mem_ufan f hfU).toUFan_isUFan
  · intro g₁ hg₁ g₂ hg₂ hne
    obtain ⟨f₁, hf₁U, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨f₂, hf₂U, rfl⟩ := Finset.mem_image.mp hg₂
    have hne' : f₁ ≠ f₂ := fun h => hne (by rw [h])
    exact hU.edge_disjoint f₁ hf₁U f₂ hf₂U hne'
  · intro x g₁ hg₁ g₂ hg₂ c hc₁ hc₂
    obtain ⟨f₁, hf₁U, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨f₂, hf₂U, rfl⟩ := Finset.mem_image.mp hg₂
    simp only [Vizing.UComponent.colorAt] at hc₁ hc₂
    rw [UFan3.colorAt_toUFan (hU.mem_ufan f₁ hf₁U).colorLeaf₁_eq_leaf₂] at hc₁
    rw [UFan3.colorAt_toUFan (hU.mem_ufan f₂ hf₂U).colorLeaf₁_eq_leaf₂] at hc₂
    rw [hU.color_inj x f₁ hf₁U f₂ hf₂U c hc₁ hc₂]

end VizingDet
