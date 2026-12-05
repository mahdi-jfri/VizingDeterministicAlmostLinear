module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import VizingDet.Coloring.UFan

/-!
# Shared model interfaces for Lemmas 4.1, 4.2, and 4.3 (Section 4)

This file defines the shared result types, model signatures, per-call postconditions, and
mathematical specifications of the three Section 4 subroutines (`mainalg.tex`, lines 13–55) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2):

* **Lemma 4.1 (`Sparsify-Types`, `lem:key`)**: `SparsifyResult`, `SparsifyModel`, `SparsifyPost`,
  and `Lemma41Statement`.
* **Lemma 4.2 (`Color-Small`, `lem:Sinnamon`)**: `ColorExtendResult`, `ColorSmallModel`,
  `ColorSmallPost`, and `Lemma42Statement`.
* **Lemma 4.3 (`Extend-Coloring`, `lem:extend`)**: `ExtendModel`, `ExtendPost`, and
  `Lemma43Statement`.

Each postcondition (`SparsifyPost`, `ColorSmallPost`, `ExtendPost`) states the conclusion of its
lemma for a single input and a single result, so that both deterministic models and Word-RAM
programs (which may break ties differently from the model) share the same relational interface.
`Lemma41Statement`, `Lemma42Statement`, and `Lemma43Statement` quantify these postconditions over
all valid inputs (`lemma41Statement_iff`, `lemma42Statement_iff`, `lemma43Statement_iff`).

Colors are `1, …, μ` (`Finset.Icc 1 μ`; see `README.md`, "Where the proof departs from the paper"),
and each model counts abstract steps
(one step per Section 3.5 operation or map lookup, and one per edge of a path walked), without the
`O(log μ)` overhead per operation introduced by the balanced-tree implementation of Section 8:

* `O(m η⁴ log μ)` in Lemma 4.1 becomes `K * (m * η ^ 4 + 1)` model steps.
* `O(m μ² log μ)` in Lemma 4.2 becomes `K * (m * μ ^ 2 + 1)` model steps.
* `O(m η⁴ log²(μ) / log(η))` in Lemma 4.3 becomes
  `K * (m * η ^ 4 * (Real.log μ / Real.log η) + 1)` model steps (matching the paper's exact
  `O(m η⁴ log(μ) / log(η))` bound for all `μ`, including `μ < η` where `Color-Small` costs
  `O(m μ²) = O(m η²)` and `μ ≤ 1` where `U = ∅` so `Extend-Coloring` returns in `O(1)` steps).

The real-valued exponent `(Real.log μ / Real.log η) + 1` in Lemma 4.3's count bound is kept as
stated in the paper.
-/

@[expose] public section

namespace VizingDet

open Vizing

/-! ### Result structures and model function signatures -/

/-- Output of the `Sparsify-Types` model (Lemma 4.1, Section 4): the modified partial `μ`-coloring,
the modified separable collection of u-fans, the `η` disjoint color subsets `𝒞_1, …, 𝒞_η`
(indexed by `Fin η`), and the number of model steps taken. -/
structure SparsifyResult (V E : Type*) (η : ℕ) where
  coloring : E → Option ℕ
  ufans : Finset (UFan3 V E)
  colorSets : Fin η → Finset ℕ
  steps : ℕ

/-- Signature of a mathematical model of `Sparsify-Types` (Lemma 4.1). -/
abbrev SparsifyModel (V E : Type*) :=
  EdgeGraph V E → (μ : ℕ) → (E → Option ℕ) → Finset (UFan3 V E) → (η : ℕ) →
    SparsifyResult V E η

/-- Output of a coloring-extension model (`Color-Small` of Lemma 4.2 or `Extend-Coloring` of
Lemma 4.3): the extended partial `μ`-coloring and the number of model steps taken. -/
structure ColorExtendResult (E : Type*) where
  coloring : E → Option ℕ
  steps : ℕ

/-- Signature of a mathematical model of `Color-Small` (Lemma 4.2). -/
abbrev ColorSmallModel (V E : Type*) :=
  EdgeGraph V E → (μ : ℕ) → (E → Option ℕ) → Finset (UFan3 V E) → ColorExtendResult E

/-- Signature of a mathematical model of `Extend-Coloring` (Lemma 4.3). -/
abbrev ExtendModel (V E : Type*) :=
  EdgeGraph V E → (μ : ℕ) → (E → Option ℕ) → Finset (UFan3 V E) → (η : ℕ) →
    ColorExtendResult E

/-! ### Per-call postconditions of Lemmas 4.1, 4.2, and 4.3 -/

/-- **Postcondition of Lemma 4.1 (`Sparsify-Types`, Section 4, `lem:key`)** for one input
`(G, μ, χ, U, η)` and one result `res : SparsifyResult V E η`:
`res.coloring` is a partial `μ`-coloring on the same colored edges as `χ`, `res.ufans` is a
separable collection of u-fans under `res.coloring`, `res.colorSets` are pairwise disjoint subsets
of `[μ]` of size at most `μ / η`, every u-fan in `res.ufans` has type in `⋃_k (𝒞_k × 𝒞_k)`, at
least `|U| / 100` u-fans remain (`|U| ≤ 100 * |res.ufans|`), and `res.steps ≤ K * (m * η ^ 4 + 1)`. -/
def SparsifyPost {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (η : ℕ)
    (res : SparsifyResult V E η) (K : ℕ) : Prop :=
  G.IsPartialColoring μ res.coloring ∧
  (∀ e ∈ G.edges, res.coloring e = none ↔ χ e = none) ∧
  IsSeparableUFans G μ res.coloring res.ufans ∧
  (∀ k : Fin η, res.colorSets k ⊆ Finset.Icc 1 μ) ∧
  (Pairwise fun k₁ k₂ : Fin η => Disjoint (res.colorSets k₁) (res.colorSets k₂)) ∧
  (∀ k : Fin η, (res.colorSets k).card ≤ μ / η) ∧
  (∀ f ∈ res.ufans, ∃ k : Fin η, f.type ∈ colorTypes (res.colorSets k) (res.colorSets k)) ∧
  U.card ≤ 100 * res.ufans.card ∧
  res.steps ≤ K * (G.edges.card * η ^ 4 + 1)

/-- **Postcondition of Lemma 4.2 (`Color-Small`, Section 4, `lem:Sinnamon`)** for one input
`(G, μ, χ, U)` and one result `res : ColorExtendResult E`:
`res.coloring` extends `χ` to a subset `S ⊆ G.uncolored χ` of at least `|U| / 100` uncolored edges
(`|U| ≤ 100 * |S|`), and `res.steps ≤ K * (m * μ ^ 2 + 1)`. -/
def ColorSmallPost {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E))
    (res : ColorExtendResult E) (K : ℕ) : Prop :=
  (∃ S : Finset E, S ⊆ G.uncolored χ ∧ G.ExtendsTo μ χ res.coloring S ∧
    U.card ≤ 100 * S.card) ∧
  res.steps ≤ K * (G.edges.card * μ ^ 2 + 1)

/-- **Postcondition of Lemma 4.3 (`Extend-Coloring`, Section 4, `lem:extend`)** for one input
`(G, μ, χ, U, η)` and one result `res : ColorExtendResult E`:
`res.coloring` extends `χ` to a subset `S ⊆ G.uncolored χ` of at least
`|U| / 100^{(log μ / log η) + 1}` uncolored edges, and
`(res.steps : ℝ) ≤ K * (m * η ^ 4 * (Real.log μ / Real.log η) + 1)`. -/
def ExtendPost {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (η : ℕ)
    (res : ColorExtendResult E) (K : ℕ) : Prop :=
  (∃ S : Finset E, S ⊆ G.uncolored χ ∧ G.ExtendsTo μ χ res.coloring S ∧
    (U.card : ℝ) / (100 : ℝ) ^ (Real.log (μ : ℝ) / Real.log (η : ℝ) + 1) ≤ (S.card : ℝ)) ∧
  (res.steps : ℝ) ≤
    (K : ℝ) * ((G.edges.card : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) + 1)

/-! ### Statements of Lemmas 4.1, 4.2, and 4.3 -/

/-- **Statement of Lemma 4.1 (`Sparsify-Types`, Section 4, `lem:key`):**
Given a graph `G`, a partial `μ`-coloring `χ` with colors `[μ]`, a separable collection `U` of
`λ = |U|` u-fans, and an integer `10 ≤ η ≤ μ / 10` (written `10 * η ≤ μ`), `sparsify` returns a
result satisfying `SparsifyPost G μ χ U η _ K`. -/
def Lemma41Statement {V E : Type*} [DecidableEq V] [DecidableEq E]
    (sparsify : SparsifyModel V E) (K : ℕ) : Prop :=
  ∀ (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (η : ℕ),
    G.IsPartialColoring μ χ →
    IsSeparableUFans G μ χ U →
    10 ≤ η →
    10 * η ≤ μ →
    SparsifyPost G μ χ U η (sparsify G μ χ U η) K

/-- **Statement of Lemma 4.2 (`Color-Small`, Section 4, `lem:Sinnamon`):**
Given a graph `G`, a partial `μ`-coloring `χ` with colors `[μ]`, and a separable collection `U` of
`λ = |U|` u-fans, `colorSmall` returns a result satisfying `ColorSmallPost G μ χ U _ K`. -/
def Lemma42Statement {V E : Type*} [DecidableEq V] [DecidableEq E]
    (colorSmall : ColorSmallModel V E) (K : ℕ) : Prop :=
  ∀ (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E)),
    G.IsPartialColoring μ χ →
    IsSeparableUFans G μ χ U →
    ColorSmallPost G μ χ U (colorSmall G μ χ U) K

/-- **Statement of Lemma 4.3 (`Extend-Coloring`, Section 4, `lem:extend`):**
Given a graph `G`, a partial `μ`-coloring `χ` with colors `[μ]`, a separable collection `U` of
`λ = |U|` u-fans, and an integer `η ≥ 10`, `extend` returns a result satisfying
`ExtendPost G μ χ U η _ K`. -/
def Lemma43Statement {V E : Type*} [DecidableEq V] [DecidableEq E]
    (extend : ExtendModel V E) (K : ℕ) : Prop :=
  ∀ (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (η : ℕ),
    G.IsPartialColoring μ χ →
    IsSeparableUFans G μ χ U →
    10 ≤ η →
    ExtendPost G μ χ U η (extend G μ χ U η) K

/-- `Lemma41Statement` is definitionally identical to its expanded form. -/
theorem lemma41Statement_iff {V E : Type*} [DecidableEq V] [DecidableEq E]
    (sparsify : SparsifyModel V E) (K : ℕ) :
    Lemma41Statement sparsify K ↔
      ∀ (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (η : ℕ),
        G.IsPartialColoring μ χ →
        IsSeparableUFans G μ χ U →
        10 ≤ η →
        10 * η ≤ μ →
        let res := sparsify G μ χ U η
        G.IsPartialColoring μ res.coloring ∧
        (∀ e ∈ G.edges, res.coloring e = none ↔ χ e = none) ∧
        IsSeparableUFans G μ res.coloring res.ufans ∧
        (∀ k : Fin η, res.colorSets k ⊆ Finset.Icc 1 μ) ∧
        (Pairwise fun k₁ k₂ : Fin η => Disjoint (res.colorSets k₁) (res.colorSets k₂)) ∧
        (∀ k : Fin η, (res.colorSets k).card ≤ μ / η) ∧
        (∀ f ∈ res.ufans, ∃ k : Fin η, f.type ∈ colorTypes (res.colorSets k) (res.colorSets k)) ∧
        U.card ≤ 100 * res.ufans.card ∧
        res.steps ≤ K * (G.edges.card * η ^ 4 + 1) :=
  Iff.rfl

/-- `Lemma42Statement` is definitionally identical to its expanded form. -/
theorem lemma42Statement_iff {V E : Type*} [DecidableEq V] [DecidableEq E]
    (colorSmall : ColorSmallModel V E) (K : ℕ) :
    Lemma42Statement colorSmall K ↔
      ∀ (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E)),
        G.IsPartialColoring μ χ →
        IsSeparableUFans G μ χ U →
        let res := colorSmall G μ χ U
        (∃ S : Finset E, S ⊆ G.uncolored χ ∧ G.ExtendsTo μ χ res.coloring S ∧
          U.card ≤ 100 * S.card) ∧
        res.steps ≤ K * (G.edges.card * μ ^ 2 + 1) :=
  Iff.rfl

/-- `Lemma43Statement` is definitionally identical to its expanded form. -/
theorem lemma43Statement_iff {V E : Type*} [DecidableEq V] [DecidableEq E]
    (extend : ExtendModel V E) (K : ℕ) :
    Lemma43Statement extend K ↔
      ∀ (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (η : ℕ),
        G.IsPartialColoring μ χ →
        IsSeparableUFans G μ χ U →
        10 ≤ η →
        let res := extend G μ χ U η
        (∃ S : Finset E, S ⊆ G.uncolored χ ∧ G.ExtendsTo μ χ res.coloring S ∧
          (U.card : ℝ) / (100 : ℝ) ^ (Real.log (μ : ℝ) / Real.log (η : ℝ) + 1) ≤ (S.card : ℝ)) ∧
        (res.steps : ℝ) ≤
          (K : ℝ) * ((G.edges.card : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) + 1) :=
  Iff.rfl

/-! ### Helper lemmas for working with `ExtendsTo` and `Nat.log` -/

/-- If `χ'` is a partial `μ`-coloring that leaves no previously colored edge uncolored, then `χ'`
extends `χ` to the set `G.uncolored χ \ G.uncolored χ'` of newly colored edges. -/
theorem extendsTo_sdiff_uncolored {V E : Type*} [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ χ' : E → Option ℕ} (hχ' : G.IsPartialColoring μ χ')
    (hkeep : ∀ e ∈ G.edges, χ e ≠ none → χ' e ≠ none) :
    G.ExtendsTo μ χ χ' (G.uncolored χ \ G.uncolored χ') := by
  refine ⟨hχ', ?_, hkeep⟩
  intro e he
  rw [Finset.mem_sdiff, EdgeGraph.mem_uncolored, EdgeGraph.mem_uncolored] at he
  intro hnone
  exact he.2 ⟨he.1.1, hnone⟩

/-- The number of edges in `S ⊆ G.uncolored χ` to which `χ'` extends `χ` is at most
`|uncolored(χ)| - |uncolored(χ')|`. -/
theorem ExtendsTo.card_le_sub_uncolored {V E : Type*} [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ χ' : E → Option ℕ} {S : Finset E} (hS : S ⊆ G.uncolored χ)
    (hext : G.ExtendsTo μ χ χ' S) :
    S.card ≤ (G.uncolored χ).card - (G.uncolored χ').card := by
  have hsub := hext.uncolored_subset
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_sdiff_add_card_eq_card hS
  omega

/-- For any base `η ≥ 2` and any `μ : ℕ`, `(Nat.log η μ : ℝ) ≤ Real.log μ / Real.log η`.
It converts the discrete step bound, stated with `Nat.log η μ`, into the real-log form
`Real.log μ / Real.log η` of `ExtendPost`. -/
theorem natLog_le_realLog_div {η : ℕ} (hη : 2 ≤ η) (μ : ℕ) :
    (Nat.log η μ : ℝ) ≤ Real.log (μ : ℝ) / Real.log (η : ℝ) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  · have hη1 : (1 : ℝ) < (η : ℝ) := by exact_mod_cast (by omega : 1 < η)
    have hlogη_pos : 0 < Real.log (η : ℝ) := Real.log_pos hη1
    have hpow : η ^ Nat.log η μ ≤ μ := Nat.pow_log_le_self η hμ
    have hpow_r : ((η : ℝ) ^ Nat.log η μ) ≤ (μ : ℝ) := by exact_mod_cast hpow
    have hpow_pos : (0 : ℝ) < (η : ℝ) ^ Nat.log η μ := pow_pos (by linarith) _
    have hlog_le : Real.log ((η : ℝ) ^ Nat.log η μ) ≤ Real.log (μ : ℝ) :=
      Real.log_le_log hpow_pos hpow_r
    rw [Real.log_pow] at hlog_le
    exact (le_div_iff₀ hlogη_pos).mpr hlog_le

end VizingDet
