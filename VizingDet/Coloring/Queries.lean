module

public import VizingDet.Coloring.Activate

/-!
# Claim 3.5 and mathematical specifications of Section 3.5 queries

This file formalizes Section 3.5 (`prelim.tex`, lines 126–154) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2):

* **Claim 3.5 (`claim_3_5`)**: for any partial `μ`-coloring `χ`, any separable collection `U`
  (whose members may be damaged), and any vertex `x` with `deg(x) + 1 ≤ μ` (which holds for every
  vertex in the paper's `(Δ + 1)`-coloring setting), the set `miss_χ(x) \ C_U(x)` is non-empty.
* **Section 8 strengthening (`claim_3_5_inter_deg_succ`)**: the set
  `overline{C}_U(x) = (miss_χ(x) ∩ [deg(x) + 1]) \ C_U(x)` of Section 8 (`ds.tex`, line 44) is
  also non-empty whenever `deg(x) + 1 ≤ μ`.
* **Section 3.5 query specifications**: `IsInsertResult` (`Insert_U`), `IsDeleteResult`
  (`Delete_U`), `IsFindUFanResult` (`Find-U-Fan_U`), `IsMissingColorResult` (`Missing-Color_U`),
  and `IsInitializeResult` (`Initialize`), together with the pure model `findUFan` and uniqueness
  of `Find-U-Fan_U` on separable collections.
-/

@[expose] public section

namespace VizingDet

open Vizing

variable {V E : Type*}

/-! ### Claim 3.5 (`miss_χ(x) \ C_U(x)` is non-empty) -/

/-- **Claim 3.5** (Section 3.5, `claim:missing color`):
For any partial `μ`-edge coloring `χ`, any separable collection `U` (whose members may be damaged),
and any vertex `x` with `deg(x) + 1 ≤ μ`, the set `miss_χ(x) \ C_U(x)` is non-empty.

In the paper's `(Δ + 1)`-coloring setting (`μ = Δ + 1`), the hypothesis `deg(x) + 1 ≤ μ` holds
for every vertex `x` since `deg(x) ≤ Δ`.

Departure from the paper: the paper states the claim for any `μ`-coloring, without
`deg(x) + 1 ≤ μ`. It is false without it: in a subproblem of Section 7 with `μ = 2`, a vertex with
no colored edges that is the center of two u-fans assigned the colors `1` and `2` has
`miss_χ(x) \ C_U(x) = ∅`. See `corrections/paper.md`, "Claim 3.5, a missing color outside `C_𝒰(u)`". -/
theorem claim_3_5 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ) {U : Finset (UFan3 V E)}
    (hU : IsSeparable G μ χ U) {x : V} (hμ : G.deg x + 1 ≤ μ) :
    (G.miss μ χ x \ assignedColors3 U x).Nonempty := by
  have h1 := hU.card_assignedColors3_le_uncoloredIncident x
  have h2 := EdgeGraph.card_uncoloredIncident_lt_card_miss hχ hμ
  have hlt : (assignedColors3 U x).card < (G.miss μ χ x).card := by omega
  exact Finset.sdiff_nonempty.mpr fun hsub =>
    not_lt_of_ge (Finset.card_le_card hsub) hlt

/-- **Claim 3.5, `(Δ + 1)`-coloring form**: for `μ = G.maxDeg + 1`, `miss_χ(x) \ C_U(x)` is
non-empty for every vertex `x`. -/
theorem claim_3_5_maxDeg [Fintype V] [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + 1) χ) {U : Finset (UFan3 V E)}
    (hU : IsSeparable G (G.maxDeg + 1) χ U) (x : V) :
    (G.miss (G.maxDeg + 1) χ x \ assignedColors3 U x).Nonempty :=
  claim_3_5 hχ hU (Nat.add_le_add_right (G.deg_le_maxDeg x) 1)

/-- Section 8 strengthening of Claim 3.5 (`ds.tex`, line 44): the set
`overline{C}_U(x) = (miss_χ(x) ∩ [deg(x) + 1]) \ C_U(x)` is non-empty whenever `deg(x) + 1 ≤ μ`. -/
theorem claim_3_5_inter_deg_succ [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ) {U : Finset (UFan3 V E)}
    (hU : IsSeparable G μ χ U) {x : V} (hμ : G.deg x + 1 ≤ μ) :
    ((G.miss μ χ x ∩ Finset.Icc 1 (G.deg x + 1)) \ assignedColors3 U x).Nonempty := by
  have h1 := hU.card_assignedColors3_le_uncoloredIncident x
  have h2 := EdgeGraph.card_uncoloredIncident_lt_card_miss_inter_deg_succ hχ hμ
  have hlt : (assignedColors3 U x).card <
      (G.miss μ χ x ∩ Finset.Icc 1 (G.deg x + 1)).card := by omega
  exact Finset.sdiff_nonempty.mpr fun hsub =>
    not_lt_of_ge (Finset.card_le_card hsub) hlt

/-! ### Mathematical specifications of Section 3.5 data-structure queries -/

/-- Specification of `Insert_U(f)` (Section 3.5): adds `f` to `U` if `U ∪ {f}` is separable
(`IsSeparable`), and outputs `none` (`fail`) otherwise. -/
def IsInsertResult [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (μ : ℕ)
    (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (f : UFan3 V E)
    (res : Option (Finset (UFan3 V E))) : Prop :=
  (IsSeparable G μ χ (insert f U) → res = some (insert f U)) ∧
  (¬ IsSeparable G μ χ (insert f U) → res = none)

/-- Specification of `Delete_U(f)` (Section 3.5): removes `f` from `U` if `f ∈ U`, and outputs
`none` (`fail`) otherwise. -/
def IsDeleteResult [DecidableEq V] [DecidableEq E] (U : Finset (UFan3 V E))
    (f : UFan3 V E) (res : Option (Finset (UFan3 V E))) : Prop :=
  (f ∈ U → res = some (U.erase f)) ∧
  (f ∉ U → res = none)

/-- Specification of `Find-U-Fan_U(x, c)` (Section 3.5): returns the unique u-fan `f ∈ U` with
`c_f(x) = c` if such a u-fan exists, and outputs `none` (`fail`) otherwise. -/
def IsFindUFanResult [DecidableEq V] (U : Finset (UFan3 V E)) (x : V) (c : ℕ)
    (res : Option (UFan3 V E)) : Prop :=
  (∀ f, res = some f → f ∈ U ∧ f.colorAt x = some c) ∧
  (res = none → ∀ f ∈ U, f.colorAt x ≠ some c)

/-- Specification of `Missing-Color_U(x)` (Section 3.5): returns an arbitrary color from
`miss_χ(x) \ C_U(x)`. -/
def IsMissingColorResult [DecidableEq V] (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ)
    (U : Finset (UFan3 V E)) (x : V) (c : ℕ) : Prop :=
  c ∈ G.miss μ χ x \ assignedColors3 U x

/-- Specification of `Initialize(G, χ)` (Section 3.5): initializes an empty separable collection
`U = ∅`. -/
def IsInitializeResult (U : Finset (UFan3 V E)) : Prop :=
  U = ∅

/-! ### Basic lemmas and pure model for Section 3.5 queries -/

/-- Pure mathematical model of `Find-U-Fan_U(x, c)`. -/
noncomputable def findUFan [DecidableEq V] (U : Finset (UFan3 V E)) (x : V) (c : ℕ) :
    Option (UFan3 V E) := by
  classical
  exact if h : ∃ f ∈ U, f.colorAt x = some c then some h.choose else none

theorem findUFan_spec [DecidableEq V] (U : Finset (UFan3 V E)) (x : V) (c : ℕ) :
    IsFindUFanResult U x c (findUFan U x c) := by
  classical
  refine ⟨?_, ?_⟩
  · intro f hf
    by_cases hex : ∃ f' ∈ U, f'.colorAt x = some c
    · simp only [findUFan, hex, ↓reduceDIte, Option.some.injEq] at hf
      subst hf
      exact hex.choose_spec
    · simp only [findUFan, hex, ↓reduceDIte] at hf
      simp at hf
  · intro hnone f hfU hfc
    have hex : ∃ f' ∈ U, f'.colorAt x = some c := ⟨f, hfU, hfc⟩
    simp only [findUFan, hex, ↓reduceDIte] at hnone
    simp at hnone

/-- For a separable collection `U`, the result of `Find-U-Fan_U(x, c)` is uniquely determined. -/
theorem IsFindUFanResult.unique [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan3 V E)} (hU : IsSeparable G μ χ U)
    {x : V} {c : ℕ} {r₁ r₂ : Option (UFan3 V E)}
    (h₁ : IsFindUFanResult U x c r₁) (h₂ : IsFindUFanResult U x c r₂) : r₁ = r₂ := by
  rcases Option.eq_none_or_eq_some r₁ with hr₁ | ⟨f₁, hr₁⟩
  · rcases Option.eq_none_or_eq_some r₂ with hr₂ | ⟨f₂, hr₂⟩
    · exact hr₁.trans hr₂.symm
    · obtain ⟨hf₂U, hf₂c⟩ := h₂.1 f₂ hr₂
      exact absurd hf₂c (h₁.2 hr₁ f₂ hf₂U)
  · rcases Option.eq_none_or_eq_some r₂ with hr₂ | ⟨f₂, hr₂⟩
    · obtain ⟨hf₁U, hf₁c⟩ := h₁.1 f₁ hr₁
      exact absurd hf₁c (h₂.2 hr₂ f₁ hf₁U)
    · obtain ⟨hf₁U, hf₁c⟩ := h₁.1 f₁ hr₁
      obtain ⟨hf₂U, hf₂c⟩ := h₂.1 f₂ hr₂
      rw [hr₁, hr₂, hU.color_inj x f₁ hf₁U f₂ hf₂U c hf₁c hf₂c]

theorem IsFindUFanResult.eq_some_of_mem [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)} (hU : IsSeparable G μ χ U)
    {x : V} {c : ℕ} {r : Option (UFan3 V E)} (hr : IsFindUFanResult U x c r)
    {f : UFan3 V E} (hfU : f ∈ U) (hfc : f.colorAt x = some c) : r = some f := by
  rcases Option.eq_none_or_eq_some r with hnone | ⟨f', hsome⟩
  · exact absurd hfc (hr.2 hnone f hfU)
  · obtain ⟨hf'U, hf'c⟩ := hr.1 f' hsome
    rw [hsome, hU.color_inj x f' hf'U f hfU c hf'c hfc]

/-- If `Insert_U(f)` succeeds on a separable collection of u-fans `U` with a valid u-fan `f`, the
resulting collection is a separable collection of u-fans (`IsSeparableUFans`). -/
theorem IsInsertResult.isSeparableUFans_of_some [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U U' : Finset (UFan3 V E)}
    {f : UFan3 V E} (hU : IsSeparableUFans G μ χ U) (hf : IsUFan G μ χ f)
    (hins : IsInsertResult G μ χ U f (some U')) :
    U' = insert f U ∧ IsSeparableUFans G μ χ U' := by
  have hsep : IsSeparable G μ χ (insert f U) := by
    by_contra hnot
    have hnone := hins.2 hnot
    simp at hnone
  have heq : U' = insert f U := Option.some.inj (hins.1 hsep)
  subst heq
  refine ⟨rfl, ⟨hsep, fun g hg => ?_⟩⟩
  rcases Finset.mem_insert.mp hg with rfl | hgU
  · exact hf
  · exact hU.mem_ufan g hgU

/-- If `Delete_U(f)` succeeds on a separable collection of u-fans `U`, the resulting collection is
a separable collection of u-fans (`IsSeparableUFans`). -/
theorem IsDeleteResult.isSeparableUFans_of_some [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U U' : Finset (UFan3 V E)}
    {f : UFan3 V E} (hU : IsSeparableUFans G μ χ U)
    (hdel : IsDeleteResult U f (some U')) :
    U' = U.erase f ∧ IsSeparableUFans G μ χ U' := by
  have hfU : f ∈ U := by
    by_contra hnot
    have hnone := hdel.2 hnot
    simp at hnone
  have heq : U' = U.erase f := Option.some.inj (hdel.1 hfU)
  subst heq
  exact ⟨rfl, hU.subset (Finset.erase_subset f U)⟩

end VizingDet
