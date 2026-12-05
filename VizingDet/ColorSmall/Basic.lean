module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Vizing.ColorUFans.Activate
public import VizingDet.Coloring.Activate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Foundations and helper lemmas for `Color-Small` (Section 6)

This file provides the combinatorial and algebraic building blocks used by the model and proof of
Lemma 4.2 (`Color-Small`, Section 6, `colorsmall.tex`) of S. Assadi, S. Behnezhad,
S. Bhattacharya, M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in Deterministic Almost-Linear
Time* (arXiv:2510.12619v2):

* **Most common type and averaging argument**: `ufansOfType`, `IsMostCommonType`,
  `IsMostCommonTypePicker`, existence (`exists_isMostCommonType`, `defaultPickType`), and the
  averaging bound `IsMostCommonType.two_mul_card_le` (`2 * |U| ≤ μ² * |Φ|`, via the `μ.choose 2`
  unordered color pairs in `[1, μ]`).
* **Greedy maximal vertex-disjoint subset** (`greedyVertexDisjoint`): given a subset `Φ ⊆ U` of
  `{α, β}`-primed u-fans in a separable collection `U`, extracts a pairwise vertex-disjoint subset
  `Φ₀ ⊆ Φ` satisfying `Vizing.EdgeGraph.IsPrimedDisjoint α β U Φ₀` and `|Φ| ≤ 4 * |Φ₀|`
  (`greedyVertexDisjoint_spec`). This bridges the u-fans of type `{α, β}` in Section 6 (which
  may share vertices when one assigns `α` and another assigns `β`) to `Vizing.EdgeGraph.activateUFansK`
  (Algorithm 8 of [ABBC2025] with the merge-blocking repair).
* **Tight drop and outside-edge bounds for `activateUFansK`**:
  - `activateUFansK_card_ufans_le_add_two_mul_colored`: `|U| ≤ |U'| + 2 * |C|`, formalizing the
    paper's observation that each activation removes at most one other u-fan from `U` (since
    merge-blocking removes the u-fan at the far endpoint `z` of `P_u` only from `Φ₀`, not from `U`).
  - `activateUFansK_eq_of_not_mem_edges`: `activateUFansK` leaves all edges outside `G.edges`
    unchanged.
  - `colorCount_add_le_edges`: for distinct colors `α ≠ β`, `m_α + m_β ≤ m`.
* **Exponential decay inequalities**: `one_sub_inv_pow_le_half` (`(1 - 1 / N)^N ≤ 1 / 2` for all
  `N ≥ 1`, including `(1 - 1 / μ²)^{μ²} ≤ 1 / 2`) and `one_sub_inv_six_pow_le`
  (`(1 - 1 / (6 * M))^M ≤ 9 / 10` for all `M ≥ 1`).
-/

@[expose] public section

namespace VizingDet

open Vizing

variable {V E : Type*}

/-! ### Most common type and simple averaging argument -/

/-- The subcollection of u-fans in `U` whose type `τ(f)` equals `t`. -/
def ufansOfType (U : Finset (UFan3 V E)) (t : Finset ℕ) : Finset (UFan3 V E) :=
  U.filter fun f => f.type = t

/-- `(α, β)` is a **most common type** in `U`: `α ≠ β`, at least one u-fan in `U` has type
`{α, β}`, and no type `t` occurs more often than `{α, β}` in `U`. -/
def IsMostCommonType (U : Finset (UFan3 V E)) (α β : ℕ) : Prop :=
  α ≠ β ∧ (ufansOfType U {α, β}).Nonempty ∧
  ∀ t : Finset ℕ, (ufansOfType U t).card ≤ (ufansOfType U {α, β}).card

/-- A deterministic choice function `pickType` that, given any nonempty collection `U` of
non-damaged u-fan tuples (`colorCenter ≠ colorLeaf₁` and `colorLeaf₁ = colorLeaf₂`), returns a
most common type `(α, β)` in `U`. -/
def IsMostCommonTypePicker (V E : Type*)
    (pickType : (U : Finset (UFan3 V E)) → U.Nonempty → ℕ × ℕ) : Prop :=
  ∀ (U : Finset (UFan3 V E)) (hne : U.Nonempty),
    (∀ f ∈ U, f.colorCenter ≠ f.colorLeaf₁ ∧ f.colorLeaf₁ = f.colorLeaf₂) →
    IsMostCommonType U (pickType U hne).1 (pickType U hne).2

/-- Every nonempty collection `U` of u-fans with well-formed types has a most common type
`(α, β)`. -/
theorem exists_isMostCommonType {U : Finset (UFan3 V E)} (hne : U.Nonempty)
    (hvalid : ∀ f ∈ U, f.colorCenter ≠ f.colorLeaf₁ ∧ f.colorLeaf₁ = f.colorLeaf₂) :
    ∃ α β : ℕ, IsMostCommonType U α β := by
  let T : Finset (Finset ℕ) := U.image UFan3.type
  have hTne : T.Nonempty := hne.image UFan3.type
  obtain ⟨tstar, htstar, hmax⟩ := Finset.exists_max_image T (fun t => (ufansOfType U t).card) hTne
  obtain ⟨f, hfU, hft⟩ := Finset.mem_image.mp htstar
  have hv := hvalid f hfU
  have htype : f.type = {f.colorCenter, f.colorLeaf₁} := UFan3.type_eq_pair hv.2
  refine ⟨f.colorCenter, f.colorLeaf₁, hv.1, ⟨f, Finset.mem_filter.mpr ⟨hfU, htype⟩⟩, fun t => ?_⟩
  by_cases htT : t ∈ T
  · rw [← htype, hft]
    exact hmax t htT
  · have hemp : ufansOfType U t = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro g hg
      rw [ufansOfType, Finset.mem_filter] at hg
      exact htT (Finset.mem_image.mpr ⟨g, hg.1, hg.2⟩)
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

/-- Canonical deterministic choice of a most common type in `U`. -/
noncomputable def defaultPickType (U : Finset (UFan3 V E)) (_hne : U.Nonempty) : ℕ × ℕ := by
  classical
  exact if h : ∃ α β : ℕ, IsMostCommonType U α β then (h.choose, h.choose_spec.choose) else (1, 2)

theorem defaultPickType_isMostCommonTypePicker :
    IsMostCommonTypePicker V E (@defaultPickType V E) := by
  intro U hne hvalid
  have hex := exists_isMostCommonType hne hvalid
  simp only [defaultPickType, hex, ↓reduceDIte]
  exact hex.choose_spec.choose_spec

/-- Canonical deterministic element picker on nonempty finsets. -/
noncomputable def defaultPickElem {α : Type*} (S : Finset α) (hne : S.Nonempty) : α :=
  hne.choose

theorem defaultPickElem_mem {α : Type*} (S : Finset α) (hne : S.Nonempty) :
    defaultPickElem S hne ∈ S :=
  hne.choose_spec

/-- Every valid u-fan in a partial `μ`-coloring requires at least `2` colors (`2 ≤ μ`). -/
theorem IsSeparableUFans.two_le_colors_of_nonempty [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparableUFans G μ χ U) (hne : U.Nonempty) : 2 ≤ μ := by
  obtain ⟨f, hfU⟩ := hne
  have hf := hU.mem_ufan f hfU
  have h1 := (EdgeGraph.mem_miss.mp hf.colorCenter_miss).1
  have h2 := (EdgeGraph.mem_miss.mp hf.colorLeaf₁_miss).1
  have hne_c := hf.colorCenter_ne_leaf₁
  omega

/-- Every u-fan in a separable collection `U` has a 2-element type contained in `[1, μ]`. -/
theorem IsSeparableUFans.type_mem_powersetCard [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparableUFans G μ χ U) {f : UFan3 V E} (hfU : f ∈ U) :
    f.type ∈ (Finset.Icc 1 μ).powersetCard 2 := by
  have hf := hU.mem_ufan f hfU
  rw [Finset.mem_powersetCard]
  refine ⟨?_, hf.card_type_eq_two⟩
  rw [hf.type_eq]
  intro c hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hf.colorCenter_miss).1
  · exact Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hf.colorLeaf₁_miss).1

/-- **Simple averaging argument** (Section 6, `colorsmall.tex:15`):
Since all u-fans in `U` have 2-element types in `[1, μ]`, there are at most `μ.choose 2` distinct
types, so the most common type `{α, β}` satisfies `|U| ≤ μ.choose 2 * |Φ|` and hence
`2 * |U| ≤ μ² * |Φ|` (in particular `|Φ| ≥ |U| / μ²`, and in fact `|Φ| ≥ 2 * |U| / μ²`). -/
theorem IsMostCommonType.card_le_choose_mul [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparableUFans G μ χ U) {α β : ℕ} (hmc : IsMostCommonType U α β) :
    U.card ≤ μ.choose 2 * (ufansOfType U {α, β}).card := by
  let P2 : Finset (Finset ℕ) := (Finset.Icc 1 μ).powersetCard 2
  have hsum : U.card = ∑ t ∈ P2, (ufansOfType U t).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := UFan3.type) (s := U) (t := P2)
      (fun f hf => hU.type_mem_powersetCard hf)
    simpa only [ufansOfType] using h
  have hP2_card : P2.card = μ.choose 2 := by
    simp [P2, Finset.card_powersetCard, Nat.card_Icc]
  calc U.card
      = ∑ t ∈ P2, (ufansOfType U t).card := hsum
    _ ≤ ∑ _t ∈ P2, (ufansOfType U {α, β}).card :=
        Finset.sum_le_sum fun t _ => hmc.2.2 t
    _ = P2.card * (ufansOfType U {α, β}).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = μ.choose 2 * (ufansOfType U {α, β}).card := by rw [hP2_card]

theorem IsMostCommonType.two_mul_card_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparableUFans G μ χ U) {α β : ℕ} (hmc : IsMostCommonType U α β) :
    2 * U.card ≤ μ ^ 2 * (ufansOfType U {α, β}).card := by
  have hch := hmc.card_le_choose_mul hU
  have h2ch : 2 * μ.choose 2 ≤ μ ^ 2 := by
    rw [Nat.choose_two_right]
    have h1 : 2 * (μ * (μ - 1) / 2) ≤ μ * (μ - 1) := Nat.mul_div_le _ 2
    have h2 : μ * (μ - 1) ≤ μ * μ := Nat.mul_le_mul_left μ (Nat.sub_le μ 1)
    rw [sq]
    exact le_trans h1 h2
  calc 2 * U.card
      ≤ 2 * (μ.choose 2 * (ufansOfType U {α, β}).card) := Nat.mul_le_mul_left 2 hch
    _ = (2 * μ.choose 2) * (ufansOfType U {α, β}).card := (Nat.mul_assoc _ _ _).symm
    _ ≤ μ ^ 2 * (ufansOfType U {α, β}).card := Nat.mul_le_mul_right _ h2ch

/-! ### Greedy maximal vertex-disjoint subset of `{α, β}`-primed u-fans -/

/-- Helper: filtering out u-fans that share a vertex with `f ∈ rem` strictly decreases `rem.card`. -/
theorem card_filter_disjoint_vertices_lt [DecidableEq V] [DecidableEq E]
    {rem : Finset (Vizing.UFan V E)} {f : Vizing.UFan V E} (hf : f ∈ rem) :
    (rem.filter fun g => Disjoint g.vertices f.vertices).card < rem.card := by
  have hnot : f ∉ rem.filter fun g => Disjoint g.vertices f.vertices := by
    simp only [Finset.mem_filter, not_and]
    intro _ hdisj
    have hmem : f.center ∈ f.vertices := by simp [Vizing.UFan.vertices]
    exact Finset.disjoint_left.mp hdisj hmem hmem
  exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => hnot (h hf)⟩

/-- Greedily extracts a maximal pairwise vertex-disjoint subset `Φ₀ ⊆ rem` of u-fans, using the
deterministic selector `pickFan` at each step. -/
noncomputable def greedyVertexDisjoint [DecidableEq V] [DecidableEq E]
    (pickFan : (Φ : Finset (Vizing.UFan V E)) → Φ.Nonempty → Vizing.UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (rem : Finset (Vizing.UFan V E)) : Finset (Vizing.UFan V E) :=
  if hne : rem.Nonempty then
    let f := pickFan rem hne
    let rem' := rem.filter fun g => Disjoint g.vertices f.vertices
    have _hlt : rem'.card < rem.card := card_filter_disjoint_vertices_lt (hpick rem hne)
    insert f (greedyVertexDisjoint pickFan hpick rem')
  else
    ∅
termination_by rem.card

theorem greedyVertexDisjoint_subset [DecidableEq V] [DecidableEq E]
    (pickFan : (Φ : Finset (Vizing.UFan V E)) → Φ.Nonempty → Vizing.UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (rem : Finset (Vizing.UFan V E)) :
    greedyVertexDisjoint pickFan hpick rem ⊆ rem := by
  unfold greedyVertexDisjoint
  split_ifs with hne
  · let f := pickFan rem hne
    let rem' := rem.filter fun g => Disjoint g.vertices f.vertices
    have _hlt : rem'.card < rem.card := card_filter_disjoint_vertices_lt (hpick rem hne)
    have ih := greedyVertexDisjoint_subset pickFan hpick rem'
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · exact hpick rem hne
    · exact (Finset.filter_subset _ _) (ih hg')
  · exact Finset.empty_subset _
termination_by rem.card

theorem greedyVertexDisjoint_pairwise_disjoint [DecidableEq V] [DecidableEq E]
    (pickFan : (Φ : Finset (Vizing.UFan V E)) → Φ.Nonempty → Vizing.UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (rem : Finset (Vizing.UFan V E)) :
    ∀ f₁ ∈ greedyVertexDisjoint pickFan hpick rem,
      ∀ f₂ ∈ greedyVertexDisjoint pickFan hpick rem,
        f₁ ≠ f₂ → Disjoint f₁.vertices f₂.vertices := by
  unfold greedyVertexDisjoint
  split_ifs with hne
  · let f := pickFan rem hne
    let rem' := rem.filter fun g => Disjoint g.vertices f.vertices
    have _hlt : rem'.card < rem.card := card_filter_disjoint_vertices_lt (hpick rem hne)
    have hsub := greedyVertexDisjoint_subset pickFan hpick rem'
    have ih := greedyVertexDisjoint_pairwise_disjoint pickFan hpick rem'
    intro f₁ hf₁ f₂ hf₂ hne12
    rcases Finset.mem_insert.mp hf₁ with rfl | hf₁' <;>
    rcases Finset.mem_insert.mp hf₂ with rfl | hf₂'
    · exact absurd rfl hne12
    · exact (Finset.mem_filter.mp (hsub hf₂')).2.symm
    · exact (Finset.mem_filter.mp (hsub hf₁')).2
    · exact ih f₁ hf₁' f₂ hf₂' hne12
  · intro _ h; exact absurd h (Finset.notMem_empty _)
termination_by rem.card

theorem greedyVertexDisjoint_maximal [DecidableEq V] [DecidableEq E]
    (pickFan : (Φ : Finset (Vizing.UFan V E)) → Φ.Nonempty → Vizing.UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (rem : Finset (Vizing.UFan V E)) :
    ∀ g ∈ rem, ∃ f ∈ greedyVertexDisjoint pickFan hpick rem, ¬ Disjoint g.vertices f.vertices := by
  unfold greedyVertexDisjoint
  split_ifs with hne
  · let f := pickFan rem hne
    let rem' := rem.filter fun g => Disjoint g.vertices f.vertices
    have _hlt : rem'.card < rem.card := card_filter_disjoint_vertices_lt (hpick rem hne)
    intro g hg
    by_cases hdisj : Disjoint g.vertices f.vertices
    · have hg' : g ∈ rem' := Finset.mem_filter.mpr ⟨hg, hdisj⟩
      obtain ⟨f', hf', hnd⟩ := greedyVertexDisjoint_maximal pickFan hpick rem' g hg'
      exact ⟨f', Finset.mem_insert_of_mem hf', hnd⟩
    · exact ⟨f, Finset.mem_insert_self _ _, hdisj⟩
  · intro g hg; exact absurd ⟨g, hg⟩ hne
termination_by rem.card

/-- Helper: if `f` is `{α, β}`-primed and `x ∈ f.vertices`, then `f.colorAt x` is `some α` or
`some β`. -/
private theorem colorAt_eq_alpha_or_beta_of_isPrimed [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {α β : ℕ} {f : Vizing.UFan V E}
    (hf : G.IsUFan κ χ f) (hpr : f.IsPrimed α β) {x : V} (hx : x ∈ f.vertices) :
    f.colorAt x = some α ∨ f.colorAt x = some β := by
  simp only [Vizing.UFan.vertices, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · rw [EdgeGraph.IsUFan.colorAt_center]
    rcases hpr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl (by rw [h1]); exact Or.inr (by rw [h1])]
  · rw [hf.colorAt_leaf₁]
    rcases hpr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr (by rw [h2]); exact Or.inl (by rw [h2])]
  · rw [hf.colorAt_leaf₂]
    rcases hpr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr (by rw [h2]); exact Or.inl (by rw [h2])]

/-- If `Φ ⊆ U` consists of `{α, β}`-primed u-fans in a separable collection `U`, then
`Φ₀ := greedyVertexDisjoint pickFan hpick Φ` satisfies `IsPrimedDisjoint α β U Φ₀` and
`|Φ| ≤ 4 * |Φ₀|`.

Proof: at any vertex `x ∈ f.vertices` of a u-fan `f ∈ Φ₀`, `f` assigns one of `{α, β}` to `x`.
By separability, at most one other u-fan `g ∈ Φ \ {f}` can contain `x` (it must assign the other
color in `{α, β}` to `x`). Since `|f.vertices| = 3`, each `f ∈ Φ₀` intersects at most `3` other
u-fans of `Φ`, so by maximality `|Φ| ≤ 4 * |Φ₀|`. -/
theorem greedyVertexDisjoint_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α β : ℕ} {χ : E → Option ℕ}
    {U Φ : Finset (Vizing.UFan V E)} (hU : G.IsSeparableUFans κ χ U)
    (hΦU : Φ ⊆ U) (hΦpr : ∀ f ∈ Φ, f.IsPrimed α β)
    (pickFan : (S : Finset (Vizing.UFan V E)) → S.Nonempty → Vizing.UFan V E)
    (hpick : ∀ S hS, pickFan S hS ∈ S) :
    let Φ₀ := greedyVertexDisjoint pickFan hpick Φ
    EdgeGraph.IsPrimedDisjoint α β U Φ₀ ∧ Φ.card ≤ 4 * Φ₀.card := by
  intro Φ₀
  have hsub : Φ₀ ⊆ Φ := greedyVertexDisjoint_subset pickFan hpick Φ
  have hdisj : EdgeGraph.IsPrimedDisjoint α β U Φ₀ :=
    ⟨Finset.Subset.trans hsub hΦU,
     fun f hf => hΦpr f (hsub hf),
     greedyVertexDisjoint_pairwise_disjoint pickFan hpick Φ⟩
  refine ⟨hdisj, ?_⟩
  have hcover : Φ ⊆ Φ₀.biUnion fun f => Φ.filter fun g => ¬ Disjoint g.vertices f.vertices := by
    intro g hg
    obtain ⟨f, hfΦ₀, hnd⟩ := greedyVertexDisjoint_maximal pickFan hpick Φ g hg
    exact Finset.mem_biUnion.mpr ⟨f, hfΦ₀, Finset.mem_filter.mpr ⟨hg, hnd⟩⟩
  have hdeg : ∀ f ∈ Φ₀, (Φ.filter fun g => ¬ Disjoint g.vertices f.vertices).card ≤ 4 := by
    intro f hfΦ₀
    have hfΦ : f ∈ Φ := hsub hfΦ₀
    have hfU : f ∈ U := hΦU hfΦ
    have hfv : G.IsUFan κ χ f := hU.isUFan hfU
    let nbrs : Finset (Vizing.UFan V E) :=
      f.vertices.biUnion fun x => (Φ.erase f).filter fun g => x ∈ g.vertices
    have hsub_nbrs : (Φ.filter fun g => ¬ Disjoint g.vertices f.vertices) ⊆ insert f nbrs := by
      intro g hg
      rw [Finset.mem_filter] at hg
      by_cases hgf : g = f
      · subst hgf; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rw [Finset.not_disjoint_iff] at hg
        obtain ⟨x, hxg, hxf⟩ := hg.2
        exact Finset.mem_biUnion.mpr ⟨x, hxf, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hgf, hg.1⟩, hxg⟩⟩
    have hper_v : ∀ x ∈ f.vertices, ((Φ.erase f).filter fun g => x ∈ g.vertices).card ≤ 1 := by
      intro x hxf
      rw [Finset.card_le_one]
      intro g₁ hg₁ g₂ hg₂
      rw [Finset.mem_filter] at hg₁ hg₂
      have hg₁ne : g₁ ≠ f := (Finset.mem_erase.mp hg₁.1).1
      have hg₁Φ : g₁ ∈ Φ := (Finset.mem_erase.mp hg₁.1).2
      have hg₂ne : g₂ ≠ f := (Finset.mem_erase.mp hg₂.1).1
      have hg₂Φ : g₂ ∈ Φ := (Finset.mem_erase.mp hg₂.1).2
      have hfc := colorAt_eq_alpha_or_beta_of_isPrimed hfv (hΦpr f hfΦ) hxf
      have hg₁c := colorAt_eq_alpha_or_beta_of_isPrimed (hU.isUFan (hΦU hg₁Φ)) (hΦpr g₁ hg₁Φ) hg₁.2
      have hg₂c := colorAt_eq_alpha_or_beta_of_isPrimed (hU.isUFan (hΦU hg₂Φ)) (hΦpr g₂ hg₂Φ) hg₂.2
      rcases hfc with hfa | hfb
      · have h1 : g₁.colorAt x = some β :=
          hg₁c.resolve_left fun h => hg₁ne (hU.eq_of_colorAt (hΦU hg₁Φ) hfU h hfa)
        have h2 : g₂.colorAt x = some β :=
          hg₂c.resolve_left fun h => hg₂ne (hU.eq_of_colorAt (hΦU hg₂Φ) hfU h hfa)
        exact hU.eq_of_colorAt (hΦU hg₁Φ) (hΦU hg₂Φ) h1 h2
      · have h1 : g₁.colorAt x = some α :=
          hg₁c.resolve_right fun h => hg₁ne (hU.eq_of_colorAt (hΦU hg₁Φ) hfU h hfb)
        have h2 : g₂.colorAt x = some α :=
          hg₂c.resolve_right fun h => hg₂ne (hU.eq_of_colorAt (hΦU hg₂Φ) hfU h hfb)
        exact hU.eq_of_colorAt (hΦU hg₁Φ) (hΦU hg₂Φ) h1 h2
    have hnbrs_le : nbrs.card ≤ 3 := by
      calc nbrs.card
          ≤ ∑ x ∈ f.vertices, ((Φ.erase f).filter fun g => x ∈ g.vertices).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ f.vertices, 1 := Finset.sum_le_sum hper_v
        _ = f.vertices.card := by simp
        _ = 3 := hfv.card_vertices
    calc (Φ.filter fun g => ¬ Disjoint g.vertices f.vertices).card
        ≤ (insert f nbrs).card := Finset.card_le_card hsub_nbrs
      _ ≤ nbrs.card + 1 := Finset.card_insert_le _ _
      _ ≤ 4 := by omega
  calc Φ.card
      ≤ (Φ₀.biUnion fun f => Φ.filter fun g => ¬ Disjoint g.vertices f.vertices).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ f ∈ Φ₀, (Φ.filter fun g => ¬ Disjoint g.vertices f.vertices).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _f ∈ Φ₀, 4 := Finset.sum_le_sum hdeg
    _ = 4 * Φ₀.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-! ### Additional properties of `Vizing.EdgeGraph.activateUFansK` and color counts -/

/-- Each activation step in `activateUFansK` colors `1` edge and removes at most `2` u-fans from
`st.ufans` (the activated u-fan `f` and at most `1` damaged u-fan; merge-blocking removes the
u-fan at the far endpoint `z` of `P_u` only from `st.primed`, never from `st.ufans`).
Consequently, `|st.ufans| ≤ |r.1.ufans| + 2 * |r.2.1|`. -/
theorem activateUFansK_card_ufans_le_add_two_mul_colored [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α β : ℕ}
    (pickFan : (Φ : Finset (Vizing.UFan V E)) → Φ.Nonempty → Vizing.UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {st : EdgeGraph.PrimeState V E}
    (hχ : G.IsPartialColoring κ st.coloring)
    (hU : G.IsSeparableUFans κ st.coloring st.ufans)
    (hΦ : EdgeGraph.IsPrimedDisjoint α β st.ufans st.primed) :
    let r := G.activateUFansK κ pickFan hpick st
    st.ufans.card ≤ r.1.ufans.card + 2 * r.2.1.card := by
  unfold EdgeGraph.activateUFansK
  by_cases hne : st.primed.Nonempty
  · simp only [hne, ↓reduceDIte]
    let f := pickFan st.primed hne
    have hfΦ : f ∈ st.primed := hpick st.primed hne
    have hD0 : G.IsDeadABEdges st.coloring α β st.primed ∅ :=
      ⟨fun _ h => absurd h (Finset.notMem_empty _),
       fun _ h => absurd h (Finset.notMem_empty _),
       fun _ h => absurd h (Finset.notMem_empty _)⟩
    have hstep := EdgeGraph.activateUFansStepK_spec hχ hU hΦ hD0 hfΦ
    obtain ⟨hext1, _, hU1, hΦ1, hUdrop1, _, _, _hΦlt1, _, _, _, _, _⟩ := hstep
    set r1 := G.activateUFansStepK κ st f
    have hih := activateUFansK_card_ufans_le_add_two_mul_colored pickFan hpick hext1.1 hU1 hΦ1
    set r' := G.activateUFansK κ pickFan hpick r1.1
    have hD0' : G.IsDeadABEdges r1.1.coloring α β r1.1.primed ∅ :=
      ⟨fun _ h => absurd h (Finset.notMem_empty _),
       fun _ h => absurd h (Finset.notMem_empty _),
       fun _ h => absurd h (Finset.notMem_empty _)⟩
    have hspec' := EdgeGraph.activateUFansK_spec_aux pickFan hpick hext1.1 hU1 hΦ1 hD0'
    have hnot_mem : r1.2.1 ∉ r'.2.1 := by
      intro hmem
      have huncol := EdgeGraph.mem_uncolored.mp (hspec'.2.1 hmem)
      exact hext1.2.1 r1.2.1 (Finset.mem_singleton_self _) huncol.2
    have hcard_ins : (insert r1.2.1 r'.2.1).card = r'.2.1.card + 1 :=
      Finset.card_insert_of_notMem hnot_mem
    dsimp only at hih ⊢
    omega
  · simp only [hne, ↓reduceDIte, Finset.card_empty, Nat.mul_zero, Nat.add_zero]
    exact le_rfl
termination_by st.primed.card

/-- `activateUFansStepK` leaves all edges outside `G.edges` unchanged. -/
theorem activateUFansStepK_eq_of_not_mem_edges [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {st : EdgeGraph.PrimeState V E}
    (hχ : G.IsPartialColoring κ st.coloring) {f : Vizing.UFan V E}
    (hf : G.IsUFan κ st.coloring f) {e : E} (he : e ∉ G.edges) :
    (G.activateUFansStepK κ st f).1.coloring e = st.coloring e := by
  classical
  dsimp only [EdgeGraph.activateUFansStepK]
  have hα_Icc : f.alpha ∈ Finset.Icc 1 κ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.1).1
  have hβ_Icc : f.beta ∈ Finset.Icc 1 κ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.2.1).1
  set useLeaf1 := G.maxAltPathEnd κ st.coloring f.alpha f.beta f.center ≠ f.leaf₁
  set chosen := if useLeaf1 then f.leaf₁ else f.leaf₂
  set eChosen := if useLeaf1 then f.edge₁ else f.edge₂
  have heCh_mem : eChosen ∈ G.edges := by
    dsimp only [eChosen]
    split_ifs
    · exact hf.2.2.2.2.1
    · exact hf.2.2.2.2.2.2.2.1
  have hβ_ch : f.beta ∈ G.miss κ st.coloring chosen := by
    dsimp only [chosen]
    split_ifs
    · exact hf.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hf.2.2.2.2.2.2.2.2.2.2.2.2
  have hPc := EdgeGraph.maxAltPath_spec hχ hα_Icc hβ_Icc (Or.inr hβ_ch)
  have he_ne : e ≠ eChosen := fun h => he (h ▸ heCh_mem)
  have he_not_P : e ∉ G.maxAltPath κ st.coloring f.alpha f.beta chosen := fun h =>
    he (hPc.1.1.edges_mem h)
  rw [Function.update_of_ne he_ne, flipPath_of_not_mem _ _ _ he_not_P]

/-- `activateUFansK` leaves all edges outside `G.edges` unchanged. -/
theorem activateUFansK_eq_of_not_mem_edges [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α β : ℕ}
    (pickFan : (Φ : Finset (Vizing.UFan V E)) → Φ.Nonempty → Vizing.UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {st : EdgeGraph.PrimeState V E}
    (hχ : G.IsPartialColoring κ st.coloring)
    (hU : G.IsSeparableUFans κ st.coloring st.ufans)
    (hΦ : EdgeGraph.IsPrimedDisjoint α β st.ufans st.primed)
    {e : E} (he : e ∉ G.edges) :
    (G.activateUFansK κ pickFan hpick st).1.coloring e = st.coloring e := by
  unfold EdgeGraph.activateUFansK
  by_cases hne : st.primed.Nonempty
  · simp only [hne, ↓reduceDIte]
    let f := pickFan st.primed hne
    have hfΦ : f ∈ st.primed := hpick st.primed hne
    have hD0 : G.IsDeadABEdges st.coloring α β st.primed ∅ :=
      ⟨fun _ h => absurd h (Finset.notMem_empty _),
       fun _ h => absurd h (Finset.notMem_empty _),
       fun _ h => absurd h (Finset.notMem_empty _)⟩
    have hstep := EdgeGraph.activateUFansStepK_spec hχ hU hΦ hD0 hfΦ
    obtain ⟨hext1, _, hU1, hΦ1, _, _, _, _hΦlt1, _, _, _, _, _⟩ := hstep
    set r1 := G.activateUFansStepK κ st f
    have hih := activateUFansK_eq_of_not_mem_edges pickFan hpick hext1.1 hU1 hΦ1 he
    have h1 := activateUFansStepK_eq_of_not_mem_edges hχ (hU.isUFan (hΦ.1 hfΦ)) he
    exact hih.trans h1
  · simp only [hne, ↓reduceDIte]
termination_by st.primed.card

/-- For distinct colors `α ≠ β`, the two color classes are disjoint subsets of `G.edges`, so
`m_α + m_β ≤ |E(G)|`. -/
theorem colorCount_add_le_edges [DecidableEq E] (G : EdgeGraph V E) (χ : E → Option ℕ)
    {α β : ℕ} (hαβ : α ≠ β) :
    G.colorCount χ α + G.colorCount χ β ≤ G.edges.card := by
  have hdisj : Disjoint (G.colorClass χ α) (G.colorClass χ β) := by
    rw [Finset.disjoint_left]
    intro e hα hβ
    rw [EdgeGraph.mem_colorClass] at hα hβ
    exact hαβ (Option.some.inj (hα.2.symm.trans hβ.2))
  have hsub : G.colorClass χ α ∪ G.colorClass χ β ⊆ G.edges := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact (EdgeGraph.mem_colorClass.mp h).1
    · exact (EdgeGraph.mem_colorClass.mp h).1
  rw [EdgeGraph.colorCount, EdgeGraph.colorCount, ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card hsub

/-! ### Exponential decay inequalities (`(1 - 1 / N)^N ≤ 1 / 2`) -/

/-- Bernoulli's inequality on `ℝ` for non-negative `x`: `1 + n * x ≤ (1 + x) ^ n`. -/
private theorem one_add_mul_le_pow_real {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ (k : ℝ) * x * x := mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hx) hx
    have h2 : (1 + (k : ℝ) * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    linarith

/-- For every positive integer `N ≥ 1`, `(1 - 1 / N)^N ≤ 1 / 2` (used for Section 6's step
`(1 - 1 / μ²)^{μ²} ≤ 1 / 2` and for the repaired per-iteration factor `1 / (6 * μ²)`). -/
theorem one_sub_inv_pow_le_half {N : ℕ} (hN : 1 ≤ N) :
    (1 - 1 / (N : ℝ)) ^ N ≤ 1 / 2 := by
  by_cases hN1 : N = 1
  · subst hN1; norm_num
  · have hN2 : 2 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hNm1pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN, Nat.cast_one]
    let x : ℝ := 1 / ((N - 1 : ℕ) : ℝ)
    have hx : 0 ≤ x := div_nonneg zero_le_one (le_of_lt hNm1pos)
    have hbern : 2 ≤ (1 + x) ^ N := by
      have h1 := one_add_mul_le_pow_real hx N
      have h2 : (1 : ℝ) ≤ (N : ℝ) * x := by
        dsimp only [x]
        rw [mul_one_div, le_div_iff₀ hNm1pos, one_mul, hcast]
        linarith
      linarith
    have hprod : (1 - 1 / (N : ℝ)) * (1 + x) = 1 := by
      dsimp only [x]
      rw [hcast]
      have hNm1ne : (N : ℝ) - 1 ≠ 0 := by linarith
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
      field_simp [hNne, hNm1ne]
      ring
    have hpow_prod : (1 - 1 / (N : ℝ)) ^ N * (1 + x) ^ N = 1 := by
      rw [← mul_pow, hprod, one_pow]
    have hnonneg : 0 ≤ (1 - 1 / (N : ℝ)) ^ N := by
      apply pow_nonneg
      have h1 : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one hNpos]; exact_mod_cast hN
      linarith
    nlinarith

/-- Corollary for `N = μ²`: `(1 - 1 / μ²)^{μ²} ≤ 1 / 2` for every `μ ≥ 1` (`colorsmall.tex:16`). -/
theorem one_sub_inv_sq_pow_le_half {μ : ℕ} (hμ : 1 ≤ μ) :
    (1 - 1 / (μ : ℝ) ^ 2) ^ (μ ^ 2) ≤ 1 / 2 := by
  have h1 : 1 ≤ μ ^ 2 := by nlinarith
  simpa only [Nat.cast_pow] using one_sub_inv_pow_le_half h1

/-- For every `M ≥ 1`, `(1 - 1 / (6 * M))^M ≤ 9 / 10`.
Proof: raising to the 6th power gives `(1 - 1 / (6 * M))^{6 * M} ≤ 1 / 2 < (9 / 10)^6`. -/
theorem one_sub_inv_six_pow_le {M : ℕ} (hM : 1 ≤ M) :
    (1 - 1 / (6 * (M : ℝ))) ^ M ≤ 9 / 10 := by
  have h6M : 1 ≤ 6 * M := by omega
  have hhalf : (1 - 1 / (6 * (M : ℝ))) ^ (6 * M) ≤ 1 / 2 := by
    have h := one_sub_inv_pow_le_half h6M
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have hpow6 : ((1 - 1 / (6 * (M : ℝ))) ^ M) ^ 6 ≤ 1 / 2 := by
    rw [← pow_mul, Nat.mul_comm M 6]
    exact hhalf
  by_contra hlt
  push Not at hlt
  have hge : (9 / 10 : ℝ) ^ 6 ≤ ((1 - 1 / (6 * (M : ℝ))) ^ M) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) (le_of_lt hlt) 6
  have h910 : (1 / 2 : ℝ) < (9 / 10 : ℝ) ^ 6 := by norm_num
  linarith

end VizingDet
