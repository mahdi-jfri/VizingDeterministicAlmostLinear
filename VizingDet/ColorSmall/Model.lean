module

public import VizingDet.ColorSmall.Basic
public import VizingDet.Main.Specs
import Mathlib.Tactic.Ring

/-!
# Model and single-iteration specification of `Color-Small` (Section 6)

This file defines the mathematical model of `Color-Small` (Section 6, `colorsmall.tex`, lines
13–17) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2), and proves its
single-iteration specification:

* **Bridges between `UFan3` and `Vizing.UFan`**: `toVizingUFans` and `ofVizingUFans` transport a
  separable collection `U : Finset (UFan3 V E)` back and forth to `Finset (Vizing.UFan V E)`,
  preserving separability and cardinality, and mapping `ufansOfType U {α, β}` to `{α, β}`-primed
  u-fans (`Vizing.UFan.IsPrimed α β`). Because every member of a separable collection of u-fans
  (`IsSeparableUFans`) is non-damaged (`colorLeaf₁ = colorLeaf₂`), `ofVizingUFans ∘ toVizingUFans`
  is the identity on `U`, and `Vizing.EdgeGraph.activateUFansK` (which supports both orientations
  `(α, β)` and `(β, α)`) applies directly once we extract a pairwise vertex-disjoint subset.
* **Single iteration (`colorSmallStep`)**: finds a most common type `τ* = {α, β}` in `U` (via the
  picker `pickType`), extracts a maximal pairwise vertex-disjoint subset `Φ₀ ⊆ Φ` of the u-fans of
  type `{α, β}` (`greedyVertexDisjoint`), and activates `Φ₀` via `Vizing.EdgeGraph.activateUFansK`
  (the merge-blocking repair of [ABBC2025, Algorithm 8] in `VizingNearLinear`), dropping activated
  and damaged u-fans from `U`.
* **Single-iteration specification (`colorSmallStep_spec`)**: proves extension (`G.ExtendsTo`),
  separability of `U' ⊆ U`, `|U'| + |C| ≤ |U| ≤ |U'| + 2 * |C|`, progress
  `|U| ≤ 6 * μ² * |C|`, step bound `steps ≤ 16 * m` (with no `n` term), and preservation of edges
  outside `G.edges`.
* **Full loop (`colorSmallLoop`, `colorSmall`, `colorSmallDefault`)**: repeats `colorSmallStep` for
  at most `μ²` iterations, stopping early when `U = ∅`.

Departure from the paper: Section 6 (`colorsmall.tex:15-16`) activates all `ℓ` u-fans of type `τ*`
sequentially and claims `ℓ` newly colored edges in `O(n log μ)` time. As in [ABBC2025, Algorithm 8],
coloring `(u, chosen) ← c_f(u)` merges `P_u` and `P_chosen`, and u-fans of the same type `{α, β}`
can also share vertices (one assigning `α`, the other `β`), allowing later activations to re-walk
earlier paths and causing `Ω(ℓ²)` steps; furthermore, activating one u-fan can damage another of
type `τ*`, so an iteration need not color all `ℓ` edges. Here each iteration first extracts a
greedy maximal vertex-disjoint subset `Φ₀ ⊆ Φ` (`|Φ₀| ≥ |Φ| / 4`) and runs
`Vizing.EdgeGraph.activateUFansK` with merge-blocking (`|C| ≥ ⌈|Φ₀| / 3⌉`, `≤ 2 (m_α + m_β) + 14 |Φ₀|`
steps). This keeps the step count `O(m)` per iteration (independent of `n`), keeps
`|U| - |U'| ≤ 2 |C|`, and still colors at least `λ / 20 ≥ λ / 100` edges in `μ²` iterations. See
`corrections/paper.md`, "`Color-Small`, activating the u-fans of one type".
-/

@[expose] public section

namespace VizingDet

open Vizing

variable {V E : Type*}

/-! ### Bridges between `Finset (UFan3 V E)` and `Finset (Vizing.UFan V E)` -/

/-- Project a collection of `UFan3` u-fans to `Vizing.UFan` via `UFan3.toUFan`. -/
def toVizingUFans [DecidableEq V] [DecidableEq E] (U : Finset (UFan3 V E)) :
    Finset (Vizing.UFan V E) :=
  U.image UFan3.toUFan

/-- Embed a collection of `Vizing.UFan` u-fans into `UFan3` via `UFan3.ofUFan`. -/
def ofVizingUFans [DecidableEq V] [DecidableEq E] (U : Finset (Vizing.UFan V E)) :
    Finset (UFan3 V E) :=
  U.image UFan3.ofUFan

theorem IsSeparableUFans.toVizingUFans_isSeparableUFans [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparableUFans G μ χ U) :
    G.IsSeparableUFans μ χ (toVizingUFans U) := by
  have heq : EdgeGraph.asUComponents (toVizingUFans U) =
      U.image (fun f => Vizing.UComponent.fan f.toUFan) := by
    simp only [EdgeGraph.asUComponents, toVizingUFans, Finset.image_image]
    rfl
  rw [EdgeGraph.IsSeparableUFans, heq]
  exact hU.toUComponents_isSeparable

theorem ofVizingUFans_eq_ofUComponents [DecidableEq V] [DecidableEq E]
    (U : Finset (Vizing.UFan V E)) :
    ofVizingUFans U = ofUComponents (EdgeGraph.asUComponents U) := by
  ext f
  simp only [ofVizingUFans, Finset.mem_image, mem_ofUComponents, EdgeGraph.mem_asUComponents]

theorem ofVizingUFans_isSeparableUFans [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (Vizing.UFan V E)}
    (hU : G.IsSeparableUFans μ χ U) :
    IsSeparableUFans G μ χ (ofVizingUFans U) := by
  rw [ofVizingUFans_eq_ofUComponents]
  exact isSeparableUFans_ofUComponents hU

theorem card_ofVizingUFans [DecidableEq V] [DecidableEq E] (U : Finset (Vizing.UFan V E)) :
    (ofVizingUFans U).card = U.card :=
  Finset.card_image_of_injective U UFan3.ofUFan_injective

theorem IsSeparableUFans.card_toVizingUFans [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparableUFans G μ χ U) :
    (toVizingUFans U).card = U.card := by
  refine Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq => ?_
  have h1 := UFan3.ofUFan_toUFan (hU.mem_ufan f₁ hf₁).colorLeaf₁_eq_leaf₂
  have h2 := UFan3.ofUFan_toUFan (hU.mem_ufan f₂ hf₂).colorLeaf₁_eq_leaf₂
  rw [← h1, ← h2, heq]

theorem IsSeparableUFans.ofVizingUFans_toVizingUFans [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparableUFans G μ χ U) :
    ofVizingUFans (toVizingUFans U) = U := by
  ext f
  simp only [ofVizingUFans, toVizingUFans, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨f₀, hf₀U, rfl⟩, rfl⟩
    rwa [UFan3.ofUFan_toUFan (hU.mem_ufan f₀ hf₀U).colorLeaf₁_eq_leaf₂]
  · intro hfU
    exact ⟨f.toUFan, ⟨f, hfU, rfl⟩, UFan3.ofUFan_toUFan (hU.mem_ufan f hfU).colorLeaf₁_eq_leaf₂⟩

theorem ufansOfType_toVizingUFans_isPrimed [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparableUFans G μ χ U) {α β : ℕ} {g : Vizing.UFan V E}
    (hg : g ∈ toVizingUFans (ufansOfType U {α, β})) :
    g.IsPrimed α β := by
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
  rw [ufansOfType, Finset.mem_filter] at hf
  have hfu := hU.mem_ufan f hf.1
  have htype : ({f.colorCenter, f.colorLeaf₁} : Finset ℕ) = {α, β} := by
    rw [← hfu.type_eq, hf.2]
  have h1 : f.colorCenter ∈ ({α, β} : Finset ℕ) := by rw [← htype]; simp
  have h2 : f.colorLeaf₁ ∈ ({α, β} : Finset ℕ) := by rw [← htype]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  simp only [Vizing.UFan.IsPrimed, UFan3.toUFan]
  rcases h1 with hc | hc <;> rcases h2 with hl | hl
  · exact absurd (hc.trans hl.symm) hfu.colorCenter_ne_leaf₁
  · exact Or.inl ⟨hc, hl⟩
  · exact Or.inr ⟨hc, hl⟩
  · exact absurd (hc.trans hl.symm) hfu.colorCenter_ne_leaf₁

/-! ### Single iteration of `Color-Small` -/

/-- **One iteration of `Color-Small`** (Section 6, `colorsmall.tex:15-16`), returning
`(χ', U', newlyColoredEdges, steps)`:
1. Pick a most common type `τ* = {α, β}` in `U` via `pickType` (cost: `4 * |U| + 1` steps to scan
   `U`, count type occurrences in a map, find the maximum, and collect `Φ = ufansOfType U {α, β}`).
2. Greedily extract a maximal pairwise vertex-disjoint subset `Φ₀ ⊆ Φ` via `greedyVertexDisjoint`
   (cost: `9 * |Φ|` steps to check, mark, and unmark the `3` vertices of each u-fan).
3. Activate `Φ₀` using `Vizing.EdgeGraph.activateUFansK` (which flips only `{α, β}`-alternating
   paths and drops activated and damaged u-fans from `U`, at cost `act.2.2`).

Departure from the paper: `colorsmall.tex:15-16` activates all `ℓ` u-fans of type `τ*` in sequence
without vertex-disjointness or merge-blocking. See the module docstring and `corrections/paper.md`,
"`Color-Small`, activating the u-fans of one type". -/
noncomputable def colorSmallStep [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ : ℕ)
    (pickType : (U : Finset (UFan3 V E)) → U.Nonempty → ℕ × ℕ)
    (pickFan : (Φ : Finset (Vizing.UFan V E)) → Φ.Nonempty → Vizing.UFan V E)
    (hpickFan : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (hne : U.Nonempty) :
    (E → Option ℕ) × Finset (UFan3 V E) × Finset E × ℕ :=
  let ab := pickType U hne
  let Φ := ufansOfType U {ab.1, ab.2}
  let Uv := toVizingUFans U
  let Φv := toVizingUFans Φ
  let Φ0v := greedyVertexDisjoint pickFan hpickFan Φv
  let act := G.activateUFansK μ pickFan hpickFan ⟨χ, Uv, Φ0v⟩
  let U' := ofVizingUFans act.1.ufans
  let steps := 4 * U.card + 1 + 9 * Φ.card + act.2.2
  (act.1.coloring, U', act.2.1, steps)

/-- Complete single-iteration specification of `colorSmallStep`. -/
theorem colorSmallStep_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ}
    {pickType : (U : Finset (UFan3 V E)) → U.Nonempty → ℕ × ℕ}
    (hpickType : IsMostCommonTypePicker V E pickType)
    (pickFan : (Φ : Finset (Vizing.UFan V E)) → Φ.Nonempty → Vizing.UFan V E)
    (hpickFan : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U) (hne : U.Nonempty) :
    let r := colorSmallStep G μ pickType pickFan hpickFan χ U hne
    G.ExtendsTo μ χ r.1 r.2.2.1 ∧
    r.2.2.1 ⊆ G.uncolored χ ∧
    IsSeparableUFans G μ r.1 r.2.1 ∧
    r.2.1 ⊆ U ∧
    r.2.1.card + r.2.2.1.card ≤ U.card ∧
    U.card ≤ r.2.1.card + 2 * r.2.2.1.card ∧
    U.card ≤ 6 * μ ^ 2 * r.2.2.1.card ∧
    r.2.2.2 ≤ 16 * G.edges.card ∧
    (∀ e, e ∉ G.edges → r.1 e = χ e) := by
  dsimp only [colorSmallStep]
  set ab := pickType U hne
  set Φ := ufansOfType U {ab.1, ab.2}
  set Uv := toVizingUFans U
  set Φv := toVizingUFans Φ
  set Φ0v := greedyVertexDisjoint pickFan hpickFan Φv
  set st : EdgeGraph.PrimeState V E := ⟨χ, Uv, Φ0v⟩
  set act := G.activateUFansK μ pickFan hpickFan st
  have hvalid : ∀ f ∈ U, f.colorCenter ≠ f.colorLeaf₁ ∧ f.colorLeaf₁ = f.colorLeaf₂ :=
    fun f hf => ⟨(hU.mem_ufan f hf).colorCenter_ne_leaf₁, (hU.mem_ufan f hf).colorLeaf₁_eq_leaf₂⟩
  have hmc : IsMostCommonType U ab.1 ab.2 := hpickType U hne hvalid
  have hΦ_sub_U : Φ ⊆ U := Finset.filter_subset _ _
  have hUv_sep : G.IsSeparableUFans μ χ Uv := hU.toVizingUFans_isSeparableUFans
  have hUv_card : Uv.card = U.card := hU.card_toVizingUFans
  have hΦv_sub_Uv : Φv ⊆ Uv := Finset.image_subset_image hΦ_sub_U
  have hΦv_card : Φv.card = Φ.card := (hU.subset hΦ_sub_U).card_toVizingUFans
  have hΦv_pr : ∀ g ∈ Φv, g.IsPrimed ab.1 ab.2 := fun g hg =>
    ufansOfType_toVizingUFans_isPrimed hU hg
  obtain ⟨hΦ0_pd, hΦ_le_4Φ0⟩ := greedyVertexDisjoint_spec hUv_sep hΦv_sub_Uv hΦv_pr pickFan hpickFan
  have hD0 : G.IsDeadABEdges st.coloring ab.1 ab.2 st.primed ∅ :=
    ⟨fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hspec := EdgeGraph.activateUFansK_spec_aux pickFan hpickFan hχ hUv_sep hΦ0_pd hD0
  obtain ⟨hext, hC_uncol, hU'_v_sep, _, hΦ0_le_3C, _, _, hU'_add_C, _, _, _, _, _⟩ := hspec
  have hU_le_add_2C : Uv.card ≤ act.1.ufans.card + 2 * act.2.1.card :=
    activateUFansK_card_ufans_le_add_two_mul_colored (st := st) pickFan hpickFan hχ hUv_sep hΦ0_pd
  have hsteps_act : act.2.2 ≤ 2 * (G.colorCount χ ab.1 + G.colorCount χ ab.2) + 14 * Φ0v.card :=
    EdgeGraph.lemma_8_10_exact_kappa pickFan hpickFan hχ hUv_sep hΦ0_pd
  have hU'_sep : IsSeparableUFans G μ act.1.coloring (ofVizingUFans act.1.ufans) :=
    ofVizingUFans_isSeparableUFans hU'_v_sep
  have hU'_card : (ofVizingUFans act.1.ufans).card = act.1.ufans.card :=
    card_ofVizingUFans act.1.ufans
  have hU'_v_sub_Uv : act.1.ufans ⊆ Uv := by
    -- Every u-fan surviving in `activateUFansK` belongs to the initial `Uv`.
    have hsub_gen : ∀ (st0 : EdgeGraph.PrimeState V E),
        (G.activateUFansK μ pickFan hpickFan st0).1.ufans ⊆ st0.ufans := by
      intro st0
      induction hsz : st0.primed.card using Nat.strong_induction_on generalizing st0 with
      | _ n ih =>
        unfold EdgeGraph.activateUFansK
        by_cases hne0 : st0.primed.Nonempty
        · simp only [hne0, ↓reduceDIte]
          let f := pickFan st0.primed hne0
          let r1 := G.activateUFansStepK μ st0 f
          have hf0 : f ∈ st0.primed := hpickFan st0.primed hne0
          have hr1_sub_p : r1.1.primed ⊆ st0.primed.erase f := by
            intro g hg
            simp only [r1, EdgeGraph.activateUFansStepK, Finset.mem_filter] at hg
            exact Finset.mem_erase.mpr ⟨hg.2.1, hg.1⟩
          have hr1_lt : r1.1.primed.card < n := by
            have h1 := Finset.card_le_card hr1_sub_p
            rw [Finset.card_erase_of_mem hf0] at h1
            have hpos : 0 < st0.primed.card := Finset.card_pos.mpr hne0
            omega
          have hr1_sub_u : r1.1.ufans ⊆ st0.ufans := by
            intro g hg
            simp only [r1, EdgeGraph.activateUFansStepK, Finset.mem_filter] at hg
            exact hg.1
          exact Finset.Subset.trans (ih _ hr1_lt r1.1 rfl) hr1_sub_u
        · simp only [hne0, ↓reduceDIte]
          exact Finset.Subset.refl _
    exact hsub_gen st
  have hU'_sub_U : ofVizingUFans act.1.ufans ⊆ U := by
    rw [← hU.ofVizingUFans_toVizingUFans]
    exact Finset.image_subset_image hU'_v_sub_Uv
  have havg : 2 * U.card ≤ μ ^ 2 * Φ.card := hmc.two_mul_card_le hU
  have hprog : U.card ≤ 6 * μ ^ 2 * act.2.1.card := by
    have h1 : Φ.card ≤ 12 * act.2.1.card := by
      calc Φ.card
          = Φv.card := hΦv_card.symm
        _ ≤ 4 * Φ0v.card := hΦ_le_4Φ0
        _ ≤ 4 * (3 * act.2.1.card) := Nat.mul_le_mul_left 4 hΦ0_le_3C
        _ = 12 * act.2.1.card := by ring
    have h2 : 2 * U.card ≤ μ ^ 2 * (12 * act.2.1.card) :=
      le_trans havg (Nat.mul_le_mul_left (μ ^ 2) h1)
    have h3 : μ ^ 2 * (12 * act.2.1.card) = 2 * (6 * μ ^ 2 * act.2.1.card) := by ring
    omega
  have hsteps_bound : 4 * U.card + 1 + 9 * Φ.card + act.2.2 ≤ 16 * G.edges.card := by
    have h2U : 2 * U.card ≤ G.edges.card := hU.toIsSeparable.two_mul_card_le_edges
    have hUpos : 1 ≤ U.card := Finset.card_pos.mpr hne
    have hΦ_le_U : Φ.card ≤ U.card := Finset.card_le_card hΦ_sub_U
    have hΦ0_le_Φ : Φ0v.card ≤ Φ.card := by
      rw [← hΦv_card]
      exact Finset.card_le_card (greedyVertexDisjoint_subset pickFan hpickFan Φv)
    have hcnt : G.colorCount χ ab.1 + G.colorCount χ ab.2 ≤ G.edges.card :=
      colorCount_add_le_edges G χ hmc.1
    omega
  have hout : ∀ e, e ∉ G.edges → act.1.coloring e = χ e := fun e he =>
    activateUFansK_eq_of_not_mem_edges pickFan hpickFan hχ hUv_sep hΦ0_pd he
  refine ⟨hext, hC_uncol, hU'_sep, hU'_sub_U, ?_, ?_, hprog, hsteps_bound, hout⟩
  · rw [hU'_card, ← hUv_card]; exact hU'_add_C
  · rw [hU'_card, ← hUv_card]; exact hU_le_add_2C

/-! ### Full `Color-Small` loop and canonical wrapper -/

/-- The iteration loop of `Color-Small`: runs up to `k` iterations of `colorSmallStep`, stopping
early as soon as `U` is empty. Returns `(χ', U', newlyColoredEdges, steps)`. -/
noncomputable def colorSmallLoop [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ : ℕ)
    (pickType : (U : Finset (UFan3 V E)) → U.Nonempty → ℕ × ℕ)
    (pickFan : (Φ : Finset (Vizing.UFan V E)) → Φ.Nonempty → Vizing.UFan V E)
    (hpickFan : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ) :
    ℕ → (E → Option ℕ) → Finset (UFan3 V E) →
    (E → Option ℕ) × Finset (UFan3 V E) × Finset E × ℕ
  | 0, χ, U => (χ, U, ∅, 0)
  | k + 1, χ, U =>
      if hne : U.Nonempty then
        let r := colorSmallStep G μ pickType pickFan hpickFan χ U hne
        let r' := colorSmallLoop G μ pickType pickFan hpickFan k r.1 r.2.1
        (r'.1, r'.2.1, r.2.2.1 ∪ r'.2.2.1, r.2.2.2 + r'.2.2.2)
      else
        (χ, U, ∅, 0)

/-- **The algorithm `Color-Small`** (Section 6, `colorsmall.tex:13-17`):
runs `colorSmallLoop` for at most `μ²` iterations (stopping early if `U` becomes empty), returning
`(χ', newlyColoredEdges, totalSteps)`. The `+ 1` step accounts for the initial emptiness check. -/
noncomputable def colorSmall [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ : ℕ)
    (pickType : (U : Finset (UFan3 V E)) → U.Nonempty → ℕ × ℕ)
    (pickFan : (Φ : Finset (Vizing.UFan V E)) → Φ.Nonempty → Vizing.UFan V E)
    (hpickFan : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (χ : E → Option ℕ) (U : Finset (UFan3 V E)) :
    (E → Option ℕ) × Finset E × ℕ :=
  let r := colorSmallLoop G μ pickType pickFan hpickFan (μ ^ 2) χ U
  (r.1, r.2.2.1, r.2.2.2 + 1)

/-- Canonical deterministic instantiation of `Color-Small` using `defaultPickType` and
`defaultPickElem`. -/
noncomputable def colorSmallDefault [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E)) :
    (E → Option ℕ) × Finset E × ℕ :=
  colorSmall G μ defaultPickType defaultPickElem defaultPickElem_mem χ U

/-- `Color-Small` packaged in the shared `ColorSmallModel` interface (`VizingDet/Main/Specs.lean`)
for any deterministic type picker `pickType` and u-fan picker `pickFan`. -/
noncomputable def colorSmallModel [DecidableEq V] [DecidableEq E]
    (pickType : (U : Finset (UFan3 V E)) → U.Nonempty → ℕ × ℕ)
    (pickFan : (Φ : Finset (Vizing.UFan V E)) → Φ.Nonempty → Vizing.UFan V E)
    (hpickFan : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ) : ColorSmallModel V E :=
  fun G μ χ U =>
    let r := colorSmall G μ pickType pickFan hpickFan χ U
    ⟨r.1, r.2.2⟩

/-- Canonical `ColorSmallModel` instantiation of `Color-Small` using `defaultPickType` and
`defaultPickElem`. -/
noncomputable def colorSmallModelDefault [DecidableEq V] [DecidableEq E] : ColorSmallModel V E :=
  colorSmallModel defaultPickType defaultPickElem defaultPickElem_mem

end VizingDet
