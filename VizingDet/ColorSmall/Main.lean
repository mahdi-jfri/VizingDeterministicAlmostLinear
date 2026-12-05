module

public import VizingDet.ColorSmall.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of Lemma 4.2 (`Color-Small`, Section 6)

This file completes the analysis of `Color-Small` (Section 6, `colorsmall.tex`, lines 13–17) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2):

* **`colorSmallLoop_spec`**: inductive invariant over `k` iterations of `colorSmallLoop`, proving
  extension (`G.ExtendsTo`), separability of the remaining collection `U' ⊆ U`, the tight drop
  relation `|U'| + |C| ≤ |U| ≤ |U'| + 2 * |C|`, step bound `steps ≤ 16 * m * k`, preservation of
  edges outside `G.edges`, and exponential decay
  `|U'| ≤ |U| * (1 - 1 / (6 * μ²))^k`.
* **`lemma_4_2_strong`** and **`lemma_4_2`** (Lemma 4.2, `lem:Sinnamon`): given any partial
  `μ`-coloring `χ` and separable collection `U` of `λ = |U|` u-fans, `colorSmall` extends `χ` to a
  set `C ⊆ G.uncolored χ` with `λ ≤ 20 * |C|` (hence `λ ≤ 100 * |C|`, i.e., at least `λ / 100`
  uncolored edges) in at most `16 * (m * μ² + 1)` model steps (giving `O(m μ² log μ)` time once
  Section 8's balanced binary search trees implement each dictionary/map step in `O(log μ)` time),
  leaving all edges outside `G.edges` unchanged.
* **`lemma_4_2_default`**: specialization to the canonical picker-free function `colorSmallDefault`.
* **`lemma_4_2_nonvacuous`**: concrete non-vacuity witness on a 2-edge path showing that all
  hypotheses of `lemma_4_2` can hold simultaneously.

Departure from the paper: Section 6 (`colorsmall.tex:15-16`) claims that activating all `ℓ` u-fans
of the most common type `τ*` extends the coloring to `ℓ` edges in `O(n log μ)` time, giving
`|U| ≤ λ · (1 - 1 / μ²)^{μ²} ≤ λ / 2` and `≥ λ / 4 ≥ λ / 100` colored edges after `μ²` iterations.
Because sequential activation merges alternating paths and u-fans of type `τ*` may share vertices,
the model (`VizingDet/ColorSmall/Model.lean`) extracts a maximal pairwise vertex-disjoint subset
`Φ₀ ⊆ Φ` (`|Φ₀| ≥ |Φ| / 4`) and activates it via `Vizing.EdgeGraph.activateUFansK` with
merge-blocking (`|C_t| ≥ ⌈|Φ₀| / 3⌉ ≥ |U_t| / (6 μ²)` in `≤ 16 * m` steps per iteration, with no
`n` term). Using `one_sub_inv_pow_le_half` (the paper's `(1 - 1 / N)^N ≤ 1 / 2` inequality), after
`μ²` iterations `|U'| ≤ (9 / 10) * λ`, and since `|U| - |U'| ≤ 2 * |C|`, we still obtain
`|C| ≥ λ / 20 ≥ λ / 100` newly colored edges in `≤ 16 * (m * μ² + 1)` model steps. See
`corrections/paper.md`, "`Color-Small`, activating the u-fans of one type".
-/

@[expose] public section

namespace VizingDet

open Vizing

variable {V E : Type*}

/-! ### Multi-iteration invariant of `colorSmallLoop` -/

/-- Full inductive specification of `colorSmallLoop` over `k` iterations. -/
theorem colorSmallLoop_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ}
    {pickType : (U : Finset (UFan3 V E)) → U.Nonempty → ℕ × ℕ}
    (hpickType : IsMostCommonTypePicker V E pickType)
    (pickFan : (Φ : Finset (Vizing.UFan V E)) → Φ.Nonempty → Vizing.UFan V E)
    (hpickFan : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ) :
    ∀ (k : ℕ) {χ : E → Option ℕ} {U : Finset (UFan3 V E)},
      G.IsPartialColoring μ χ →
      IsSeparableUFans G μ χ U →
      let r := colorSmallLoop G μ pickType pickFan hpickFan k χ U
      G.ExtendsTo μ χ r.1 r.2.2.1 ∧
      r.2.2.1 ⊆ G.uncolored χ ∧
      IsSeparableUFans G μ r.1 r.2.1 ∧
      r.2.1 ⊆ U ∧
      r.2.1.card + r.2.2.1.card ≤ U.card ∧
      U.card ≤ r.2.1.card + 2 * r.2.2.1.card ∧
      r.2.2.2 ≤ 16 * G.edges.card * k ∧
      (∀ e, e ∉ G.edges → r.1 e = χ e) ∧
      (2 ≤ μ → (r.2.1.card : ℝ) ≤ (U.card : ℝ) * (1 - 1 / (6 * (μ : ℝ) ^ 2)) ^ k)
  | 0, χ, U, hχ, hU => by
      dsimp only [colorSmallLoop]
      refine ⟨⟨hχ, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => h⟩,
        Finset.empty_subset _, hU, Finset.Subset.refl _, by simp, by simp, by simp,
        fun _ _ => rfl, fun _ => by simp⟩
  | k + 1, χ, U, hχ, hU => by
      dsimp only [colorSmallLoop]
      by_cases hne : U.Nonempty
      · simp only [hne, ↓reduceDIte]
        have h1 := colorSmallStep_spec hpickType pickFan hpickFan hχ hU hne
        dsimp only at h1
        set r1 := colorSmallStep G μ pickType pickFan hpickFan χ U hne
        obtain ⟨hext1, hC1_uncol, hU1_sep, hU1_sub, hU1_add, hU1_drop, hprog1, hsteps1, hout1⟩ := h1
        have h2 := colorSmallLoop_spec hpickType pickFan hpickFan k hext1.1 hU1_sep
        dsimp only at h2
        set r2 := colorSmallLoop G μ pickType pickFan hpickFan k r1.1 r1.2.1
        obtain ⟨hext2, hC2_uncol, hU2_sep, hU2_sub, hU2_add, hU2_drop, hsteps2, hout2, hdecay2⟩ := h2
        have hC1_edges : r1.2.2.1 ⊆ G.edges := fun e he =>
          (EdgeGraph.mem_uncolored.mp (hC1_uncol he)).1
        have hext_all : G.ExtendsTo μ χ r2.1 (r1.2.2.1 ∪ r2.2.2.1) :=
          hext1.trans hC1_edges hext2
        have hC_uncol_all : r1.2.2.1 ∪ r2.2.2.1 ⊆ G.uncolored χ := by
          intro e he
          rcases Finset.mem_union.mp he with he1 | he2
          · exact hC1_uncol he1
          · exact (Finset.mem_sdiff.mp (hext1.uncolored_subset (hC2_uncol he2))).1
        have hdisj_C : Disjoint r1.2.2.1 r2.2.2.1 := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          exact hext1.2.1 e he1 (EdgeGraph.mem_uncolored.mp (hC2_uncol he2)).2
        have hcard_C : (r1.2.2.1 ∪ r2.2.2.1).card = r1.2.2.1.card + r2.2.2.1.card :=
          Finset.card_union_of_disjoint hdisj_C
        have hsteps_all : r1.2.2.2 + r2.2.2.2 ≤ 16 * G.edges.card * (k + 1) := by
          have : 16 * G.edges.card * (k + 1) = 16 * G.edges.card + 16 * G.edges.card * k := by ring
          omega
        have hout_all : ∀ e, e ∉ G.edges → r2.1 e = χ e := fun e he =>
          (hout2 e he).trans (hout1 e he)
        have hdecay_all : 2 ≤ μ →
            (r2.2.1.card : ℝ) ≤ (U.card : ℝ) * (1 - 1 / (6 * (μ : ℝ) ^ 2)) ^ (k + 1) := by
          intro hμ2
          let q : ℝ := 1 - 1 / (6 * (μ : ℝ) ^ 2)
          have hden_pos : (0 : ℝ) < 6 * (μ : ℝ) ^ 2 := by
            have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : 0 < μ)
            have hsq : (0 : ℝ) < (μ : ℝ) ^ 2 := pow_pos hμ_pos 2
            linarith
          have hden_ge1 : (1 : ℝ) ≤ 6 * (μ : ℝ) ^ 2 := by
            have hμ_ge : (2 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ2
            have hsq : (4 : ℝ) ≤ (μ : ℝ) ^ 2 := by nlinarith
            linarith
          have hq_nonneg : 0 ≤ q := by
            dsimp only [q]
            have hinv_le : 1 / (6 * (μ : ℝ) ^ 2) ≤ 1 := by
              rw [div_le_one hden_pos]; exact hden_ge1
            linarith
          have hprog_real : (U.card : ℝ) / (6 * (μ : ℝ) ^ 2) ≤ (r1.2.2.1.card : ℝ) := by
            rw [div_le_iff₀ hden_pos]
            have hnat : (U.card : ℝ) ≤ ((6 * μ ^ 2 * r1.2.2.1.card : ℕ) : ℝ) := by
              exact_mod_cast hprog1
            push_cast at hnat
            linarith
          have hadd_real : (r1.2.1.card : ℝ) + (r1.2.2.1.card : ℝ) ≤ (U.card : ℝ) := by
            exact_mod_cast hU1_add
          have hstep_decay : (r1.2.1.card : ℝ) ≤ (U.card : ℝ) * q := by
            have hrewrite : (U.card : ℝ) * q = (U.card : ℝ) - (U.card : ℝ) / (6 * (μ : ℝ) ^ 2) := by
              dsimp only [q]
              ring
            rw [hrewrite]
            linarith
          have hih := hdecay2 hμ2
          calc (r2.2.1.card : ℝ)
              ≤ (r1.2.1.card : ℝ) * q ^ k := hih
            _ ≤ ((U.card : ℝ) * q) * q ^ k :=
                mul_le_mul_of_nonneg_right hstep_decay (pow_nonneg hq_nonneg k)
            _ = (U.card : ℝ) * q ^ (k + 1) := by rw [pow_succ', mul_assoc]
        refine ⟨hext_all, hC_uncol_all, hU2_sep, Finset.Subset.trans hU2_sub hU1_sub,
          by omega, by omega, hsteps_all, hout_all, hdecay_all⟩
      · simp only [hne, ↓reduceDIte]
        have hemp : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        refine ⟨⟨hχ, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => h⟩,
          Finset.empty_subset _, hU, Finset.Subset.refl _, by simp, by simp, Nat.zero_le _,
          fun _ _ => trivial, fun _ => by simp [hemp]⟩

/-! ### Lemma 4.2 (`Color-Small`) -/

/-- Strengthened version of Lemma 4.2 (`Color-Small`): extends `χ` to at least `λ / 20` uncolored
edges (`U.card ≤ 20 * C.card`) in at most `16 * (m * μ² + 1)` model steps. -/
theorem lemma_4_2_strong [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ}
    {pickType : (U : Finset (UFan3 V E)) → U.Nonempty → ℕ × ℕ}
    (hpickType : IsMostCommonTypePicker V E pickType)
    (pickFan : (Φ : Finset (Vizing.UFan V E)) → Φ.Nonempty → Vizing.UFan V E)
    (hpickFan : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U) :
    let r := colorSmall G μ pickType pickFan hpickFan χ U
    G.ExtendsTo μ χ r.1 r.2.1 ∧
    r.2.1 ⊆ G.uncolored χ ∧
    (G.uncolored r.1).card + r.2.1.card ≤ (G.uncolored χ).card ∧
    U.card ≤ 20 * r.2.1.card ∧
    r.2.2 ≤ 16 * (G.edges.card * μ ^ 2 + 1) ∧
    (∀ e, e ∉ G.edges → r.1 e = χ e) := by
  dsimp only [colorSmall]
  have hspec := colorSmallLoop_spec hpickType pickFan hpickFan (μ ^ 2) hχ hU
  dsimp only at hspec
  set r := colorSmallLoop G μ pickType pickFan hpickFan (μ ^ 2) χ U
  obtain ⟨hext, hC_uncol, _, _, _, hU_drop, hsteps, hout, hdecay⟩ := hspec
  have huncol_drop : (G.uncolored r.1).card + r.2.2.1.card ≤ (G.uncolored χ).card := by
    have h1 := Finset.card_le_card hext.uncolored_subset
    have h2 := Finset.card_sdiff_add_card_eq_card hC_uncol
    omega
  have hcount : U.card ≤ 20 * r.2.2.1.card := by
    by_cases hne : U.Nonempty
    · have hμ2 : 2 ≤ μ := hU.two_le_colors_of_nonempty hne
      have hμ2sq : 1 ≤ μ ^ 2 := by nlinarith
      have hd1 : (r.2.1.card : ℝ) ≤ (U.card : ℝ) * (1 - 1 / (6 * (μ : ℝ) ^ 2)) ^ (μ ^ 2) :=
        hdecay hμ2
      have hpow : (1 - 1 / (6 * (μ : ℝ) ^ 2)) ^ (μ ^ 2) ≤ 9 / 10 := by
        simpa only [Nat.cast_pow] using one_sub_inv_six_pow_le hμ2sq
      have hd2 : (r.2.1.card : ℝ) ≤ (U.card : ℝ) * (9 / 10) :=
        le_trans hd1 (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg U.card))
      have hdrop_real : (U.card : ℝ) ≤ (r.2.1.card : ℝ) + 2 * (r.2.2.1.card : ℝ) := by
        exact_mod_cast hU_drop
      have h20_real : (U.card : ℝ) ≤ ((20 * r.2.2.1.card : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h20_real
    · have hemp : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hemp]
  have hsteps_bound : r.2.2.2 + 1 ≤ 16 * (G.edges.card * μ ^ 2 + 1) := by
    have : 16 * (G.edges.card * μ ^ 2 + 1) = 16 * G.edges.card * μ ^ 2 + 16 := by ring
    omega
  exact ⟨hext, hC_uncol, huncol_drop, hcount, hsteps_bound, hout⟩

/-- **Lemma 4.2 (`Color-Small`, Section 6, `lem:Sinnamon`):**
Given any deterministic most-common-type picker `pickType` (`IsMostCommonTypePicker`) and element
picker `pickFan`, `colorSmallModel pickType pickFan hpickFan` satisfies `Lemma42Statement` with
explicit step-count constant `K = 16`: on any graph `G`, partial `μ`-coloring `χ`, and separable
collection `U` of `λ = |U|` u-fans, it deterministically extends `χ` to a set `S ⊆ G.uncolored χ`
of at least `λ / 100` uncolored edges (`U.card ≤ 100 * S.card`), in at most `16 * (m * μ² + 1)`
model steps (corresponding to `O(m μ² log μ)` time with Section 8's balanced binary search trees).

Departure from the paper: see the module docstring and `corrections/paper.md`, "`Color-Small`,
activating the u-fans of one type". -/
theorem lemma_4_2 [DecidableEq V] [DecidableEq E]
    {pickType : (U : Finset (UFan3 V E)) → U.Nonempty → ℕ × ℕ}
    (hpickType : IsMostCommonTypePicker V E pickType)
    (pickFan : (Φ : Finset (Vizing.UFan V E)) → Φ.Nonempty → Vizing.UFan V E)
    (hpickFan : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ) :
    Lemma42Statement (colorSmallModel pickType pickFan hpickFan) 16 := by
  intro G μ χ U hχ hU
  have h := lemma_4_2_strong hpickType pickFan hpickFan hχ hU
  refine ⟨⟨(colorSmall G μ pickType pickFan hpickFan χ U).2.1, h.2.1, h.1, by omega⟩, h.2.2.2.2.1⟩

/-- **Lemma 4.2 (`Color-Small`, canonical picker-free form):**
`colorSmallModelDefault` satisfies `Lemma42Statement` with explicit constant `K = 16`. -/
theorem lemma_4_2_default [DecidableEq V] [DecidableEq E] :
    Lemma42Statement (@colorSmallModelDefault V E _ _) 16 :=
  lemma_4_2 defaultPickType_isMostCommonTypePicker defaultPickElem defaultPickElem_mem

/-! ### Non-vacuity witness -/

/-- Non-vacuity of `lemma_4_2`: on the 2-edge path `1 — 0 — 2` with `μ = 2` colors, the empty
partial coloring, and the singleton separable collection `{(0, 1, 2, 1, 2, 2)}` (center `0`,
leaves `1, 2`), all hypotheses of `lemma_4_2` (including `IsMostCommonTypePicker` and `pickFan`)
hold simultaneously. -/
theorem lemma_4_2_nonvacuous :
    let G : EdgeGraph (Fin 3) (Fin 2) :=
      ⟨Finset.univ,
       fun e => if e = 0 then s((0 : Fin 3), (1 : Fin 3)) else s((0 : Fin 3), (2 : Fin 3)),
       fun e _ => by fin_cases e <;> decide⟩
    let χ : Fin 2 → Option ℕ := fun _ => none
    let f : UFan3 (Fin 3) (Fin 2) := ⟨0, 1, 2, 0, 1, 1, 2, 2⟩
    let U : Finset (UFan3 (Fin 3) (Fin 2)) := {f}
    G.IsPartialColoring 2 χ ∧
    IsSeparableUFans G 2 χ U ∧
    IsMostCommonTypePicker (Fin 3) (Fin 2) defaultPickType ∧
    (∀ (Φ : Finset (Vizing.UFan (Fin 3) (Fin 2))) (hΦ : Φ.Nonempty),
      defaultPickElem Φ hΦ ∈ Φ) := by
  refine ⟨?_, ?_, defaultPickType_isMostCommonTypePicker, defaultPickElem_mem⟩
  · exact ⟨fun _ _ _ h => by simp at h, fun _ _ _ _ _ _ _ h => by simp at h⟩
  · let G : EdgeGraph (Fin 3) (Fin 2) :=
      ⟨Finset.univ,
       fun e => if e = 0 then s((0 : Fin 3), (1 : Fin 3)) else s((0 : Fin 3), (2 : Fin 3)),
       fun e _ => by fin_cases e <;> decide⟩
    have hf : IsUFan G 2 (fun _ => none) ⟨0, 1, 2, 0, 1, 1, 2, 2⟩ := by
      refine ⟨⟨by decide, by decide, by decide, Finset.mem_univ _, by decide, rfl,
        Finset.mem_univ _, by decide, rfl, ?_, ?_, ?_⟩, by decide, rfl⟩
      · rw [EdgeGraph.mem_miss]; exact ⟨by decide, fun _ _ _ h => by simp at h⟩
      · rw [EdgeGraph.mem_miss]; exact ⟨by decide, fun _ _ _ h => by simp at h⟩
      · rw [EdgeGraph.mem_miss]; exact ⟨by decide, fun _ _ _ h => by simp at h⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro g hg; rw [Finset.mem_singleton.mp hg]; exact hf.toIsDamagedUFan
    · intro g₁ hg₁ g₂ hg₂ hne
      rw [Finset.mem_singleton.mp hg₁, Finset.mem_singleton.mp hg₂] at hne
      exact absurd rfl hne
    · intro _ g₁ hg₁ g₂ hg₂ _ _ _
      rw [Finset.mem_singleton.mp hg₁, Finset.mem_singleton.mp hg₂]
    · intro g hg; rw [Finset.mem_singleton.mp hg]; exact hf

end VizingDet
