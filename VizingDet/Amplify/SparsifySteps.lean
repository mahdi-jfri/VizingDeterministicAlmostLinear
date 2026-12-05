module

public import VizingDet.Amplify.SparsifyModel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Section 5.4 step-count bounds for `Sparsify-Types`

This file proves the abstract step-count bounds for Algorithm 4 (`Sparsify-Types`, Section 5.4,
`amplify.tex`, lines 280–302; see `README.md`, "Space"), directly from `sum_socialWalks_length_le'`
and `sum_batchPaths_length_le'` in `VizingDet/Amplify/PathLength.lean`:

* `socialWalkCount_le`: at most `6 |Û| + 6 η |Û_k|` walks are performed in `findBadUFans`.
* `findBadSteps_le`: finding `ℬ_k` via `findBadUFans` takes at most `23 * η * m` steps.
* `modifyBatchSteps_le`: `Modify-Types(𝒱, k)` takes at most `10 * η * m` steps.
* `sparsifyIterSteps_le`: each iteration of Algorithm 4 takes at most `35 * η * m + 10 * η ^ 2`
  steps (so at most `45 * m * η ^ 2` whenever `1 ≤ m`).
* `relabelSteps_le`: Claim 5.2 preprocessing and line 1 take at most `6 * m + 1` steps.
-/

@[expose] public section

namespace VizingDet

open Vizing

variable {V E : Type*}

/-! ### Counting walks in `findBadUFans` (`socialWalkCount`) -/

/-- Upper bound on the number of walks started by Section 5.4's "Finding `k`-Bad U-Fans"
(`findBadUFans`): at most `6 |Û| + 6 η |Û_k|`. -/
theorem socialWalkCount_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η k : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hU : IsSeparableUFans G μ χ U) (hk : k ∈ Finset.Icc 1 η) :
    socialWalkCount μ η U k ≤
      6 * (socialUFans μ η U).card + 6 * η * (socialUFansAt μ η k U).card := by
  have hr : 0 < blockSize μ η := blockSize_pos hη hμ
  have hk_b := Finset.mem_Icc.mp hk
  have hper_fan : ∀ f' ∈ socialUFans μ η U,
      (∑ x ∈ f'.vertices,
        match f'.colorAt x with
        | none => 0
        | some c => (relevantPartnerBlocks η k (colorBlockIdx μ η c)).card) ≤
      if f' ∈ socialUFansAt μ η k U then 6 * η else 6 := by
    intro f' hf'
    have hf'U : f' ∈ U := (Finset.mem_filter.mp hf').1
    have hf'soc : IsSocial μ η f' := (Finset.mem_filter.mp hf').2
    have huf := hU.mem_ufan f' hf'U
    have hcard_v : f'.vertices.card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_le_two 1)
    by_cases hfk : f' ∈ socialUFansAt μ η k U
    · simp only [hfk, ↓reduceIte]
      calc (∑ x ∈ f'.vertices,
              match f'.colorAt x with
              | none => 0
              | some c => (relevantPartnerBlocks η k (colorBlockIdx μ η c)).card)
          ≤ ∑ _x ∈ f'.vertices, 2 * η := by
            refine Finset.sum_le_sum fun x _ => ?_
            rcases Option.eq_none_or_eq_some (f'.colorAt x) with hnone | ⟨c, hfc⟩
            · rw [hnone]; exact Nat.zero_le _
            · rw [hfc]; dsimp only
              unfold relevantPartnerBlocks
              split_ifs
              · calc ((Finset.Icc 1 (2 * η)).filter _).card
                    ≤ (Finset.Icc 1 (2 * η)).card := Finset.card_filter_le _ _
                  _ = 2 * η := by simp
              · exact le_trans Finset.card_le_two (by omega)
        _ = 2 * η * f'.vertices.card := by simp [Nat.mul_comm]
        _ ≤ 2 * η * 3 := Nat.mul_le_mul_left (2 * η) hcard_v
        _ = 6 * η := by ring
    · simp only [hfk, ↓reduceIte]
      obtain ⟨k', _, ht'⟩ := (isSocial_iff_exists_colorPairBlock huf).mp hf'soc
      have hsub' : f'.type ⊆ colorPairBlock μ η k' := huf.type_mem_colorTypes_self_iff.mp ht'
      have hk_ne : k' ≠ k := by
        intro heq; subst heq
        exact hfk ((mem_socialUFansAt_iff_colorPairBlock hU).mpr ⟨hf'U, ht'⟩)
      calc (∑ x ∈ f'.vertices,
              match f'.colorAt x with
              | none => 0
              | some c => (relevantPartnerBlocks η k (colorBlockIdx μ η c)).card)
          ≤ ∑ _x ∈ f'.vertices, 2 := by
            refine Finset.sum_le_sum fun x hx => ?_
            rcases Option.eq_none_or_eq_some (f'.colorAt x) with hnone | ⟨c, hfc⟩
            · rw [hnone]; exact Nat.zero_le _
            · rw [hfc]; dsimp only
              have hc_type : c ∈ f'.type := by
                rw [UFan3.type_eq_biUnion_colorAt huf.center_ne_leaf₁ huf.center_ne_leaf₂
                    huf.leaf₁_ne_leaf₂, Finset.mem_biUnion]
                exact ⟨x, hx, Option.mem_toFinset.mpr hfc⟩
              have hc_not_k : c ∉ colorPairBlock μ η k :=
                Finset.disjoint_left.mp (colorPairBlock_disjoint hk_ne) (hsub' hc_type)
              have hc_pos : 1 ≤ c :=
                (Finset.mem_Icc.mp (huf.toIsDamagedUFan.colorAt_mem_Icc hfc)).1
              have hnot_bk : colorBlockIdx μ η c ≠ 2 * k - 1 ∧ colorBlockIdx μ η c ≠ 2 * k :=
                not_or.mp ((mem_colorPairBlock_iff hr hk_b.1 hc_pos).not.mp hc_not_k)
              rw [card_relevantPartnerBlocks_of_not_mem hk hnot_bk]
        _ = 2 * f'.vertices.card := by simp [Nat.mul_comm]
        _ ≤ 2 * 3 := Nat.mul_le_mul_left 2 hcard_v
        _ = 6 := rfl
  unfold socialWalkCount
  calc (∑ f' ∈ socialUFans μ η U,
          ∑ x ∈ f'.vertices,
            match f'.colorAt x with
            | none => 0
            | some c => (relevantPartnerBlocks η k (colorBlockIdx μ η c)).card)
      ≤ ∑ f' ∈ socialUFans μ η U, (if f' ∈ socialUFansAt μ η k U then 6 * η else 6) :=
        Finset.sum_le_sum hper_fan
    _ ≤ ∑ f' ∈ socialUFans μ η U, (6 + if f' ∈ socialUFansAt μ η k U then 6 * η else 0) :=
        Finset.sum_le_sum fun f' _ => by split_ifs <;> omega
    _ = (∑ _f' ∈ socialUFans μ η U, 6) +
        (∑ f' ∈ socialUFans μ η U, if f' ∈ socialUFansAt μ η k U then 6 * η else 0) :=
        Finset.sum_add_distrib
    _ = 6 * (socialUFans μ η U).card +
        6 * η * ((socialUFans μ η U).filter fun f' => f' ∈ socialUFansAt μ η k U).card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm _ 6, Finset.sum_ite, Finset.sum_const_zero,
          add_zero, Finset.sum_const, smul_eq_mul, Nat.mul_comm _ (6 * η)]
    _ = 6 * (socialUFans μ η U).card + 6 * η * (socialUFansAt μ η k U).card := by
        have hsub := socialUFansAt_subset_social (μ := μ) hk U
        have heq : ((socialUFans μ η U).filter fun f' => f' ∈ socialUFansAt μ η k U) =
            socialUFansAt μ η k U := by
          ext f'; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub h
        rw [heq]

/-! ### Bounds on `findBadSteps`, `modifyBatchSteps`, `sparsifyIterSteps`, and `relabelSteps` -/

/-- Section 5.4 step bound for finding `ℬ_k` via `findBadUFans`: at most `23 * η * m` steps. -/
theorem findBadSteps_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η k : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ) (hχ : G.IsPartialColoring μ χ)
    (hU : IsSeparableUFans G μ χ U) (hact : TypesInActive μ η U)
    (hk : k ∈ Finset.Icc 1 η) :
    findBadSteps G μ η χ U k ≤ 23 * η * G.edges.card := by
  have hwalk_len : socialWalkCost G μ η χ U k ≤ 4 * η * G.edges.card :=
    sum_socialWalks_length_le' hη hμ hk hχ hU hact
  have hwalk_cnt : socialWalkCount μ η U k ≤ 6 * η * G.edges.card := by
    have h1 := socialWalkCount_le hη hμ hU hk
    have h2 : (socialUFans μ η U).card ≤ U.card := Finset.card_filter_le _ _
    have h3 : (socialUFansAt μ η k U).card ≤ U.card :=
      le_trans (Finset.card_le_card (socialUFansAt_subset_social hk U)) h2
    have h4 : 2 * U.card ≤ G.edges.card := hU.toIsSeparable.two_mul_card_le_edges
    have h5 : 6 * U.card ≤ 3 * G.edges.card := by omega
    have h6 : 6 * η * U.card ≤ 3 * η * G.edges.card := by
      calc 6 * η * U.card = 3 * η * (2 * U.card) := by ring
        _ ≤ 3 * η * G.edges.card := Nat.mul_le_mul_left (3 * η) h4
    have h7 : 3 * G.edges.card ≤ 3 * η * G.edges.card := by
      calc 3 * G.edges.card = 3 * 1 * G.edges.card := by ring
        _ ≤ 3 * η * G.edges.card :=
          Nat.mul_le_mul_right G.edges.card (Nat.mul_le_mul_left 3 hη)
    have h8 : 6 * (socialUFans μ η U).card ≤ 6 * U.card := Nat.mul_le_mul_left 6 h2
    have h9 : 6 * η * (socialUFansAt μ η k U).card ≤ 6 * η * U.card :=
      Nat.mul_le_mul_left (6 * η) h3
    calc socialWalkCount μ η U k
        ≤ 6 * (socialUFans μ η U).card + 6 * η * (socialUFansAt μ η k U).card := h1
      _ ≤ 6 * U.card + 6 * η * U.card := Nat.add_le_add h8 h9
      _ ≤ 3 * G.edges.card + 3 * η * G.edges.card := Nat.add_le_add h5 h6
      _ ≤ 3 * η * G.edges.card + 3 * η * G.edges.card := Nat.add_le_add_right h7 _
      _ = 6 * η * G.edges.card := by ring
  have hU_le : U.card ≤ η * G.edges.card := by
    have h4 : 2 * U.card ≤ G.edges.card := hU.toIsSeparable.two_mul_card_le_edges
    calc U.card ≤ G.edges.card := by omega
      _ = 1 * G.edges.card := (Nat.one_mul _).symm
      _ ≤ η * G.edges.card := Nat.mul_le_mul_right _ hη
  unfold findBadSteps
  calc U.card + socialWalkCost G μ η χ U k + 3 * socialWalkCount μ η U k
      ≤ η * G.edges.card + 4 * η * G.edges.card + 3 * (6 * η * G.edges.card) :=
        Nat.add_le_add (Nat.add_le_add hU_le hwalk_len) (Nat.mul_le_mul_left 3 hwalk_cnt)
    _ = 23 * η * G.edges.card := by ring

/-- Section 5.4 step bound for `Modify-Types(𝒱, k)`: at most `10 * η * m` steps. -/
theorem modifyBatchSteps_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η i i' k : ℕ} {χ : E → Option ℕ} {U V' : Finset (UFan3 V E)}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hi : i ∈ Finset.Icc 1 (2 * η)) (hi' : i' ∈ Finset.Icc 1 (2 * η))
    (hk : k ∈ Finset.Icc 1 η)
    (hχ : G.IsPartialColoring μ χ) (hU : IsSeparableUFans G μ χ U)
    (hV' : V' ⊆ ufansOfBlockPair μ η i i' U \ socialUFans μ η U) :
    modifyBatchSteps G μ η χ k V' ≤ 10 * η * G.edges.card := by
  unfold modifyBatchSteps
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm _ 4]
  have hlen : ∑ p ∈ batchPaths G μ η χ k V', p.edges.card ≤ 2 * η * G.edges.card :=
    sum_batchPaths_length_le' hη hμ hi hi' hk hχ hU hV'
  have hcardP : (batchPaths G μ η χ k V').card ≤ 3 * V'.card :=
    card_batchPaths_le G μ η χ k V'
  have hVsub : V' ⊆ U := fun f hf =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hV' hf)).1).1
  have hVcard : V'.card ≤ U.card := Finset.card_le_card hVsub
  have h2U : 2 * U.card ≤ G.edges.card := hU.toIsSeparable.two_mul_card_le_edges
  have h15V : 15 * V'.card ≤ 8 * G.edges.card := by omega
  have h8m : 8 * G.edges.card ≤ 8 * η * G.edges.card := by
    calc 8 * G.edges.card = 8 * 1 * G.edges.card := by ring
      _ ≤ 8 * η * G.edges.card :=
        Nat.mul_le_mul_right G.edges.card (Nat.mul_le_mul_left 8 hη)
  calc 3 * V'.card + (∑ p ∈ batchPaths G μ η χ k V', p.edges.card + 4 * (batchPaths G μ η χ k V').card)
      ≤ 3 * V'.card + (2 * η * G.edges.card + 4 * (3 * V'.card)) :=
        Nat.add_le_add_left (Nat.add_le_add hlen (Nat.mul_le_mul_left 4 hcardP)) _
    _ = 15 * V'.card + 2 * η * G.edges.card := by ring
    _ ≤ 8 * G.edges.card + 2 * η * G.edges.card := Nat.add_le_add_right h15V _
    _ ≤ 8 * η * G.edges.card + 2 * η * G.edges.card := Nat.add_le_add_right h8m _
    _ = 10 * η * G.edges.card := by ring

/-- Per-iteration step bound for Algorithm 4 (Section 5.4; see `README.md`, "Space"):
at most `35 * η * m + m * η ^ 2 + 10 * η ^ 2` steps (and at most `46 * m * η ^ 2` whenever `1 ≤ m`). -/
theorem sparsifyIterSteps_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η i i' k : ℕ} {χ : E → Option ℕ} {U V' : Finset (UFan3 V E)}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hi : i ∈ Finset.Icc 1 (2 * η)) (hi' : i' ∈ Finset.Icc 1 (2 * η))
    (hk : k ∈ Finset.Icc 1 η)
    (hχ : G.IsPartialColoring μ χ) (hU : IsSeparableUFans G μ χ U) (hact : TypesInActive μ η U)
    (hV' : V' ⊆ ufansOfBlockPair μ η i i' U \ socialUFans μ η U) :
    sparsifyIterSteps G μ η χ U k V' ≤ 35 * η * G.edges.card + G.edges.card * η ^ 2 + 10 * η ^ 2 := by
  unfold sparsifyIterSteps
  have hbad := findBadSteps_le hη hμ hχ hU hact hk
  have hmod := modifyBatchSteps_le hη hμ hi hi' hk hχ hU hV'
  have h2U : 2 * U.card ≤ G.edges.card := hU.toIsSeparable.two_mul_card_le_edges
  have hηU : η * U.card ≤ η * G.edges.card :=
    Nat.mul_le_mul_left η (by omega)
  have h2Uη : 2 * U.card ≤ η * G.edges.card := by
    calc 2 * U.card ≤ G.edges.card := h2U
      _ = 1 * G.edges.card := (Nat.one_mul _).symm
      _ ≤ η * G.edges.card := Nat.mul_le_mul_right G.edges.card hη
  have h2η2U : 2 * η ^ 2 * U.card ≤ G.edges.card * η ^ 2 := by
    calc 2 * η ^ 2 * U.card = (2 * U.card) * η ^ 2 := by ring
      _ ≤ G.edges.card * η ^ 2 := Nat.mul_le_mul_right (η ^ 2) h2U
  have h2η : 2 * η ≤ 2 * η ^ 2 := by
    calc 2 * η = 2 * (η * 1) := by ring
      _ ≤ 2 * (η * η) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left η hη)
      _ = 2 * η ^ 2 := by ring
  calc (η * U.card + 2 * η) + findBadSteps G μ η χ U k + (2 * η ^ 2 * U.card + 8 * η ^ 2) +
        modifyBatchSteps G μ η χ k V' + 2 * U.card
      = (η * U.card + 2 * U.card) + findBadSteps G μ η χ U k + modifyBatchSteps G μ η χ k V' +
          2 * η ^ 2 * U.card + (2 * η + 8 * η ^ 2) := by ring
    _ ≤ (η * G.edges.card + η * G.edges.card) + 23 * η * G.edges.card + 10 * η * G.edges.card +
          G.edges.card * η ^ 2 + (2 * η ^ 2 + 8 * η ^ 2) :=
        Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hηU h2Uη) hbad) hmod)
            h2η2U)
          (Nat.add_le_add_right h2η _)
    _ = 35 * η * G.edges.card + G.edges.card * η ^ 2 + 10 * η ^ 2 := by ring

/-- Per-iteration step bound in the form `46 * m * η ^ 2` when `1 ≤ m`. -/
theorem sparsifyIterSteps_le_mul_sq [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η i i' k : ℕ} {χ : E → Option ℕ} {U V' : Finset (UFan3 V E)}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ) (hm : 1 ≤ G.edges.card)
    (hi : i ∈ Finset.Icc 1 (2 * η)) (hi' : i' ∈ Finset.Icc 1 (2 * η))
    (hk : k ∈ Finset.Icc 1 η)
    (hχ : G.IsPartialColoring μ χ) (hU : IsSeparableUFans G μ χ U) (hact : TypesInActive μ η U)
    (hV' : V' ⊆ ufansOfBlockPair μ η i i' U \ socialUFans μ η U) :
    sparsifyIterSteps G μ η χ U k V' ≤ 46 * G.edges.card * η ^ 2 := by
  have h1 := sparsifyIterSteps_le hη hμ hi hi' hk hχ hU hact hV'
  have h2 : 35 * η * G.edges.card ≤ 35 * G.edges.card * η ^ 2 := by
    calc 35 * η * G.edges.card = 35 * G.edges.card * (η * 1) := by ring
      _ ≤ 35 * G.edges.card * (η * η) :=
        Nat.mul_le_mul_left (35 * G.edges.card) (Nat.mul_le_mul_left η hη)
      _ = 35 * G.edges.card * η ^ 2 := by ring
  have h3 : 10 * η ^ 2 ≤ 10 * G.edges.card * η ^ 2 := by
    calc 10 * η ^ 2 = 10 * 1 * η ^ 2 := by ring
      _ ≤ 10 * G.edges.card * η ^ 2 :=
        Nat.mul_le_mul_right (η ^ 2) (Nat.mul_le_mul_left 10 hm)
  calc sparsifyIterSteps G μ η χ U k V'
      ≤ 35 * η * G.edges.card + G.edges.card * η ^ 2 + 10 * η ^ 2 := h1
    _ ≤ 35 * G.edges.card * η ^ 2 + G.edges.card * η ^ 2 + 10 * G.edges.card * η ^ 2 :=
        Nat.add_le_add (Nat.add_le_add_right h2 _) h3
    _ = 46 * G.edges.card * η ^ 2 := by ring

/-- Step bound for Claim 5.2 preprocessing and Algorithm 4 line 1: at most `6 * m + 1` steps. -/
theorem relabelSteps_le [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U) :
    relabelSteps G U ≤ 6 * G.edges.card + 1 := by
  unfold relabelSteps
  have h2U : 2 * U.card ≤ G.edges.card := hU.toIsSeparable.two_mul_card_le_edges
  omega

end VizingDet
