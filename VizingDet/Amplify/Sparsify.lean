module

public import VizingDet.Amplify.SparsifySteps
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Analysis of `Sparsify-Types` and proof of Lemma 4.1 (Section 5.3)

This file formalizes Section 5.3 (`amplify.tex`, lines 198–278) and proves **Lemma 4.1**
(`lem:key`, `mainalg.tex`, lines 13–21) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa,
S. Solomon and T. Zhang, *Vizing's Theorem in Deterministic Almost-Linear Time*
(arXiv:2510.12619v2):

* **Claim 5.4** (`claim_5_4_step`, `claim_5_4`): the potential `|𝒰| + 3|Û|` never decreases across
  iterations, so as long as `|Û| < λ/100` (`100 * |Û| < λ`), we have `|𝒰| ≥ λ/2` (`λ ≤ 2|𝒰|`).
* **Lemma 5.5** (`lemma_5_5`): in any iteration with `100 * |Û| < λ` and `λ ≤ 2|𝒰|`, the chosen
  batch `𝒱 = 𝒰_{i*,i'*} \ ℬ_{k*}` has size at least `λ/(8η²)` (`λ ≤ 8η²|𝒱|`).
  Departure from the paper: the proof of Lemma 5.5 (`amplify.tex:219-226`) indexes the color
  blocks by `[η]` instead of `[2η]` and divides by `η²` to get `λ/(4η²)`. Because there are
  `2η` blocks (`η(2η - 1) ≤ 2η²` pairs `1 ≤ i < i' ≤ 2η`), averaging gives `λ/(8η²)`. See
  `corrections/paper.md`, "Lemma 5.5, the number of pairs".
* **Corollary 5.7** (`corollary_5_7`): in each iteration of Algorithm 4, `|Û|` increases by at
  least `λ/(8η²)` (`8η²|Û| + λ ≤ 8η²|Û'|`).
* **Iteration bound** (`sparsifyLoop_spec`, `sparsifyLoop_iters_le`): Algorithm 4 executes at most
  `8η²/100 + 1` iterations (so `O(η²)`) and always stops with `λ ≤ 100|Û|`.
* **Lemma 4.1** (`lemma_4_1_with`, `lemma_4_1`): unconditional
  `Lemma41Statement sparsifyTypes sparsifyStepConst` (with `sparsifyStepConst = 53`), matching the shared interface in `VizingDet/Main/Specs.lean`.
-/

@[expose] public section

namespace VizingDet

open Vizing

variable {V E : Type*}

/-! ### Claim 5.4 (`claim:U>=1/2`): `|𝒰| ≥ λ/2` at the start of each iteration -/

/-- Monotonicity step for Claim 5.4 (`amplify.tex:205`): if an iteration increases `|Û|` by at
least `|𝒱|` and decreases `|𝒰|` by at most `3|𝒱|`, then `|𝒰| + 3|Û|` does not decrease. -/
theorem claim_5_4_step {u_before u_after s_before s_after v : ℕ}
    (hs : s_before + v ≤ s_after) (hu : u_before ≤ u_after + 3 * v) :
    u_before + 3 * s_before ≤ u_after + 3 * s_after := by
  omega

/-- **Claim 5.4** (`claim:U>=1/2`, Section 5.3, `amplify.tex:200-206`):
if `|𝒰| + 3|Û| ≥ 3λ/5` (`3 * lam ≤ 5 * (|𝒰| + 3 * |Û|)`) and the loop guard `|Û| < λ/100`
(`100 * |Û| < lam`) holds, then `|𝒰| ≥ λ/2` (`lam ≤ 2 * |𝒰|`). -/
theorem claim_5_4 {lam u s : ℕ}
    (hinv : 3 * lam ≤ 5 * (u + 3 * s)) (hguard : 100 * s < lam) :
    lam ≤ 2 * u := by
  omega

/-! ### Averaging helpers for Lemma 5.5 -/

/-- Exact cardinality bound on `orderedBlockPairs η`: `|{(i, i') | 1 ≤ i < i' ≤ 2η}| ≤ 2η²`. -/
theorem card_orderedBlockPairs_le (η : ℕ) : (orderedBlockPairs η).card ≤ 2 * η ^ 2 := by
  let rev := (orderedBlockPairs η).image Prod.swap
  have hdisj : Disjoint (orderedBlockPairs η) rev := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_image] at hp2
    obtain ⟨q, hq, rfl⟩ := hp2
    rw [mem_orderedBlockPairs] at hp1 hq
    simp only [Prod.swap] at hp1
    omega
  have hsub_prod : orderedBlockPairs η ∪ rev ⊆ Finset.Icc 1 (2 * η) ×ˢ Finset.Icc 1 (2 * η) := by
    intro p hp
    rw [Finset.mem_union] at hp
    rcases hp with hp | hp
    · rw [mem_orderedBlockPairs] at hp
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      omega
    · rw [Finset.mem_image] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rw [mem_orderedBlockPairs] at hq
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      simp only [Prod.swap]
      omega
  have hcard_rev : rev.card = (orderedBlockPairs η).card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have h2le : 2 * (orderedBlockPairs η).card ≤ (2 * η) * (2 * η) := by
    calc 2 * (orderedBlockPairs η).card
        = (orderedBlockPairs η).card + rev.card := by omega
      _ = (orderedBlockPairs η ∪ rev).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.Icc 1 (2 * η) ×ˢ Finset.Icc 1 (2 * η)).card := Finset.card_le_card hsub_prod
      _ = (2 * η) * (2 * η) := by simp
  have h4 : (2 * η) * (2 * η) = 2 * (2 * η ^ 2) := by ring
  omega

/-- First averaging argument of Lemma 5.5 (`amplify.tex:228`):
if `k* ∈ [η]` minimizes `|Û_k|`, then `η * |Û_{k*}| ≤ |Û|`. -/
theorem averaging_min_socialUFansAt [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η kStar : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparableUFans G μ χ U)
    (hmin : ∀ k ∈ Finset.Icc 1 η, (socialUFansAt μ η kStar U).card ≤ (socialUFansAt μ η k U).card) :
    η * (socialUFansAt μ η kStar U).card ≤ (socialUFans μ η U).card := by
  have hpart := socialUFans_eq_biUnion_socialUFansAt (μ := μ) (η := η) hU
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 η : Set ℕ) fun k => socialUFansAt μ η k U :=
    fun k₁ _ k₂ _ hne => socialUFansAt_disjoint hU hne
  calc η * (socialUFansAt μ η kStar U).card
      = ∑ _k ∈ Finset.Icc 1 η, (socialUFansAt μ η kStar U).card := by simp
    _ ≤ ∑ k ∈ Finset.Icc 1 η, (socialUFansAt μ η k U).card := Finset.sum_le_sum hmin
    _ = ((Finset.Icc 1 η).biUnion fun k => socialUFansAt μ η k U).card :=
        (Finset.card_biUnion hdisj).symm
    _ = (socialUFans μ η U).card := by rw [← hpart]

/-- Partition identity of Lemma 5.5 (`amplify.tex:221`, corrected to `[2η]`):
every `k`-good u-fan in `U \ ℬ_k` belongs to `𝒰_{i,i'} \ ℬ_k` for some `1 ≤ i < i' ≤ 2η`. -/
theorem sdiff_badUFans_subset_biUnion [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η k : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hU : IsSeparableUFans G μ χ U) (hact : TypesInActive μ η U) :
    U \ badUFans G μ η χ U k ⊆
      (orderedBlockPairs η).biUnion fun p =>
        ufansOfBlockPair μ η p.1 p.2 U \ badUFans G μ η χ U k := by
  have hr : 0 < blockSize μ η := blockSize_pos hη hμ
  intro f hf
  rw [Finset.mem_sdiff] at hf
  obtain ⟨hfU, hf_not_bad⟩ := hf
  have hnsoc : ¬ IsSocial μ η f := fun hsoc =>
    hf_not_bad (socialUFans_subset_badUFans G μ η χ U k (Finset.mem_filter.mpr ⟨hfU, hsoc⟩))
  have huf := hU.mem_ufan f hfU
  have ht := hact f hfU
  rw [huf.type_mem_colorTypes_iff, or_self] at ht
  let i₁ := colorBlockIdx μ η f.colorCenter
  let i₂ := colorBlockIdx μ η f.colorLeaf₁
  have hi₁ : i₁ ∈ Finset.Icc 1 (2 * η) := colorBlockIdx_mem_of_mem_activeColors hr ht.1
  have hi₂ : i₂ ∈ Finset.Icc 1 (2 * η) := colorBlockIdx_mem_of_mem_activeColors hr ht.2
  have hc₁ : f.colorCenter ∈ colorBlock μ η i₁ :=
    (mem_colorBlock_iff_idx_eq hr (Finset.mem_Icc.mp hi₁).1 (Finset.mem_Icc.mp ht.1).1).mpr rfl
  have hc₂ : f.colorLeaf₁ ∈ colorBlock μ η i₂ :=
    (mem_colorBlock_iff_idx_eq hr (Finset.mem_Icc.mp hi₂).1 (Finset.mem_Icc.mp ht.2).1).mpr rfl
  have hne : i₁ ≠ i₂ := by
    intro heq
    apply hnsoc
    refine Or.inl ⟨i₁, hi₁, huf.type_mem_colorTypes_iff.mpr (Or.inl ⟨hc₁, heq ▸ hc₂⟩)⟩
  rw [Finset.mem_biUnion]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨(i₁, i₂), mem_orderedBlockPairs.mpr ⟨(Finset.mem_Icc.mp hi₁).1, hlt,
      (Finset.mem_Icc.mp hi₂).2⟩, Finset.mem_sdiff.mpr ⟨?_, hf_not_bad⟩⟩
    exact Finset.mem_filter.mpr ⟨hfU, huf.type_mem_colorTypes_iff.mpr (Or.inl ⟨hc₁, hc₂⟩)⟩
  · refine ⟨(i₂, i₁), mem_orderedBlockPairs.mpr ⟨(Finset.mem_Icc.mp hi₂).1, hgt,
      (Finset.mem_Icc.mp hi₁).2⟩, Finset.mem_sdiff.mpr ⟨?_, hf_not_bad⟩⟩
    exact Finset.mem_filter.mpr ⟨hfU, huf.type_mem_colorTypes_iff.mpr (Or.inr ⟨hc₁, hc₂⟩)⟩

/-- Second averaging argument of Lemma 5.5 (`amplify.tex:225`, corrected to `[2η]`):
if `(i*, i'*)` maximizes `|𝒰_{i,i'} \ ℬ_k|` over `1 ≤ i < i' ≤ 2η`, then
`|U \ ℬ_k| ≤ 2η² * |𝒰_{i*,i'*} \ ℬ_k|`. -/
theorem averaging_max_goodBatch [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η k iStar iStar' : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hU : IsSeparableUFans G μ χ U) (hact : TypesInActive μ η U)
    (hmax : ∀ p ∈ orderedBlockPairs η,
      (ufansOfBlockPair μ η p.1 p.2 U \ badUFans G μ η χ U k).card ≤
      (ufansOfBlockPair μ η iStar iStar' U \ badUFans G μ η χ U k).card) :
    (U \ badUFans G μ η χ U k).card ≤
      2 * η ^ 2 * (ufansOfBlockPair μ η iStar iStar' U \ badUFans G μ η χ U k).card := by
  let best := (ufansOfBlockPair μ η iStar iStar' U \ badUFans G μ η χ U k).card
  calc (U \ badUFans G μ η χ U k).card
      ≤ ((orderedBlockPairs η).biUnion fun p =>
          ufansOfBlockPair μ η p.1 p.2 U \ badUFans G μ η χ U k).card :=
        Finset.card_le_card (sdiff_badUFans_subset_biUnion hη hμ hU hact)
    _ ≤ ∑ p ∈ orderedBlockPairs η,
          (ufansOfBlockPair μ η p.1 p.2 U \ badUFans G μ η χ U k).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ orderedBlockPairs η, best := Finset.sum_le_sum hmax
    _ = (orderedBlockPairs η).card * best := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * η ^ 2 * best := Nat.mul_le_mul_right best (card_orderedBlockPairs_le η)

/-! ### Lemma 5.5 (`lem:find good`) and Corollary 5.7 -/

/-- **Lemma 5.5** (`lem:find good`, Section 5.3, `amplify.tex:211-268`):
at the start of any iteration of Algorithm 4 (`100 * |Û| < λ` and `λ ≤ 2|𝒰|`), the batch
`𝒱 = 𝒰_{i*,i'*} \ ℬ_{k*}` has size at least `λ / (8η²)` (`λ ≤ 8η²|𝒱|`).

Departure from the paper: the paper's Lemma 5.5 (`amplify.tex:219-226`) states `|𝒱| ≥ λ/(4η²)`
by accidentally indexing the color blocks over `[η]` instead of `[2η]`. Over the `2η` blocks,
there are `η(2η - 1) ≤ 2η²` pairs `1 ≤ i < i' ≤ 2η`, giving `|𝒱| ≥ λ/(8η²)`. See
`corrections/paper.md`, "Lemma 5.5, the number of pairs". -/
theorem lemma_5_5 [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η lam kStar iStar iStar' : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hχ : G.IsPartialColoring μ χ) (hU : IsSeparableUFans G μ χ U) (hact : TypesInActive μ η U)
    (hguard : 100 * (socialUFans μ η U).card < lam)
    (hU_half : lam ≤ 2 * U.card)
    (hkStar : kStar ∈ Finset.Icc 1 η)
    (hmin : ∀ k ∈ Finset.Icc 1 η, (socialUFansAt μ η kStar U).card ≤ (socialUFansAt μ η k U).card)
    (hmax : ∀ p ∈ orderedBlockPairs η,
      (ufansOfBlockPair μ η p.1 p.2 U \ badUFans G μ η χ U kStar).card ≤
      (ufansOfBlockPair μ η iStar iStar' U \ badUFans G μ η χ U kStar).card) :
    lam ≤ 8 * η ^ 2 * (ufansOfBlockPair μ η iStar iStar' U \ badUFans G μ η χ U kStar).card := by
  -- Step 1: Averaging over `k ∈ [η]` gives `η * |Û_{k*}| ≤ |Û|`, so `100 * η * |Û_{k*}| ≤ lam`.
  have havg_k : η * (socialUFansAt μ η kStar U).card ≤ (socialUFans μ η U).card :=
    averaging_min_socialUFansAt hU hmin
  -- Step 2: Claim 5.6 gives `|ℬ_{k*}| ≤ 7|Û| + 6η|Û_{k*}|`, hence `4 * |ℬ_{k*}| ≤ lam`.
  have h56 := claim_5_6 hη hμ hkStar hχ hU hact
  have hbad_le : 4 * (badUFans G μ η χ U kStar).card ≤ lam := by
    have h100 : 100 * (badUFans G μ η χ U kStar).card ≤ 13 * lam := by
      calc 100 * (badUFans G μ η χ U kStar).card
          ≤ 100 * (7 * (socialUFans μ η U).card + 6 * η * (socialUFansAt μ η kStar U).card) :=
            Nat.mul_le_mul_left 100 h56
        _ = 7 * (100 * (socialUFans μ η U).card) +
            6 * (100 * (η * (socialUFansAt μ η kStar U).card)) := by ring
        _ ≤ 7 * lam + 6 * (100 * (socialUFans μ η U).card) :=
            Nat.add_le_add (Nat.mul_le_mul_left 7 (le_of_lt hguard))
              (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left 100 havg_k))
        _ ≤ 7 * lam + 6 * lam :=
            Nat.add_le_add_left (Nat.mul_le_mul_left 6 (le_of_lt hguard)) _
        _ = 13 * lam := by ring
    omega
  -- Step 3: `|𝒰 \ ℬ_{k*}| ≥ |𝒰| - |ℬ_{k*}| ≥ λ/2 - λ/4 = λ/4`.
  have hbad_sub : badUFans G μ η χ U kStar ⊆ U := fun _ hf => (mem_badUFans.mp hf).1
  have hsdiff_card : (U \ badUFans G μ η χ U kStar).card + (badUFans G μ η χ U kStar).card =
      U.card := Finset.card_sdiff_add_card_eq_card hbad_sub
  have hgood_quarter : lam ≤ 4 * (U \ badUFans G μ η χ U kStar).card := by omega
  -- Step 4: Averaging over `1 ≤ i < i' ≤ 2η` gives `|𝒰 \ ℬ_{k*}| ≤ 2η² * |𝒱|`.
  have havg_pair := averaging_max_goodBatch hη hμ hU hact hmax
  calc lam ≤ 4 * (U \ badUFans G μ η χ U kStar).card := hgood_quarter
    _ ≤ 4 * (2 * η ^ 2 * (ufansOfBlockPair μ η iStar iStar' U \ badUFans G μ η χ U kStar).card) :=
        Nat.mul_le_mul_left 4 havg_pair
    _ = 8 * η ^ 2 * (ufansOfBlockPair μ η iStar iStar' U \ badUFans G μ η χ U kStar).card := by
        ring

/-- **Corollary 5.7** (Section 5.3, `amplify.tex:273-275`):
during each iteration of Algorithm 4 (with `100 * |Û| < λ` and `λ ≤ 2|𝒰|`), `|Û|` increases by
at least `λ / (8η²)` (`8η²|Û| + λ ≤ 8η²|Û'|`).

Departure from the paper: inherits the factor `λ/(8η²)` instead of `λ/(4η²)` from Lemma 5.5.
See `corrections/paper.md`, "Lemma 5.5, the number of pairs". -/
theorem corollary_5_7 [DecidableEq V] [DecidableEq E]
    (choices : SparsifyChoices V E)
    {G : EdgeGraph V E} {μ η lam : ℕ} {st : SparsifyState V E}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hχ : G.IsPartialColoring μ st.coloring) (hU : IsSeparableUFans G μ st.coloring st.ufans)
    (hact : TypesInActive μ η st.ufans)
    (hguard : 100 * (socialUFans μ η st.ufans).card < lam)
    (hU_half : lam ≤ 2 * st.ufans.card) :
    8 * η ^ 2 * (socialUFans μ η st.ufans).card + lam ≤
      8 * η ^ 2 * (socialUFans μ η (sparsifyIter choices G μ η st).ufans).card := by
  let kStar := choices.pickK μ η st.ufans
  have hk_spec := choices.pickK_spec μ η st.ufans hη
  have hbad_eq : findBadUFans G μ η st.coloring st.ufans kStar =
      badUFans G μ η st.coloring st.ufans kStar :=
    findBadUFans_eq_badUFans hη hμ hk_spec.1 hχ hU hact
  let pair := choices.pickPair G μ η st.coloring st.ufans kStar
  have hp_spec := choices.pickPair_spec G μ η st.coloring st.ufans kStar hη
  let V' := ufansOfBlockPair μ η pair.1 pair.2 st.ufans \
      findBadUFans G μ η st.coloring st.ufans kStar
  have hV'_eq : V' = ufansOfBlockPair μ η pair.1 pair.2 st.ufans \
      badUFans G μ η st.coloring st.ufans kStar := by
    dsimp only [V']; rw [hbad_eq]
  let ps := choices.orderPaths (batchPaths G μ η st.coloring kStar V')
  have hps_spec := choices.orderPaths_spec (batchPaths G μ η st.coloring kStar V')
  have hp_mem : 1 ≤ pair.1 ∧ pair.1 < pair.2 ∧ pair.2 ≤ 2 * η :=
    mem_orderedBlockPairs.mp hp_spec.1
  have h53 := lemma_5_3 hη hμ
    (Finset.mem_Icc.mpr ⟨hp_mem.1, by omega⟩)
    (Finset.mem_Icc.mpr ⟨by omega, hp_mem.2.2⟩)
    hk_spec.1 hχ hU hact (hV'_eq ▸ Finset.Subset.refl _) hps_spec.1 hps_spec.2
  have h55 : lam ≤ 8 * η ^ 2 * V'.card := by
    rw [hV'_eq]
    exact lemma_5_5 hη hμ hχ hU hact hguard hU_half hk_spec.1 hk_spec.2 hp_spec.2
  have hgrow : (socialUFans μ η st.ufans).card + V'.card ≤
      (socialUFans μ η (sparsifyIter choices G μ η st).ufans).card := h53.2.2.2.2.1
  calc 8 * η ^ 2 * (socialUFans μ η st.ufans).card + lam
      ≤ 8 * η ^ 2 * (socialUFans μ η st.ufans).card + 8 * η ^ 2 * V'.card :=
        Nat.add_le_add_left h55 _
    _ = 8 * η ^ 2 * ((socialUFans μ η st.ufans).card + V'.card) := by ring
    _ ≤ 8 * η ^ 2 * (socialUFans μ η (sparsifyIter choices G μ η st).ufans).card :=
        Nat.mul_le_mul_left (8 * η ^ 2) hgrow

/-! ### Loop invariant, iteration bound (`≤ 8η²/100 + 1`), and termination -/

/-- Loop invariant maintained across iterations of Algorithm 4 (`sparsifyLoop`). -/
structure SparsifyLoopInv [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ η : ℕ) (χ_init : E → Option ℕ) (lam : ℕ)
    (st : SparsifyState V E) : Prop where
  isPartial : G.IsPartialColoring μ st.coloring
  same_uncolored : ∀ e ∈ G.edges, st.coloring e = none ↔ χ_init e = none
  isSeparable : IsSeparableUFans G μ st.coloring st.ufans
  typesInActive : TypesInActive μ η st.ufans
  claim54_inv : 3 * lam ≤ 5 * (st.ufans.card + 3 * (socialUFans μ η st.ufans).card)
  progress_inv : st.iters * lam ≤ 8 * η ^ 2 * (socialUFans μ η st.ufans).card
  steps_inv : st.steps ≤ (6 * G.edges.card + 1) + st.iters * (46 * G.edges.card * η ^ 2)

/-- One iteration of Algorithm 4 (`sparsifyIter`) preserves `SparsifyLoopInv` whenever the loop
guard `100 * |Û| < λ` holds. -/
theorem sparsifyIter_preserves_inv [DecidableEq V] [DecidableEq E]
    (choices : SparsifyChoices V E)
    {G : EdgeGraph V E} {μ η lam : ℕ} {χ_init : E → Option ℕ} {st : SparsifyState V E}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hinv : SparsifyLoopInv G μ η χ_init lam st)
    (hguard : 100 * (socialUFans μ η st.ufans).card < lam) :
    SparsifyLoopInv G μ η χ_init lam (sparsifyIter choices G μ η st) := by
  let kStar := choices.pickK μ η st.ufans
  have hk_spec := choices.pickK_spec μ η st.ufans hη
  have hbad_eq : findBadUFans G μ η st.coloring st.ufans kStar =
      badUFans G μ η st.coloring st.ufans kStar :=
    findBadUFans_eq_badUFans hη hμ hk_spec.1 hinv.isPartial hinv.isSeparable hinv.typesInActive
  let pair := choices.pickPair G μ η st.coloring st.ufans kStar
  have hp_spec := choices.pickPair_spec G μ η st.coloring st.ufans kStar hη
  let V' := ufansOfBlockPair μ η pair.1 pair.2 st.ufans \
      findBadUFans G μ η st.coloring st.ufans kStar
  have hV'_eq : V' = ufansOfBlockPair μ η pair.1 pair.2 st.ufans \
      badUFans G μ η st.coloring st.ufans kStar := by
    dsimp only [V']; rw [hbad_eq]
  let ps := choices.orderPaths (batchPaths G μ η st.coloring kStar V')
  have hps_spec := choices.orderPaths_spec (batchPaths G μ η st.coloring kStar V')
  have hp_mem : 1 ≤ pair.1 ∧ pair.1 < pair.2 ∧ pair.2 ≤ 2 * η :=
    mem_orderedBlockPairs.mp hp_spec.1
  have hi_Icc : pair.1 ∈ Finset.Icc 1 (2 * η) := Finset.mem_Icc.mpr ⟨hp_mem.1, by omega⟩
  have hi'_Icc : pair.2 ∈ Finset.Icc 1 (2 * η) := Finset.mem_Icc.mpr ⟨by omega, hp_mem.2.2⟩
  have hU_half : lam ≤ 2 * st.ufans.card := claim_5_4 hinv.claim54_inv hguard
  have h53 := lemma_5_3 hη hμ hi_Icc hi'_Icc hk_spec.1
    hinv.isPartial hinv.isSeparable hinv.typesInActive
    (hV'_eq ▸ Finset.Subset.refl _) hps_spec.1 hps_spec.2
  have hV'_nsoc : V' ⊆ ufansOfBlockPair μ η pair.1 pair.2 st.ufans \ socialUFans μ η st.ufans := by
    rw [hV'_eq]
    intro f hf
    rw [Finset.mem_sdiff] at hf ⊢
    exact ⟨hf.1, fun hs => hf.2 (socialUFans_subset_badUFans G μ η st.coloring st.ufans kStar hs)⟩
  have hm_pos : 1 ≤ G.edges.card := by
    have h2U := hinv.isSeparable.toIsSeparable.two_mul_card_le_edges
    omega
  have hstep_bound : sparsifyIterSteps G μ η st.coloring st.ufans kStar V' ≤
      46 * G.edges.card * η ^ 2 :=
    sparsifyIterSteps_le_mul_sq hη hμ hm_pos hi_Icc hi'_Icc hk_spec.1
      hinv.isPartial hinv.isSeparable hinv.typesInActive hV'_nsoc
  have h57 := corollary_5_7 choices hη hμ hinv.isPartial hinv.isSeparable
    hinv.typesInActive hguard hU_half
  refine {
    isPartial := h53.1
    same_uncolored := fun e he => by
      have huncol : G.uncolored (modifyBatch st.coloring st.ufans ps).1 = G.uncolored st.coloring :=
        h53.2.1
      have hmem : e ∈ G.uncolored (modifyBatch st.coloring st.ufans ps).1 ↔
          e ∈ G.uncolored st.coloring := by rw [huncol]
      simp only [EdgeGraph.mem_uncolored, he, true_and] at hmem
      exact hmem.trans (hinv.same_uncolored e he)
    isSeparable := h53.2.2.1
    typesInActive := h53.2.2.2.1
    claim54_inv := by
      have hstep54 := claim_5_4_step h53.2.2.2.2.1 h53.2.2.2.2.2
      have h5 := Nat.mul_le_mul_left 5 hstep54
      exact le_trans hinv.claim54_inv h5
    progress_inv := by
      change (st.iters + 1) * lam ≤
        8 * η ^ 2 * (socialUFans μ η (sparsifyIter choices G μ η st).ufans).card
      calc (st.iters + 1) * lam = st.iters * lam + lam := by ring
        _ ≤ 8 * η ^ 2 * (socialUFans μ η st.ufans).card + lam :=
            Nat.add_le_add_right hinv.progress_inv lam
        _ ≤ 8 * η ^ 2 * (socialUFans μ η (sparsifyIter choices G μ η st).ufans).card := h57
    steps_inv := by
      change st.steps + sparsifyIterSteps G μ η st.coloring st.ufans kStar V' ≤
        (6 * G.edges.card + 1) + (st.iters + 1) * (46 * G.edges.card * η ^ 2)
      calc st.steps + sparsifyIterSteps G μ η st.coloring st.ufans kStar V'
          ≤ ((6 * G.edges.card + 1) + st.iters * (46 * G.edges.card * η ^ 2)) +
              46 * G.edges.card * η ^ 2 :=
            Nat.add_le_add hinv.steps_inv hstep_bound
        _ = (6 * G.edges.card + 1) + (st.iters + 1) * (46 * G.edges.card * η ^ 2) := by ring
  }

/-- **Termination and iteration bound of Algorithm 4's while loop:**
starting from any state satisfying `SparsifyLoopInv` with `st.iters + fuel = sparsifyFuel η`,
`sparsifyLoop` preserves `SparsifyLoopInv`, executes at most `sparsifyFuel η = 8η²/100 + 1` total
iterations, and terminates with `λ ≤ 100 * |Û|` (never exhausting fuel while `100 * |Û| < λ`). -/
theorem sparsifyLoop_spec [DecidableEq V] [DecidableEq E]
    (choices : SparsifyChoices V E)
    {G : EdgeGraph V E} {μ η lam : ℕ} {χ_init : E → Option ℕ}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ) :
    ∀ (fuel : ℕ) (st : SparsifyState V E),
      SparsifyLoopInv G μ η χ_init lam st →
      st.iters + fuel = sparsifyFuel η →
      let res := sparsifyLoop choices G μ η lam fuel st
      SparsifyLoopInv G μ η χ_init lam res ∧
      res.iters ≤ sparsifyFuel η ∧
      lam ≤ 100 * (socialUFans μ η res.ufans).card := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hinv hfuel
    simp only [sparsifyLoop]
    refine ⟨hinv, by omega, ?_⟩
    by_contra hlt
    push Not at hlt
    have hlam_pos : 0 < lam := by omega
    have h8_pos : 0 < 8 * η ^ 2 := by
      have : 1 ≤ η ^ 2 := Nat.one_le_pow 2 η hη
      omega
    have h100_gt : 8 * η ^ 2 < 100 * st.iters := by
      have hit : st.iters = 8 * η ^ 2 / 100 + 1 := by
        unfold sparsifyFuel at hfuel; omega
      rw [hit]
      have hdm := Nat.div_add_mod (8 * η ^ 2) 100
      have hmod := Nat.mod_lt (8 * η ^ 2) (show 0 < 100 by omega)
      omega
    have hcontra : 100 * st.iters * lam < 8 * η ^ 2 * lam := by
      calc 100 * st.iters * lam
          = 100 * (st.iters * lam) := by ring
        _ ≤ 100 * (8 * η ^ 2 * (socialUFans μ η st.ufans).card) :=
            Nat.mul_le_mul_left 100 hinv.progress_inv
        _ = 8 * η ^ 2 * (100 * (socialUFans μ η st.ufans).card) := by ring
        _ < 8 * η ^ 2 * lam := Nat.mul_lt_mul_of_pos_left hlt h8_pos
    have h100_lt : 100 * st.iters < 8 * η ^ 2 :=
      Nat.lt_of_mul_lt_mul_right hcontra
    omega
  | succ fuel ih =>
    intro st hinv hfuel
    unfold sparsifyLoop
    by_cases hguard : 100 * (socialUFans μ η st.ufans).card < lam
    · simp only [hguard, ↓reduceIte]
      have hinv' := sparsifyIter_preserves_inv choices hη hμ hinv hguard
      have hfuel' : (sparsifyIter choices G μ η st).iters + fuel = sparsifyFuel η := by
        change st.iters + 1 + fuel = sparsifyFuel η
        omega
      exact ih (sparsifyIter choices G μ η st) hinv' hfuel'
    · simp only [hguard, ↓reduceIte]
      exact ⟨hinv, by omega, by omega⟩

/-- Explicit iteration bound of `Sparsify-Types`: at most `8η²/100 + 1` iterations. -/
theorem sparsifyLoop_iters_le [DecidableEq V] [DecidableEq E]
    (choices : SparsifyChoices V E)
    {G : EdgeGraph V E} {μ η : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hχ : G.IsPartialColoring μ χ) (hU : IsSeparableUFans G μ χ U)
    (hη : 10 ≤ η) (hμ : 10 * η ≤ μ) :
    let π := relabelColor U
    let initState : SparsifyState V E :=
      { coloring := relabelColoring π χ
        ufans := activeFilter μ η (relabelUFans π U)
        iters := 0
        steps := relabelSteps G U }
    (sparsifyLoop choices G μ η U.card (sparsifyFuel η) initState).iters ≤ 8 * η ^ 2 / 100 + 1 := by
  have h52 := claim_5_2 hχ hU (by omega) hμ
  let π := relabelColor U
  let initState : SparsifyState V E :=
    { coloring := relabelColoring π χ
      ufans := activeFilter μ η (relabelUFans π U)
      iters := 0
      steps := relabelSteps G U }
  have hinv0 : SparsifyLoopInv G μ η χ U.card initState := {
    isPartial := h52.1
    same_uncolored := h52.2.1
    isSeparable := h52.2.2.1
    typesInActive := h52.2.2.2.1
    claim54_inv := by
      have h35 : 3 * U.card ≤ 5 * initState.ufans.card := h52.2.2.2.2
      omega
    progress_inv := by simp [initState]
    steps_inv := by
      dsimp only [initState]
      simpa using relabelSteps_le hU
  }
  exact (sparsifyLoop_spec choices (by omega) (by omega)
    (sparsifyFuel η) initState hinv0 (Nat.zero_add _)).2.1

/-! ### Lemma 4.1 (`Sparsify-Types`, `lem:key`) -/

/-- Explicit step-count constant `K = 53` for `Lemma41Statement` (`K * (m * η ^ 4 + 1)`). -/
def sparsifyStepConst : ℕ := 53

/-- **Lemma 4.1 (`Sparsify-Types`, `lem:key`, Section 4 & Section 5)** for arbitrary tie-breaking
choices `choices : SparsifyChoices V E`: proves `Lemma41Statement` with explicit step constant
`sparsifyStepConst = 53`. -/
theorem lemma_4_1_with {V E : Type*} [DecidableEq V] [DecidableEq E]
    (choices : SparsifyChoices V E) :
    Lemma41Statement (V := V) (E := E) (sparsifyTypesWith choices) sparsifyStepConst := by
  intro G μ χ U η hχ hU hη hμ
  have hη1 : 1 ≤ η := by omega
  have hμ2 : 2 * η ≤ μ := by omega
  have h52 := claim_5_2 hχ hU hη1 hμ
  let π := relabelColor U
  let initState : SparsifyState V E :=
    { coloring := relabelColoring π χ
      ufans := activeFilter μ η (relabelUFans π U)
      iters := 0
      steps := relabelSteps G U }
  have hinv0 : SparsifyLoopInv G μ η χ U.card initState := {
    isPartial := h52.1
    same_uncolored := h52.2.1
    isSeparable := h52.2.2.1
    typesInActive := h52.2.2.2.1
    claim54_inv := by
      have h35 : 3 * U.card ≤ 5 * initState.ufans.card := h52.2.2.2.2
      omega
    progress_inv := by simp [initState]
    steps_inv := by
      dsimp only [initState]
      simpa using relabelSteps_le hU
  }
  have hloop := sparsifyLoop_spec choices hη1 hμ2
    (sparsifyFuel η) initState hinv0 (Nat.zero_add _)
  obtain ⟨hinvF, hitersF, hcardF⟩ := hloop
  let finalState := sparsifyLoop choices G μ η U.card (sparsifyFuel η) initState
  change SparsifyLoopInv G μ η χ U.card finalState at hinvF
  change finalState.iters ≤ sparsifyFuel η at hitersF
  change U.card ≤ 100 * (socialUFans μ η finalState.ufans).card at hcardF
  dsimp only [sparsifyTypesWith]
  refine ⟨hinvF.isPartial, hinvF.same_uncolored, ?_, ?_, ?_, ?_, ?_, hcardF, ?_⟩
  · exact hinvF.isSeparable.subset (Finset.filter_subset _ _)
  · intro k
    unfold colorPairBlock
    exact Finset.union_subset
      (colorBlock_subset_Icc_mu (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      (colorBlock_subset_Icc_mu (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  · intro k₁ k₂ hne
    refine colorPairBlock_disjoint ?_
    intro heq
    exact hne (Fin.ext (by omega))
  · intro k
    exact card_colorPairBlock_le hη1 (by omega)
  · intro f hf
    rw [socialUFans, Finset.mem_filter] at hf
    obtain ⟨k, hk, ht⟩ :=
      (isSocial_iff_exists_colorPairBlock (hinvF.isSeparable.mem_ufan f hf.1)).mp hf.2
    rw [Finset.mem_Icc] at hk
    refine ⟨⟨k - 1, by omega⟩, ?_⟩
    have hk_eq : (k - 1) + 1 = k := by omega
    simpa only [hk_eq] using ht
  · have hfuel_le : sparsifyFuel η ≤ η ^ 2 := by
      unfold sparsifyFuel
      have hη2 : 100 ≤ η ^ 2 := by
        calc 100 = 10 * 10 := rfl
          _ ≤ η * η := Nat.mul_le_mul hη hη
          _ = η ^ 2 := by ring
      omega
    have hiters_le : finalState.iters ≤ η ^ 2 := le_trans hitersF hfuel_le
    have hUfin_le : finalState.ufans.card ≤ G.edges.card := by
      have h2 := hinvF.isSeparable.toIsSeparable.two_mul_card_le_edges
      omega
    have hm_le : G.edges.card ≤ G.edges.card * η ^ 4 := by
      have hη4 : 1 ≤ η ^ 4 := Nat.one_le_pow 4 η hη1
      calc G.edges.card = G.edges.card * 1 := (Nat.mul_one _).symm
        _ ≤ G.edges.card * η ^ 4 := Nat.mul_le_mul_left _ hη4
    have hloop_steps : finalState.iters * (46 * G.edges.card * η ^ 2) ≤
        46 * (G.edges.card * η ^ 4) := by
      calc finalState.iters * (46 * G.edges.card * η ^ 2)
          ≤ η ^ 2 * (46 * G.edges.card * η ^ 2) := Nat.mul_le_mul_right _ hiters_le
        _ = 46 * (G.edges.card * η ^ 4) := by ring
    change finalState.steps + finalState.ufans.card ≤
      sparsifyStepConst * (G.edges.card * η ^ 4 + 1)
    unfold sparsifyStepConst
    calc finalState.steps + finalState.ufans.card
        ≤ ((6 * G.edges.card + 1) + finalState.iters * (46 * G.edges.card * η ^ 2)) +
            G.edges.card := Nat.add_le_add hinvF.steps_inv hUfin_le
      _ ≤ ((6 * (G.edges.card * η ^ 4) + 1) + 46 * (G.edges.card * η ^ 4)) +
            G.edges.card * η ^ 4 :=
          Nat.add_le_add
            (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hm_le) 1) hloop_steps)
            hm_le
      _ ≤ 53 * (G.edges.card * η ^ 4 + 1) := by omega

/-- **Lemma 4.1 (`Sparsify-Types`, `lem:key`, Section 4 & Section 5):**
`sparsifyTypes` satisfies `Lemma41Statement` with explicit step-count constant
`sparsifyStepConst = 53`. -/
theorem lemma_4_1 {V E : Type*} [DecidableEq V] [DecidableEq E] :
    Lemma41Statement (V := V) (E := E) sparsifyTypes sparsifyStepConst :=
  lemma_4_1_with defaultSparsifyChoices

end VizingDet
