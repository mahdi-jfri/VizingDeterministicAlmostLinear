module

public import VizingDet.Amplify.BadUFans
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Vizing.ColorUFans.Basic

/-!
# Section 5.4 path-length bounds: `k`-relevant paths, batches, and finding `k`-bad u-fans

This file formalizes the total-length bounds of Section 5.4 (`amplify.tex`, lines 297–302) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2):

* `IsKRelevantPath`: predicate characterizing `k`-relevant maximal alternating paths (maximal
  `{C_ℓ(j), C_i(j)}`-alternating paths with `ℓ ∈ {2k - 1, 2k}`, `i ∈ [2η] \ {2k - 1, 2k}`,
  `j ∈ [r]`, starting from a vertex missing at least one of the two colors).
* `sum_kRelevantPaths_finset_length_le`: for any finite set `S` of distinct `k`-relevant maximal
  alternating paths (without requiring `Fintype V`), the total length is at most `2ηm`.
* `allKRelevantPaths` and `sum_kRelevantPaths_length_le`: specialization to the set of all
  distinct `k`-relevant paths when `Fintype V` is available.
* `sum_batchPaths_length_le'` and `sum_batchPaths_length_le`: for any batch
  `𝒱 ⊆ 𝒰_{i,i'} \ Û`, every path in `𝒫_k(𝒱)` is `k`-relevant, so the total length of `𝒫_k(𝒱)`
  is at most `2ηm`.
* `socialWalkCost`, `sum_socialWalks_length_le'`, and `sum_socialWalks_length_le`: across all
  walks from social u-fans performed by Section 5.4's "Finding `k`-Bad U-Fans" procedure
  (`findBadUFans`), each non-empty `k`-relevant path is traversed at most twice, so the total
  walked length is at most `4ηm`.
-/

@[expose] public section

namespace VizingDet

open Vizing

variable {V E : Type*}

/-! ### Total length of all distinct `k`-relevant paths (Section 5.4, line 297) -/

/-- A maximal alternating path `p : AltPathSpec V E` is a **`k`-relevant path** (Section 5.4,
`amplify.tex:297`) if it is the maximal `{C_ℓ(j), C_i(j)}`-alternating path starting at some
vertex `x` missing at least one of those two colors, for some `ℓ ∈ {2k - 1, 2k}`,
`i ∈ [2η] \ {2k - 1, 2k}`, and `j ∈ [r]`. -/
def IsKRelevantPath [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (μ η : ℕ)
    (χ : E → Option ℕ) (k : ℕ) (p : AltPathSpec V E) : Prop :=
  ∃ ℓ i j x,
    (ℓ = 2 * k - 1 ∨ ℓ = 2 * k) ∧
    i ∈ Finset.Icc 1 (2 * η) ∧ i ≠ 2 * k - 1 ∧ i ≠ 2 * k ∧
    j ∈ Finset.Icc 1 (blockSize μ η) ∧
    (blockColor μ η ℓ j ∈ G.miss μ χ x ∨ blockColor μ η i j ∈ G.miss μ χ x) ∧
    p = maxAltPathSpec G μ χ (blockColor μ η ℓ j) (blockColor μ η i j) x

/-- The finite set of all distinct `k`-relevant maximal alternating paths: maximal
`{C_ℓ(j), C_i(j)}`-alternating paths for `ℓ ∈ {2k - 1, 2k}`, `i ∈ [2η] \ {2k - 1, 2k}`,
`j ∈ [r]` (Section 5.4, line 297). -/
noncomputable def allKRelevantPaths [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ η : ℕ) (χ : E → Option ℕ) (k : ℕ) : Finset (AltPathSpec V E) :=
  ({2 * k - 1, 2 * k} : Finset ℕ).biUnion fun ℓ =>
    ((Finset.Icc 1 (2 * η)).filter fun i => i ≠ 2 * k - 1 ∧ i ≠ 2 * k).biUnion fun i =>
      (Finset.Icc 1 (blockSize μ η)).biUnion fun j =>
        let α := blockColor μ η ℓ j
        let β := blockColor μ η i j
        (Finset.univ.filter fun x : V => α ∈ G.miss μ χ x ∨ β ∈ G.miss μ χ x).image
          fun x => maxAltPathSpec G μ χ α β x

/-- For a fixed pair of colors `α, β ∈ [μ]`, the sum of lengths of any finite set `S` of distinct
maximal `{α, β}`-alternating paths is at most `m_α + m_β` (without requiring `Fintype V`). -/
private theorem sum_maxAltPathSpec_finset_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 μ) (hβ : β ∈ Finset.Icc 1 μ)
    {S : Finset (AltPathSpec V E)}
    (hS : ∀ p ∈ S, ∃ x : V, (α ∈ G.miss μ χ x ∨ β ∈ G.miss μ χ x) ∧
      p = maxAltPathSpec G μ χ α β x) :
    ∑ p ∈ S, p.edges.card ≤ G.colorCount χ α + G.colorCount χ β := by
  have hdisj : (S : Set (AltPathSpec V E)).PairwiseDisjoint AltPathSpec.edges := by
    intro p₁ hp₁ p₂ hp₂ hne
    obtain ⟨x₁, hx₁, rfl⟩ := hS p₁ hp₁
    obtain ⟨x₂, hx₂, rfl⟩ := hS p₂ hp₂
    have hs₁ := maxAltPathSpec_isMaxAltPathSpec hχ hα hβ hx₁
    have hs₂ := maxAltPathSpec_isMaxAltPathSpec hχ hα hβ hx₂
    rcases (hs₁.eq_or_compat_of_same_colors hχ hs₂ rfl rfl).1 with heq | ⟨hd, _⟩
    · exact absurd heq hne
    · exact hd
  have hsub : S.biUnion AltPathSpec.edges ⊆ G.colorClass χ α ∪ G.colorClass χ β := by
    intro e he
    obtain ⟨p, hpS, hep⟩ := Finset.mem_biUnion.mp he
    obtain ⟨x, hx, rfl⟩ := hS p hpS
    have hP := EdgeGraph.maxAltPath_spec hχ hα hβ hx
    have heP : e ∈ G.maxAltPath μ χ α β x := List.mem_toFinset.mp hep
    have heG : e ∈ G.edges := hP.1.1.edges_mem heP
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem heP
    rw [Finset.mem_union, EdgeGraph.mem_colorClass, EdgeGraph.mem_colorClass]
    rcases hP.1.2 with ha | hb
    · have hc := ha idx hidx; split_ifs at hc <;> [exact Or.inl ⟨heG, hc⟩; exact Or.inr ⟨heG, hc⟩]
    · have hc := hb idx hidx; split_ifs at hc <;> [exact Or.inr ⟨heG, hc⟩; exact Or.inl ⟨heG, hc⟩]
  calc ∑ p ∈ S, p.edges.card
      = (S.biUnion AltPathSpec.edges).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (G.colorClass χ α ∪ G.colorClass χ β).card := Finset.card_le_card hsub
    _ ≤ (G.colorClass χ α).card + (G.colorClass χ β).card := Finset.card_union_le _ _
    _ = G.colorCount χ α + G.colorCount χ β := rfl

private theorem sum_biUnion_le_nat {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hle : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]
      exact Nat.le_add_right _ _
    exact le_trans hle (Nat.add_le_add_left ih _)

/-- **Section 5.4, total length of any finite set of `k`-relevant paths** (`amplify.tex:297`):
For each `k ∈ [η]`, the total length of any finite set `S` of distinct `k`-relevant maximal
alternating paths is at most `2ηm` (without requiring `Fintype V`). -/
theorem sum_kRelevantPaths_finset_length_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η k : ℕ} (hη : 1 ≤ η) (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {S : Finset (AltPathSpec V E)} (hS : ∀ p ∈ S, IsKRelevantPath G μ η χ k p) :
    ∑ p ∈ S, p.edges.card ≤ 2 * η * G.edges.card := by
  classical
  have hk_b := Finset.mem_Icc.mp hk
  let inB : Finset ℕ := {2 * k - 1, 2 * k}
  let outB : Finset ℕ := (Finset.Icc 1 (2 * η)).filter fun i => i ≠ 2 * k - 1 ∧ i ≠ 2 * k
  let J : Finset ℕ := Finset.Icc 1 (blockSize μ η)
  have hin_sub : inB ⊆ Finset.Icc 1 (2 * η) := by
    intro x hx
    simp only [inB, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]; rcases hx with rfl | rfl <;> omega
  have hin_card : inB.card = 2 := Finset.card_pair (by omega)
  have hout_card : outB.card = 2 * η - 2 := by
    have heq : outB = Finset.Icc 1 (2 * η) \ inB := by
      ext i; simp [outB, inB, not_or]
    rw [heq, Finset.card_sdiff_of_subset hin_sub, Nat.card_Icc, hin_card]; omega
  let slice : ℕ → ℕ → ℕ → Finset (AltPathSpec V E) := fun ℓ i j =>
    S.filter fun p =>
      ∃ x : V, (blockColor μ η ℓ j ∈ G.miss μ χ x ∨ blockColor μ η i j ∈ G.miss μ χ x) ∧
        p = maxAltPathSpec G μ χ (blockColor μ η ℓ j) (blockColor μ η i j) x
  have hS_sub : S ⊆ inB.biUnion fun ℓ => outB.biUnion fun i => J.biUnion fun j => slice ℓ i j := by
    intro p hp
    obtain ⟨ℓ, i, j, x, hℓ, hi, hi1, hi2, hj, hmiss, rfl⟩ := hS p hp
    rw [Finset.mem_biUnion]
    refine ⟨ℓ, by simp [inB, hℓ], Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hi1, hi2⟩,
      Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hp, x, hmiss, rfl⟩⟩⟩⟩
  have h1 : ∑ p ∈ S, p.edges.card ≤
      ∑ ℓ ∈ inB, ∑ i ∈ outB, ∑ j ∈ J,
        (G.colorCount χ (blockColor μ η ℓ j) + G.colorCount χ (blockColor μ η i j)) := by
    refine le_trans (Finset.sum_le_sum_of_subset hS_sub) ?_
    refine le_trans (sum_biUnion_le_nat ..) (Finset.sum_le_sum fun ℓ hℓ => ?_)
    refine le_trans (sum_biUnion_le_nat ..) (Finset.sum_le_sum fun i hi => ?_)
    refine le_trans (sum_biUnion_le_nat ..) (Finset.sum_le_sum fun j hj => ?_)
    exact sum_maxAltPathSpec_finset_le hχ
      (blockColor_mem_Icc_mu (hin_sub hℓ) hj)
      (blockColor_mem_Icc_mu (Finset.mem_filter.mp hi).1 hj)
      fun p hp => (Finset.mem_filter.mp hp).2
  let m_block : ℕ → ℕ := fun b => ∑ j ∈ J, G.colorCount χ (blockColor μ η b j)
  let m_in : ℕ := ∑ ℓ ∈ inB, m_block ℓ
  let m_out : ℕ := ∑ i ∈ outB, m_block i
  have h2 : (∑ ℓ ∈ inB, ∑ i ∈ outB, ∑ j ∈ J,
        (G.colorCount χ (blockColor μ η ℓ j) + G.colorCount χ (blockColor μ η i j))) =
      outB.card * m_in + inB.card * m_out := by
    have hinner : ∀ ℓ ∈ inB, ∀ i ∈ outB,
        (∑ j ∈ J, (G.colorCount χ (blockColor μ η ℓ j) + G.colorCount χ (blockColor μ η i j))) =
        m_block ℓ + m_block i := fun ℓ _ i _ => Finset.sum_add_distrib
    calc (∑ ℓ ∈ inB, ∑ i ∈ outB, ∑ j ∈ J,
            (G.colorCount χ (blockColor μ η ℓ j) + G.colorCount χ (blockColor μ η i j)))
        = ∑ ℓ ∈ inB, ∑ i ∈ outB, (m_block ℓ + m_block i) :=
            Finset.sum_congr rfl fun ℓ hℓ => Finset.sum_congr rfl fun i hi => hinner ℓ hℓ i hi
      _ = ∑ ℓ ∈ inB, (outB.card * m_block ℓ + m_out) :=
            Finset.sum_congr rfl fun ℓ _ => by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ = (∑ ℓ ∈ inB, outB.card * m_block ℓ) + inB.card * m_out := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ = outB.card * m_in + inB.card * m_out := by
            rw [← Finset.mul_sum]
  have h3 : m_in + m_out ≤ G.edges.card := by
    have hpart : inB ∪ outB = Finset.Icc 1 (2 * η) := by
      ext b
      simp only [Finset.mem_union, inB, outB, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ((rfl | rfl) | ⟨hb, _⟩)
        · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · exact hb
      · intro hb
        by_cases h : b = 2 * k - 1 ∨ b = 2 * k
        · exact Or.inl h
        · exact Or.inr ⟨hb, not_or.mp h⟩
    have hdisj_io : Disjoint inB outB := by
      rw [Finset.disjoint_left]
      intro b hb₁ hb₂
      simp only [inB, Finset.mem_insert, Finset.mem_singleton] at hb₁
      have h2 := (Finset.mem_filter.mp hb₂).2
      exact hb₁.elim h2.1 h2.2
    have hsum_all : m_in + m_out =
        ∑ p ∈ Finset.Icc 1 (2 * η) ×ˢ J, G.colorCount χ (blockColor μ η p.1 p.2) := by
      rw [← Finset.sum_union hdisj_io, hpart, Finset.sum_product]
    rw [hsum_all]
    have hdisj_cls : ((Finset.Icc 1 (2 * η) ×ˢ J : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
        fun p => G.colorClass χ (blockColor μ η p.1 p.2) := by
      intro p₁ hp₁ p₂ hp₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he₁ he₂
      rw [EdgeGraph.mem_colorClass] at he₁ he₂
      have heq_c : blockColor μ η p₁.1 p₁.2 = blockColor μ η p₂.1 p₂.2 :=
        Option.some.inj (he₁.2.symm.trans he₂.2)
      have hp₁' := Finset.mem_product.mp hp₁
      have hp₂' := Finset.mem_product.mp hp₂
      have ⟨h1, h2⟩ := blockColor_inj (Finset.mem_Icc.mp hp₁'.1).1 (Finset.mem_Icc.mp hp₂'.1).1
        hp₁'.2 hp₂'.2 heq_c
      exact hne (Prod.ext h1 h2)
    calc (∑ p ∈ Finset.Icc 1 (2 * η) ×ˢ J, G.colorCount χ (blockColor μ η p.1 p.2))
        = ((Finset.Icc 1 (2 * η) ×ˢ J).biUnion fun p =>
            G.colorClass χ (blockColor μ η p.1 p.2)).card :=
            (Finset.card_biUnion hdisj_cls).symm
      _ ≤ G.edges.card := Finset.card_le_card fun e he => by
            obtain ⟨p, _, hep⟩ := Finset.mem_biUnion.mp he
            exact (EdgeGraph.mem_colorClass.mp hep).1
  have hle_in : outB.card * m_in ≤ 2 * η * m_in := Nat.mul_le_mul_right m_in (by omega)
  have hle_out : inB.card * m_out ≤ 2 * η * m_out := Nat.mul_le_mul_right m_out (by omega)
  calc ∑ p ∈ S, p.edges.card
      ≤ outB.card * m_in + inB.card * m_out := h2 ▸ h1
    _ ≤ 2 * η * m_in + 2 * η * m_out := Nat.add_le_add hle_in hle_out
    _ = 2 * η * (m_in + m_out) := (Nat.mul_add (2 * η) m_in m_out).symm
    _ ≤ 2 * η * G.edges.card := Nat.mul_le_mul_left (2 * η) h3

/-- **Section 5.4, total length of `k`-relevant paths** (`amplify.tex:297`):
For each `k ∈ [η]`, the total length of all distinct `k`-relevant maximal alternating paths is
at most `2ηm`. -/
theorem sum_kRelevantPaths_length_le [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η k : ℕ} (hη : 1 ≤ η) (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ) :
    ∑ p ∈ allKRelevantPaths G μ η χ k, p.edges.card ≤ 2 * η * G.edges.card := by
  refine sum_kRelevantPaths_finset_length_le hη hk hχ fun p hp => ?_
  unfold allKRelevantPaths at hp
  obtain ⟨ℓ, hℓ, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨j, hj, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
  rw [Finset.mem_filter] at hi hx
  exact ⟨ℓ, i, j, x, hℓ, hi.1, hi.2.1, hi.2.2, hj, hx.2, rfl⟩

/-- Every path in `batchPaths G μ η χ k V'` for a batch `V' ⊆ 𝒰_{i,i'} \ Û` is `k`-relevant,
so its total length is at most `2ηm` (without requiring `Fintype V`). -/
theorem sum_batchPaths_length_le' [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η i i' k : ℕ}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hi : i ∈ Finset.Icc 1 (2 * η)) (hi' : i' ∈ Finset.Icc 1 (2 * η))
    (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U V' : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U)
    (hV' : V' ⊆ ufansOfBlockPair μ η i i' U \ socialUFans μ η U) :
    ∑ p ∈ batchPaths G μ η χ k V', p.edges.card ≤ 2 * η * G.edges.card := by
  refine sum_kRelevantPaths_finset_length_le hη hk hχ fun p hp => ?_
  obtain ⟨f, hfV, hpf⟩ := Finset.mem_biUnion.mp hp
  have hsd := hV' hfV
  have hfmem := (Finset.mem_sdiff.mp hsd).1
  have hfU := (Finset.mem_filter.mp hfmem).1
  have hnsoc : ¬ IsSocial μ η f := fun h =>
    (Finset.mem_sdiff.mp hsd).2 (Finset.mem_filter.mpr ⟨hfU, h⟩)
  obtain ⟨a, j, x, ha, ha1, ha2, hj, _, hxc, hℓ, _, hp_eq, _, _, _, _⟩ :=
    mem_computePaths_spec hη hμ hi hi' hk hχ (hU.mem_ufan f hfU) hfmem hnsoc hpf
  exact ⟨targetBlockOfPair k i i' a, a, j, x, hℓ,
    by rcases ha with rfl | rfl <;> assumption, ha1, ha2, hj,
    Or.inr ((hU.mem_ufan f hfU).toIsDamagedUFan.colorAt_mem_miss hxc), hp_eq⟩

/-- Every path in `batchPaths G μ η χ k V'` for a batch `V' ⊆ 𝒰_{i,i'} \ Û` belongs to
`allKRelevantPaths G μ η χ k`, so its total length is at most `2ηm`. -/
theorem sum_batchPaths_length_le [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η i i' k : ℕ}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hi : i ∈ Finset.Icc 1 (2 * η)) (hi' : i' ∈ Finset.Icc 1 (2 * η))
    (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U V' : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U)
    (hV' : V' ⊆ ufansOfBlockPair μ η i i' U \ socialUFans μ η U) :
    ∑ p ∈ batchPaths G μ η χ k V', p.edges.card ≤ 2 * η * G.edges.card :=
  sum_batchPaths_length_le' hη hμ hi hi' hk hχ hU hV'

/-- Total length of all alternating-path walks performed by Section 5.4's "Finding `k`-Bad U-Fans"
procedure (`findBadUFans`). -/
noncomputable def socialWalkCost [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ η : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (k : ℕ) : ℕ :=
  ∑ f' ∈ socialUFans μ η U,
    ∑ x ∈ f'.vertices,
      match f'.colorAt x with
      | none => 0
      | some c =>
        ∑ p ∈ relevantPartnerBlocks η k (colorBlockIdx μ η c),
          (G.maxAltPath μ χ c (blockColor μ η p (colorBlockOffset μ η c)) x).length

/-- **Section 5.4, total walk length for finding `ℬ_k`** (`amplify.tex:298`, without `Fintype V`):
Each non-empty `k`-relevant alternating path is traversed at most twice across all social-u-fan
walks in `findBadUFans`, so `socialWalkCost G μ η χ U k ≤ 4ηm`. -/
theorem sum_socialWalks_length_le' [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η k : ℕ} (hη : 1 ≤ η) (hμ : 2 * η ≤ μ) (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U) (hAct : TypesInActive μ η U) :
    socialWalkCost G μ η χ U k ≤ 4 * η * G.edges.card := by
  have hr : 0 < blockSize μ η := blockSize_pos hη hμ
  let T : Finset (UFan3 V E × V × ℕ) :=
    (socialUFans μ η U).biUnion fun f' =>
      f'.vertices.biUnion fun x =>
        match f'.colorAt x with
        | none => ∅
        | some c =>
          (relevantPartnerBlocks η k (colorBlockIdx μ η c)).image fun p => (f', x, p)
  let walkSpec : UFan3 V E × V × ℕ → AltPathSpec V E := fun t =>
    let c := (t.1.colorAt t.2.1).getD 0
    maxAltPathSpec G μ χ c (blockColor μ η t.2.2 (colorBlockOffset μ η c)) t.2.1
  have hcost_eq : socialWalkCost G μ η χ U k = ∑ t ∈ T, (walkSpec t).edges.card := by
    unfold socialWalkCost
    have hd1 : ((socialUFans μ η U : Finset (UFan3 V E)) : Set (UFan3 V E)).PairwiseDisjoint
        fun f' => f'.vertices.biUnion fun x =>
          match f'.colorAt x with
          | none => ∅
          | some c =>
            (relevantPartnerBlocks η k (colorBlockIdx μ η c)).image fun p => (f', x, p) := by
      intro f₁ _ f₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht₁ ht₂
      obtain ⟨x₁, _, ht₁⟩ := Finset.mem_biUnion.mp ht₁
      obtain ⟨x₂, _, ht₂⟩ := Finset.mem_biUnion.mp ht₂
      cases h1 : f₁.colorAt x₁ <;> rw [h1] at ht₁
      · simp at ht₁
      · cases h2 : f₂.colorAt x₂ <;> rw [h2] at ht₂
        · simp at ht₂
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ht₁
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp ht₂
          exact hne (congrArg Prod.fst heq).symm
    rw [show T = _ from rfl, Finset.sum_biUnion hd1]
    refine Finset.sum_congr rfl fun f' hf' => ?_
    have hf'_U := (Finset.mem_filter.mp hf').1
    have hf'_uf := hU.mem_ufan f' hf'_U
    have hd2 : (f'.vertices : Set V).PairwiseDisjoint fun x =>
        match f'.colorAt x with
        | none => ∅
        | some c =>
          (relevantPartnerBlocks η k (colorBlockIdx μ η c)).image fun p => (f', x, p) := by
      intro x₁ _ x₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht₁ ht₂
      cases h1 : f'.colorAt x₁ <;> rw [h1] at ht₁
      · simp at ht₁
      · cases h2 : f'.colorAt x₂ <;> rw [h2] at ht₂
        · simp at ht₂
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ht₁
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp ht₂
          exact hne (congrArg (fun u => u.2.1) heq).symm
    rw [Finset.sum_biUnion hd2]
    refine Finset.sum_congr rfl fun x hx => ?_
    rcases Option.eq_none_or_eq_some (f'.colorAt x) with hnone | ⟨c, hfc⟩
    · rw [hnone]; simp
    · rw [hfc]
      have hinj : Set.InjOn (fun p => (f', x, p))
          (relevantPartnerBlocks η k (colorBlockIdx μ η c) : Set ℕ) :=
        fun _ _ _ _ h => congrArg (fun u => u.2.2) h
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun p hp => ?_
      dsimp only [walkSpec, maxAltPathSpec, mkAltPathSpec]
      rw [hfc, Option.getD_some]
      have hc_act : c ∈ Finset.Icc 1 (activeColors μ η) := by
        have hsub := hf'_uf.type_mem_colorTypes_self_iff.mp (hAct f' hf'_U)
        apply hsub
        rw [UFan3.type_eq_biUnion_colorAt hf'_uf.center_ne_leaf₁ hf'_uf.center_ne_leaf₂
            hf'_uf.leaf₁_ne_leaf₂, Finset.mem_biUnion]
        exact ⟨x, hx, Option.mem_toFinset.mpr hfc⟩
      have hP := EdgeGraph.maxAltPath_spec hχ
        (Finset.Icc_subset_Icc_right (activeColors_le μ η) hc_act)
        (blockColor_mem_Icc_mu (mem_relevantPartnerBlocks_Icc hk hp) (colorBlockOffset_mem (c := c) hr))
        (Or.inl (hf'_uf.toIsDamagedUFan.colorAt_mem_miss hfc))
      exact (List.toFinset_card_of_nodup hP.1.1.nodup).symm
  let Tpos := T.filter fun t => (walkSpec t).edges.Nonempty
  have hsum_pos : ∑ t ∈ T, (walkSpec t).edges.card = ∑ t ∈ Tpos, (walkSpec t).edges.card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hne : (walkSpec t).edges.Nonempty
    · simp [hne]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  let S_walk : Finset (AltPathSpec V E) := Tpos.image walkSpec
  have hS_rel : ∀ q ∈ S_walk, IsKRelevantPath G μ η χ k q := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
    have htT := (Finset.mem_filter.mp ht).1
    obtain ⟨f', hf', ht1⟩ := Finset.mem_biUnion.mp htT
    obtain ⟨x, hx, ht2⟩ := Finset.mem_biUnion.mp ht1
    rcases Option.eq_none_or_eq_some (f'.colorAt x) with hnone | ⟨c, hfc⟩
    · rw [hnone] at ht2; simp at ht2
    · rw [hfc] at ht2
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht2
      have hf'_U := (Finset.mem_filter.mp hf').1
      have hf'_uf := hU.mem_ufan f' hf'_U
      have hc_act : c ∈ Finset.Icc 1 (activeColors μ η) := by
        have hsub := hf'_uf.type_mem_colorTypes_self_iff.mp (hAct f' hf'_U)
        apply hsub
        rw [UFan3.type_eq_biUnion_colorAt hf'_uf.center_ne_leaf₁ hf'_uf.center_ne_leaf₂
            hf'_uf.leaf₁_ne_leaf₂, Finset.mem_biUnion]
        exact ⟨x, hx, Option.mem_toFinset.mpr hfc⟩
      have hm_Icc := colorBlockIdx_mem_of_mem_activeColors hr hc_act
      have hj_Icc : colorBlockOffset μ η c ∈ Finset.Icc 1 (blockSize μ η) := colorBlockOffset_mem hr
      have hc_eq : blockColor μ η (colorBlockIdx μ η c) (colorBlockOffset μ η c) = c :=
        blockColor_idx_offset (Finset.mem_Icc.mp hc_act).1
      have hc_miss : c ∈ G.miss μ χ x := hf'_uf.toIsDamagedUFan.colorAt_mem_miss hfc
      have hc_Icc : c ∈ Finset.Icc 1 μ :=
        Finset.Icc_subset_Icc_right (activeColors_le μ η) hc_act
      have hp_Icc := mem_relevantPartnerBlocks_Icc hk hp
      have hc'_Icc : blockColor μ η p (colorBlockOffset μ η c) ∈ Finset.Icc 1 μ :=
        blockColor_mem_Icc_mu hp_Icc hj_Icc
      dsimp only [walkSpec]
      rw [hfc, Option.getD_some]
      unfold relevantPartnerBlocks at hp
      by_cases hm : colorBlockIdx μ η c = 2 * k - 1 ∨ colorBlockIdx μ η c = 2 * k
      · simp only [hm, ↓reduceIte, Finset.mem_filter] at hp
        exact ⟨colorBlockIdx μ η c, p, colorBlockOffset μ η c, x, hm, hp.1, hp.2.1, hp.2.2,
          hj_Icc, Or.inl (hc_eq.symm ▸ hc_miss), by rw [hc_eq]⟩
      · simp only [hm, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hp
        have hno := not_or.mp hm
        refine ⟨p, colorBlockIdx μ η c, colorBlockOffset μ η c, x, hp, hm_Icc, hno.1, hno.2,
          hj_Icc, Or.inr (hc_eq.symm ▸ hc_miss), ?_⟩
        rw [hc_eq]
        exact (maxAltPathSpec_symm hχ hc'_Icc hc_Icc (Or.inr hc_miss)).symm
  have hfiber : ∀ q ∈ S_walk,
      (Tpos.filter fun t => walkSpec t = q).card ≤ 2 := by
    intro q _
    by_cases hemp : (Tpos.filter fun t => walkSpec t = q).Nonempty
    · obtain ⟨t₀, ht₀⟩ := hemp
      have ht₀_pos := (Finset.mem_filter.mp ht₀).1
      have hq_eq : walkSpec t₀ = q := (Finset.mem_filter.mp ht₀).2
      have hq_ne : q.edges.Nonempty := hq_eq ▸ (Finset.mem_filter.mp ht₀_pos).2
      have hspec_t : ∀ t ∈ Tpos, ∃ c, t.1 ∈ socialUFans μ η U ∧ t.1.colorAt t.2.1 = some c ∧
          t.2.2 ∈ relevantPartnerBlocks η k (colorBlockIdx μ η c) ∧
          IsMaxAltPathSpec G μ χ (walkSpec t) ∧
          t.2.1 ∈ (walkSpec t).ends ∧
          (c = (walkSpec t).c₁ ∨ c = (walkSpec t).c₂) ∧
          blockColor μ η t.2.2 (colorBlockOffset μ η c) =
            swapNat (walkSpec t).c₁ (walkSpec t).c₂ c := by
        intro t ht
        have htT := (Finset.mem_filter.mp ht).1
        obtain ⟨f', hf', ht1⟩ := Finset.mem_biUnion.mp htT
        obtain ⟨x, hx, ht2⟩ := Finset.mem_biUnion.mp ht1
        rcases Option.eq_none_or_eq_some (f'.colorAt x) with hnone | ⟨c, hfc⟩
        · rw [hnone] at ht2; simp at ht2
        · rw [hfc] at ht2
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht2
          have hf'_U := (Finset.mem_filter.mp hf').1
          have hf'_uf := hU.mem_ufan f' hf'_U
          have hc_act : c ∈ Finset.Icc 1 (activeColors μ η) := by
            have hsub := hf'_uf.type_mem_colorTypes_self_iff.mp (hAct f' hf'_U)
            apply hsub
            rw [UFan3.type_eq_biUnion_colorAt hf'_uf.center_ne_leaf₁ hf'_uf.center_ne_leaf₂
                hf'_uf.leaf₁_ne_leaf₂, Finset.mem_biUnion]
            exact ⟨x, hx, Option.mem_toFinset.mpr hfc⟩
          have hc_Icc := Finset.Icc_subset_Icc_right (activeColors_le μ η) hc_act
          have hc'_Icc := blockColor_mem_Icc_mu (mem_relevantPartnerBlocks_Icc hk hp)
            (colorBlockOffset_mem (c := c) hr)
          have hc_miss := hf'_uf.toIsDamagedUFan.colorAt_mem_miss hfc
          refine ⟨c, hf', hfc, hp, ?_, ?_, ?_, ?_⟩
          · dsimp only [walkSpec]; rw [hfc, Option.getD_some]
            exact maxAltPathSpec_isMaxAltPathSpec hχ hc_Icc hc'_Icc (Or.inl hc_miss)
          · dsimp only [walkSpec]; rw [hfc, Option.getD_some]; exact Sym2.mem_mk_left _ _
          · dsimp only [walkSpec, maxAltPathSpec, mkAltPathSpec]; rw [hfc, Option.getD_some]
            by_cases hle : c ≤ blockColor μ η p (colorBlockOffset μ η c)
            · exact Or.inl (min_eq_left hle).symm
            · exact Or.inr (max_eq_left (le_of_not_ge hle)).symm
          · dsimp only [walkSpec, maxAltPathSpec, mkAltPathSpec]; rw [hfc, Option.getD_some]
            by_cases hle : c ≤ blockColor μ η p (colorBlockOffset μ η c)
            · rw [min_eq_left hle, max_eq_right hle, swapNat_left]
            · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle), swapNat_right]
      obtain ⟨_, _, _, _, hq_spec, _, _, _⟩ := hspec_t t₀ ht₀_pos
      rw [hq_eq] at hq_spec
      rcases hq_spec with ⟨_, u, v, P, hP, hq_ends, hq_edges⟩
      have hP_ne : P ≠ [] := by
        intro hnil; rw [hnil] at hq_edges; simp [hq_edges] at hq_ne
      have hcard_le : (Tpos.filter fun t => walkSpec t = q).card ≤ ({u, v} : Finset V).card := by
        refine Finset.card_le_card_of_injOn (fun t => t.2.1) ?_ ?_
        · intro t ht
          have ht_pos := (Finset.mem_filter.mp ht).1
          have ht_q := (Finset.mem_filter.mp ht).2
          obtain ⟨_, _, _, _, _, ht_end, _, _⟩ := hspec_t t ht_pos
          rw [ht_q, hq_ends, Sym2.mem_iff] at ht_end
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
          exact ht_end
        · intro t₁ ht₁ t₂ ht₂ hx_eq
          have h1_pos := (Finset.mem_filter.mp ht₁).1
          have h1_q := (Finset.mem_filter.mp ht₁).2
          have h2_pos := (Finset.mem_filter.mp ht₂).1
          have h2_q := (Finset.mem_filter.mp ht₂).2
          obtain ⟨c₁, hf₁, hc₁, hp₁, _, he₁, hcab₁, hsw₁⟩ := hspec_t t₁ h1_pos
          obtain ⟨c₂, hf₂, hc₂, hp₂, _, he₂, hcab₂, hsw₂⟩ := hspec_t t₂ h2_pos
          rw [h1_q] at he₁ hcab₁ hsw₁
          rw [h2_q] at he₂ hcab₂ hsw₂
          dsimp only at hx_eq
          have hf₁U := (Finset.mem_filter.mp hf₁).1
          have hf₂U := (Finset.mem_filter.mp hf₂).1
          have hmiss₁ := (hU.mem_ufan t₁.1 hf₁U).toIsDamagedUFan.colorAt_mem_miss hc₁
          have hmiss₂ := (hU.mem_ufan t₂.1 hf₂U).toIsDamagedUFan.colorAt_mem_miss (hx_eq ▸ hc₂)
          have huniq_miss : c₁ = c₂ := by
            rw [hq_ends, Sym2.mem_iff] at he₁
            have hP_at : ∃ w Q, G.IsMaxAltPathFrom μ χ q.c₁ q.c₂ t₁.2.1 w Q ∧ Q ≠ [] := by
              rcases he₁ with h | h
              · exact ⟨v, P, h ▸ hP, hP_ne⟩
              · exact ⟨u, P.reverse, h ▸ hP.reverse, by simp [hP_ne]⟩
            obtain ⟨w, Q, hQ, hQne⟩ := hP_at
            rcases hcab₁ with rfl | rfl <;> rcases hcab₂ with rfl | rfl
            · rfl
            · exact absurd hmiss₂ (hQ.first_altColors_of_miss hmiss₁ hQne).2
            · exact absurd hmiss₂ (hQ.symm.first_altColors_of_miss hmiss₁ hQne).2
            · rfl
          subst huniq_miss
          have hf_eq : t₁.1 = t₂.1 := hU.color_inj t₁.2.1 t₁.1 hf₁U t₂.1 hf₂U c₁ hc₁ (hx_eq ▸ hc₂)
          have hp_eq : t₁.2.2 = t₂.2.2 := by
            have hbc := hsw₁.trans hsw₂.symm
            have hp₁_pos := (Finset.mem_Icc.mp (mem_relevantPartnerBlocks_Icc hk hp₁)).1
            have hp₂_pos := (Finset.mem_Icc.mp (mem_relevantPartnerBlocks_Icc hk hp₂)).1
            exact (blockColor_inj hp₁_pos hp₂_pos (colorBlockOffset_mem hr)
              (colorBlockOffset_mem hr) hbc).1
          exact Prod.ext hf_eq (Prod.ext hx_eq hp_eq)
      exact le_trans hcard_le (le_trans (Finset.card_insert_le _ _) (by simp))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp
  calc socialWalkCost G μ η χ U k
      = ∑ t ∈ Tpos, (walkSpec t).edges.card := hcost_eq.trans hsum_pos
    _ = ∑ q ∈ S_walk,
          ∑ t ∈ Tpos.filter (fun t => walkSpec t = q), (walkSpec t).edges.card :=
          (Finset.sum_fiberwise_of_maps_to (fun _ ht => Finset.mem_image_of_mem walkSpec ht) _).symm
    _ = ∑ q ∈ S_walk,
          (Tpos.filter (fun t => walkSpec t = q)).card * q.edges.card := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2],
              Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ q ∈ S_walk, 2 * q.edges.card :=
          Finset.sum_le_sum fun q hq => Nat.mul_le_mul_right _ (hfiber q hq)
    _ = 2 * ∑ q ∈ S_walk, q.edges.card := (Finset.mul_sum ..).symm
    _ ≤ 2 * (2 * η * G.edges.card) :=
          Nat.mul_le_mul_left 2 (sum_kRelevantPaths_finset_length_le hη hk hχ hS_rel)
    _ = 4 * η * G.edges.card := by ring

/-- **Section 5.4, total walk length for finding `ℬ_k`** (`amplify.tex:298`):
Each non-empty `k`-relevant alternating path is traversed at most twice across all social-u-fan
walks in `findBadUFans`, so `socialWalkCost G μ η χ U k ≤ 4ηm`. -/
theorem sum_socialWalks_length_le [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η k : ℕ} (hη : 1 ≤ η) (hμ : 2 * η ≤ μ) (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U) (hAct : TypesInActive μ η U) :
    socialWalkCost G μ η χ U k ≤ 4 * η * G.edges.card :=
  sum_socialWalks_length_le' hη hμ hk hχ hU hAct

end VizingDet
