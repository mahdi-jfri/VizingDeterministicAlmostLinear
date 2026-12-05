module

public import VizingDet.Amplify.Claim51
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lemma 5.3: effect of `Modify-Types` on social and damaged u-fans (Section 5.3)

This file formalizes Lemma 5.3 (`amplify.tex`, lines 190–196) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2):

* `swapNat_not_mem_social_type` and `kGood_no_social_hit`: flipping any `k`-relevant path that
  hits a social u-fan `f' ∈ Û` introduces a color on the opposite side of `𝒞_k` from `τ(f')`;
  hence no `k`-relevant path of a `k`-good u-fan hits any social u-fan, and every social u-fan is
  completely unchanged by `Modify-Types(𝒱, k)` on a good batch `𝒱 ⊆ 𝒰_{i,i'} \ ℬ_k`.
* `batch_member_becomes_social`: every u-fan `f ∈ 𝒱` becomes a valid (non-damaged) aligned (hence
  social) u-fan after `Modify-Types(𝒱, k)`.
* `card_modified_outside_batch_le_one`: each path `p ∈ 𝒫_k(𝒱)` modifies at most one u-fan outside
  `𝒱` (since it already modifies a member of `𝒱` and by Lemma 3.4 modifies at most `2` u-fans).
* **Lemma 5.3 (`lemma_5_3`)**: for a batch `𝒱 ⊆ 𝒰_{i,i'} \ ℬ_k` of a separable collection of
  u-fans with types in `[q] × [q]`, after `Modify-Types(𝒱, k)` and removing damaged u-fans:
  1. `χ'` is a proper partial `μ`-coloring with the same uncolored edges as `χ`,
  2. `𝒰''` is a separable collection of u-fans (`IsSeparableUFans`) with types in `[q] × [q]`,
  3. `|Û''| ≥ |Û| + |𝒱|` (note: the paper states "increases by `|𝒱|`", whereas a u-fan outside
     `𝒱` may also become social; "at least" is what Claim 5.4 uses), and
  4. `|𝒰| ≤ |𝒰''| + 3 |𝒱|`.
-/

@[expose] public section

namespace VizingDet

open Vizing

variable {V E : Type*}

/-! ### Effect of `Modify-Types` on batch members -/

/-- Every u-fan `f ∈ V'` becomes an aligned (hence social) non-damaged u-fan after
`Modify-Types(V', k)`. -/
private theorem batch_member_becomes_social [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η i i' k : ℕ}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hi : i ∈ Finset.Icc 1 (2 * η)) (hi' : i' ∈ Finset.Icc 1 (2 * η))
    (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U V' : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U)
    (hV' : V' ⊆ ufansOfBlockPair μ η i i' U \ socialUFans μ η U)
    {ps : List (AltPathSpec V E)} (hnd : ps.Nodup)
    (hps : ps.toFinset = batchPaths G μ η χ k V')
    (hsep' : IsSeparable G μ (modifyBatch χ U ps).1 (modifyBatch χ U ps).2)
    {f : UFan3 V E} (hfV : f ∈ V') :
    IsUFan G μ (modifyBatch χ U ps).1 (modifyBatchUFan3 ps f) ∧
    IsSocial μ η (modifyBatchUFan3 ps f) := by
  have hr : 0 < blockSize μ η := blockSize_pos hη hμ
  have hi_b := Finset.mem_Icc.mp hi
  have hi'_b := Finset.mem_Icc.mp hi'
  have hk_b := Finset.mem_Icc.mp hk
  have hf_sd := hV' hfV
  have hf_mem := (Finset.mem_sdiff.mp hf_sd).1
  have hf_U := (Finset.mem_filter.mp hf_mem).1
  have hf := hU.mem_ufan f hf_U
  have hnsoc : ¬ IsSocial μ η f := fun h =>
    (Finset.mem_sdiff.mp hf_sd).2 (Finset.mem_filter.mpr ⟨hf_U, h⟩)
  have hcompat : ∀ p₁ ∈ ps, ∀ p₂ ∈ ps, AltPathCompat p₁ p₂ := by
    intro p₁ hp₁ p₂ hp₂
    obtain ⟨f₁, hf₁V, hp₁f⟩ := Finset.mem_biUnion.mp (hps ▸ List.mem_toFinset.mpr hp₁)
    obtain ⟨f₂, hf₂V, hp₂f⟩ := Finset.mem_biUnion.mp (hps ▸ List.mem_toFinset.mpr hp₂)
    exact (claim_5_1_strong hη hμ hi hi' hk hχ hU (hV' hf₁V) (hV' hf₂V) hp₁f hp₂f).1
  set i_u := colorBlockIdx μ η f.colorCenter
  set j_u := colorBlockOffset μ η f.colorCenter
  set i_v := colorBlockIdx μ η f.colorLeaf₁
  set j_v := colorBlockOffset μ η f.colorLeaf₁
  set ℓ := targetBlocks k i_u i_v
  have hidx := blockIdx_pair_of_mem_ufansOfBlockPair hr hi_b.1 hi'_b.1 hf hf_mem
  have hcond := blockPair_nonSocial_cond hi hi' hk hf_mem hnsoc
  have hne_uv : i_u ≠ i_v := by
    dsimp only [i_u, i_v]
    rcases hidx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hcond.1
    · exact hcond.1.symm
  have hna_uv : ¬ ((i_u = 2 * k - 1 ∧ i_v = 2 * k) ∨ (i_u = 2 * k ∧ i_v = 2 * k - 1)) := by
    dsimp only [i_u, i_v]
    rcases hidx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hcond.2
    · rw [h1, h2]; rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · exact hcond.2 (Or.inr ⟨h4, h3⟩)
      · exact hcond.2 (Or.inl ⟨h4, h3⟩)
  have hts := targetBlocks_spec hk_b.1 hne_uv hna_uv
  have hju : j_u ∈ Finset.Icc 1 (blockSize μ η) := colorBlockOffset_mem hr
  have hjv : j_v ∈ Finset.Icc 1 (blockSize μ η) := colorBlockOffset_mem hr
  have hc_u_pos : 1 ≤ f.colorCenter :=
    (Finset.mem_Icc.mp (hf.toIsDamagedUFan.colorAt_mem_Icc (UFan3.colorAt_center f))).1
  have hc_v_pos : 1 ≤ f.colorLeaf₁ :=
    (Finset.mem_Icc.mp
      (hf.toIsDamagedUFan.colorAt_mem_Icc (UFan3.colorAt_leaf₁ hf.center_ne_leaf₁))).1
  have hno_hit_of_self : ∀ {b c : ℕ}, (b = i ∨ b = i') → (b = 2 * k - 1 ∨ b = 2 * k) →
      1 ≤ c → colorBlockIdx μ η c = b → ∀ p ∈ ps, c ≠ p.c₁ ∧ c ≠ p.c₂ := by
    intro b c hb_ii' hb_k hc_pos hc_idx p hp
    obtain ⟨g, hgV, hpg⟩ := Finset.mem_biUnion.mp (hps ▸ List.mem_toFinset.mpr hp)
    have hg_sd := hV' hgV
    have hg_mem := (Finset.mem_sdiff.mp hg_sd).1
    have hg_U := (Finset.mem_filter.mp hg_mem).1
    have hng : ¬ IsSocial μ η g := fun h =>
      (Finset.mem_sdiff.mp hg_sd).2 (Finset.mem_filter.mpr ⟨hg_U, h⟩)
    obtain ⟨a, j, _, ha, ha1, ha2, hj, _, _, hℓp, _, _, _, hpc₁, hpc₂, _⟩ :=
      mem_computePaths_spec hη hμ hi hi' hk hχ (hU.mem_ufan g hg_U) hg_mem hng hpg
    have hℓp_ne_b : targetBlockOfPair k i i' a ≠ b := by
      unfold targetBlockOfPair targetBlocksOrdered
      rcases ha with rfl | rfl <;> rcases hb_ii' with rfl | rfl
      · rcases hb_k with rfl | rfl <;> [exact absurd rfl ha1; exact absurd rfl ha2]
      · rcases hb_k with rfl | rfl <;> split_ifs <;> dsimp only <;> omega
      · rcases hb_k with rfl | rfl <;> split_ifs <;> dsimp only <;> omega
      · rcases hb_k with rfl | rfl <;> [exact absurd rfl ha1; exact absurd rfl ha2]
    have ha_ne_b : a ≠ b := by rcases hb_k with rfl | rfl <;> [exact ha1; exact ha2]
    have hℓp_pos : 1 ≤ targetBlockOfPair k i i' a := by rcases hℓp with h | h <;> omega
    have ha_pos : 1 ≤ a := by rcases ha with rfl | rfl <;> omega
    have hne1 : c ≠ blockColor μ η (targetBlockOfPair k i i' a) j := by
      intro heq
      have := congrArg (colorBlockIdx μ η) heq
      rw [hc_idx, colorBlockIdx_blockColor hℓp_pos hj] at this
      exact hℓp_ne_b this.symm
    have hne2 : c ≠ blockColor μ η a j := by
      intro heq
      have := congrArg (colorBlockIdx μ η) heq
      rw [hc_idx, colorBlockIdx_blockColor ha_pos hj] at this
      exact ha_ne_b this.symm
    rw [hpc₁, hpc₂]
    rcases min_choice (blockColor μ η (targetBlockOfPair k i i' a) j) (blockColor μ η a j)
      with h1 | h1 <;>
    rcases max_choice (blockColor μ η (targetBlockOfPair k i i' a) j) (blockColor μ η a j)
      with h2 | h2 <;>
    rw [h1, h2] <;> exact ⟨by assumption, by assumption⟩
  have hswap_max : ∀ (t j c : ℕ) (z : V),
      let p := maxAltPathSpec G μ χ (blockColor μ η t j) c z
      p ∈ ps → f.colorAt z = some c →
      (modifyBatchUFan3 ps f).colorAt z = some (blockColor μ η t j) := by
    intro t j c z p hp hfc
    have hz : z ∈ p.ends := Sym2.mem_mk_left _ _
    have hc : c = p.c₁ ∨ c = p.c₂ := by
      dsimp only [p, maxAltPathSpec, mkAltPathSpec]
      by_cases hle : blockColor μ η t j ≤ c
      · right; exact (max_eq_right hle).symm
      · left; exact (min_eq_right (le_of_not_ge hle)).symm
    rw [colorAt_modifyBatchUFan3_of_hit hnd hcompat hfc hp hz hc]
    congr 1
    dsimp only [p, maxAltPathSpec, mkAltPathSpec]
    by_cases hle : blockColor μ η t j ≤ c
    · rw [min_eq_left hle, max_eq_right hle, swapNat_right]
    · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle), swapNat_left]
  have hcu : (modifyBatchUFan3 ps f).colorAt f.center = some (blockColor μ η ℓ.1 j_u) := by
    by_cases h1 : ℓ.1 = i_u
    · have hiu_k : i_u = 2 * k - 1 ∨ i_u = 2 * k := hts.2.2.1.mp h1
      have hiu_ii' : i_u = i ∨ i_u = i' := by
        rcases hidx with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
      rw [h1, blockColor_idx_offset hc_u_pos]
      exact colorAt_modifyBatchUFan3_of_none_hit (UFan3.colorAt_center f) fun p hp _ =>
        hno_hit_of_self hiu_ii' hiu_k hc_u_pos rfl p hp
    · have hp_mem : maxAltPathSpec G μ χ (blockColor μ η ℓ.1 j_u) f.colorCenter f.center ∈ ps := by
        rw [← List.mem_toFinset, hps]
        refine Finset.mem_biUnion.mpr ⟨f, hfV, ?_⟩
        unfold computePaths; dsimp only
        rw [Finset.mem_union]; left
        rw [ite_eq_right_iff.mpr fun heq => absurd heq h1]
        exact Finset.mem_singleton_self _
      exact hswap_max ℓ.1 j_u f.colorCenter f.center hp_mem (UFan3.colorAt_center f)
  have hcv : (modifyBatchUFan3 ps f).colorAt f.leaf₁ = some (blockColor μ η ℓ.2 j_v) := by
    by_cases h2 : ℓ.2 = i_v
    · have hiv_k : i_v = 2 * k - 1 ∨ i_v = 2 * k := hts.2.2.2.1.mp h2
      have hiv_ii' : i_v = i ∨ i_v = i' := by
        rcases hidx with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h]
      rw [h2, blockColor_idx_offset hc_v_pos]
      exact colorAt_modifyBatchUFan3_of_none_hit (UFan3.colorAt_leaf₁ hf.center_ne_leaf₁)
        fun p hp _ => hno_hit_of_self hiv_ii' hiv_k hc_v_pos rfl p hp
    · have hp_mem : maxAltPathSpec G μ χ (blockColor μ η ℓ.2 j_v) f.colorLeaf₁ f.leaf₁ ∈ ps := by
        rw [← List.mem_toFinset, hps]
        refine Finset.mem_biUnion.mpr ⟨f, hfV, ?_⟩
        unfold computePaths; dsimp only
        rw [Finset.mem_union]; right
        rw [ite_eq_right_iff.mpr fun heq => absurd heq h2]
        exact Finset.mem_insert_self _ _
      exact hswap_max ℓ.2 j_v f.colorLeaf₁ f.leaf₁ hp_mem (UFan3.colorAt_leaf₁ hf.center_ne_leaf₁)
  have hcw : (modifyBatchUFan3 ps f).colorAt f.leaf₂ = some (blockColor μ η ℓ.2 j_v) := by
    by_cases h2 : ℓ.2 = i_v
    · have hiv_k : i_v = 2 * k - 1 ∨ i_v = 2 * k := hts.2.2.2.1.mp h2
      have hiv_ii' : i_v = i ∨ i_v = i' := by
        rcases hidx with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h]
      rw [h2, blockColor_idx_offset hc_v_pos, hf.colorLeaf₁_eq_leaf₂]
      exact colorAt_modifyBatchUFan3_of_none_hit
        (UFan3.colorAt_leaf₂ hf.center_ne_leaf₂ hf.leaf₁_ne_leaf₂)
        fun p hp _ => hno_hit_of_self hiv_ii' hiv_k (hf.colorLeaf₁_eq_leaf₂ ▸ hc_v_pos)
          (by rw [← hf.colorLeaf₁_eq_leaf₂]) p hp
    · have hp_mem : maxAltPathSpec G μ χ (blockColor μ η ℓ.2 j_v) f.colorLeaf₂ f.leaf₂ ∈ ps := by
        rw [← List.mem_toFinset, hps]
        refine Finset.mem_biUnion.mpr ⟨f, hfV, ?_⟩
        unfold computePaths; dsimp only
        rw [Finset.mem_union]; right
        rw [ite_eq_right_iff.mpr fun heq => absurd heq h2]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact hswap_max ℓ.2 j_v f.colorLeaf₂ f.leaf₂ hp_mem
        (UFan3.colorAt_leaf₂ hf.center_ne_leaf₂ hf.leaf₁_ne_leaf₂)
  have hdmg : IsDamagedUFan G μ (modifyBatch χ U ps).1 (modifyBatchUFan3 ps f) := by
    apply hsep'.mem_damaged
    rw [modifyBatch_snd_eq_image]
    exact Finset.mem_image_of_mem _ hf_U
  have hcol_cen : (modifyBatchUFan3 ps f).colorCenter = blockColor μ η ℓ.1 j_u := by
    rw [← modifyBatchUFan3_center ps f, UFan3.colorAt_center] at hcu
    exact Option.some.inj hcu
  have hcol_l1 : (modifyBatchUFan3 ps f).colorLeaf₁ = blockColor μ η ℓ.2 j_v := by
    rw [← modifyBatchUFan3_leaf₁ ps f, UFan3.colorAt_leaf₁ hdmg.center_ne_leaf₁] at hcv
    exact Option.some.inj hcv
  have hcol_l2 : (modifyBatchUFan3 ps f).colorLeaf₂ = blockColor μ η ℓ.2 j_v := by
    rw [← modifyBatchUFan3_leaf₂ ps f,
        UFan3.colorAt_leaf₂ hdmg.center_ne_leaf₂ hdmg.leaf₁_ne_leaf₂] at hcw
    exact Option.some.inj hcw
  have hℓ1_pos : 1 ≤ ℓ.1 := by rcases hts.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> [rw [show ℓ.1 = _ from h]; rw [show ℓ.1 = _ from h]] <;> omega
  have hℓ2_pos : 1 ≤ ℓ.2 := by rcases hts.1 with ⟨_, h⟩ | ⟨_, h⟩ <;> [rw [show ℓ.2 = _ from h]; rw [show ℓ.2 = _ from h]] <;> omega
  have hne_cols : (modifyBatchUFan3 ps f).colorCenter ≠ (modifyBatchUFan3 ps f).colorLeaf₁ := by
    rw [hcol_cen, hcol_l1]
    intro heq
    exact hts.2.1 (blockColor_inj hℓ1_pos hℓ2_pos hju hjv heq).1
  have hf'_ufan : IsUFan G μ (modifyBatch χ U ps).1 (modifyBatchUFan3 ps f) :=
    ⟨hdmg, hne_cols, hcol_l1.trans hcol_l2.symm⟩
  refine ⟨hf'_ufan, Or.inr ⟨k, hk, ?_⟩⟩
  rw [hf'_ufan.type_mem_colorTypes_iff, hcol_cen, hcol_l1]
  have hju_b := Finset.mem_Icc.mp hju
  have hjv_b := Finset.mem_Icc.mp hjv
  rcases hts.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [h1, h2]
    exact ⟨blockColor_mem_colorBlock (by omega) hju_b.1 hju_b.2,
           blockColor_mem_colorBlock (by omega) hjv_b.1 hjv_b.2⟩
  · right; rw [h1, h2]
    exact ⟨blockColor_mem_colorBlock (by omega) hju_b.1 hju_b.2,
           blockColor_mem_colorBlock (by omega) hjv_b.1 hjv_b.2⟩

/-! ### Effect on social u-fans and `k`-good non-interference -/

/-- For any social u-fan `f' ∈ Û` and any path `p ∈ 𝒫_k(f)` of a non-social u-fan
`f ∈ 𝒰_{i,i'} \ Û`, if `f'.colorAt z = some c` with `c ∈ {p.c₁, p.c₂}`, then
`swapNat p.c₁ p.c₂ c ∉ f'.type`. -/
theorem swapNat_not_mem_social_type [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η i i' k : ℕ}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hi : i ∈ Finset.Icc 1 (2 * η)) (hi' : i' ∈ Finset.Icc 1 (2 * η))
    (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U)
    {f : UFan3 V E} (hf : f ∈ ufansOfBlockPair μ η i i' U \ socialUFans μ η U)
    {p : AltPathSpec V E} (hp : p ∈ computePaths G μ η χ k f)
    {f' : UFan3 V E} (hf' : f' ∈ socialUFans μ η U)
    {z : V} {c : ℕ} (hfc : f'.colorAt z = some c) (hc : c = p.c₁ ∨ c = p.c₂) :
    swapNat p.c₁ p.c₂ c ∉ f'.type := by
  have hr : 0 < blockSize μ η := blockSize_pos hη hμ
  have hk_b := Finset.mem_Icc.mp hk
  have hf_mem := (Finset.mem_sdiff.mp hf).1
  have hf_U := (Finset.mem_filter.mp hf_mem).1
  have hnsoc : ¬ IsSocial μ η f := fun h =>
    (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr ⟨hf_U, h⟩)
  obtain ⟨a, j, _, ha, ha1, ha2, hj, _, _, hℓ, _, _, _, hpc₁, hpc₂, _⟩ :=
    mem_computePaths_spec hη hμ hi hi' hk hχ (hU.mem_ufan f hf_U) hf_mem hnsoc hp
  have hf'_U := (Finset.mem_filter.mp hf').1
  have hf'_soc := (Finset.mem_filter.mp hf').2
  have hf'_ufan := hU.mem_ufan f' hf'_U
  obtain ⟨k', _, ht'⟩ := (isSocial_iff_exists_colorPairBlock hf'_ufan).mp hf'_soc
  have hsub' : f'.type ⊆ colorPairBlock μ η k' := hf'_ufan.type_mem_colorTypes_self_iff.mp ht'
  have hc_in_type : c ∈ f'.type := by
    rw [UFan3.type_eq_biUnion_colorAt hf'_ufan.center_ne_leaf₁ hf'_ufan.center_ne_leaf₂
        hf'_ufan.leaf₁_ne_leaf₂, Finset.mem_biUnion]
    exact ⟨z, UFan3.mem_vertices_of_colorAt_eq_some hfc, Option.mem_toFinset.mpr hfc⟩
  have hc_in_k' : c ∈ colorPairBlock μ η k' := hsub' hc_in_type
  have ha_pos : 1 ≤ a := by rcases ha with rfl | rfl <;> exact (Finset.mem_Icc.mp (by assumption)).1
  have hj_b := Finset.mem_Icc.mp hj
  have hcol_in : blockColor μ η (targetBlockOfPair k i i' a) j ∈ colorPairBlock μ η k := by
    unfold colorPairBlock
    rcases hℓ with h | h <;> rw [h]
    · exact Finset.mem_union_left _ (blockColor_mem_colorBlock (by omega) hj_b.1 hj_b.2)
    · exact Finset.mem_union_right _ (blockColor_mem_colorBlock (by omega) hj_b.1 hj_b.2)
  have hcol_out : blockColor μ η a j ∉ colorPairBlock μ η k := by
    intro hmem
    have hpos : 1 ≤ blockColor μ η a j := by unfold blockColor; omega
    have hidx := (mem_colorPairBlock_iff hr hk_b.1 hpos).mp hmem
    rw [colorBlockIdx_blockColor ha_pos hj] at hidx
    exact hidx.elim ha1 ha2
  have hswap_pair :
      (c = blockColor μ η (targetBlockOfPair k i i' a) j ∧
        swapNat p.c₁ p.c₂ c = blockColor μ η a j) ∨
      (c = blockColor μ η a j ∧
        swapNat p.c₁ p.c₂ c = blockColor μ η (targetBlockOfPair k i i' a) j) := by
    rw [hpc₁, hpc₂] at hc ⊢
    by_cases hle : blockColor μ η (targetBlockOfPair k i i' a) j ≤ blockColor μ η a j
    · rw [min_eq_left hle, max_eq_right hle] at hc ⊢
      rcases hc with rfl | rfl
      · exact Or.inl ⟨rfl, swapNat_left _ _⟩
      · exact Or.inr ⟨rfl, swapNat_right _ _⟩
    · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle)] at hc ⊢
      rcases hc with rfl | rfl
      · exact Or.inr ⟨rfl, swapNat_left _ _⟩
      · exact Or.inl ⟨rfl, swapNat_right _ _⟩
  intro hmem'
  have hsw_k' : swapNat p.c₁ p.c₂ c ∈ colorPairBlock μ η k' := hsub' hmem'
  rcases hswap_pair with ⟨hc_eq, hsw_eq⟩ | ⟨hc_eq, hsw_eq⟩
  · have hk_eq : k = k' := by
      by_contra hne
      exact Finset.disjoint_left.mp (colorPairBlock_disjoint hne) (hc_eq ▸ hcol_in) hc_in_k'
    exact hcol_out (hk_eq ▸ hsw_eq ▸ hsw_k')
  · have hk_eq : k = k' := by
      by_contra hne
      exact Finset.disjoint_left.mp (colorPairBlock_disjoint hne) (hsw_eq ▸ hcol_in) hsw_k'
    exact hcol_out (hk_eq ▸ hc_eq ▸ hc_in_k')

/-- If `f` is `k`-good, then no path `p ∈ 𝒫_k(f)` hits any social u-fan `f' ∈ Û` at any
vertex `z` with `c_{f'}(z) ∈ {p.c₁, p.c₂}`. -/
theorem kGood_no_social_hit [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η i i' k : ℕ}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hi : i ∈ Finset.Icc 1 (2 * η)) (hi' : i' ∈ Finset.Icc 1 (2 * η))
    (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U)
    {f : UFan3 V E} (hf : f ∈ ufansOfBlockPair μ η i i' U) (hgood : IsKGood G μ η χ U k f)
    {p : AltPathSpec V E} (hp : p ∈ computePaths G μ η χ k f)
    {f' : UFan3 V E} (hf' : f' ∈ socialUFans μ η U)
    {z : V} {c : ℕ} (hfc : f'.colorAt z = some c) (hz : z ∈ p.ends) :
    c ≠ p.c₁ ∧ c ≠ p.c₂ := by
  have hf_sd : f ∈ ufansOfBlockPair μ η i i' U \ socialUFans μ η U :=
    Finset.mem_sdiff.mpr ⟨hf, fun h => hgood.1 (Finset.mem_filter.mp h).2⟩
  let ps := (computePaths G μ η χ k f).toList
  have hnd : ps.Nodup := Finset.nodup_toList _
  have hto : ps.toFinset = computePaths G μ η χ k f := by
    ext q; simp [ps]
  have hcompat : ∀ p₁ ∈ ps, ∀ p₂ ∈ ps, AltPathCompat p₁ p₂ := fun p₁ h1 p₂ h2 =>
    (claim_5_1_strong hη hμ hi hi' hk hχ hU hf_sd hf_sd
      (hto ▸ List.mem_toFinset.mpr h1) (hto ▸ List.mem_toFinset.mpr h2)).1
  have hp_ps : p ∈ ps := List.mem_toFinset.mp (hto.symm ▸ hp)
  have htype_eq := hgood.2 ps hnd hto f' hf'
  have hcontra : ¬ (c = p.c₁ ∨ c = p.c₂) := by
    intro hc
    have hsw := colorAt_modifyBatchUFan3_of_hit hnd hcompat hfc hp_ps hz hc
    have hnot := swapNat_not_mem_social_type hη hμ hi hi' hk hχ hU hf_sd hp hf' hfc hc
    have hf'_ufan := hU.mem_ufan f' (Finset.mem_filter.mp hf').1
    have hcen_ne1 : (modifyBatchUFan3 ps f').center ≠ (modifyBatchUFan3 ps f').leaf₁ := by
      simp [hf'_ufan.center_ne_leaf₁]
    have hcen_ne2 : (modifyBatchUFan3 ps f').center ≠ (modifyBatchUFan3 ps f').leaf₂ := by
      simp [hf'_ufan.center_ne_leaf₂]
    have hl1_ne2 : (modifyBatchUFan3 ps f').leaf₁ ≠ (modifyBatchUFan3 ps f').leaf₂ := by
      simp [hf'_ufan.leaf₁_ne_leaf₂]
    have hmem_type : swapNat p.c₁ p.c₂ c ∈ (modifyBatchUFan3 ps f').type := by
      rw [UFan3.type_eq_biUnion_colorAt hcen_ne1 hcen_ne2 hl1_ne2, Finset.mem_biUnion]
      exact ⟨z, UFan3.mem_vertices_of_colorAt_eq_some hsw, Option.mem_toFinset.mpr hsw⟩
    rw [htype_eq] at hmem_type
    exact hnot hmem_type
  exact not_or.mp hcontra

/-- Every social u-fan `f' ∈ Û` is completely unchanged by `Modify-Types(V', k)` when
`V' ⊆ 𝒰_{i,i'} \ ℬ_k`. -/
private theorem social_unchanged_by_good_batch [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η i i' k : ℕ}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hi : i ∈ Finset.Icc 1 (2 * η)) (hi' : i' ∈ Finset.Icc 1 (2 * η))
    (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U V' : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U)
    (hV' : V' ⊆ ufansOfBlockPair μ η i i' U \ badUFans G μ η χ U k)
    {ps : List (AltPathSpec V E)} (hps : ps.toFinset = batchPaths G μ η χ k V')
    {f' : UFan3 V E} (hf' : f' ∈ socialUFans μ η U) :
    modifyBatchUFan3 ps f' = f' := by
  have hstep : ∀ p ∈ ps, flipUFan3AltPath p f' = f' := by
    intro p hp
    obtain ⟨f, hfV, hpf⟩ := Finset.mem_biUnion.mp (hps ▸ List.mem_toFinset.mpr hp)
    have hf_sd := hV' hfV
    have hf_mem := (Finset.mem_sdiff.mp hf_sd).1
    have hf_U := (Finset.mem_filter.mp hf_mem).1
    have hgood : IsKGood G μ η χ U k f := by
      by_contra hnot
      exact (Finset.mem_sdiff.mp hf_sd).2 (mem_badUFans.mpr ⟨hf_U, hnot⟩)
    have hf'_ufan := hU.mem_ufan f' (Finset.mem_filter.mp hf').1
    rcases p with ⟨a, b, e, s⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hno_z : ∀ z : V, z ∈ s(x, y) → f'.colorAt z ≠ some a ∧ f'.colorAt z ≠ some b := by
        intro z hz
        rcases Option.eq_none_or_eq_some (f'.colorAt z) with hnone | ⟨c, hfc⟩
        · rw [hnone]; simp
        · have hne := kGood_no_social_hit hη hμ hi hi' hk hχ hU hf_mem hgood hpf hf' hfc hz
          exact ⟨fun h => hne.1 (Option.some.inj (hfc.symm.trans h)),
                 fun h => hne.2 (Option.some.inj (hfc.symm.trans h))⟩
      have hx := hno_z x (Sym2.mem_mk_left _ _)
      have hy := hno_z y (Sym2.mem_mk_right _ _)
      unfold flipUFan3AltPath flipUFan3
      simp only [Sym2.lift_mk]
      split_ifs
      · exact UFan3.swapColorAt_eq_self_of_colorAt_ne
          hf'_ufan.center_ne_leaf₁ hf'_ufan.center_ne_leaf₂ hf'_ufan.leaf₁_ne_leaf₂ hx.1 hx.2
      · rw [UFan3.swapColorAt_eq_self_of_colorAt_ne
              hf'_ufan.center_ne_leaf₁ hf'_ufan.center_ne_leaf₂ hf'_ufan.leaf₁_ne_leaf₂ hx.1 hx.2,
            UFan3.swapColorAt_eq_self_of_colorAt_ne
              hf'_ufan.center_ne_leaf₁ hf'_ufan.center_ne_leaf₂ hf'_ufan.leaf₁_ne_leaf₂ hy.1 hy.2]
  clear hps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [modifyBatchUFan3, List.foldl_cons]
    rw [hstep p (List.mem_cons_self ..)]
    exact ih fun q hq => hstep q (List.mem_cons_of_mem _ hq)

/-! ### Bound on damaged u-fans and Lemma 5.3 -/

/-- Each path `p ∈ 𝒫_k(V')` modifies at most one u-fan in `U \ V'` (because it already modifies
at least one u-fan in `V'`, and by Lemma 3.4 it modifies at most `2` u-fans in `U`). -/
private theorem card_modified_outside_batch_le_one [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η i i' k : ℕ}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hi : i ∈ Finset.Icc 1 (2 * η)) (hi' : i' ∈ Finset.Icc 1 (2 * η))
    (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U V' : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U)
    (hV' : V' ⊆ ufansOfBlockPair μ η i i' U \ socialUFans μ η U)
    {p : AltPathSpec V E} (hp : p ∈ batchPaths G μ η χ k V') :
    ((U \ V').filter fun g => flipUFan3AltPath p g ≠ g).card ≤ 1 := by
  obtain ⟨f₀, hf₀V, hpf₀⟩ := Finset.mem_biUnion.mp hp
  have hf₀_sd := hV' hf₀V
  have hf₀_mem := (Finset.mem_sdiff.mp hf₀_sd).1
  have hf₀_U := (Finset.mem_filter.mp hf₀_mem).1
  have hnsoc₀ : ¬ IsSocial μ η f₀ := fun h =>
    (Finset.mem_sdiff.mp hf₀_sd).2 (Finset.mem_filter.mpr ⟨hf₀_U, h⟩)
  obtain ⟨a, j, x₀, _, _, _, _, _, hx₀c, _, _, hp_eq, hspec, hpc₁, hpc₂, hlt⟩ :=
    mem_computePaths_spec hη hμ hi hi' hk hχ (hU.mem_ufan f₀ hf₀_U) hf₀_mem hnsoc₀ hpf₀
  have hf₀_mod : flipUFan3AltPath p f₀ ≠ f₀ := by
    intro heq
    have hx₀_end : x₀ ∈ p.ends := by rw [hp_eq]; exact Sym2.mem_mk_left _ _
    have hc_eq := congrArg (fun g => g.colorAt x₀) heq
    rw [colorAt_flipUFan3AltPath_of_mem p f₀ hx₀_end, hx₀c, swapColor_some_eq_some_swapNat] at hc_eq
    have hsw : swapNat p.c₁ p.c₂ (blockColor μ η a j) = blockColor μ η a j :=
      Option.some.inj hc_eq
    have hmem_c : blockColor μ η a j = p.c₁ ∨ blockColor μ η a j = p.c₂ := by
      rw [hpc₁, hpc₂]
      by_cases hle : blockColor μ η (targetBlockOfPair k i i' a) j ≤ blockColor μ η a j
      · exact Or.inr (max_eq_right hle).symm
      · exact Or.inl (min_eq_right (le_of_not_ge hle)).symm
    rcases hmem_c with h | h
    · rw [h, swapNat_left] at hsw; omega
    · rw [h, swapNat_right] at hsw; omega
  obtain ⟨x, y, P, hP, hmk, _⟩ := hspec.flipAltPath_eq U
  have hmod2 : (U.filter fun g => flipUFan3AltPath p g ≠ g).card ≤ 2 := by
    have hle := card_modified_by_flip_le_two hU.toIsSeparable hP
    convert hle using 2
    ext g
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    conv_lhs => rw [hmk, flipUFan3AltPath_mk]
  have hsub : insert f₀ ((U \ V').filter fun g => flipUFan3AltPath p g ≠ g) ⊆
      U.filter fun g => flipUFan3AltPath p g ≠ g := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · exact Finset.mem_filter.mpr ⟨hf₀_U, hf₀_mod⟩
    · rw [Finset.mem_filter, Finset.mem_sdiff] at hg'
      exact Finset.mem_filter.mpr ⟨hg'.1.1, hg'.2⟩
  have hf₀_not : f₀ ∉ (U \ V').filter fun g => flipUFan3AltPath p g ≠ g := fun hmem =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hmem).1).2 hf₀V
  have hcard_ins := Finset.card_insert_of_notMem hf₀_not
  have := Finset.card_le_card hsub
  omega

/-- **Lemma 5.3** (Section 5.3, `lem:augment good:2`):
For a batch `𝒱 ⊆ 𝒰_{i,i'} \ ℬ_k` of a separable collection of u-fans `𝒰` with types in `[q] × [q]`,
let `(χ', 𝒰') := Modify-Types(𝒱, k)` (along any duplicate-free listing `ps` of `𝒫_k(𝒱)`) and
let `𝒰'' := {f ∈ 𝒰' | IsUFan G μ χ' f}` be the collection after removing damaged u-fans. Then:
1. `χ'` is a proper partial `μ`-edge coloring with the same uncolored edges as `χ`.
2. `𝒰''` is a separable collection of u-fans (`IsSeparableUFans`) with types in `[q] × [q]`.
3. `|Û''| ≥ |Û| + |𝒱|` (note: the paper states "increases by `|𝒱|`", whereas a u-fan outside `𝒱`
   may also become social; "at least" is what Claim 5.4 uses).
4. `|𝒰| ≤ |𝒰''| + 3 |𝒱|` (so `|𝒰|` shrinks by at most `3 |𝒱|`). -/
theorem lemma_5_3 [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η i i' k : ℕ}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hi : i ∈ Finset.Icc 1 (2 * η)) (hi' : i' ∈ Finset.Icc 1 (2 * η))
    (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U V' : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U)
    (hAct : TypesInActive μ η U)
    (hV' : V' ⊆ ufansOfBlockPair μ η i i' U \ badUFans G μ η χ U k)
    {ps : List (AltPathSpec V E)} (hnd : ps.Nodup)
    (hps : ps.toFinset = batchPaths G μ η χ k V') :
    let res := modifyBatch χ U ps
    let U'' := res.2.filter fun f => IsUFan G μ res.1 f
    G.IsPartialColoring μ res.1 ∧
    G.uncolored res.1 = G.uncolored χ ∧
    IsSeparableUFans G μ res.1 U'' ∧
    TypesInActive μ η U'' ∧
    (socialUFans μ η U).card + V'.card ≤ (socialUFans μ η U'').card ∧
    U.card ≤ U''.card + 3 * V'.card := by
  have hV'_nsoc : V' ⊆ ufansOfBlockPair μ η i i' U \ socialUFans μ η U := by
    intro f hf
    have h := hV' hf
    rw [Finset.mem_sdiff] at h ⊢
    exact ⟨h.1, fun hs => h.2 (socialUFans_subset_badUFans G μ η χ U k hs)⟩
  have hV'_U : V' ⊆ U := fun f hf => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hV' hf)).1).1
  have hspec : ∀ p ∈ ps, IsMaxAltPathSpec G μ χ p := by
    intro p hp
    obtain ⟨f, hfV, hpf⟩ := Finset.mem_biUnion.mp (hps ▸ List.mem_toFinset.mpr hp)
    have hsd := hV'_nsoc hfV
    have hmem := (Finset.mem_sdiff.mp hsd).1
    have hfU := (Finset.mem_filter.mp hmem).1
    have hnsoc : ¬ IsSocial μ η f := fun h =>
      (Finset.mem_sdiff.mp hsd).2 (Finset.mem_filter.mpr ⟨hfU, h⟩)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hs, _, _, _⟩ :=
      mem_computePaths_spec hη hμ hi hi' hk hχ (hU.mem_ufan f hfU) hmem hnsoc hpf
    exact hs
  have hcompat_col : ∀ p₁ ∈ ps, ∀ p₂ ∈ ps, p₁ ≠ p₂ →
      (p₁.c₁ = p₂.c₁ ∧ p₁.c₂ = p₂.c₂) ∨
      (p₁.c₁ ≠ p₂.c₁ ∧ p₁.c₁ ≠ p₂.c₂ ∧ p₁.c₂ ≠ p₂.c₁ ∧ p₁.c₂ ≠ p₂.c₂) := by
    intro p₁ h1 p₂ h2 _
    obtain ⟨f₁, hf₁V, hp₁⟩ := Finset.mem_biUnion.mp (hps ▸ List.mem_toFinset.mpr h1)
    obtain ⟨f₂, hf₂V, hp₂⟩ := Finset.mem_biUnion.mp (hps ▸ List.mem_toFinset.mpr h2)
    exact (claim_5_1_strong hη hμ hi hi' hk hχ hU (hV'_nsoc hf₁V) (hV'_nsoc hf₂V) hp₁ hp₂).2
  -- Step 1: Coloring, uncolored edges, and separability.
  obtain ⟨hχ', huncol', hsep'⟩ :=
    modifyBatch_preserves_invariants hχ hU.toIsSeparable hnd hspec hcompat_col
  set χ' := (modifyBatch χ U ps).1
  set U' := (modifyBatch χ U ps).2
  set U'' := U'.filter fun f => IsUFan G μ χ' f
  have hsep'' : IsSeparableUFans G μ χ' U'' := hsep'.filter_isUFan
  -- Step 2: `TypesInActive μ η U''`.
  have hpaths_active : ∀ p ∈ ps,
      p.c₁ ∈ Finset.Icc 1 (activeColors μ η) ∧ p.c₂ ∈ Finset.Icc 1 (activeColors μ η) := by
    intro p hp
    obtain ⟨f, hfV, hpf⟩ := Finset.mem_biUnion.mp (hps ▸ List.mem_toFinset.mpr hp)
    have hsd := hV'_nsoc hfV
    have hmem := (Finset.mem_sdiff.mp hsd).1
    have hfU := (Finset.mem_filter.mp hmem).1
    have hnsoc : ¬ IsSocial μ η f := fun h =>
      (Finset.mem_sdiff.mp hsd).2 (Finset.mem_filter.mpr ⟨hfU, h⟩)
    obtain ⟨a, j, _, ha, _, _, hj, _, _, hℓ, _, _, _, hc₁, hc₂, _⟩ :=
      mem_computePaths_spec hη hμ hi hi' hk hχ (hU.mem_ufan f hfU) hmem hnsoc hpf
    have hk_b := Finset.mem_Icc.mp hk
    have hℓ_Icc : targetBlockOfPair k i i' a ∈ Finset.Icc 1 (2 * η) :=
      Finset.mem_Icc.mpr (by rcases hℓ with h | h <;> omega)
    have ha_Icc : a ∈ Finset.Icc 1 (2 * η) := by rcases ha with rfl | rfl <;> assumption
    have h1 := blockColor_mem_activeColors hℓ_Icc hj
    have h2 := blockColor_mem_activeColors ha_Icc hj
    rw [hc₁, hc₂]
    rcases min_choice (blockColor μ η (targetBlockOfPair k i i' a) j) (blockColor μ η a j)
      with hm | hm <;>
    rcases max_choice (blockColor μ η (targetBlockOfPair k i i' a) j) (blockColor μ η a j)
      with hM | hM <;>
    rw [hm, hM] <;> exact ⟨by assumption, by assumption⟩
  have hAct'' : TypesInActive μ η U'' := by
    intro g hg
    have hg_ufan := hsep''.mem_ufan g hg
    have hg_U' := (Finset.mem_filter.mp hg).1
    rw [show U' = U.image (modifyBatchUFan3 ps) from modifyBatch_snd_eq_image χ U ps] at hg_U'
    obtain ⟨f, hfU, rfl⟩ := Finset.mem_image.mp hg_U'
    have hf_sub : f.type ⊆ Finset.Icc 1 (activeColors μ η) :=
      (hU.mem_ufan f hfU).type_mem_colorTypes_self_iff.mp (hAct f hfU)
    have hpres : ∀ (qs : List (AltPathSpec V E)),
        (∀ q ∈ qs, q.c₁ ∈ Finset.Icc 1 (activeColors μ η) ∧
                   q.c₂ ∈ Finset.Icc 1 (activeColors μ η)) →
        ∀ h : UFan3 V E, h.type ⊆ Finset.Icc 1 (activeColors μ η) →
        (modifyBatchUFan3 qs h).type ⊆ Finset.Icc 1 (activeColors μ η) := by
      intro qs hqs
      induction qs with
      | nil => intro h hh; exact hh
      | cons q qs ih =>
        intro h hh
        simp only [modifyBatchUFan3, List.foldl_cons]
        apply ih (fun r hr => hqs r (List.mem_cons_of_mem _ hr))
        have hq := hqs q (List.mem_cons_self ..)
        have hsw_mem : ∀ c, c ∈ Finset.Icc 1 (activeColors μ η) →
            swapNat q.c₁ q.c₂ c ∈ Finset.Icc 1 (activeColors μ η) := by
          intro c hc
          unfold swapNat; split_ifs <;> [exact hq.2; exact hq.1; exact hc]
        have hsw_sub : ∀ (z : V) (h₀ : UFan3 V E),
            h₀.type ⊆ Finset.Icc 1 (activeColors μ η) →
            (h₀.swapColorAt z q.c₁ q.c₂).type ⊆ Finset.Icc 1 (activeColors μ η) := by
          intro z h₀ hh₀ c hc
          simp only [UFan3.type, UFan3.swapColorAt, Finset.mem_insert,
            Finset.mem_singleton] at hc
          have h1 : h₀.colorCenter ∈ Finset.Icc 1 (activeColors μ η) :=
            hh₀ (by simp [UFan3.type])
          have h2 : h₀.colorLeaf₁ ∈ Finset.Icc 1 (activeColors μ η) :=
            hh₀ (by simp [UFan3.type])
          have h3 : h₀.colorLeaf₂ ∈ Finset.Icc 1 (activeColors μ η) :=
            hh₀ (by simp [UFan3.type])
          rcases hc with rfl | rfl | rfl <;> split_ifs <;>
            first | exact hsw_mem _ h1 | exact h1 | exact hsw_mem _ h2 | exact h2 |
                    exact hsw_mem _ h3 | exact h3
        rcases q with ⟨a, b, e, s⟩
        induction e using Sym2.ind with
        | _ x y =>
          unfold flipUFan3AltPath flipUFan3
          simp only [Sym2.lift_mk]
          split_ifs
          · exact hsw_sub x h hh
          · exact hsw_sub y _ (hsw_sub x h hh)
    exact hg_ufan.type_mem_colorTypes_self_iff.mpr (hpres ps hpaths_active f hf_sub)
  -- Step 3: `|Û''| ≥ |Û| + |V'|`.
  have hdisj_soc_V' : Disjoint (socialUFans μ η U) V' := by
    rw [Finset.disjoint_left]
    intro f hf_soc hf_V'
    exact (Finset.mem_sdiff.mp (hV'_nsoc hf_V')).2 hf_soc
  have hsub_soc : (socialUFans μ η U ∪ V').image (modifyBatchUFan3 ps) ⊆ socialUFans μ η U'' := by
    intro g hg
    obtain ⟨f, hfUV, rfl⟩ := Finset.mem_image.mp hg
    rw [socialUFans, Finset.mem_filter]
    rcases Finset.mem_union.mp hfUV with hf_soc | hf_V'
    · have hf_U := (Finset.mem_filter.mp hf_soc).1
      have heq := social_unchanged_by_good_batch hη hμ hi hi' hk hχ hU hV' hps hf_soc
      have hg_U' : modifyBatchUFan3 ps f ∈ U' := by
        rw [show U' = U.image (modifyBatchUFan3 ps) from modifyBatch_snd_eq_image χ U ps]
        exact Finset.mem_image_of_mem _ hf_U
      have hdmg : IsDamagedUFan G μ χ' (modifyBatchUFan3 ps f) := hsep'.mem_damaged _ hg_U'
      have hf_ufan := hU.mem_ufan f hf_U
      have hg_ufan : IsUFan G μ χ' (modifyBatchUFan3 ps f) := by
        refine ⟨hdmg, ?_, ?_⟩ <;> rw [heq]
        · exact hf_ufan.colorCenter_ne_leaf₁
        · exact hf_ufan.colorLeaf₁_eq_leaf₂
      exact ⟨Finset.mem_filter.mpr ⟨hg_U', hg_ufan⟩, heq.symm ▸ (Finset.mem_filter.mp hf_soc).2⟩
    · obtain ⟨hg_ufan, hg_soc⟩ :=
        batch_member_becomes_social hη hμ hi hi' hk hχ hU hV'_nsoc hnd hps hsep' hf_V'
      have hg_U' : modifyBatchUFan3 ps f ∈ U' := by
        rw [show U' = U.image (modifyBatchUFan3 ps) from modifyBatch_snd_eq_image χ U ps]
        exact Finset.mem_image_of_mem _ (hV'_U hf_V')
      exact ⟨Finset.mem_filter.mpr ⟨hg_U', hg_ufan⟩, hg_soc⟩
  have hsoc_card : (socialUFans μ η U).card + V'.card ≤ (socialUFans μ η U'').card := by
    calc (socialUFans μ η U).card + V'.card
        = (socialUFans μ η U ∪ V').card := (Finset.card_union_of_disjoint hdisj_soc_V').symm
      _ = ((socialUFans μ η U ∪ V').image (modifyBatchUFan3 ps)).card :=
          (Finset.card_image_of_injective _ (modifyBatchUFan3_injective ps)).symm
      _ ≤ (socialUFans μ η U'').card := Finset.card_le_card hsub_soc
  -- Step 4: `U.card ≤ U''.card + 3 * V'.card`.
  let kept := U.filter fun f => IsUFan G μ χ' (modifyBatchUFan3 ps f)
  let dmg := U.filter fun f => ¬ IsUFan G μ χ' (modifyBatchUFan3 ps f)
  have hU_split : U.card = kept.card + dmg.card :=
    (Finset.card_filter_add_card_filter_not (s := U)
      (p := fun f => IsUFan G μ χ' (modifyBatchUFan3 ps f))).symm
  have hkept_eq : U'' = kept.image (modifyBatchUFan3 ps) := by
    ext g
    simp only [U'', U', kept, modifyBatch_snd_eq_image, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨f, hfU, rfl⟩, huf⟩; exact ⟨f, ⟨hfU, huf⟩, rfl⟩
    · rintro ⟨f, ⟨hfU, huf⟩, rfl⟩; exact ⟨⟨f, hfU, rfl⟩, huf⟩
  have hkept_card : kept.card = U''.card := by
    rw [hkept_eq, Finset.card_image_of_injective _ (modifyBatchUFan3_injective ps)]
  have hdmg_sub : dmg ⊆ (batchPaths G μ η χ k V').biUnion fun p =>
      (U \ V').filter fun g => flipUFan3AltPath p g ≠ g := by
    intro g hg
    rw [Finset.mem_filter] at hg
    have hg_notV' : g ∉ V' := fun hgV =>
      hg.2 (batch_member_becomes_social hη hμ hi hi' hk hχ hU hV'_nsoc hnd hps hsep' hgV).1
    have hg_mod : modifyBatchUFan3 ps g ≠ g := by
      intro heq
      have hg_U' : modifyBatchUFan3 ps g ∈ U' := by
        rw [show U' = U.image (modifyBatchUFan3 ps) from modifyBatch_snd_eq_image χ U ps]
        exact Finset.mem_image_of_mem _ hg.1
      have hdmg_g : IsDamagedUFan G μ χ' (modifyBatchUFan3 ps g) := hsep'.mem_damaged _ hg_U'
      have hg_uf := hU.mem_ufan g hg.1
      exact hg.2 ⟨hdmg_g, heq.symm ▸ hg_uf.colorCenter_ne_leaf₁,
                  heq.symm ▸ hg_uf.colorLeaf₁_eq_leaf₂⟩
    have hex : ∃ p ∈ ps, flipUFan3AltPath p g ≠ g := by
      by_contra hno
      push Not at hno
      have hfix : ∀ qs : List (AltPathSpec V E), (∀ p ∈ qs, flipUFan3AltPath p g = g) →
          modifyBatchUFan3 qs g = g := by
        intro qs hqs
        induction qs with
        | nil => rfl
        | cons q qs ih =>
          simp only [modifyBatchUFan3, List.foldl_cons]
          rw [hqs q (List.mem_cons_self ..)]
          exact ih fun r hr => hqs r (List.mem_cons_of_mem _ hr)
      exact hg_mod (hfix ps hno)
    obtain ⟨p, hp_ps, hp_mod⟩ := hex
    rw [Finset.mem_biUnion]
    exact ⟨p, hps ▸ List.mem_toFinset.mpr hp_ps,
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hg.1, hg_notV'⟩, hp_mod⟩⟩
  have hdmg_card : dmg.card ≤ 3 * V'.card := by
    calc dmg.card
        ≤ ((batchPaths G μ η χ k V').biUnion fun p =>
            (U \ V').filter fun g => flipUFan3AltPath p g ≠ g).card := Finset.card_le_card hdmg_sub
      _ ≤ ∑ p ∈ batchPaths G μ η χ k V',
            ((U \ V').filter fun g => flipUFan3AltPath p g ≠ g).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ batchPaths G μ η χ k V', 1 :=
          Finset.sum_le_sum fun p hp =>
            card_modified_outside_batch_le_one hη hμ hi hi' hk hχ hU hV'_nsoc hp
      _ = (batchPaths G μ η χ k V').card := by simp
      _ ≤ 3 * V'.card := card_batchPaths_le G μ η χ k V'
  have hcard_shrink : U.card ≤ U''.card + 3 * V'.card := by
    rw [hU_split, hkept_card]; exact Nat.add_le_add_left hdmg_card _
  exact ⟨hχ', huncol', hsep'', hAct'', hsoc_card, hcard_shrink⟩

end VizingDet
