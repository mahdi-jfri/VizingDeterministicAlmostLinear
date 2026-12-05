module

public import VizingDet.Amplify.Batch
public import VizingDet.Coloring.Queries
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Claim 5.6 and finding `k`-bad u-fans (Sections 5.3 & 5.4)

This file formalizes Claim 5.6 and the "Finding `k`-Bad U-Fans" characterization of Section 5.4
(`amplify.tex`, lines 231–264 and 287–296) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa,
S. Solomon and T. Zhang, *Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2):

* **Characterization of `k`-bad u-fans (`isKBad_iff_exists_social_hit`)**: a non-social u-fan
  `f ∈ 𝒰 \ Û` is `k`-bad if and only if some `k`-relevant path `p ∈ 𝒫_k(f)` has an endpoint
  `x ∈ f'.vertices` of some social u-fan `f' ∈ Û` with `c_{f'}(x) ∈ {p.c₁, p.c₂}` (including
  zero-edge paths where both colors are missing at `x`).
* **Finding `k`-bad u-fans (`relevantPartnerBlocks`, `targetBlockAt`, `socialWalkCandidate`,
  `badUFansForSocial`, `findBadUFans`, `findBadUFans_eq_badUFans`)**: Section 5.4's procedure
  that walks, from each vertex `x` of each social u-fan `f' ∈ Û`, the `k`-relevant paths with
  color `c_{f'}(x)` (`2η - 2` paths if `c_{f'}(x) ∈ 𝒞_k`, `2` paths otherwise) and looks up the
  u-fan at the far endpoint via `Find-U-Fan_𝒰` (`findUFan`), proved to return exactly `ℬ_k`.
* **Claim 5.6 (`claim_5_6`)**: `|ℬ_k| ≤ 7 |Û| + 6η |Û_k|`, proved by counting the non-social
  `k`-bad u-fans for which each social u-fan `f' ∈ Û` is responsible (at most `6` for
  `f' ∈ Û \ Û_k` and at most `6η - 6 ≤ 6η` for `f' ∈ Û_k`, accounting for zero-edge paths as well).
-/

@[expose] public section

namespace VizingDet

open Vizing

variable {V E : Type*}

/-! ### Symmetry and reversal of `maxAltPathSpec` -/

theorem maxAltPathSpec_symm [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 μ) (hβ : β ∈ Finset.Icc 1 μ)
    {x : V} (hx : α ∈ G.miss μ χ x ∨ β ∈ G.miss μ χ x) :
    maxAltPathSpec G μ χ α β x = maxAltPathSpec G μ χ β α x := by
  have hsym := EdgeGraph.maxAltPath_symm hχ hα hβ hx
  unfold maxAltPathSpec
  rw [hsym.1, hsym.2, mkAltPathSpec_symm]

theorem maxAltPathSpec_end_eq [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 μ) (hβ : β ∈ Finset.Icc 1 μ)
    {x : V} (hx : α ∈ G.miss μ χ x ∨ β ∈ G.miss μ χ x) :
    maxAltPathSpec G μ χ α β (G.maxAltPathEnd μ χ α β x) = maxAltPathSpec G μ χ α β x := by
  have hP := EdgeGraph.maxAltPath_spec hχ hα hβ hx
  have hrev := EdgeGraph.maxAltPath_eq_of_isMaxAltPathFrom hχ hP.reverse
  unfold maxAltPathSpec
  rw [hrev.1, hrev.2]
  exact mkAltPathSpec_reverse α β x (G.maxAltPathEnd μ χ α β x) (G.maxAltPath μ χ α β x)

/-! ### Characterization of non-social `k`-bad u-fans -/

/-- Every u-fan `f ∈ U` under `TypesInActive μ η U` belongs to `ufansOfBlockPair μ η i i' U`
for its own center and leaf block indices `i, i' ∈ [2η]`. -/
theorem mem_ufansOfBlockPair_self [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η : ℕ} (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    {χ : E → Option ℕ} {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U)
    (hAct : TypesInActive μ η U) {f : UFan3 V E} (hfU : f ∈ U) :
    colorBlockIdx μ η f.colorCenter ∈ Finset.Icc 1 (2 * η) ∧
    colorBlockIdx μ η f.colorLeaf₁ ∈ Finset.Icc 1 (2 * η) ∧
    f ∈ ufansOfBlockPair μ η (colorBlockIdx μ η f.colorCenter) (colorBlockIdx μ η f.colorLeaf₁) U := by
  have hr : 0 < blockSize μ η := blockSize_pos hη hμ
  have hf := hU.mem_ufan f hfU
  have hsub : f.type ⊆ Finset.Icc 1 (activeColors μ η) :=
    hf.type_mem_colorTypes_self_iff.mp (hAct f hfU)
  have hc1_act : f.colorCenter ∈ Finset.Icc 1 (activeColors μ η) :=
    hsub (by simp [UFan3.type])
  have hc2_act : f.colorLeaf₁ ∈ Finset.Icc 1 (activeColors μ η) :=
    hsub (by simp [UFan3.type])
  have hi1 := colorBlockIdx_mem_of_mem_activeColors hr hc1_act
  have hi2 := colorBlockIdx_mem_of_mem_activeColors hr hc2_act
  refine ⟨hi1, hi2, Finset.mem_filter.mpr ⟨hfU, hf.type_mem_colorTypes_iff.mpr (Or.inl ⟨?_, ?_⟩)⟩⟩
  · exact (mem_colorBlock_iff_idx_eq hr (Finset.mem_Icc.mp hi1).1 (Finset.mem_Icc.mp hc1_act).1).mpr rfl
  · exact (mem_colorBlock_iff_idx_eq hr (Finset.mem_Icc.mp hi2).1 (Finset.mem_Icc.mp hc2_act).1).mpr rfl

/-- **Characterization of non-social `k`-bad u-fans** (Section 5.4, "Finding `k`-Bad U-Fans"):
A non-social u-fan `f ∈ 𝒰 \ Û` is `k`-bad if and only if some `k`-relevant path `p ∈ 𝒫_k(f)` has
an endpoint `x ∈ f'.vertices` of some social u-fan `f' ∈ Û` with `c_{f'}(x) ∈ {p.c₁, p.c₂}`. -/
theorem isKBad_iff_exists_social_hit [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η k : ℕ} (hη : 1 ≤ η) (hμ : 2 * η ≤ μ) (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U) (hAct : TypesInActive μ η U)
    {f : UFan3 V E} (hfU : f ∈ U) (hnsoc : ¬ IsSocial μ η f) :
    IsKBad G μ η χ U k f ↔
      ∃ p ∈ computePaths G μ η χ k f,
        ∃ f' ∈ socialUFans μ η U,
          ∃ x ∈ f'.vertices, x ∈ p.ends ∧
            (f'.colorAt x = some p.c₁ ∨ f'.colorAt x = some p.c₂) := by
  obtain ⟨hi1, hi2, hfmem⟩ := mem_ufansOfBlockPair_self hη hμ hU hAct hfU
  constructor
  · intro hbad
    by_contra hno
    push Not at hno
    apply hbad
    refine ⟨hnsoc, fun ps _ hto f' hf' => ?_⟩
    have hf'_ufan := hU.mem_ufan f' (Finset.mem_filter.mp hf').1
    have hfix : ∀ qs : List (AltPathSpec V E),
        (∀ p ∈ qs, p ∈ computePaths G μ η χ k f) → modifyBatchUFan3 qs f' = f' := by
      intro qs hqs
      induction qs with
      | nil => rfl
      | cons p qs ih =>
        simp only [modifyBatchUFan3, List.foldl_cons]
        have hp_mem : p ∈ computePaths G μ η χ k f := hqs p (List.mem_cons_self ..)
        have hstep : flipUFan3AltPath p f' = f' := by
          rcases p with ⟨a, b, e, s⟩
          induction e using Sym2.ind with
          | _ x y =>
            have hno_z : ∀ z : V, z ∈ s(x, y) → f'.colorAt z ≠ some a ∧ f'.colorAt z ≠ some b := by
              intro z hz
              by_cases hzv : z ∈ f'.vertices
              · exact hno _ hp_mem f' hf' z hzv hz
              · rw [UFan3.colorAt_eq_none_of_not_mem hzv]; simp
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
        rw [hstep]
        exact ih fun q hq => hqs q (List.mem_cons_of_mem _ hq)
    rw [hfix ps fun p hp => hto ▸ List.mem_toFinset.mpr hp]
  · rintro ⟨p, hp, f', hf', x, _, hx_end, hcol⟩ hgood
    rcases hcol with hc₁ | hc₂
    · exact (kGood_no_social_hit hη hμ hi1 hi2 hk hχ hU hfmem hgood hp hf' hc₁ hx_end).1 rfl
    · exact (kGood_no_social_hit hη hμ hi1 hi2 hk hχ hU hfmem hgood hp hf' hc₂ hx_end).2 rfl

/-! ### Finding `k`-bad u-fans (Section 5.4, "Finding `k`-Bad U-Fans") -/

/-- The partner color-block indices for `k`-relevant alternating paths containing a color in
block `m`: if `m ∈ {2k - 1, 2k}`, all `2η - 2` blocks in `[2η] \ {2k - 1, 2k}`; otherwise the
`2` blocks `{2k - 1, 2k}`. -/
def relevantPartnerBlocks (η k m : ℕ) : Finset ℕ :=
  if m = 2 * k - 1 ∨ m = 2 * k then
    (Finset.Icc 1 (2 * η)).filter fun p => p ≠ 2 * k - 1 ∧ p ≠ 2 * k
  else
    {2 * k - 1, 2 * k}

/-- The target block in `{2k - 1, 2k}` assigned by repaired Algorithm 2 to vertex `y` of u-fan `f`. -/
def targetBlockAt [DecidableEq V] (μ η k : ℕ) (f : UFan3 V E) (y : V) : ℕ :=
  let ℓ := targetBlocks k (colorBlockIdx μ η f.colorCenter) (colorBlockIdx μ η f.colorLeaf₁)
  if y = f.center then ℓ.1 else ℓ.2

/-- Single walk-and-lookup step of Section 5.4 ("Finding `k`-Bad U-Fans"): starting from vertex `x`
with color `c = C_m(j)` and partner block `p`, walk the maximal `{c, C_p(j)}`-alternating path to
its other endpoint `y`, look up `Find-U-Fan_U(y, c_out)` (where `c_out` is the color of the pair
outside `𝒞_k`), and return `{f}` if `f` is non-social and assigns the matching target block at `y`
(so `Modify-Types({f}, k)` flips this path), or `∅` otherwise. -/
noncomputable def socialWalkCandidate [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ η : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (k : ℕ)
    (x : V) (c p : ℕ) : Finset (UFan3 V E) :=
  let m := colorBlockIdx μ η c
  let j := colorBlockOffset μ η c
  let c' := blockColor μ η p j
  let y := G.maxAltPathEnd μ χ c c' x
  let c_out := if m = 2 * k - 1 ∨ m = 2 * k then c' else c
  let ℓ_in := if m = 2 * k - 1 ∨ m = 2 * k then m else p
  match findUFan U y c_out with
  | none => ∅
  | some f => if ¬ IsSocial μ η f ∧ targetBlockAt μ η k f y = ℓ_in then {f} else ∅

/-- The non-social `k`-bad u-fans for which a given social u-fan `f'` is responsible. -/
noncomputable def badUFansForSocial [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ η : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (k : ℕ)
    (f' : UFan3 V E) : Finset (UFan3 V E) :=
  f'.vertices.biUnion fun x =>
    match f'.colorAt x with
    | none => ∅
    | some c =>
      (relevantPartnerBlocks η k (colorBlockIdx μ η c)).biUnion fun p =>
        socialWalkCandidate G μ η χ U k x c p

/-- **Section 5.4 ("Finding `k`-Bad U-Fans")**: computes `ℬ_k` as `Û` together with all non-social
u-fans discovered by walking the `k`-relevant paths from every vertex of every social u-fan and
looking up the u-fan at the far endpoint. -/
noncomputable def findBadUFans [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ η : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (k : ℕ) :
    Finset (UFan3 V E) :=
  socialUFans μ η U ∪ (socialUFans μ η U).biUnion (badUFansForSocial G μ η χ U k)

theorem card_relevantPartnerBlocks_of_mem {η k m : ℕ} (hk : k ∈ Finset.Icc 1 η)
    (hm : m = 2 * k - 1 ∨ m = 2 * k) :
    (relevantPartnerBlocks η k m).card = 2 * η - 2 := by
  have hk_b := Finset.mem_Icc.mp hk
  unfold relevantPartnerBlocks
  simp only [hm, ↓reduceIte]
  have hsub : ({2 * k - 1, 2 * k} : Finset ℕ) ⊆ Finset.Icc 1 (2 * η) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    rcases hx with rfl | rfl <;> omega
  have heq : (Finset.Icc 1 (2 * η)).filter (fun p => p ≠ 2 * k - 1 ∧ p ≠ 2 * k) =
      Finset.Icc 1 (2 * η) \ {2 * k - 1, 2 * k} := by
    ext p; simp [Finset.mem_sdiff, not_or]
  rw [heq, Finset.card_sdiff_of_subset hsub, Nat.card_Icc, Finset.card_pair (by omega)]
  omega

theorem card_relevantPartnerBlocks_of_not_mem {η k m : ℕ} (hk : k ∈ Finset.Icc 1 η)
    (hm : m ≠ 2 * k - 1 ∧ m ≠ 2 * k) :
    (relevantPartnerBlocks η k m).card = 2 := by
  have hk_b := Finset.mem_Icc.mp hk
  unfold relevantPartnerBlocks
  rw [ite_eq_right_iff.mpr fun h => False.elim (h.elim hm.1 hm.2)]
  exact Finset.card_pair (by omega)

theorem mem_relevantPartnerBlocks_Icc {η k m p : ℕ} (hk : k ∈ Finset.Icc 1 η)
    (hp : p ∈ relevantPartnerBlocks η k m) : p ∈ Finset.Icc 1 (2 * η) := by
  have hk_b := Finset.mem_Icc.mp hk
  unfold relevantPartnerBlocks at hp
  split_ifs at hp
  · exact (Finset.mem_filter.mp hp).1
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_Icc]
    rcases hp with rfl | rfl <;> omega

theorem card_socialWalkCandidate_le_one [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ η : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (k : ℕ)
    (x : V) (c p : ℕ) : (socialWalkCandidate G μ η χ U k x c p).card ≤ 1 := by
  unfold socialWalkCandidate
  dsimp only
  cases findUFan U (G.maxAltPathEnd μ χ c (blockColor μ η p (colorBlockOffset μ η c)) x)
      (if colorBlockIdx μ η c = 2 * k - 1 ∨ colorBlockIdx μ η c = 2 * k then
        blockColor μ η p (colorBlockOffset μ η c)
      else c) with
  | none => simp
  | some f =>
    by_cases h : ¬ IsSocial μ η f ∧
        targetBlockAt μ η k f (G.maxAltPathEnd μ χ c (blockColor μ η p (colorBlockOffset μ η c)) x) =
          if colorBlockIdx μ η c = 2 * k - 1 ∨ colorBlockIdx μ η c = 2 * k then
            colorBlockIdx μ η c
          else p <;>
    simp [h]

/-- **Correctness of Section 5.4's "Finding `k`-Bad U-Fans"**: `findBadUFans G μ η χ U k` computes
the exact set `ℬ_k = badUFans G μ η χ U k`. -/
theorem findBadUFans_eq_badUFans [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η k : ℕ} (hη : 1 ≤ η) (hμ : 2 * η ≤ μ) (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U) (hAct : TypesInActive μ η U) :
    findBadUFans G μ η χ U k = badUFans G μ η χ U k := by
  have hr : 0 < blockSize μ η := blockSize_pos hη hμ
  have hk_b := Finset.mem_Icc.mp hk
  ext f
  constructor
  · -- `f ∈ findBadUFans → f ∈ badUFans`
    intro hf
    unfold findBadUFans at hf
    rw [Finset.mem_union, Finset.mem_biUnion] at hf
    rcases hf with hsoc | ⟨f', hf', hcand⟩
    · exact socialUFans_subset_badUFans G μ η χ U k hsoc
    · unfold badUFansForSocial at hcand
      rw [Finset.mem_biUnion] at hcand
      obtain ⟨x, hx_v, hcand⟩ := hcand
      rcases Option.eq_none_or_eq_some (f'.colorAt x) with hnone | ⟨c, hfc⟩
      · rw [hnone] at hcand; simp at hcand
      · rw [hfc, Finset.mem_biUnion] at hcand
        obtain ⟨p, hp_part, hf_in⟩ := hcand
        unfold socialWalkCandidate at hf_in
        dsimp only at hf_in
        set m := colorBlockIdx μ η c
        set j := colorBlockOffset μ η c
        set c' := blockColor μ η p j
        set y := G.maxAltPathEnd μ χ c c' x
        set c_out := if m = 2 * k - 1 ∨ m = 2 * k then c' else c
        set ℓ_in := if m = 2 * k - 1 ∨ m = 2 * k then m else p
        rcases Option.eq_none_or_eq_some (findUFan U y c_out) with hfn | ⟨f₀, hfs⟩
        · rw [hfn] at hf_in; simp at hf_in
        · rw [hfs] at hf_in
          dsimp only at hf_in
          split_ifs at hf_in with hcond
          · rw [Finset.mem_singleton] at hf_in
            rcases hf_in.symm with rfl
            obtain ⟨hf₀U, hf₀y⟩ := (findUFan_spec U y c_out).1 f₀ hfs
            rw [mem_badUFans]
            refine ⟨hf₀U, (isKBad_iff_exists_social_hit hη hμ hk hχ hU hAct hf₀U hcond.1).mpr ?_⟩
            have hf'_U := (Finset.mem_filter.mp hf').1
            have hf'_uf := hU.mem_ufan f' hf'_U
            have hf₀_uf := hU.mem_ufan f₀ hf₀U
            have hc_act : c ∈ Finset.Icc 1 (activeColors μ η) := by
              have hsub := hf'_uf.type_mem_colorTypes_self_iff.mp (hAct f' hf'_U)
              apply hsub
              rw [UFan3.type_eq_biUnion_colorAt hf'_uf.center_ne_leaf₁ hf'_uf.center_ne_leaf₂
                  hf'_uf.leaf₁_ne_leaf₂, Finset.mem_biUnion]
              exact ⟨x, hx_v, Option.mem_toFinset.mpr hfc⟩
            have hc_Icc : c ∈ Finset.Icc 1 μ :=
              Finset.Icc_subset_Icc_right (activeColors_le μ η) hc_act
            have hp_Icc : p ∈ Finset.Icc 1 (2 * η) := mem_relevantPartnerBlocks_Icc hk hp_part
            have hj_Icc : j ∈ Finset.Icc 1 (blockSize μ η) := colorBlockOffset_mem hr
            have hc'_Icc : c' ∈ Finset.Icc 1 μ := blockColor_mem_Icc_mu hp_Icc hj_Icc
            have hc_miss : c ∈ G.miss μ χ x := hf'_uf.toIsDamagedUFan.colorAt_mem_miss hfc
            have hcout_miss : c_out ∈ G.miss μ χ y := hf₀_uf.toIsDamagedUFan.colorAt_mem_miss hf₀y
            have hc_eq_mj : blockColor μ η m j = c :=
              blockColor_idx_offset (Finset.mem_Icc.mp hc_act).1
            -- Check `m_out := colorBlockIdx μ η c_out` is outside `{2k - 1, 2k}` and `ℓ_in ∈ {2k - 1, 2k}`.
            have hm_out : colorBlockIdx μ η c_out ≠ 2 * k - 1 ∧
                colorBlockIdx μ η c_out ≠ 2 * k ∧
                colorBlockOffset μ η c_out = j ∧
                (ℓ_in = 2 * k - 1 ∨ ℓ_in = 2 * k) := by
              unfold relevantPartnerBlocks at hp_part
              dsimp only [c_out, ℓ_in]
              by_cases hm : m = 2 * k - 1 ∨ m = 2 * k
              · simp only [hm, ↓reduceIte] at hp_part ⊢
                have hp_f := (Finset.mem_filter.mp hp_part).2
                have hp_pos : 1 ≤ p := (Finset.mem_Icc.mp hp_Icc).1
                exact ⟨by rw [colorBlockIdx_blockColor hp_pos hj_Icc]; exact hp_f.1,
                       by rw [colorBlockIdx_blockColor hp_pos hj_Icc]; exact hp_f.2,
                       colorBlockOffset_blockColor hj_Icc, trivial⟩
              · simp only [hm, ↓reduceIte] at hp_part ⊢
                rw [Finset.mem_insert, Finset.mem_singleton] at hp_part
                have hno := not_or.mp hm
                exact ⟨hno.1, hno.2, rfl, hp_part⟩
            -- Relate `maxAltPathSpec (blockColor μ η ℓ_in j) c_out y` to `maxAltPathSpec c c' x`.
            have hpair_eq : maxAltPathSpec G μ χ (blockColor μ η ℓ_in j) c_out y =
                maxAltPathSpec G μ χ c c' x := by
              have hP_rev := maxAltPathSpec_end_eq hχ hc_Icc hc'_Icc (Or.inl hc_miss)
              dsimp only [ℓ_in, c_out] at hcout_miss ⊢
              by_cases hm : m = 2 * k - 1 ∨ m = 2 * k
              · simp only [hm, ↓reduceIte] at hcout_miss ⊢
                rw [hc_eq_mj]; exact hP_rev
              · simp only [hm, ↓reduceIte] at hcout_miss ⊢
                rw [maxAltPathSpec_symm hχ hc'_Icc hc_Icc (Or.inr hcout_miss)]
                exact hP_rev
            -- Show `maxAltPathSpec G μ χ c c' x ∈ computePaths G μ η χ k f₀`.
            have hmem_comp : maxAltPathSpec G μ χ c c' x ∈ computePaths G μ η χ k f₀ := by
              rw [← hpair_eq]
              have hy_v : y ∈ f₀.vertices := UFan3.mem_vertices_of_colorAt_eq_some hf₀y
              simp only [UFan3.vertices, Finset.mem_insert, Finset.mem_singleton] at hy_v
              unfold computePaths
              dsimp only
              have hne_ℓ : ℓ_in ≠ colorBlockIdx μ η c_out := by
                rcases hm_out.2.2.2 with h | h <;> rw [h]
                · exact hm_out.1.symm
                · exact hm_out.2.1.symm
              rcases hy_v with hyc | hyl1 | hyl2
              · have hc_eq : f₀.colorCenter = c_out := by
                  rw [hyc, UFan3.colorAt_center] at hf₀y; exact Option.some.inj hf₀y
                have htb : (targetBlocks k (colorBlockIdx μ η f₀.colorCenter)
                    (colorBlockIdx μ η f₀.colorLeaf₁)).1 = ℓ_in := by
                  have := hcond.2; unfold targetBlockAt at this; simpa [hyc] using this
                rw [Finset.mem_union]; left
                rw [htb, hc_eq, hm_out.2.2.1, ite_eq_right_iff.mpr fun h => absurd h hne_ℓ, hyc]
                exact Finset.mem_singleton_self _
              · have hne_yc : y ≠ f₀.center := by rw [hyl1]; exact hf₀_uf.center_ne_leaf₁.symm
                have hc_eq : f₀.colorLeaf₁ = c_out := by
                  rw [hyl1, UFan3.colorAt_leaf₁ hf₀_uf.center_ne_leaf₁] at hf₀y
                  exact Option.some.inj hf₀y
                have htb : (targetBlocks k (colorBlockIdx μ η f₀.colorCenter)
                    (colorBlockIdx μ η f₀.colorLeaf₁)).2 = ℓ_in := by
                  have := hcond.2; unfold targetBlockAt at this; simpa [hne_yc] using this
                rw [Finset.mem_union]; right
                rw [htb, hc_eq, hm_out.2.2.1, ite_eq_right_iff.mpr fun h => absurd h hne_ℓ, hyl1]
                exact Finset.mem_insert_self _ _
              · have hne_yc : y ≠ f₀.center := by rw [hyl2]; exact hf₀_uf.center_ne_leaf₂.symm
                have hc_eq2 : f₀.colorLeaf₂ = c_out := by
                  rw [hyl2, UFan3.colorAt_leaf₂ hf₀_uf.center_ne_leaf₂ hf₀_uf.leaf₁_ne_leaf₂]
                    at hf₀y
                  exact Option.some.inj hf₀y
                have hc_eq1 : f₀.colorLeaf₁ = c_out := hf₀_uf.colorLeaf₁_eq_leaf₂.trans hc_eq2
                have htb : (targetBlocks k (colorBlockIdx μ η f₀.colorCenter)
                    (colorBlockIdx μ η f₀.colorLeaf₁)).2 = ℓ_in := by
                  have := hcond.2; unfold targetBlockAt at this; simpa [hne_yc] using this
                rw [Finset.mem_union]; right
                rw [htb, hc_eq1, hc_eq2, hm_out.2.2.1,
                    ite_eq_right_iff.mpr fun h => absurd h hne_ℓ, hyl2]
                exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            refine ⟨maxAltPathSpec G μ χ c c' x, hmem_comp, f', hf', x, hx_v,
              Sym2.mem_mk_left _ _, ?_⟩
            dsimp only [maxAltPathSpec, mkAltPathSpec]
            by_cases hle : c ≤ c'
            · left; rw [min_eq_left hle]; exact hfc
            · right; rw [max_eq_left (le_of_not_ge hle)]; exact hfc
          · simp at hf_in
  · -- `f ∈ badUFans → f ∈ findBadUFans`
    intro hf
    rw [mem_badUFans] at hf
    obtain ⟨hfU, hbad⟩ := hf
    unfold findBadUFans
    rw [Finset.mem_union, Finset.mem_biUnion]
    by_cases hsoc : IsSocial μ η f
    · exact Or.inl (Finset.mem_filter.mpr ⟨hfU, hsoc⟩)
    · right
      obtain ⟨p, hp_comp, f', hf', x, hx_v, hx_end, hcol⟩ :=
        (isKBad_iff_exists_social_hit hη hμ hk hχ hU hAct hfU hsoc).mp hbad
      obtain ⟨hi1, hi2, hfmem⟩ := mem_ufansOfBlockPair_self hη hμ hU hAct hfU
      set i₁ := colorBlockIdx μ η f.colorCenter
      set i₂ := colorBlockIdx μ η f.colorLeaf₁
      have hf_uf := hU.mem_ufan f hfU
      have hf'_U := (Finset.mem_filter.mp hf').1
      have hf'_uf := hU.mem_ufan f' hf'_U
      obtain ⟨a, j, z₀, ha, ha1, ha2, hj, hz₀_v, hz₀_c, hℓ, hℓ_ne_a, hp_eq, hspec, hpc₁, hpc₂, _⟩ :=
        mem_computePaths_spec hη hμ hi1 hi2 hk hχ hf_uf hfmem hsoc hp_comp
      have ha_Icc : a ∈ Finset.Icc 1 (2 * η) := by rcases ha with rfl | rfl <;> assumption
      have hℓ_Icc : targetBlockOfPair k i₁ i₂ a ∈ Finset.Icc 1 (2 * η) :=
        Finset.mem_Icc.mpr (by rcases hℓ with h | h <;> omega)
      have ha_pos : 1 ≤ a := (Finset.mem_Icc.mp ha_Icc).1
      have hℓ_pos : 1 ≤ targetBlockOfPair k i₁ i₂ a := (Finset.mem_Icc.mp hℓ_Icc).1
      set ℓ := targetBlockOfPair k i₁ i₂ a
      set c_in := blockColor μ η ℓ j
      set c_out := blockColor μ η a j
      have hcin_Icc : c_in ∈ Finset.Icc 1 μ := blockColor_mem_Icc_mu hℓ_Icc hj
      have hcout_Icc : c_out ∈ Finset.Icc 1 μ := blockColor_mem_Icc_mu ha_Icc hj
      have hcout_miss : c_out ∈ G.miss μ χ z₀ := hf_uf.toIsDamagedUFan.colorAt_mem_miss hz₀_c
      -- `targetBlockAt μ η k f z₀ = ℓ`
      have htb_z₀ : targetBlockAt μ η k f z₀ = ℓ := by
        have hcond := blockPair_nonSocial_cond hi1 hi2 hk hfmem hsoc
        have hpair_tb : ∀ a₁ a₂ : ℕ, a₁ ≠ a₂ →
            (targetBlocks k a₁ a₂).1 = targetBlockOfPair k a₁ a₂ a₁ ∧
            (targetBlocks k a₁ a₂).2 = targetBlockOfPair k a₁ a₂ a₂ := by
          intro a₁ a₂ hne
          unfold targetBlocks targetBlockOfPair
          by_cases hle : a₁ ≤ a₂
          · simp [hle, hne.symm]
          · simp [hle, min_eq_right (le_of_not_ge hle), hne]
        have hpt := hpair_tb i₁ i₂ hcond.1
        unfold targetBlockAt
        by_cases hzc : z₀ = f.center
        · have ha_eq : a = i₁ := by
            rw [hzc, UFan3.colorAt_center] at hz₀_c
            have := congrArg (colorBlockIdx μ η) (Option.some.inj hz₀_c)
            rw [colorBlockIdx_blockColor ha_pos hj] at this
            exact this.symm
          simp only [hzc, ↓reduceIte]
          exact hpt.1.trans (congrArg (targetBlockOfPair k i₁ i₂) ha_eq.symm)
        · have ha_eq : a = i₂ := by
            simp only [UFan3.vertices, Finset.mem_insert, Finset.mem_singleton] at hz₀_v
            rcases hz₀_v with rfl | rfl | rfl
            · exact absurd rfl hzc
            · rw [UFan3.colorAt_leaf₁ hf_uf.center_ne_leaf₁] at hz₀_c
              have := congrArg (colorBlockIdx μ η) (Option.some.inj hz₀_c)
              rw [colorBlockIdx_blockColor ha_pos hj] at this; exact this.symm
            · rw [UFan3.colorAt_leaf₂ hf_uf.center_ne_leaf₂ hf_uf.leaf₁_ne_leaf₂] at hz₀_c
              have := congrArg (colorBlockIdx μ η) (Option.some.inj hz₀_c)
              rw [colorBlockIdx_blockColor ha_pos hj, ← hf_uf.colorLeaf₁_eq_leaf₂] at this
              exact this.symm
          simp only [hzc, ↓reduceIte]
          exact hpt.2.trans (congrArg (targetBlockOfPair k i₁ i₂) ha_eq.symm)
      -- Unpack `f'.colorAt x = some c` with `c = c_in ∨ c = c_out`.
      have hP_dir := EdgeGraph.maxAltPath_spec hχ hcin_Icc hcout_Icc (Or.inr hcout_miss)
      have hx_ends : x = z₀ ∨ x = G.maxAltPathEnd μ χ c_in c_out z₀ := by
        rw [hp_eq] at hx_end
        exact Sym2.mem_iff.mp hx_end
      have hcol_io : f'.colorAt x = some c_in ∨ f'.colorAt x = some c_out := by
        rw [hpc₁, hpc₂] at hcol
        rcases min_choice c_in c_out with hm | hm <;>
        rcases max_choice c_in c_out with hM | hM <;>
        rw [hm, hM] at hcol <;>
        rcases hcol with h | h <;> first | exact Or.inl h | exact Or.inr h
      refine ⟨f', hf', ?_⟩
      unfold badUFansForSocial
      rw [Finset.mem_biUnion]
      refine ⟨x, hx_v, ?_⟩
      rcases hcol_io with hfx_in | hfx_out
      · -- Case 1: `f'.colorAt x = some c_in` (so `c_in ∈ 𝒞_k`, partner block `p = a`).
        rw [hfx_in, Finset.mem_biUnion]
        have hm_eq : colorBlockIdx μ η c_in = ℓ := colorBlockIdx_blockColor hℓ_pos hj
        have hj_eq : colorBlockOffset μ η c_in = j := colorBlockOffset_blockColor hj
        have ha_part : a ∈ relevantPartnerBlocks η k (colorBlockIdx μ η c_in) := by
          unfold relevantPartnerBlocks
          rw [hm_eq]; simp only [hℓ, ↓reduceIte, Finset.mem_filter]
          exact ⟨ha_Icc, ha1, ha2⟩
        refine ⟨a, ha_part, ?_⟩
        unfold socialWalkCandidate
        dsimp only
        rw [hm_eq, hj_eq]
        simp only [hℓ, ↓reduceIte]
        have hy_eq : G.maxAltPathEnd μ χ c_in c_out x = z₀ := by
          rcases hx_ends with hxz | hxz
          · rw [hxz]
            by_cases hnil : G.maxAltPath μ χ c_in c_out z₀ = []
            · exact ((hnil ▸ hP_dir.1.1).eq_of_nil).symm
            · exact absurd hcout_miss
                (hP_dir.first_altColors_of_miss
                  (hf'_uf.toIsDamagedUFan.colorAt_mem_miss (hxz ▸ hfx_in)) hnil).2
          · rw [hxz]
            exact (EdgeGraph.maxAltPath_eq_of_isMaxAltPathFrom hχ hP_dir.reverse).2
        rw [show blockColor μ η a j = c_out from rfl, hy_eq,
            (findUFan_spec U z₀ c_out).eq_some_of_mem hU.toIsSeparable hfU hz₀_c]
        simp only [hsoc, not_false_eq_true, htb_z₀, and_self, ↓reduceIte, Finset.mem_singleton]
      · -- Case 2: `f'.colorAt x = some c_out` (so `c_out ∉ 𝒞_k`, partner block `p = ℓ`).
        rw [hfx_out, Finset.mem_biUnion]
        have hm_eq : colorBlockIdx μ η c_out = a := colorBlockIdx_blockColor ha_pos hj
        have hj_eq : colorBlockOffset μ η c_out = j := colorBlockOffset_blockColor hj
        have ha_notk : ¬ (a = 2 * k - 1 ∨ a = 2 * k) := not_or.mpr ⟨ha1, ha2⟩
        have hℓ_part : ℓ ∈ relevantPartnerBlocks η k (colorBlockIdx μ η c_out) := by
          unfold relevantPartnerBlocks
          rw [hm_eq, ite_eq_right_iff.mpr fun h => absurd h ha_notk]
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact hℓ
        refine ⟨ℓ, hℓ_part, ?_⟩
        unfold socialWalkCandidate
        dsimp only
        rw [hm_eq, hj_eq, ite_eq_right_iff.mpr fun h => absurd h ha_notk,
            ite_eq_right_iff.mpr fun h => absurd h ha_notk]
        have hx_ne : x ≠ z₀ := by
          intro hxz; subst hxz
          have heq := hU.color_inj x f' hf'_U f hfU c_out hfx_out hz₀_c
          exact hsoc (heq ▸ (Finset.mem_filter.mp hf').2)
        have hx_end' : x = G.maxAltPathEnd μ χ c_in c_out z₀ := hx_ends.resolve_left hx_ne
        have hy_eq : G.maxAltPathEnd μ χ c_out c_in x = z₀ := by
          rw [hx_end']
          exact (EdgeGraph.maxAltPath_eq_of_isMaxAltPathFrom hχ hP_dir.reverse.symm).2
        rw [show blockColor μ η ℓ j = c_in from rfl, hy_eq,
            (findUFan_spec U z₀ c_out).eq_some_of_mem hU.toIsSeparable hfU hz₀_c]
        simp only [hsoc, not_false_eq_true, htb_z₀, and_self, ↓reduceIte, Finset.mem_singleton]

/-! ### Claim 5.6 (`|ℬ_k| ≤ 7 |Û| + 6η |Û_k|`) -/

/-- For a social u-fan `f' ∈ Û \ Û_k`, `f'` is responsible for at most `6` non-social `k`-bad
u-fans (Section 5.3, proof of Claim 5.6, `amplify.tex:238-241`). -/
private theorem card_badUFansForSocial_not_mem_k [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η k : ℕ} (hη : 1 ≤ η) (hμ : 2 * η ≤ μ) (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U)
    {f' : UFan3 V E} (hf' : f' ∈ socialUFans μ η U \ socialUFansAt μ η k U) :
    (badUFansForSocial G μ η χ U k f').card ≤ 6 := by
  have hr : 0 < blockSize μ η := blockSize_pos hη hμ
  have hk_b := Finset.mem_Icc.mp hk
  have hf'_soc := (Finset.mem_sdiff.mp hf').1
  have hf'_notk := (Finset.mem_sdiff.mp hf').2
  have hf'_U := (Finset.mem_filter.mp hf'_soc).1
  have hf'_uf := hU.mem_ufan f' hf'_U
  obtain ⟨k', _, ht'⟩ := (isSocial_iff_exists_colorPairBlock hf'_uf).mp (Finset.mem_filter.mp hf'_soc).2
  have hk'_ne : k' ≠ k := by
    intro heq; subst heq
    exact hf'_notk ((mem_socialUFansAt_iff_colorPairBlock hU).mpr ⟨hf'_U, ht'⟩)
  have hsub' : f'.type ⊆ colorPairBlock μ η k' := hf'_uf.type_mem_colorTypes_self_iff.mp ht'
  have hcard_v : f'.vertices.card ≤ 3 := by
    unfold UFan3.vertices
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
  calc (badUFansForSocial G μ η χ U k f').card
      ≤ ∑ x ∈ f'.vertices,
          (match f'.colorAt x with
           | none => ∅
           | some c =>
             (relevantPartnerBlocks η k (colorBlockIdx μ η c)).biUnion fun p =>
               socialWalkCandidate G μ η χ U k x c p).card := by
        unfold badUFansForSocial; exact Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ f'.vertices, 2 := by
        refine Finset.sum_le_sum fun x hx => ?_
        rcases Option.eq_none_or_eq_some (f'.colorAt x) with hnone | ⟨c, hfc⟩
        · rw [hnone]; simp
        · rw [hfc]
          have hc_type : c ∈ f'.type := by
            rw [UFan3.type_eq_biUnion_colorAt hf'_uf.center_ne_leaf₁ hf'_uf.center_ne_leaf₂
                hf'_uf.leaf₁_ne_leaf₂, Finset.mem_biUnion]
            exact ⟨x, hx, Option.mem_toFinset.mpr hfc⟩
          have hc_pos : 1 ≤ c :=
            (Finset.mem_Icc.mp (hf'_uf.toIsDamagedUFan.colorAt_mem_Icc hfc)).1
          have hc_notk : c ∉ colorPairBlock μ η k := fun hmem =>
            Finset.disjoint_left.mp (colorPairBlock_disjoint hk'_ne) (hsub' hc_type) hmem
          have hm_notk : colorBlockIdx μ η c ≠ 2 * k - 1 ∧ colorBlockIdx μ η c ≠ 2 * k :=
            not_or.mp fun h => hc_notk ((mem_colorPairBlock_iff hr hk_b.1 hc_pos).mpr h)
          calc ((relevantPartnerBlocks η k (colorBlockIdx μ η c)).biUnion fun p =>
                  socialWalkCandidate G μ η χ U k x c p).card
              ≤ ∑ p ∈ relevantPartnerBlocks η k (colorBlockIdx μ η c),
                  (socialWalkCandidate G μ η χ U k x c p).card := Finset.card_biUnion_le
            _ ≤ ∑ _p ∈ relevantPartnerBlocks η k (colorBlockIdx μ η c), 1 :=
                Finset.sum_le_sum fun p _ => card_socialWalkCandidate_le_one G μ η χ U k x c p
            _ = (relevantPartnerBlocks η k (colorBlockIdx μ η c)).card := by simp
            _ = 2 := card_relevantPartnerBlocks_of_not_mem hk hm_notk
    _ = 2 * f'.vertices.card := by simp [Nat.mul_comm]
    _ ≤ 2 * 3 := Nat.mul_le_mul_left 2 hcard_v
    _ = 6 := rfl

/-- For a social u-fan `f' ∈ Û_k`, `f'` is responsible for at most `6η` (in fact `6η - 6`)
non-social `k`-bad u-fans (Section 5.3, proof of Claim 5.6, `amplify.tex:250-254`). -/
private theorem card_badUFansForSocial_mem_k [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η k : ℕ} (hη : 1 ≤ η) (hμ : 2 * η ≤ μ) (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U)
    {f' : UFan3 V E} (hf' : f' ∈ socialUFansAt μ η k U) :
    (badUFansForSocial G μ η χ U k f').card ≤ 6 * η := by
  have hr : 0 < blockSize μ η := blockSize_pos hη hμ
  have hk_b := Finset.mem_Icc.mp hk
  obtain ⟨hf'_U, ht'⟩ := (mem_socialUFansAt_iff_colorPairBlock hU).mp hf'
  have hf'_uf := hU.mem_ufan f' hf'_U
  have hsub' : f'.type ⊆ colorPairBlock μ η k := hf'_uf.type_mem_colorTypes_self_iff.mp ht'
  have hcard_v : f'.vertices.card ≤ 3 := by
    unfold UFan3.vertices
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
  calc (badUFansForSocial G μ η χ U k f').card
      ≤ ∑ x ∈ f'.vertices,
          (match f'.colorAt x with
           | none => ∅
           | some c =>
             (relevantPartnerBlocks η k (colorBlockIdx μ η c)).biUnion fun p =>
               socialWalkCandidate G μ η χ U k x c p).card := by
        unfold badUFansForSocial; exact Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ f'.vertices, 2 * η := by
        refine Finset.sum_le_sum fun x hx => ?_
        rcases Option.eq_none_or_eq_some (f'.colorAt x) with hnone | ⟨c, hfc⟩
        · rw [hnone]; simp
        · rw [hfc]
          have hc_type : c ∈ f'.type := by
            rw [UFan3.type_eq_biUnion_colorAt hf'_uf.center_ne_leaf₁ hf'_uf.center_ne_leaf₂
                hf'_uf.leaf₁_ne_leaf₂, Finset.mem_biUnion]
            exact ⟨x, hx, Option.mem_toFinset.mpr hfc⟩
          have hc_pos : 1 ≤ c :=
            (Finset.mem_Icc.mp (hf'_uf.toIsDamagedUFan.colorAt_mem_Icc hfc)).1
          have hm_k : colorBlockIdx μ η c = 2 * k - 1 ∨ colorBlockIdx μ η c = 2 * k :=
            (mem_colorPairBlock_iff hr hk_b.1 hc_pos).mp (hsub' hc_type)
          calc ((relevantPartnerBlocks η k (colorBlockIdx μ η c)).biUnion fun p =>
                  socialWalkCandidate G μ η χ U k x c p).card
              ≤ ∑ p ∈ relevantPartnerBlocks η k (colorBlockIdx μ η c),
                  (socialWalkCandidate G μ η χ U k x c p).card := Finset.card_biUnion_le
            _ ≤ ∑ _p ∈ relevantPartnerBlocks η k (colorBlockIdx μ η c), 1 :=
                Finset.sum_le_sum fun p _ => card_socialWalkCandidate_le_one G μ η χ U k x c p
            _ = (relevantPartnerBlocks η k (colorBlockIdx μ η c)).card := by simp
            _ = 2 * η - 2 := card_relevantPartnerBlocks_of_mem hk hm_k
            _ ≤ 2 * η := Nat.sub_le _ _
    _ = 2 * η * f'.vertices.card := by simp [Nat.mul_comm]
    _ ≤ 2 * η * 3 := Nat.mul_le_mul_left (2 * η) hcard_v
    _ = 6 * η := by omega

/-- **Claim 5.6** (Section 5.3, `claim:bad count`):
For each `k ∈ [η]`, `|ℬ_k| ≤ 7 |Û| + 6η |Û_k|`. -/
theorem claim_5_6 [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η k : ℕ} (hη : 1 ≤ η) (hμ : 2 * η ≤ μ) (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U) (hAct : TypesInActive μ η U) :
    (badUFans G μ η χ U k).card ≤
      7 * (socialUFans μ η U).card + 6 * η * (socialUFansAt μ η k U).card := by
  rw [← findBadUFans_eq_badUFans hη hμ hk hχ hU hAct]
  unfold findBadUFans
  have hsub_k : socialUFansAt μ η k U ⊆ socialUFans μ η U := socialUFansAt_subset_social hk U
  have hsplit : socialUFans μ η U =
      (socialUFans μ η U \ socialUFansAt μ η k U) ∪ socialUFansAt μ η k U :=
    (Finset.sdiff_union_of_subset hsub_k).symm
  have hdisj : Disjoint (socialUFans μ η U \ socialUFansAt μ η k U) (socialUFansAt μ η k U) :=
    Finset.sdiff_disjoint
  have hbi_le :
      ((socialUFans μ η U).biUnion (badUFansForSocial G μ η χ U k)).card ≤
        6 * (socialUFans μ η U \ socialUFansAt μ η k U).card +
        6 * η * (socialUFansAt μ η k U).card := by
    calc ((socialUFans μ η U).biUnion (badUFansForSocial G μ η χ U k)).card
        ≤ ∑ f' ∈ socialUFans μ η U, (badUFansForSocial G μ η χ U k f').card :=
            Finset.card_biUnion_le
      _ = ∑ f' ∈ socialUFans μ η U \ socialUFansAt μ η k U,
              (badUFansForSocial G μ η χ U k f').card +
          ∑ f' ∈ socialUFansAt μ η k U,
              (badUFansForSocial G μ η χ U k f').card := by
            conv_lhs => rw [hsplit]
            exact Finset.sum_union hdisj
      _ ≤ ∑ _f' ∈ socialUFans μ η U \ socialUFansAt μ η k U, 6 +
          ∑ _f' ∈ socialUFansAt μ η k U, 6 * η :=
            Nat.add_le_add
              (Finset.sum_le_sum fun f' hf' => card_badUFansForSocial_not_mem_k hη hμ hk hU hf')
              (Finset.sum_le_sum fun f' hf' => card_badUFansForSocial_mem_k hη hμ hk hU hf')
      _ = 6 * (socialUFans μ η U \ socialUFansAt μ η k U).card +
          6 * η * (socialUFansAt μ η k U).card := by simp [Nat.mul_comm]
  have hsdiff_le : (socialUFans μ η U \ socialUFansAt μ η k U).card ≤ (socialUFans μ η U).card :=
    Finset.card_le_card Finset.sdiff_subset
  have hunion := Finset.card_union_le (socialUFans μ η U)
    ((socialUFans μ η U).biUnion (badUFansForSocial G μ η χ U k))
  omega

end VizingDet
