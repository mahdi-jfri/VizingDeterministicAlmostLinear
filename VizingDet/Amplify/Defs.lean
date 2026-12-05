module

public import VizingDet.Coloring.Flip
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Section 5.1 definitions: color blocks, social u-fans, Algorithms 2 and 3, and `k`-good u-fans

This file formalizes the preliminaries and algorithms of Section 5.1 (`amplify.tex`, lines 13–130)
of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2):

* **Color blocks** (`blockSize` `r = ⌊μ/(2η)⌋`, `activeColors` `q = 2ηr`, `colorBlock` `C_i`,
  `blockColor` `C_i(j)`, inverse maps `colorBlockIdx` and `colorBlockOffset`, and paired blocks
  `colorPairBlock` `𝒞_k = C_{2k-1} ∪ C_{2k}`).
* **Uniform, aligned, and social u-fans** (`TypesInActive`, `IsUniform`, `IsAligned`, `IsSocial`,
  `socialUFans` `Û`, `ufansOfBlockPair` `𝒰_{i,i'}`, `socialUFansAt` `Û_k`, `IsBatch`).
* **Undirected maximal alternating paths** (`AltPathSpec`, `mkAltPathSpec`, `maxAltPathSpec`) and
  their flip operations (`flipUFan3AltPath`, `flipAltPath`), agreeing with Algorithm 1
  (`VizingDet.flip`) on every directed realization.
* **Algorithm 2 (`Compute-Paths`, repaired)** (`targetBlocksOrdered`, `targetBlocks`, `computePaths`
  `𝒫_k(f)`, `batchPaths` `𝒫_k(𝒱)`).
  Departure from the paper: the paper's Algorithm 2 (`amplify.tex:56-76`) chooses the target color
  classes `ℓ, ℓ'` by vertex role (center vs. leaves), which causes Claim 5.1 to fail on a batch
  `𝒰_{i,i'} \ Û` containing u-fans of both orientations. Here `targetBlocks` chooses target classes
  by the ordered block pair `(min i_u i_v, max i_u i_v)` instead, restoring Claim 5.1 without
  changing the batch-size bound of Lemma 5.5. See `corrections/paper.md`, "Algorithm 2 and
  Claim 5.1, u-fans of both orientations". In addition, as intended by lines 64–68 of `amplify.tex`,
  when a vertex's color already lies in `𝒞_k` (so `ℓ = i` and `{C_ℓ(j), C_i(j)}` has a single
  color), no path is emitted for that vertex. See `corrections/paper.md`, "Algorithm 2, a block
  that is already the target".
* **Algorithm 3 (`Modify-Types`)** (`modifyBatchUFan3`, `modifyBatch`): applies `Flip`
  (`flipAltPath`) to the paths in a given duplicate-free list one after another.
* **`k`-good and `k`-bad u-fans** (`IsKGood`, `IsKBad`, `badUFans` `ℬ_k`): a u-fan `f` is `k`-good
  if it is non-social and calling `Modify-Types({f}, k)` does not change the type of any u-fan
  already in `Û`.
-/

@[expose] public section

namespace VizingDet

open Vizing

/-! ### Color blocks `C_1, …, C_{2η}` and paired blocks `𝒞_1, …, 𝒞_η` (Section 5.1) -/

/-- The block size `r := ⌊μ / (2η)⌋` (Section 5.1, line 23). -/
def blockSize (μ η : ℕ) : ℕ :=
  μ / (2 * η)

/-- The active color bound `q := 2ηr` (Section 5.1, line 27). -/
def activeColors (μ η : ℕ) : ℕ :=
  2 * η * blockSize μ η

/-- The `i`-th color block `C_i := [(i - 1)r + 1, ir]` for `i ∈ [2η]` (Section 5.1, line 23). -/
def colorBlock (μ η i : ℕ) : Finset ℕ :=
  Finset.Icc ((i - 1) * blockSize μ η + 1) (i * blockSize μ η)

/-- The `j`-th color `C_i(j) := (i - 1)r + j` in `C_i`, for `i ∈ [2η]` and `j ∈ [r]`
(Section 5.1, line 23). -/
def blockColor (μ η i j : ℕ) : ℕ :=
  (i - 1) * blockSize μ η + j

/-- The 1-based block index `i` of a color `c ∈ [q]`: `(c - 1) / r + 1`. -/
def colorBlockIdx (μ η c : ℕ) : ℕ :=
  (c - 1) / blockSize μ η + 1

/-- The 1-based offset `j` within its block of a color `c ∈ [q]`: `(c - 1) % r + 1`. -/
def colorBlockOffset (μ η c : ℕ) : ℕ :=
  (c - 1) % blockSize μ η + 1

/-- The paired color block `𝒞_k := C_{2k-1} ∪ C_{2k}` for `k ∈ [η]` (Section 5.1, line 23). -/
def colorPairBlock (μ η k : ℕ) : Finset ℕ :=
  colorBlock μ η (2 * k - 1) ∪ colorBlock μ η (2 * k)

/-! ### Basic properties of color blocks -/

theorem blockSize_pos {μ η : ℕ} (hη : 1 ≤ η) (hμ : 2 * η ≤ μ) : 0 < blockSize μ η :=
  Nat.div_pos hμ (by omega)

theorem activeColors_le (μ η : ℕ) : activeColors μ η ≤ μ :=
  Nat.mul_div_le μ (2 * η)

theorem mem_colorBlock {μ η i c : ℕ} :
    c ∈ colorBlock μ η i ↔ (i - 1) * blockSize μ η + 1 ≤ c ∧ c ≤ i * blockSize μ η :=
  Finset.mem_Icc

theorem blockColor_mem_colorBlock {μ η i j : ℕ} (hi : 1 ≤ i) (hj₁ : 1 ≤ j)
    (hj₂ : j ≤ blockSize μ η) : blockColor μ η i j ∈ colorBlock μ η i := by
  rw [mem_colorBlock, blockColor]
  have hmul : (i - 1) * blockSize μ η + blockSize μ η = i * blockSize μ η := by
    have hi' : i - 1 + 1 = i := by omega
    calc (i - 1) * blockSize μ η + blockSize μ η
        = (i - 1 + 1) * blockSize μ η := by ring
      _ = i * blockSize μ η := by rw [hi']
  omega

theorem colorBlock_subset_activeColors {μ η i : ℕ} (hi : i ∈ Finset.Icc 1 (2 * η)) :
    colorBlock μ η i ⊆ Finset.Icc 1 (activeColors μ η) := by
  intro c hc
  rw [Finset.mem_Icc] at hi ⊢
  rw [mem_colorBlock] at hc
  have hle : i * blockSize μ η ≤ activeColors μ η :=
    Nat.mul_le_mul_right (blockSize μ η) hi.2
  omega

theorem colorBlock_subset_Icc_mu {μ η i : ℕ} (hi : i ∈ Finset.Icc 1 (2 * η)) :
    colorBlock μ η i ⊆ Finset.Icc 1 μ :=
  (colorBlock_subset_activeColors hi).trans (Finset.Icc_subset_Icc_right (activeColors_le μ η))

theorem blockColor_mem_activeColors {μ η i j : ℕ} (hi : i ∈ Finset.Icc 1 (2 * η))
    (hj : j ∈ Finset.Icc 1 (blockSize μ η)) :
    blockColor μ η i j ∈ Finset.Icc 1 (activeColors μ η) :=
  colorBlock_subset_activeColors hi
    (blockColor_mem_colorBlock (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1
      (Finset.mem_Icc.mp hj).2)

theorem blockColor_mem_Icc_mu {μ η i j : ℕ} (hi : i ∈ Finset.Icc 1 (2 * η))
    (hj : j ∈ Finset.Icc 1 (blockSize μ η)) :
    blockColor μ η i j ∈ Finset.Icc 1 μ :=
  colorBlock_subset_Icc_mu hi
    (blockColor_mem_colorBlock (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1
      (Finset.mem_Icc.mp hj).2)

theorem colorBlock_disjoint {μ η i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) :
    Disjoint (colorBlock μ η i₁) (colorBlock μ η i₂) := by
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  rw [mem_colorBlock] at hc₁ hc₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : i₁ ≤ i₂ - 1 := by omega
    have hmul : i₁ * blockSize μ η ≤ (i₂ - 1) * blockSize μ η :=
      Nat.mul_le_mul_right (blockSize μ η) h1
    omega
  · have h1 : i₂ ≤ i₁ - 1 := by omega
    have hmul : i₂ * blockSize μ η ≤ (i₁ - 1) * blockSize μ η :=
      Nat.mul_le_mul_right (blockSize μ η) h1
    omega

theorem blockColor_inj {μ η i₁ j₁ i₂ j₂ : ℕ}
    (hi₁ : 1 ≤ i₁) (hi₂ : 1 ≤ i₂)
    (hj₁ : j₁ ∈ Finset.Icc 1 (blockSize μ η)) (hj₂ : j₂ ∈ Finset.Icc 1 (blockSize μ η))
    (heq : blockColor μ η i₁ j₁ = blockColor μ η i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have h1 : blockColor μ η i₁ j₁ ∈ colorBlock μ η i₁ :=
    blockColor_mem_colorBlock hi₁ (Finset.mem_Icc.mp hj₁).1 (Finset.mem_Icc.mp hj₁).2
  have h2 : blockColor μ η i₂ j₂ ∈ colorBlock μ η i₂ :=
    blockColor_mem_colorBlock hi₂ (Finset.mem_Icc.mp hj₂).1 (Finset.mem_Icc.mp hj₂).2
  have hi : i₁ = i₂ := by
    by_contra hne
    exact Finset.disjoint_left.mp (colorBlock_disjoint hne) h1 (heq ▸ h2)
  subst hi
  simp only [blockColor] at heq
  exact ⟨rfl, by omega⟩

theorem colorBlockIdx_blockColor {μ η i j : ℕ} (hi : 1 ≤ i)
    (hj : j ∈ Finset.Icc 1 (blockSize μ η)) :
    colorBlockIdx μ η (blockColor μ η i j) = i := by
  rw [Finset.mem_Icc] at hj
  have hr : 0 < blockSize μ η := by omega
  unfold colorBlockIdx blockColor
  have hsub : (i - 1) * blockSize μ η + j - 1 = (j - 1) + (i - 1) * blockSize μ η := by omega
  rw [hsub, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega)]
  omega

theorem colorBlockOffset_blockColor {μ η i j : ℕ} (hj : j ∈ Finset.Icc 1 (blockSize μ η)) :
    colorBlockOffset μ η (blockColor μ η i j) = j := by
  rw [Finset.mem_Icc] at hj
  unfold colorBlockOffset blockColor
  have hsub : (i - 1) * blockSize μ η + j - 1 = (j - 1) + (i - 1) * blockSize μ η := by omega
  rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem blockColor_idx_offset {μ η c : ℕ} (hc : 1 ≤ c) :
    blockColor μ η (colorBlockIdx μ η c) (colorBlockOffset μ η c) = c := by
  unfold blockColor colorBlockIdx colorBlockOffset
  simp only [Nat.add_sub_cancel]
  have hdm := Nat.div_add_mod (c - 1) (blockSize μ η)
  have hmul : (c - 1) / blockSize μ η * blockSize μ η =
      blockSize μ η * ((c - 1) / blockSize μ η) := Nat.mul_comm _ _
  omega

theorem colorBlockIdx_mem_of_mem_activeColors {μ η c : ℕ} (hr : 0 < blockSize μ η)
    (hc : c ∈ Finset.Icc 1 (activeColors μ η)) :
    colorBlockIdx μ η c ∈ Finset.Icc 1 (2 * η) := by
  rw [Finset.mem_Icc] at hc ⊢
  unfold colorBlockIdx
  have hlt : c - 1 < 2 * η * blockSize μ η := by unfold activeColors at hc; omega
  have hdiv : (c - 1) / blockSize μ η < 2 * η := (Nat.div_lt_iff_lt_mul hr).mpr hlt
  exact ⟨Nat.succ_pos _, hdiv⟩

theorem colorBlockOffset_mem {μ η c : ℕ} (hr : 0 < blockSize μ η) :
    colorBlockOffset μ η c ∈ Finset.Icc 1 (blockSize μ η) := by
  rw [Finset.mem_Icc]
  unfold colorBlockOffset
  have hmod := Nat.mod_lt (c - 1) hr
  omega

theorem mem_colorBlock_iff_idx_eq {μ η i c : ℕ} (hr : 0 < blockSize μ η) (hi : 1 ≤ i)
    (hc : 1 ≤ c) : c ∈ colorBlock μ η i ↔ colorBlockIdx μ η c = i := by
  constructor
  · intro hmem
    have h1 : (i - 1) * blockSize μ η ≤ c - 1 := by rw [mem_colorBlock] at hmem; omega
    have h2 : c - 1 < i * blockSize μ η := by
      rw [mem_colorBlock] at hmem
      have hmul : (i - 1) * blockSize μ η + blockSize μ η = i * blockSize μ η := by
        have hi' : i - 1 + 1 = i := by omega
        calc (i - 1) * blockSize μ η + blockSize μ η
            = (i - 1 + 1) * blockSize μ η := by ring
          _ = i * blockSize μ η := by rw [hi']
      omega
    have hdiv_ge : i - 1 ≤ (c - 1) / blockSize μ η := (Nat.le_div_iff_mul_le hr).mpr h1
    have hdiv_lt : (c - 1) / blockSize μ η < i := (Nat.div_lt_iff_lt_mul hr).mpr h2
    unfold colorBlockIdx
    omega
  · intro hidx
    rw [← blockColor_idx_offset hc, hidx]
    have hoff := Finset.mem_Icc.mp (colorBlockOffset_mem (μ := μ) (η := η) (c := c) hr)
    exact blockColor_mem_colorBlock hi hoff.1 hoff.2

theorem card_colorBlock {μ η i : ℕ} (hi : 1 ≤ i) :
    (colorBlock μ η i).card = blockSize μ η := by
  unfold colorBlock
  rw [Nat.card_Icc]
  have hmul : (i - 1) * blockSize μ η + blockSize μ η = i * blockSize μ η := by
    have hi' : i - 1 + 1 = i := by omega
    calc (i - 1) * blockSize μ η + blockSize μ η
        = (i - 1 + 1) * blockSize μ η := by ring
      _ = i * blockSize μ η := by rw [hi']
  omega

theorem card_colorPairBlock {μ η k : ℕ} (hk : 1 ≤ k) :
    (colorPairBlock μ η k).card = 2 * blockSize μ η := by
  unfold colorPairBlock
  rw [Finset.card_union_of_disjoint (colorBlock_disjoint (by omega)),
      card_colorBlock (by omega), card_colorBlock (by omega)]
  omega

theorem card_colorPairBlock_le {μ η k : ℕ} (hη : 1 ≤ η) (hk : 1 ≤ k) :
    (colorPairBlock μ η k).card ≤ μ / η := by
  rw [card_colorPairBlock hk, blockSize]
  have h1 : 2 * (μ / (2 * η)) * η ≤ μ := by
    calc 2 * (μ / (2 * η)) * η = 2 * η * (μ / (2 * η)) := by ring
      _ ≤ μ := Nat.mul_div_le μ (2 * η)
  exact (Nat.le_div_iff_mul_le hη).mpr h1

theorem colorPairBlock_disjoint {μ η k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (colorPairBlock μ η k₁) (colorPairBlock μ η k₂) := by
  unfold colorPairBlock
  rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
  refine ⟨⟨colorBlock_disjoint (by omega), colorBlock_disjoint (by omega)⟩,
          ⟨colorBlock_disjoint (by omega), colorBlock_disjoint (by omega)⟩⟩

theorem mem_colorPairBlock_iff {μ η k c : ℕ} (hr : 0 < blockSize μ η) (hk : 1 ≤ k) (hc : 1 ≤ c) :
    c ∈ colorPairBlock μ η k ↔
      colorBlockIdx μ η c = 2 * k - 1 ∨ colorBlockIdx μ η c = 2 * k := by
  unfold colorPairBlock
  rw [Finset.mem_union, mem_colorBlock_iff_idx_eq hr (by omega) hc,
      mem_colorBlock_iff_idx_eq hr (by omega) hc]

theorem biUnion_colorBlock_eq_activeColors {μ η : ℕ} (hr : 0 < blockSize μ η) :
    (Finset.Icc 1 (2 * η)).biUnion (colorBlock μ η) = Finset.Icc 1 (activeColors μ η) := by
  ext c
  simp only [Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, hc⟩
    exact Finset.mem_Icc.mp (colorBlock_subset_activeColors (Finset.mem_Icc.mpr hi) hc)
  · intro hc
    have hidx := colorBlockIdx_mem_of_mem_activeColors hr (Finset.mem_Icc.mpr hc)
    exact ⟨colorBlockIdx μ η c, Finset.mem_Icc.mp hidx,
      (mem_colorBlock_iff_idx_eq hr (Finset.mem_Icc.mp hidx).1 hc.1).mpr rfl⟩

/-! ### Uniform, aligned, and social u-fans, `Û`, `Û_k`, `𝒰_{i,i'}`, and batches -/

variable {V E : Type*}

/-- Every u-fan in `U` has type in `[q] × [q]` where `q = 2ηr = activeColors μ η`
(Section 5.1, line 30). -/
def TypesInActive (μ η : ℕ) (U : Finset (UFan3 V E)) : Prop :=
  ∀ f ∈ U, f.type ∈ colorTypes (Finset.Icc 1 (activeColors μ η)) (Finset.Icc 1 (activeColors μ η))

/-- A u-fan `f` is **uniform** if `τ(f) ∈ C_i × C_i` for some `i ∈ [2η]`
(Section 5.1, line 37). -/
def IsUniform (μ η : ℕ) (f : UFan3 V E) : Prop :=
  ∃ i ∈ Finset.Icc 1 (2 * η), f.type ∈ colorTypes (colorBlock μ η i) (colorBlock μ η i)

/-- A u-fan `f` is **aligned** if `τ(f) ∈ C_{2k-1} × C_{2k}` for some `k ∈ [η]`
(Section 5.1, line 37). -/
def IsAligned (μ η : ℕ) (f : UFan3 V E) : Prop :=
  ∃ k ∈ Finset.Icc 1 η,
    f.type ∈ colorTypes (colorBlock μ η (2 * k - 1)) (colorBlock μ η (2 * k))

/-- A u-fan `f` is **social** if it is uniform or aligned (Section 5.1, line 37). -/
def IsSocial (μ η : ℕ) (f : UFan3 V E) : Prop :=
  IsUniform μ η f ∨ IsAligned μ η f

instance instDecidableIsUniform (μ η : ℕ) (f : UFan3 V E) : Decidable (IsUniform μ η f) := by
  unfold IsUniform; infer_instance

instance instDecidableIsAligned (μ η : ℕ) (f : UFan3 V E) : Decidable (IsAligned μ η f) := by
  unfold IsAligned; infer_instance

instance instDecidableIsSocial (μ η : ℕ) (f : UFan3 V E) : Decidable (IsSocial μ η f) := by
  unfold IsSocial; infer_instance

/-- The subset `Û ⊆ U` of social u-fans (Section 5.1, line 40). -/
def socialUFans (μ η : ℕ) (U : Finset (UFan3 V E)) : Finset (UFan3 V E) :=
  U.filter fun f => IsSocial μ η f

/-- The subset `𝒰_{i,i'} := {f ∈ U | τ(f) ∈ C_i × C_{i'}}` of u-fans with type in `C_i × C_{i'}`
(Section 5.1, line 80). -/
def ufansOfBlockPair (μ η i i' : ℕ) (U : Finset (UFan3 V E)) : Finset (UFan3 V E) :=
  U.filter fun f => f.type ∈ colorTypes (colorBlock μ η i) (colorBlock μ η i')

/-- The subset `Û_k := 𝒰_{2k-1,2k} ∪ 𝒰_{2k-1,2k-1} ∪ 𝒰_{2k,2k}` of social u-fans whose type lies
in `𝒞_k × 𝒞_k` (Section 5.3, line 228). -/
def socialUFansAt [DecidableEq V] [DecidableEq E] (μ η k : ℕ) (U : Finset (UFan3 V E)) :
    Finset (UFan3 V E) :=
  ufansOfBlockPair μ η (2 * k - 1) (2 * k) U ∪
  ufansOfBlockPair μ η (2 * k - 1) (2 * k - 1) U ∪
  ufansOfBlockPair μ η (2 * k) (2 * k) U

/-- A **batch** `𝒱 ⊆ 𝒰` is a subset `𝒱 ⊆ 𝒰_{i,i'}` for some `i, i' ∈ [2η]`
(Section 5.1, line 99). -/
def IsBatch (μ η : ℕ) (U V' : Finset (UFan3 V E)) : Prop :=
  ∃ i ∈ Finset.Icc 1 (2 * η), ∃ i' ∈ Finset.Icc 1 (2 * η),
    V' ⊆ ufansOfBlockPair μ η i i' U

/-! ### Basic lemmas on social u-fans and `Û_k` -/

theorem ufansOfBlockPair_comm (μ η i i' : ℕ) (U : Finset (UFan3 V E)) :
    ufansOfBlockPair μ η i i' U = ufansOfBlockPair μ η i' i U := by
  ext f
  simp only [ufansOfBlockPair, Finset.mem_filter, colorTypes_comm]

theorem ufansOfBlockPair_self_subset_social {μ η i : ℕ} (hi : i ∈ Finset.Icc 1 (2 * η))
    (U : Finset (UFan3 V E)) : ufansOfBlockPair μ η i i U ⊆ socialUFans μ η U := by
  intro f hf
  rw [ufansOfBlockPair, Finset.mem_filter] at hf
  rw [socialUFans, Finset.mem_filter]
  exact ⟨hf.1, Or.inl ⟨i, hi, hf.2⟩⟩

theorem ufansOfBlockPair_aligned_subset_social {μ η k : ℕ} (hk : k ∈ Finset.Icc 1 η)
    (U : Finset (UFan3 V E)) :
    ufansOfBlockPair μ η (2 * k - 1) (2 * k) U ⊆ socialUFans μ η U := by
  intro f hf
  rw [ufansOfBlockPair, Finset.mem_filter] at hf
  rw [socialUFans, Finset.mem_filter]
  exact ⟨hf.1, Or.inr ⟨k, hk, hf.2⟩⟩

theorem socialUFansAt_subset_social [DecidableEq V] [DecidableEq E] {μ η k : ℕ}
    (hk : k ∈ Finset.Icc 1 η) (U : Finset (UFan3 V E)) :
    socialUFansAt μ η k U ⊆ socialUFans μ η U := by
  have hk' := Finset.mem_Icc.mp hk
  unfold socialUFansAt
  refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
  · exact ufansOfBlockPair_aligned_subset_social hk U
  · exact ufansOfBlockPair_self_subset_social (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) U
  · exact ufansOfBlockPair_self_subset_social (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) U

theorem mem_socialUFansAt_iff_colorPairBlock [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η k : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparableUFans G μ χ U) {f : UFan3 V E} :
    f ∈ socialUFansAt μ η k U ↔
      f ∈ U ∧ f.type ∈ colorTypes (colorPairBlock μ η k) (colorPairBlock μ η k) := by
  unfold socialUFansAt ufansOfBlockPair colorPairBlock
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ((⟨hfU, h⟩ | ⟨hfU, h⟩) | ⟨hfU, h⟩)
    · exact ⟨hfU, colorTypes_mono Finset.subset_union_left Finset.subset_union_right h⟩
    · exact ⟨hfU, colorTypes_mono Finset.subset_union_left Finset.subset_union_left h⟩
    · exact ⟨hfU, colorTypes_mono Finset.subset_union_right Finset.subset_union_right h⟩
  · rintro ⟨hfU, ht⟩
    have hf := hU.mem_ufan f hfU
    rw [hf.type_mem_colorTypes_iff, or_self, Finset.mem_union, Finset.mem_union] at ht
    rcases ht.1 with hc1 | hc1 <;> rcases ht.2 with hc2 | hc2
    · exact Or.inl (Or.inr ⟨hfU, hf.type_mem_colorTypes_iff.mpr (Or.inl ⟨hc1, hc2⟩)⟩)
    · exact Or.inl (Or.inl ⟨hfU, hf.type_mem_colorTypes_iff.mpr (Or.inl ⟨hc1, hc2⟩)⟩)
    · exact Or.inl (Or.inl ⟨hfU, hf.type_mem_colorTypes_iff.mpr (Or.inr ⟨hc1, hc2⟩)⟩)
    · exact Or.inr ⟨hfU, hf.type_mem_colorTypes_iff.mpr (Or.inl ⟨hc1, hc2⟩)⟩

theorem isSocial_iff_exists_colorPairBlock [DecidableEq V] {G : EdgeGraph V E} {μ η : ℕ}
    {χ : E → Option ℕ} {f : UFan3 V E} (hf : IsUFan G μ χ f) :
    IsSocial μ η f ↔
      ∃ k ∈ Finset.Icc 1 η,
        f.type ∈ colorTypes (colorPairBlock μ η k) (colorPairBlock μ η k) := by
  constructor
  · rintro (⟨i, hi, ht⟩ | ⟨k, hk, ht⟩)
    · rw [Finset.mem_Icc] at hi
      let k := (i + 1) / 2
      have hk : k ∈ Finset.Icc 1 η := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine ⟨k, hk, ?_⟩
      have hsub : colorBlock μ η i ⊆ colorPairBlock μ η k := by
        unfold colorPairBlock
        by_cases heven : i % 2 = 0
        · have hi2 : i = 2 * k := by omega
          rw [hi2]; exact Finset.subset_union_right
        · have hi1 : i = 2 * k - 1 := by omega
          rw [hi1]; exact Finset.subset_union_left
      exact colorTypes_mono hsub hsub ht
    · exact ⟨k, hk, colorTypes_mono Finset.subset_union_left Finset.subset_union_right ht⟩
  · rintro ⟨k, hk, ht⟩
    rw [Finset.mem_Icc] at hk
    rw [hf.type_mem_colorTypes_iff, or_self] at ht
    unfold colorPairBlock at ht
    rw [Finset.mem_union, Finset.mem_union] at ht
    rcases ht.1 with hc1 | hc1 <;> rcases ht.2 with hc2 | hc2
    · exact Or.inl ⟨2 * k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        hf.type_mem_colorTypes_iff.mpr (Or.inl ⟨hc1, hc2⟩)⟩
    · exact Or.inr ⟨k, Finset.mem_Icc.mpr hk,
        hf.type_mem_colorTypes_iff.mpr (Or.inl ⟨hc1, hc2⟩)⟩
    · exact Or.inr ⟨k, Finset.mem_Icc.mpr hk,
        hf.type_mem_colorTypes_iff.mpr (Or.inr ⟨hc1, hc2⟩)⟩
    · exact Or.inl ⟨2 * k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        hf.type_mem_colorTypes_iff.mpr (Or.inl ⟨hc1, hc2⟩)⟩

theorem socialUFans_eq_biUnion_socialUFansAt [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparableUFans G μ χ U) :
    socialUFans μ η U = (Finset.Icc 1 η).biUnion fun k => socialUFansAt μ η k U := by
  ext f
  simp only [socialUFans, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨hfU, hsoc⟩
    obtain ⟨k, hk, ht⟩ := (isSocial_iff_exists_colorPairBlock (hU.mem_ufan f hfU)).mp hsoc
    exact ⟨k, hk, (mem_socialUFansAt_iff_colorPairBlock hU).mpr ⟨hfU, ht⟩⟩
  · rintro ⟨k, hk, hf⟩
    exact Finset.mem_filter.mp (socialUFansAt_subset_social hk U hf)

theorem socialUFansAt_disjoint [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η k₁ k₂ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparableUFans G μ χ U) (hne : k₁ ≠ k₂) :
    Disjoint (socialUFansAt μ η k₁ U) (socialUFansAt μ η k₂ U) := by
  rw [Finset.disjoint_left]
  intro f hf₁ hf₂
  obtain ⟨hfU, ht₁⟩ := (mem_socialUFansAt_iff_colorPairBlock hU).mp hf₁
  obtain ⟨_, ht₂⟩ := (mem_socialUFansAt_iff_colorPairBlock hU).mp hf₂
  have hf := hU.mem_ufan f hfU
  have hc₁ : f.colorCenter ∈ colorPairBlock μ η k₁ :=
    ((hf.type_mem_colorTypes_iff.mp ht₁).elim And.left And.left)
  have hc₂ : f.colorCenter ∈ colorPairBlock μ η k₂ :=
    ((hf.type_mem_colorTypes_iff.mp ht₂).elim And.left And.left)
  exact Finset.disjoint_left.mp (colorPairBlock_disjoint hne) hc₁ hc₂

/-! ### Undirected maximal alternating paths and `Flip` / `Modify-Types` -/

/-- Canonical representation of an undirected maximal `{c₁, c₂}`-alternating path in `G`:
canonical ordered color pair `(c₁, c₂)` (with `c₁ ≤ c₂` when constructed via `mkAltPathSpec`),
unordered endpoint pair `ends : Sym2 V`, and undirected edge set `edges : Finset E`.

Using `Sym2 V` and `Finset E` identifies a path with its reverse automatically (Footnote 3 of
Section 5.1) while keeping empty paths (`edges = ∅`, `ends = s(x, x)`) distinct across vertices
and color pairs. -/
structure AltPathSpec (V E : Type*) where
  c₁ : ℕ
  c₂ : ℕ
  ends : Sym2 V
  edges : Finset E
  deriving DecidableEq

/-- Construct the canonical `AltPathSpec` from colors `α, β`, endpoints `x, y`, and edge list `P`. -/
def mkAltPathSpec [DecidableEq E] (α β : ℕ) (x y : V) (P : List E) : AltPathSpec V E where
  c₁ := min α β
  c₂ := max α β
  ends := s(x, y)
  edges := P.toFinset

/-- Construct the canonical `AltPathSpec` for the maximal `{α, β}`-alternating path starting at `x`. -/
noncomputable def maxAltPathSpec [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (μ : ℕ)
    (χ : E → Option ℕ) (α β : ℕ) (x : V) : AltPathSpec V E :=
  mkAltPathSpec α β x (G.maxAltPathEnd μ χ α β x) (G.maxAltPath μ χ α β x)

theorem mkAltPathSpec_symm [DecidableEq E] (α β : ℕ) (x y : V) (P : List E) :
    mkAltPathSpec α β x y P = mkAltPathSpec β α x y P := by
  simp [mkAltPathSpec, min_comm, max_comm]

theorem mkAltPathSpec_reverse [DecidableEq E] (α β : ℕ) (x y : V) (P : List E) :
    mkAltPathSpec α β y x P.reverse = mkAltPathSpec α β x y P := by
  simp [mkAltPathSpec, Sym2.eq_swap]

/-- Per-u-fan color update performed by `Flip` on an `AltPathSpec`. -/
def flipUFan3AltPath [DecidableEq V] (p : AltPathSpec V E) (f : UFan3 V E) : UFan3 V E :=
  Sym2.lift ⟨fun x y => flipUFan3 p.c₁ p.c₂ x y f,
             fun x y => flipUFan3_comm_ends p.c₁ p.c₂ x y f⟩ p.ends

/-- Flip a single undirected alternating path `p : AltPathSpec V E` on `(χ, U)`.
Matches Algorithm 1 (`VizingDet.flip`) on every directed realization of `p`
(`flipAltPath_eq_flip`). -/
def flipAltPath [DecidableEq V] [DecidableEq E] (χ : E → Option ℕ) (U : Finset (UFan3 V E))
    (p : AltPathSpec V E) : (E → Option ℕ) × Finset (UFan3 V E) :=
  (fun e => if e ∈ p.edges then swapColor p.c₁ p.c₂ (χ e) else χ e,
   U.image (flipUFan3AltPath p))

theorem flipUFan3AltPath_mk [DecidableEq V] [DecidableEq E] (α β : ℕ) (x y : V) (P : List E)
    (f : UFan3 V E) :
    flipUFan3AltPath (mkAltPathSpec α β x y P) f = flipUFan3 α β x y f := by
  unfold flipUFan3AltPath mkAltPathSpec
  dsimp only
  by_cases h : α ≤ β
  · simp [min_eq_left h, max_eq_right h]
  · simp only [min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]
    exact flipUFan3_symm β α x y f

theorem flipUFan3AltPath_invol [DecidableEq V] (p : AltPathSpec V E) (f : UFan3 V E) :
    flipUFan3AltPath p (flipUFan3AltPath p f) = f := by
  rcases p with ⟨c₁, c₂, ends, edges⟩
  induction ends using Sym2.ind with
  | _ x y => exact flipUFan3_invol c₁ c₂ x y f

theorem flipUFan3AltPath_injective [DecidableEq V] (p : AltPathSpec V E) :
    Function.Injective (flipUFan3AltPath (E := E) p) :=
  Function.LeftInverse.injective (flipUFan3AltPath_invol p)

@[simp]
theorem flipUFan3AltPath_edges [DecidableEq V] [DecidableEq E] (p : AltPathSpec V E)
    (f : UFan3 V E) : (flipUFan3AltPath p f).edges = f.edges := by
  rcases p with ⟨c₁, c₂, ends, edges⟩
  induction ends using Sym2.ind with
  | _ x y => exact flipUFan3_edges c₁ c₂ x y f

@[simp]
theorem flipUFan3AltPath_vertices [DecidableEq V] (p : AltPathSpec V E) (f : UFan3 V E) :
    (flipUFan3AltPath p f).vertices = f.vertices := by
  rcases p with ⟨c₁, c₂, ends, edges⟩
  induction ends using Sym2.ind with
  | _ x y => exact flipUFan3_vertices c₁ c₂ x y f

theorem flipAltPath_mk_eq_flip [DecidableEq V] [DecidableEq E] (χ : E → Option ℕ)
    (U : Finset (UFan3 V E)) (α β : ℕ) (x y : V) (P : List E) :
    flipAltPath χ U (mkAltPathSpec α β x y P) = flip χ U α β x y P := by
  unfold flipAltPath flip flipCollection
  refine Prod.ext ?_ ?_
  · funext e
    simp only [mkAltPathSpec, List.mem_toFinset, flipPath]
    split_ifs with he
    · by_cases h : α ≤ β
      · simp [min_eq_left h, max_eq_right h]
      · simp only [min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)]
        exact swapColor_symm β α (χ e)
    · rfl
  · ext f'
    simp only [Finset.mem_image, flipUFan3AltPath_mk]

/-- Composite per-u-fan update performed by `Modify-Types` along a path list `ps`. -/
def modifyBatchUFan3 [DecidableEq V] (ps : List (AltPathSpec V E)) (f : UFan3 V E) :
    UFan3 V E :=
  ps.foldl (fun g p => flipUFan3AltPath p g) f

/-- **Algorithm 3 (`Modify-Types`, Section 5.1, `alg:modifyB`):**
Applies `Flip` (`flipAltPath`) to each path in the list `ps` one after another. -/
def modifyBatch [DecidableEq V] [DecidableEq E] (χ : E → Option ℕ) (U : Finset (UFan3 V E))
    (ps : List (AltPathSpec V E)) : (E → Option ℕ) × Finset (UFan3 V E) :=
  ps.foldl (fun st p => flipAltPath st.1 st.2 p) (χ, U)

theorem modifyBatch_nil [DecidableEq V] [DecidableEq E] (χ : E → Option ℕ)
    (U : Finset (UFan3 V E)) : modifyBatch χ U [] = (χ, U) := rfl

theorem modifyBatch_cons [DecidableEq V] [DecidableEq E] (χ : E → Option ℕ)
    (U : Finset (UFan3 V E)) (p : AltPathSpec V E) (ps : List (AltPathSpec V E)) :
    modifyBatch χ U (p :: ps) =
      let st := flipAltPath χ U p
      modifyBatch st.1 st.2 ps := rfl

theorem modifyBatch_snd_eq_image [DecidableEq V] [DecidableEq E] (χ : E → Option ℕ)
    (U : Finset (UFan3 V E)) (ps : List (AltPathSpec V E)) :
    (modifyBatch χ U ps).2 = U.image (modifyBatchUFan3 ps) := by
  induction ps generalizing χ U with
  | nil =>
    have hid : modifyBatchUFan3 (V := V) (E := E) [] = id := rfl
    simp [modifyBatch, hid]
  | cons p ps ih =>
    rw [modifyBatch_cons, ih]
    simp only [flipAltPath, Finset.image_image]
    rfl

theorem modifyBatchUFan3_injective [DecidableEq V] (ps : List (AltPathSpec V E)) :
    Function.Injective (modifyBatchUFan3 (E := E) ps) := by
  induction ps with
  | nil => exact Function.injective_id
  | cons p ps ih =>
    intro f₁ f₂ h
    exact flipUFan3AltPath_injective p (ih h)

theorem modifyBatchUFan3_edges [DecidableEq V] [DecidableEq E] (ps : List (AltPathSpec V E))
    (f : UFan3 V E) : (modifyBatchUFan3 ps f).edges = f.edges := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp only [modifyBatchUFan3, List.foldl_cons] at ih ⊢
    rw [ih, flipUFan3AltPath_edges]

theorem modifyBatchUFan3_vertices [DecidableEq V] (ps : List (AltPathSpec V E))
    (f : UFan3 V E) : (modifyBatchUFan3 ps f).vertices = f.vertices := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp only [modifyBatchUFan3, List.foldl_cons] at ih ⊢
    rw [ih, flipUFan3AltPath_vertices]

/-! ### Algorithm 2 (`Compute-Paths`, repaired), `𝒫_k(f)`, and `𝒫_k(𝒱)` -/

/-- Target color blocks `(ℓ_min, ℓ_max)` in `{2k - 1, 2k}` for an ordered pair of color blocks
`(i_min, i_max)` (`i_min < i_max`): `(2k - 1, 2k)` by default, swapped to `(2k, 2k - 1)` when
`i_min = 2k` or `i_max = 2k - 1`. -/
def targetBlocksOrdered (k i_min i_max : ℕ) : ℕ × ℕ :=
  if i_min = 2 * k ∨ i_max = 2 * k - 1 then (2 * k, 2 * k - 1) else (2 * k - 1, 2 * k)

/-- Target color blocks `(ℓ_u, ℓ_v)` assigned by repaired Algorithm 2 to a u-fan whose center color
is in block `i_u` and leaf color is in block `i_v`.

Departure from the paper: Algorithm 2 (`amplify.tex:56-76`) chooses `ℓ, ℓ'` by vertex role (center
vs. leaves), which violates Claim 5.1 on batches `𝒰_{i,i'} \ Û` containing both orientations.
Assigning target blocks via `(min i_u i_v, max i_u i_v)` depends only on the unordered pair
`{i_u, i_v}` and restores Claim 5.1. See `corrections/paper.md`, "Algorithm 2 and Claim 5.1,
u-fans of both orientations". -/
def targetBlocks (k i_u i_v : ℕ) : ℕ × ℕ :=
  let ℓ := targetBlocksOrdered k (min i_u i_v) (max i_u i_v)
  if i_u ≤ i_v then (ℓ.1, ℓ.2) else (ℓ.2, ℓ.1)

theorem targetBlocks_swap {k i_u i_v : ℕ} (hne : i_u ≠ i_v) :
    targetBlocks k i_v i_u = (targetBlocks k i_u i_v).swap := by
  unfold targetBlocks
  rw [min_comm i_v i_u, max_comm i_v i_u]
  by_cases h : i_u ≤ i_v
  · have h' : ¬ (i_v ≤ i_u) := by omega
    simp [h, h', Prod.swap]
  · have h' : i_v ≤ i_u := by omega
    simp [h, h', Prod.swap]

/-- Summary of the structural properties of `targetBlocks k i_u i_v` for a non-social u-fan
(`i_u ≠ i_v` and `{i_u, i_v} ≠ {2k - 1, 2k}`) with `1 ≤ k`. -/
theorem targetBlocks_spec {k i_u i_v : ℕ} (hk : 1 ≤ k) (hne : i_u ≠ i_v)
    (hnalign : ¬ ((i_u = 2 * k - 1 ∧ i_v = 2 * k) ∨ (i_u = 2 * k ∧ i_v = 2 * k - 1))) :
    let ℓ := targetBlocks k i_u i_v
    (ℓ.1 = 2 * k - 1 ∧ ℓ.2 = 2 * k ∨ ℓ.1 = 2 * k ∧ ℓ.2 = 2 * k - 1) ∧
    ℓ.1 ≠ ℓ.2 ∧
    (ℓ.1 = i_u ↔ i_u = 2 * k - 1 ∨ i_u = 2 * k) ∧
    (ℓ.2 = i_v ↔ i_v = 2 * k - 1 ∨ i_v = 2 * k) ∧
    ℓ.1 ≠ i_v ∧ ℓ.2 ≠ i_u := by
  unfold targetBlocks targetBlocksOrdered
  by_cases hle : i_u ≤ i_v
  · have hmin : min i_u i_v = i_u := min_eq_left hle
    have hmax : max i_u i_v = i_v := max_eq_right hle
    simp only [hle, ↓reduceIte, hmin, hmax]
    split_ifs <;> omega
  · have hmin : min i_u i_v = i_v := min_eq_right (le_of_not_ge hle)
    have hmax : max i_u i_v = i_u := max_eq_left (le_of_not_ge hle)
    simp only [hle, ↓reduceIte, hmin, hmax]
    split_ifs <;> omega

/-- **Algorithm 2 (`Compute(f, k)`, repaired, Section 5.1, `alg:modify`):**
Returns the set `𝒫_k(f)` of `k`-relevant maximal alternating paths of a u-fan `f`.
When a vertex's color already belongs to `𝒞_k` (so `ℓ = i`, giving the single-color pair
`{C_ℓ(j), C_ℓ(j)}`), no path is included for that vertex. -/
noncomputable def computePaths [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ η : ℕ) (χ : E → Option ℕ) (k : ℕ) (f : UFan3 V E) :
    Finset (AltPathSpec V E) :=
  let i_u := colorBlockIdx μ η f.colorCenter
  let j_u := colorBlockOffset μ η f.colorCenter
  let i_v := colorBlockIdx μ η f.colorLeaf₁
  let j_v := colorBlockOffset μ η f.colorLeaf₁
  let ℓ := targetBlocks k i_u i_v
  (if ℓ.1 = i_u then ∅ else
    {maxAltPathSpec G μ χ (blockColor μ η ℓ.1 j_u) f.colorCenter f.center}) ∪
  (if ℓ.2 = i_v then ∅ else
    {maxAltPathSpec G μ χ (blockColor μ η ℓ.2 j_v) f.colorLeaf₁ f.leaf₁,
     maxAltPathSpec G μ χ (blockColor μ η ℓ.2 j_v) f.colorLeaf₂ f.leaf₂})

/-- The set `𝒫_k(𝒱) := ⋃_{f ∈ 𝒱} 𝒫_k(f)` of all `k`-relevant alternating paths of a subset
`𝒱` of u-fans (Section 5.1, line 87). -/
noncomputable def batchPaths [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ η : ℕ) (χ : E → Option ℕ) (k : ℕ) (V' : Finset (UFan3 V E)) :
    Finset (AltPathSpec V E) :=
  V'.biUnion (computePaths G μ η χ k)

@[simp]
theorem batchPaths_singleton [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ η : ℕ) (χ : E → Option ℕ) (k : ℕ) (f : UFan3 V E) :
    batchPaths G μ η χ k {f} = computePaths G μ η χ k f := by
  simp [batchPaths]

theorem card_computePaths_le_three [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ η : ℕ) (χ : E → Option ℕ) (k : ℕ) (f : UFan3 V E) :
    (computePaths G μ η χ k f).card ≤ 3 := by
  unfold computePaths
  dsimp only
  refine le_trans (Finset.card_union_le _ _) ?_
  have h12 : 1 + 2 = 3 := rfl
  rw [← h12]
  refine Nat.add_le_add ?_ ?_
  · split_ifs <;> simp
  · split_ifs
    · simp
    · exact le_trans (Finset.card_insert_le _ _) (by simp)

theorem card_batchPaths_le [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ η : ℕ) (χ : E → Option ℕ) (k : ℕ) (V' : Finset (UFan3 V E)) :
    (batchPaths G μ η χ k V').card ≤ 3 * V'.card := by
  calc (batchPaths G μ η χ k V').card
      ≤ ∑ f ∈ V', (computePaths G μ η χ k f).card := Finset.card_biUnion_le
    _ ≤ ∑ _f ∈ V', 3 := Finset.sum_le_sum fun f _ => card_computePaths_le_three G μ η χ k f
    _ = 3 * V'.card := by simp [Nat.mul_comm]

/-! ### `k`-good and `k`-bad u-fans, and `ℬ_k` (Section 5.1, "Good U-Fans") -/

/-- A u-fan `f` is **`k`-good** (Section 5.1, line 127) if it is not social and calling
`Modify-Types({f}, k)` (in any duplicate-free order of `𝒫_k(f)`) does not change the type of any
u-fan already in `Û`. -/
def IsKGood [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (μ η : ℕ)
    (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (k : ℕ) (f : UFan3 V E) : Prop :=
  ¬ IsSocial μ η f ∧
  ∀ ps : List (AltPathSpec V E), ps.Nodup → ps.toFinset = computePaths G μ η χ k f →
    ∀ f' ∈ socialUFans μ η U, (modifyBatchUFan3 ps f').type = f'.type

/-- A u-fan `f` is **`k`-bad** if it is not `k`-good (Section 5.1, line 128). -/
def IsKBad [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (μ η : ℕ)
    (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (k : ℕ) (f : UFan3 V E) : Prop :=
  ¬ IsKGood G μ η χ U k f

/-- The set `ℬ_k ⊆ 𝒰` of `k`-bad u-fans (Section 5.1, line 128). -/
noncomputable def badUFans [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (μ η : ℕ)
    (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (k : ℕ) : Finset (UFan3 V E) := by
  classical
  exact U.filter fun f => IsKBad G μ η χ U k f

theorem mem_badUFans [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ η : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan3 V E)} {k : ℕ} {f : UFan3 V E} :
    f ∈ badUFans G μ η χ U k ↔ f ∈ U ∧ IsKBad G μ η χ U k f := by
  classical
  simp [badUFans]

theorem socialUFans_subset_badUFans [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (μ η : ℕ)
    (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (k : ℕ) :
    socialUFans μ η U ⊆ badUFans G μ η χ U k := by
  intro f hf
  rw [socialUFans, Finset.mem_filter] at hf
  rw [mem_badUFans]
  exact ⟨hf.1, fun hgood => hgood.1 hf.2⟩

end VizingDet
