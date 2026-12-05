module

public import VizingDet.Main.Depth
public import VizingDet.Main.Subproblem

/-!
# The Algorithm `Extend-Coloring` and Lemma 4.3 (Section 7)

This file formalizes the recursive algorithm `Extend-Coloring` (Section 7.1, `extend.tex`,
lines 14–40) and **Lemma 4.3** (`lem:extend`, Section 4 & Section 7.2, `extend.tex`, lines 44–84)
of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2):

* **Model `extendColoring`**: takes models `sparsify : SparsifyModel V E` and
  `colorSmall : ColorSmallModel V E` as parameters.
  - **Empty-instance guard**: if `U = ∅`, return `⟨χ, 1⟩` immediately without recursing on the
    `η` subproblems, so that the step bound depends on `m` rather than `μ`. See
    `corrections/paper.md`, "`Extend-Coloring` on empty subproblems".
  - **Base case** (`μ ≤ 10 * η`): call `colorSmall G μ χ U`.
  - **Recursive case** (`μ > 10 * η`, `η ≥ 10`): call `sparsify G μ χ U η`, form the `η`
    edge-disjoint subproblems `(G_k, |𝒞_k|, χ̃_k, Ũ_k, η)` with colors in `𝒞_k` renumbered to
    `1, …, |𝒞_k|` via the order-preserving bijection `encodeColor` (see `README.md`, "Where the
    proof departs from the paper"), recurse
    on each subproblem (terminating since `|𝒞_k| ≤ μ / η < μ`), map colors back via `decodeColor`,
    and combine with `χ̃_{η+1}` on `E(G) \ ⋃_k E_k`.
* **Result-based (relational) analysis for both the model and the Word-RAM program**:
  - `ExtendDepthPost`: depth-indexed postcondition for one input `(G, μ, χ, U, η)` and one result
    `res : ColorExtendResult E` (count `≥ |U| / 100^{Depth(μ, η) + 1}`, plus step bounds).
  - `extendDepthPost_to_extendPost`: converts `ExtendDepthPost` into Lemma 4.3's `ExtendPost`.
  - `SparsifyPost.subproblem_valid`: extracts subproblem validity (`IsPartialColoring`,
    `IsSeparableUFans`, `|𝒞_k| < μ`, and `Depth(|𝒞_k|, η) ≤ Depth(μ, η) - 1`) from `SparsifyPost`.
  - The three single-call case lemmas about results (not functions): `extendDepthPost_empty`
    (`U = ∅`), `extendDepthPost_base` (`μ ≤ 10 * η`, from any `ColorSmallPost` result), and
    `extendDepthPost_rec` (`μ > 10 * η`, from any `SparsifyPost` result and subproblem
    `ExtendDepthPost` results).
* **Induction on `extendDepth μ η`** (`extendColoring_spec_of_depth`) and **Lemma 4.3**
  (`lemma_4_3`): proved directly from the result-based lemmas above.
  (Note on minor slips in `extend.tex`: in `extend.tex:50`, `O(m μ² log η) = O(m η² log μ)` should
  read `O(m μ² log μ) = O(m η² log μ)` since `μ ≤ 10 η`, which here enters as
  `m * μ ^ 2 ≤ m * η ^ 4` for `η ≥ 10`; and in `extend.tex:73–78`, the inductive step at
  `Depth = L + 1` writes `|Ũ_k| · 100^{-L}` where the induction hypothesis actually gives
  `|Ũ_k| · 100^{-(L + 1)}`, summing to `|U| · 100^{-(L + 2)} = |U| · 100^{-(Depth + 1)}`; combined
  with the stronger bound `Depth(μ, η) + 1 ≤ log μ / log η + 1` of `Depth.lean`, this yields the
  exact conclusion of Lemma 4.3.)
* **Non-vacuity (`lemma_4_3_nonvacuous`)**: exhibits concrete models on `V = Fin 3, E = Fin 2`
  satisfying both `Lemma41Statement` and `Lemma42Statement` simultaneously, together with a
  non-empty u-fan instance on which `extendColoring` recurses and extends the coloring.
-/

@[expose] public section

namespace VizingDet

open Vizing

/-! ### The recursive model `Extend-Coloring` (Section 7.1) -/

/-- **Model of `Extend-Coloring`** (Section 7.1, `extend.tex:14-40`), parameterized by models
`sparsify` (`Sparsify-Types`, Lemma 4.1) and `colorSmall` (`Color-Small`, Lemma 4.2).

Implementation choices relative to the paper's prose:
1. **Empty-instance guard**: when `U = ∅`, returns `⟨χ, 1⟩` immediately without recursing on the
   `η` subproblems. The paper omits this corner case; without it, an instance with few edges and
   large `μ` would visit `Ω(η^{Depth}) = Ω(μ/η)` empty subproblems, breaking the `O(m η⁴ log μ / log η)`
   bound. See `corrections/paper.md`, "`Extend-Coloring` on empty subproblems".
2. **Color renumbering** (see `README.md`, "Where the proof departs from the paper"): subproblem
   `k` renumbers its color set `𝒞_k ⊆ [μ]` onto `1, …, |𝒞_k|` via `encodeColor (sp.colorSets k)`
   before recursing, and `combineColorings` maps the returned colors back via
   `decodeColor (sp.colorSets k)`.
3. **Termination**: the recursion is guarded by `(sp.colorSets k).card < μ ∧ subEdges G sp k ⊆ G.edges`
   so Lean's structural `termination_by μ` applies unconditionally; under `Lemma41Statement`, both
   conditions always hold since `|𝒞_k| ≤ μ / η < μ` and `subEdges G sp k ⊆ G.edges`. -/
def extendColoring {V E : Type*} [DecidableEq V] [DecidableEq E]
    (sparsify : SparsifyModel V E) (colorSmall : ColorSmallModel V E)
    (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (η : ℕ) :
    ColorExtendResult E :=
  if U = ∅ then
    ⟨χ, 1⟩
  else if μ ≤ 10 * η then
    let res := colorSmall G μ χ U
    ⟨res.coloring, 1 + res.steps⟩
  else if η < 10 then
    ⟨χ, 1⟩
  else
    let sp := sparsify G μ χ U η
    let recRes : Fin η → ColorExtendResult E := fun k =>
      if h : (sp.colorSets k).card < μ ∧ subEdges G sp k ⊆ G.edges then
        extendColoring sparsify colorSmall (subGraph G sp k h.2)
          (sp.colorSets k).card (subColoring sp k) (subUFans sp k) η
      else
        ⟨subColoring sp k, 1⟩
    let χ_star := combineColorings G sp (fun k => (recRes k).coloring)
    let splitSteps := 1 + 2 * G.edges.card + 3 * sp.ufans.card + η
    let recSteps := ∑ k : Fin η, (recRes k).steps
    ⟨χ_star, sp.steps + splitSteps + recSteps⟩
termination_by μ
decreasing_by exact h.1

/-! ### Unfolding lemmas for `extendColoring` -/

theorem extendColoring_empty {V E : Type*} [DecidableEq V] [DecidableEq E]
    (sparsify : SparsifyModel V E) (colorSmall : ColorSmallModel V E)
    (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ) (η : ℕ) :
    extendColoring sparsify colorSmall G μ χ ∅ η = ⟨χ, 1⟩ := by
  rw [extendColoring]
  simp

theorem extendColoring_base {V E : Type*} [DecidableEq V] [DecidableEq E]
    (sparsify : SparsifyModel V E) (colorSmall : ColorSmallModel V E)
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)} {η : ℕ}
    (hUne : U ≠ ∅) (hμ : μ ≤ 10 * η) :
    extendColoring sparsify colorSmall G μ χ U η =
      ⟨(colorSmall G μ χ U).coloring, 1 + (colorSmall G μ χ U).steps⟩ := by
  rw [extendColoring]
  simp [hUne, hμ]

/-! ### Depth-indexed postcondition `ExtendDepthPost` -/

/-- Depth-indexed postcondition of `Extend-Coloring` for one input `(G, μ, χ, U, η)` and one
result `res : ColorExtendResult E`, with step constants `K₁` (`Sparsify-Types`) and `K₂`
(`Color-Small`):
1. `res.coloring` extends `χ` to a subset `S ⊆ G.uncolored χ` of size at least
   `|U| / 100^{Depth(μ, η) + 1}`;
2. if `U = ∅`, `res.steps ≤ 1`;
3. if `U ≠ ∅` and `μ ≤ 10 * η`, `res.steps ≤ 1 + K₂ * (G.edges.card * μ ^ 2 + 1)`;
4. if `U ≠ ∅`, `res.steps ≤ max (2 * K₁ + 6) (2 * K₂ + 1) * G.edges.card * η ^ 4 *
   (Depth(μ, η) + 1)`. -/
def ExtendDepthPost {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (η : ℕ)
    (res : ColorExtendResult E) (K₁ K₂ : ℕ) : Prop :=
  (∃ S : Finset E, S ⊆ G.uncolored χ ∧ G.ExtendsTo μ χ res.coloring S ∧
    (U.card : ℝ) / (100 : ℝ) ^ (extendDepth μ η + 1) ≤ (S.card : ℝ)) ∧
  (U = ∅ → res.steps ≤ 1) ∧
  (U ≠ ∅ → μ ≤ 10 * η → res.steps ≤ 1 + K₂ * (G.edges.card * μ ^ 2 + 1)) ∧
  (U ≠ ∅ → res.steps ≤ max (2 * K₁ + 6) (2 * K₂ + 1) * G.edges.card * η ^ 4 *
    (extendDepth μ η + 1))

/-! ### Arithmetic helpers for the step bounds -/

private theorem base_steps_bound {K₁ K₂ m μ η : ℕ} (hm : 2 ≤ m) (hη : 10 ≤ η) (hμ : μ ≤ 10 * η)
    {steps : ℕ} (hsteps : steps ≤ K₂ * (m * μ ^ 2 + 1)) :
    1 + steps ≤ max (2 * K₁ + 6) (2 * K₂ + 1) * m * η ^ 4 * 1 := by
  have hη2 : 100 ≤ η ^ 2 := by nlinarith
  have hμ2 : μ ^ 2 ≤ η ^ 4 := by
    calc μ ^ 2 ≤ (10 * η) ^ 2 := Nat.pow_le_pow_left hμ 2
      _ = 100 * η ^ 2 := by ring
      _ ≤ η ^ 2 * η ^ 2 := Nat.mul_le_mul_right _ hη2
      _ = η ^ 4 := by ring
  have hη4_pos : 1 ≤ η ^ 4 := Nat.one_le_pow 4 η (by omega)
  have hmη4 : 1 ≤ m * η ^ 4 := Nat.mul_le_mul (by omega : 1 ≤ m) hη4_pos
  have hinner : m * μ ^ 2 + 1 ≤ 2 * (m * η ^ 4) := by
    have h1 : m * μ ^ 2 ≤ m * η ^ 4 := Nat.mul_le_mul_left m hμ2
    omega
  have hK : 2 * K₂ + 1 ≤ max (2 * K₁ + 6) (2 * K₂ + 1) := le_max_right _ _
  calc 1 + steps
      ≤ 1 + K₂ * (m * μ ^ 2 + 1) := Nat.add_le_add_left hsteps 1
    _ ≤ m * η ^ 4 + K₂ * (2 * (m * η ^ 4)) := Nat.add_le_add hmη4 (Nat.mul_le_mul_left K₂ hinner)
    _ = (2 * K₂ + 1) * (m * η ^ 4) := by ring
    _ ≤ max (2 * K₁ + 6) (2 * K₂ + 1) * (m * η ^ 4) := Nat.mul_le_mul_right _ hK
    _ = max (2 * K₁ + 6) (2 * K₂ + 1) * m * η ^ 4 * 1 := by ring

private theorem rec_overhead_bound {K₁ K₂ m u η : ℕ} (hm : 2 ≤ m) (hu : 2 * u ≤ m) (hη : 10 ≤ η)
    {spSteps : ℕ} (hsp : spSteps ≤ K₁ * (m * η ^ 4 + 1)) :
    spSteps + (1 + 2 * m + 3 * u + η) + η ≤ max (2 * K₁ + 6) (2 * K₂ + 1) * m * η ^ 4 := by
  have hη4_pos : 1 ≤ η ^ 4 := Nat.one_le_pow 4 η (by omega)
  have hη_le : η ≤ η ^ 4 := Nat.le_self_pow (by omega) η
  have hmη4 : 1 ≤ m * η ^ 4 := Nat.mul_le_mul (by omega : 1 ≤ m) hη4_pos
  have hsp2 : spSteps ≤ 2 * K₁ * (m * η ^ 4) := by
    calc spSteps ≤ K₁ * (m * η ^ 4 + 1) := hsp
      _ ≤ K₁ * (m * η ^ 4 + m * η ^ 4) := Nat.mul_le_mul_left K₁ (Nat.add_le_add_left hmη4 _)
      _ = 2 * K₁ * (m * η ^ 4) := by ring
  have h3u : 3 * u ≤ 2 * m := by omega
  have hover : 1 + 2 * m + 3 * u + η + η ≤ 6 * (m * η ^ 4) := by
    have h1 : 1 ≤ m * η ^ 4 := hmη4
    have h4m : 4 * m ≤ 4 * (m * η ^ 4) := by
      calc 4 * m = 4 * (m * 1) := by ring
        _ ≤ 4 * (m * η ^ 4) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left m hη4_pos)
    have h2η : 2 * η ≤ m * η ^ 4 := by
      calc 2 * η ≤ m * η := Nat.mul_le_mul_right η hm
        _ ≤ m * η ^ 4 := Nat.mul_le_mul_left m hη_le
    omega
  have hK : 2 * K₁ + 6 ≤ max (2 * K₁ + 6) (2 * K₂ + 1) := le_max_left _ _
  calc spSteps + (1 + 2 * m + 3 * u + η) + η
      ≤ 2 * K₁ * (m * η ^ 4) + 6 * (m * η ^ 4) := by omega
    _ = (2 * K₁ + 6) * (m * η ^ 4) := by ring
    _ ≤ max (2 * K₁ + 6) (2 * K₂ + 1) * (m * η ^ 4) := Nat.mul_le_mul_right _ hK
    _ = max (2 * K₁ + 6) (2 * K₂ + 1) * m * η ^ 4 := by ring

private theorem two_le_of_isSeparableUFans_ne_empty {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparableUFans G μ χ U) (hUne : U ≠ ∅) : 2 ≤ μ := by
  obtain ⟨f, hfU⟩ := Finset.nonempty_iff_ne_empty.mpr hUne
  have huf := hU.mem_ufan f hfU
  have hc := (EdgeGraph.mem_miss.mp huf.colorCenter_miss).1
  have hl := (EdgeGraph.mem_miss.mp huf.colorLeaf₁_miss).1
  have hne := huf.colorCenter_ne_leaf₁
  omega

private theorem log_two_ge_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

private theorem base_steps_real_bound {K₁ K₂ m μ η totalSteps : ℕ}
    (hη : 10 ≤ η) (hμ2 : 2 ≤ μ) (hμ : μ ≤ 10 * η)
    (hsteps : totalSteps ≤ 1 + K₂ * (m * μ ^ 2 + 1)) :
    (totalSteps : ℝ) ≤
      ((max (4 * K₁ + 12) (20 * K₂ + 2) : ℕ) : ℝ) *
        ((m : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) + 1) := by
  have hη_pos : (0 : ℝ) < (η : ℝ) := by positivity
  have hlogη_pos : 0 < Real.log (η : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < η))
  have hlogη_le : Real.log (η : ℝ) ≤ (η : ℝ) := by
    have := Real.log_le_sub_one_of_pos hη_pos
    linarith
  have hlogμ_ge : (1 : ℝ) / 2 ≤ Real.log (μ : ℝ) := by
    have h2μ : (2 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ2
    exact le_trans log_two_ge_half (Real.log_le_log (by norm_num) h2μ)
  have hquot_ge : (1 / 2 : ℝ) / (η : ℝ) ≤ Real.log (μ : ℝ) / Real.log (η : ℝ) := by
    calc (1 / 2 : ℝ) / (η : ℝ)
        ≤ (1 / 2 : ℝ) / Real.log (η : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hlogη_pos hlogη_le
      _ ≤ Real.log (μ : ℝ) / Real.log (η : ℝ) :=
          div_le_div_of_nonneg_right hlogμ_ge (le_of_lt hlogη_pos)
  have hη_ge10 : (10 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη
  have hμ_le : (μ : ℝ) ≤ 10 * (η : ℝ) := by exact_mod_cast hμ
  have hμ2_le : (μ : ℝ) ^ 2 ≤ 20 * ((η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ))) := by
    have h1 : (μ : ℝ) ^ 2 ≤ 100 * (η : ℝ) ^ 2 := by nlinarith
    have h2 : 100 * (η : ℝ) ^ 2 ≤ 20 * ((η : ℝ) ^ 4 * ((1 / 2 : ℝ) / (η : ℝ))) := by
      have hne : (η : ℝ) ≠ 0 := ne_of_gt hη_pos
      have hsimp : 20 * ((η : ℝ) ^ 4 * ((1 / 2 : ℝ) / (η : ℝ))) = 10 * (η : ℝ) ^ 3 := by
        field_simp [hne]
        ring
      rw [hsimp]
      nlinarith
    have h3 : 20 * ((η : ℝ) ^ 4 * ((1 / 2 : ℝ) / (η : ℝ))) ≤
        20 * ((η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ))) := by
      gcongr
    linarith
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hmμ2 : (m : ℝ) * (μ : ℝ) ^ 2 ≤
      20 * ((m : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ))) := by
    calc (m : ℝ) * (μ : ℝ) ^ 2
        ≤ (m : ℝ) * (20 * ((η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)))) :=
          mul_le_mul_of_nonneg_left hμ2_le hm_nonneg
      _ = 20 * ((m : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ))) := by ring
  have hsteps_r : (totalSteps : ℝ) ≤ 1 + (K₂ : ℝ) * ((m : ℝ) * (μ : ℝ) ^ 2 + 1) := by
    exact_mod_cast hsteps
  have hK_ge : ((20 * K₂ + 2 : ℕ) : ℝ) ≤ ((max (4 * K₁ + 12) (20 * K₂ + 2) : ℕ) : ℝ) := by
    exact_mod_cast le_max_right (4 * K₁ + 12) (20 * K₂ + 2)
  have hterm_nonneg : (0 : ℝ) ≤ (m : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) := by
    have : (0 : ℝ) ≤ Real.log (μ : ℝ) / Real.log (η : ℝ) :=
      div_nonneg (le_trans (by norm_num) hlogμ_ge) (le_of_lt hlogη_pos)
    positivity
  have hK₂_nonneg : (0 : ℝ) ≤ (K₂ : ℝ) := Nat.cast_nonneg K₂
  calc (totalSteps : ℝ)
      ≤ 1 + (K₂ : ℝ) * ((m : ℝ) * (μ : ℝ) ^ 2 + 1) := hsteps_r
    _ ≤ 1 + (K₂ : ℝ) * (20 * ((m : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ))) + 1) := by
        nlinarith
    _ = 20 * (K₂ : ℝ) * ((m : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ))) +
          ((K₂ : ℝ) + 1) := by ring
    _ ≤ (20 * (K₂ : ℝ) + 2) *
          ((m : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) + 1) := by nlinarith
    _ = ((20 * K₂ + 2 : ℕ) : ℝ) *
          ((m : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) + 1) := by
        push_cast; ring
    _ ≤ ((max (4 * K₁ + 12) (20 * K₂ + 2) : ℕ) : ℝ) *
          ((m : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) + 1) := by
        gcongr

/-! ### Converting `ExtendDepthPost` to `ExtendPost` -/

/-- Passing from the depth-indexed postcondition `ExtendDepthPost` to Lemma 4.3's `ExtendPost`
with step constant `max (4 * K₁ + 12) (20 * K₂ + 2)`. -/
theorem extendDepthPost_to_extendPost {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)} {η : ℕ}
    {res : ColorExtendResult E} {K₁ K₂ : ℕ}
    (hU : IsSeparableUFans G μ χ U) (hη : 10 ≤ η)
    (h : ExtendDepthPost G μ χ U η res K₁ K₂) :
    ExtendPost G μ χ U η res (max (4 * K₁ + 12) (20 * K₂ + 2)) := by
  obtain ⟨⟨S, hSuncol, hSext, hScard⟩, hstep_empty, hstep_base, hstep_ne⟩ := h
  refine ⟨⟨S, hSuncol, hSext, ?_⟩, ?_⟩
  · have hpow_le := pow_extendDepth_add_one_le_rpow (μ := μ) (by omega : 2 ≤ η)
    have hpow_pos : (0 : ℝ) < (100 : ℝ) ^ (extendDepth μ η + 1) := by positivity
    exact le_trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpow_pos hpow_le) hScard
  · set K := max (4 * K₁ + 12) (20 * K₂ + 2)
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast le_trans (by omega : 1 ≤ 20 * K₂ + 2) (le_max_right (4 * K₁ + 12) (20 * K₂ + 2))
    have hlogη_pos : 0 < Real.log (η : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < η))
    have hlogμ_nonneg : 0 ≤ Real.log (μ : ℝ) := by
      rcases eq_or_ne μ 0 with rfl | hμ0
      · simp
      · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hμ0)
    have hquot_nonneg : 0 ≤ Real.log (μ : ℝ) / Real.log (η : ℝ) :=
      div_nonneg hlogμ_nonneg (le_of_lt hlogη_pos)
    by_cases hUempty : U = ∅
    · have hle1 : (res.steps : ℝ) ≤ 1 := by exact_mod_cast hstep_empty hUempty
      have hterm_nonneg : 0 ≤ (G.edges.card : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) := by
        positivity
      nlinarith
    · by_cases hμ : μ ≤ 10 * η
      · have hμ2 : 2 ≤ μ := two_le_of_isSeparableUFans_ne_empty hU hUempty
        exact base_steps_real_bound (K₁ := K₁) hη hμ2 hμ (hstep_base hUempty hμ)
      · push Not at hμ
        have hle_r : (res.steps : ℝ) ≤
            ((max (2 * K₁ + 6) (2 * K₂ + 1) : ℕ) : ℝ) * (G.edges.card : ℝ) * (η : ℝ) ^ 4 *
              ((extendDepth μ η : ℝ) + 1) := by
          exact_mod_cast hstep_ne hUempty
        have h1_lt : (1 : ℝ) < Real.log (μ : ℝ) / Real.log (η : ℝ) := by
          rw [one_lt_div hlogη_pos]
          have hη_pos : (0 : ℝ) < (η : ℝ) := by positivity
          exact Real.log_lt_log hη_pos (by exact_mod_cast (by omega : η < μ))
        have hd_le : (extendDepth μ η : ℝ) + 1 ≤ 2 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) := by
          have := extendDepth_le_log_div (μ := μ) (by omega : 2 ≤ η)
          linarith
        have h2C_le_K : ((2 * max (2 * K₁ + 6) (2 * K₂ + 1) : ℕ) : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (by omega : 2 * max (2 * K₁ + 6) (2 * K₂ + 1) ≤ max (4 * K₁ + 12) (20 * K₂ + 2))
        have hnonneg : 0 ≤ ((max (2 * K₁ + 6) (2 * K₂ + 1) : ℕ) : ℝ) * (G.edges.card : ℝ) * (η : ℝ) ^ 4 := by
          positivity
        calc (res.steps : ℝ)
            ≤ ((max (2 * K₁ + 6) (2 * K₂ + 1) : ℕ) : ℝ) * (G.edges.card : ℝ) * (η : ℝ) ^ 4 *
                ((extendDepth μ η : ℝ) + 1) := hle_r
          _ ≤ ((max (2 * K₁ + 6) (2 * K₂ + 1) : ℕ) : ℝ) * (G.edges.card : ℝ) * (η : ℝ) ^ 4 *
                (2 * (Real.log (μ : ℝ) / Real.log (η : ℝ))) :=
              mul_le_mul_of_nonneg_left hd_le hnonneg
          _ = ((2 * max (2 * K₁ + 6) (2 * K₂ + 1) : ℕ) : ℝ) *
                ((G.edges.card : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ))) := by
              push_cast; ring
          _ ≤ (K : ℝ) * ((G.edges.card : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ))) := by
              have : 0 ≤ (G.edges.card : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) := by
                positivity
              exact mul_le_mul_of_nonneg_right h2C_le_K this
          _ ≤ (K : ℝ) * ((G.edges.card : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) + 1) := by
              nlinarith

/-! ### Result-based single-call case lemmas for `Extend-Coloring` -/

/-- From a result `sp` satisfying `SparsifyPost G μ χ U η sp K₁` in the recursive case
(`10 ≤ η`, `10 * η < μ`), every subproblem `k : Fin η` is a valid instance of `Extend-Coloring`
with strictly smaller palette size `|𝒞_k| < μ` and recursion depth at most `Depth(μ, η) - 1`. -/
theorem SparsifyPost.subproblem_valid {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)} {η : ℕ}
    {sp : SparsifyResult V E η} {K₁ : ℕ}
    (hη : 10 ≤ η) (hμ : 10 * η < μ) (hsp : SparsifyPost G μ χ U η sp K₁) (k : Fin η) :
    let hE := subEdges_subset_edges hsp.2.2.1 k
    (subGraph G sp k hE).IsPartialColoring (sp.colorSets k).card (subColoring sp k) ∧
    IsSeparableUFans (subGraph G sp k hE) (sp.colorSets k).card (subColoring sp k)
      (subUFans sp k) ∧
    (sp.colorSets k).card < μ ∧
    extendDepth (sp.colorSets k).card η ≤ extendDepth μ η - 1 := by
  obtain ⟨hχ_tilde, _, hU_tilde, _, hC_disj, hC_card, hU_types, _, _⟩ := hsp
  obtain ⟨hsub_valid, _, _, _⟩ := claim_7_1 hχ_tilde hU_tilde hC_disj hU_types
  obtain ⟨_, hχk, hUk, _⟩ := hsub_valid k
  have hdiv_lt : μ / η < μ := Nat.div_lt_self (by omega) (by omega)
  exact ⟨hχk, hUk, lt_of_le_of_lt (hC_card k) hdiv_lt,
    extendDepth_le_pred_of_le_div (by omega : 2 ≤ η) hμ (hC_card k)⟩

/-- **Case 1 (`U = ∅`)**: returning `⟨χ, 1⟩` immediately satisfies `ExtendDepthPost`. -/
theorem extendDepthPost_empty {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {η : ℕ} {K₁ K₂ : ℕ}
    (hχ : G.IsPartialColoring μ χ) :
    ExtendDepthPost G μ χ ∅ η ⟨χ, 1⟩ K₁ K₂ := by
  refine ⟨⟨∅, Finset.empty_subset _, ⟨hχ, fun _ h => absurd h (Finset.notMem_empty _),
    fun _ _ h => h⟩, ?_⟩, fun _ => le_rfl, fun h _ => absurd rfl h, fun h => absurd rfl h⟩
  simp

/-- **Case 2 (`U ≠ ∅`, `μ ≤ 10 * η`)**: any result `r` satisfying `ColorSmallPost G μ χ U r K₂`
gives `⟨r.coloring, 1 + r.steps⟩` satisfying `ExtendDepthPost G μ χ U η _ K₁ K₂`. -/
theorem extendDepthPost_base {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)} {η : ℕ}
    {r : ColorExtendResult E} {K₁ K₂ : ℕ}
    (hU : IsSeparableUFans G μ χ U) (hη : 10 ≤ η) (hUne : U ≠ ∅) (hμ : μ ≤ 10 * η)
    (hr : ColorSmallPost G μ χ U r K₂) :
    ExtendDepthPost G μ χ U η ⟨r.coloring, 1 + r.steps⟩ K₁ K₂ := by
  obtain ⟨⟨S, hSuncol, hSext, hScard⟩, hcs_steps⟩ := hr
  have hdepth0 : extendDepth μ η = 0 := extendDepth_eq_zero_of_le (by omega : 2 ≤ η) hμ
  have hm2 : 2 ≤ G.edges.card := by
    have hpos : 1 ≤ U.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hUne)
    have h2 := hU.toIsSeparable.two_mul_card_le_edges
    omega
  refine ⟨⟨S, hSuncol, hSext, ?_⟩, fun h => absurd h hUne, fun _ _ => ?_, fun _ => ?_⟩
  · rw [hdepth0, zero_add, pow_one]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 100)]
    have hcast : (U.card : ℝ) ≤ 100 * (S.card : ℝ) := by exact_mod_cast hScard
    linarith
  · exact Nat.add_le_add_left hcs_steps 1
  · rw [hdepth0, zero_add]
    exact base_steps_bound hm2 hη hμ hcs_steps

/-- **Case 3 (`U ≠ ∅`, `10 * η < μ`)**: for any result `sp` satisfying
`SparsifyPost G μ χ U η sp K₁` and any family of subproblem results `r : Fin η → ColorExtendResult E`
such that each `r k` satisfies `ExtendDepthPost` on subproblem `k`, the combined result
`⟨combineColorings G sp (fun k => (r k).coloring), sp.steps + (1 + 2 * m + 3 * |sp.ufans| + η) + ∑ k, (r k).steps⟩`
satisfies `ExtendDepthPost G μ χ U η _ K₁ K₂`. -/
theorem extendDepthPost_rec {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)} {η : ℕ}
    {sp : SparsifyResult V E η} {r : Fin η → ColorExtendResult E} {K₁ K₂ : ℕ}
    (hU : IsSeparableUFans G μ χ U) (hη : 10 ≤ η) (hUne : U ≠ ∅) (hμ : 10 * η < μ)
    (hsp : SparsifyPost G μ χ U η sp K₁)
    (hr : ∀ k : Fin η,
      ExtendDepthPost (subGraph G sp k (subEdges_subset_edges hsp.2.2.1 k))
        (sp.colorSets k).card (subColoring sp k) (subUFans sp k) η (r k) K₁ K₂) :
    ExtendDepthPost G μ χ U η
      ⟨combineColorings G sp (fun k => (r k).coloring),
        sp.steps + (1 + 2 * G.edges.card + 3 * sp.ufans.card + η) +
          ∑ k : Fin η, (r k).steps⟩ K₁ K₂ := by
  obtain ⟨hχ_tilde, huncol_eq, hU_tilde, hC_sub, hC_disj, hC_card, hU_types, hU_card,
    hsp_steps⟩ := hsp
  have hdepth_pos : 1 ≤ extendDepth μ η := extendDepth_pos_of_gt (by omega : 2 ≤ η) hμ
  obtain ⟨_, _, hsum_edges, hsum_ufans⟩ := claim_7_1 hχ_tilde hU_tilde hC_disj hU_types
  have hdepth_sub : ∀ k : Fin η, extendDepth (sp.colorSets k).card η ≤ extendDepth μ η - 1 :=
    fun k => extendDepth_le_pred_of_le_div (by omega : 2 ≤ η) hμ (hC_card k)
  -- Convert each subproblem's `ExtendDepthPost` to the parent depth `extendDepth μ η`.
  have hrec_k : ∀ k : Fin η,
      let hE := subEdges_subset_edges hU_tilde k
      (∃ S_k : Finset E, S_k ⊆ (subGraph G sp k hE).uncolored (subColoring sp k) ∧
        (subGraph G sp k hE).ExtendsTo (sp.colorSets k).card (subColoring sp k)
          (r k).coloring S_k ∧
        ((subUFans sp k).card : ℝ) / (100 : ℝ) ^ (extendDepth μ η) ≤ (S_k.card : ℝ)) ∧
      (r k).steps ≤ max (2 * K₁ + 6) (2 * K₂ + 1) * (subEdges G sp k).card * η ^ 4 *
        extendDepth μ η + 1 := by
    intro k
    obtain ⟨⟨S_k, hSk_uncol, hSk_ext, hSk_card⟩, hstep_empty, _, hstep_ne⟩ := hr k
    have hd_succ : extendDepth (sp.colorSets k).card η + 1 ≤ extendDepth μ η := by
      have := hdepth_sub k
      omega
    refine ⟨⟨S_k, hSk_uncol, hSk_ext, ?_⟩, ?_⟩
    · have hpow_le : (100 : ℝ) ^ (extendDepth (sp.colorSets k).card η + 1) ≤
          (100 : ℝ) ^ (extendDepth μ η) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 100) hd_succ
      have hpow_pos : (0 : ℝ) < (100 : ℝ) ^ (extendDepth (sp.colorSets k).card η + 1) := by
        positivity
      exact le_trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpow_pos hpow_le) hSk_card
    · by_cases hk_empty : subUFans sp k = ∅
      · exact le_trans (hstep_empty hk_empty) (Nat.le_add_left 1 _)
      · have hle := hstep_ne hk_empty
        have hle' : max (2 * K₁ + 6) (2 * K₂ + 1) * (subEdges G sp k).card * η ^ 4 *
            (extendDepth (sp.colorSets k).card η + 1) ≤
            max (2 * K₁ + 6) (2 * K₂ + 1) * (subEdges G sp k).card * η ^ 4 *
              extendDepth μ η :=
          Nat.mul_le_mul_left _ hd_succ
        exact le_trans (le_trans hle hle') (Nat.le_succ _)
  -- Combine the per-subproblem newly colored sets `S_k`.
  let S_sub : Fin η → Finset E := fun k => (hrec_k k).1.choose
  have hS_sub : ∀ k : Fin η,
      S_sub k ⊆ (subGraph G sp k (subEdges_subset_edges hU_tilde k)).uncolored
        (subColoring sp k) ∧
      (subGraph G sp k (subEdges_subset_edges hU_tilde k)).ExtendsTo (sp.colorSets k).card
        (subColoring sp k) (r k).coloring (S_sub k) ∧
      ((subUFans sp k).card : ℝ) / (100 : ℝ) ^ (extendDepth μ η) ≤ ((S_sub k).card : ℝ) :=
    fun k => (hrec_k k).1.choose_spec
  obtain ⟨hS_uncol, hS_ext, hS_card⟩ :=
    combineColorings_extends hχ_tilde huncol_eq hU_tilde hC_sub hC_disj
      (fun k => ⟨(hS_sub k).1, (hS_sub k).2.1⟩)
  refine ⟨⟨Finset.univ.biUnion S_sub, hS_uncol, hS_ext, ?_⟩, fun h => absurd h hUne,
    fun _ hle => absurd hle (not_le.mpr hμ), fun _ => ?_⟩
  · -- Count bound: `|U| / 100^{Depth(μ, η) + 1} ≤ |S|`.
    have h100_pos : (0 : ℝ) < (100 : ℝ) ^ (extendDepth μ η) := by positivity
    have hU_div : (U.card : ℝ) / 100 ≤ (sp.ufans.card : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 100)]
      have : (U.card : ℝ) ≤ 100 * (sp.ufans.card : ℝ) := by exact_mod_cast hU_card
      linarith
    have hsum_ufans_r : (sp.ufans.card : ℝ) = ∑ k : Fin η, ((subUFans sp k).card : ℝ) := by
      exact_mod_cast hsum_ufans.symm
    have hsum_S_r : ((Finset.univ.biUnion S_sub).card : ℝ) =
        ∑ k : Fin η, ((S_sub k).card : ℝ) := by
      exact_mod_cast hS_card
    calc (U.card : ℝ) / (100 : ℝ) ^ (extendDepth μ η + 1)
        = ((U.card : ℝ) / 100) / (100 : ℝ) ^ (extendDepth μ η) := by
            rw [pow_succ, div_div, mul_comm]
      _ ≤ (sp.ufans.card : ℝ) / (100 : ℝ) ^ (extendDepth μ η) :=
            div_le_div_of_nonneg_right hU_div (le_of_lt h100_pos)
      _ = (∑ k : Fin η, ((subUFans sp k).card : ℝ)) / (100 : ℝ) ^ (extendDepth μ η) := by
            rw [hsum_ufans_r]
      _ = ∑ k : Fin η, ((subUFans sp k).card : ℝ) / (100 : ℝ) ^ (extendDepth μ η) := by
            simp_rw [div_eq_mul_inv]
            exact Finset.sum_mul Finset.univ _ _
      _ ≤ ∑ k : Fin η, ((S_sub k).card : ℝ) :=
            Finset.sum_le_sum fun k _ => (hS_sub k).2.2
      _ = ((Finset.univ.biUnion S_sub).card : ℝ) := hsum_S_r.symm
  · -- Step bound: `sp.steps + splitSteps + ∑_k (r k).steps ≤ C * m * η^4 * (Depth + 1)`.
    let C := max (2 * K₁ + 6) (2 * K₂ + 1)
    have hsum_rec : ∑ k : Fin η, (r k).steps ≤
        C * G.edges.card * η ^ 4 * extendDepth μ η + η := by
      calc ∑ k : Fin η, (r k).steps
          ≤ ∑ k : Fin η, (C * (subEdges G sp k).card * η ^ 4 * extendDepth μ η + 1) :=
            Finset.sum_le_sum fun k _ => (hrec_k k).2
        _ = (∑ k : Fin η, C * (subEdges G sp k).card * η ^ 4 * extendDepth μ η) +
              ∑ _k : Fin η, 1 := Finset.sum_add_distrib
        _ = (∑ k : Fin η, (subEdges G sp k).card) * (C * η ^ 4 * extendDepth μ η) + η := by
            congr 1
            · rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              ring
            · simp
        _ ≤ G.edges.card * (C * η ^ 4 * extendDepth μ η) + η :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hsum_edges) η
        _ = C * G.edges.card * η ^ 4 * extendDepth μ η + η := by ring
    have hm2 : 2 ≤ G.edges.card := by
      have hpos : 1 ≤ U.card :=
        Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hUne)
      have h2 := hU.toIsSeparable.two_mul_card_le_edges
      omega
    have hu2 : 2 * sp.ufans.card ≤ G.edges.card := hU_tilde.toIsSeparable.two_mul_card_le_edges
    have hover := rec_overhead_bound (K₂ := K₂) hm2 hu2 hη hsp_steps
    calc sp.steps + (1 + 2 * G.edges.card + 3 * sp.ufans.card + η) +
          ∑ k : Fin η, (r k).steps
        ≤ sp.steps + (1 + 2 * G.edges.card + 3 * sp.ufans.card + η) +
          (C * G.edges.card * η ^ 4 * extendDepth μ η + η) :=
          Nat.add_le_add_left hsum_rec _
      _ = (sp.steps + (1 + 2 * G.edges.card + 3 * sp.ufans.card + η) + η) +
          C * G.edges.card * η ^ 4 * extendDepth μ η := by omega
      _ ≤ C * G.edges.card * η ^ 4 + C * G.edges.card * η ^ 4 * extendDepth μ η :=
          Nat.add_le_add_right hover _
      _ = C * G.edges.card * η ^ 4 * (extendDepth μ η + 1) := by ring

/-! ### Main induction on `Depth(μ, η)` and Lemma 4.3 (`lemma_4_3`) -/

/-- **Induction on `Depth(μ, η)`** (Section 7.2, `extend.tex:46–84`):
For every recursion depth bound `L : ℕ` and every valid instance `(G, μ, χ, U, η)` with `10 ≤ η`
and `extendDepth μ η ≤ L`, `extendColoring sparsify colorSmall G μ χ U η` satisfies
`ExtendDepthPost G μ χ U η _ K₁ K₂`. Proved by induction on `L` from the three result-based case
lemmas `extendDepthPost_empty`, `extendDepthPost_base`, and `extendDepthPost_rec`.

Note: In `extend.tex:73–78`, the inductive step writes `|Ũ_k| · 100^{-L}` where the induction
hypothesis for `Depth ≤ L` gives `|Ũ_k| · 100^{-(L + 1)}`; summing gives
`|U| · 100^{-(L + 2)} = |U| · 100^{-(Depth(μ, η) + 1)}`, matching the stated induction invariant
and Lemma 4.3. -/
theorem extendColoring_spec_of_depth {V E : Type*} [DecidableEq V] [DecidableEq E]
    {sparsify : SparsifyModel V E} {K₁ : ℕ} (h41 : Lemma41Statement sparsify K₁)
    {colorSmall : ColorSmallModel V E} {K₂ : ℕ} (h42 : Lemma42Statement colorSmall K₂)
    (L : ℕ) :
    ∀ (G : EdgeGraph V E) (μ : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (η : ℕ),
      G.IsPartialColoring μ χ →
      IsSeparableUFans G μ χ U →
      10 ≤ η →
      extendDepth μ η ≤ L →
      ExtendDepthPost G μ χ U η (extendColoring sparsify colorSmall G μ χ U η) K₁ K₂ := by
  induction L with
  | zero =>
    intro G μ χ U η hχ hU hη hL
    by_cases hUempty : U = ∅
    · subst hUempty
      rw [extendColoring_empty]
      exact extendDepthPost_empty hχ
    · have hμ : μ ≤ 10 * η := by
        by_contra hgt
        push Not at hgt
        have hpos := extendDepth_pos_of_gt (by omega : 2 ≤ η) hgt
        omega
      rw [extendColoring_base sparsify colorSmall hUempty hμ]
      exact extendDepthPost_base hU hη hUempty hμ (h42 G μ χ U hχ hU)
  | succ L ih =>
    intro G μ χ U η hχ hU hη hL
    by_cases hUempty : U = ∅
    · subst hUempty
      rw [extendColoring_empty]
      exact extendDepthPost_empty hχ
    · by_cases hμ : μ ≤ 10 * η
      · rw [extendColoring_base sparsify colorSmall hUempty hμ]
        exact extendDepthPost_base hU hη hUempty hμ (h42 G μ χ U hχ hU)
      · push Not at hμ
        have hη_not_lt : ¬ η < 10 := by omega
        let sp := sparsify G μ χ U η
        have hsp : SparsifyPost G μ χ U η sp K₁ := h41 G μ χ U η hχ hU hη (by omega)
        have hvalid := fun k => hsp.subproblem_valid hη hμ k
        let recRes : Fin η → ColorExtendResult E := fun k =>
          extendColoring sparsify colorSmall (subGraph G sp k (subEdges_subset_edges hsp.2.2.1 k))
            (sp.colorSets k).card (subColoring sp k) (subUFans sp k) η
        have hrec_eq : extendColoring sparsify colorSmall G μ χ U η =
            ⟨combineColorings G sp (fun k => (recRes k).coloring),
              sp.steps + (1 + 2 * G.edges.card + 3 * sp.ufans.card + η) +
                ∑ k : Fin η, (recRes k).steps⟩ := by
          conv_lhs => rw [extendColoring]
          simp only [hUempty, ↓reduceIte, not_le.mpr hμ, hη_not_lt]
          have hfn : ∀ k : Fin η,
              (if h : (sp.colorSets k).card < μ ∧ subEdges G sp k ⊆ G.edges then
                extendColoring sparsify colorSmall (subGraph G sp k h.2)
                  (sp.colorSets k).card (subColoring sp k) (subUFans sp k) η
              else ⟨subColoring sp k, 1⟩) = recRes k := fun k =>
            dite_eq_left_of_eq_true (eq_true ⟨(hvalid k).2.2.1, subEdges_subset_edges hsp.2.2.1 k⟩)
          dsimp only [sp] at hfn ⊢
          simp only [hfn]
        rw [hrec_eq]
        exact extendDepthPost_rec hU hη hUempty hμ hsp fun k =>
          ih (subGraph G sp k (subEdges_subset_edges hsp.2.2.1 k)) (sp.colorSets k).card
            (subColoring sp k) (subUFans sp k) η (hvalid k).1 (hvalid k).2.1 hη
            (by have := (hvalid k).2.2.2; omega)

/-- **Lemma 4.3 (`Extend-Coloring`, Section 4 & Section 7, `lem:extend`):**
Given models `sparsify` satisfying Lemma 4.1 (`Lemma41Statement sparsify K₁`) and `colorSmall`
satisfying Lemma 4.2 (`Lemma42Statement colorSmall K₂`), the recursive algorithm
`extendColoring sparsify colorSmall` satisfies `Lemma43Statement` with constant
`K = max (4 * K₁ + 12) (20 * K₂ + 2)`:
- for every graph `G`, partial `μ`-coloring `χ`, separable collection `U` of `λ = |U|` u-fans, and
  integer `η ≥ 10`, it extends `χ` to at least `λ / 100^{(log μ / log η) + 1}` uncolored edges;
- its step count is at most `K * (m * η ^ 4 * (Real.log μ / Real.log η) + 1)`. -/
theorem lemma_4_3 {V E : Type*} [DecidableEq V] [DecidableEq E]
    {sparsify : SparsifyModel V E} {K₁ : ℕ} (h41 : Lemma41Statement sparsify K₁)
    {colorSmall : ColorSmallModel V E} {K₂ : ℕ} (h42 : Lemma42Statement colorSmall K₂) :
    Lemma43Statement (extendColoring sparsify colorSmall) (max (4 * K₁ + 12) (20 * K₂ + 2)) :=
  fun G μ χ U η hχ hU hη =>
    extendDepthPost_to_extendPost hU hη
      (extendColoring_spec_of_depth h41 h42 (extendDepth μ η) G μ χ U η hχ hU hη le_rfl)

/-! ### Non-vacuity of `lemma_4_3` -/

/-- Non-vacuity witness for `lemma_4_3`: on `V = Fin 3, E = Fin 2`, there exist concrete models
`sparsify` and `colorSmall` satisfying `Lemma41Statement` and `Lemma42Statement` simultaneously,
together with a concrete graph `G`, partial `200`-coloring `χ`, and non-empty separable collection
`U` of `1` u-fan on which `extendColoring` takes the recursive branch (`μ = 200 > 10 * 10`) and
extends `χ` to a newly colored edge. -/
theorem lemma_4_3_nonvacuous :
    ∃ (sparsify : SparsifyModel (Fin 3) (Fin 2)) (colorSmall : ColorSmallModel (Fin 3) (Fin 2)),
      Lemma41Statement sparsify 1 ∧
      Lemma42Statement colorSmall 1 ∧
      ∃ (G : EdgeGraph (Fin 3) (Fin 2)) (χ : Fin 2 → Option ℕ) (U : Finset (UFan3 (Fin 3) (Fin 2))),
        G.IsPartialColoring 200 χ ∧
        IsSeparableUFans G 200 χ U ∧
        U.card = 1 ∧
        ((G.uncolored (extendColoring sparsify colorSmall G 200 χ U 10).coloring).card <
          (G.uncolored χ).card) := by
  classical
  -- On `E = Fin 2`, every graph has at most `2` edges, so every separable collection has `|U| ≤ 1`.
  let sparsify : SparsifyModel (Fin 3) (Fin 2) := fun _G _μ χ U η =>
    if h : U.Nonempty then
      let f := h.choose
      ⟨χ, U, fun k => if k.1 = 0 then f.type else ∅, 0⟩
    else
      ⟨χ, ∅, fun _ => ∅, 0⟩
  let colorSmall : ColorSmallModel (Fin 3) (Fin 2) := fun G μ χ U =>
    if h : U.Nonempty then
      ⟨activateUFan3 G μ χ h.choose, 0⟩
    else
      ⟨χ, 0⟩
  have h41 : Lemma41Statement sparsify 1 := by
    intro G μ χ U η hχ hU hη hημ
    have hcard_le_one : U.card ≤ 1 := by
      have h2 := hU.toIsSeparable.two_mul_card_le_edges
      have hm : G.edges.card ≤ 2 := by
        simpa using Finset.card_le_univ G.edges
      omega
    by_cases hne : U.Nonempty
    · have hU_eq : U = {hne.choose} :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hne.choose_spec, fun _ hx => Finset.card_le_one.mp hcard_le_one _ hx _ hne.choose_spec⟩
      have hfU : hne.choose ∈ U := hne.choose_spec
      have huf : IsUFan G μ χ hne.choose := hU.mem_ufan _ hfU
      dsimp only [sparsify]
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      refine ⟨hχ, fun _ _ => Iff.rfl, hU, ?_, ?_, ?_, ?_, by dsimp only; omega, Nat.zero_le _⟩
      · intro k
        dsimp only
        split_ifs
        · intro c hc
          rw [huf.type_eq, Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl
          · exact Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp huf.colorCenter_miss).1
          · exact Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp huf.colorLeaf₁_miss).1
        · exact Finset.empty_subset _
      · intro k₁ k₂ hne_k
        dsimp only
        by_cases h1 : k₁.1 = 0
        · have h2 : k₂.1 ≠ 0 := fun h2 => hne_k (Fin.ext (h1.trans h2.symm))
          simp [h1, h2]
        · simp [h1]
      · intro k
        dsimp only
        split_ifs
        · rw [huf.card_type_eq_two]
          exact (Nat.le_div_iff_mul_le (by omega : 0 < η)).mpr (by omega)
        · simp
      · intro f hf
        have hfeq : f = hne.choose := Finset.mem_singleton.mp (hU_eq ▸ hf)
        subst hfeq
        refine ⟨⟨0, by omega⟩, ?_⟩
        dsimp only
        simp only [↓reduceIte]
        exact huf.type_mem_colorTypes_self_iff.mpr (Finset.Subset.refl _)
    · have hUempty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hUempty
      dsimp only [sparsify]
      rw [dite_eq_right_of_eq_false (eq_false hne)]
      refine ⟨hχ, fun _ _ => Iff.rfl, IsSeparableUFans.empty G μ χ,
        fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _,
        fun _ => by simp, fun _ h => absurd h (Finset.notMem_empty _), by simp, Nat.zero_le _⟩
  have h42 : Lemma42Statement colorSmall 1 := by
    intro G μ χ U hχ hU
    have hcard_le_one : U.card ≤ 1 := by
      have h2 := hU.toIsSeparable.two_mul_card_le_edges
      have hm : G.edges.card ≤ 2 := by
        simpa using Finset.card_le_univ G.edges
      omega
    by_cases hne : U.Nonempty
    · dsimp only [colorSmall]
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      have huf := hU.mem_ufan _ hne.choose_spec
      refine ⟨⟨{activateUFan3Edge G μ χ hne.choose},
        Finset.singleton_subset_iff.mpr huf.toIsDamagedUFan.activateUFan3Edge_mem_uncolored,
        activateUFan3_extends_chosen hχ huf, by simp; omega⟩, Nat.zero_le _⟩
    · have hUempty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hUempty
      dsimp only [colorSmall]
      rw [dite_eq_right_of_eq_false (eq_false hne)]
      refine ⟨⟨∅, Finset.empty_subset _, ⟨hχ, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ _ h => h⟩, by simp⟩, Nat.zero_le _⟩
  refine ⟨sparsify, colorSmall, h41, h42, ?_⟩
  -- Concrete 2-edge star on `Fin 3` with center `0`, leaves `1, 2`, empty coloring, 1 u-fan.
  let G : EdgeGraph (Fin 3) (Fin 2) :=
    ⟨Finset.univ, fun e => if e.1 = 0 then s((0 : Fin 3), 1) else s((0 : Fin 3), 2),
      fun e _ => by fin_cases e <;> decide⟩
  let χ : Fin 2 → Option ℕ := fun _ => none
  let f : UFan3 (Fin 3) (Fin 2) := ⟨0, 1, 2, 0, 1, 1, 2, 2⟩
  have hχ : G.IsPartialColoring 200 χ := ⟨fun _ _ _ h => by simp [χ] at h,
    fun _ _ _ _ _ _ _ h => by simp [χ] at h⟩
  have hmiss : ∀ (x : Fin 3) (c : ℕ), 1 ≤ c → c ≤ 200 → c ∈ G.miss 200 χ x := by
    intro x c h1 h2
    exact EdgeGraph.mem_miss.mpr ⟨⟨h1, h2⟩, fun _ _ _ h => by simp [χ] at h⟩
  have hf : IsUFan G 200 χ f :=
    ⟨⟨by decide, by decide, by decide, Finset.mem_univ _, by decide, rfl,
      Finset.mem_univ _, by decide, rfl,
      hmiss 0 1 (by omega) (by omega),
      hmiss 1 2 (by omega) (by omega),
      hmiss 2 2 (by omega) (by omega)⟩, by decide, rfl⟩
  have hU : IsSeparableUFans G 200 χ {f} :=
    ⟨⟨fun g hg => (Finset.mem_singleton.mp hg ▸ hf).toIsDamagedUFan,
      fun g₁ hg₁ g₂ hg₂ hne => absurd
        ((Finset.mem_singleton.mp hg₁).trans (Finset.mem_singleton.mp hg₂).symm) hne,
      fun _ g₁ hg₁ g₂ hg₂ _ _ _ =>
        (Finset.mem_singleton.mp hg₁).trans (Finset.mem_singleton.mp hg₂).symm⟩,
     fun g hg => Finset.mem_singleton.mp hg ▸ hf⟩
  obtain ⟨⟨S, hSuncol, hSext, hScard⟩, _⟩ := lemma_4_3 h41 h42 G 200 χ {f} 10 hχ hU (by omega)
  have hSpos : 0 < S.card := by
    by_contra h0
    have hS0 : S.card = 0 := by omega
    rw [Finset.card_singleton, Nat.cast_one, hS0, Nat.cast_zero] at hScard
    have hpos : (0 : ℝ) < 1 / (100 : ℝ) ^ (Real.log (200 : ℝ) / Real.log (10 : ℝ) + 1) := by
      positivity
    linarith
  have hle := ExtendsTo.card_le_sub_uncolored hSuncol hSext
  have huncol_sub := hSext.uncolored_subset
  have hle_uncol : (G.uncolored (extendColoring sparsify colorSmall G 200 χ {f} 10).coloring).card ≤
      (G.uncolored χ).card :=
    le_trans (Finset.card_le_card huncol_sub) (Finset.card_le_card Finset.sdiff_subset)
  exact ⟨G, χ, {f}, hχ, hU, Finset.card_singleton f, by omega⟩

end VizingDet
