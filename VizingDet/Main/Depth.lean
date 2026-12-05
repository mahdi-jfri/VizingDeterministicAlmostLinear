module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

/-!
# Recursion depth `Depth(μ, η)` for `Extend-Coloring` (Section 7.2)

This file formalizes `Depth(μ, η) := max(⌈log_η(μ / (10 η))⌉, 0)` from Section 7.2 (`extend.tex`,
lines 46–48) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2):

* `extendDepth μ η`: defined directly via `Nat.ceil (Real.log (μ / (10 * η)) / Real.log η)`
  (since `Nat.ceil` maps non-positive reals to `0`, this equals `max(⌈log_η(μ / (10 η))⌉, 0)`).
* `extendDepth_eq_zero_of_le`, `extendDepth_pos_of_gt`, `extendDepth_mono`: basic properties.
* `extendDepth_div_le_pred` and `extendDepth_le_pred_of_le_div`: when `10 ≤ η` and `10 * η < μ`,
  any `μ' ≤ μ / η` (such as `|𝒞_k|` from Lemma 4.1) satisfies
  `extendDepth μ' η ≤ extendDepth μ η - 1`.
* `extendDepth_lt_log_div`, `extendDepth_le_log_div`, and `extendDepth_add_one_le_log_div_add_one`:
  `extendDepth μ η + 1 ≤ Real.log μ / Real.log η + 1` for all `μ : ℕ` and `η ≥ 10`.
  (The paper writes the weaker `Depth(μ, η) ≤ log μ / log η + 1`, whereas the proof of Lemma 4.3
  uses `Depth(μ, η) + 1 ≤ log μ / log η + 1`, which holds because `⌈log_η(μ / (10 η))⌉ < log_η μ`
  whenever `μ > 10 η`.)
* `extendDepth_le_natLog`: `extendDepth μ η ≤ Nat.log η μ`, linking the induction depth to the
  discrete step bound of Lemma 4.3.
* `pow_extendDepth_add_one_le_rpow`: `(100 : ℝ) ^ (extendDepth μ η + 1) ≤ 100 ^ (log μ / log η + 1)`.
-/

@[expose] public section

namespace VizingDet

/-- **Recursion depth** `Depth(μ, η) := max(⌈log_η(μ / (10 η))⌉, 0)` (Section 7.2, `extend.tex:46`).
Since `Nat.ceil x = 0` for all `x ≤ 0`, `Nat.ceil (Real.log (μ / (10 η)) / Real.log η)` agrees with
`max(⌈log_η(μ / (10 η))⌉, 0)` for all `μ : ℕ` and `η ≥ 2`. -/
noncomputable def extendDepth (μ η : ℕ) : ℕ :=
  Nat.ceil (Real.log ((μ : ℝ) / (10 * (η : ℝ))) / Real.log (η : ℝ))

private theorem log_eta_pos {η : ℕ} (hη : 2 ≤ η) : 0 < Real.log (η : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < η))

/-- When `μ ≤ 10 * η` (base case of `Extend-Coloring`), `Depth(μ, η) = 0`. -/
theorem extendDepth_eq_zero_of_le {μ η : ℕ} (hη : 2 ≤ η) (hμ : μ ≤ 10 * η) :
    extendDepth μ η = 0 := by
  unfold extendDepth
  rw [Nat.ceil_eq_zero]
  have hlogη : 0 < Real.log (η : ℝ) := log_eta_pos hη
  refine div_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt hlogη)
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp
  · have hpos : (0 : ℝ) < (μ : ℝ) / (10 * (η : ℝ)) := by
      positivity
    have hle : (μ : ℝ) / (10 * (η : ℝ)) ≤ 1 := by
      have h10η : (0 : ℝ) < 10 * (η : ℝ) := by positivity
      rw [div_le_one h10η]
      exact_mod_cast hμ
    exact Real.log_nonpos (le_of_lt hpos) hle

/-- When `μ > 10 * η` (recursive case of `Extend-Coloring`), `Depth(μ, η) > 0`. -/
theorem extendDepth_pos_of_gt {μ η : ℕ} (hη : 2 ≤ η) (hμ : 10 * η < μ) :
    0 < extendDepth μ η := by
  unfold extendDepth
  rw [Nat.ceil_pos]
  have hlogη : 0 < Real.log (η : ℝ) := log_eta_pos hη
  have h10η : (0 : ℝ) < 10 * (η : ℝ) := by positivity
  have hgt : (1 : ℝ) < (μ : ℝ) / (10 * (η : ℝ)) := by
    rw [one_lt_div h10η]
    exact_mod_cast hμ
  exact div_pos (Real.log_pos hgt) hlogη

/-- `Depth(μ, η)` is monotone in `μ`. -/
theorem extendDepth_mono {μ₁ μ₂ η : ℕ} (hη : 2 ≤ η) (hle : μ₁ ≤ μ₂) :
    extendDepth μ₁ η ≤ extendDepth μ₂ η := by
  rcases eq_or_ne μ₁ 0 with rfl | hμ₁
  · rw [extendDepth_eq_zero_of_le hη (Nat.zero_le _)]
    exact Nat.zero_le _
  · unfold extendDepth
    have hlogη : 0 < Real.log (η : ℝ) := log_eta_pos hη
    have h10η : (0 : ℝ) < 10 * (η : ℝ) := by positivity
    have hpos₁ : (0 : ℝ) < (μ₁ : ℝ) / (10 * (η : ℝ)) := by
      have : (0 : ℝ) < (μ₁ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hμ₁
      exact div_pos this h10η
    have hdiv_le : (μ₁ : ℝ) / (10 * (η : ℝ)) ≤ (μ₂ : ℝ) / (10 * (η : ℝ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt h10η)
    have hlog_le : Real.log ((μ₁ : ℝ) / (10 * (η : ℝ))) ≤ Real.log ((μ₂ : ℝ) / (10 * (η : ℝ))) :=
      Real.log_le_log hpos₁ hdiv_le
    exact Nat.ceil_mono (div_le_div_of_nonneg_right hlog_le (le_of_lt hlogη))

/-- In the recursive case `μ > 10 * η`, dividing `μ` by `η` decreases `Depth(μ, η)` by at least `1`. -/
theorem extendDepth_div_le_pred {μ η : ℕ} (hη : 2 ≤ η) (hμ : 10 * η < μ) :
    extendDepth (μ / η) η ≤ extendDepth μ η - 1 := by
  by_cases hbase : μ / η ≤ 10 * η
  · rw [extendDepth_eq_zero_of_le hη hbase]
    exact Nat.zero_le _
  · push Not at hbase
    have hpos_depth : 1 ≤ extendDepth μ η := extendDepth_pos_of_gt hη hμ
    have hlogη : 0 < Real.log (η : ℝ) := log_eta_pos hη
    have hη_pos : (0 : ℝ) < (η : ℝ) := by positivity
    have h10η_pos : (0 : ℝ) < 10 * (η : ℝ) := by positivity
    have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : 0 < μ)
    have hdiv_pos : (0 : ℝ) < ((μ / η : ℕ) : ℝ) / (10 * (η : ℝ)) := by
      have : (0 : ℝ) < ((μ / η : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < μ / η)
      exact div_pos this h10η_pos
    have hcast_div : ((μ / η : ℕ) : ℝ) ≤ (μ : ℝ) / (η : ℝ) := Nat.cast_div_le
    have hfrac_le : ((μ / η : ℕ) : ℝ) / (10 * (η : ℝ)) ≤ ((μ : ℝ) / (10 * (η : ℝ))) / (η : ℝ) := by
      calc ((μ / η : ℕ) : ℝ) / (10 * (η : ℝ))
          ≤ ((μ : ℝ) / (η : ℝ)) / (10 * (η : ℝ)) :=
            div_le_div_of_nonneg_right hcast_div (le_of_lt h10η_pos)
        _ = ((μ : ℝ) / (10 * (η : ℝ))) / (η : ℝ) := by ring
    have hlog_le : Real.log (((μ / η : ℕ) : ℝ) / (10 * (η : ℝ))) ≤
        Real.log ((μ : ℝ) / (10 * (η : ℝ))) - Real.log (η : ℝ) := by
      calc Real.log (((μ / η : ℕ) : ℝ) / (10 * (η : ℝ)))
          ≤ Real.log (((μ : ℝ) / (10 * (η : ℝ))) / (η : ℝ)) := Real.log_le_log hdiv_pos hfrac_le
        _ = Real.log ((μ : ℝ) / (10 * (η : ℝ))) - Real.log (η : ℝ) :=
            Real.log_div (ne_of_gt (div_pos hμ_pos h10η_pos)) (ne_of_gt hη_pos)
    have hquot_le : Real.log (((μ / η : ℕ) : ℝ) / (10 * (η : ℝ))) / Real.log (η : ℝ) ≤
        Real.log ((μ : ℝ) / (10 * (η : ℝ))) / Real.log (η : ℝ) - 1 := by
      have hne : Real.log (η : ℝ) ≠ 0 := ne_of_gt hlogη
      calc Real.log (((μ / η : ℕ) : ℝ) / (10 * (η : ℝ))) / Real.log (η : ℝ)
          ≤ (Real.log ((μ : ℝ) / (10 * (η : ℝ))) - Real.log (η : ℝ)) / Real.log (η : ℝ) :=
            div_le_div_of_nonneg_right hlog_le (le_of_lt hlogη)
        _ = Real.log ((μ : ℝ) / (10 * (η : ℝ))) / Real.log (η : ℝ) - 1 := by
            rw [sub_div, div_self hne]
    have hceil : Real.log ((μ : ℝ) / (10 * (η : ℝ))) / Real.log (η : ℝ) ≤
        (extendDepth μ η : ℝ) := Nat.le_ceil _
    have hsub_cast : (extendDepth μ η : ℝ) - 1 = ((extendDepth μ η - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hpos_depth, Nat.cast_one]
    show Nat.ceil _ ≤ extendDepth μ η - 1
    rw [Nat.ceil_le]
    linarith

/-- For any subproblem palette size `μ' ≤ μ / η` (such as `|𝒞_k|` from Lemma 4.1) in the recursive
case `μ > 10 * η`, `Depth(μ', η) ≤ Depth(μ, η) - 1`. -/
theorem extendDepth_le_pred_of_le_div {μ μ' η : ℕ} (hη : 2 ≤ η) (hμ : 10 * η < μ)
    (hμ' : μ' ≤ μ / η) : extendDepth μ' η ≤ extendDepth μ η - 1 :=
  le_trans (extendDepth_mono hη hμ') (extendDepth_div_le_pred hη hμ)

/-- Strict upper bound in the recursive case: when `10 * η < μ` and `η ≥ 2`,
`Depth(μ, η) < log μ / log η` (since `⌈log_η(μ / (10 η))⌉ < log_η(μ / (10 η)) + 1 = log_η μ - log_η 10`). -/
theorem extendDepth_lt_log_div {μ η : ℕ} (hη : 2 ≤ η) (hμ : 10 * η < μ) :
    (extendDepth μ η : ℝ) < Real.log (μ : ℝ) / Real.log (η : ℝ) := by
  have hlogη : 0 < Real.log (η : ℝ) := log_eta_pos hη
  have hlog10 : 0 < Real.log (10 : ℝ) := Real.log_pos (by norm_num)
  have hη_pos : (0 : ℝ) < (η : ℝ) := by positivity
  have h10η_pos : (0 : ℝ) < 10 * (η : ℝ) := by positivity
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : 0 < μ)
  have hgt : (1 : ℝ) < (μ : ℝ) / (10 * (η : ℝ)) := by
    rw [one_lt_div h10η_pos]
    exact_mod_cast hμ
  have hx_nonneg : 0 ≤ Real.log ((μ : ℝ) / (10 * (η : ℝ))) / Real.log (η : ℝ) :=
    div_nonneg (le_of_lt (Real.log_pos hgt)) (le_of_lt hlogη)
  have hceil_lt : (extendDepth μ η : ℝ) <
      Real.log ((μ : ℝ) / (10 * (η : ℝ))) / Real.log (η : ℝ) + 1 :=
    Nat.ceil_lt_add_one hx_nonneg
  have hlog_expand : Real.log ((μ : ℝ) / (10 * (η : ℝ))) =
      Real.log (μ : ℝ) - Real.log (10 : ℝ) - Real.log (η : ℝ) := by
    rw [Real.log_div (ne_of_gt hμ_pos) (ne_of_gt h10η_pos),
        Real.log_mul (by norm_num) (ne_of_gt hη_pos)]
    ring
  have hne : Real.log (η : ℝ) ≠ 0 := ne_of_gt hlogη
  have hsimp : Real.log ((μ : ℝ) / (10 * (η : ℝ))) / Real.log (η : ℝ) + 1 =
      Real.log (μ : ℝ) / Real.log (η : ℝ) - Real.log (10 : ℝ) / Real.log (η : ℝ) := by
    rw [hlog_expand, sub_div, sub_div, div_self hne]
    ring
  have hpos_term : 0 < Real.log (10 : ℝ) / Real.log (η : ℝ) := div_pos hlog10 hlogη
  linarith

/-- For all `μ : ℕ` and `η ≥ 2`, `Depth(μ, η) ≤ log μ / log η`. -/
theorem extendDepth_le_log_div {μ η : ℕ} (hη : 2 ≤ η) :
    (extendDepth μ η : ℝ) ≤ Real.log (μ : ℝ) / Real.log (η : ℝ) := by
  by_cases hμ : μ ≤ 10 * η
  · rw [extendDepth_eq_zero_of_le hη hμ, Nat.cast_zero]
    rcases eq_or_ne μ 0 with rfl | hμ0
    · simp
    · have hμ1 : (1 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hμ0
      exact div_nonneg (Real.log_nonneg hμ1) (le_of_lt (log_eta_pos hη))
  · exact le_of_lt (extendDepth_lt_log_div hη (by omega))

/-- The inequality `Depth(μ, η) + 1 ≤ log μ / log η + 1` used to pass from the induction bound
`λ / 100^{Depth(μ, η) + 1}` to Lemma 4.3's `λ / 100^{(log μ / log η) + 1}`.

Note: Section 7.2 (`extend.tex:46`) states the weaker `Depth(μ, η) ≤ log μ / log η + 1`, whereas
the stronger `Depth(μ, η) + 1 ≤ log μ / log η + 1` holds for all `μ : ℕ` and `η ≥ 2`. -/
theorem extendDepth_add_one_le_log_div_add_one {μ η : ℕ} (hη : 2 ≤ η) :
    (extendDepth μ η : ℝ) + 1 ≤ Real.log (μ : ℝ) / Real.log (η : ℝ) + 1 :=
  add_le_add (extendDepth_le_log_div hη) le_rfl

/-- Discrete bound: `Depth(μ, η) ≤ Nat.log η μ` for all `μ : ℕ` and `η ≥ 2`. -/
theorem extendDepth_le_natLog {μ η : ℕ} (hη : 2 ≤ η) :
    extendDepth μ η ≤ Nat.log η μ := by
  by_cases hμ : μ ≤ 10 * η
  · rw [extendDepth_eq_zero_of_le hη hμ]
    exact Nat.zero_le _
  · push Not at hμ
    have hlt := extendDepth_lt_log_div hη hμ
    have hlogη : 0 < Real.log (η : ℝ) := log_eta_pos hη
    have hmul : (extendDepth μ η : ℝ) * Real.log (η : ℝ) < Real.log (μ : ℝ) :=
      (lt_div_iff₀ hlogη).mp hlt
    rw [← Real.log_pow] at hmul
    have hpow_pos : (0 : ℝ) < (η : ℝ) ^ extendDepth μ η := by positivity
    have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : 0 < μ)
    have hpow_lt_r : (η : ℝ) ^ extendDepth μ η < (μ : ℝ) :=
      (Real.log_lt_log_iff hpow_pos hμ_pos).mp hmul
    have hpow_lt : η ^ extendDepth μ η < μ := by exact_mod_cast hpow_lt_r
    exact Nat.le_log_of_pow_le (by omega) (le_of_lt hpow_lt)

/-- Monotonicity of `100 ^ (·)` connecting the induction bound `100 ^ (Depth(μ, η) + 1)` to
Lemma 4.3's real exponent `100 ^ (log μ / log η + 1)`. -/
theorem pow_extendDepth_add_one_le_rpow {μ η : ℕ} (hη : 2 ≤ η) :
    (100 : ℝ) ^ (extendDepth μ η + 1) ≤
      (100 : ℝ) ^ (Real.log (μ : ℝ) / Real.log (η : ℝ) + 1) := by
  rw [← Real.rpow_natCast]
  push_cast
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (extendDepth_add_one_le_log_div_add_one hη)

end VizingDet
