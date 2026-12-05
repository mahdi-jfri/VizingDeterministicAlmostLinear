module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic and asymptotic inequalities for Section 4.1 (Corollary 4.4 and Theorem 1.1)

This file proves the arithmetic inequalities used in Section 4.1 (`mainalg.tex`, lines 66–88) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2), together with the
logarithm-absorption inequalities needed by the WordRAM program:

* `sqrtLog2 Δ := Real.sqrt (Real.log Δ / Real.log 2)` and its discrete counterpart
  `Nat.sqrt (Nat.log 2 Δ)`, proved to satisfy
  `Nat.sqrt (Nat.log 2 Δ) ≤ sqrtLog2 Δ < Nat.sqrt (Nat.log 2 Δ) + 1` for all `Δ ≥ 1`
  (`natSqrt_natLog2_le_sqrtLog2`, `sqrtLog2_lt_natSqrt_natLog2_add_one`).
* `cor44Eta Δ := 10 * 2 ^ (Nat.sqrt (Nat.log 2 Δ) + 1)`: the integer approximation to
  `10 · ⌈2^{√(log₂ Δ)}⌉`, proved to satisfy
  `10 ≤ cor44Eta Δ` and
  `10 * 2 ^ sqrtLog2 Δ ≤ cor44Eta Δ ≤ 20 * 2 ^ sqrtLog2 Δ ≤ 20 * 2 ^ sqrtLog2 Δ + 20`.
* Corollary 4.4's key inequalities (`mainalg.tex:71-73`):
  - `log_div_log_cor44Eta_le_sqrtLog2`: `Real.log Δ / Real.log (cor44Eta Δ) ≤ sqrtLog2 Δ`;
  - `log_succ_div_log_cor44Eta_le_sqrtLog2`: `Real.log (Δ + 1) / Real.log (cor44Eta Δ) ≤ sqrtLog2 Δ`
    for `Δ ≥ 2`;
  - `rpow_hundred_le_two_rpow_seven`: `(100 : ℝ) ^ sqrtLog2 Δ ≤ 2 ^ (7 * sqrtLog2 Δ)`;
  - `log2_sq_le_twentyfive_mul_two_rpow_two_sqrtLog2` and
    `log_sq_le_twentyfive_mul_two_rpow_two_sqrtLog2`: `(log Δ)² ≤ 25 · 2^{2 √(log₂ Δ)}`.
* Logarithm absorption into `2^{O(√(log Δ))}` (for both Theorem 1.1's `O(log Δ)` Euler-partition
  depth and Section 8's `O(log Δ)` balanced-tree overhead per operation):
  - `absorb_natLog2_into_two_pow_sqrt`, `absorb_natLog2_succ_into_two_pow_sqrt`;
  - `absorb_log2_into_two_rpow_sqrtLog2`, `absorb_log_succ_into_two_rpow_sqrtLog2`;
  - `two_rpow_mul_sqrtLog2_le_two_pow_natSqrt`.
* Geometric-decay round bound `rounds_le_of_geom_decay` (`t ≤ Q · log λ₀ + 1`) and vertex-log
  bridges (`real_log_le_two_mul_natLog2`, `real_log_edges_le_four_mul_natLog2`).
-/

@[expose] public section

namespace VizingDet

/-! ### `sqrtLog2` and discrete `Nat.sqrt (Nat.log 2 Δ)` -/

/-- Real-valued `√(log₂ Δ)` (with `log₂ Δ = Real.log Δ / Real.log 2`). Equals `0` for `Δ ≤ 1`. -/
noncomputable def sqrtLog2 (Δ : ℕ) : ℝ :=
  Real.sqrt (Real.log (Δ : ℝ) / Real.log 2)

/-- Integer parameter `η := 10 · 2^{⌊√⌊log₂ Δ⌋⌋ + 1}` for Corollary 4.4,
approximating the paper's `10 · ⌈2^{√(log₂ Δ)}⌉` within
`10 · 2^{√(log₂ Δ)} ≤ η ≤ 20 · 2^{√(log₂ Δ)} + 20`. -/
def cor44Eta (Δ : ℕ) : ℕ :=
  10 * 2 ^ (Nat.sqrt (Nat.log 2 Δ) + 1)

theorem sqrtLog2_nonneg (Δ : ℕ) : 0 ≤ sqrtLog2 Δ :=
  Real.sqrt_nonneg _

theorem sqrtLog2_zero : sqrtLog2 0 = 0 := by
  simp [sqrtLog2]

theorem sqrtLog2_one : sqrtLog2 1 = 0 := by
  simp [sqrtLog2]

theorem log2_nonneg (Δ : ℕ) : 0 ≤ Real.log (Δ : ℝ) / Real.log 2 := by
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · simp
  · have h1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hΔ
    exact div_nonneg (Real.log_nonneg h1) (le_of_lt (Real.log_pos (by norm_num)))

theorem sqrtLog2_sq (Δ : ℕ) : (sqrtLog2 Δ) ^ 2 = Real.log (Δ : ℝ) / Real.log 2 :=
  Real.sq_sqrt (log2_nonneg Δ)

theorem one_le_sqrtLog2 {Δ : ℕ} (hΔ : 2 ≤ Δ) : 1 ≤ sqrtLog2 Δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hge1 : 1 ≤ Real.log (Δ : ℝ) / Real.log 2 :=
    (one_le_div hlog2).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast hΔ))
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (Real.log (Δ : ℝ) / Real.log 2) := Real.sqrt_le_sqrt hge1

theorem sqrtLog2_mono {Δ₁ Δ₂ : ℕ} (h : Δ₁ ≤ Δ₂) : sqrtLog2 Δ₁ ≤ sqrtLog2 Δ₂ := by
  rcases eq_or_ne Δ₁ 0 with rfl | h1
  · rw [sqrtLog2_zero]; exact sqrtLog2_nonneg Δ₂
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpos : (0 : ℝ) < (Δ₁ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h1
    have hlog : Real.log (Δ₁ : ℝ) ≤ Real.log (Δ₂ : ℝ) :=
      Real.log_le_log hpos (by exact_mod_cast h)
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog hlog2.le)

/-- `Nat.log 2 Δ ≤ Real.log Δ / Real.log 2` for every `Δ : ℕ`. -/
theorem natLog2_le_realLog2 (Δ : ℕ) :
    (Nat.log 2 Δ : ℝ) ≤ Real.log (Δ : ℝ) / Real.log 2 := by
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · simp
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow : (2 : ℝ) ^ Nat.log 2 Δ ≤ (Δ : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hΔ
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2).mpr hlog

/-- `Real.log Δ / Real.log 2 < Nat.log 2 Δ + 1` for every `Δ ≥ 1`. -/
theorem realLog2_lt_natLog2_add_one {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    Real.log (Δ : ℝ) / Real.log 2 < (Nat.log 2 Δ : ℝ) + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : (Δ : ℝ) < (2 : ℝ) ^ (Nat.log 2 Δ + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) Δ
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hlog := Real.log_lt_log hΔpos hlt
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  exact (div_lt_iff₀ hlog2).mpr hlog

/-- `Real.log Δ / Real.log 2 ≤ Nat.log 2 Δ + 1` for all `Δ : ℕ`. -/
theorem realLog2_le_natLog2_add_one (Δ : ℕ) :
    Real.log (Δ : ℝ) / Real.log 2 ≤ (Nat.log 2 Δ : ℝ) + 1 := by
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · simp
  · exact le_of_lt (realLog2_lt_natLog2_add_one (Nat.pos_of_ne_zero hΔ))

/-- Lower bound: `⌊√⌊log₂ Δ⌋⌋ ≤ √(log₂ Δ)` for all `Δ : ℕ`. -/
theorem natSqrt_natLog2_le_sqrtLog2 (Δ : ℕ) :
    (Nat.sqrt (Nat.log 2 Δ) : ℝ) ≤ sqrtLog2 Δ := by
  have hsq : Nat.sqrt (Nat.log 2 Δ) * Nat.sqrt (Nat.log 2 Δ) ≤ Nat.log 2 Δ :=
    Nat.sqrt_le (Nat.log 2 Δ)
  have hsqR : ((Nat.sqrt (Nat.log 2 Δ) : ℝ)) ^ 2 ≤ (Nat.log 2 Δ : ℝ) := by
    rw [sq]; exact_mod_cast hsq
  have hle : ((Nat.sqrt (Nat.log 2 Δ) : ℝ)) ^ 2 ≤ Real.log (Δ : ℝ) / Real.log 2 :=
    le_trans hsqR (natLog2_le_realLog2 Δ)
  calc (Nat.sqrt (Nat.log 2 Δ) : ℝ)
      = Real.sqrt (((Nat.sqrt (Nat.log 2 Δ) : ℝ)) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
    _ ≤ sqrtLog2 Δ := Real.sqrt_le_sqrt hle

/-- Strict upper bound: `√(log₂ Δ) < ⌊√⌊log₂ Δ⌋⌋ + 1` for all `Δ : ℕ`. -/
theorem sqrtLog2_lt_natSqrt_natLog2_add_one (Δ : ℕ) :
    sqrtLog2 Δ < (Nat.sqrt (Nat.log 2 Δ) : ℝ) + 1 := by
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · simp [sqrtLog2]
  · set s := Nat.sqrt (Nat.log 2 Δ)
    have hlt_nat : Nat.log 2 Δ < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (Nat.log 2 Δ)
    have hle_nat : Nat.log 2 Δ + 1 ≤ (s + 1) * (s + 1) := by omega
    have hleR : (Nat.log 2 Δ : ℝ) + 1 ≤ ((s : ℝ) + 1) ^ 2 := by
      have : ((Nat.log 2 Δ + 1 : ℕ) : ℝ) ≤ (((s + 1) * (s + 1) : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      push_cast at this
      linarith
    have hltR : Real.log (Δ : ℝ) / Real.log 2 < ((s : ℝ) + 1) ^ 2 :=
      lt_of_lt_of_le (realLog2_lt_natLog2_add_one (Nat.pos_of_ne_zero hΔ)) hleR
    have hs1 : (0 : ℝ) ≤ (s : ℝ) + 1 := by positivity
    rw [← Real.sqrt_sq hs1]
    exact Real.sqrt_lt_sqrt (log2_nonneg Δ) hltR

/-- Weak upper bound `√(log₂ Δ) ≤ ⌊√⌊log₂ Δ⌋⌋ + 1` for all `Δ : ℕ`. -/
theorem sqrtLog2_le_natSqrt_natLog2_add_one (Δ : ℕ) :
    sqrtLog2 Δ ≤ (Nat.sqrt (Nat.log 2 Δ) : ℝ) + 1 :=
  le_of_lt (sqrtLog2_lt_natSqrt_natLog2_add_one Δ)

/-! ### Bounds on `cor44Eta` -/

theorem twenty_le_cor44Eta (Δ : ℕ) : 20 ≤ cor44Eta Δ := by
  unfold cor44Eta
  have h1 : 2 ≤ 2 ^ (Nat.sqrt (Nat.log 2 Δ) + 1) := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ Nat.sqrt (Nat.log 2 Δ) + 1)
    simpa using this
  omega

theorem ten_le_cor44Eta (Δ : ℕ) : 10 ≤ cor44Eta Δ :=
  le_trans (by omega) (twenty_le_cor44Eta Δ)

/-- Lower bound on `cor44Eta`: `10 · 2^{√(log₂ Δ)} ≤ cor44Eta Δ`. -/
theorem cor44Eta_ge_ten_mul_two_rpow (Δ : ℕ) :
    10 * (2 : ℝ) ^ sqrtLog2 Δ ≤ (cor44Eta Δ : ℝ) := by
  unfold cor44Eta
  push_cast
  rw [← Real.rpow_natCast]
  push_cast
  have hle := sqrtLog2_le_natSqrt_natLog2_add_one Δ
  have hrpow : (2 : ℝ) ^ sqrtLog2 Δ ≤ (2 : ℝ) ^ ((Nat.sqrt (Nat.log 2 Δ) : ℝ) + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  linarith

/-- Sharp upper bound: `cor44Eta Δ ≤ 20 · 2^{√(log₂ Δ)}`. -/
theorem cor44Eta_le_twenty_mul_two_rpow (Δ : ℕ) :
    (cor44Eta Δ : ℝ) ≤ 20 * (2 : ℝ) ^ sqrtLog2 Δ := by
  unfold cor44Eta
  rw [pow_succ, show 10 * (2 ^ Nat.sqrt (Nat.log 2 Δ) * 2) = 20 * 2 ^ Nat.sqrt (Nat.log 2 Δ) by ring]
  push_cast
  rw [← Real.rpow_natCast]
  have hle := natSqrt_natLog2_le_sqrtLog2 Δ
  have hrpow : (2 : ℝ) ^ (Nat.sqrt (Nat.log 2 Δ) : ℝ) ≤ (2 : ℝ) ^ sqrtLog2 Δ :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  linarith

/-- Upper bound on `cor44Eta`: `cor44Eta Δ ≤ 20 · 2^{√(log₂ Δ)} + 20`. -/
theorem cor44Eta_le_twenty_mul_two_rpow_add_twenty (Δ : ℕ) :
    (cor44Eta Δ : ℝ) ≤ 20 * (2 : ℝ) ^ sqrtLog2 Δ + 20 := by
  linarith [cor44Eta_le_twenty_mul_two_rpow Δ]

/-! ### Corollary 4.4 arithmetic (`mainalg.tex:71-73`) -/

/-- Lower bound on `log₂ (cor44Eta Δ)`: `sqrtLog2 Δ + 3 ≤ Real.log (cor44Eta Δ) / Real.log 2`. -/
theorem sqrtLog2_add_three_le_log2_cor44Eta (Δ : ℕ) :
    sqrtLog2 Δ + 3 ≤ Real.log (cor44Eta Δ : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (sqrtLog2 Δ + 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow_le : (2 : ℝ) ^ (sqrtLog2 Δ + 3) ≤ (cor44Eta Δ : ℝ) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
    rw [h8]
    have h10 := cor44Eta_ge_ten_mul_two_rpow Δ
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ sqrtLog2 Δ := le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
    linarith
  have hlog := Real.log_le_log h2pow_pos hpow_le
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  exact (le_div_iff₀ hlog2).mpr hlog

/-- Paper's inequality `log Δ / log η ≤ √(log₂ Δ)` (`mainalg.tex:71`), valid for all `Δ : ℕ`. -/
theorem log_div_log_cor44Eta_le_sqrtLog2 (Δ : ℕ) :
    Real.log (Δ : ℝ) / Real.log (cor44Eta Δ : ℝ) ≤ sqrtLog2 Δ := by
  have hη1 : (1 : ℝ) < (cor44Eta Δ : ℝ) := by
    have := twenty_le_cor44Eta Δ; exact_mod_cast (by omega : 1 < cor44Eta Δ)
  have hlogη : 0 < Real.log (cor44Eta Δ : ℝ) := Real.log_pos hη1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlb := sqrtLog2_add_three_le_log2_cor44Eta Δ
  have hlb_mul : (sqrtLog2 Δ + 3) * Real.log 2 ≤ Real.log (cor44Eta Δ : ℝ) :=
    (le_div_iff₀ hlog2).mp hlb
  have hsq : Real.log (Δ : ℝ) = (sqrtLog2 Δ) ^ 2 * Real.log 2 := by
    have := sqrtLog2_sq Δ
    field_simp [hlog2.ne'] at this ⊢
    linarith
  rw [div_le_iff₀ hlogη, hsq]
  have hr : 0 ≤ sqrtLog2 Δ := sqrtLog2_nonneg Δ
  nlinarith

/-- Strengthened inequality for `μ = Δ + 1`: for all `Δ ≥ 2`,
`Real.log (Δ + 1) / Real.log (cor44Eta Δ) ≤ √(log₂ Δ)`. -/
theorem log_succ_div_log_cor44Eta_le_sqrtLog2 {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    Real.log ((Δ + 1 : ℕ) : ℝ) / Real.log (cor44Eta Δ : ℝ) ≤ sqrtLog2 Δ := by
  have hη1 : (1 : ℝ) < (cor44Eta Δ : ℝ) := by
    have := twenty_le_cor44Eta Δ; exact_mod_cast (by omega : 1 < cor44Eta Δ)
  have hlogη : 0 < Real.log (cor44Eta Δ : ℝ) := Real.log_pos hη1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hsucc_le : ((Δ + 1 : ℕ) : ℝ) ≤ 2 * (Δ : ℝ) := by
    have : Δ + 1 ≤ 2 * Δ := by omega
    exact_mod_cast this
  have hlog_succ : Real.log ((Δ + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (Δ : ℝ) := by
    calc Real.log ((Δ + 1 : ℕ) : ℝ)
        ≤ Real.log (2 * (Δ : ℝ)) := Real.log_le_log (by positivity) hsucc_le
      _ = Real.log 2 + Real.log (Δ : ℝ) := Real.log_mul (by norm_num) hΔpos.ne'
  have hsq : Real.log (Δ : ℝ) = (sqrtLog2 Δ) ^ 2 * Real.log 2 := by
    have := sqrtLog2_sq Δ
    field_simp [hlog2.ne'] at this ⊢
    linarith
  have hlb_mul : (sqrtLog2 Δ + 3) * Real.log 2 ≤ Real.log (cor44Eta Δ : ℝ) :=
    (le_div_iff₀ hlog2).mp (sqrtLog2_add_three_le_log2_cor44Eta Δ)
  have hr1 : 1 ≤ sqrtLog2 Δ := one_le_sqrtLog2 hΔ
  rw [div_le_iff₀ hlogη]
  nlinarith

/-- Paper's inequality `100^{√(log₂ Δ)} ≤ 2^{7 √(log₂ Δ)}` (`mainalg.tex:73`). -/
theorem rpow_hundred_le_two_rpow_seven (Δ : ℕ) :
    (100 : ℝ) ^ sqrtLog2 Δ ≤ (2 : ℝ) ^ (7 * sqrtLog2 Δ) := by
  have hr : 0 ≤ sqrtLog2 Δ := sqrtLog2_nonneg Δ
  have h100 : (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℝ) := by norm_num
  calc (100 : ℝ) ^ sqrtLog2 Δ
      ≤ ((2 : ℝ) ^ (7 : ℝ)) ^ sqrtLog2 Δ := Real.rpow_le_rpow (by norm_num) h100 hr
    _ = (2 : ℝ) ^ (7 * sqrtLog2 Δ) := by rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- Elementary `ℕ` inequality `(s + 1) ^ 2 ≤ 5 * 2 ^ s` for all `s : ℕ`. -/
theorem sq_add_one_le_five_mul_two_pow (s : ℕ) : (s + 1) ^ 2 ≤ 5 * 2 ^ s := by
  induction s with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      cases m with
      | zero => decide
      | succ j =>
        have hstep : (j + 4) ^ 2 ≤ 2 * (j + 3) ^ 2 := by
          have : (j + 4) ^ 2 + (j * j + 4 * j + 2) = 2 * (j + 3) ^ 2 := by ring
          omega
        calc (j + 1 + 1 + 1 + 1) ^ 2
            = (j + 4) ^ 2 := by ring
          _ ≤ 2 * (j + 3) ^ 2 := hstep
          _ = 2 * (j + 1 + 1 + 1) ^ 2 := by ring
          _ ≤ 2 * (5 * 2 ^ (j + 1 + 1)) := Nat.mul_le_mul_left 2 ih
          _ = 5 * 2 ^ (j + 1 + 1 + 1) := by rw [pow_succ]; ring

/-- Elementary `ℕ` inequality `s + 2 ≤ 2 * 2 ^ s` for all `s : ℕ`. -/
theorem add_two_le_two_mul_two_pow (s : ℕ) : s + 2 ≤ 2 * 2 ^ s := by
  induction s with
  | zero => decide
  | succ k ih =>
    have hpow : 2 * 2 ^ (k + 1) = 2 * (2 * 2 ^ k) := by rw [pow_succ]; ring
    have hge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega

/-- `sqrtLog2 Δ + 1 ≤ 2 · 2^{√(log₂ Δ)}` for all `Δ : ℕ`. -/
theorem sqrtLog2_add_one_le_two_mul_two_rpow (Δ : ℕ) :
    sqrtLog2 Δ + 1 ≤ 2 * (2 : ℝ) ^ sqrtLog2 Δ := by
  set s := Nat.sqrt (Nat.log 2 Δ)
  have h1 : sqrtLog2 Δ + 1 ≤ (s : ℝ) + 2 := by
    linarith [sqrtLog2_le_natSqrt_natLog2_add_one Δ]
  have h2 : (s : ℝ) + 2 ≤ 2 * (2 : ℝ) ^ s := by
    exact_mod_cast add_two_le_two_mul_two_pow s
  have h3 : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ sqrtLog2 Δ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (natSqrt_natLog2_le_sqrtLog2 Δ)
  linarith

/-- Discrete bound `Nat.log 2 Δ + 1 ≤ 5 · 2^{⌊√⌊log₂ Δ⌋⌋}` for all `Δ : ℕ`. -/
theorem natLog2_add_one_le_five_mul_two_pow_sqrt (Δ : ℕ) :
    Nat.log 2 Δ + 1 ≤ 5 * 2 ^ Nat.sqrt (Nat.log 2 Δ) := by
  set s := Nat.sqrt (Nat.log 2 Δ)
  have hlt : Nat.log 2 Δ < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (Nat.log 2 Δ)
  have hsq : (s + 1) * (s + 1) = (s + 1) ^ 2 := by ring
  have h5 := sq_add_one_le_five_mul_two_pow s
  omega

/-- Discrete bound `Nat.log 2 (Δ + 1) + 1 ≤ 6 · 2^{⌊√⌊log₂ Δ⌋⌋}` for all `Δ : ℕ`. -/
theorem natLog2_succ_add_one_le_six_mul_two_pow_sqrt (Δ : ℕ) :
    Nat.log 2 (Δ + 1) + 1 ≤ 6 * 2 ^ Nat.sqrt (Nat.log 2 Δ) := by
  have h1 : Nat.log 2 (Δ + 1) ≤ Nat.log 2 Δ + 1 := by
    rcases eq_or_ne Δ 0 with rfl | hΔ
    · decide
    · have hlt : Δ + 1 < 2 ^ (Nat.log 2 Δ + 2) := by
        have h := Nat.lt_pow_succ_log_self (by omega : 1 < 2) Δ
        have h2 : 2 ^ (Nat.log 2 Δ + 2) = 2 * 2 ^ (Nat.log 2 Δ + 1) := by rw [pow_succ]; ring
        have hge : 1 ≤ 2 ^ (Nat.log 2 Δ + 1) := Nat.one_le_pow _ _ (by omega)
        omega
      have := Nat.log_lt_of_lt_pow (by omega : Δ + 1 ≠ 0) hlt
      omega
  have h5 := natLog2_add_one_le_five_mul_two_pow_sqrt Δ
  have hge : 1 ≤ 2 ^ Nat.sqrt (Nat.log 2 Δ) := Nat.one_le_pow _ _ (by omega)
  omega

/-- `Real.log Δ / Real.log 2 ≤ 5 · 2^{√(log₂ Δ)}` for all `Δ : ℕ`. -/
theorem log2_le_five_mul_two_rpow_sqrtLog2 (Δ : ℕ) :
    Real.log (Δ : ℝ) / Real.log 2 ≤ 5 * (2 : ℝ) ^ sqrtLog2 Δ := by
  have h1 := realLog2_le_natLog2_add_one Δ
  have h2 : (Nat.log 2 Δ : ℝ) + 1 ≤ 5 * (2 : ℝ) ^ Nat.sqrt (Nat.log 2 Δ) := by
    exact_mod_cast natLog2_add_one_le_five_mul_two_pow_sqrt Δ
  have h3 : (2 : ℝ) ^ Nat.sqrt (Nat.log 2 Δ) ≤ (2 : ℝ) ^ sqrtLog2 Δ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (natSqrt_natLog2_le_sqrtLog2 Δ)
  linarith

/-- Paper's inequality `(log₂ Δ)² ≤ 25 · 2^{2 √(log₂ Δ)}` (`mainalg.tex:73`). -/
theorem log2_sq_le_twentyfive_mul_two_rpow_two_sqrtLog2 (Δ : ℕ) :
    (Real.log (Δ : ℝ) / Real.log 2) ^ 2 ≤ 25 * (2 : ℝ) ^ (2 * sqrtLog2 Δ) := by
  have hnn : 0 ≤ Real.log (Δ : ℝ) / Real.log 2 := log2_nonneg Δ
  have hle := log2_le_five_mul_two_rpow_sqrtLog2 Δ
  have hsq : (Real.log (Δ : ℝ) / Real.log 2) ^ 2 ≤ (5 * (2 : ℝ) ^ sqrtLog2 Δ) ^ 2 := by
    nlinarith
  have hrew : (5 * (2 : ℝ) ^ sqrtLog2 Δ) ^ 2 = 25 * (2 : ℝ) ^ (2 * sqrtLog2 Δ) := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ sqrtLog2 Δ) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
    ring_nf
  linarith

/-- Paper's inequality `(Real.log Δ)² ≤ 25 · 2^{2 √(log₂ Δ)}` (`mainalg.tex:73`). -/
theorem log_sq_le_twentyfive_mul_two_rpow_two_sqrtLog2 (Δ : ℕ) :
    (Real.log (Δ : ℝ)) ^ 2 ≤ 25 * (2 : ℝ) ^ (2 * sqrtLog2 Δ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
  have hlog_nn : 0 ≤ Real.log (Δ : ℝ) := by
    rcases eq_or_ne Δ 0 with rfl | hΔ
    · simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hΔ)
  have hle : Real.log (Δ : ℝ) ≤ Real.log (Δ : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr (mul_le_of_le_one_right hlog_nn hlog2_le1)
  have hsq : (Real.log (Δ : ℝ)) ^ 2 ≤ (Real.log (Δ : ℝ) / Real.log 2) ^ 2 := by nlinarith
  exact le_trans hsq (log2_sq_le_twentyfive_mul_two_rpow_two_sqrtLog2 Δ)

/-! ### Absorbing `O(log Δ)` into `2^{O(√(log Δ))}` (for Theorem 1.1 and the WordRAM program) -/

/-- Discrete absorption: `(Nat.log 2 Δ + 1) · 2^{C · ⌊√⌊log₂ Δ⌋⌋} ≤ 5 · 2^{(C + 1) · ⌊√⌊log₂ Δ⌋⌋}`. -/
theorem absorb_natLog2_into_two_pow_sqrt (C Δ : ℕ) :
    (Nat.log 2 Δ + 1) * 2 ^ (C * Nat.sqrt (Nat.log 2 Δ)) ≤
      5 * 2 ^ ((C + 1) * Nat.sqrt (Nat.log 2 Δ)) := by
  set s := Nat.sqrt (Nat.log 2 Δ)
  have h5 := natLog2_add_one_le_five_mul_two_pow_sqrt Δ
  calc (Nat.log 2 Δ + 1) * 2 ^ (C * s)
      ≤ (5 * 2 ^ s) * 2 ^ (C * s) := Nat.mul_le_mul_right _ h5
    _ = 5 * (2 ^ s * 2 ^ (C * s)) := by ring
    _ = 5 * 2 ^ (s + C * s) := by rw [← pow_add]
    _ = 5 * 2 ^ ((C + 1) * s) := by congr 2; ring

/-- Discrete absorption for `Δ + 1` (Section 8 BST overhead per operation):
`(Nat.log 2 (Δ + 1) + 1) · 2^{C · ⌊√⌊log₂ Δ⌋⌋} ≤ 6 · 2^{(C + 1) · ⌊√⌊log₂ Δ⌋⌋}`. -/
theorem absorb_natLog2_succ_into_two_pow_sqrt (C Δ : ℕ) :
    (Nat.log 2 (Δ + 1) + 1) * 2 ^ (C * Nat.sqrt (Nat.log 2 Δ)) ≤
      6 * 2 ^ ((C + 1) * Nat.sqrt (Nat.log 2 Δ)) := by
  set s := Nat.sqrt (Nat.log 2 Δ)
  have h6 := natLog2_succ_add_one_le_six_mul_two_pow_sqrt Δ
  calc (Nat.log 2 (Δ + 1) + 1) * 2 ^ (C * s)
      ≤ (6 * 2 ^ s) * 2 ^ (C * s) := Nat.mul_le_mul_right _ h6
    _ = 6 * (2 ^ s * 2 ^ (C * s)) := by ring
    _ = 6 * 2 ^ (s + C * s) := by rw [← pow_add]
    _ = 6 * 2 ^ ((C + 1) * s) := by congr 2; ring

/-- Real-exponent absorption: `(log₂ Δ + 1) · 2^{C √(log₂ Δ)} ≤ 6 · 2^{(C + 1) √(log₂ Δ)}`. -/
theorem absorb_log2_into_two_rpow_sqrtLog2 (C Δ : ℕ) :
    (Real.log (Δ : ℝ) / Real.log 2 + 1) * (2 : ℝ) ^ ((C : ℝ) * sqrtLog2 Δ) ≤
      6 * (2 : ℝ) ^ (((C + 1 : ℕ) : ℝ) * sqrtLog2 Δ) := by
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * sqrtLog2 Δ) :=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ sqrtLog2 Δ :=
    Real.one_le_rpow (by norm_num) (sqrtLog2_nonneg Δ)
  have h6 : Real.log (Δ : ℝ) / Real.log 2 + 1 ≤ 6 * (2 : ℝ) ^ sqrtLog2 Δ := by
    linarith [log2_le_five_mul_two_rpow_sqrtLog2 Δ]
  have hmul : (Real.log (Δ : ℝ) / Real.log 2 + 1) * (2 : ℝ) ^ ((C : ℝ) * sqrtLog2 Δ) ≤
      (6 * (2 : ℝ) ^ sqrtLog2 Δ) * (2 : ℝ) ^ ((C : ℝ) * sqrtLog2 Δ) :=
    mul_le_mul_of_nonneg_right h6 hpos
  have hrew : (6 * (2 : ℝ) ^ sqrtLog2 Δ) * (2 : ℝ) ^ ((C : ℝ) * sqrtLog2 Δ) =
      6 * (2 : ℝ) ^ (((C + 1 : ℕ) : ℝ) * sqrtLog2 Δ) := by
    rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2
    push_cast
    ring
  linarith

/-- Real-exponent absorption for `Δ + 1` (Section 8 BST overhead):
`(Nat.log 2 (Δ + 1) + 1) · 2^{C √(log₂ Δ)} ≤ 6 · 2^{(C + 1) √(log₂ Δ)}`. -/
theorem absorb_natLog2_succ_into_two_rpow_sqrtLog2 (C Δ : ℕ) :
    ((Nat.log 2 (Δ + 1) + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((C : ℝ) * sqrtLog2 Δ) ≤
      6 * (2 : ℝ) ^ (((C + 1 : ℕ) : ℝ) * sqrtLog2 Δ) := by
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * sqrtLog2 Δ) :=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  have h6 : ((Nat.log 2 (Δ + 1) + 1 : ℕ) : ℝ) ≤ 6 * (2 : ℝ) ^ sqrtLog2 Δ := by
    have hnat : ((Nat.log 2 (Δ + 1) + 1 : ℕ) : ℝ) ≤ 6 * (2 : ℝ) ^ Nat.sqrt (Nat.log 2 Δ) := by
      exact_mod_cast natLog2_succ_add_one_le_six_mul_two_pow_sqrt Δ
    have hrpow : (2 : ℝ) ^ Nat.sqrt (Nat.log 2 Δ) ≤ (2 : ℝ) ^ sqrtLog2 Δ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (natSqrt_natLog2_le_sqrtLog2 Δ)
    linarith
  have hmul := mul_le_mul_of_nonneg_right h6 hpos
  have hrew : (6 * (2 : ℝ) ^ sqrtLog2 Δ) * (2 : ℝ) ^ ((C : ℝ) * sqrtLog2 Δ) =
      6 * (2 : ℝ) ^ (((C + 1 : ℕ) : ℝ) * sqrtLog2 Δ) := by
    rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2
    push_cast
    ring
  linarith

/-- Bridge from real exponent `2^{C √(log₂ Δ)}` to the discrete factor
`2^{C · ⌊√⌊log₂ Δ⌋⌋}` appearing in `DeterministicEdgeColoringStatement`:
`2^{C √(log₂ Δ)} ≤ 2^C · 2^{C · ⌊√⌊log₂ Δ⌋⌋}`. -/
theorem two_rpow_mul_sqrtLog2_le_two_pow_natSqrt (C Δ : ℕ) :
    (2 : ℝ) ^ ((C : ℝ) * sqrtLog2 Δ) ≤
      ((2 ^ C : ℕ) : ℝ) * ((2 ^ (C * Nat.sqrt (Nat.log 2 Δ)) : ℕ) : ℝ) := by
  have hle : (C : ℝ) * sqrtLog2 Δ ≤ (C : ℝ) * ((Nat.sqrt (Nat.log 2 Δ) : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left (sqrtLog2_le_natSqrt_natLog2_add_one Δ) (Nat.cast_nonneg C)
  calc (2 : ℝ) ^ ((C : ℝ) * sqrtLog2 Δ)
      ≤ (2 : ℝ) ^ ((C : ℝ) * ((Nat.sqrt (Nat.log 2 Δ) : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    _ = (2 : ℝ) ^ (((C + C * Nat.sqrt (Nat.log 2 Δ) : ℕ) : ℝ)) := by
        congr 1; push_cast; ring
    _ = ((2 ^ (C + C * Nat.sqrt (Nat.log 2 Δ)) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; push_cast; rfl
    _ = ((2 ^ C : ℕ) : ℝ) * ((2 ^ (C * Nat.sqrt (Nat.log 2 Δ)) : ℕ) : ℝ) := by
        rw [pow_add, Nat.cast_mul]

/-! ### Geometric-decay round bound and `log n` bridges -/

/-- **Geometric-decay round bound:** if a sequence of natural numbers `lam : ℕ → ℕ` starts at
`lam 0 = lam₀ ≥ 1`, decays by `(lam (i + 1) : ℝ) ≤ (1 - 1 / Q) * (lam i : ℝ)` for every `i < t`
(with `1 < Q`), and still has `1 ≤ lam (t - 1)` when `1 ≤ t`, then
`(t : ℝ) ≤ Q * Real.log (lam₀ : ℝ) + 1`. -/
theorem rounds_le_of_geom_decay {lam : ℕ → ℕ} {t : ℕ} {Q : ℝ}
    (hQ : 1 < Q) (h0 : 1 ≤ lam 0)
    (hdec : ∀ i < t, (lam (i + 1) : ℝ) ≤ (1 - 1 / Q) * (lam i : ℝ))
    (hlast : 1 ≤ t → 1 ≤ lam (t - 1)) :
    (t : ℝ) ≤ Q * Real.log (lam 0 : ℝ) + 1 := by
  have hQ_pos : 0 < Q := by linarith
  have h0R : (1 : ℝ) ≤ (lam 0 : ℝ) := by exact_mod_cast h0
  rcases eq_or_ne t 0 with rfl | ht
  · have : 0 ≤ Q * Real.log (lam 0 : ℝ) := mul_nonneg hQ_pos.le (Real.log_nonneg h0R)
    simp; linarith
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht
    have hpow_bound : ∀ k ≤ t, (lam k : ℝ) ≤ (1 - 1 / Q) ^ k * (lam 0 : ℝ) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hstep := hdec j (by omega)
        have hih := ih (by omega)
        have hbase_nn : 0 ≤ 1 - 1 / Q := by
          have : 1 / Q ≤ 1 := (div_le_one hQ_pos).mpr hQ.le
          linarith
        calc (lam (j + 1) : ℝ)
            ≤ (1 - 1 / Q) * (lam j : ℝ) := hstep
          _ ≤ (1 - 1 / Q) * ((1 - 1 / Q) ^ j * (lam 0 : ℝ)) :=
              mul_le_mul_of_nonneg_left hih hbase_nn
          _ = (1 - 1 / Q) ^ (j + 1) * (lam 0 : ℝ) := by rw [pow_succ']; ring
    have htm1 := hpow_bound (t - 1) (by omega)
    have hlam_last : (1 : ℝ) ≤ (lam (t - 1) : ℝ) := by exact_mod_cast hlast ht1
    have h1_le_exp : 1 - 1 / Q ≤ Real.exp (-(1 / Q)) := by
      have := Real.add_one_le_exp (-(1 / Q))
      linarith
    have hbase_nn : 0 ≤ 1 - 1 / Q := by
      have : 1 / Q ≤ 1 := (div_le_one hQ_pos).mpr hQ.le
      linarith
    have hpow_exp : (1 - 1 / Q) ^ (t - 1) ≤ Real.exp (-(((t - 1 : ℕ) : ℝ) / Q)) := by
      calc (1 - 1 / Q) ^ (t - 1)
          ≤ (Real.exp (-(1 / Q))) ^ (t - 1) := pow_le_pow_left₀ hbase_nn h1_le_exp _
        _ = Real.exp (((t - 1 : ℕ) : ℝ) * (-(1 / Q))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(((t - 1 : ℕ) : ℝ) / Q)) := by congr 1; ring
    have hprod : (1 : ℝ) ≤ Real.exp (-(((t - 1 : ℕ) : ℝ) / Q)) * (lam 0 : ℝ) := by
      have hlam0_nn : (0 : ℝ) ≤ (lam 0 : ℝ) := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_right hpow_exp hlam0_nn
      linarith
    have hexp_le : Real.exp (((t - 1 : ℕ) : ℝ) / Q) ≤ (lam 0 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hprod (le_of_lt (Real.exp_pos (((t - 1 : ℕ) : ℝ) / Q)))
      rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
      exact hmul
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp] at hlog
    have hdiv := (div_le_iff₀ hQ_pos).mp hlog
    have ht_cast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
      rw [Nat.cast_sub ht1, Nat.cast_one]; ring
    linarith

/-- For `n ≥ 2`, `Real.log n ≤ 2 · Nat.log 2 n`. -/
theorem real_log_le_two_mul_natLog2 {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
  have hnat1 : 1 ≤ Nat.log 2 n := by
    have : 2 ^ 1 ≤ n := by omega
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr this
  have hlog2_n := realLog2_le_natLog2_add_one n
  have hlog_n : Real.log (n : ℝ) ≤ ((Nat.log 2 n : ℝ) + 1) * Real.log 2 :=
    (div_le_iff₀ hlog2_pos).mp hlog2_n
  have hnatR : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hnat1
  nlinarith

/-- For `1 ≤ m ≤ n * n` and `n ≥ 2`, `Real.log m ≤ 4 · Nat.log 2 n` and
`Real.log m + 1 ≤ 5 · Nat.log 2 n`. -/
theorem real_log_edges_le_four_mul_natLog2 {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (hmn : m ≤ n * n) :
    Real.log (m : ℝ) ≤ 4 * (Nat.log 2 n : ℝ) ∧
    Real.log (m : ℝ) + 1 ≤ 5 * (Nat.log 2 n : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmnR : (m : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; exact_mod_cast hmn
  have hlog_le : Real.log (m : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    calc Real.log (m : ℝ)
        ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hm_pos hmnR
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogn := real_log_le_two_mul_natLog2 hn
  have hnat1 : 1 ≤ Nat.log 2 n := by
    have : 2 ^ 1 ≤ n := by omega
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr this
  have hnatR : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hnat1
  exact ⟨by linarith, by linarith⟩

end VizingDet
