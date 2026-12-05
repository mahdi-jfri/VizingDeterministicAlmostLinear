module

public import Vizing.Final.EulerColorArith
public import VizingDet.Main.Cor44
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Step-bound constants and arithmetic assembly for Theorem 1.1 (Section 4.1)

This file defines the explicit model-step constants for the deterministic Euler-partition
algorithm of Section 4.1 (`mainalg.tex`, lines 80–88) and proves the pure arithmetic step-bound
assembly lemma `thm11_step_bounds`:

* `detEulerNodeConst`: per-node deterministic Euler overhead constant `constEuler + 12`.
* `thm11TotalConstWith` / `thm11TotalConst`: constant for the real-exponent bound
  `O(m · 2^{13 √(log₂ Δ)} · log n + 1)` (and `O(m · 2^{14 √(log₂ Δ)} · log n + 1)` with Section 8's
  `O(log Δ)` balanced-tree factor per operation).
* `thm11DiscreteConstWith` / `thm11DiscreteConst`: constant for the discrete
  `2^{13 · ⌊√⌊log₂ Δ⌋⌋}` bound matching `VizingDet/Statement/Main.lean`.
* `thm11_step_bounds`: combines the base-case bound (`Δ ≤ 2`) and the recursive Euler + Corollary
  4.4 bounds (`3 ≤ Δ`, depth `eulerExactDepth Δ ≤ O(log Δ) ≤ 5 · 2^{√(log₂ Δ)}`) into all four
  final step bounds.
-/

@[expose] public section

namespace VizingDet

open Vizing

/-- Per-node Euler overhead constant `constEuler + 12` covering Euler partition
(`≤ constEuler · (m + 1)`), base-case coloring (`≤ 10 m + 1`), or combine + uncolor + relabel
(`≤ 12 m + 1`). -/
def detEulerNodeConst (constEuler : ℕ) : ℕ :=
  constEuler + 12

/-- Total model-step constant `30 · (constEuler + 12) + 25 · cor44StepConst 3 K_ext` for
Theorem 1.1's real-exponent bound `O(m · 2^{13 √(log₂ Δ)} · log n + 1)`. -/
def thm11TotalConstWith (constEuler K_ext : ℕ) : ℕ :=
  30 * detEulerNodeConst constEuler + 25 * cor44StepConst 3 K_ext

/-- Discrete total model-step constant `2^13 · thm11TotalConstWith constEuler K_ext` for the
`2^{13 · ⌊√⌊log₂ Δ⌋⌋}` bound matching `VizingDet/Statement/Main.lean`. -/
def thm11DiscreteConstWith (constEuler K_ext : ℕ) : ℕ :=
  2 ^ 13 * thm11TotalConstWith constEuler K_ext

/-- Specialized real-exponent constant with `Vizing.eulerPartitionAlgoOfModel` (`constEuler = 1`). -/
def thm11TotalConst (K_ext : ℕ) : ℕ :=
  thm11TotalConstWith 1 K_ext

/-- Specialized discrete constant with `Vizing.eulerPartitionAlgoOfModel` (`constEuler = 1`). -/
def thm11DiscreteConst (K_ext : ℕ) : ℕ :=
  thm11DiscreteConstWith 1 K_ext

/-- Pure arithmetic assembly for Theorem 1.1's four step bounds (base case `Δ ≤ 2` and recursive
case `3 ≤ Δ`), combining the Euler-partition overhead `O(D · m)` and Corollary 4.4's level-summed
bound `O(D · m · 2^{12 √(log₂ Δ)} · (log m + 1))` into `O(m · 2^{13 √(log₂ Δ)} · log n + 1)`
(and `O(m · 2^{14 √(log₂ Δ)} · log n + 1)` with Section 8's `O(log Δ)` BST factor). -/
theorem thm11_step_bounds {constEuler K_ext m Δ n eulerDet cor44St : ℕ}
    (hΔm : Δ ≤ m) (hm_sq : m ≤ n * n) (hmn2 : 1 ≤ m → 2 ≤ n) (hΔn : 3 ≤ Δ → 4 ≤ n)
    (hbase : Δ ≤ 2 → eulerDet + cor44St ≤ 10 * m + 1)
    (hdet : eulerDet ≤
      detEulerNodeConst constEuler *
        ((eulerExactDepth Δ + 1) * m + (2 ^ (eulerExactDepth Δ + 1) - 1)))
    (hcor : (cor44St : ℝ) ≤
      (cor44StepConst 3 K_ext : ℝ) * (eulerExactDepth Δ : ℝ) * (m : ℝ) *
        (2 : ℝ) ^ (12 * sqrtLog2 Δ) * (Real.log (m : ℝ) + 1)) :
    let total := eulerDet + cor44St
    let Ctot := thm11TotalConstWith constEuler K_ext
    let Cdisc := thm11DiscreteConstWith constEuler K_ext
    (total : ℝ) ≤
      (Ctot : ℝ) * ((m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) + 1) ∧
    ((total * (Nat.log 2 (Δ + 1) + 1) : ℕ) : ℝ) ≤
      (6 * Ctot : ℝ) * ((m : ℝ) * (2 : ℝ) ^ (14 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) + 1) ∧
    total ≤ Cdisc * (m * 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n + 1) ∧
    total * (Nat.log 2 (Δ + 1) + 1) ≤
      6 * Cdisc * (m * 2 ^ (14 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n + 1) := by
  set total := eulerDet + cor44St
  set D := eulerExactDepth Δ
  set Cnode := detEulerNodeConst constEuler
  set Ccor := cor44StepConst 3 K_ext
  set Ctot := thm11TotalConstWith constEuler K_ext
  set Cdisc := thm11DiscreteConstWith constEuler K_ext
  have hCnode_ge : 12 ≤ Cnode := by unfold Cnode detEulerNodeConst; omega
  have hCtot_ge : 360 ≤ Ctot := by unfold Ctot thm11TotalConstWith; omega
  have hCdisc_ge : 360 ≤ Cdisc := by
    have : Ctot ≤ Cdisc := by
      unfold Cdisc thm11DiscreteConstWith; exact Nat.le_mul_of_pos_left _ (by decide)
    omega
  by_cases hle2 : Δ ≤ 2
  · have ht := hbase hle2
    have hlogΔ : Nat.log 2 (Δ + 1) + 1 ≤ 2 := by interval_cases Δ <;> decide
    have h2_13 : (1 : ℝ) ≤ (2 : ℝ) ^ (13 * sqrtLog2 Δ) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (by norm_num) (sqrtLog2_nonneg Δ))
    have h2_14 : (1 : ℝ) ≤ (2 : ℝ) ^ (14 * sqrtLog2 Δ) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (by norm_num) (sqrtLog2_nonneg Δ))
    by_cases hm0 : m = 0
    · have ht1 : total ≤ 1 := by omega
      have hbst2 : total * (Nat.log 2 (Δ + 1) + 1) ≤ 2 :=
        le_trans (Nat.mul_le_mul ht1 hlogΔ) (by norm_num)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hm0]; simp only [Nat.cast_zero, zero_mul, zero_add, mul_one]
        exact le_trans (by exact_mod_cast ht1 : (total : ℝ) ≤ 1)
          (by exact_mod_cast (by omega : 1 ≤ Ctot))
      · rw [hm0]; simp only [Nat.cast_zero, zero_mul, zero_add, mul_one]
        exact le_trans (by exact_mod_cast hbst2 : ((total * (Nat.log 2 (Δ + 1) + 1) : ℕ) : ℝ) ≤ 2)
          (by exact_mod_cast (by omega : 2 ≤ 6 * Ctot))
      · rw [hm0]; simp; omega
      · rw [hm0]; simp; omega
    · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hn2 : 2 ≤ n := hmn2 hm_pos
      have hlogn1 : 1 ≤ Nat.log 2 n :=
        (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega : 2 ^ 1 ≤ n)
      have hpow13_ge1 : 1 ≤ 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) := Nat.one_le_pow _ _ (by omega)
      have hpow14_ge1 : 1 ≤ 2 ^ (14 * Nat.sqrt (Nat.log 2 Δ)) := Nat.one_le_pow _ _ (by omega)
      have h1_m : m ≤ m * 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n := by
        have hpos : 1 ≤ 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n :=
          Nat.mul_pos hpow13_ge1 hlogn1
        calc m = m * 1 := (Nat.mul_one m).symm
          _ ≤ m * (2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n) := Nat.mul_le_mul_left m hpos
          _ = m * 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n := (Nat.mul_assoc _ _ _).symm
      have h1_m14 : m ≤ m * 2 ^ (14 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n := by
        have hpos : 1 ≤ 2 ^ (14 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n :=
          Nat.mul_pos hpow14_ge1 hlogn1
        calc m = m * 1 := (Nat.mul_one m).symm
          _ ≤ m * (2 ^ (14 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n) := Nat.mul_le_mul_left m hpos
          _ = m * 2 ^ (14 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n := (Nat.mul_assoc _ _ _).symm
      have hlognR : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlogn1
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hm_le_r13 : (m : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) := by
        have h1 : (m : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) :=
          le_mul_of_one_le_right hm_nn h2_13
        exact le_trans h1
          (le_mul_of_one_le_right (mul_nonneg hm_nn (by linarith)) hlognR)
      have hm_le_r14 : (m : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (14 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) := by
        have h1 : (m : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (14 * sqrtLog2 Δ) :=
          le_mul_of_one_le_right hm_nn h2_14
        exact le_trans h1
          (le_mul_of_one_le_right (mul_nonneg hm_nn (by linarith)) hlognR)
      refine ⟨?_, ?_, ?_, ?_⟩
      · have htR : (total : ℝ) ≤ 10 * (m : ℝ) + 1 := by exact_mod_cast ht
        have h1 : 10 * (m : ℝ) + 1 ≤
            10 * ((m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) + 1) := by linarith
        have h2 : 10 * ((m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) + 1) ≤
            (Ctot : ℝ) * ((m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 10 ≤ Ctot)) (by linarith)
        linarith
      · have hbst : total * (Nat.log 2 (Δ + 1) + 1) ≤ 20 * m + 2 := by
          calc total * (Nat.log 2 (Δ + 1) + 1) ≤ (10 * m + 1) * 2 := Nat.mul_le_mul ht hlogΔ
            _ = 20 * m + 2 := by ring
        have hbstR : ((total * (Nat.log 2 (Δ + 1) + 1) : ℕ) : ℝ) ≤ 20 * (m : ℝ) + 2 := by
          exact_mod_cast hbst
        have h1 : 20 * (m : ℝ) + 2 ≤
            20 * ((m : ℝ) * (2 : ℝ) ^ (14 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) + 1) := by linarith
        have h2 : 20 * ((m : ℝ) * (2 : ℝ) ^ (14 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) + 1) ≤
            (6 * Ctot : ℝ) * ((m : ℝ) * (2 : ℝ) ^ (14 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 20 ≤ 6 * Ctot)) (by linarith)
        linarith
      · calc total ≤ 10 * m + 1 := ht
          _ ≤ 10 * (m * 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n + 1) := by omega
          _ ≤ Cdisc * (m * 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n + 1) :=
              Nat.mul_le_mul_right _ (by omega)
      · calc total * (Nat.log 2 (Δ + 1) + 1) ≤ (10 * m + 1) * 2 := Nat.mul_le_mul ht hlogΔ
          _ ≤ 20 * (m * 2 ^ (14 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n + 1) := by omega
          _ ≤ 6 * Cdisc * (m * 2 ^ (14 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n + 1) :=
              Nat.mul_le_mul_right _ (by omega)
  · have hΔ3 : 3 ≤ Δ := by omega
    have hm_pos : 1 ≤ m := by omega
    have hn4 : 4 ≤ n := hΔn hΔ3
    have hn2 : 2 ≤ n := by omega
    have hlogn1 : 1 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega : 2 ^ 1 ≤ n)
    have hD_pos : 1 ≤ D := eulerExactDepth_pos hΔ3
    have hD_le_log : D ≤ Nat.log 2 Δ + 1 := by
      unfold D eulerExactDepth
      have hnot : ¬ (Δ ≤ 2) := by omega
      simp only [hnot, ↓reduceIte]
      have := Nat.log_mono_right (b := 2) (by omega : Δ - 2 ≤ Δ)
      omega
    have hD_le_5pow : D ≤ 5 * 2 ^ Nat.sqrt (Nat.log 2 Δ) :=
      le_trans hD_le_log (natLog2_add_one_le_five_mul_two_pow_sqrt Δ)
    have hD_le_5rpow : (D : ℝ) ≤ 5 * (2 : ℝ) ^ sqrtLog2 Δ := by
      have h1 : (D : ℝ) ≤ 5 * (2 : ℝ) ^ Nat.sqrt (Nat.log 2 Δ) := by exact_mod_cast hD_le_5pow
      have h2 : (2 : ℝ) ^ Nat.sqrt (Nat.log 2 Δ) ≤ (2 : ℝ) ^ sqrtLog2 Δ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (natSqrt_natLog2_le_sqrtLog2 Δ)
      linarith
    have hdet_nat : eulerDet ≤ 6 * Cnode * D * m := by
      have h2pow : 2 ^ (D + 1) - 1 ≤ 4 * m := by
        have h2D : 2 ^ D ≤ 2 * (Δ - 2) := two_pow_eulerExactDepth_le hΔ3
        rw [pow_succ]; omega
      have hinner : (D + 1) * m + (2 ^ (D + 1) - 1) ≤ 6 * D * m := by
        have h1 : (D + 1) * m = D * m + m := Nat.succ_mul D m
        have h2 : m ≤ D * m := by simpa using Nat.mul_le_mul_right m hD_pos
        have h3 : 4 * m ≤ 4 * (D * m) := Nat.mul_le_mul_left 4 h2
        have h4 : 6 * D * m = D * m + D * m + 4 * (D * m) := by ring
        omega
      calc eulerDet ≤ Cnode * ((D + 1) * m + (2 ^ (D + 1) - 1)) := hdet
        _ ≤ Cnode * (6 * D * m) := Nat.mul_le_mul_left Cnode hinner
        _ = 6 * Cnode * D * m := by ring
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hCnode_nn : (0 : ℝ) ≤ (Cnode : ℝ) := Nat.cast_nonneg Cnode
    have hCcor_nn : (0 : ℝ) ≤ (Ccor : ℝ) := Nat.cast_nonneg Ccor
    have hCtot_nn : (0 : ℝ) ≤ (Ctot : ℝ) := Nat.cast_nonneg Ctot
    have hlogn_nn : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
    have h2_12_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (12 * sqrtLog2 Δ) :=
      le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
    have h2_13_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (13 * sqrtLog2 Δ) :=
      le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
    have hdet_R : (eulerDet : ℝ) ≤
        (30 * Cnode : ℝ) * (m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) := by
      have h1 : (eulerDet : ℝ) ≤ 6 * (Cnode : ℝ) * (D : ℝ) * (m : ℝ) := by exact_mod_cast hdet_nat
      have hfac6 : 0 ≤ 6 * (Cnode : ℝ) * (m : ℝ) :=
        mul_nonneg (mul_nonneg (by norm_num) hCnode_nn) hm_nn
      have h2 : 6 * (Cnode : ℝ) * (D : ℝ) * (m : ℝ) ≤
          30 * (Cnode : ℝ) * (m : ℝ) * (2 : ℝ) ^ sqrtLog2 Δ := by
        have := mul_le_mul_of_nonneg_left hD_le_5rpow hfac6
        linarith
      have hpow_le : (2 : ℝ) ^ sqrtLog2 Δ ≤ (2 : ℝ) ^ (13 * sqrtLog2 Δ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [sqrtLog2_nonneg Δ])
      have hfac30 : 0 ≤ 30 * (Cnode : ℝ) * (m : ℝ) :=
        mul_nonneg (mul_nonneg (by norm_num) hCnode_nn) hm_nn
      have h3 : 30 * (Cnode : ℝ) * (m : ℝ) * (2 : ℝ) ^ sqrtLog2 Δ ≤
          30 * (Cnode : ℝ) * (m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) :=
        mul_le_mul_of_nonneg_left hpow_le hfac30
      have h4 : 30 * (Cnode : ℝ) * (m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) ≤
          30 * (Cnode : ℝ) * (m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) :=
        le_mul_of_one_le_right (mul_nonneg hfac30 h2_13_nn) (by exact_mod_cast hlogn1)
      linarith
    have hcor_R : (cor44St : ℝ) ≤
        (25 * Ccor : ℝ) * (m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) := by
      have hlogm := (real_log_edges_le_four_mul_natLog2 hm_pos hn2 hm_sq).2
      have hlogm_nn : 0 ≤ Real.log (m : ℝ) + 1 := by
        have := Real.log_nonneg (by exact_mod_cast hm_pos : (1 : ℝ) ≤ (m : ℝ))
        linarith
      have hfac1 : 0 ≤ (Ccor : ℝ) * (m : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 Δ) *
          (Real.log (m : ℝ) + 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg hCcor_nn hm_nn) h2_12_nn) hlogm_nn
      have hstep1 : (Ccor : ℝ) * (D : ℝ) * (m : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 Δ) *
          (Real.log (m : ℝ) + 1) ≤
          (Ccor : ℝ) * (5 * (2 : ℝ) ^ sqrtLog2 Δ) * (m : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 Δ) *
            (Real.log (m : ℝ) + 1) := by
        have := mul_le_mul_of_nonneg_right hD_le_5rpow hfac1
        linarith
      have hpow_comb : (2 : ℝ) ^ sqrtLog2 Δ * (2 : ℝ) ^ (12 * sqrtLog2 Δ) =
          (2 : ℝ) ^ (13 * sqrtLog2 Δ) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have hstep2 : (Ccor : ℝ) * (5 * (2 : ℝ) ^ sqrtLog2 Δ) * (m : ℝ) *
          (2 : ℝ) ^ (12 * sqrtLog2 Δ) * (Real.log (m : ℝ) + 1) =
          5 * (Ccor : ℝ) * (m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) * (Real.log (m : ℝ) + 1) := by
        linear_combination 5 * (Ccor : ℝ) * (m : ℝ) * (Real.log (m : ℝ) + 1) * hpow_comb
      have hfac5 : 0 ≤ 5 * (Ccor : ℝ) * (m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCcor_nn) hm_nn) h2_13_nn
      have hstep3 : 5 * (Ccor : ℝ) * (m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) *
          (Real.log (m : ℝ) + 1) ≤
          (25 * Ccor : ℝ) * (m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlogm hfac5
        linarith
      linarith
    have htot_clean : (total : ℝ) ≤
        (Ctot : ℝ) * (m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) := by
      have hsum : (total : ℝ) = (eulerDet : ℝ) + (cor44St : ℝ) := by unfold total; push_cast; rfl
      have hCtot_R : (Ctot : ℝ) = 30 * (Cnode : ℝ) + 25 * (Ccor : ℝ) := by
        unfold Ctot thm11TotalConstWith; push_cast; ring
      rw [hsum, hCtot_R]
      linarith
    have hfac_tot : 0 ≤ (Ctot : ℝ) * (m : ℝ) * (Nat.log 2 n : ℝ) :=
      mul_nonneg (mul_nonneg hCtot_nn hm_nn) hlogn_nn
    have hbst_clean : ((total * (Nat.log 2 (Δ + 1) + 1) : ℕ) : ℝ) ≤
        (6 * Ctot : ℝ) * (m : ℝ) * (2 : ℝ) ^ (14 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) := by
      rw [Nat.cast_mul]
      have hbst_nn : (0 : ℝ) ≤ ((Nat.log 2 (Δ + 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 := mul_le_mul_of_nonneg_right htot_clean hbst_nn
      have habs := absorb_natLog2_succ_into_two_rpow_sqrtLog2 13 Δ
      have h13 : ((13 : ℕ) : ℝ) * sqrtLog2 Δ = 13 * sqrtLog2 Δ := by norm_num
      have h14 : (((13 + 1 : ℕ) : ℝ)) * sqrtLog2 Δ = 14 * sqrtLog2 Δ := by norm_num
      rw [h13, h14] at habs
      have h2 := mul_le_mul_of_nonneg_left habs hfac_tot
      linarith
    have hdisc_clean : total ≤
        Cdisc * (m * 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n) := by
      have hbridge := two_rpow_mul_sqrtLog2_le_two_pow_natSqrt 13 Δ
      have h13 : ((13 : ℕ) : ℝ) * sqrtLog2 Δ = 13 * sqrtLog2 Δ := by norm_num
      rw [h13] at hbridge
      have hR : (total : ℝ) ≤
          ((Cdisc * (m * 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n) : ℕ) : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hbridge hfac_tot
        unfold Cdisc thm11DiscreteConstWith
        push_cast at h1 ⊢
        linarith
      exact_mod_cast hR
    have hdisc_bst_clean : total * (Nat.log 2 (Δ + 1) + 1) ≤
        6 * Cdisc * (m * 2 ^ (14 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n) := by
      have habs := absorb_natLog2_succ_into_two_pow_sqrt 13 Δ
      calc total * (Nat.log 2 (Δ + 1) + 1)
          ≤ (Cdisc * (m * 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n)) *
              (Nat.log 2 (Δ + 1) + 1) := Nat.mul_le_mul_right _ hdisc_clean
        _ = Cdisc * m * Nat.log 2 n *
              ((Nat.log 2 (Δ + 1) + 1) * 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ))) := by ring
        _ ≤ Cdisc * m * Nat.log 2 n *
              (6 * 2 ^ ((13 + 1) * Nat.sqrt (Nat.log 2 Δ))) := Nat.mul_le_mul_left _ habs
        _ = 6 * Cdisc * (m * 2 ^ (14 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n) := by ring
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · exact le_trans hdisc_clean (Nat.mul_le_mul_left Cdisc (Nat.le_succ _))
    · exact le_trans hdisc_bst_clean (Nat.mul_le_mul_left (6 * Cdisc) (Nat.le_succ _))

end VizingDet
