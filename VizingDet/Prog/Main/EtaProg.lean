module

public import Vizing.Prob.OracleGlue
public import VizingDet.Main.Arith
public import WordRAM.Module
public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
import Mathlib.Tactic.Linarith

/-!
# WordRAM computation of `cor44Eta Δ`

Computes `VizingDet.cor44Eta Δ = 10 * 2 ^ (Nat.sqrt (Nat.log 2 Δ) + 1)` in
`O(log₂ Δ + 1)` steps using zero memory and no procedure calls:

1. Compute `lg = Nat.log 2 Δ` by repeated halving.
2. Compute `r = Nat.sqrt lg` by incrementing `r` while `(r + 1)^2 ≤ lg`, maintaining
   `s = (r + 1)^2` additively (`s := s + r + r + 1`).
3. Compute `p = 20 * 2 ^ r = 10 * 2 ^ (r + 1)` by repeated doubling.

All intermediate values are at most `20 * (Δ + 1)`, so `20 * (Δ + 1) < 2 ^ w` suffices to
avoid word overflow.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing VizingDet

namespace VizingDet.Prog

/-- `cor44Eta Δ ≤ 20 * (Δ + 1)` for every `Δ : ℕ`. -/
theorem cor44Eta_le_twenty_mul_succ (Δ : ℕ) : cor44Eta Δ ≤ 20 * (Δ + 1) := by
  unfold cor44Eta
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · simp
  · have hsqrt_le : Nat.sqrt (Nat.log 2 Δ) ≤ Nat.log 2 Δ := Nat.sqrt_le_self _
    have hpow_le : 2 ^ Nat.sqrt (Nat.log 2 Δ) ≤ 2 ^ Nat.log 2 Δ :=
      Nat.pow_le_pow_right (by norm_num) hsqrt_le
    have hlog_le : 2 ^ Nat.log 2 Δ ≤ Δ := Nat.pow_log_le_self 2 hΔ
    rw [pow_succ]
    omega

/-- Leaf WordRAM procedure computing `VizingDet.cor44Eta Δ` with zero memory footprint. -/
wram_def cor44EtaProg (d) {
  lg := 0
  while 1 < d {
    d := d / 2
    lg := lg + 1
  }
  r := 0
  s := 1
  while s < lg + 1 {
    r := r + 1
    s := s + r + r + 1
  }
  p := 20
  i := 0
  while i < r {
    p := p + p
    i := i + 1
  }
  return p
}

theorem cor44EtaProg_noCalls (g : ℕ) : ¬ cor44EtaProg.DirectCalls g := by
  unfold cor44EtaProg; simp [Stmt.DirectCalls]

theorem cor44EtaProg_noRand : cor44EtaProg.NoRand := by
  unfold cor44EtaProg; simp [Stmt.NoRand]

/-- Specification of `cor44EtaProg`: returns `VizingDet.cor44Eta Δ` with zero memory footprint. -/
def cor44EtaSpec (w : ℕ) : Spec ℕ where
  pre Δ args := ⌜args = [Δ] ∧ 20 * (Δ + 1) < 2 ^ w⌝
  post Δ args r := ⌜args = [Δ] ∧ r = cor44Eta Δ⌝

/-- Explicit step bound for `cor44EtaProg`. -/
def cor44EtaCost (Δ : ℕ) : ℕ := 60 * Nat.log 2 Δ + 70

/-- `cor44EtaProg` computes `cor44Eta Δ` in at most `60 * Nat.log 2 Δ + 70` steps, respecting
every private memory region. -/
theorem cor44EtaProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some cor44EtaProg) :
    MeetsPriv w p f ((cor44EtaSpec w).withCost fun Δ _ => cor44EtaCost Δ) := by
  intro isPriv
  sep_enter Δ with hwb
  have hlog_le_Δ : Nat.log 2 Δ ≤ Δ := Nat.log_le_self 2 Δ
  have hsqrt_le_log : Nat.sqrt (Nat.log 2 Δ) ≤ Nat.log 2 Δ := Nat.sqrt_le_self _
  have hcor_le : cor44Eta Δ ≤ 20 * (Δ + 1) := cor44Eta_le_twenty_mul_succ Δ
  sep_step
  -- Loop 1: compute lg = Nat.log 2 Δ
  sep_while (fun q : ℕ × ℕ =>
    ⟨[q.1, q.2, 0, 0, 0, 0], (), q.1 ≤ Δ ∧ q.2 + Nat.log 2 q.1 = Nat.log 2 Δ,
      20 * Nat.log 2 q.1 + 40 * Nat.log 2 Δ + 60, []⟩)
    (fun q => q.1) from (Δ, 0) with ⟨cur, lg⟩
  · have hlog_step : Nat.log 2 cur = Nat.log 2 (cur / 2) + 1 :=
      Nat.log_of_one_lt_of_le (by norm_num) (by omega)
    sep_run
  · have hlog0 : Nat.log 2 cur = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by omega))
    have hlg_eq : lg = Nat.log 2 Δ := by omega
    subst hlg_eq
    sep_step
    sep_step
    -- Loop 2: compute r = Nat.sqrt (Nat.log 2 Δ)
    sep_while (fun q : ℕ × ℕ =>
      ⟨[cur, Nat.log 2 Δ, q.1, q.2, 0, 0], (),
        q.1 ≤ Nat.sqrt (Nat.log 2 Δ) ∧ q.2 = (q.1 + 1) * (q.1 + 1),
        20 * (Nat.sqrt (Nat.log 2 Δ) - q.1) + 20 * Nat.log 2 Δ + 40, []⟩)
      (fun q => Nat.sqrt (Nat.log 2 Δ) - q.1) from (0, 1) with ⟨r, s⟩
    · have hr_lt : r + 1 ≤ Nat.sqrt (Nat.log 2 Δ) :=
        Nat.le_sqrt.mpr (by nlinarith)
      have hs_bound : (r + 2) * (r + 2) ≤ 3 * Nat.log 2 Δ + 4 := by
        have hsq : (r + 1) * (r + 1) ≤ Nat.log 2 Δ := Nat.le_sqrt.mp hr_lt
        have hr1_le : r + 1 ≤ Nat.log 2 Δ := le_trans hr_lt hsqrt_le_log
        nlinarith
      sep_run
      nlinarith
    · have hr_ge : Nat.sqrt (Nat.log 2 Δ) ≤ r := by
        by_contra hlt
        have h1 : r + 1 ≤ Nat.sqrt (Nat.log 2 Δ) := by omega
        have h2 : (r + 1) * (r + 1) ≤ Nat.log 2 Δ := Nat.le_sqrt.mp h1
        omega
      have hr_eq : r = Nat.sqrt (Nat.log 2 Δ) := by omega
      subst hr_eq
      sep_step
      sep_step
      -- Loop 3: compute p = 20 * 2 ^ r = cor44Eta Δ
      sep_while (fun q : ℕ × ℕ =>
        ⟨[cur, Nat.log 2 Δ, Nat.sqrt (Nat.log 2 Δ), s, q.1, q.2], (),
          q.2 ≤ Nat.sqrt (Nat.log 2 Δ) ∧ q.1 = 20 * 2 ^ q.2,
          20 * (Nat.sqrt (Nat.log 2 Δ) - q.2) + 20, []⟩)
        (fun q => Nat.sqrt (Nat.log 2 Δ) - q.2) from (20, 0) with ⟨pv, iv⟩
      · have hpow_next : 20 * 2 ^ (iv + 1) ≤ cor44Eta Δ := by
          unfold cor44Eta
          have h1 : 2 ^ (iv + 1) ≤ 2 ^ Nat.sqrt (Nat.log 2 Δ) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [pow_succ]
          omega
        have hpow_step : pv + pv = 20 * 2 ^ (iv + 1) := by
          rw [pow_succ]; omega
        sep_run
      · have hiv_eq : iv = Nat.sqrt (Nat.log 2 Δ) := by omega
        subst hiv_eq
        have hpv_eq : pv = cor44Eta Δ := by
          unfold cor44Eta
          rw [pow_succ]
          omega
        sep_run
  · unfold cor44EtaCost; omega

/-- WordRAM module providing `cor44EtaProg`. -/
def cor44EtaMod : WordRAM.Module String := ⟨[("cor44Eta", fun _ => cor44EtaProg)]⟩

theorem cor44EtaMod_noRand : cor44EtaMod.NoRand := by
  intro p hmem idx
  simp only [cor44EtaMod, List.mem_singleton] at hmem
  subst hmem
  exact cor44EtaProg_noRand

end VizingDet.Prog
