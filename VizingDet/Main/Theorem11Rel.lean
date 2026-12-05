module

public import Vizing.Final.EulerHelpers
public import Vizing.Final.MultiEulerBridge
public import VizingDet.Main.Cor44Rel
public import VizingDet.Main.Theorem11Arith
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relational node and recursion lemmas for Theorem 1.1 (Section 4.1)

This file factors the deterministic Euler-partition recursion of Section 4.1 (`mainalg.tex:80-88`)
into implementation-independent **relational** lemmas so both the functional model
(`VizingDet/Main/Theorem11.lean`) and upcoming deterministic WordRAM program proofs (modeled on
`Vizing.Sec10Prog.eulerColorOSpec`) can share the same correctness, uncolored-edge, counter-halving,
and step-budget arguments:

* **Halving guard counter (`ctr`):**
  `pos_of_two_pow_eulerExactDepth_le`, `two_pow_eulerExactDepth_half_le`, and
  `two_pow_eulerExactDepth_le_two_mul_add_one` relate the guard counter `2 ^ eulerExactDepth B ≤ ctr`
  (matching `Vizing.Sec10Prog.eulerColorOSpec`) across recursive calls `B ↦ B / 2 + 1`.
* **Recursive node step budgets (`ℕ`):**
  `detEulerDetBudget`, `detEulerCor44BudgetNat`, and `detEulerNodeBudgetNat` express the step
  budget of a node as a pure-`ℕ` function of `(mH, B, logN)` (with `eulerExactDepth B` levels left
  and parametric exponent `E_exp`, covering `E_exp = 12` for abstract models and `E_exp = 13` for
  WordRAM programs with `O(log Δ)` BST overhead), proved to satisfy the base case
  (`detEulerNodeBudgetNat_base`), the recursive split inequality (`detEulerNodeBudgetNat_step`),
  and the root bound (`detEulerNodeBudgetNat_root_le`, giving `O(m · 2^{(E_exp + 1) √(log₂ Δ)} · log n + 1)`).
* **Drop-bound bridge (`cor44_pre_of_drop_bound`, `combine_uncolor_cor44_pre`):**
  from any Euler partition `E₁ ⊔ E₂ = H.edges` with `Δ(Hᵢ) ≤ ⌊Δ(H)/2⌋ + 1` and any partial
  `(Δ(H) + 1)`-coloring `χDrop` satisfying `K · λ ≤ s · m(H)` (matching both `Vizing.uncolorAndRelabel`
  and `Vizing.combineUncolorRelabelModel_spec`), concludes `Δ(H) · λ ≤ 3 · m(H)`.
* **Relational node postconditions (`DetEulerNodePost` and `DetEulerNodePostNat`):**
  from any results of the two recursive halves and of Corollary 4.4 satisfying their postconditions,
  proves the parent node's postcondition (`detEulerNode_base_rel`, `detEulerNode_step_rel`,
  `detEulerNodeNat_base_rel`, `detEulerNodeNat_step_rel`) and root-level bounds
  (`detEulerNode_root_rel`, `detEulerNodeNat_root_rel`).
-/

@[expose] public section

namespace VizingDet

open Vizing

/-! ### Guard counter halving lemmas (matching `Vizing.Sec10Prog.eulerColorOSpec`) -/

/-- Any counter satisfying `2 ^ eulerExactDepth B ≤ ctr` is strictly positive, so the guarded
branch `if ctr { ... }` is taken. -/
theorem pos_of_two_pow_eulerExactDepth_le {B ctr : ℕ} (hctr : 2 ^ eulerExactDepth B ≤ ctr) :
    0 < ctr :=
  lt_of_lt_of_le (Nat.one_le_pow _ _ (by omega)) hctr

/-- At an internal node (`3 ≤ B`), halving a counter satisfying `2 ^ eulerExactDepth B ≤ ctr`
preserves the guard invariant for both children with degree upper bound `B / 2 + 1`. -/
theorem two_pow_eulerExactDepth_half_le {B ctr : ℕ} (hB : 3 ≤ B)
    (hctr : 2 ^ eulerExactDepth B ≤ ctr) :
    2 ^ eulerExactDepth (B / 2 + 1) ≤ ctr / 2 := by
  have hk : eulerExactDepth (B / 2 + 1) + 1 = eulerExactDepth B := eulerExactDepth_step hB
  rw [← hk, pow_succ] at hctr
  omega

/-- Root-level counter upper bound: `2 ^ eulerExactDepth Δ ≤ 2 * Δ + 1` for every `Δ : ℕ`, so a
top-level driver can pass `ctr = 2 * Δ + 1` (fitting in `O(Δ)` word values). -/
theorem two_pow_eulerExactDepth_le_two_mul_add_one (Δ : ℕ) :
    2 ^ eulerExactDepth Δ ≤ 2 * Δ + 1 := by
  by_cases hle2 : Δ ≤ 2
  · rw [eulerExactDepth_of_le_two hle2]; omega
  · have h3 : 3 ≤ Δ := by omega
    have h := two_pow_eulerExactDepth_le h3
    omega

/-! ### Pure-`ℕ` recursive node budgets (function of edges `mH` and depth left `eulerExactDepth B`) -/

/-- Deterministic Euler-partition overhead budget for a node with `mH` edges and degree upper bound
`B` (`k = eulerExactDepth B` recursive levels left). -/
def detEulerDetBudget (C_node mH B : ℕ) : ℕ :=
  C_node * ((eulerExactDepth B + 1) * mH + (2 ^ (eulerExactDepth B + 1) - 1))

/-- Pure-`ℕ` Corollary 4.4 step budget summed over the subtree of a node with `mH` edges, degree
upper bound `B`, discrete exponent `E_exp` (`12` for abstract models, `13` with Section 8 BST
overhead), and global logarithmic factor `logN` (e.g. `Nat.log 2 n`). -/
def detEulerCor44BudgetNat (C_cor E_exp mH B logN : ℕ) : ℕ :=
  C_cor * eulerExactDepth B * mH * 2 ^ (E_exp * Nat.sqrt (Nat.log 2 B)) * logN

/-- Total pure-`ℕ` recursive node step budget suitable for a WordRAM `OSpec.withCost` specification
parameterized by `mH = x.sub.length`, `B = x.B`, and `logN = Nat.log 2 x.n`. -/
def detEulerNodeBudgetNat (C_node C_cor E_exp mH B logN : ℕ) : ℕ :=
  detEulerDetBudget C_node mH B + detEulerCor44BudgetNat C_cor E_exp mH B logN

/-- Base-case bound for `detEulerDetBudget`: `C_node * (mH + 1)` fits in the node's deterministic
budget for every degree upper bound `B`. -/
theorem detEulerDetBudget_base (C_node mH B : ℕ) :
    C_node * (mH + 1) ≤ detEulerDetBudget C_node mH B := by
  unfold detEulerDetBudget
  set k := eulerExactDepth B
  have h2pow : 1 ≤ 2 ^ (k + 1) - 1 := by
    have h2 : 2 ≤ 2 ^ (k + 1) := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ k + 1)
      simpa using this
    omega
  have hm : mH ≤ (k + 1) * mH := by
    simpa using Nat.mul_le_mul_right mH (by omega : 1 ≤ k + 1)
  exact Nat.mul_le_mul_left C_node (by omega)

/-- Exact split identity for `detEulerDetBudget` when `3 ≤ B` and `m₁ + m₂ = mH`. -/
theorem detEulerDetBudget_step {C_node mH m₁ m₂ B : ℕ} (hB : 3 ≤ B) (hm : m₁ + m₂ = mH) :
    C_node * (mH + 1) + detEulerDetBudget C_node m₁ (B / 2 + 1) +
      detEulerDetBudget C_node m₂ (B / 2 + 1) =
    detEulerDetBudget C_node mH B := by
  unfold detEulerDetBudget
  set k := eulerExactDepth B
  set k' := eulerExactDepth (B / 2 + 1)
  have hk : k' + 1 = k := eulerExactDepth_step hB
  have hpow_ge : 1 ≤ 2 ^ (k' + 1) := Nat.one_le_pow _ _ (by omega)
  have hinner : (k + 1) * mH + (2 ^ (k + 1) - 1) =
      (mH + 1) + ((k' + 1) * m₁ + (2 ^ (k' + 1) - 1)) +
        ((k' + 1) * m₂ + (2 ^ (k' + 1) - 1)) := by
    have hk1 : k + 1 = (k' + 1) + 1 := by omega
    rw [hk1, pow_succ]
    have hmul : ((k' + 1) + 1) * mH = mH + (k' + 1) * m₁ + (k' + 1) * m₂ := by
      rw [← hm]; ring
    omega
  rw [hinner]; ring

/-- Recursive split inequality for `detEulerCor44BudgetNat`: combining one Corollary 4.4 call at
degree `ΔH ≤ B` with the two child budgets at `B' = B / 2 + 1` stays within the parent budget. -/
theorem detEulerCor44BudgetNat_step {C_cor E_exp mH m₁ m₂ ΔH B logN : ℕ}
    (hB : 3 ≤ B) (hΔH : ΔH ≤ B) (hm : m₁ + m₂ = mH) :
    C_cor * mH * 2 ^ (E_exp * Nat.sqrt (Nat.log 2 ΔH)) * logN +
      detEulerCor44BudgetNat C_cor E_exp m₁ (B / 2 + 1) logN +
      detEulerCor44BudgetNat C_cor E_exp m₂ (B / 2 + 1) logN ≤
    detEulerCor44BudgetNat C_cor E_exp mH B logN := by
  unfold detEulerCor44BudgetNat
  set k := eulerExactDepth B
  set k' := eulerExactDepth (B / 2 + 1)
  have hk : k' + 1 = k := eulerExactDepth_step hB
  have hB'_le : B / 2 + 1 ≤ B := by omega
  have hpow_H : 2 ^ (E_exp * Nat.sqrt (Nat.log 2 ΔH)) ≤
      2 ^ (E_exp * Nat.sqrt (Nat.log 2 B)) :=
    Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_left E_exp (Nat.sqrt_le_sqrt (Nat.log_mono_right hΔH)))
  have hpow_B' : 2 ^ (E_exp * Nat.sqrt (Nat.log 2 (B / 2 + 1))) ≤
      2 ^ (E_exp * Nat.sqrt (Nat.log 2 B)) :=
    Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_left E_exp (Nat.sqrt_le_sqrt (Nat.log_mono_right hB'_le)))
  set P := 2 ^ (E_exp * Nat.sqrt (Nat.log 2 B))
  have h0 : C_cor * mH * 2 ^ (E_exp * Nat.sqrt (Nat.log 2 ΔH)) * logN ≤
      C_cor * mH * P * logN :=
    Nat.mul_le_mul_right logN (Nat.mul_le_mul_left (C_cor * mH) hpow_H)
  have h1 : C_cor * k' * m₁ * 2 ^ (E_exp * Nat.sqrt (Nat.log 2 (B / 2 + 1))) * logN ≤
      C_cor * k' * m₁ * P * logN :=
    Nat.mul_le_mul_right logN (Nat.mul_le_mul_left (C_cor * k' * m₁) hpow_B')
  have h2 : C_cor * k' * m₂ * 2 ^ (E_exp * Nat.sqrt (Nat.log 2 (B / 2 + 1))) * logN ≤
      C_cor * k' * m₂ * P * logN :=
    Nat.mul_le_mul_right logN (Nat.mul_le_mul_left (C_cor * k' * m₂) hpow_B')
  have hsum : C_cor * mH * P * logN + C_cor * k' * m₁ * P * logN + C_cor * k' * m₂ * P * logN =
      C_cor * k * mH * P * logN := by
    rw [← hk, ← hm]; ring
  omega

/-- Base-case inequality for `detEulerNodeBudgetNat`. -/
theorem detEulerNodeBudgetNat_base (C_node C_cor E_exp mH B logN : ℕ) :
    C_node * (mH + 1) ≤ detEulerNodeBudgetNat C_node C_cor E_exp mH B logN :=
  le_trans (detEulerDetBudget_base C_node mH B) (Nat.le_add_right _ _)

/-- Recursive step inequality for `detEulerNodeBudgetNat`: local deterministic work plus the two
child budgets plus local Corollary 4.4 work fit in the parent node's budget. -/
theorem detEulerNodeBudgetNat_step {C_node C_cor E_exp mH m₁ m₂ ΔH B logN : ℕ}
    (hB : 3 ≤ B) (hΔH : ΔH ≤ B) (hm : m₁ + m₂ = mH) :
    C_node * (mH + 1) +
      detEulerNodeBudgetNat C_node C_cor E_exp m₁ (B / 2 + 1) logN +
      detEulerNodeBudgetNat C_node C_cor E_exp m₂ (B / 2 + 1) logN +
      C_cor * mH * 2 ^ (E_exp * Nat.sqrt (Nat.log 2 ΔH)) * logN ≤
    detEulerNodeBudgetNat C_node C_cor E_exp mH B logN := by
  have hdet := detEulerDetBudget_step (C_node := C_node) hB hm
  have hcor := detEulerCor44BudgetNat_step (C_cor := C_cor) (E_exp := E_exp) (logN := logN)
    hB hΔH hm
  unfold detEulerNodeBudgetNat
  omega

/-- Root-level specialization of `detEulerNodeBudgetNat` at `B = Δ` and `logN = Nat.log 2 n`:
absorbs `eulerExactDepth Δ ≤ 5 · 2^{√(log₂ Δ)}` into one extra factor of `2^{√(log₂ Δ)}`, yielding
`(30 * C_node + 5 * C_cor) * (m * 2 ^ ((E_exp + 1) * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n + 1)`.
With `E_exp = 13` (Corollary 4.4 with Section 8 BST overhead), this gives `2^{14 · ⌊√⌊log₂ Δ⌋⌋}`,
matching `DeterministicEdgeColoringStatement` in `VizingDet/Statement/Main.lean`. -/
theorem detEulerNodeBudgetNat_root_le {C_node C_cor E_exp m Δ n : ℕ}
    (hΔm : Δ ≤ m) (hmn2 : 1 ≤ m → 2 ≤ n) (hΔn : 3 ≤ Δ → 4 ≤ n) :
    detEulerNodeBudgetNat C_node C_cor E_exp m Δ (Nat.log 2 n) ≤
      (30 * C_node + 5 * C_cor) *
        (m * 2 ^ ((E_exp + 1) * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n + 1) := by
  unfold detEulerNodeBudgetNat detEulerDetBudget detEulerCor44BudgetNat
  set D := eulerExactDepth Δ
  set s := Nat.sqrt (Nat.log 2 Δ)
  set P := 2 ^ ((E_exp + 1) * s)
  set logN := Nat.log 2 n
  by_cases hle2 : Δ ≤ 2
  · have hD0 : D = 0 := eulerExactDepth_of_le_two hle2
    rw [hD0]
    simp only [Nat.zero_add, Nat.one_mul, Nat.pow_one, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    have hsub : 2 - 1 = 1 := rfl
    rw [hsub]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [Nat.zero_add, Nat.mul_one, Nat.zero_mul]
      omega
    · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hn2 : 2 ≤ n := hmn2 hm_pos
      have hlogn1 : 1 ≤ logN :=
        (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega : 2 ^ 1 ≤ n)
      have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
      have hm_le : m ≤ m * P * logN := by
        have hpos : 1 ≤ P * logN := Nat.mul_pos hP1 hlogn1
        calc m = m * 1 := (Nat.mul_one m).symm
          _ ≤ m * (P * logN) := Nat.mul_le_mul_left m hpos
          _ = m * P * logN := (Nat.mul_assoc m P logN).symm
      calc C_node * (m + 1) ≤ C_node * (m * P * logN + 1) := Nat.mul_le_mul_left C_node (by omega)
        _ ≤ (30 * C_node + 5 * C_cor) * (m * P * logN + 1) :=
            Nat.mul_le_mul_right _ (by omega)
  · have hΔ3 : 3 ≤ Δ := by omega
    have hm_pos : 1 ≤ m := by omega
    have hn4 : 4 ≤ n := hΔn hΔ3
    have hlogn1 : 1 ≤ logN :=
      (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega : 2 ^ 1 ≤ n)
    have hD_pos : 1 ≤ D := eulerExactDepth_pos hΔ3
    have hD_le_log : D ≤ Nat.log 2 Δ + 1 := by
      unfold D eulerExactDepth
      have hnot : ¬ (Δ ≤ 2) := by omega
      simp only [hnot, ↓reduceIte]
      have := Nat.log_mono_right (b := 2) (by omega : Δ - 2 ≤ Δ)
      omega
    have hD_le_5pow : D ≤ 5 * 2 ^ s :=
      le_trans hD_le_log (natLog2_add_one_le_five_mul_two_pow_sqrt Δ)
    have h2pow : 2 ^ (D + 1) - 1 ≤ 4 * m := by
      have h2D : 2 ^ D ≤ 2 * (Δ - 2) := two_pow_eulerExactDepth_le hΔ3
      rw [pow_succ]; omega
    have hdet_6 : C_node * ((D + 1) * m + (2 ^ (D + 1) - 1)) ≤ 6 * C_node * D * m := by
      have hinner : (D + 1) * m + (2 ^ (D + 1) - 1) ≤ 6 * D * m := by
        have h1 : (D + 1) * m = D * m + m := Nat.succ_mul D m
        have h2 : m ≤ D * m := by simpa using Nat.mul_le_mul_right m hD_pos
        have h3 : 4 * m ≤ 4 * (D * m) := Nat.mul_le_mul_left 4 h2
        have h4 : 6 * D * m = D * m + D * m + 4 * (D * m) := by ring
        omega
      calc C_node * ((D + 1) * m + (2 ^ (D + 1) - 1))
          ≤ C_node * (6 * D * m) := Nat.mul_le_mul_left C_node hinner
        _ = 6 * C_node * D * m := by ring
    have hpow_s_le_P : 2 ^ s ≤ P := by
      unfold P
      exact Nat.pow_le_pow_right (by omega) (by simpa using Nat.mul_le_mul_right s (by omega : 1 ≤ E_exp + 1))
    have hdet_root : C_node * ((D + 1) * m + (2 ^ (D + 1) - 1)) ≤
        30 * C_node * (m * P * logN) := by
      have h1 : 6 * C_node * D * m ≤ 6 * C_node * (5 * 2 ^ s) * m :=
        Nat.mul_le_mul_right m (Nat.mul_le_mul_left (6 * C_node) hD_le_5pow)
      have h2 : 6 * C_node * (5 * 2 ^ s) * m = 30 * C_node * m * 2 ^ s := by ring
      have h3 : 30 * C_node * m * 2 ^ s ≤ 30 * C_node * m * P :=
        Nat.mul_le_mul_left (30 * C_node * m) hpow_s_le_P
      have h4 : 30 * C_node * m * P ≤ 30 * C_node * m * P * logN := by
        simpa using Nat.mul_le_mul_left (30 * C_node * m * P) hlogn1
      have h5 : 30 * C_node * m * P * logN = 30 * C_node * (m * P * logN) := by ring
      omega
    have hpow_comb : 2 ^ s * 2 ^ (E_exp * s) = P := by
      unfold P
      rw [← pow_add]
      congr 1; ring
    have hcor_root : C_cor * D * m * 2 ^ (E_exp * s) * logN ≤
        5 * C_cor * (m * P * logN) := by
      have h1 : C_cor * D * m * 2 ^ (E_exp * s) * logN ≤
          C_cor * (5 * 2 ^ s) * m * 2 ^ (E_exp * s) * logN := by
        have ha := Nat.mul_le_mul_left C_cor hD_le_5pow
        have hb := Nat.mul_le_mul_right m ha
        have hc := Nat.mul_le_mul_right (2 ^ (E_exp * s)) hb
        exact Nat.mul_le_mul_right logN hc
      have h2 : C_cor * (5 * 2 ^ s) * m * 2 ^ (E_exp * s) * logN =
          5 * C_cor * (m * (2 ^ s * 2 ^ (E_exp * s)) * logN) := by ring
      rw [h2, hpow_comb] at h1
      exact h1
    have hsum : (30 * C_node + 5 * C_cor) * (m * P * logN) =
        30 * C_node * (m * P * logN) + 5 * C_cor * (m * P * logN) := Nat.add_mul _ _ _
    have hle_succ : (30 * C_node + 5 * C_cor) * (m * P * logN) ≤
        (30 * C_node + 5 * C_cor) * (m * P * logN + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    omega

/-! ### Drop-bound bridge from Euler partition + combine/uncolor to Corollary 4.4 -/

/-- **Drop-bound bridge to Corollary 4.4:**
at an internal node `H` (`3 ≤ H.maxDeg`) partitioned into edge-disjoint `H₁, H₂` with
`H₁.maxDeg ≤ H.maxDeg / 2 + 1` and `H₂.maxDeg ≤ H.maxDeg / 2 + 1`, let
`K = (H₁.maxDeg + 1) + (H₂.maxDeg + 1)` and `s = K - (H.maxDeg + 1)`.
Then `s ≤ 3`, `H.maxDeg + 1 ≤ K`, `K - s = H.maxDeg + 1`, and ANY coloring `χDrop` satisfying
`K * (H.uncolored χDrop).card ≤ s * H.edges.card` (such as the output of `Vizing.uncolorAndRelabel`
or `Vizing.combineUncolorRelabelModel_spec` from `Vizing/Sec10Prog/BaseCombineModel.lean`) satisfies
Corollary 4.4's precondition `H.maxDeg * (H.uncolored χDrop).card ≤ 3 * H.edges.card`. -/
theorem cor44_pre_of_drop_bound {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : EdgeGraph V E} {E₁ E₂ : Finset E}
    (hdisj : Disjoint E₁ E₂) (hunion : E₁ ∪ E₂ = H.edges)
    (h₁ : E₁ ⊆ H.edges) (h₂ : E₂ ⊆ H.edges)
    (hΔ₁ : (H.restrict E₁ h₁).maxDeg ≤ H.maxDeg / 2 + 1)
    (hΔ₂ : (H.restrict E₂ h₂).maxDeg ≤ H.maxDeg / 2 + 1)
    {χDrop : E → Option ℕ}
    (hdrop : ((H.restrict E₁ h₁).maxDeg + 1 + ((H.restrict E₂ h₂).maxDeg + 1)) *
        (H.uncolored χDrop).card ≤
      (((H.restrict E₁ h₁).maxDeg + 1 + ((H.restrict E₂ h₂).maxDeg + 1)) - (H.maxDeg + 1)) *
        H.edges.card) :
    let K := ((H.restrict E₁ h₁).maxDeg + 1) + ((H.restrict E₂ h₂).maxDeg + 1)
    let s := K - (H.maxDeg + 1)
    s ≤ 3 ∧ H.maxDeg + 1 ≤ K ∧ K - s = H.maxDeg + 1 ∧
    H.maxDeg * (H.uncolored χDrop).card ≤ 3 * H.edges.card := by
  have hΔ_sum : H.maxDeg ≤ (H.restrict E₁ h₁).maxDeg + (H.restrict E₂ h₂).maxDeg :=
    EdgeGraph.maxDeg_le_add_of_partition hdisj hunion h₁ h₂
  set K := ((H.restrict E₁ h₁).maxDeg + 1) + ((H.restrict E₂ h₂).maxDeg + 1)
  set s := K - (H.maxDeg + 1)
  have hs_le_3 : s ≤ 3 := by omega
  have hΔ1_le_K : H.maxDeg + 1 ≤ K := by omega
  have hK_sub_s : K - s = H.maxDeg + 1 := by omega
  have hlam : H.maxDeg * (H.uncolored χDrop).card ≤ 3 * H.edges.card :=
    calc H.maxDeg * (H.uncolored χDrop).card
        ≤ K * (H.uncolored χDrop).card := Nat.mul_le_mul_right _ (by omega)
      _ ≤ s * H.edges.card := hdrop
      _ ≤ 3 * H.edges.card := Nat.mul_le_mul_right _ hs_le_3
  exact ⟨hs_le_3, hΔ1_le_K, hK_sub_s, hlam⟩

/-- Specialization of `cor44_pre_of_drop_bound` to `Vizing.combineColorings` +
`Vizing.uncolorAndRelabel` on any two full colorings `χ₁, χ₂` of `H₁, H₂`. -/
theorem combine_uncolor_cor44_pre {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : EdgeGraph V E} {E₁ E₂ : Finset E}
    (hdisj : Disjoint E₁ E₂) (hunion : E₁ ∪ E₂ = H.edges)
    (h₁ : E₁ ⊆ H.edges) (h₂ : E₂ ⊆ H.edges)
    (hΔ₁ : (H.restrict E₁ h₁).maxDeg ≤ H.maxDeg / 2 + 1)
    (hΔ₂ : (H.restrict E₂ h₂).maxDeg ≤ H.maxDeg / 2 + 1)
    {χ₁ χ₂ : E → Option ℕ}
    (hfull₁ : (H.restrict E₁ h₁).IsFullColoring ((H.restrict E₁ h₁).maxDeg + 1) χ₁)
    (hfull₂ : (H.restrict E₂ h₂).IsFullColoring ((H.restrict E₂ h₂).maxDeg + 1) χ₂) :
    let H₁ := H.restrict E₁ h₁
    let H₂ := H.restrict E₂ h₂
    let χComb := combineColorings E₁ (H₁.maxDeg + 1) χ₁ χ₂
    let K := (H₁.maxDeg + 1) + (H₂.maxDeg + 1)
    let s := K - (H.maxDeg + 1)
    let χDrop := uncolorAndRelabel H χComb K s
    H.IsPartialColoring (H.maxDeg + 1) χDrop ∧
    H.maxDeg * (H.uncolored χDrop).card ≤ 3 * H.edges.card := by
  set H₁ := H.restrict E₁ h₁
  set H₂ := H.restrict E₂ h₂
  set χComb := combineColorings E₁ (H₁.maxDeg + 1) χ₁ χ₂
  set K := (H₁.maxDeg + 1) + (H₂.maxDeg + 1)
  set s := K - (H.maxDeg + 1)
  set χDrop := uncolorAndRelabel H χComb K s
  have hcomb := combineColorings_spec hdisj hunion h₁ h₂ hfull₁.1 hfull₂.1
  have hunc₁ : (H₁.uncolored χ₁).card = 0 := by
    rw [(EdgeGraph.isFullColoring_iff_uncolored_empty.mp hfull₁).2, Finset.card_empty]
  have hunc₂ : (H₂.uncolored χ₂).card = 0 := by
    rw [(EdgeGraph.isFullColoring_iff_uncolored_empty.mp hfull₂).2, Finset.card_empty]
  have hcomb_unc : (H.uncolored χComb).card = 0 := by
    rw [show (H.uncolored χComb).card = (H₁.uncolored χ₁).card + (H₂.uncolored χ₂).card from hcomb.2,
      hunc₁, hunc₂]
  have hdrop := uncolorAndRelabel_spec hcomb.1 (by omega : s ≤ K)
  have hlam_eq : (H.uncolored χDrop).card =
      ∑ c ∈ pickSmallest (fun c => (H.colorClass χComb c).card) s (Finset.Icc 1 K),
        (H.colorClass χComb c).card := by
    rw [hdrop.2.1, hcomb_unc, Nat.zero_add]
  have hdrop_bound : K * (H.uncolored χDrop).card ≤ s * H.edges.card := by
    rw [hlam_eq]; exact hdrop.2.2
  have hpre := cor44_pre_of_drop_bound hdisj hunion h₁ h₂ hΔ₁ hΔ₂ hdrop_bound
  have hcol : H.IsPartialColoring (H.maxDeg + 1) χDrop := by
    rw [← hpre.2.2.1]; exact hdrop.1
  exact ⟨hcol, hpre.2.2.2⟩

/-! ### Relational node postcondition (real-exponent form for the abstract model) -/

/-- Relational postcondition of one recursion node `H` of Theorem 1.1 in the real-exponent form
(separate deterministic Euler steps and Corollary 4.4 steps bounded in terms of `M ≥ H.edges.card`,
with no `n` term). -/
structure DetEulerNodePost {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : EdgeGraph V E) (C_node C_cor B M : ℕ)
    (χ : E → Option ℕ) (eulerDet cor44St : ℕ) : Prop where
  isFull : H.IsFullColoring (H.maxDeg + 1) χ
  detSteps_le : eulerDet ≤ detEulerDetBudget C_node H.edges.card B
  cor44Steps_le :
    (cor44St : ℝ) ≤
      (C_cor : ℝ) * (eulerExactDepth B : ℝ) * (H.edges.card : ℝ) *
        (2 : ℝ) ^ (12 * sqrtLog2 B) * (Real.log (M : ℝ) + 1)

/-- **Base-case relational node lemma (real-exponent form):**
any full `(H.maxDeg + 1)`-coloring of `H` computed in at most `C_node * (H.edges.card + 1)` steps
(with `0` Corollary 4.4 steps) satisfies `DetEulerNodePost` for every upper bound `B` and `M`. -/
theorem detEulerNode_base_rel {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : EdgeGraph V E} {C_node C_cor B M baseSteps : ℕ} {χ : E → Option ℕ}
    (hfull : H.IsFullColoring (H.maxDeg + 1) χ)
    (hsteps : baseSteps ≤ C_node * (H.edges.card + 1)) :
    DetEulerNodePost H C_node C_cor B M χ baseSteps 0 := by
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) + 1 := by
    rcases eq_or_ne M 0 with rfl | hM0
    · simp
    · have := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hM0 : (1 : ℝ) ≤ (M : ℝ))
      linarith
  have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (12 * sqrtLog2 B) :=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨hfull, le_trans hsteps (detEulerDetBudget_base C_node H.edges.card B), ?_⟩
  simp only [Nat.cast_zero]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) h2_nn) hlogM_nn

/-- **Recursive-node relational lemma (real-exponent form):**
from any edge partition `E₁ ⊔ E₂ = H.edges` at an internal node `H` (`3 ≤ H.maxDeg ≤ B`,
`H.edges.card ≤ M`), any two child results satisfying `DetEulerNodePost` at degree bound
`B / 2 + 1`, any Corollary 4.4 result satisfying `Cor44RelPost`, and local deterministic overhead
`nodeDet ≤ C_node * (H.edges.card + 1)`, proves `DetEulerNodePost` for the parent node `H`. -/
theorem detEulerNode_step_rel {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : EdgeGraph V E} {E₁ E₂ : Finset E}
    {C_node C_cor B M nodeDet det₁ det₂ corNode cor₁ cor₂ : ℕ}
    {χ₁ χ₂ χ' : E → Option ℕ}
    (hΔ3 : 3 ≤ H.maxDeg) (hB : H.maxDeg ≤ B) (hM : H.edges.card ≤ M)
    (hdisj : Disjoint E₁ E₂) (hunion : E₁ ∪ E₂ = H.edges)
    (h₁ : E₁ ⊆ H.edges) (h₂ : E₂ ⊆ H.edges)
    (hres₁ : DetEulerNodePost (H.restrict E₁ h₁) C_node C_cor (B / 2 + 1) M χ₁ det₁ cor₁)
    (hres₂ : DetEulerNodePost (H.restrict E₂ h₂) C_node C_cor (B / 2 + 1) M χ₂ det₂ cor₂)
    (hcor : Cor44RelPost H χ' corNode C_cor)
    (hnodeDet : nodeDet ≤ C_node * (H.edges.card + 1)) :
    DetEulerNodePost H C_node C_cor B M χ' (nodeDet + det₁ + det₂) (corNode + cor₁ + cor₂) := by
  have hB3 : 3 ≤ B := by omega
  have hΔm : H.maxDeg ≤ H.edges.card := H.maxDeg_le_card_edges
  have hm_pos : 1 ≤ H.edges.card := by omega
  set B' := B / 2 + 1
  have hB'_le : B' ≤ B := by omega
  set H₁ := H.restrict E₁ h₁
  set H₂ := H.restrict E₂ h₂
  set mH := H.edges.card
  have hm_sum : H₁.edges.card + H₂.edges.card = mH := by
    change E₁.card + E₂.card = H.edges.card
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hdet_eq := detEulerDetBudget_step (C_node := C_node) hB3 hm_sum
  have hdet_le : nodeDet + det₁ + det₂ ≤ detEulerDetBudget C_node mH B := by
    have h1 : det₁ ≤ detEulerDetBudget C_node H₁.edges.card (B / 2 + 1) := hres₁.detSteps_le
    have h2 : det₂ ≤ detEulerDetBudget C_node H₂.edges.card (B / 2 + 1) := hres₂.detSteps_le
    omega
  set k := eulerExactDepth B
  set k' := eulerExactDepth B'
  have hk_eq : k' + 1 = k := eulerExactDepth_step hB3
  have h2_mono_B' : (2 : ℝ) ^ (12 * sqrtLog2 B') ≤ (2 : ℝ) ^ (12 * sqrtLog2 B) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (sqrtLog2_mono hB'_le) (by norm_num))
  have h2_mono_H : (2 : ℝ) ^ (12 * sqrtLog2 H.maxDeg) ≤ (2 : ℝ) ^ (12 * sqrtLog2 B) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (sqrtLog2_mono hB) (by norm_num))
  have hmH_posR : (0 : ℝ) < (mH : ℝ) := by exact_mod_cast (by omega : 0 < mH)
  have hmH_le_MR : (mH : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlog_mono : Real.log (mH : ℝ) + 1 ≤ Real.log (M : ℝ) + 1 := by
    have := Real.log_le_log hmH_posR hmH_le_MR
    linarith
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M) : (1 : ℝ) ≤ (M : ℝ))
    linarith
  have hlogm_nn : 0 ≤ Real.log (mH : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast hm_pos : (1 : ℝ) ≤ (mH : ℝ))
    linarith
  have hC_nn : (0 : ℝ) ≤ (C_cor : ℝ) := Nat.cast_nonneg C_cor
  have h2B_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (12 * sqrtLog2 B) :=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  have h1_step : (cor₁ : ℝ) ≤
      (C_cor : ℝ) * (k' : ℝ) * (H₁.edges.card : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 B) *
        (Real.log (M : ℝ) + 1) := by
    have h1 := hres₁.cor44Steps_le
    have hfac_nn : 0 ≤ (C_cor : ℝ) * (k' : ℝ) * (H₁.edges.card : ℝ) :=
      mul_nonneg (mul_nonneg hC_nn (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2_mono_B' hfac_nn) hlogM_nn
    linarith
  have h2_step : (cor₂ : ℝ) ≤
      (C_cor : ℝ) * (k' : ℝ) * (H₂.edges.card : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 B) *
        (Real.log (M : ℝ) + 1) := by
    have h2 := hres₂.cor44Steps_le
    have hfac_nn : 0 ≤ (C_cor : ℝ) * (k' : ℝ) * (H₂.edges.card : ℝ) :=
      mul_nonneg (mul_nonneg hC_nn (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2_mono_B' hfac_nn) hlogM_nn
    linarith
  have hroot_step : (corNode : ℝ) ≤
      (C_cor : ℝ) * (mH : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 B) * (Real.log (M : ℝ) + 1) := by
    have hfac_nn : 0 ≤ (C_cor : ℝ) * (mH : ℝ) := mul_nonneg hC_nn (Nat.cast_nonneg _)
    have hstepA := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2_mono_H hfac_nn) hlogm_nn
    have hstepB := mul_le_mul_of_nonneg_left hlog_mono (mul_nonneg hfac_nn h2B_nn)
    have hc := hcor.2
    linarith
  have hkR : (k : ℝ) = (k' : ℝ) + 1 := by exact_mod_cast hk_eq.symm
  have hmR : (H₁.edges.card : ℝ) + (H₂.edges.card : ℝ) = (mH : ℝ) := by exact_mod_cast hm_sum
  have hsum_eq : (C_cor : ℝ) * (mH : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 B) * (Real.log (M : ℝ) + 1) +
      (C_cor : ℝ) * (k' : ℝ) * (H₁.edges.card : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 B) *
        (Real.log (M : ℝ) + 1) +
      (C_cor : ℝ) * (k' : ℝ) * (H₂.edges.card : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 B) *
        (Real.log (M : ℝ) + 1) =
      (C_cor : ℝ) * (k : ℝ) * (mH : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 B) *
        (Real.log (M : ℝ) + 1) := by
    rw [hkR, ← hmR]; ring
  refine ⟨hcor.1, hdet_le, ?_⟩
  push_cast
  linarith

/-- **Root-level relational theorem (real-exponent form):**
from any root result satisfying `DetEulerNodePost` at `(B = G.maxDeg, M = G.edges.card)` and
the base-case bound `Δ ≤ 2 → eulerDet + cor44St ≤ 10 * m + 1`, concludes all four step bounds of
Theorem 1.1 (`thm11_step_bounds`). -/
theorem detEulerNode_root_rel {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {constEuler K_ext eulerDet cor44St : ℕ} {χ : E → Option ℕ}
    (hpost : DetEulerNodePost G (detEulerNodeConst constEuler) (cor44StepConst 3 K_ext)
      G.maxDeg G.edges.card χ eulerDet cor44St)
    (hbase : G.maxDeg ≤ 2 → eulerDet + cor44St ≤ 10 * G.edges.card + 1) :
    let m := G.edges.card
    let Δ := G.maxDeg
    let n := Fintype.card V
    let total := eulerDet + cor44St
    let Ctot := thm11TotalConstWith constEuler K_ext
    let Cdisc := thm11DiscreteConstWith constEuler K_ext
    G.IsFullColoring (Δ + 1) χ ∧
    (total : ℝ) ≤
      (Ctot : ℝ) * ((m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) + 1) ∧
    ((total * (Nat.log 2 (Δ + 1) + 1) : ℕ) : ℝ) ≤
      (6 * Ctot : ℝ) * ((m : ℝ) * (2 : ℝ) ^ (14 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) + 1) ∧
    total ≤ Cdisc * (m * 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n + 1) ∧
    total * (Nat.log 2 (Δ + 1) + 1) ≤
      6 * Cdisc * (m * 2 ^ (14 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n + 1) := by
  have hmn2 : 1 ≤ G.edges.card → 2 ≤ Fintype.card V := fun hm => by
    by_contra hlt
    have := G.card_edges_eq_zero_of_card_le_one (by omega)
    omega
  have hΔn : 3 ≤ G.maxDeg → 4 ≤ Fintype.card V := fun h3 => by
    have := G.maxDeg_add_one_le_card hsimp (by omega)
    omega
  have hsteps := thm11_step_bounds (constEuler := constEuler) (K_ext := K_ext)
    G.maxDeg_le_card_edges (G.card_edges_le_card_sq hsimp) hmn2 hΔn
    hbase hpost.detSteps_le hpost.cor44Steps_le
  exact ⟨hpost.isFull, hsteps.1, hsteps.2.1, hsteps.2.2.1, hsteps.2.2.2⟩

/-! ### Pure-`ℕ` relational node postcondition (directly for WordRAM recursive program specs) -/

/-- Relational postcondition of one recursion node `H` of Theorem 1.1 in the pure-`ℕ` discrete
form (`steps ≤ detEulerNodeBudgetNat C_node C_cor E_exp H.edges.card B logN`), directly matching a
WordRAM `OSpec.withCost` specification. -/
structure DetEulerNodePostNat {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (H : EdgeGraph V E) (C_node C_cor E_exp B logN : ℕ)
    (χ : E → Option ℕ) (steps : ℕ) : Prop where
  isFull : H.IsFullColoring (H.maxDeg + 1) χ
  steps_le : steps ≤ detEulerNodeBudgetNat C_node C_cor E_exp H.edges.card B logN

/-- **Base-case relational node lemma (pure-`ℕ` form):**
any full `(H.maxDeg + 1)`-coloring of `H` computed in at most `C_node * (H.edges.card + 1)` steps
satisfies `DetEulerNodePostNat` for every upper bound `B` and `logN`. -/
theorem detEulerNodeNat_base_rel {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : EdgeGraph V E} {C_node C_cor E_exp B logN baseSteps : ℕ} {χ : E → Option ℕ}
    (hfull : H.IsFullColoring (H.maxDeg + 1) χ)
    (hsteps : baseSteps ≤ C_node * (H.edges.card + 1)) :
    DetEulerNodePostNat H C_node C_cor E_exp B logN χ baseSteps :=
  ⟨hfull, le_trans hsteps (detEulerNodeBudgetNat_base C_node C_cor E_exp H.edges.card B logN)⟩

/-- **Recursive-node relational lemma (pure-`ℕ` form, with guard counter `ctr`):**
at an internal node `H` (`3 ≤ H.maxDeg ≤ B`, `2 ^ eulerExactDepth B ≤ ctr`), from any edge
partition `E₁ ⊔ E₂ = H.edges`, any two child results satisfying `DetEulerNodePostNat` at
`B / 2 + 1`, any Corollary 4.4 result satisfying `Cor44RelPostNat`, and local deterministic work
`nodeDet ≤ C_node * (H.edges.card + 1)`:
1. The guard counter is positive (`0 < ctr`) and `ctr / 2` satisfies the child guard invariant
   `2 ^ eulerExactDepth (B / 2 + 1) ≤ ctr / 2`.
2. The combined result satisfies `DetEulerNodePostNat` at `(B, logN)` with total steps
   `nodeDet + steps₁ + steps₂ + corNode`. -/
theorem detEulerNodeNat_step_rel {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : EdgeGraph V E} {E₁ E₂ : Finset E}
    {C_node C_cor E_exp B ctr logN nodeDet steps₁ steps₂ corNode : ℕ}
    {χ₁ χ₂ χ' : E → Option ℕ}
    (hΔ3 : 3 ≤ H.maxDeg) (hB : H.maxDeg ≤ B) (hctr : 2 ^ eulerExactDepth B ≤ ctr)
    (hdisj : Disjoint E₁ E₂) (hunion : E₁ ∪ E₂ = H.edges)
    (h₁ : E₁ ⊆ H.edges) (h₂ : E₂ ⊆ H.edges)
    (hres₁ : DetEulerNodePostNat (H.restrict E₁ h₁) C_node C_cor E_exp (B / 2 + 1) logN χ₁ steps₁)
    (hres₂ : DetEulerNodePostNat (H.restrict E₂ h₂) C_node C_cor E_exp (B / 2 + 1) logN χ₂ steps₂)
    (hcor : Cor44RelPostNat H χ' corNode C_cor E_exp logN)
    (hnodeDet : nodeDet ≤ C_node * (H.edges.card + 1)) :
    0 < ctr ∧
    2 ^ eulerExactDepth (B / 2 + 1) ≤ ctr / 2 ∧
    DetEulerNodePostNat H C_node C_cor E_exp B logN χ' (nodeDet + steps₁ + steps₂ + corNode) := by
  have hB3 : 3 ≤ B := by omega
  have hm_sum : (H.restrict E₁ h₁).edges.card + (H.restrict E₂ h₂).edges.card = H.edges.card := by
    change E₁.card + E₂.card = H.edges.card
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hbud := detEulerNodeBudgetNat_step (C_node := C_node) (C_cor := C_cor)
    (E_exp := E_exp) (logN := logN) hB3 hB hm_sum
  have hst₁ := hres₁.steps_le
  have hst₂ := hres₂.steps_le
  have hst_cor := hcor.2
  refine ⟨pos_of_two_pow_eulerExactDepth_le hctr, two_pow_eulerExactDepth_half_le hB3 hctr,
    ⟨hcor.1, by omega⟩⟩

/-- **Root-level relational theorem (pure-`ℕ` form):**
for any simple graph `G` on `n = Fintype.card V` vertices, any result satisfying
`DetEulerNodePostNat` at `(B = G.maxDeg, logN = Nat.log 2 n)` yields a full `(G.maxDeg + 1)`-edge
coloring within
`(30 * C_node + 5 * C_cor) * (G.edges.card * 2 ^ ((E_exp + 1) * Nat.sqrt (Nat.log 2 G.maxDeg)) * Nat.log 2 n + 1)`
steps. -/
theorem detEulerNodeNat_root_rel {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {C_node C_cor E_exp steps : ℕ} {χ : E → Option ℕ}
    (hpost : DetEulerNodePostNat G C_node C_cor E_exp G.maxDeg (Nat.log 2 (Fintype.card V)) χ steps) :
    G.IsFullColoring (G.maxDeg + 1) χ ∧
    steps ≤
      (30 * C_node + 5 * C_cor) *
        (G.edges.card * 2 ^ ((E_exp + 1) * Nat.sqrt (Nat.log 2 G.maxDeg)) *
          Nat.log 2 (Fintype.card V) + 1) := by
  have hmn2 : 1 ≤ G.edges.card → 2 ≤ Fintype.card V := fun hm => by
    by_contra hlt
    have := G.card_edges_eq_zero_of_card_le_one (by omega)
    omega
  have hΔn : 3 ≤ G.maxDeg → 4 ≤ Fintype.card V := fun h3 => by
    have := G.maxDeg_add_one_le_card hsimp (by omega)
    omega
  exact ⟨hpost.isFull,
    le_trans hpost.steps_le
      (detEulerNodeBudgetNat_root_le G.maxDeg_le_card_edges hmn2 hΔn)⟩

end VizingDet
