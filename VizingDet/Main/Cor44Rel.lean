module

public import Vizing.Final.Interfaces
public import VizingDet.Coloring.ConstructUFans
public import VizingDet.Main.Arith
public import VizingDet.Main.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relational round and loop analysis for Corollary 4.4 (Section 4.1)

This file states and proves the relational (implementation-independent) round and loop lemmas for
Corollary 4.4 (`cor:extend`, `mainalg.tex`, lines 66–76) of S. Assadi, S. Behnezhad,
S. Bhattacharya, M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in Deterministic
Almost-Linear Time* (arXiv:2510.12619v2).

Unlike the functional model in `Cor44.lean`, these lemmas assume only that each call to Lemma 3.3
(`Construct-U-Fans`) and Lemma 4.3 (`Extend-Coloring`) returns *some* result satisfying its
postcondition, matching what the WordRAM programs (`Vizing/Sec7Prog/`'s `constructUFansProgOSpec` /
`ConstructUFansPost` and the upcoming `Extend-Coloring` program) guarantee:

* `extendPost_steps_real`: single real-log step-bound adapter on `ExtendPost`
  (`VizingDet/Main/Specs.lean`).
* `ConstructUFansRelPost`: relational postcondition of Lemma 3.3 (`Construct-U-Fans`), with
  bridges `constructUFansRelPost_of_uComponents` (from `Vizing/Sec7Prog/`'s `UComponent`
  postcondition `IsSeparable ∧ IsUFanOnly`) and `constructUFansRelPost_of_lemma_3_3` (from the
  model `lemma_3_3_all`).
* `Cor44RoundStep` and **`cor44Round_spec`**: one relational round of Corollary 4.4 — proves
  proper partial `(Δ + 1)`-coloring, strict decrease of uncolored edges, geometric decay
  `λ' ≤ (1 - 1 / (1800 · 100^{√(log₂ Δ)})) · λ`, and per-round cost
  `O(m · 2^{5 √(log₂ Δ)})` with no `n` term.
* **`Cor44LoopInv`** (`init`, `rounds_le_of_uncol_pos`, `steps_le_budget`, `step`, `finish`) and
  `cor44_of_round_chain`: loop invariant after `t` rounds carrying `(t, χ, steps)` directly usable
  by a WordRAM `sep_while` loop proof, yielding at exit (`λ = 0`) all correctness, round, and
  model/BST/discrete step bounds of Corollary 4.4.
* `Cor44RelPost` and `Cor44RelPostNat`: packaged postconditions of Corollary 4.4 (real-exponent
  `m`-only form for the model of Theorem 1.1, and pure-`ℕ` discrete form for the recursive
  WordRAM program of Theorem 1.1).
-/

@[expose] public section

namespace VizingDet

open Vizing

/-! ### Relational postconditions for Lemma 4.3 and Lemma 3.3 -/

/-- Single adapter extracting the real-logarithm step bound
`K · (m · η⁴ · (log μ / log η + 1) + 1)` from `ExtendPost` (`VizingDet/Main/Specs.lean`). -/
theorem extendPost_steps_real {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)} {η : ℕ}
    {res : ColorExtendResult E} {K : ℕ} (h : ExtendPost G μ χ U η res K) :
    (res.steps : ℝ) ≤
      (K : ℝ) * ((G.edges.card : ℝ) * (η : ℝ) ^ 4 *
        (Real.log (μ : ℝ) / Real.log (η : ℝ) + 1) + 1) := by
  have hsteps := h.2
  have h1 : (0 : ℝ) ≤ (G.edges.card : ℝ) * (η : ℝ) ^ 4 :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 4)
  have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hmul : (0 : ℝ) ≤ (K : ℝ) * ((G.edges.card : ℝ) * (η : ℝ) ^ 4) := mul_nonneg hK h1
  linarith

/-- Relational postcondition of Lemma 3.3 (`Construct-U-Fans`) on all uncolored edges of `χ`:
matches both `lemma_3_3_all` (`C_cuf = 390`) and the WordRAM program specifications
`Vizing.Sec7Prog.ConstructUFansPost` / `Vizing.ExtendProg.constructUFansProgOSpec` (arbitrary
`C_cuf`, after converting `UComponent`s to `UFan3`s via `ofUComponents`). -/
structure ConstructUFansRelPost {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (χ χ₁ : E → Option ℕ) (U_fans : Finset (UFan3 V E))
    (steps C_cuf : ℕ) : Prop where
  isPartial : G.IsPartialColoring (G.maxDeg + 1) χ₁
  sep : IsSeparableUFans G (G.maxDeg + 1) χ₁ U_fans
  uncol_le : (G.uncolored χ₁).card ≤ (G.uncolored χ).card
  progress :
    (G.uncolored χ).card ≤ 18 * ((G.uncolored χ).card - (G.uncolored χ₁).card) ∨
    (G.uncolored χ).card ≤ 18 * U_fans.card
  steps_le : steps ≤ C_cuf * (G.edges.card + G.maxDeg * (G.uncolored χ).card + 1)

/-- Bridge from `Vizing`'s `UComponent` postcondition (as guaranteed by `Vizing/Sec7Prog/`'s
`ConstructUFansPost` and `Vizing.ExtendProg.constructUFansProgOSpec`) to `ConstructUFansRelPost`
over `UFan3` via `ofUComponents`. -/
theorem constructUFansRelPost_of_uComponents {V E : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq E] {G : EdgeGraph V E} {χ χ₁ : E → Option ℕ} {U₁ : Finset (UComponent V E)}
    {steps C_cuf : ℕ}
    (hpart : G.IsPartialColoring (G.maxDeg + 1) χ₁)
    (hsep : G.IsSeparable (G.maxDeg + 1) χ₁ U₁)
    (hfans : IsUFanOnly U₁)
    (huncol : (G.uncolored χ₁).card ≤ (G.uncolored χ).card)
    (hprog : ceilDiv (G.uncolored χ).card 18 ≤ (G.uncolored χ).card - (G.uncolored χ₁).card ∨
      ceilDiv (G.uncolored χ).card 18 ≤ U₁.card)
    (hsteps : steps ≤ C_cuf * (G.edges.card + G.maxDeg * (G.uncolored χ).card + 1)) :
    ConstructUFansRelPost G χ χ₁ (ofUComponents U₁) steps C_cuf := by
  have hcard : (ofUComponents U₁).card = U₁.card := card_ofUComponents_eq hfans
  refine ⟨hpart, isSeparableUFans_ofUComponents hsep, huncol, ?_, hsteps⟩
  rcases hprog with h1 | h2
  · exact Or.inl ((ceilDiv_le_iff (by omega : 1 ≤ 18)).mp h1)
  · rw [hcard]
    exact Or.inr ((ceilDiv_le_iff (by omega : 1 ≤ 18)).mp h2)

/-- Bridge from the Lemma 3.3 model theorem `lemma_3_3_all` to `ConstructUFansRelPost`
(`C_cuf = 390`). -/
theorem constructUFansRelPost_of_lemma_3_3 {V E : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq E] {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {mc : EdgeGraph.MissingColorOracle V E} (hmc : G.IsMissingColorOracle (G.maxDeg + 1) mc)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + 1) χ) :
    let res := G.constructUFans (G.maxDeg + 1) mc χ (G.uncolored χ)
    ConstructUFansRelPost G χ res.χ (ofUComponents res.U) (res.steps + res.U.card) 390 := by
  have h := lemma_3_3_all hsimp hmc hχ
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ### Helper: nonempty separable collection of `UFan3` implies `2 ≤ G.maxDeg` -/

/-- A graph containing at least one valid `UFan3` u-fan has maximum degree at least `2`. -/
theorem two_le_maxDeg_of_isSeparableUFans_nonempty {V E : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparableUFans G μ χ U) (hne : U.Nonempty) :
    2 ≤ G.maxDeg := by
  obtain ⟨f, hfU⟩ := hne
  have hf := hU.2 f hfU
  have hne_e : f.edge₁ ≠ f.edge₂ := by
    intro heq
    have h1 := hf.ends_edge₁
    have h2 := hf.ends_edge₂
    rw [heq] at h1
    exact hf.leaf₁_ne_leaf₂ (Sym2.congr_right.mp (h1.symm.trans h2))
  have hinc₁ : f.edge₁ ∈ G.incident f.center :=
    EdgeGraph.mem_incident.mpr ⟨hf.edge₁_mem, by rw [hf.ends_edge₁]; exact Sym2.mem_mk_left _ _⟩
  have hinc₂ : f.edge₂ ∈ G.incident f.center :=
    EdgeGraph.mem_incident.mpr ⟨hf.edge₂_mem, by rw [hf.ends_edge₂]; exact Sym2.mem_mk_left _ _⟩
  have hsub : ({f.edge₁, f.edge₂} : Finset E) ⊆ G.incident f.center := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  have hdeg : 2 ≤ G.deg f.center := by
    unfold EdgeGraph.deg
    calc 2 = ({f.edge₁, f.edge₂} : Finset E).card := (Finset.card_pair hne_e).symm
      _ ≤ (G.incident f.center).card := Finset.card_le_card hsub
  exact le_trans hdeg (G.deg_le_maxDeg f.center)

/-! ### Constants for relational Corollary 4.4 -/

/-- Real decay denominator `Q(Δ) := 1800 · 100^{√(log₂ Δ)}` per round of Corollary 4.4. -/
noncomputable def cor44DecayDenom (Δ : ℕ) : ℝ :=
  1800 * (100 : ℝ) ^ sqrtLog2 Δ

theorem cor44DecayDenom_ge (Δ : ℕ) : 1800 ≤ cor44DecayDenom Δ := by
  unfold cor44DecayDenom
  have h1 : (1 : ℝ) ≤ (100 : ℝ) ^ sqrtLog2 Δ :=
    Real.one_le_rpow (by norm_num) (sqrtLog2_nonneg Δ)
  linarith

/-- General per-round step constant `C_cuf · (C_lam + 2) + 320001 · K_ext + C_ov` when
`Δ · λ ≤ C_lam · m`, Lemma 3.3 has constant `C_cuf`, Lemma 4.3 has constant `K_ext`, and per-round
glue overhead is at most `C_ov` steps. -/
def cor44RoundConstGen (C_cuf C_lam K_ext C_ov : ℕ) : ℕ :=
  C_cuf * (C_lam + 2) + 320001 * K_ext + C_ov

/-- General total step constant `1800 · cor44RoundConstGen` for the `m`-only bound
`O(m · 2^{12 √(log₂ Δ)} · (log λ + 1))`. -/
def cor44StepConstGen (C_cuf C_lam K_ext C_ov : ℕ) : ℕ :=
  1800 * cor44RoundConstGen C_cuf C_lam K_ext C_ov

/-- General total step constant `5 · cor44StepConstGen` for the `n`-based bound
`O(m · 2^{12 √(log₂ Δ)} · log n)`. -/
def cor44TotalConstGen (C_cuf C_lam K_ext C_ov : ℕ) : ℕ :=
  5 * cor44StepConstGen C_cuf C_lam K_ext C_ov

/-- General discrete step constant `2^12 · cor44TotalConstGen` for the
`2^{12 · ⌊√⌊log₂ Δ⌋⌋}` bound matching `VizingDet/Statement/Main.lean`. -/
def cor44DiscreteConstGen (C_cuf C_lam K_ext C_ov : ℕ) : ℕ :=
  2 ^ 12 * cor44TotalConstGen C_cuf C_lam K_ext C_ov

/-! ### Item 1: One relational round of Corollary 4.4 (`Cor44RoundStep`, `cor44Round_spec`) -/

/-- **Relational specification of one round of Corollary 4.4 (`mainalg.tex:71`):**
starting from `χ`, some Lemma 3.3 call produces `(χ₁, U_fans, sCuf)` satisfying
`ConstructUFansRelPost G χ χ₁ U_fans sCuf C_cuf`, and then either:
- **Branch 1 (direct progress):** Lemma 3.3 colored at least `λ / 18` edges
  (`λ ≤ 18 · (λ - λ₁)`), `χ' = χ₁`, and `sRound ≤ sCuf + C_ov`; or
- **Branch 2 (extension via Lemma 4.3):** Lemma 3.3 produced at least `λ / 18` u-fans
  (`λ ≤ 18 · |U_fans|`), some Lemma 4.3 call with `μ = Δ + 1` and `η = cor44Eta Δ` produces
  `extRes` satisfying `ExtendPost G (Δ + 1) χ₁ U_fans (cor44Eta Δ) extRes K_ext`,
  `χ' = extRes.coloring`, and `sRound ≤ sCuf + extRes.steps + C_ov`. -/
def Cor44RoundStep {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (C_cuf K_ext C_ov : ℕ) (χ χ' : E → Option ℕ) (sRound : ℕ) : Prop :=
  ∃ (χ₁ : E → Option ℕ) (U_fans : Finset (UFan3 V E)) (sCuf : ℕ),
    ConstructUFansRelPost G χ χ₁ U_fans sCuf C_cuf ∧
    (((G.uncolored χ).card ≤ 18 * ((G.uncolored χ).card - (G.uncolored χ₁).card) ∧
      χ' = χ₁ ∧ sRound ≤ sCuf + C_ov) ∨
     ((G.uncolored χ).card ≤ 18 * U_fans.card ∧
      ∃ extRes : ColorExtendResult E,
        ExtendPost G (G.maxDeg + 1) χ₁ U_fans (cor44Eta G.maxDeg) extRes K_ext ∧
        χ' = extRes.coloring ∧ sRound ≤ sCuf + extRes.steps + C_ov))

/-- **One relational round of Corollary 4.4 (`cor44Round_spec`):**
for any simple graph `G`, any proper partial `(Δ + 1)`-coloring `χ` with `1 ≤ λ` uncolored edges,
and any round output `(χ', sRound)` satisfying `Cor44RoundStep G C_cuf K_ext C_ov χ χ' sRound`:
1. `χ'` is a proper partial `(Δ + 1)`-coloring of `G`;
2. `(G.uncolored χ').card < (G.uncolored χ).card` (strictly decreases by at least `1`);
3. `((G.uncolored χ').card : ℝ) ≤ (1 - 1 / cor44DecayDenom Δ) * (λ : ℝ)`;
4. whenever `Δ * λ ≤ C_lam * m`,
   `(sRound : ℝ) ≤ cor44RoundConstGen C_cuf C_lam K_ext C_ov * m * 2^{5 √(log₂ Δ)}`. -/
theorem cor44Round_spec {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {C_cuf K_ext C_ov : ℕ} {χ χ' : E → Option ℕ} {sRound : ℕ}
    (hlam_pos : 1 ≤ (G.uncolored χ).card)
    (hround : Cor44RoundStep G C_cuf K_ext C_ov χ χ' sRound) :
    let Δ := G.maxDeg
    let m := G.edges.card
    let lam := (G.uncolored χ).card
    let lam' := (G.uncolored χ').card
    G.IsPartialColoring (Δ + 1) χ' ∧
    lam' < lam ∧
    (lam' : ℝ) ≤ (1 - 1 / cor44DecayDenom Δ) * (lam : ℝ) ∧
    (∀ C_lam : ℕ, Δ * lam ≤ C_lam * m →
      (sRound : ℝ) ≤
        (cor44RoundConstGen C_cuf C_lam K_ext C_ov : ℝ) * (m : ℝ) * (2 : ℝ) ^ (5 * sqrtLog2 Δ)) := by
  have _ := hsimp
  set Δ := G.maxDeg
  set κ := Δ + 1
  set lam := (G.uncolored χ).card
  set m := G.edges.card
  have hm_pos : 1 ≤ m := le_trans hlam_pos (G.card_uncolored_le_card_edges χ)
  have hmR_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hQ_ge : 1800 ≤ cor44DecayDenom Δ := cor44DecayDenom_ge Δ
  have hQ_pos : 0 < cor44DecayDenom Δ := by linarith
  have h2pow5_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (5 * sqrtLog2 Δ) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (by norm_num) (sqrtLog2_nonneg Δ))
  obtain ⟨χ₁, U_fans, sCuf, hcuf, hbr⟩ := hround
  set lam₁ := (G.uncolored χ₁).card
  have hsCuf_bound : ∀ C_lam : ℕ, Δ * lam ≤ C_lam * m →
      (sCuf : ℝ) ≤ (C_cuf : ℝ) * ((C_lam : ℝ) + 2) * (m : ℝ) := by
    intro C_lam hClam
    have h1 : m + Δ * lam + 1 ≤ (C_lam + 2) * m := by
      have : (C_lam + 2) * m = C_lam * m + m + m := by ring
      omega
    have hnat : sCuf ≤ C_cuf * (C_lam + 2) * m := by
      calc sCuf ≤ C_cuf * (m + Δ * lam + 1) := hcuf.steps_le
        _ ≤ C_cuf * ((C_lam + 2) * m) := Nat.mul_le_mul_left C_cuf h1
        _ = C_cuf * (C_lam + 2) * m := by ring
    have hR : (sCuf : ℝ) ≤ ((C_cuf * (C_lam + 2) * m : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    linarith
  rcases hbr with ⟨hprog1, rfl, hs_le⟩ | ⟨hU_ge, extRes, hext, rfl, hs_le⟩
  · -- Branch 1: Lemma 3.3 already colored at least `λ / 18` edges
    refine ⟨hcuf.isPartial, by omega, ?_, ?_⟩
    · have hsub_cast : ((lam - lam₁ : ℕ) : ℝ) = (lam : ℝ) - (lam₁ : ℝ) :=
        Nat.cast_sub hcuf.uncol_le
      have h18 : (lam : ℝ) ≤ 18 * ((lam : ℝ) - (lam₁ : ℝ)) := by
        rw [← hsub_cast]; exact_mod_cast hprog1
      have hdiv_le : 1 / cor44DecayDenom Δ ≤ 1 / 18 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hlam_nn : (0 : ℝ) ≤ (lam : ℝ) := Nat.cast_nonneg lam
      have hmul := mul_le_mul_of_nonneg_right hdiv_le hlam_nn
      linarith
    · intro C_lam hClam
      have hs1 := hsCuf_bound C_lam hClam
      have hsR : (sRound : ℝ) ≤ (sCuf : ℝ) + (C_ov : ℝ) := by exact_mod_cast hs_le
      have hCov_m : (C_ov : ℝ) ≤ (C_ov : ℝ) * (m : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg C_ov) hmR_ge1
      have hrc : (cor44RoundConstGen C_cuf C_lam K_ext C_ov : ℝ) =
          (C_cuf : ℝ) * ((C_lam : ℝ) + 2) + 320001 * (K_ext : ℝ) + (C_ov : ℝ) := by
        unfold cor44RoundConstGen; push_cast; ring
      have hcoef : (C_cuf : ℝ) * ((C_lam : ℝ) + 2) + (C_ov : ℝ) ≤
          (cor44RoundConstGen C_cuf C_lam K_ext C_ov : ℝ) := by
        have : (0 : ℝ) ≤ 320001 * (K_ext : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg K_ext)
        linarith
      have h1 : (sRound : ℝ) ≤ (cor44RoundConstGen C_cuf C_lam K_ext C_ov : ℝ) * (m : ℝ) := by
        have := mul_le_mul_of_nonneg_right hcoef hm_nn
        linarith
      have h2 := le_mul_of_one_le_right
        (mul_nonneg (Nat.cast_nonneg (cor44RoundConstGen C_cuf C_lam K_ext C_ov)) hm_nn) h2pow5_ge1
      linarith
  · -- Branch 2: invoke `Extend-Coloring` (Lemma 4.3)
    have hU_pos : 1 ≤ U_fans.card := by omega
    have hΔ2 : 2 ≤ Δ :=
      two_le_maxDeg_of_isSeparableUFans_nonempty hcuf.sep (Finset.card_pos.mp hU_pos)
    obtain ⟨S, hS_sub, hS_ext, hS_card⟩ := hext.1
    have hχ₂ : G.IsPartialColoring κ extRes.coloring := hS_ext.1
    set lam₂ := (G.uncolored extRes.coloring).card
    have hS_le_diff : S.card ≤ lam₁ - lam₂ := ExtendsTo.card_le_sub_uncolored hS_sub hS_ext
    have hlam₂_le_lam₁ : lam₂ ≤ lam₁ :=
      Finset.card_le_card (Finset.Subset.trans hS_ext.uncolored_subset Finset.sdiff_subset)
    have hlog_le : Real.log ((κ : ℕ) : ℝ) / Real.log (cor44Eta Δ : ℝ) ≤ sqrtLog2 Δ :=
      log_succ_div_log_cor44Eta_le_sqrtLog2 hΔ2
    have hpow_le : (100 : ℝ) ^ (Real.log ((κ : ℕ) : ℝ) / Real.log (cor44Eta Δ : ℝ) + 1) ≤
        100 * (100 : ℝ) ^ sqrtLog2 Δ := by
      calc (100 : ℝ) ^ (Real.log ((κ : ℕ) : ℝ) / Real.log (cor44Eta Δ : ℝ) + 1)
          ≤ (100 : ℝ) ^ (sqrtLog2 Δ + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (100 : ℝ) ^ sqrtLog2 Δ * (100 : ℝ) ^ (1 : ℝ) := Real.rpow_add (by norm_num) _ _
        _ = 100 * (100 : ℝ) ^ sqrtLog2 Δ := by rw [Real.rpow_one, mul_comm]
    have hpow_pos :
        (0 : ℝ) < (100 : ℝ) ^ (Real.log ((κ : ℕ) : ℝ) / Real.log (cor44Eta Δ : ℝ) + 1) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hS_lb_U : (U_fans.card : ℝ) / (100 * (100 : ℝ) ^ sqrtLog2 Δ) ≤ (S.card : ℝ) := by
      have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg U_fans.card) hpow_pos hpow_le
      linarith
    have hS_lb_lam : (lam : ℝ) / cor44DecayDenom Δ ≤ (S.card : ℝ) := by
      have hUR : (lam : ℝ) / 18 ≤ (U_fans.card : ℝ) := by
        have : (lam : ℝ) ≤ 18 * (U_fans.card : ℝ) := by exact_mod_cast hU_ge
        linarith
      have hden_pos : (0 : ℝ) < 100 * (100 : ℝ) ^ sqrtLog2 Δ :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
      have h1 := div_le_div_of_nonneg_right hUR hden_pos.le
      have h2 : ((lam : ℝ) / 18) / (100 * (100 : ℝ) ^ sqrtLog2 Δ) =
          (lam : ℝ) / cor44DecayDenom Δ := by
        unfold cor44DecayDenom; ring
      linarith
    have hS_pos : 1 ≤ S.card := by
      have hlam_posR : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 0 < lam)
      have hposR : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (div_pos hlam_posR hQ_pos) hS_lb_lam
      have hnat_pos : 0 < S.card := by exact_mod_cast hposR
      omega
    have hlam₂_lt : lam₂ < lam := by have := hcuf.uncol_le; omega
    have hdecay : (lam₂ : ℝ) ≤ (1 - 1 / cor44DecayDenom Δ) * (lam : ℝ) := by
      have hnat_le : lam₂ + S.card ≤ lam := by have := hcuf.uncol_le; omega
      have hR : (lam₂ : ℝ) + (S.card : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hnat_le
      have hrew : (1 - 1 / cor44DecayDenom Δ) * (lam : ℝ) =
          (lam : ℝ) - (lam : ℝ) / cor44DecayDenom Δ := by ring
      linarith
    refine ⟨hχ₂, hlam₂_lt, hdecay, ?_⟩
    intro C_lam hClam
    have hs1 := hsCuf_bound C_lam hClam
    have hext_steps := extendPost_steps_real hext
    have hη_le := cor44Eta_le_twenty_mul_two_rpow Δ
    have hη4_le : (cor44Eta Δ : ℝ) ^ 4 ≤ 160000 * (2 : ℝ) ^ (4 * sqrtLog2 Δ) := by
      have hpow4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hη_le 4
      have hrew : (20 * (2 : ℝ) ^ sqrtLog2 Δ) ^ 4 = 160000 * (2 : ℝ) ^ (4 * sqrtLog2 Δ) := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ sqrtLog2 Δ) 4,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
        ring_nf
      linarith
    have hlog1_le : Real.log ((κ : ℕ) : ℝ) / Real.log (cor44Eta Δ : ℝ) + 1 ≤
        2 * (2 : ℝ) ^ sqrtLog2 Δ :=
      le_trans (by linarith) (sqrtLog2_add_one_le_two_mul_two_rpow Δ)
    have hprod_le :
        (cor44Eta Δ : ℝ) ^ 4 * (Real.log ((κ : ℕ) : ℝ) / Real.log (cor44Eta Δ : ℝ) + 1) ≤
        320000 * (2 : ℝ) ^ (5 * sqrtLog2 Δ) := by
      have hη1 : (1 : ℝ) < (cor44Eta Δ : ℝ) := by
        have := twenty_le_cor44Eta Δ; exact_mod_cast (by omega : 1 < cor44Eta Δ)
      have hκ1 : (1 : ℝ) ≤ ((κ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ κ)
      have hlog1_nn : 0 ≤ Real.log ((κ : ℕ) : ℝ) / Real.log (cor44Eta Δ : ℝ) + 1 := by
        have := div_nonneg (Real.log_nonneg hκ1) (le_of_lt (Real.log_pos hη1))
        linarith
      have h16_nn : (0 : ℝ) ≤ 160000 * (2 : ℝ) ^ (4 * sqrtLog2 Δ) :=
        mul_nonneg (by norm_num) (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      have hmul := mul_le_mul hη4_le hlog1_le hlog1_nn h16_nn
      have hsum : (2 : ℝ) ^ (4 * sqrtLog2 Δ) * (2 : ℝ) ^ sqrtLog2 Δ =
          (2 : ℝ) ^ (5 * sqrtLog2 Δ) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have hrew : (160000 * (2 : ℝ) ^ (4 * sqrtLog2 Δ)) * (2 * (2 : ℝ) ^ sqrtLog2 Δ) =
          320000 * (2 : ℝ) ^ (5 * sqrtLog2 Δ) := by
        linear_combination 320000 * hsum
      linarith
    have hext_bound : (extRes.steps : ℝ) ≤
        320001 * (K_ext : ℝ) * (m : ℝ) * (2 : ℝ) ^ (5 * sqrtLog2 Δ) := by
      have h1 : (m : ℝ) * (cor44Eta Δ : ℝ) ^ 4 *
          (Real.log ((κ : ℕ) : ℝ) / Real.log (cor44Eta Δ : ℝ) + 1) ≤
          320000 * (m : ℝ) * (2 : ℝ) ^ (5 * sqrtLog2 Δ) := by
        have := mul_le_mul_of_nonneg_left hprod_le hm_nn
        linarith
      have h2 : (1 : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (5 * sqrtLog2 Δ) :=
        le_trans hmR_ge1 (le_mul_of_one_le_right hm_nn h2pow5_ge1)
      have h3 : (m : ℝ) * (cor44Eta Δ : ℝ) ^ 4 *
          (Real.log ((κ : ℕ) : ℝ) / Real.log (cor44Eta Δ : ℝ) + 1) + 1 ≤
          320001 * (m : ℝ) * (2 : ℝ) ^ (5 * sqrtLog2 Δ) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg K_ext)
      linarith
    have hsR : (sRound : ℝ) ≤ (sCuf : ℝ) + (extRes.steps : ℝ) + (C_ov : ℝ) := by
      exact_mod_cast hs_le
    have hCov_m : (C_ov : ℝ) ≤ (C_ov : ℝ) * (m : ℝ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg C_ov) hmR_ge1
    have hbase_m : (sCuf : ℝ) + (C_ov : ℝ) ≤
        ((C_cuf : ℝ) * ((C_lam : ℝ) + 2) + (C_ov : ℝ)) * (m : ℝ) := by linarith
    have hbase_nn : 0 ≤ ((C_cuf : ℝ) * ((C_lam : ℝ) + 2) + (C_ov : ℝ)) * (m : ℝ) :=
      mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (by norm_num)))
        (Nat.cast_nonneg _)) hm_nn
    have hbase_pow := le_mul_of_one_le_right hbase_nn h2pow5_ge1
    have hrc : (cor44RoundConstGen C_cuf C_lam K_ext C_ov : ℝ) =
        (C_cuf : ℝ) * ((C_lam : ℝ) + 2) + 320001 * (K_ext : ℝ) + (C_ov : ℝ) := by
      unfold cor44RoundConstGen; push_cast; ring
    rw [hrc]
    linarith

/-! ### Item 2: Relational loop invariant for Corollary 4.4 (`Cor44LoopInv`) -/

/-- **Loop invariant for Corollary 4.4 after `t` rounds** (directly usable in a WordRAM `sep_while`
proof): tracks the current coloring `χ`, round count `t`, and accumulated steps `steps` starting
from initial coloring `χ₀`. -/
structure Cor44LoopInv {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (C_cuf C_lam K_ext C_ov : ℕ) (χ₀ : E → Option ℕ)
    (t : ℕ) (χ : E → Option ℕ) (steps : ℕ) : Prop where
  isPartial : G.IsPartialColoring (G.maxDeg + 1) χ
  uncol_le : (G.uncolored χ).card ≤ (G.uncolored χ₀).card
  zero_init : (G.uncolored χ₀).card = 0 → t = 0 ∧ steps = 0
  decay : ((G.uncolored χ).card : ℝ) ≤
    (1 - 1 / cor44DecayDenom G.maxDeg) ^ t * ((G.uncolored χ₀).card : ℝ)
  steps_le : (steps : ℝ) ≤
    (t : ℝ) * ((cor44RoundConstGen C_cuf C_lam K_ext C_ov : ℝ) * (G.edges.card : ℝ) *
      (2 : ℝ) ^ (5 * sqrtLog2 G.maxDeg))
  rounds_le : 1 ≤ (G.uncolored χ₀).card →
    (t : ℝ) ≤ cor44DecayDenom G.maxDeg * Real.log ((G.uncolored χ₀).card : ℝ) + 1

namespace Cor44LoopInv

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- Entry of the Corollary 4.4 loop: `Cor44LoopInv` holds at `t = 0, χ = χ₀, steps = 0`. -/
theorem init {G : EdgeGraph V E} {C_cuf C_lam K_ext C_ov : ℕ} {χ₀ : E → Option ℕ}
    (hχ₀ : G.IsPartialColoring (G.maxDeg + 1) χ₀) :
    Cor44LoopInv G C_cuf C_lam K_ext C_ov χ₀ 0 χ₀ 0 := by
  refine ⟨hχ₀, le_rfl, fun _ => ⟨rfl, rfl⟩, by simp, by simp, fun h1 => ?_⟩
  have hQ : 0 ≤ cor44DecayDenom G.maxDeg := by linarith [cor44DecayDenom_ge G.maxDeg]
  have hlog : 0 ≤ Real.log ((G.uncolored χ₀).card : ℝ) := Real.log_nonneg (by exact_mod_cast h1)
  have hmul : 0 ≤ cor44DecayDenom G.maxDeg * Real.log ((G.uncolored χ₀).card : ℝ) :=
    mul_nonneg hQ hlog
  simp only [Nat.cast_zero]
  linarith

/-- Whenever at least one uncolored edge remains (`1 ≤ |uncolored(χ)|`), the geometric decay
invariant forces `(t : ℝ) ≤ cor44DecayDenom Δ * Real.log λ₀`, so `t + 1` stays within
`cor44DecayDenom Δ * Real.log λ₀ + 1`. -/
theorem rounds_le_of_uncol_pos {G : EdgeGraph V E} {C_cuf C_lam K_ext C_ov : ℕ}
    {χ₀ χ : E → Option ℕ} {t steps : ℕ}
    (hinv : Cor44LoopInv G C_cuf C_lam K_ext C_ov χ₀ t χ steps)
    (hpos : 1 ≤ (G.uncolored χ).card) :
    (t : ℝ) ≤ cor44DecayDenom G.maxDeg * Real.log ((G.uncolored χ₀).card : ℝ) := by
  set Q := cor44DecayDenom G.maxDeg
  set lam₀ := (G.uncolored χ₀).card
  have hQ : 1800 ≤ Q := cor44DecayDenom_ge G.maxDeg
  have hQ_pos : 0 < Q := by linarith
  have hbase_nn : 0 ≤ 1 - 1 / Q := by
    have : 1 / Q ≤ 1 := (div_le_one hQ_pos).mpr (by linarith)
    linarith
  have h1_le_exp : 1 - 1 / Q ≤ Real.exp (-(1 / Q)) := by
    have := Real.add_one_le_exp (-(1 / Q))
    linarith
  have hpow_exp : (1 - 1 / Q) ^ t ≤ Real.exp (-((t : ℝ) / Q)) := by
    calc (1 - 1 / Q) ^ t
        ≤ (Real.exp (-(1 / Q))) ^ t := pow_le_pow_left₀ hbase_nn h1_le_exp t
      _ = Real.exp ((t : ℝ) * (-(1 / Q))) := (Real.exp_nat_mul _ t).symm
      _ = Real.exp (-((t : ℝ) / Q)) := by congr 1; ring
  have hlamR : (1 : ℝ) ≤ ((G.uncolored χ).card : ℝ) := by exact_mod_cast hpos
  have hprod : (1 : ℝ) ≤ Real.exp (-((t : ℝ) / Q)) * (lam₀ : ℝ) := by
    have := mul_le_mul_of_nonneg_right hpow_exp (Nat.cast_nonneg lam₀)
    have hd := hinv.decay
    linarith
  have hexp_le : Real.exp ((t : ℝ) / Q) ≤ (lam₀ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hprod (le_of_lt (Real.exp_pos ((t : ℝ) / Q)))
    rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    exact hmul
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp] at hlog
  linarith [(div_le_iff₀ hQ_pos).mp hlog]

/-- Single-iteration transition of `Cor44LoopInv`: advances `(t, χ, steps)` across any round
`Cor44RoundStep G C_cuf K_ext C_ov χ χ' sRound` and proves strict decrease of the termination
measure `(G.uncolored χ').card < (G.uncolored χ).card`. -/
theorem step {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {C_cuf C_lam K_ext C_ov : ℕ} {χ₀ χ χ' : E → Option ℕ} {t steps sRound : ℕ}
    (hlam0 : G.maxDeg * (G.uncolored χ₀).card ≤ C_lam * G.edges.card)
    (hinv : Cor44LoopInv G C_cuf C_lam K_ext C_ov χ₀ t χ steps)
    (hpos : 1 ≤ (G.uncolored χ).card)
    (hround : Cor44RoundStep G C_cuf K_ext C_ov χ χ' sRound) :
    Cor44LoopInv G C_cuf C_lam K_ext C_ov χ₀ (t + 1) χ' (steps + sRound) ∧
    (G.uncolored χ').card < (G.uncolored χ).card := by
  have hr := cor44Round_spec hsimp hpos hround
  have hlam_cur : G.maxDeg * (G.uncolored χ).card ≤ C_lam * G.edges.card :=
    le_trans (Nat.mul_le_mul_left G.maxDeg hinv.uncol_le) hlam0
  have hsRound := hr.2.2.2 C_lam hlam_cur
  have ht_le := hinv.rounds_le_of_uncol_pos hpos
  have hQ_pos : 0 < cor44DecayDenom G.maxDeg := by linarith [cor44DecayDenom_ge G.maxDeg]
  have hbase_nn : 0 ≤ 1 - 1 / cor44DecayDenom G.maxDeg := by
    have : 1 / cor44DecayDenom G.maxDeg ≤ 1 :=
      (div_le_one hQ_pos).mpr (by linarith [cor44DecayDenom_ge G.maxDeg])
    linarith
  refine ⟨⟨hr.1, le_trans (le_of_lt hr.2.1) hinv.uncol_le, fun h0 => ?_, ?_, ?_, fun _ => ?_⟩, hr.2.1⟩
  · have := hinv.uncol_le; omega
  · calc ((G.uncolored χ').card : ℝ)
        ≤ (1 - 1 / cor44DecayDenom G.maxDeg) * ((G.uncolored χ).card : ℝ) := hr.2.2.1
      _ ≤ (1 - 1 / cor44DecayDenom G.maxDeg) *
            ((1 - 1 / cor44DecayDenom G.maxDeg) ^ t * ((G.uncolored χ₀).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv.decay hbase_nn
      _ = (1 - 1 / cor44DecayDenom G.maxDeg) ^ (t + 1) * ((G.uncolored χ₀).card : ℝ) := by
          rw [pow_succ']; ring
  · rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
    have hprev := hinv.steps_le
    linarith
  · rw [Nat.cast_add, Nat.cast_one]
    linarith

/-- Step-budget bounds that hold at EVERY point of a `Cor44LoopInv` run (allowing a WordRAM
`sep_while` loop to keep its credit invariant non-negative at every iteration, not only at exit). -/
theorem steps_bounds {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {C_cuf C_lam K_ext C_ov : ℕ} {χ₀ χ : E → Option ℕ} {t steps : ℕ}
    (hinv : Cor44LoopInv G C_cuf C_lam K_ext C_ov χ₀ t χ steps) :
    let Δ := G.maxDeg
    let m := G.edges.card
    let n := Fintype.card V
    let lam₀ := (G.uncolored χ₀).card
    (t : ℝ) ≤ 1800 * (100 : ℝ) ^ sqrtLog2 Δ * Real.log (lam₀ : ℝ) + 1 ∧
    (steps : ℝ) ≤
      (cor44StepConstGen C_cuf C_lam K_ext C_ov : ℝ) * (m : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 Δ) *
        (Real.log (lam₀ : ℝ) + 1) ∧
    (steps : ℝ) ≤
      (cor44StepConstGen C_cuf C_lam K_ext C_ov : ℝ) * (m : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 Δ) *
        (Real.log (m : ℝ) + 1) ∧
    (steps : ℝ) ≤
      (cor44TotalConstGen C_cuf C_lam K_ext C_ov : ℝ) * (m : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 Δ) *
        (Nat.log 2 n : ℝ) ∧
    ((steps * (Nat.log 2 (Δ + 1) + 1) : ℕ) : ℝ) ≤
      (6 * cor44TotalConstGen C_cuf C_lam K_ext C_ov : ℝ) * (m : ℝ) *
        (2 : ℝ) ^ (13 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) ∧
    steps ≤
      cor44DiscreteConstGen C_cuf C_lam K_ext C_ov *
        (m * 2 ^ (12 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n) ∧
    steps * (Nat.log 2 (Δ + 1) + 1) ≤
      6 * cor44DiscreteConstGen C_cuf C_lam K_ext C_ov *
        (m * 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n) := by
  set Δ := G.maxDeg
  set m := G.edges.card
  set n := Fintype.card V
  set lam₀ := (G.uncolored χ₀).card
  set Cround := cor44RoundConstGen C_cuf C_lam K_ext C_ov
  set Cstep := cor44StepConstGen C_cuf C_lam K_ext C_ov
  set Ctot := cor44TotalConstGen C_cuf C_lam K_ext C_ov
  set Cdisc := cor44DiscreteConstGen C_cuf C_lam K_ext C_ov
  have h12_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (12 * sqrtLog2 Δ) :=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  have h13_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (13 * sqrtLog2 Δ) :=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
  by_cases hlam0 : lam₀ = 0
  · obtain ⟨ht0, hs0⟩ := hinv.zero_init hlam0
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) + 1 := by
      rcases eq_or_ne m 0 with hm0 | hm0
      · simp [hm0]
      · have := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hm0 : (1 : ℝ) ≤ (m : ℝ))
        linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht0, hlam0]; simp
    · rw [hs0, hlam0]; simp only [Nat.cast_zero, Real.log_zero, zero_add, mul_one]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h12_nn
    · rw [hs0]; simp only [Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h12_nn)
        hlogm_nn
    · rw [hs0]; simp only [Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h12_nn)
        (Nat.cast_nonneg _)
    · rw [hs0]; simp only [Nat.zero_mul, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) h13_nn) (Nat.cast_nonneg _)
    · rw [hs0]; exact Nat.zero_le _
    · rw [hs0]; simp
  · have hlam_pos : 1 ≤ lam₀ := Nat.pos_of_ne_zero hlam0
    have hlam_le_m : lam₀ ≤ m := G.card_uncolored_le_card_edges χ₀
    have hm_pos : 1 ≤ m := le_trans hlam_pos hlam_le_m
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have := G.card_edges_eq_zero_of_card_le_one (by omega)
      omega
    have hm_le_sq : m ≤ n * n := G.card_edges_le_card_sq hsimp
    have ht_bound : (t : ℝ) ≤ 1800 * (100 : ℝ) ^ sqrtLog2 Δ * Real.log (lam₀ : ℝ) + 1 :=
      hinv.rounds_le hlam_pos
    have ht_two : (t : ℝ) ≤
        1800 * (2 : ℝ) ^ (7 * sqrtLog2 Δ) * (Real.log (lam₀ : ℝ) + 1) := by
      have h100 := rpow_hundred_le_two_rpow_seven Δ
      have hlog_nn : 0 ≤ Real.log (lam₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hlam_pos)
      have h27_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (7 * sqrtLog2 Δ) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (by norm_num) (sqrtLog2_nonneg Δ))
      have h1 := mul_le_mul_of_nonneg_right h100 hlog_nn
      linarith
    have hstep_lam : (steps : ℝ) ≤
        (Cstep : ℝ) * (m : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 Δ) * (Real.log (lam₀ : ℝ) + 1) := by
      have h5_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (5 * sqrtLog2 Δ) :=
        le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
      have hper_nn : 0 ≤ (Cround : ℝ) * (m : ℝ) * (2 : ℝ) ^ (5 * sqrtLog2 Δ) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h5_nn
      have hmul := mul_le_mul_of_nonneg_right ht_two hper_nn
      have hpow : (2 : ℝ) ^ (7 * sqrtLog2 Δ) * (2 : ℝ) ^ (5 * sqrtLog2 Δ) =
          (2 : ℝ) ^ (12 * sqrtLog2 Δ) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have hrew : (1800 * (2 : ℝ) ^ (7 * sqrtLog2 Δ) * (Real.log (lam₀ : ℝ) + 1)) *
            ((Cround : ℝ) * (m : ℝ) * (2 : ℝ) ^ (5 * sqrtLog2 Δ)) =
          (Cstep : ℝ) * (m : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 Δ) * (Real.log (lam₀ : ℝ) + 1) := by
        unfold Cstep cor44StepConstGen; push_cast
        linear_combination 1800 * (Cround : ℝ) * (m : ℝ) * (Real.log (lam₀ : ℝ) + 1) * hpow
      have hprev := hinv.steps_le
      linarith
    have hfac_step : 0 ≤ (Cstep : ℝ) * (m : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 Δ) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h12_nn
    have hstep_m : (steps : ℝ) ≤
        (Cstep : ℝ) * (m : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 Δ) * (Real.log (m : ℝ) + 1) := by
      have hlog_le := Real.log_le_log (by exact_mod_cast (by omega : 0 < lam₀) : (0 : ℝ) < (lam₀ : ℝ))
        (by exact_mod_cast hlam_le_m : (lam₀ : ℝ) ≤ (m : ℝ))
      have hmul := mul_le_mul_of_nonneg_left (by linarith : Real.log (lam₀ : ℝ) + 1 ≤ Real.log (m : ℝ) + 1)
        hfac_step
      linarith
    have hstep_n : (steps : ℝ) ≤
        (Ctot : ℝ) * (m : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) := by
      have hlogn := (real_log_edges_le_four_mul_natLog2 hm_pos hn2 hm_le_sq).2
      have h1 := mul_le_mul_of_nonneg_left hlogn hfac_step
      unfold Ctot cor44TotalConstGen; push_cast
      linarith
    have hfac_tot : 0 ≤ (Ctot : ℝ) * (m : ℝ) * (Nat.log 2 n : ℝ) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hstep_bst : ((steps * (Nat.log 2 (Δ + 1) + 1) : ℕ) : ℝ) ≤
        (6 * Ctot : ℝ) * (m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) := by
      rw [Nat.cast_mul]
      have hbst_nn : (0 : ℝ) ≤ ((Nat.log 2 (Δ + 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 := mul_le_mul_of_nonneg_right hstep_n hbst_nn
      have habs := absorb_natLog2_succ_into_two_rpow_sqrtLog2 12 Δ
      have h12 : ((12 : ℕ) : ℝ) * sqrtLog2 Δ = 12 * sqrtLog2 Δ := by norm_num
      have h13 : (((12 + 1 : ℕ) : ℝ)) * sqrtLog2 Δ = 13 * sqrtLog2 Δ := by norm_num
      rw [h12, h13] at habs
      have h2 := mul_le_mul_of_nonneg_left habs hfac_tot
      linarith
    have hdisc : steps ≤ Cdisc * (m * 2 ^ (12 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n) := by
      have hbridge := two_rpow_mul_sqrtLog2_le_two_pow_natSqrt 12 Δ
      have h12 : ((12 : ℕ) : ℝ) * sqrtLog2 Δ = 12 * sqrtLog2 Δ := by norm_num
      rw [h12] at hbridge
      have hR : (steps : ℝ) ≤
          ((Cdisc * (m * 2 ^ (12 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n) : ℕ) : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hbridge hfac_tot
        unfold Cdisc cor44DiscreteConstGen
        push_cast at h1 ⊢
        linarith
      exact_mod_cast hR
    have hdisc_bst : steps * (Nat.log 2 (Δ + 1) + 1) ≤
        6 * Cdisc * (m * 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n) := by
      have habs := absorb_natLog2_succ_into_two_pow_sqrt 12 Δ
      calc steps * (Nat.log 2 (Δ + 1) + 1)
          ≤ (Cdisc * (m * 2 ^ (12 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n)) *
              (Nat.log 2 (Δ + 1) + 1) := Nat.mul_le_mul_right _ hdisc
        _ = Cdisc * m * Nat.log 2 n *
              ((Nat.log 2 (Δ + 1) + 1) * 2 ^ (12 * Nat.sqrt (Nat.log 2 Δ))) := by ring
        _ ≤ Cdisc * m * Nat.log 2 n *
              (6 * 2 ^ ((12 + 1) * Nat.sqrt (Nat.log 2 Δ))) := Nat.mul_le_mul_left _ habs
        _ = 6 * Cdisc * (m * 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n) := by ring
    exact ⟨ht_bound, hstep_lam, hstep_m, hstep_n, hstep_bst, hdisc, hdisc_bst⟩

/-- **Loop exit for Corollary 4.4 (`Cor44LoopInv.finish`):**
when `Cor44LoopInv` terminates with `(G.uncolored χ).card = 0`, `χ` is a full `(Δ + 1)`-edge
coloring extending `χ₀` to all uncolored edges, and all round and step bounds of Corollary 4.4
hold. -/
theorem finish {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {C_cuf C_lam K_ext C_ov : ℕ} {χ₀ χ : E → Option ℕ} {t steps : ℕ}
    (hinv : Cor44LoopInv G C_cuf C_lam K_ext C_ov χ₀ t χ steps)
    (hdone : (G.uncolored χ).card = 0) :
    let Δ := G.maxDeg
    let m := G.edges.card
    let n := Fintype.card V
    let lam₀ := (G.uncolored χ₀).card
    G.IsFullColoring (Δ + 1) χ ∧
    G.ExtendsTo (Δ + 1) χ₀ χ (G.uncolored χ₀) ∧
    (lam₀ = 0 → t = 0 ∧ steps = 0) ∧
    (t : ℝ) ≤ 1800 * (100 : ℝ) ^ sqrtLog2 Δ * Real.log (lam₀ : ℝ) + 1 ∧
    (steps : ℝ) ≤
      (cor44StepConstGen C_cuf C_lam K_ext C_ov : ℝ) * (m : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 Δ) *
        (Real.log (lam₀ : ℝ) + 1) ∧
    (steps : ℝ) ≤
      (cor44StepConstGen C_cuf C_lam K_ext C_ov : ℝ) * (m : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 Δ) *
        (Real.log (m : ℝ) + 1) ∧
    (steps : ℝ) ≤
      (cor44TotalConstGen C_cuf C_lam K_ext C_ov : ℝ) * (m : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 Δ) *
        (Nat.log 2 n : ℝ) ∧
    ((steps * (Nat.log 2 (Δ + 1) + 1) : ℕ) : ℝ) ≤
      (6 * cor44TotalConstGen C_cuf C_lam K_ext C_ov : ℝ) * (m : ℝ) *
        (2 : ℝ) ^ (13 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) ∧
    steps ≤
      cor44DiscreteConstGen C_cuf C_lam K_ext C_ov *
        (m * 2 ^ (12 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n) ∧
    steps * (Nat.log 2 (Δ + 1) + 1) ≤
      6 * cor44DiscreteConstGen C_cuf C_lam K_ext C_ov *
        (m * 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n) := by
  have hfull : G.IsFullColoring (G.maxDeg + 1) χ :=
    EdgeGraph.isFullColoring_iff_uncolored_empty.mpr ⟨hinv.isPartial, Finset.card_eq_zero.mp hdone⟩
  have hext : G.ExtendsTo (G.maxDeg + 1) χ₀ χ (G.uncolored χ₀) :=
    ⟨hfull.1, fun e he => hfull.2 e (EdgeGraph.mem_uncolored.mp he).1,
      fun e he _ => hfull.2 e he⟩
  have hb := hinv.steps_bounds hsimp
  exact ⟨hfull, hext, hinv.zero_init, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
    hb.2.2.2.2.2.1, hb.2.2.2.2.2.2⟩

end Cor44LoopInv

/-- **Sequence-of-rounds Corollary 4.4 (`cor44_of_round_chain`):**
for any chain of `t` rounds `χSeq 0 → χSeq 1 → … → χSeq t` where each round `i < t` starts with
`1 ≤ |uncolored(χSeq i)|` and satisfies `Cor44RoundStep`, if `(G.uncolored (χSeq t)).card = 0`
then `Cor44LoopInv` holds at `t` with total steps `∑ i < t, stepSeq i` (so `Cor44LoopInv.finish`
yields all conclusions of Corollary 4.4). -/
theorem cor44_of_round_chain {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {C_cuf C_lam K_ext C_ov : ℕ}
    (χSeq : ℕ → E → Option ℕ) (stepSeq : ℕ → ℕ)
    (hχ₀ : G.IsPartialColoring (G.maxDeg + 1) (χSeq 0))
    (hlam0 : G.maxDeg * (G.uncolored (χSeq 0)).card ≤ C_lam * G.edges.card) :
    ∀ t : ℕ,
      (∀ i < t, 1 ≤ (G.uncolored (χSeq i)).card ∧
        Cor44RoundStep G C_cuf K_ext C_ov (χSeq i) (χSeq (i + 1)) (stepSeq i)) →
      Cor44LoopInv G C_cuf C_lam K_ext C_ov (χSeq 0) t (χSeq t)
        (∑ i ∈ Finset.range t, stepSeq i) := by
  intro t
  induction t with
  | zero =>
    intro _
    simpa using Cor44LoopInv.init (C_cuf := C_cuf) (C_lam := C_lam) (K_ext := K_ext)
      (C_ov := C_ov) hχ₀
  | succ k ih =>
    intro hall
    have hprev := ih fun i hi => hall i (by omega)
    have hk := hall k (by omega)
    have hst := (hprev.step hsimp hlam0 hk.1 hk.2).1
    rwa [Finset.sum_range_succ]

/-! ### Packaged relational postconditions of Corollary 4.4 (for Theorem 1.1) -/

/-- Relational postcondition of Corollary 4.4 in edge-only real-exponent form (no `n` term),
used by the relational node analysis of Theorem 1.1 (`Theorem11Rel.lean`). -/
def Cor44RelPost {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (χ' : E → Option ℕ) (steps C_step : ℕ) : Prop :=
  G.IsFullColoring (G.maxDeg + 1) χ' ∧
  (steps : ℝ) ≤
    (C_step : ℝ) * (G.edges.card : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 G.maxDeg) *
      (Real.log (G.edges.card : ℝ) + 1)

/-- Relational postcondition of Corollary 4.4 in pure-`ℕ` discrete form (exponent `E = 12` for
abstract models, `E = 13` for WordRAM programs with `O(log Δ)` BST overhead per operation),
directly matching a recursive WordRAM `OSpec.withCost` budget. -/
def Cor44RelPostNat {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (χ' : E → Option ℕ) (steps C_cor E_exp logN : ℕ) : Prop :=
  G.IsFullColoring (G.maxDeg + 1) χ' ∧
  steps ≤ C_cor * G.edges.card * 2 ^ (E_exp * Nat.sqrt (Nat.log 2 G.maxDeg)) * logN

theorem Cor44LoopInv.toRelPost {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {C_cuf C_lam K_ext C_ov : ℕ} {χ₀ χ : E → Option ℕ} {t steps : ℕ}
    (hinv : Cor44LoopInv G C_cuf C_lam K_ext C_ov χ₀ t χ steps)
    (hdone : (G.uncolored χ).card = 0) :
    Cor44RelPost G χ steps (cor44StepConstGen C_cuf C_lam K_ext C_ov) := by
  have hf := hinv.finish hsimp hdone
  exact ⟨hf.1, hf.2.2.2.2.2.1⟩

theorem Cor44LoopInv.toRelPostNat {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {C_cuf C_lam K_ext C_ov : ℕ} {χ₀ χ : E → Option ℕ} {t steps : ℕ}
    (hinv : Cor44LoopInv G C_cuf C_lam K_ext C_ov χ₀ t χ steps)
    (hdone : (G.uncolored χ).card = 0) :
    Cor44RelPostNat G χ steps (cor44DiscreteConstGen C_cuf C_lam K_ext C_ov) 12
      (Nat.log 2 (Fintype.card V)) ∧
    Cor44RelPostNat G χ (steps * (Nat.log 2 (G.maxDeg + 1) + 1))
      (6 * cor44DiscreteConstGen C_cuf C_lam K_ext C_ov) 13
      (Nat.log 2 (Fintype.card V)) := by
  have hf := hinv.finish hsimp hdone
  refine ⟨⟨hf.1, ?_⟩, ⟨hf.1, ?_⟩⟩
  · simpa [Nat.mul_assoc] using hf.2.2.2.2.2.2.2.2.1
  · simpa [Nat.mul_assoc] using hf.2.2.2.2.2.2.2.2.2

end VizingDet
