module

public import VizingDet.Final.DerecDet
public import VizingDet.Prog.Main.DetMainProg
public import VizingDet.Prog.Main.Cor44LoopProg
public import VizingDet.Prog.Main.DetSec7Bridge
public import VizingDet.Sec8.Bundle
public import VizingDet.DS.Dict.Module
public import VizingDet.Statement.Main
public import Vizing.Sec10Prog.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# End-to-end deterministic Theorem 1.1 assembly (`Theorem11OfCallees`)

Assembles the complete deterministic almost-linear time edge-coloring chain to
`VizingDet.DeterministicEdgeColoringStatement` (`VizingDet/Statement/Main.lean`) verbatim,
with **no `rand` statements** and **no probability or measure theory**:

1. **`theorem_1_1_of_cor44`** (`DetTheorem11OfCor44 → DeterministicEdgeColoringStatement`):
   takes a deterministic, guarded WordRAM program `p` placing `detVizingMainMod`, `log2WordMod`,
   `initRangeMod`, `detEulerColorMod`, `writeOutputMod`, `sec10BaseMod`, `graphMod`, `arrayMod`,
   `detDictMod`, and any Corollary 4.4 callee (`Cor44ProgMeets`):
   * `detEulerColorProg_omeets` + `detEulerColorProg_top_omeets` → root-level deterministic Euler
     coloring in `O(m · 2^{(E_exp + 1) · ⌊√⌊log₂ Δ⌋⌋} · ⌊log₂ n⌋ + 1)` oracle steps;
   * `detVizingMainProg_omeets_entry` → entry `OMeets` for `entryOSpecFor` on procedure `0` under
     `rdictOracle w (detDictRDictProcs idx (some (Δ + 1)) (some (4 * n))) isPriv`;
   * `detDictMod_combine_entryFor` (`VizingDet/DS/Dict/Module.lean`) → concrete deterministic
     `RunsTo w p (encodeGraph n es) ω out cost` for every `ω : ℕ → Bool`, incurring a multiplicative
     `O(log (Δ + 2) + 1)` dictionary factor;
   * `natLog2_succ_add_one_le_six_mul_two_pow_sqrt` (`VizingDet/Main/Arith.lean`) absorbs
     `Nat.log 2 (Δ + 2) + 1 ≤ 7 · 2^{⌊√⌊log₂ Δ⌋⌋}`, increasing the exponent by `+ 1` to
     `C = corCfg.E_exp + 2` (`C = 14` for `cor44ProgCfg`, matching Section 4.1 of the paper);
   * `derec_linear_det_forall` (`VizingDet/Final/DerecDet.lean`) eliminates recursion at
     `linearWordSize (cProg + 1)` while preserving determinism (`compileHost_isDeterministic`).

2. **`theorem_1_1_of_extend`** (`DetTheorem11OfExtend → DeterministicEdgeColoringStatement`):
   further links `cor44Mod` (`VizingDet/Prog/Main/Cor44LoopProg.lean`), deterministic Section 7 +
   DS9 (`DetSec7Placed`, `VizingDet/Prog/Main/DetSec7Bridge.lean`), and Section 8 (`sec8Mod`,
   `VizingDet/Sec8/Bundle.lean`), leaving **`Extend-Coloring` (`extendProgOSpec`,
   `VizingDet/Prog/Specs.lean`, Lemma 4.3)** as the **sole** remaining external callee.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.DS9 Vizing.ExtendProg Vizing.Sec7Prog
open VizingDet VizingDet.Prog VizingDet.Sec8 VizingDet.Dict

namespace VizingDet

/-! ### 1. Pure arithmetic helper: absorbing dictionary `log₂(Δ + 2) + 1` into `2^{⌊√⌊log₂ Δ⌋⌋}` -/

/-- `Nat.log 2 (Δ + 2) + 1 ≤ 7 * 2 ^ Nat.sqrt (Nat.log 2 Δ)` for every `Δ : ℕ`. -/
private theorem natLog2_add_two_add_one_le (Δ : ℕ) :
    Nat.log 2 (Δ + 2) + 1 ≤ 7 * 2 ^ Nat.sqrt (Nat.log 2 Δ) := by
  have hle1 : Nat.log 2 (Δ + 2) ≤ Nat.log 2 (2 * (Δ + 1)) :=
    Nat.log_mono_right (by omega)
  have hmul : Nat.log 2 (2 * (Δ + 1)) = Nat.log 2 (Δ + 1) + 1 := by
    rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
  have h6 : Nat.log 2 (Δ + 1) + 1 ≤ 6 * 2 ^ Nat.sqrt (Nat.log 2 Δ) :=
    natLog2_succ_add_one_le_six_mul_two_pow_sqrt Δ
  have hpow1 : 1 ≤ 2 ^ Nat.sqrt (Nat.log 2 Δ) := Nat.one_le_pow _ _ (by omega)
  omega

/-- Multiplying `(m * 2 ^ (E₁ * s) * log₂ n + 1)` by `2 ^ s` stays within
`2 * (m * 2 ^ ((E₁ + 1) * s) * log₂ n + 1)` on every simple graph `(n, es)` (handling both
`m = 0` where `Δ = 0, s = 0` and `m ≥ 1` where `2 ≤ n, 1 ≤ log₂ n`). -/
private theorem unit_mul_two_pow_sqrt_le (x : SimpleGraphInput) (E₁ : ℕ) :
    let m := x.es.length
    let s := Nat.sqrt (Nat.log 2 x.G.maxDegree)
    (m * 2 ^ (E₁ * s) * Nat.log 2 x.n + 1) * 2 ^ s ≤
      2 * (m * 2 ^ ((E₁ + 1) * s) * Nat.log 2 x.n + 1) := by
  intro m s
  by_cases hm0 : m = 0
  · have hΔ0 : x.G.maxDegree = 0 := by
      have hcard := EdgeGraph.card_edges_ofSimpleGraph x.hes
      have hG0 : x.G.edgeFinset.card = 0 := by
        have : (EdgeGraph.ofSimpleGraph x.G x.es x.hes).edges.card = m := by
          simp [EdgeGraph.ofSimpleGraph, EdgeGraph.ofEdgeList, m]
        omega
      have hΔ_le : x.G.maxDegree ≤ x.G.edgeFinset.card := by
        have h1 : (EdgeGraph.ofSimpleGraph x.G x.es x.hes).maxDeg = x.G.maxDegree :=
          EdgeGraph.maxDeg_ofSimpleGraph x.hes
        have h2 : (EdgeGraph.ofSimpleGraph x.G x.es x.hes).maxDeg ≤ m := simple_maxDeg_le_card
        omega
      omega
    have hs0 : s = 0 := by simp [s, hΔ0]
    simp [hm0, hs0]
  · have hm1 : 1 ≤ m := by omega
    have hn2 : 2 ≤ x.n := two_le_n_of_edges_pos x hm1
    have hlog1 : 1 ≤ Nat.log 2 x.n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hpowE : 1 ≤ 2 ^ (E₁ * s) := Nat.one_le_pow _ _ (by omega)
    have h1_le : 1 ≤ m * 2 ^ (E₁ * s) * Nat.log 2 x.n :=
      Nat.mul_pos (Nat.mul_pos hm1 hpowE) hlog1
    have hpow_mul : 2 ^ (E₁ * s) * 2 ^ s = 2 ^ ((E₁ + 1) * s) := by
      rw [← pow_add]; congr 1; ring
    calc (m * 2 ^ (E₁ * s) * Nat.log 2 x.n + 1) * 2 ^ s
        ≤ (2 * (m * 2 ^ (E₁ * s) * Nat.log 2 x.n)) * 2 ^ s :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (m * (2 ^ (E₁ * s) * 2 ^ s) * Nat.log 2 x.n) := by ring
      _ = 2 * (m * 2 ^ ((E₁ + 1) * s) * Nat.log 2 x.n) := by rw [hpow_mul]
      _ ≤ 2 * (m * 2 ^ ((E₁ + 1) * s) * Nat.log 2 x.n + 1) := by omega

/-! ### 2. Assembly from Corollary 4.4 (`DetTheorem11OfCor44` → `DeterministicEdgeColoringStatement`) -/

/-- Procedure names belonging to the main/Section-10 deterministic modules (not intercepted by
dictionary `isHash`). -/
def detTheorem11NonDictNames : List String :=
  ["detVizingMain", "log2Word", "initRange", "detEulerColor", "writeOutput"] ++ sec10DetNames

/-- Placed deterministic program up to the Corollary 4.4 callee (`cor44Name`). -/
structure DetTheorem11OfCor44 where
  corCfg : Cor44ProgCfg
  cProg : ℕ
  p : Program
  idx : String → ℕ
  cor44Name : String := "cor44Prog"
  hdet : p.IsDeterministic
  hguarded : p.IsGuarded
  hidx0 : idx "detVizingMain" = 0
  hmainMod : (detVizingMainMod ⟨corCfg⟩ cProg "rdictInit").Placed p idx
  hlog2Mod : log2WordMod.Placed p idx
  hinitMod : initRangeMod.Placed p idx
  heulerMod : (detEulerColorMod cor44Name).Placed p idx
  hwoMod : writeOutputMod.Placed p idx
  hsec10Mod : sec10BaseMod.Placed p idx
  hgraphMod : graphMod.Placed p idx
  harrayMod : arrayMod.Placed p idx
  hdictMod : detDictMod.Placed p idx
  hdictDistinct : (rdictProcsOfIdx idx).Distinct
  hhash_nonDict : ∀ name ∈ detTheorem11NonDictNames, (rdictProcsOfIdx idx).isHash (idx name) = false
  hNoClear : ∀ g, p.Reaches 0 g → g ≠ idx "rdictClear"
  hcProg_lin : (⟨corCfg⟩ : DetMainCfg).detMainLinearWordC ≤ cProg
  hcProg_derec : derecDetMinC p ≤ cProg
  hCor44 : ∀ (x : SimpleGraphInput) (K : ℕ),
    Cor44ProgMeets corCfg K (some (x.G.maxDegree + 1)) (some (4 * x.n))
      (rdictOracle (linearWordSize cProg x.enc)
        (detDictRDictProcs idx (some (x.G.maxDegree + 1)) (some (4 * x.n)))
        ((⟨corCfg⟩ : DetMainCfg).detMainIsPriv x.n x.es.length))
      (linearWordSize cProg x.enc) p (idx cor44Name)

private theorem det_log2WordProg_noCalls (g : ℕ) : ¬ log2WordProg.DirectCalls g := by
  unfold log2WordProg; simp [Stmt.DirectCalls]

private theorem det_initRangeProg_noCalls (g : ℕ) : ¬ initRangeProg.DirectCalls g := by
  unfold initRangeProg; simp [Stmt.DirectCalls, forRange, forUp]

private theorem det_writeOutput_noCalls (g : ℕ) : ¬ writeOutput.DirectCalls g := by
  unfold writeOutput; simp [Stmt.DirectCalls, forRange, forUp]

private theorem det_call_none {idx : String → ℕ} {w : ℕ} {cb kb : Option ℕ} {isPriv : ℕ → Bool}
    {name : String} (h : (rdictProcsOfIdx idx).isHash (idx name) = false) :
    (rdictOracle w (detDictRDictProcs idx cb kb) isPriv).call (idx name) = none := by
  have h' : (detDictRDictProcs idx cb kb).isHash (idx name) = false := h
  exact rdictOracle_call_of_not_isHash h'

/-- **Theorem 1.1 (`DeterministicEdgeColoringStatement`) from any Corollary 4.4 callee:**
links `detVizingMainProg`, `detEulerColorProg`, `sec10BaseMod`, `detDictMod`, and `DerecDet`
to prove `DeterministicEdgeColoringStatement` verbatim with exponent `C = corCfg.E_exp + 2`
(`C = 14` for `cor44ProgCfg`), zero `rand` statements, and zero probability/measure theory. -/
theorem theorem_1_1_of_cor44 (A : DetTheorem11OfCor44) : DeterministicEdgeColoringStatement := by
  let mCfg : DetMainCfg := ⟨A.corCfg⟩
  obtain ⟨hHdet, hHnonrec, A_d, B_d, C_d, hderec⟩ :=
    derec_linear_det_forall A.p A.hguarded A.hdet
  set C_exp : ℕ := A.corCfg.E_exp + 2
  set K_pre : ℕ := (1 + 14 * detDictAssemblyConst) * (detMainAlgConst mCfg + 1)
  set K_final : ℕ := A_d * K_pre + 5 * B_d + C_d
  refine ⟨A.cProg + 1, WordRAM.Derec.compileHost A.p, hHdet, hHnonrec, C_exp, K_final,
    fun n G hdec es hes => ?_⟩
  set x : SimpleGraphInput := ⟨n, G, hdec, es, hes⟩
  set w : ℕ := linearWordSize A.cProg x.enc
  set m : ℕ := es.length
  set Δ : ℕ := G.maxDegree
  set isPriv : ℕ → Bool := mCfg.detMainIsPriv n m
  set dp : RDictProcs := detDictRDictProcs A.idx (some (Δ + 1)) (some (4 * n))
  set O : Oracle DictState := rdictOracle w dp isPriv
  have hm_card : G.edgeFinset.card = m := by
    have h1 := EdgeGraph.card_edges_ofSimpleGraph hes
    have h2 : (EdgeGraph.ofSimpleGraph G es hes).edges.card = m := by
      simp [EdgeGraph.ofSimpleGraph, EdgeGraph.ofEdgeList, m]
    omega
  -- Step 1: Discharge entry `OMeets` for `detVizingMainProg` under `rdictOracle w dp isPriv`.
  have hO0 : O.call 0 = none := by
    rw [← A.hidx0]
    exact det_call_none (A.hhash_nonDict "detVizingMain" (by simp [detTheorem11NonDictNames]))
  have hp0 : A.p.procs[0]? = some (detVizingMainProg mCfg.vertArrays mCfg.poolSlope mCfg.poolConst
      mCfg.dictCapConst A.cProg (A.idx "log2Word") dp.fInit (A.idx "initRange")
      (A.idx "detEulerColor") (A.idx "writeOutput")) := by
    rw [← A.hidx0]
    exact A.hmainMod.get (n := "detVizingMain") (by simp [detVizingMainMod]; rfl)
  have hp_log2 : A.p.procs[A.idx "log2Word"]? = some log2WordProg :=
    A.hlog2Mod.get (n := "log2Word") (by simp [log2WordMod]; rfl)
  have hp_init : A.p.procs[A.idx "initRange"]? = some initRangeProg :=
    A.hinitMod.get (n := "initRange") (by simp [initRangeMod]; rfl)
  have hp_wo : A.p.procs[A.idx "writeOutput"]? = some writeOutput :=
    A.hwoMod.get (n := "writeOutput") (by simp [writeOutputMod]; rfl)
  have hp_eul : A.p.procs[A.idx "detEulerColor"]? = some (detEulerColorProg (A.idx "subMaxDeg")
      (A.idx "baseCaseColor") (A.idx "eulerPrepPart") (A.idx "eulerPostComb")
      (A.idx A.cor44Name) (A.idx "detEulerColor")) :=
    A.heulerMod.get (n := "detEulerColor") (by simp [detEulerColorMod]; rfl)
  have hlog2_mp := log2WordProg_meetsPriv (w := w) hp_log2
  have hlog2_no : A.p.NoOracle O (A.idx "log2Word") :=
    noOracle_of_noCalls (det_call_none (A.hhash_nonDict "log2Word" (by simp [detTheorem11NonDictNames])))
      hp_log2 det_log2WordProg_noCalls
  have hinit_mp := initRangeProg_meetsPriv (w := w) hp_init
  have hinit_no : A.p.NoOracle O (A.idx "initRange") :=
    noOracle_of_noCalls (det_call_none (A.hhash_nonDict "initRange" (by simp [detTheorem11NonDictNames])))
      hp_init det_initRangeProg_noCalls
  have hwo_mp := writeOutput_meetsPriv (w := w) hp_wo
  have hwo_no : A.p.NoOracle O (A.idx "writeOutput") :=
    noOracle_of_noCalls (det_call_none (A.hhash_nonDict "writeOutput" (by simp [detTheorem11NonDictNames])))
      hp_wo det_writeOutput_noCalls
  have hsec10_mp := sec10BaseMod_meetsPriv (w := w) A.hsec10Mod A.hgraphMod A.harrayMod
  have hsec10_no := sec10BaseMod_noOracle (O := O) A.hsec10Mod A.hgraphMod A.harrayMod
    (fun name hmem => det_call_none (A.hhash_nonDict name (by simp [detTheorem11NonDictNames, hmem])))
  have hOeul : O.call (A.idx "detEulerColor") = none :=
    det_call_none (A.hhash_nonDict "detEulerColor" (by simp [detTheorem11NonDictNames]))
  have heuler : ∀ K, OMeets O w A.p (A.idx "detEulerColor")
      ((detEulerTopOSpec A.corCfg K dp.colorBound dp.keyBound w).withCost fun y _ =>
        detEulerTopCost A.corCfg y) := fun K =>
    detEulerColorProg_top_omeets hOeul
      (detEulerColorProg_omeets hOeul hp_eul
        (hsec10_mp.1.toOracle hsec10_no.1)
        (hsec10_mp.2.2.1.toOracle hsec10_no.2.2.1)
        (hsec10_mp.2.2.2.1.toOracle hsec10_no.2.2.2.1)
        (hsec10_mp.2.2.2.2.toOracle hsec10_no.2.2.2.2)
        (A.hCor44 x K))
  have hmain := detVizingMainProg_omeets_entry (mCfg := mCfg) (dp := dp) (isPriv := isPriv)
    hO0 hp0 hlog2_mp hlog2_no hinit_mp hinit_no hwo_mp hwo_no heuler
  -- Step 2: Combine with `detDictMod` via `detDictMod_combine_entryFor`.
  have hwb_x : mCfg.wordBound n m < 2 ^ w := mCfg.detMainLinearWordC_bounds A.hcProg_lin n es
  have hw5 : 5 < 2 ^ w := by
    have : 4096 < 2 ^ w := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hwb_x
    omega
  have hdist_dp : dp.Distinct := A.hdictDistinct
  have hhash0 : dp.isHash 0 = false := by
    rw [← A.hidx0]
    exact A.hhash_nonDict "detVizingMain" (by simp [detTheorem11NonDictNames])
  have hlen_x : x.enc.length < 2 ^ w := length_lt_two_pow_linearWordSize A.cProg x.enc
  have hwords_x : ∀ v ∈ x.enc, v < 2 ^ w :=
    fun _ hv => lt_two_pow_linearWordSize_of_mem A.cProg hv
  have hpriv_alg : ∀ a < mCfg.algSpace n m, isPriv a = false := mCfg.detMainIsPriv_alg n m
  have hpriv_in : ∀ a < x.enc.length, isPriv a = false := fun a ha => by
    have hlen : x.enc.length = 2 * m + 2 := length_encodeGraph n es
    have hle : 2 * m + 2 ≤ mCfg.algSpace n m := by unfold DetMainCfg.algSpace; omega
    exact hpriv_alg a (by omega)
  have hvalid_x :
      DictState.empty (3, 0) = none ∧
      w = linearWordSize A.cProg x.enc ∧
      mCfg.wordBound x.n x.es.length < 2 ^ w ∧
      (∀ a < mCfg.algSpace x.n x.es.length, isPriv a = false) ∧
      (1 ≤ x.es.length →
        dp.kMin = 2 ∧
        dp.memSize (mCfg.dictCap x.n x.es.length) = mCfg.dictMemSize x.n x.es.length ∧
        ColorBoundGe dp.colorBound (x.G.maxDegree + 1) ∧
        KeyBoundGe dp.keyBound (4 * x.n) ∧
        dp.KeyBoundFits (mCfg.dictCap x.n x.es.length) ∧
        ∀ a, mCfg.algSpace x.n x.es.length ≤ a →
          a < mCfg.totalSpace x.n x.es.length → isPriv a = true) := by
    refine ⟨rfl, rfl, hwb_x, hpriv_alg, fun hm1 =>
      ⟨rfl, rfl, ColorBoundGe.some_iff.mpr le_rfl, KeyBoundGe.some_iff.mpr le_rfl, ?_,
       mCfg.detMainIsPriv_dict hm1⟩⟩
    intro B hB
    simp only [dp, detDictRDictProcs, Option.some.injEq] at hB
    subst hB
    dsimp only [x]; unfold DetMainCfg.dictCap; omega
  have hcomb := detDictMod_combine_entryFor hw5 A.hdet A.hdictMod hdist_dp hhash0 hmain
    hvalid_x rfl hlen_x hwords_x hpriv_in A.hNoClear
  -- Step 3: Bound combined cost by `K_pre * (m * 2 ^ (C_exp * s) * log₂ n + 1)`.
  set s : ℕ := Nat.sqrt (Nat.log 2 Δ)
  set U_pre : ℕ := m * 2 ^ ((A.corCfg.E_exp + 1) * s) * Nat.log 2 n + 1
  set U_fin : ℕ := m * 2 ^ (C_exp * s) * Nat.log 2 n + 1
  have hcost_comb_le :
      detMainAlgConst mCfg * U_pre +
        detDictAssemblyConst * (detMainAlgConst mCfg * U_pre + 1) * (Nat.log 2 (Δ + 1 + 1) + 1) ≤
      K_pre * U_fin := by
    have hlog7 : Nat.log 2 (Δ + 1 + 1) + 1 ≤ 7 * 2 ^ s := natLog2_add_two_add_one_le Δ
    have hU_mul : U_pre * 2 ^ s ≤ 2 * U_fin := unit_mul_two_pow_sqrt_le x (A.corCfg.E_exp + 1)
    have hU_le : U_pre ≤ U_fin := by
      have hpow_le : 2 ^ ((A.corCfg.E_exp + 1) * s) ≤ 2 ^ (C_exp * s) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right s (by omega))
      exact Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le)) 1
    have hTA1 : detMainAlgConst mCfg * U_pre + 1 ≤ (detMainAlgConst mCfg + 1) * U_pre := by
      have h1 : 1 ≤ U_pre := by omega
      have hdist : (detMainAlgConst mCfg + 1) * U_pre = detMainAlgConst mCfg * U_pre + U_pre := by ring
      omega
    have hterm2 :
        detDictAssemblyConst * (detMainAlgConst mCfg * U_pre + 1) * (Nat.log 2 (Δ + 1 + 1) + 1) ≤
        14 * detDictAssemblyConst * (detMainAlgConst mCfg + 1) * U_fin := by
      calc detDictAssemblyConst * (detMainAlgConst mCfg * U_pre + 1) * (Nat.log 2 (Δ + 1 + 1) + 1)
          ≤ detDictAssemblyConst * ((detMainAlgConst mCfg + 1) * U_pre) * (7 * 2 ^ s) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hTA1) hlog7
        _ = 7 * detDictAssemblyConst * (detMainAlgConst mCfg + 1) * (U_pre * 2 ^ s) := by ring
        _ ≤ 7 * detDictAssemblyConst * (detMainAlgConst mCfg + 1) * (2 * U_fin) :=
            Nat.mul_le_mul_left _ hU_mul
        _ = 14 * detDictAssemblyConst * (detMainAlgConst mCfg + 1) * U_fin := by ring
    have hterm1 : detMainAlgConst mCfg * U_pre ≤ (detMainAlgConst mCfg + 1) * U_fin :=
      Nat.mul_le_mul (by omega) hU_le
    have hdistK : K_pre * U_fin =
        (detMainAlgConst mCfg + 1) * U_fin +
        14 * detDictAssemblyConst * (detMainAlgConst mCfg + 1) * U_fin := by
      dsimp only [K_pre]; ring
    omega
  -- Step 4: Transport through `derec_linear_det_forall` into `HaltsWithColoring`.
  have hQ_all : ∀ ω : ℕ → Bool, ∃ y k,
      RunsTo (linearWordSize A.cProg x.enc) A.p x.enc ω y k ∧
      (x.IsValidColoring y ∧ k ≤ K_pre * U_fin) := by
    intro ω
    obtain ⟨out, cost, hrun, ⟨_, hgood⟩, hcost⟩ := hcomb ω
    exact ⟨out, cost, hrun, hgood, le_trans hcost hcost_comb_le⟩
  intro ω
  obtain ⟨y, k, cost, hHrun, ⟨hcol, hk⟩, hcost⟩ :=
    hderec A.cProg A.hcProg_derec x.enc (fun y k => x.IsValidColoring y ∧ k ≤ K_pre * U_fin) hQ_all ω
  refine ⟨y, cost, hHrun, hcol, ?_⟩
  rw [hm_card]
  have hylen : y.length = m := by obtain ⟨χ, _, rfl⟩ := hcol; simp [x, m]
  have hxy_le : x.enc.length + y.length ≤ 5 * U_fin := by
    have hxlen : x.enc.length = 2 * m + 2 := length_encodeGraph n es
    by_cases hm0 : m = 0
    · dsimp only [U_fin]; omega
    · have hn2 : 2 ≤ n := two_le_n_of_edges_pos x (by dsimp only [x, m]; omega)
      have hlog1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
      have hpow1 : 1 ≤ 2 ^ (C_exp * s) := Nat.one_le_pow _ _ (by omega)
      have hm_le : m ≤ m * 2 ^ (C_exp * s) * Nat.log 2 n :=
        le_trans (Nat.le_mul_of_pos_right m hpow1) (Nat.le_mul_of_pos_right _ hlog1)
      dsimp only [U_fin]; omega
  have h1U : 1 ≤ U_fin := by dsimp only [U_fin]; omega
  have hcost_le : A_d * k + B_d * (x.enc.length + y.length) + C_d ≤ K_final * U_fin := by
    have h1 : A_d * k ≤ A_d * (K_pre * U_fin) := Nat.mul_le_mul_left A_d hk
    have h2 : B_d * (x.enc.length + y.length) ≤ B_d * (5 * U_fin) := Nat.mul_le_mul_left B_d hxy_le
    have h3 : C_d ≤ C_d * U_fin := Nat.le_mul_of_pos_right C_d h1U
    have hdist : K_final * U_fin = A_d * (K_pre * U_fin) + B_d * (5 * U_fin) + C_d * U_fin := by
      dsimp only [K_final]; ring
    omega
  exact le_trans hcost hcost_le

/-! ### 3. Full assembly up to the single `Extend-Coloring` callee (`DetTheorem11OfExtend`) -/

private theorem cor44EtaProg_noCalls (g : ℕ) : ¬ cor44EtaProg.DirectCalls g := by
  unfold cor44EtaProg; simp [Stmt.DirectCalls]

private theorem countSubUncol_noCalls (g : ℕ) : ¬ countSubUncol.DirectCalls g := by
  unfold countSubUncol; simp [Stmt.DirectCalls]

private theorem extractUFans3_noCalls (g : ℕ) : ¬ extractUFans3.DirectCalls g := by
  unfold extractUFans3; simp [Stmt.DirectCalls]

private theorem subColCopyOut_noCalls (g : ℕ) : ¬ subColCopyOut.DirectCalls g := by
  unfold subColCopyOut; simp [Stmt.DirectCalls]

private theorem extendCopyIn_noCalls (g : ℕ) : ¬ extendCopyIn.DirectCalls g := by
  unfold extendCopyIn; simp [Stmt.DirectCalls, forRange, forUp]

private theorem colGet_noCalls (g : ℕ) : ¬ colGet.DirectCalls g := by
  unfold colGet; simp [Stmt.DirectCalls]

private theorem vsetsInit_noCalls (g : ℕ) : ¬ vsetsInit.DirectCalls g := by
  unfold vsetsInit; simp [Stmt.DirectCalls]

private theorem arrZero_noCalls (g : ℕ) : ¬ arrZero.DirectCalls g := by
  unfold arrZero; simp [Stmt.DirectCalls, forRange, forUp]

/-- Placed deterministic program linking **all** completed modules (`detVizingMainMod`,
`detEulerColorMod`, `sec10BaseMod`, `cor44Mod`, `DetSec7Placed`, `sec8Mod`, `detDictMod`),
parameterized ONLY by the single remaining `Extend-Coloring` callee (`extendProgOSpec` in
`VizingDet/Prog/Specs.lean`). -/
structure DetTheorem11OfExtend where
  extCfg : ExtendProgCfg
  cProg : ℕ
  p : Program
  idx : String → ℕ
  hdet : p.IsDeterministic
  hguarded : p.IsGuarded
  hidx0 : idx "detVizingMain" = 0
  hmainMod : (detVizingMainMod ⟨cor44ProgCfg sec7ConstructUFansProgCfg extCfg⟩ cProg "rdictInit").Placed p idx
  hlog2Mod : log2WordMod.Placed p idx
  hinitMod : initRangeMod.Placed p idx
  heulerMod : (detEulerColorMod "cor44Prog").Placed p idx
  hwoMod : writeOutputMod.Placed p idx
  hsec10Mod : sec10BaseMod.Placed p idx
  hgraphMod : graphMod.Placed p idx
  harrayMod : arrayMod.Placed p idx
  hcor44Mod : (cor44Mod extCfg).Placed p idx
  hsec7 : DetSec7Placed p idx
  hsec8Mod : sec8Mod.Placed p idx
  hdictMod : detDictMod.Placed p idx
  hhash_nonDict : ∀ name ∈ detTheorem11NonDictNames, (rdictProcsOfIdx idx).isHash (idx name) = false
  hhash_cor44 : ∀ name ∈ cor44ModNames, (rdictProcsOfIdx idx).isHash (idx name) = false
  hhash_sec8 : ∀ name ∈ linkNames sec8CoreMods, (rdictProcsOfIdx idx).isHash (idx name) = false
  hNoClear : ∀ g, p.Reaches 0 g → g ≠ idx "rdictClear"
  hcProg_lin : (⟨cor44ProgCfg sec7ConstructUFansProgCfg extCfg⟩ : DetMainCfg).detMainLinearWordC ≤ cProg
  hcProg_derec : derecDetMinC p ≤ cProg
  /-- **Sole remaining callee (`Extend-Coloring`, Lemma 4.3, `VizingDet/Prog/Specs.lean`).** -/
  hExtend : ∀ (x : SimpleGraphInput),
    OMeets
      (rdictOracle (linearWordSize cProg x.enc)
        (detDictRDictProcs idx (some (x.G.maxDegree + 1)) (some (4 * x.n)))
        ((⟨cor44ProgCfg sec7ConstructUFansProgCfg extCfg⟩ : DetMainCfg).detMainIsPriv x.n x.es.length))
      (linearWordSize cProg x.enc) p (idx "extendColoring")
      (extendProgOSpec (linearWordSize cProg x.enc) extCfg)

/-- **Theorem 1.1 (`DeterministicEdgeColoringStatement`) from the single `Extend-Coloring` callee:**
wires `cor44Mod` (`Cor44LoopProg`), deterministic Section 7 + DS9 (`DetSec7Bridge`), Section 8
(`Sec8.Bundle`), `detEulerColorMod`, `detVizingMainMod`, `detDictMod`, and `DerecDet`, proving
`DeterministicEdgeColoringStatement` verbatim with exponent `C = 14`. -/
theorem theorem_1_1_of_extend (E : DetTheorem11OfExtend) : DeterministicEdgeColoringStatement := by
  let corCfg := cor44ProgCfg sec7ConstructUFansProgCfg E.extCfg
  let mCfg : DetMainCfg := ⟨corCfg⟩
  refine theorem_1_1_of_cor44
    { corCfg := corCfg
      cProg := E.cProg
      p := E.p
      idx := E.idx
      cor44Name := "cor44Prog"
      hdet := E.hdet
      hguarded := E.hguarded
      hidx0 := E.hidx0
      hmainMod := E.hmainMod
      hlog2Mod := E.hlog2Mod
      hinitMod := E.hinitMod
      heulerMod := E.heulerMod
      hwoMod := E.hwoMod
      hsec10Mod := E.hsec10Mod
      hgraphMod := E.hgraphMod
      harrayMod := E.harrayMod
      hdictMod := E.hdictMod
      hdictDistinct := E.hsec7.ds9.rdictDistinct
      hhash_nonDict := E.hhash_nonDict
      hNoClear := E.hNoClear
      hcProg_lin := E.hcProg_lin
      hcProg_derec := E.hcProg_derec
      hCor44 := fun x K => ?_ }
  set w : ℕ := linearWordSize E.cProg x.enc
  set isPriv : ℕ → Bool := mCfg.detMainIsPriv x.n x.es.length
  set dp : RDictProcs := detDictRDictProcs E.idx (some (x.G.maxDegree + 1)) (some (4 * x.n))
  set O : Oracle DictState := rdictOracle w dp isPriv
  have hwb_x : mCfg.wordBound x.n x.es.length < 2 ^ w :=
    mCfg.detMainLinearWordC_bounds E.hcProg_lin x.n x.es
  have h4096 : 4096 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hwb_x
  have hNotHashCor : ∀ nm, nm ∈ cor44ModNames → dp.isHash (E.idx nm) = false :=
    fun nm hnm => E.hhash_cor44 nm hnm
  have hNotHashDs9 : ∀ nm ∈ linkNames [ds9DetMod, dllMod, vsetsMod, idxSetMod, colorCountMod],
      dp.isHash (E.idx nm) = false :=
    fun nm hnm => E.hsec7.ds9.notHash nm hnm
  -- Pure leaf & 1-callee `OMeets` lifts
  have hp_eta : E.p.procs[E.idx "cor44Eta"]? = some cor44EtaProg :=
    E.hcor44Mod.get (n := "cor44Eta") (by simp [cor44Mod]; rfl)
  have hp_cnt : E.p.procs[E.idx "countSubUncol"]? = some countSubUncol :=
    E.hcor44Mod.get (n := "countSubUncol") (by simp [cor44Mod]; rfl)
  have hp_extU : E.p.procs[E.idx "extractUFans3"]? = some extractUFans3 :=
    E.hcor44Mod.get (n := "extractUFans3") (by simp [cor44Mod]; rfl)
  have hp_subOut : E.p.procs[E.idx "subColCopyOut"]? = some subColCopyOut :=
    E.hcor44Mod.get (n := "subColCopyOut") (by simp [cor44Mod]; rfl)
  have hp_copyIn : E.p.procs[E.idx "extendCopyIn"]? = some extendCopyIn :=
    E.hcor44Mod.get (n := "extendCopyIn") (by simp [cor44Mod]; rfl)
  have hp_copyOut : E.p.procs[E.idx "extendCopyOut"]? = some (extendCopyOut (E.idx "colGet")) :=
    E.hcor44Mod.get (n := "extendCopyOut") (by simp [cor44Mod]; rfl)
  have hp_colHdr : E.p.procs[E.idx "extendWriteColHdr"]? =
      some (extendWriteColHdr (E.idx "vsetsInit")) :=
    E.hcor44Mod.get (n := "extendWriteColHdr") (by simp [cor44Mod]; rfl)
  have hp_uHdr : E.p.procs[E.idx "extendWriteUHdr"]? =
      some (extendWriteUHdr (E.idx "vsetsInit")) :=
    E.hcor44Mod.get (n := "extendWriteUHdr") (by simp [cor44Mod]; rfl)
  have hp_colGet : E.p.procs[E.idx "colGet"]? = some colGet :=
    E.hsec7.ds9.det.get (n := "colGet") (by simp [ds9DetMod]; rfl)
  have hp_vsetsInit : E.p.procs[E.idx "vsetsInit"]? = some vsetsInit :=
    E.hsec7.ds9.vsets.get (n := "vsetsInit") (by simp [vsetsMod]; rfl)
  have hp_arrZero : E.p.procs[E.idx "ds9ArrZero"]? = some arrZero :=
    E.hsec7.ds9.dll.get (n := "ds9ArrZero") (by simp [dllMod]; rfl)
  have hEtaO := (cor44EtaProg_meetsPriv (w := w) hp_eta).toOracle
    (noOracle_of_noCalls (O := O) (rdictOracle_call_of_not_isHash (hNotHashCor "cor44Eta" (by decide)))
      hp_eta cor44EtaProg_noCalls)
  have hCntO := (countSubUncol_meetsPriv (w := w) hp_cnt).toOracle
    (noOracle_of_noCalls (O := O) (rdictOracle_call_of_not_isHash (hNotHashCor "countSubUncol" (by decide)))
      hp_cnt countSubUncol_noCalls)
  have hExtUO := (extractUFans3_meetsPriv (w := w) hp_extU).toOracle
    (noOracle_of_noCalls (O := O) (rdictOracle_call_of_not_isHash (hNotHashCor "extractUFans3" (by decide)))
      hp_extU extractUFans3_noCalls)
  have hSubOutO := (subColCopyOut_meetsPriv (w := w) hp_subOut).toOracle
    (noOracle_of_noCalls (O := O) (rdictOracle_call_of_not_isHash (hNotHashCor "subColCopyOut" (by decide)))
      hp_subOut subColCopyOut_noCalls)
  have hCopyInO := (extendCopyIn_meetsPriv (w := w) hp_copyIn).toOracle
    (noOracle_of_noCalls (O := O) (rdictOracle_call_of_not_isHash (hNotHashCor "extendCopyIn" (by decide)))
      hp_copyIn extendCopyIn_noCalls)
  have hArrZeroO := (arrZero_meetsPriv (w := w) (by omega) hp_arrZero).toOracle
    (noOracle_of_noCalls (O := O) (rdictOracle_call_of_not_isHash (hNotHashDs9 "ds9ArrZero" (by decide)))
      hp_arrZero arrZero_noCalls)
  have hColGet_no : E.p.NoOracle O (E.idx "colGet") :=
    noOracle_of_noCalls (rdictOracle_call_of_not_isHash (hNotHashDs9 "colGet" (by decide)))
      hp_colGet colGet_noCalls
  have hVsetsInit_no : E.p.NoOracle O (E.idx "vsetsInit") :=
    noOracle_of_noCalls (rdictOracle_call_of_not_isHash (hNotHashDs9 "vsetsInit" (by decide)))
      hp_vsetsInit vsetsInit_noCalls
  have hCopyOut_no : E.p.NoOracle O (E.idx "extendCopyOut") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash (hNotHashCor "extendCopyOut" (by decide))) hp_copyOut
      (fun g hg => by unfold extendCopyOut at hg; simp [Stmt.DirectCalls, forRange, forUp] at hg; subst hg; exact hColGet_no)
  have hColHdr_no : E.p.NoOracle O (E.idx "extendWriteColHdr") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash (hNotHashCor "extendWriteColHdr" (by decide))) hp_colHdr
      (fun g hg => by unfold extendWriteColHdr at hg; simp [Stmt.DirectCalls] at hg; subst hg; exact hVsetsInit_no)
  have hUHdr_no : E.p.NoOracle O (E.idx "extendWriteUHdr") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash (hNotHashCor "extendWriteUHdr" (by decide))) hp_uHdr
      (fun g hg => by unfold extendWriteUHdr at hg; simp [Stmt.DirectCalls] at hg; subst hg; exact hVsetsInit_no)
  have hCopyOutO := (extendCopyOut_meetsPriv (w := w) hp_copyOut (colGet_meetsPriv (w := w) (by omega) hp_colGet)).toOracle hCopyOut_no
  have hColHdrO := (extendWriteColHdr_meetsPriv (w := w) hp_colHdr (vsetsInit_meetsPriv (w := w) hp_vsetsInit)).toOracle hColHdr_no
  have hUHdrO := (extendWriteUHdr_meetsPriv (w := w) hp_uHdr (vsetsInit_meetsPriv (w := w) hp_vsetsInit)).toOracle hUHdr_no
  -- Phase 1 (`cor44CufPhase`): DS9 + Section 7 (`DetSec7Bridge`)
  have hDs9Init := detDS9_ds9Init_omeets (w := w) (by omega) E.hsec7 isPriv
    detDictMemSize 2 (some (x.G.maxDegree + 1)) (some (4 * x.n))
  have hDs9Clear := detDS9_ds9Clear_omeets (w := w) (by omega) E.hsec7 isPriv
    detDictMemSize 2 (some (x.G.maxDegree + 1)) (some (4 * x.n))
  have hCuf := detSec7_constructUFansProgMeets (w := w) E.hsec7 isPriv
    detDictMemSize 2 (some (x.G.maxDegree + 1)) (some (4 * x.n))
  have hSetupO := extendSetup_det_omeets (K := K) (colorBound := dp.colorBound) (keyBound := dp.keyBound)
    (hNotHashCor "extendSetup" (by decide))
    (E.hcor44Mod.get (n := "extendSetup") (by simp [cor44Mod]; rfl))
    isPriv hCopyInO hColHdrO hUHdrO hDs9Init hArrZeroO
  have hTearO := extendTeardown_det_omeets (K := K) (colorBound := dp.colorBound) (keyBound := dp.keyBound)
    (hNotHashCor "extendTeardown" (by decide))
    (E.hcor44Mod.get (n := "extendTeardown") (by simp [cor44Mod]; rfl))
    isPriv hCopyOutO hDs9Clear
  have hCufPhaseO := cor44CufPhase_omeets (cufCfg := sec7ConstructUFansProgCfg) (K := K)
    (hNotHashCor "cor44CufPhase" (by decide))
    (E.hcor44Mod.get (n := "cor44CufPhase") (by simp [cor44Mod]; rfl))
    isPriv hSetupO hCuf hExtUO hTearO
  -- Phase 2 (`cor44ExtPhase`): Section 8 (`sec8_placed_specs`) + `E.hExtend`
  have hSec8P : Sec8Placed dp E.p E.idx :=
    ⟨E.hsec8Mod, E.hsec7.ds9.dll, E.hsec7.ds9.idxSet, rfl, rfl, rfl,
      E.hsec7.ds9.rdictDistinct, fun nm hnm => E.hhash_sec8 nm hnm⟩
  have hS8 := sec8_placed_specs (w := w) (by omega) hSec8P isPriv
  have hSec8SetupO := sec8Setup_omeets (K := K) (colorBound := dp.colorBound) (keyBound := dp.keyBound)
    (hNotHashCor "sec8Setup" (by decide))
    (E.hcor44Mod.get (n := "sec8Setup") (by simp [cor44Mod]; rfl))
    isPriv hCopyInO
    (hS8.subColWriteHeader.toOracle (hS8.noOracle "subColWriteHeader" (by decide)))
    hS8.subColInit hArrZeroO
    (hS8.u3WriteHeader.toOracle (hS8.noOracle "u3WriteHeader" (by decide)))
    (hS8.u3Init.toOracle (hS8.noOracle "u3Init" (by decide)))
  have hLoadO := loadUFans3_omeets (w := w) (dp := dp)
    (hNotHashCor "loadUFans3" (by decide))
    (E.hcor44Mod.get (n := "loadUFans3") (by simp [cor44Mod]; rfl))
    isPriv hS8.u3Insert
  have hExtPhaseO := cor44ExtPhase_omeets (extCfg := E.extCfg) (K := K)
    (hNotHashCor "cor44ExtPhase" (by decide))
    (E.hcor44Mod.get (n := "cor44ExtPhase") (by simp [cor44Mod]; rfl))
    isPriv hSec8SetupO hLoadO (E.hExtend x) hSubOutO hS8.u3Clear hS8.subColClear
  -- Round + full Corollary 4.4 loop
  have hRoundO := cor44RoundProg_omeets (cufCfg := sec7ConstructUFansProgCfg) (extCfg := E.extCfg)
    (K := K) (hNotHashCor "cor44RoundProg" (by decide))
    (E.hcor44Mod.get (n := "cor44RoundProg") (by simp [cor44Mod]; rfl))
    isPriv hCufPhaseO hExtPhaseO hCntO hArrZeroO
  exact cor44Prog_omeets (cufCfg := sec7ConstructUFansProgCfg) (extCfg := E.extCfg) (K := K)
    (hNotHashCor "cor44Prog" (by decide))
    (E.hcor44Mod.get (n := "cor44Prog") (by simp [cor44Mod]; rfl))
    isPriv hEtaO hCntO hRoundO

end VizingDet
