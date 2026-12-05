module

public import VizingDet.Prog.Main.Cor44CufPhase
public import VizingDet.Prog.Main.Cor44Lift
public import VizingDet.Prog.Main.EtaProg
import Mathlib.Tactic.Linarith

/-!
# Corollary 4.4 deterministic WordRAM program (`cor44RoundProg` and `cor44Prog`)

Formalizes the complete deterministic Corollary 4.4 (`cor:extend`, `mainalg.tex:66-76`) WordRAM
algorithm under the bounded shared-dictionary invariant `detDictCleanInv`, parameterized by
`Construct-U-Fans` (Lemma 3.3, `Vizing/Sec7Prog/`) and `Extend-Coloring` (Lemma 4.3,
`extendProgOSpec` in `VizingDet/Prog/Specs.lean`), with **no `Θ(n)` work per call**
(see `README.md`, "Space"):

* **`cor44ProgCfg`**: explicit constant-parameter `Cor44ProgCfg` with exponent `E_exp = 12`.
* **`cor44RoundProg`** / **`cor44RoundProgOSpec`** / **`cor44RoundProg_omeets`**: executes one
  round of Corollary 4.4 (`cor44CufPhase` → `countSubUncol` → conditional `cor44ExtPhase` +
  `countSubUncol` → `arrZero(outBuf)`), returning a `Cor44RoundStep` witness on `x.graph` within
  `cor44RoundMaxCost` oracle steps.
* **`cor44Prog`** / **`cor44Prog_omeets`**: computes `η := cor44Eta(ΔH)`,
  counts initial `lam := countSubUncol(sP, m', cP)`, loops `while 0 < lam { lam := cor44RoundProg(...) }`
  carrying `Cor44LoopInv` (`VizingDet/Main/Cor44Rel.lean`), and discharges **`Cor44ProgMeets`**
  (`VizingDet/Prog/Main/Cor44Spec.lean`) via `Cor44LoopInv.finish`.
* **`cor44Mod`** (`cor44Mod_noRand`): deterministic WordRAM module bundling all Corollary 4.4
  procedures in strict caller-before-callee order.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.DS9 Vizing.ExtendProg VizingDet VizingDet.Sec8

namespace VizingDet.Prog

/-! ### 1. Configuration and step-budget constants for Corollary 4.4 -/

/-- Effective Lemma 3.3 constant absorbing the `O(m')` per-round DS9/Sec8 setup, extraction,
loading, copy-out, and teardown overhead. -/
def cor44CufConstEff (cufCfg : ConstructUFansProgCfg) : ℕ :=
  cufCfg.constCuf + 15000

/-- Per-round additive loop-control overhead constant. -/
def cor44OvConst : ℕ := 250

/-- Concrete `Cor44ProgCfg` produced by `cor44Prog` from its `Construct-U-Fans` and
`Extend-Coloring` (`ExtendProgCfg`) callee configurations. -/
def cor44ProgCfg (cufCfg : ConstructUFansProgCfg) (extCfg : ExtendProgCfg) : Cor44ProgCfg where
  scratchSlope := 8 + max (66 + cufCfg.scratchSlope)
    (20 + extCfg.poolSlope + 400 * extCfg.etaSlope)
  scratchConst := max (54 + cufCfg.scratchConst)
    (18 + extCfg.poolConst + 1600 * extCfg.etaSlope + extCfg.etaConst) + 1
  vertArrays := max (3 + cufCfg.vertArrays) extCfg.vSlope + 1
  dictCapConst := 0
  C_cor := 2 * cor44DiscreteConstGen (cor44CufConstEff cufCfg) 3
    (extendProgK_ext extCfg) cor44OvConst + 200
  hC_cor := by omega
  E_exp := 12
  wordN := max 5 cufCfg.wordN
  wordM := max 48000 cufCfg.wordM
  wordConst := max 200000 cufCfg.wordConst

/-- Worst-case `extendCostBound` over `uEmpty ∈ {true, false}`. -/
noncomputable def extendCostBoundMax (extCfg : ExtendProgCfg) (m μ η : ℕ) : ℕ :=
  max (extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂ m μ η true)
    (extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂ m μ η false)

private theorem extendCostBound_le_max (extCfg : ExtendProgCfg) (m μ η : ℕ) (b : Bool) :
    extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂ m μ η b ≤
      extendCostBoundMax extCfg m μ η := by
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- Per-round worst-case oracle step bound of `cor44RoundProg`. -/
noncomputable def cor44RoundMaxCost (cufCfg : ConstructUFansProgCfg) (extCfg : ExtendProgCfg)
    (x : ExtendToInput) : ℕ :=
  let H := x.graph
  let ΔH := H.maxDeg
  let m' := x.sub.length
  let lam := (H.uncolored (colOfList x.es.length x.col)).card
  cor44CufConstEff cufCfg * (m' + ΔH * lam + 1) +
    extendCostBoundMax extCfg m' (ΔH + 1) (cor44Eta ΔH) + 230

theorem cor44_vert_ge_cuf (cufCfg : ConstructUFansProgCfg) (extCfg : ExtendProgCfg) (n : ℕ) :
    cufPhaseVertWords cufCfg n + n ≤ (cor44ProgCfg cufCfg extCfg).vertScratchSize n := by
  simp only [cufPhaseVertWords, cor44ProgCfg, Cor44ProgCfg.vertScratchSize,
    ConstructUFansProgCfg.vertScratchSize]
  have h1 : 3 + cufCfg.vertArrays ≤ max (3 + cufCfg.vertArrays) extCfg.vSlope := le_max_left _ _
  have hm := Nat.mul_le_mul_right n h1
  nlinarith

theorem cor44_vert_ge_ext (cufCfg : ConstructUFansProgCfg) (extCfg : ExtendProgCfg) (n : ℕ) :
    extCfg.vSize n + n ≤ (cor44ProgCfg cufCfg extCfg).vertScratchSize n := by
  simp only [ExtendProgCfg.vSize, cor44ProgCfg, Cor44ProgCfg.vertScratchSize]
  have h1 : extCfg.vSlope ≤ max (3 + cufCfg.vertArrays) extCfg.vSlope := le_max_right _ _
  have hm := Nat.mul_le_mul_right n h1
  nlinarith

theorem cor44_edge_ge_cuf (cufCfg : ConstructUFansProgCfg) (extCfg : ExtendProgCfg) (m' : ℕ) :
    8 * m' + cufPhaseEdgeWords cufCfg m' + 1 ≤
      (cor44ProgCfg cufCfg extCfg).edgeScratchSize m' := by
  simp only [cufPhaseEdgeWords, cor44ProgCfg, Cor44ProgCfg.edgeScratchSize,
    ConstructUFansProgCfg.edgeScratchSize]
  have h1 : 66 + cufCfg.scratchSlope ≤
      max (66 + cufCfg.scratchSlope) (20 + extCfg.poolSlope + 400 * extCfg.etaSlope) :=
    le_max_left _ _
  have h2 : 54 + cufCfg.scratchConst ≤
      max (54 + cufCfg.scratchConst)
        (18 + extCfg.poolConst + 1600 * extCfg.etaSlope + extCfg.etaConst) :=
    le_max_left _ _
  have hm := Nat.mul_le_mul_right m' h1
  nlinarith

theorem cor44_edge_ge_ext (cufCfg : ConstructUFansProgCfg) (extCfg : ExtendProgCfg) (m' : ℕ) :
    8 * m' + extPhaseEdgeWords extCfg m' + 1 ≤
      (cor44ProgCfg cufCfg extCfg).edgeScratchSize m' := by
  simp only [extPhaseEdgeWords, sec8SetupWords, extPhaseEtaWords, cor44ProgCfg,
    Cor44ProgCfg.edgeScratchSize, ExtendProgCfg.poolSize]
  have h1 : 20 + extCfg.poolSlope + 400 * extCfg.etaSlope ≤
      max (66 + cufCfg.scratchSlope) (20 + extCfg.poolSlope + 400 * extCfg.etaSlope) :=
    le_max_right _ _
  have h2 : 18 + extCfg.poolConst + 1600 * extCfg.etaSlope + extCfg.etaConst ≤
      max (54 + cufCfg.scratchConst)
        (18 + extCfg.poolConst + 1600 * extCfg.etaSlope + extCfg.etaConst) :=
    le_max_right _ _
  have hm := Nat.mul_le_mul_right m' h1
  nlinarith

theorem cor44_free_split_vert_cuf (cufCfg : ConstructUFansProgCfg) (extCfg : ExtendProgCfg)
    (vScrP n : ℕ) :
    let total := (cor44ProgCfg cufCfg extCfg).vertScratchSize n
    Assn.free vScrP total =
      Assn.free vScrP (cufPhaseVertWords cufCfg n) *
      Assn.free (vScrP + cufPhaseVertWords cufCfg n) (total - cufPhaseVertWords cufCfg n) := by
  intro total
  have hge := cor44_vert_ge_cuf cufCfg extCfg n
  have hlen : total = cufPhaseVertWords cufCfg n + (total - cufPhaseVertWords cufCfg n) := by omega
  conv_lhs => rw [hlen]
  rw [Assn.free_add']

theorem cor44_free_split_vert_ext (cufCfg : ConstructUFansProgCfg) (extCfg : ExtendProgCfg)
    (vScrP n : ℕ) :
    let total := (cor44ProgCfg cufCfg extCfg).vertScratchSize n
    Assn.free vScrP total =
      Assn.free vScrP (extCfg.vSize n) *
      Assn.free (vScrP + extCfg.vSize n) (total - extCfg.vSize n) := by
  intro total
  have hge := cor44_vert_ge_ext cufCfg extCfg n
  have hlen : total = extCfg.vSize n + (total - extCfg.vSize n) := by omega
  conv_lhs => rw [hlen]
  rw [Assn.free_add']

theorem cor44_free_split_edge_head (cufCfg : ConstructUFansProgCfg) (extCfg : ExtendProgCfg)
    (eScrP m' : ℕ) :
    let total := (cor44ProgCfg cufCfg extCfg).edgeScratchSize m'
    Assn.free eScrP total =
      Assn.free eScrP (8 * m') * Assn.free (eScrP + 8 * m') (total - 8 * m') := by
  intro total
  have hge := cor44_edge_ge_cuf cufCfg extCfg m'
  have hlen : total = 8 * m' + (total - 8 * m') := by omega
  conv_lhs => rw [hlen]
  rw [Assn.free_add']

theorem cor44_free_split_phase_cuf (cufCfg : ConstructUFansProgCfg) (extCfg : ExtendProgCfg)
    (phaseScr m' : ℕ) :
    let rem := (cor44ProgCfg cufCfg extCfg).edgeScratchSize m' - 8 * m'
    Assn.free phaseScr rem =
      Assn.free phaseScr (cufPhaseEdgeWords cufCfg m') *
      Assn.free (phaseScr + cufPhaseEdgeWords cufCfg m') (rem - cufPhaseEdgeWords cufCfg m') := by
  intro rem
  have hge := cor44_edge_ge_cuf cufCfg extCfg m'
  have hlen : rem = cufPhaseEdgeWords cufCfg m' + (rem - cufPhaseEdgeWords cufCfg m') := by omega
  conv_lhs => rw [hlen]
  rw [Assn.free_add']

theorem cor44_free_split_phase_ext (cufCfg : ConstructUFansProgCfg) (extCfg : ExtendProgCfg)
    (phaseScr m' : ℕ) :
    let rem := (cor44ProgCfg cufCfg extCfg).edgeScratchSize m' - 8 * m'
    Assn.free phaseScr rem =
      Assn.free phaseScr (extPhaseEdgeWords extCfg m') *
      Assn.free (phaseScr + extPhaseEdgeWords extCfg m') (rem - extPhaseEdgeWords extCfg m') := by
  intro rem
  have hge := cor44_edge_ge_ext cufCfg extCfg m'
  have hlen : rem = extPhaseEdgeWords extCfg m' + (rem - extPhaseEdgeWords extCfg m') := by omega
  conv_lhs => rw [hlen]
  rw [Assn.free_add']

/-! ### 2. Single round of Corollary 4.4 (`cor44RoundProg`) -/

/-- One round of Corollary 4.4: runs `cor44CufPhase` on DS9, counts remaining uncolored edges,
conditionally runs `cor44ExtPhase` on Section 8 when `18 * (lam - lam1) < lam`, re-zeroes
`outBuf`, and returns the new uncolored count `lam'`. -/
wram_def cor44RoundProg (fCufPhase fExtPhase fCountUncol fArrZero : ℕ)
    (eP, n, m, sP, m', ΔH, η, lam, cP, vScrP, eScrP, dictH) {
  outBuf := eScrP
  phaseScr := eScrP + 8 * m'
  cnt := fCufPhase(eP, n, m, sP, m', ΔH, cP, vScrP, phaseScr, outBuf, dictH)
  lam1 := fCountUncol(sP, m', cP)
  diff := lam - lam1
  if 18 * diff < lam {
    d1 := fExtPhase(eP, n, sP, m', ΔH, η, cP, vScrP, phaseScr, outBuf, cnt, dictH)
    lam1 := fCountUncol(sP, m', cP)
  }
  d2 := fArrZero(outBuf, 8 * m')
  return lam1
}

theorem cor44RoundProg_noRand (fCufPhase fExtPhase fCountUncol fArrZero : ℕ) :
    (cor44RoundProg fCufPhase fExtPhase fCountUncol fArrZero).NoRand := by
  unfold cor44RoundProg; simp [Stmt.NoRand]

/-- Standard `OSpec` for `cor44RoundProg`: takes a valid partial `(ΔH + 1)`-coloring with `1 ≤ lam`
and returns `col'` satisfying `AgreeOutsideSub` and a `Cor44RoundStep` witness on `x.graph`. -/
def cor44RoundProgOSpec (cufCfg : ConstructUFansProgCfg) (extCfg : ExtendProgCfg)
    (K : ℕ) (colorBound keyBound : Option ℕ) (w : ℕ) :
    OSpec DictState ExtendToInput where
  pre := fun x args ds =>
    let cfg := cor44ProgCfg cufCfg extCfg
    let H := x.graph
    let ΔH := H.maxDeg
    let lam := (H.uncolored (colOfList x.es.length x.col)).card
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, ΔH, cor44Eta ΔH, lam,
          cP, vScrP, eScrP, dictH] ∧
        detDictCleanInv dictH K colorBound keyBound ds ∧
        ColorBoundGe colorBound (ΔH + 1) ∧
        KeyBoundGe keyBound (4 * x.n) ∧
        16 * x.sub.length ≤ K ∧
        x.sub.Nodup ∧
        (∀ e ∈ x.sub, e < x.es.length) ∧
        x.col.length = x.es.length ∧
        H.IsSimple ∧
        3 ≤ ΔH ∧
        H.IsPartialColoring (ΔH + 1) (colOfList x.es.length x.col) ∧
        1 ≤ lam ∧
        cfg.wordBound x.n x.es.length < 2 ^ w ∧
        vScrP + cfg.vertScratchSize x.n ≤ 2 ^ w ∧
        eScrP + cfg.edgeScratchSize x.sub.length ≤ 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.free vScrP (cfg.vertScratchSize x.n) *
      Assn.free eScrP (cfg.edgeScratchSize x.sub.length)
  post := fun x args _ lam' ds' =>
    let cfg := cor44ProgCfg cufCfg extCfg
    let H := x.graph
    let ΔH := H.maxDeg
    let lam := (H.uncolored (colOfList x.es.length x.col)).card
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, ΔH, cor44Eta ΔH, lam,
          cP, vScrP, eScrP, dictH] ∧
        detDictCleanInv dictH K colorBound keyBound ds' ∧
        AgreeOutsideSub x.sub x.col col' ∧
        lam' = (H.uncolored (colOfList x.es.length col')).card ∧
        ∃ sRound, Cor44RoundStep H (cor44CufConstEff cufCfg) (extendProgK_ext extCfg) cor44OvConst
          (colOfList x.es.length x.col) (colOfList x.es.length col') sRound⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP col' *
      Assn.free vScrP (cfg.vertScratchSize x.n) *
      Assn.free eScrP (cfg.edgeScratchSize x.sub.length)

private theorem ten_le_cor44Eta (Δ : ℕ) : 10 ≤ cor44Eta Δ := by
  unfold cor44Eta
  have h1 : 1 ≤ 2 ^ (Nat.sqrt (Nat.log 2 Δ) + 1) := Nat.one_le_pow _ _ (by omega)
  omega

private theorem cor44Eta_sq_le_of_le {Δ m' : ℕ} (hΔ : Δ ≤ m') :
    (cor44Eta Δ) ^ 2 ≤ 400 * m' + 1600 := by
  unfold cor44Eta
  set s := Nat.sqrt (Nat.log 2 Δ)
  have hsq : (10 * 2 ^ (s + 1)) ^ 2 = 400 * 2 ^ (2 * s) := by
    rw [mul_pow, ← pow_mul, show (s + 1) * 2 = 2 * s + 2 by omega, pow_add]; ring
  rw [hsq]
  by_cases hs : s ≤ 1
  · have hpow : 2 ^ (2 * s) ≤ 4 := by
      calc 2 ^ (2 * s) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 := by norm_num
    omega
  · have hs2 : 2 ≤ s := by omega
    have h2s_le : 2 * s ≤ s * s := Nat.mul_le_mul_right s hs2
    have hss_le : s * s ≤ Nat.log 2 Δ := Nat.sqrt_le (Nat.log 2 Δ)
    have hΔ_pos : Δ ≠ 0 := by
      intro h0; subst h0; simp [s] at hs2
    have hpow_le : 2 ^ (2 * s) ≤ Δ :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (le_trans h2s_le hss_le))
        (Nat.pow_log_le_self 2 hΔ_pos)
    omega

private theorem agreeOutsideSub_trans {sub c₀ c₁ c₂ : List ℕ}
    (h₁ : AgreeOutsideSub sub c₀ c₁) (h₂ : AgreeOutsideSub sub c₁ c₂) :
    AgreeOutsideSub sub c₀ c₂ :=
  ⟨h₁.1.trans h₂.1, fun j hj hnot => (h₁.2 j hj hnot).trans (h₂.2 j (h₁.1 ▸ hj) hnot)⟩

private theorem lift_partialColoring_from_local {x : ExtendToInput}
    (hsub : ∀ e ∈ x.sub, e < x.es.length) {col₁ : List ℕ}
    (hpart1_loc : (localSubGraph x hsub).IsPartialColoring (x.graph.maxDeg + 1)
      (localCol x hsub col₁)) :
    x.graph.IsPartialColoring (x.graph.maxDeg + 1) (colOfList x.es.length col₁) := by
  refine ⟨fun e he c hc => ?_, fun e₁ he₁ e₂ he₂ hne hsh c hc₁ hc₂ => ?_⟩
  · have hmem := (mem_subFinset_iff x.es x.sub e).mp he
    obtain ⟨i, hi, his⟩ := List.getElem_of_mem hmem
    have hfeq : (⟨x.sub[i]'hi, hsub _ (List.getElem_mem hi)⟩ : Fin x.es.length) = e := Fin.ext his
    have hc' : localCol x hsub col₁ i = some c := by simp [localCol, hi, hfeq, hc]
    exact hpart1_loc.1 i (Finset.mem_range.mpr hi) c hc'
  · have hm1 := (mem_subFinset_iff x.es x.sub e₁).mp he₁
    have hm2 := (mem_subFinset_iff x.es x.sub e₂).mp he₂
    obtain ⟨i₁, hi₁, hs1⟩ := List.getElem_of_mem hm1
    obtain ⟨i₂, hi₂, hs2⟩ := List.getElem_of_mem hm2
    have hine : i₁ ≠ i₂ := fun h => hne (Fin.ext (hs1.symm.trans (h ▸ hs2)))
    obtain ⟨v, hv₁, hv₂⟩ := hsh
    have hsh' : ∃ w ∈ (localSubGraph x hsub).ends i₁, w ∈ (localSubGraph x hsub).ends i₂ := by
      refine ⟨v.val, ?_, ?_⟩
      · rw [localSubGraph_ends hi₁, Sym2.mem_iff]
        simp only [ExtendToInput.graph, subEdgeGraph_ends, List.get_eq_getElem, Sym2.mem_iff] at hv₁
        simp only [hs1]
        rcases hv₁ with h | h <;> [exact Or.inl (congrArg Fin.val h); exact Or.inr (congrArg Fin.val h)]
      · rw [localSubGraph_ends hi₂, Sym2.mem_iff]
        simp only [ExtendToInput.graph, subEdgeGraph_ends, List.get_eq_getElem, Sym2.mem_iff] at hv₂
        simp only [hs2]
        rcases hv₂ with h | h <;> [exact Or.inl (congrArg Fin.val h); exact Or.inr (congrArg Fin.val h)]
    have hc1' : localCol x hsub col₁ i₁ = some c := by
      simp [localCol, hi₁, (Fin.ext hs1 : (⟨x.sub[i₁]'hi₁, _⟩ : Fin x.es.length) = e₁), hc₁]
    have hc2' : localCol x hsub col₁ i₂ = some c := by
      simp [localCol, hi₂, (Fin.ext hs2 : (⟨x.sub[i₂]'hi₂, _⟩ : Fin x.es.length) = e₂), hc₂]
    exact hpart1_loc.2 i₁ (Finset.mem_range.mpr hi₁) i₂ (Finset.mem_range.mpr hi₂) hine hsh' c hc1' hc2'

private theorem cor44_sCuf_le (cufCfg : ConstructUFansProgCfg) (x : ExtendToInput) :
    cor44CufPhaseCost cufCfg x + 2 * countSubUncolCost x.sub.length +
      (18 * (8 * x.sub.length) + 14) + (2800 * x.sub.length + 1500) ≤
      cor44CufConstEff cufCfg *
        (x.sub.length + x.graph.maxDeg * (x.graph.uncolored (colOfList x.es.length x.col)).card + 1) := by
  dsimp only [cor44CufPhaseCost, countSubUncolCost, cor44CufConstEff]
  set a := x.sub.length
  set b := x.graph.maxDeg * (x.graph.uncolored (colOfList x.es.length x.col)).card
  have h1 : (cufCfg.constCuf + 15000) * (a + b + 1) =
      cufCfg.constCuf * (a + b + 1) + 15000 * a + 15000 * b + 15000 := by ring
  omega

private theorem extendPost_mono_K {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)} {η : ℕ}
    {res : ColorExtendResult E} {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    (h : ExtendPost G μ χ U η res K₁) : ExtendPost G μ χ U η res K₂ := by
  refine ⟨h.1, le_trans h.2 ?_⟩
  have h1 : 0 ≤ (G.edges.card : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) + 1 := by
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · by_cases hη1 : η ≤ 1
      · interval_cases η <;> simp
      · have hlogμ : 0 ≤ Real.log (μ : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hμ0)
        have hlogη : 0 < Real.log (η : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < η))
        have hq : 0 ≤ Real.log (μ : ℝ) / Real.log (η : ℝ) := div_nonneg hlogμ (le_of_lt hlogη)
        positivity
  have hKr : (K₁ : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hK
  exact mul_le_mul_of_nonneg_right hKr h1

theorem cor44RoundProg_omeets {cufCfg : ConstructUFansProgCfg} {extCfg : ExtendProgCfg}
    {K : ℕ} {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCufPhase fExtPhase fCountUncol fArrZero : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (cor44RoundProg fCufPhase fExtPhase fCountUncol fArrZero))
    (isPriv : ℕ → Bool)
    (hCufPhase : OMeets (rdictOracle w dp isPriv) w p fCufPhase
      ((cor44CufPhaseOSpec cufCfg K dp.colorBound dp.keyBound w).withCost fun x _ =>
        cor44CufPhaseCost cufCfg x.1))
    (hExtPhase : OMeets (rdictOracle w dp isPriv) w p fExtPhase
      ((cor44ExtPhaseOSpec extCfg K dp.colorBound dp.keyBound w).withCost fun x _ =>
        cor44ExtPhaseCost extCfg x.1.1.sub.length x.1.1.graph.maxDeg x.2.2
          (decide (x.2.1.toFinset = ∅))))
    (hCountUncol : OMeets (rdictOracle w dp isPriv) w p fCountUncol
      (((countSubUncolSpec w).withCost fun x _ => countSubUncolCost x.sub.length).toOSpec DictState))
    (hArrZero : OMeets (rdictOracle w dp isPriv) w p fArrZero
      ((arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((cor44RoundProgOSpec cufCfg extCfg K dp.colorBound dp.keyBound w).withCost fun x _ =>
        cor44RoundMaxCost cufCfg extCfg x) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with
    hclean hColB hKeyB hcapK hnd hsub hcol hsimp hΔ3 hproper hlam1 hwb hv_fit_tot he_fit_tot
  sep_words
  set cfg := cor44ProgCfg cufCfg extCfg
  set H := x.graph
  set ΔH := H.maxDeg
  set m' := x.sub.length
  set lam := (H.uncolored (colOfList x.es.length x.col)).card
  have hH_edges : H.edges.card = m' := subEdgeGraph_edges_card (hloop := x.hloop) hnd hsub
  have hΔ_le_m' : ΔH ≤ m' := by
    have h1 : ΔH ≤ H.edges.card := Finset.sup_le fun v _ =>
      Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hm'_le_m : m' ≤ x.es.length := by
    have h1 : H.edges.card ≤ (Finset.univ : Finset (Fin x.es.length)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simp only [Finset.card_fin] at h1
    omega
  have hn4 : 4 ≤ x.n := by
    have h := H.maxDeg_add_one_le_card hsimp (by omega)
    rw [Fintype.card_fin] at h
    omega
  have hn_pos : 0 < x.n := by omega
  have hm_pos : 0 < x.es.length := by omega
  have hlam_le_m' : lam ≤ m' := hH_edges ▸ H.card_uncolored_le_card_edges _
  dsimp only [cfg, Cor44ProgCfg.wordBound, cor44ProgCfg] at hwb
  have hcufWb : cufCfg.wordBound x.n m' < 2 ^ w := by
    unfold ConstructUFansProgCfg.wordBound
    have h1 : cufCfg.wordN ≤ max 5 cufCfg.wordN := le_max_right _ _
    have h2 : cufCfg.wordM ≤ max 48000 cufCfg.wordM := le_max_right _ _
    have h3 : cufCfg.wordConst ≤ max 200000 cufCfg.wordConst := le_max_right _ _
    have hn_m := Nat.mul_le_mul_right x.n h1
    have hm_m := Nat.mul_le_mul h2 hm'_le_m
    omega
  have h4n : 4 * x.n + 2 < 2 ^ w := by
    have h1 : 5 ≤ max 5 cufCfg.wordN := le_max_left _ _
    have hn_m := Nat.mul_le_mul_right x.n h1
    omega
  have h48k : 48000 * m' + 200000 < 2 ^ w := by
    have h2 : 48000 ≤ max 48000 cufCfg.wordM := le_max_left _ _
    have h3 : 200000 ≤ max 200000 cufCfg.wordConst := le_max_left _ _
    have hm_m := Nat.mul_le_mul h2 hm'_le_m
    omega
  have h72m : 72 * m' + 200 < 2 ^ w := by omega
  have h100m : 100 * m' + 100 < 2 ^ w := by omega
  have h2m : 2 * x.es.length + 1 < 2 ^ w := by
    have h2 : 48000 ≤ max 48000 cufCfg.wordM := le_max_left _ _
    have hm_m := Nat.mul_le_mul_right x.es.length h2
    omega
  have hη10 : 10 ≤ cor44Eta ΔH := ten_le_cor44Eta ΔH
  have hη_sq : (cor44Eta ΔH) ^ 2 ≤ 400 * m' + 1600 := cor44Eta_sq_le_of_le hΔ_le_m'
  have hη_w : (10 * cor44Eta ΔH + 1) ^ 2 + 100 < 2 ^ w := by
    have h1 : 20 * cor44Eta ΔH ≤ 2 * (cor44Eta ΔH) ^ 2 := by nlinarith
    have h2 : (10 * cor44Eta ΔH + 1) ^ 2 + 100 = 100 * (cor44Eta ΔH) ^ 2 + 20 * cor44Eta ΔH + 101 := by ring
    omega
  dsimp only [cfg] at hv_fit_tot he_fit_tot
  have hv_cuf_lt : vScrP + cufPhaseVertWords cufCfg x.n < 2 ^ w := by
    have := cor44_vert_ge_cuf cufCfg extCfg x.n; omega
  have hv_ext_lt : vScrP + extCfg.vSize x.n < 2 ^ w := by
    have := cor44_vert_ge_ext cufCfg extCfg x.n; omega
  have he_cuf_lt : (eScrP + 8 * m') + cufPhaseEdgeWords cufCfg m' < 2 ^ w := by
    have := cor44_edge_ge_cuf cufCfg extCfg m'; omega
  have he_ext_lt : (eScrP + 8 * m') + extPhaseEdgeWords extCfg m' < 2 ^ w := by
    have := cor44_edge_ge_ext cufCfg extCfg m'; omega
  have hout_fit : eScrP + 8 * m' ≤ 2 ^ w := by omega
  have hsP_fit : sP + m' ≤ 2 ^ w := hwords_2 (List.ne_nil_of_length_pos (by omega))
  have hcP_fit : cP + x.es.length ≤ 2 ^ w := by
    have h := hwords_3 (List.ne_nil_of_length_pos (by omega))
    rwa [hcol] at h
  -- Split scratch blocks
  sep_apply cor44_free_split_vert_cuf cufCfg extCfg vScrP x.n
  sep_apply cor44_free_split_edge_head cufCfg extCfg eScrP m'
  sep_apply cor44_free_split_phase_cuf cufCfg extCfg (eScrP + 8 * m') m'
  -- Pointer setup
  sep_step
  sep_step
  -- Call 1: `cor44CufPhase`
  sep_step from (⟨x, ⟨hsub⟩⟩ : Σ x : ExtendToInput, PLift (∀ e ∈ x.sub, e < x.es.length)) with
    hclean1 hagree1 hfans_le hfans_nd hpart1_loc huncol1_loc hsep1_loc hprog1_loc
  sep_apply (cor44_free_split_phase_cuf cufCfg extCfg (eScrP + 8 * m') m').symm
  sep_apply (cor44_free_split_vert_cuf cufCfg extCfg vScrP x.n).symm
  -- Call 2: `countSubUncol` on `col₁`
  let x₁ : ExtendToInput := ⟨x.n, x.es, x.hloop, x.sub, col₁⟩
  have hcol₁_len : col₁.length = x.es.length := hagree1.1.symm.trans hcol
  have hm'_lt1 : x₁.sub.length + 2 < 2 ^ w := by simp only [x₁]; omega
  sep_step from x₁
  -- Bridge CUF postcondition from `localSubGraph` to `H`
  set U₁_H := fans.toFinset.image (liftUFan3 x hsub hn_pos hm_pos)
  have hliftU := liftUFan3_isSeparableUFans (x := x₁) (hsub := hsub) hnd hn_pos hm_pos hsep1_loc
  have huncol_loc_eq : ((localSubGraph x hsub).uncolored (localCol x hsub x.col)).card = lam :=
    localSubGraph_uncolored_card hnd hsub
  have huncol1_loc_eq : ((localSubGraph x hsub).uncolored (localCol x hsub col₁)).card =
      (H.uncolored (colOfList x.es.length col₁)).card :=
    localSubGraph_uncolored_card (x := x₁) hnd hsub
  have hpart1_H : H.IsPartialColoring (ΔH + 1) (colOfList x.es.length col₁) :=
    lift_partialColoring_from_local hsub hpart1_loc
  have huncol1_le_H : (H.uncolored (colOfList x.es.length col₁)).card ≤ lam := by omega
  have hprog1_H : lam ≤ 18 * (lam - (H.uncolored (colOfList x.es.length col₁)).card) ∨
      lam ≤ 18 * U₁_H.card := by
    have hcard_eq : U₁_H.card = fans.toFinset.card := hliftU.2
    omega
  set sCuf := cor44CufPhaseCost cufCfg x + 2 * countSubUncolCost m' + (18 * (8 * m') + 14) +
    (2800 * m' + 1500)
  have hsCuf_le : sCuf ≤ cor44CufConstEff cufCfg * (H.edges.card + ΔH * lam + 1) := by
    rw [hH_edges]; exact cor44_sCuf_le cufCfg x
  have hcuf_rel : ConstructUFansRelPost H (colOfList x.es.length x.col)
      (colOfList x.es.length col₁) U₁_H sCuf (cor44CufConstEff cufCfg) :=
    ⟨hpart1_H, hliftU.1, huncol1_le_H, hprog1_H, hsCuf_le⟩
  -- `diff := lam - lam1` and branch `if 18 * diff < lam`
  sep_step
  sep_step
  · -- Branch 2: `18 * (lam - lam1) < lam`, run `cor44ExtPhase`!
    have hlam_le_18U : lam ≤ 18 * U₁_H.card := by
      rcases hprog1_H with h1 | h2
      · have hlam1_eq : lam1 = (H.uncolored (colOfList x.es.length col₁)).card := hlam1_1
        omega
      · exact h2
    sep_apply cor44_free_split_vert_ext cufCfg extCfg vScrP x.n
    sep_apply cor44_free_split_phase_ext cufCfg extCfg (eScrP + 8 * m') m'
    sep_step
    sep_step from (⟨x₁, ⟨hsub⟩⟩, fans, cor44Eta ΔH) with _ hclean2 hagree2 hext2_loc_ex
    sep_apply (cor44_free_split_phase_ext cufCfg extCfg (eScrP + 8 * m') m').symm
    sep_apply (cor44_free_split_vert_ext cufCfg extCfg vScrP x.n).symm
    let x₂ : ExtendToInput := ⟨x.n, x.es, x.hloop, x.sub, col₂⟩
    have hcol₂_len : col₂.length = x.es.length := hagree2.1.symm.trans hcol₁_len
    have hm'_lt2 : x₂.sub.length + 2 < 2 ^ w := by simp only [x₂]; omega
    sep_step from x₂ with hlam2_eq
    have hbuf_len : (ufan3Buf m' fans).length = 8 * m' := ufan3Buf_length hfans_le
    sep_step from (ufan3Buf m' fans)
    rw [hbuf_len]
    sep_apply (cor44_free_split_edge_head cufCfg extCfg eScrP m').symm
    obtain ⟨sExt, hext2_loc⟩ := hext2_loc_ex
    have hext2_H_raw :=
      lift_extendDepthPost_to_extendPost (x := x₁) (hsub := hsub) hnd hn_pos hm_pos
        hsep1_loc hη10 hext2_loc
    have hK_mono : max (4 * extCfg.K₁ + 12) (20 * extCfg.K₂ + 2) ≤ extendProgK_ext extCfg := by
      unfold extendProgK_ext; omega
    have hext2_H : ExtendPost H (ΔH + 1) (colOfList x.es.length col₁) U₁_H (cor44Eta ΔH)
        ⟨colOfList x.es.length col₂, sExt⟩ (extendProgK_ext extCfg) :=
      extendPost_mono_K hK_mono hext2_H_raw
    have hround_ex : ∃ sRound, Cor44RoundStep H (cor44CufConstEff cufCfg) (extendProgK_ext extCfg)
        cor44OvConst (colOfList x.es.length x.col) (colOfList x.es.length col₂) sRound :=
      ⟨sCuf + sExt + cor44OvConst, colOfList x.es.length col₁, U₁_H, sCuf, hcuf_rel,
        Or.inr ⟨hlam_le_18U, ⟨colOfList x.es.length col₂, sExt⟩, hext2_H, rfl, le_rfl⟩⟩
    have hagree_all : AgreeOutsideSub x.sub x.col col₂ := agreeOutsideSub_trans hagree1 hagree2
    have hext_le :
        extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
          m' (ΔH + 1) (cor44Eta ΔH) (decide (fans.toFinset = ∅)) ≤
        extendCostBoundMax extCfg m' (ΔH + 1) (cor44Eta ΔH) :=
      extendCostBound_le_max extCfg m' (ΔH + 1) (cor44Eta ΔH) _
    sep_step
    · have hx₁g : x₁.graph = x.graph := rfl
      rw [hH_edges] at hsCuf_le
      dsimp only [cor44RoundMaxCost, cor44ExtPhaseCost, cor44OvConst, sCuf,
        H, m', ΔH, lam] at hsCuf_le hext_le ⊢
      simp only [hx₁g, x₁, x₂] at hsCuf_le hext_le ⊢
      omega
    · exact hlam2_eq
    · exact hΔ_le_m'
  · -- Branch 1: `lam ≤ 18 * (lam - lam1)`, skip `cor44ExtPhase`!
    sep_step
    have hbuf_len : (ufan3Buf m' fans).length = 8 * m' := ufan3Buf_length hfans_le
    sep_step from (ufan3Buf m' fans)
    rw [hbuf_len]
    sep_apply (cor44_free_split_edge_head cufCfg extCfg eScrP m').symm
    have hround_ex : ∃ sRound, Cor44RoundStep H (cor44CufConstEff cufCfg) (extendProgK_ext extCfg)
        cor44OvConst (colOfList x.es.length x.col) (colOfList x.es.length col₁) sRound :=
      ⟨sCuf + cor44OvConst, colOfList x.es.length col₁, U₁_H, sCuf, hcuf_rel,
        Or.inl ⟨by
          have hlam1_eq : lam1 = (H.uncolored (colOfList x.es.length col₁)).card := hlam1_1
          omega, rfl, le_rfl⟩⟩
    sep_step
    · rw [hH_edges] at hsCuf_le
      dsimp only [cor44RoundMaxCost, cor44OvConst, sCuf, x₁, H, m', ΔH, lam] at hsCuf_le ⊢
      omega
    · exact hlam1_1

/-! ### 3. Pure arithmetic bound on `cor44RoundMaxCost` and total loop credits -/

/-- Any simple graph with `3 ≤ H.maxDeg` admits a nonempty separable u-fan collection under the
empty coloring `fun _ => none`, allowing direct application of `extendCostBound_le_real` to both
branches of `extendCostBoundMax`. -/
private theorem extendCostBoundMax_real_le {extCfg : ExtendProgCfg}
    {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {H : EdgeGraph V E} (hsimp : H.IsSimple) (hΔ3 : 3 ≤ H.maxDeg) :
    (extendCostBoundMax extCfg H.edges.card (H.maxDeg + 1) (cor44Eta H.maxDeg) : ℝ) ≤
      (extendProgK_ext extCfg : ℝ) * ((H.edges.card : ℝ) * ((cor44Eta H.maxDeg : ℝ) ^ 4) *
        (Real.log ((H.maxDeg + 1 : ℕ) : ℝ) / Real.log (cor44Eta H.maxDeg : ℝ)) + 1) := by
  set η := cor44Eta H.maxDeg
  set μ := H.maxDeg + 1
  have hη10 : 10 ≤ η := ten_le_cor44Eta H.maxDeg
  let χ₀ : E → Option ℕ := fun _ => none
  have hU_empty : IsSeparableUFans H μ χ₀ ∅ :=
    ⟨⟨fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _),
      fun _ _ h => absurd h (Finset.notMem_empty _)⟩,
     fun _ h => absurd h (Finset.notMem_empty _)⟩
  -- Construct a singleton u-fan `{f₀}` at a vertex of maximum degree `≥ 3`.
  have hne_V : (Finset.univ : Finset V).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : H.maxDeg = 0 := by simp [EdgeGraph.maxDeg, h]
    omega
  obtain ⟨u, _, hu_deg⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset V) hne_V H.deg
  have hdeg_ge : 3 ≤ (H.incident u).card := by
    have : H.maxDeg = H.deg u := hu_deg
    unfold EdgeGraph.deg at this
    omega
  obtain ⟨e₁, he₁, e₂, he₂, hne_e⟩ := Finset.one_lt_card.mp (by omega : 1 < (H.incident u).card)
  rw [EdgeGraph.mem_incident] at he₁ he₂
  obtain ⟨v, hv⟩ := Sym2.mem_iff_exists.mp he₁.2
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he₂.2
  have hv_ne_u : u ≠ v := fun h => by
    subst h; exact H.loopless e₁ he₁.1 (by rw [hv]; simp)
  have hw_ne_u : u ≠ w := fun h => by
    subst h; exact H.loopless e₂ he₂.1 (by rw [hw]; simp)
  have hv_ne_w : v ≠ w := fun h => by
    subst h; exact hne_e (hsimp e₁ he₁.1 e₂ he₂.1 (hv.trans hw.symm))
  let f₀ : UFan3 V E := ⟨u, v, w, e₁, e₂, 1, 2, 2⟩
  have hmiss0 : ∀ x c, 1 ≤ c → c ≤ μ → c ∈ H.miss μ χ₀ x := fun x c hc1 hcμ => by
    rw [EdgeGraph.mem_miss]
    refine ⟨⟨hc1, hcμ⟩, fun e _ => by simp [χ₀]⟩
  have hf₀ : IsUFan H μ χ₀ f₀ :=
    ⟨⟨hv_ne_u, hw_ne_u, hv_ne_w, he₁.1, hv, rfl, he₂.1, hw, rfl,
      hmiss0 u 1 (by omega) (by omega), hmiss0 v 2 (by omega) (by omega),
      hmiss0 w 2 (by omega) (by omega)⟩, by dsimp [f₀]; omega, rfl⟩
  have hU_single : IsSeparableUFans H μ χ₀ {f₀} :=
    ⟨⟨fun f hf => by rw [Finset.mem_singleton.mp hf]; exact hf₀.1,
      fun f₁ hf₁ f₂ hf₂ hne => by
        rw [Finset.mem_singleton.mp hf₁, Finset.mem_singleton.mp hf₂] at hne; exact absurd rfl hne,
      fun x f₁ hf₁ f₂ hf₂ _ _ _ => by
        rw [Finset.mem_singleton.mp hf₁, Finset.mem_singleton.mp hf₂]⟩,
     fun f hf => by rw [Finset.mem_singleton.mp hf]; exact hf₀⟩
  have htrue := extendCostBound_le_real (C_empty := extCfg.C_empty) (C_base := extCfg.C_base)
    (C_ov := extCfg.C_ov) (K₁ := extCfg.K₁) (K₂ := extCfg.K₂) hU_empty hη10
  have hfalse := extendCostBound_le_real (C_empty := extCfg.C_empty) (C_base := extCfg.C_base)
    (C_ov := extCfg.C_ov) (K₁ := extCfg.K₁) (K₂ := extCfg.K₂) hU_single hη10
  simp only [decide_true] at htrue
  have hne_single : ({f₀} : Finset (UFan3 V E)) ≠ ∅ := Finset.singleton_ne_empty f₀
  simp only [hne_single, decide_false] at hfalse
  have hK_le : ((max extCfg.C_empty (max (2 * max (2 * extCfg.K₁ + extCfg.C_ov)
      (2 * extCfg.K₂ + extCfg.C_base)) (20 * extCfg.K₂ + extCfg.C_base + 1)) : ℕ) : ℝ) ≤
      (extendProgK_ext extCfg : ℝ) := by
    exact_mod_cast (by unfold extendProgK_ext; omega :
      max extCfg.C_empty (max (2 * max (2 * extCfg.K₁ + extCfg.C_ov)
        (2 * extCfg.K₂ + extCfg.C_base)) (20 * extCfg.K₂ + extCfg.C_base + 1)) ≤
      extendProgK_ext extCfg)
  have hterm_nn : 0 ≤ (H.edges.card : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) + 1 := by
    have hlogμ : 0 ≤ Real.log (μ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ μ))
    have hlogη : 0 < Real.log (η : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < η))
    have hq : 0 ≤ Real.log (μ : ℝ) / Real.log (η : ℝ) := div_nonneg hlogμ (le_of_lt hlogη)
    positivity
  have hmax : (extendCostBoundMax extCfg H.edges.card μ η : ℝ) =
      max (extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
            H.edges.card μ η true : ℝ)
          (extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
            H.edges.card μ η false : ℝ) := by
    unfold extendCostBoundMax; push_cast; rfl
  rw [hmax]
  exact le_trans (max_le htrue hfalse) (mul_le_mul_of_nonneg_right hK_le hterm_nn)

private theorem cor44RoundMaxCost_add_le {cufCfg : ConstructUFansProgCfg} {extCfg : ExtendProgCfg}
    {x : ExtendToInput} (hnd : x.sub.Nodup) (hsub : ∀ e ∈ x.sub, e < x.es.length)
    (hsimp : x.graph.IsSimple) (hΔ3 : 3 ≤ x.graph.maxDeg)
    (hlam3 : x.graph.maxDeg * (x.graph.uncolored (colOfList x.es.length x.col)).card ≤
      3 * x.sub.length) :
    ((cor44RoundMaxCost cufCfg extCfg x + 20 : ℕ) : ℝ) ≤
      (cor44RoundConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst : ℝ) *
        (x.sub.length : ℝ) * (2 : ℝ) ^ (5 * sqrtLog2 x.graph.maxDeg) := by
  set H := x.graph
  set Δ := H.maxDeg
  set m' := x.sub.length
  set lam := (H.uncolored (colOfList x.es.length x.col)).card
  have hH_edges : H.edges.card = m' := subEdgeGraph_edges_card (hloop := x.hloop) hnd hsub
  have hΔ_le_m' : Δ ≤ m' := by
    have h1 : Δ ≤ H.edges.card := Finset.sup_le fun v _ =>
      Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hm1 : 1 ≤ m' := by omega
  have h2pow5_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (5 * sqrtLog2 Δ) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (by norm_num) (sqrtLog2_nonneg Δ))
  have hcuf_le : (cor44CufConstEff cufCfg * (m' + Δ * lam + 1) : ℝ) ≤
      (cor44CufConstEff cufCfg : ℝ) * (3 + 2 : ℝ) * (m' : ℝ) := by
    have h1 : m' + Δ * lam + 1 ≤ 5 * m' := by omega
    have h2 : cor44CufConstEff cufCfg * (m' + Δ * lam + 1) ≤ cor44CufConstEff cufCfg * (5 * m') :=
      Nat.mul_le_mul_left _ h1
    have h2r : ((cor44CufConstEff cufCfg * (m' + Δ * lam + 1) : ℕ) : ℝ) ≤
        ((cor44CufConstEff cufCfg * (5 * m') : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h2r ⊢; linarith
  have hext_r := extendCostBoundMax_real_le (extCfg := extCfg) hsimp hΔ3
  rw [hH_edges] at hext_r
  have hη_le : (cor44Eta Δ : ℝ) ≤ 20 * (2 : ℝ) ^ sqrtLog2 Δ := cor44Eta_le_twenty_mul_two_rpow Δ
  have hη4_le : (cor44Eta Δ : ℝ) ^ 4 ≤ 160000 * (2 : ℝ) ^ (4 * sqrtLog2 Δ) := by
    have hnn : 0 ≤ (cor44Eta Δ : ℝ) := Nat.cast_nonneg _
    have h4 := pow_le_pow_left₀ hnn hη_le 4
    have hpow : ((2 : ℝ) ^ sqrtLog2 Δ) ^ 4 = (2 : ℝ) ^ (4 * sqrtLog2 Δ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ sqrtLog2 Δ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have : (20 * (2 : ℝ) ^ sqrtLog2 Δ) ^ 4 = 160000 * ((2 : ℝ) ^ sqrtLog2 Δ) ^ 4 := by ring
    linarith
  have hlog_le : Real.log ((Δ + 1 : ℕ) : ℝ) / Real.log (cor44Eta Δ : ℝ) ≤ sqrtLog2 Δ :=
    log_succ_div_log_cor44Eta_le_sqrtLog2 (by omega)
  have hsqrt_le : sqrtLog2 Δ ≤ 2 * (2 : ℝ) ^ sqrtLog2 Δ := by
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [one_div, Real.log_inv] at h; linarith
    have h2pow : (2 : ℝ) ^ sqrtLog2 Δ = Real.exp (Real.log 2 * sqrtLog2 Δ) :=
      Real.rpow_def_of_pos (by norm_num) _
    have hlin : (1 / 2 : ℝ) * sqrtLog2 Δ ≤ Real.log 2 * sqrtLog2 Δ :=
      mul_le_mul_of_nonneg_right h2 (sqrtLog2_nonneg Δ)
    have hexp := Real.add_one_le_exp (Real.log 2 * sqrtLog2 Δ)
    rw [← h2pow] at hexp
    linarith
  have hpow5 : (2 : ℝ) ^ (4 * sqrtLog2 Δ) * (2 : ℝ) ^ sqrtLog2 Δ = (2 : ℝ) ^ (5 * sqrtLog2 Δ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hη4_log : (cor44Eta Δ : ℝ) ^ 4 * (Real.log ((Δ + 1 : ℕ) : ℝ) / Real.log (cor44Eta Δ : ℝ)) ≤
      320000 * (2 : ℝ) ^ (5 * sqrtLog2 Δ) := by
    have hlog_nn : 0 ≤ Real.log ((Δ + 1 : ℕ) : ℝ) / Real.log (cor44Eta Δ : ℝ) := by
      have hη10 := ten_le_cor44Eta Δ
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Δ + 1)))
        (le_of_lt (Real.log_pos (by exact_mod_cast (by omega : 1 < cor44Eta Δ))))
    have h1 := mul_le_mul hη4_le (le_trans hlog_le hsqrt_le) hlog_nn (by positivity)
    linarith [show 160000 * (2 : ℝ) ^ (4 * sqrtLog2 Δ) * (2 * (2 : ℝ) ^ sqrtLog2 Δ) =
        320000 * (2 : ℝ) ^ (5 * sqrtLog2 Δ) by
      linear_combination 320000 * hpow5]
  have hm_ge1 : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm1
  have hext_final : (extendCostBoundMax extCfg m' (Δ + 1) (cor44Eta Δ) : ℝ) ≤
      320001 * (extendProgK_ext extCfg : ℝ) * (m' : ℝ) * (2 : ℝ) ^ (5 * sqrtLog2 Δ) := by
    have h1 : (m' : ℝ) * (cor44Eta Δ : ℝ) ^ 4 * (Real.log ((Δ + 1 : ℕ) : ℝ) / Real.log (cor44Eta Δ : ℝ)) + 1 ≤
        320001 * (m' : ℝ) * (2 : ℝ) ^ (5 * sqrtLog2 Δ) := by
      have hmul := mul_le_mul_of_nonneg_left hη4_log (Nat.cast_nonneg m')
      have h1le : (1 : ℝ) ≤ (m' : ℝ) * (2 : ℝ) ^ (5 * sqrtLog2 Δ) := by nlinarith
      linarith
    have hKnn : (0 : ℝ) ≤ (extendProgK_ext extCfg : ℝ) := Nat.cast_nonneg _
    have h2 := mul_le_mul_of_nonneg_left h1 hKnn
    linarith
  have hov_le : ((cor44OvConst : ℕ) : ℝ) ≤ (cor44OvConst : ℝ) * (m' : ℝ) * (2 : ℝ) ^ (5 * sqrtLog2 Δ) := by
    have h1 : (1 : ℝ) ≤ (m' : ℝ) * (2 : ℝ) ^ (5 * sqrtLog2 Δ) := by nlinarith
    have hnn : (0 : ℝ) ≤ (cor44OvConst : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hcuf_pow : (cor44CufConstEff cufCfg : ℝ) * (3 + 2 : ℝ) * (m' : ℝ) ≤
      (cor44CufConstEff cufCfg : ℝ) * (3 + 2 : ℝ) * (m' : ℝ) * (2 : ℝ) ^ (5 * sqrtLog2 Δ) := by
    have hnn : (0 : ℝ) ≤ (cor44CufConstEff cufCfg : ℝ) * (3 + 2 : ℝ) * (m' : ℝ) := by positivity
    nlinarith
  dsimp only [cor44RoundMaxCost, cor44RoundConstGen, cor44OvConst] at hcuf_le hext_final hov_le hcuf_pow ⊢
  push_cast at hcuf_le hext_final hov_le hcuf_pow ⊢
  linarith

/-! ### 4. Top-level Corollary 4.4 program (`cor44Prog`) and `Cor44ProgMeets` -/

/-- Complete deterministic WordRAM procedure for **Corollary 4.4** (`cor:extend`, `mainalg.tex:66-76`):
computes `η := cor44Eta(ΔH)`, counts initial uncolored edges `lam`, and repeats `cor44RoundProg`
until `lam = 0`. -/
wram_def cor44Prog (fEta fCountUncol fRound : ℕ)
    (eP, n, m, sP, m', ΔH, cP, vScrP, eScrP, dictH) {
  η := fEta(ΔH)
  lam := fCountUncol(sP, m', cP)
  while 0 < lam {
    lam := fRound(eP, n, m, sP, m', ΔH, η, lam, cP, vScrP, eScrP, dictH)
    lam := lam
  }
  return 0
}

theorem cor44Prog_noRand (fEta fCountUncol fRound : ℕ) :
    (cor44Prog fEta fCountUncol fRound).NoRand := by
  unfold cor44Prog; simp [Stmt.NoRand]

/-- **Corollary 4.4 (`cor:extend`, `mainalg.tex:66-76`) WordRAM program theorem**:
`cor44Prog` meets `Cor44ProgMeets (cor44ProgCfg cufCfg extCfg)` under `rdictOracle w dp isPriv`,
extending any partial `(ΔH + 1)`-edge coloring with `1 ≤ λ` and `ΔH · λ ≤ 3 m'` to a **full**
`(ΔH + 1)`-edge coloring in at most
`C_cor · m' · 2^{12 · ⌊√⌊log₂ ΔH⌋⌋} · ⌊log₂ n⌋` oracle steps. -/
theorem cor44Prog_omeets {cufCfg : ConstructUFansProgCfg} {extCfg : ExtendProgCfg}
    {K : ℕ} {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fEta fCountUncol fRound : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (cor44Prog fEta fCountUncol fRound))
    (isPriv : ℕ → Bool)
    (hEta : OMeets (rdictOracle w dp isPriv) w p fEta
      (((cor44EtaSpec w).withCost fun Δ _ => cor44EtaCost Δ).toOSpec DictState))
    (hCountUncol : OMeets (rdictOracle w dp isPriv) w p fCountUncol
      (((countSubUncolSpec w).withCost fun x _ => countSubUncolCost x.sub.length).toOSpec DictState))
    (hRound : OMeets (rdictOracle w dp isPriv) w p fRound
      ((cor44RoundProgOSpec cufCfg extCfg K dp.colorBound dp.keyBound w).withCost fun x _ =>
        cor44RoundMaxCost cufCfg extCfg x)) :
    Cor44ProgMeets (cor44ProgCfg cufCfg extCfg) K dp.colorBound dp.keyBound
      (rdictOracle w dp isPriv) w p f := by
  unfold Cor44ProgMeets
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hclean hColB hKeyB hcapK hnd hsub hcol hsimp hΔ3 hproper hlam1 hlam3 hwb
  sep_words
  set cfg := cor44ProgCfg cufCfg extCfg
  set H := x.graph
  set ΔH := H.maxDeg
  set m' := x.sub.length
  set lam₀ := (H.uncolored (colOfList x.es.length x.col)).card
  have hH_edges : H.edges.card = m' := subEdgeGraph_edges_card (hloop := x.hloop) hnd hsub
  have hΔ_le_m' : ΔH ≤ m' := by
    have h1 : ΔH ≤ H.edges.card := Finset.sup_le fun v _ =>
      Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hm'_le_m : m' ≤ x.es.length := by
    have h1 : H.edges.card ≤ (Finset.univ : Finset (Fin x.es.length)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simp only [Finset.card_fin] at h1
    omega
  have hn4 : 4 ≤ x.n := by
    have h := H.maxDeg_add_one_le_card hsimp (by omega)
    rw [Fintype.card_fin] at h
    omega
  have hlogn_ge2 : 2 ≤ Nat.log 2 x.n :=
    (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega : 2 ^ 2 ≤ x.n)
  have hpow_ge1 : 1 ≤ 2 ^ (12 * Nat.sqrt (Nat.log 2 ΔH)) := Nat.one_le_pow _ _ (by omega)
  have hlogΔ_le_m' : Nat.log 2 ΔH ≤ m' := le_trans (Nat.log_le_self 2 ΔH) hΔ_le_m'
  have h20Δ : 20 * (ΔH + 1) < 2 ^ w ∧ m' + 2 < 2 ^ w := by
    have hwb' := hwb
    dsimp only [cfg, Cor44ProgCfg.wordBound, cor44ProgCfg] at hwb'
    have h2 : 48000 ≤ max 48000 cufCfg.wordM := le_max_left _ _
    have h3 : 200000 ≤ max 200000 cufCfg.wordConst := le_max_left _ _
    have hm_m := Nat.mul_le_mul h2 hm'_le_m
    omega
  have hm'_lt : m' + 2 < 2 ^ w := h20Δ.2
  have h20Δ' : 20 * (ΔH + 1) < 2 ^ w := h20Δ.1
  have hsP_fit : sP + m' ≤ 2 ^ w := hwords_2 (List.ne_nil_of_length_pos (by omega))
  have hcP_fit : cP + x.es.length ≤ 2 ^ w := by
    have h := hwords_3 (List.ne_nil_of_length_pos (by omega))
    rwa [hcol] at h
  have hv_fit_tot : vScrP + cfg.vertScratchSize x.n ≤ 2 ^ w := by
    have hpos : 0 < cfg.vertScratchSize x.n := by
      simp only [cfg, cor44ProgCfg, Cor44ProgCfg.vertScratchSize]
      exact Nat.mul_pos (Nat.succ_pos _) (by omega)
    have hne : List.replicate (cfg.vertScratchSize x.n) 0 ≠ [] := by
      simp; omega
    have h := hwords_4 hne
    simpa [List.length_replicate] using h
  have he_fit_tot : eScrP + cfg.edgeScratchSize m' ≤ 2 ^ w := by
    have hpos : 0 < cfg.edgeScratchSize m' := by
      simp only [cfg, cor44ProgCfg, Cor44ProgCfg.edgeScratchSize]; omega
    have hne : List.replicate (cfg.edgeScratchSize m') 0 ≠ [] := by
      simp; omega
    have h := hwords_5 hne
    simpa [List.length_replicate] using h
  -- Call 1: `cor44Eta(ΔH)`
  sep_step from ΔH
  -- Call 2: `countSubUncol(sP, m', cP)`
  sep_step from x
  -- Convert `List.replicate` scratch arrays to `Assn.free`
  have hv_free : Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) =
      Assn.free vScrP (cfg.vertScratchSize x.n) := rfl
  have he_free : Assn.list eScrP (List.replicate (cfg.edgeScratchSize m') 0) =
      Assn.free eScrP (cfg.edgeScratchSize m') := rfl
  sep_apply hv_free
  sep_apply he_free
  -- Pure-ℕ round cap `Tmax` and per-round credit `Mround`
  let Tmax : ℕ := Nat.floor (1800 * (100 : ℝ) ^ sqrtLog2 ΔH * Real.log (lam₀ : ℝ)) + 2
  let Mround : ℕ := Nat.floor
    ((cor44RoundConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst : ℝ) *
      (m' : ℝ) * (2 : ℝ) ^ (5 * sqrtLog2 ΔH))
  have hinv0 : Cor44LoopInv H (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst
      (colOfList x.es.length x.col) 0 (colOfList x.es.length x.col) 0 :=
    Cor44LoopInv.init hproper
  have hlam0_H : ΔH * lam₀ ≤ 3 * H.edges.card := by rw [hH_edges]; exact hlam3
  have hagree0 : AgreeOutsideSub x.sub x.col x.col := ⟨rfl, fun _ _ _ => rfl⟩
  sep_while (fun q : ℕ × List ℕ × ℕ × DictState =>
    let t := q.1
    let colCur := q.2.1
    let steps := q.2.2.1
    let dsCur := q.2.2.2
    let lamCur := (H.uncolored (colOfList x.es.length colCur)).card
    ⟨[eP, x.n, x.es.length, sP, m', ΔH, cP, vScrP, eScrP, dictH, cor44Eta ΔH, lamCur],
      dsCur,
      detDictCleanInv dictH K dp.colorBound dp.keyBound dsCur ∧
      AgreeOutsideSub x.sub x.col colCur ∧
      Cor44LoopInv H (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst
        (colOfList x.es.length x.col) t (colOfList x.es.length colCur) steps ∧
      t ≤ Tmax,
      (Tmax - t) * Mround + 20,
      [Assn.list eP (edgeCells (toNatEdges x.es)),
       Assn.list sP x.sub,
       Assn.list cP colCur,
       Assn.free vScrP (cfg.vertScratchSize x.n),
       Assn.free eScrP (cfg.edgeScratchSize m')]⟩)
    (fun q => (H.uncolored (colOfList x.es.length q.2.1)).card)
    from (0, x.col, 0, ds) with ⟨t, colCur, steps, dsCur⟩
  · -- Loop body: one call to `cor44RoundProg`
    let xCur : ExtendToInput := ⟨x.n, x.es, x.hloop, x.sub, colCur⟩
    have hcolCur_len : colCur.length = x.es.length := hinv_1.1.symm.trans hcol
    have hcapK_0 : 16 * m' ≤ K := by simpa [cfg, cor44ProgCfg] using hcapK
    have hpart_cur : H.IsPartialColoring (ΔH + 1) (colOfList x.es.length colCur) := hinv_2.isPartial
    have ht_lt : t + 1 ≤ Tmax := by
      have htr := hinv_2.rounds_le_of_uncol_pos (by omega)
      unfold cor44DecayDenom at htr
      have hnn : 0 ≤ 1800 * (100 : ℝ) ^ sqrtLog2 ΔH * Real.log (lam₀ : ℝ) := by
        have hlog : 0 ≤ Real.log (lam₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hlam1)
        positivity
      have hfl : (t : ℝ) < (Tmax : ℝ) := by
        have hlt := Nat.lt_floor_add_one (1800 * (100 : ℝ) ^ sqrtLog2 ΔH * Real.log (lam₀ : ℝ))
        dsimp only [Tmax, ΔH, lam₀] at hlt ⊢
        push_cast
        linarith
      have htnat : t < Tmax := by exact_mod_cast hfl
      omega
    have hlam_cur3 : ΔH * (H.uncolored (colOfList x.es.length colCur)).card ≤ 3 * m' :=
      le_trans (Nat.mul_le_mul_left ΔH hinv_2.uncol_le) hlam3
    have hcost_le_M : cor44RoundMaxCost cufCfg extCfg xCur + 20 ≤ Mround :=
      Nat.le_floor (cor44RoundMaxCost_add_le (x := xCur) hnd hsub hsimp hΔ3 hlam_cur3)
    sep_step from xCur with _ _ _ hclean' hagree_step hround_ex
    obtain ⟨sRound, hround⟩ := hround_ex
    obtain ⟨hinv', hdec⟩ := hinv_2.step hsimp hlam0_H (by omega) hround
    have hagree' : AgreeOutsideSub x.sub x.col col' := agreeOutsideSub_trans hinv_1 hagree_step
    sep_run
    · set c_big : ℤ := ((Tmax : ℤ) - (t : ℤ)) * (Mround : ℤ) + 20 - 4 -
        (cor44RoundMaxCost cufCfg extCfg xCur : ℤ) - 16
      set c_small : ℤ := ((Tmax : ℤ) - ((t + 1 : ℕ) : ℤ)) * (Mround : ℤ) + 20
      have hcr : 0 ≤ c_big - c_small := by
        have h1 : ((Tmax : ℤ) - (t : ℤ)) * (Mround : ℤ) =
            ((Tmax : ℤ) - ((t + 1 : ℕ) : ℤ)) * (Mround : ℤ) + (Mround : ℤ) := by
          push_cast; ring
        dsimp only [c_big, c_small]; omega
      have hsplit_c : ($ c_big : Assn) = $ c_small * $ (c_big - c_small) := by
        rw [← Assn.credits_add]; congr 1; omega
      have h1 : ($ c_big * [Assn.list eP (edgeCells (toNatEdges xCur.es)), Assn.list sP xCur.sub,
            Assn.list cP col',
            Assn.free vScrP ((cor44ProgCfg cufCfg extCfg).vertScratchSize xCur.n),
            Assn.free eScrP ((cor44ProgCfg cufCfg extCfg).edgeScratchSize xCur.sub.length)].prod : Assn) =
          ($ c_small * [Assn.list eP (edgeCells (toNatEdges x.es)), Assn.list sP x.sub,
            Assn.list cP col', Assn.free vScrP (cfg.vertScratchSize x.n),
            Assn.free eScrP (cfg.edgeScratchSize m')].prod) * $ (c_big - c_small) := by
        rw [hsplit_c]; ac_rfl
      change ($ c_big * [Assn.list eP (edgeCells (toNatEdges xCur.es)), Assn.list sP xCur.sub,
            Assn.list cP col',
            Assn.free vScrP ((cor44ProgCfg cufCfg extCfg).vertScratchSize xCur.n),
            Assn.free eScrP ((cor44ProgCfg cufCfg extCfg).edgeScratchSize xCur.sub.length)].prod : Assn) ≤ _
      rw [h1]
      refine Assn.mul_le_mul_of_le ?_ (Assn.noDebt_credits hcr)
      refine Assn.le_iSup_of (t + 1, col', steps + sRound, ds_1) ?_
      dsimp only
      rw [mul_assoc (⌜_⌝ : Assn)]
      exact Assn.le_pure_mul hdec
        (Assn.le_pure_mul ⟨⟨by rw [hlam]; rfl, rfl⟩, hclean', hagree', hinv', ht_lt⟩ le_rfl)
    · exact hΔ3
    · exact hcond
  · -- Loop exit: `lamCur = 0`, call `Cor44LoopInv.finish`!
    have hlam0_end : (H.uncolored (colOfList x.es.length colCur)).card = 0 := by omega
    have hfull : H.IsFullColoring (ΔH + 1) (colOfList x.es.length colCur) :=
      (hinv_2.finish hsimp hlam0_end).1
    sep_apply hv_free.symm
    sep_apply he_free.symm
    sep_run
  · -- Initial credit check: `Tmax * Mround + cor44EtaCost ΔH + countSubUncolCost m' + 60 ≤ cfg.stepBound x`
    have hTmax_M_le : Tmax * Mround ≤
        2 * cor44DiscreteConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst *
          (m' * 2 ^ (12 * Nat.sqrt (Nat.log 2 ΔH)) * Nat.log 2 x.n) := by
      have hlam_le_m' : lam₀ ≤ m' := hH_edges ▸ H.card_uncolored_le_card_edges _
      have hm_le_sq : m' ≤ x.n * x.n := by
        rw [← hH_edges]; simpa [Fintype.card_fin] using H.card_edges_le_card_sq hsimp
      have hlog_nn : 0 ≤ Real.log (lam₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hlam1)
      have h100 := rpow_hundred_le_two_rpow_seven ΔH
      have h27_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (7 * sqrtLog2 ΔH) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (by norm_num) (sqrtLog2_nonneg ΔH))
      have hT_r : (Tmax : ℝ) ≤ 2 * (1800 * (2 : ℝ) ^ (7 * sqrtLog2 ΔH) * (Real.log (lam₀ : ℝ) + 1)) := by
        have hfl_le : (Nat.floor (1800 * (100 : ℝ) ^ sqrtLog2 ΔH * Real.log (lam₀ : ℝ)) : ℝ) ≤
            1800 * (100 : ℝ) ^ sqrtLog2 ΔH * Real.log (lam₀ : ℝ) :=
          Nat.floor_le (by positivity)
        have hmul := mul_le_mul_of_nonneg_right h100 hlog_nn
        dsimp only [Tmax]; push_cast; linarith
      have hM_r : (Mround : ℝ) ≤
          (cor44RoundConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst : ℝ) *
            (m' : ℝ) * (2 : ℝ) ^ (5 * sqrtLog2 ΔH) :=
        Nat.floor_le (by positivity)
      have hpow : (2 : ℝ) ^ (7 * sqrtLog2 ΔH) * (2 : ℝ) ^ (5 * sqrtLog2 ΔH) =
          (2 : ℝ) ^ (12 * sqrtLog2 ΔH) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      have hTM_r : ((Tmax * Mround : ℕ) : ℝ) ≤
          2 * (cor44StepConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst : ℝ) *
            (m' : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 ΔH) * (Real.log (lam₀ : ℝ) + 1) := by
        rw [Nat.cast_mul]
        have h1 := mul_le_mul hT_r hM_r (Nat.cast_nonneg _) (by positivity)
        have hrew : (2 * (1800 * (2 : ℝ) ^ (7 * sqrtLog2 ΔH) * (Real.log (lam₀ : ℝ) + 1))) *
              ((cor44RoundConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst : ℝ) *
                (m' : ℝ) * (2 : ℝ) ^ (5 * sqrtLog2 ΔH)) =
            2 * (cor44StepConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst : ℝ) *
              (m' : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 ΔH) * (Real.log (lam₀ : ℝ) + 1) := by
          unfold cor44StepConstGen; push_cast
          linear_combination 2 * 1800 *
            (cor44RoundConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst : ℝ) *
            (m' : ℝ) * (Real.log (lam₀ : ℝ) + 1) * hpow
        linarith
      have hlog_le_m : Real.log (lam₀ : ℝ) + 1 ≤ Real.log (m' : ℝ) + 1 := by
        have := Real.log_le_log (by exact_mod_cast (by omega : 0 < lam₀) : (0 : ℝ) < (lam₀ : ℝ))
          (by exact_mod_cast hlam_le_m' : (lam₀ : ℝ) ≤ (m' : ℝ))
        linarith
      have hlog_n : Real.log (m' : ℝ) + 1 ≤ 5 * (Nat.log 2 x.n : ℝ) :=
        (real_log_edges_le_four_mul_natLog2 (by omega) (by omega) hm_le_sq).2
      have hbridge := two_rpow_mul_sqrtLog2_le_two_pow_natSqrt 12 ΔH
      have h12 : ((12 : ℕ) : ℝ) * sqrtLog2 ΔH = 12 * sqrtLog2 ΔH := by norm_num
      rw [h12] at hbridge
      have hfinal_r : ((Tmax * Mround : ℕ) : ℝ) ≤
          ((2 * cor44DiscreteConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst *
            (m' * 2 ^ (12 * Nat.sqrt (Nat.log 2 ΔH)) * Nat.log 2 x.n) : ℕ) : ℝ) := by
        have hstep_m : ((Tmax * Mround : ℕ) : ℝ) ≤
            2 * (cor44TotalConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst : ℝ) *
              (m' : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 ΔH) * (Nat.log 2 x.n : ℝ) := by
          have hfac_nn : 0 ≤ 2 * (cor44StepConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst : ℝ) *
              (m' : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 ΔH) := by positivity
          have h1 := mul_le_mul_of_nonneg_left (le_trans hlog_le_m hlog_n) hfac_nn
          have hrew1 : 2 * (cor44StepConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst : ℝ) *
                (m' : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 ΔH) * (5 * (Nat.log 2 x.n : ℝ)) =
              2 * (cor44TotalConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst : ℝ) *
                (m' : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 ΔH) * (Nat.log 2 x.n : ℝ) := by
            unfold cor44TotalConstGen; push_cast; ring
          linarith
        have hfac2_nn : 0 ≤ 2 * (cor44TotalConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst : ℝ) *
            (m' : ℝ) * (Nat.log 2 x.n : ℝ) := by positivity
        have h2 := mul_le_mul_of_nonneg_left hbridge hfac2_nn
        unfold cor44DiscreteConstGen
        have hrew2 : (2 : ℝ) * (cor44TotalConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst : ℝ) *
              (m' : ℝ) * (Nat.log 2 x.n : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 ΔH) =
            2 * (cor44TotalConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst : ℝ) *
              (m' : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 ΔH) * (Nat.log 2 x.n : ℝ) := by ring
        have hrew3 : (2 : ℝ) * (cor44TotalConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst : ℝ) *
              (m' : ℝ) * (Nat.log 2 x.n : ℝ) * ((2 ^ 12 : ℕ) * (2 ^ (12 * Nat.sqrt (Nat.log 2 ΔH)) : ℕ)) =
            ((2 * (2 ^ 12 * cor44TotalConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst) *
              (m' * 2 ^ (12 * Nat.sqrt (Nat.log 2 ΔH)) * Nat.log 2 x.n) : ℕ) : ℝ) := by
          push_cast; ring
        linarith
      exact_mod_cast hfinal_r
    dsimp only [Cor44ProgCfg.stepBound, cfg, cor44ProgCfg, cor44EtaCost, countSubUncolCost, H, ΔH, m']
      at hlogΔ_le_m' hpow_ge1 hTmax_M_le ⊢
    have hunit : 2 * x.sub.length ≤
        x.sub.length * 2 ^ (12 * Nat.sqrt (Nat.log 2 x.graph.maxDeg)) * Nat.log 2 x.n := by
      calc 2 * x.sub.length = x.sub.length * 1 * 2 := by ring
        _ ≤ x.sub.length * 2 ^ (12 * Nat.sqrt (Nat.log 2 x.graph.maxDeg)) * Nat.log 2 x.n :=
          Nat.mul_le_mul (Nat.mul_le_mul_left x.sub.length hpow_ge1) hlogn_ge2
    push_cast
    have hmul_dist_z :
        (2 * (cor44DiscreteConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst : ℤ) + 200) *
            ((x.sub.length : ℤ) * (2 ^ (12 * Nat.sqrt (Nat.log 2 x.graph.maxDeg)) : ℤ) * (Nat.log 2 x.n : ℤ)) =
        2 * (cor44DiscreteConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst : ℤ) *
            ((x.sub.length : ℤ) * (2 ^ (12 * Nat.sqrt (Nat.log 2 x.graph.maxDeg)) : ℤ) * (Nat.log 2 x.n : ℤ)) +
          200 * ((x.sub.length : ℤ) * (2 ^ (12 * Nat.sqrt (Nat.log 2 x.graph.maxDeg)) : ℤ) * (Nat.log 2 x.n : ℤ)) := by
      ring
    have hTM_z : (Tmax : ℤ) * (Mround : ℤ) ≤
        2 * (cor44DiscreteConstGen (cor44CufConstEff cufCfg) 3 (extendProgK_ext extCfg) cor44OvConst : ℤ) *
          ((x.sub.length : ℤ) * (2 ^ (12 * Nat.sqrt (Nat.log 2 x.graph.maxDeg)) : ℤ) * (Nat.log 2 x.n : ℤ)) := by
      exact_mod_cast hTmax_M_le
    have hunit_z : 2 * (x.sub.length : ℤ) ≤
        (x.sub.length : ℤ) * (2 ^ (12 * Nat.sqrt (Nat.log 2 x.graph.maxDeg)) : ℤ) * (Nat.log 2 x.n : ℤ) := by
      exact_mod_cast hunit
    have hlogΔ_z : (Nat.log 2 x.graph.maxDeg : ℤ) ≤ (x.sub.length : ℤ) := by exact_mod_cast hlogΔ_le_m'
    linarith

/-! ### 5. Bundled deterministic Corollary 4.4 WordRAM module (`cor44Mod`) -/

/-- Procedure names exported by `cor44Mod` (independent of `extCfg`). -/
def cor44ModNames : List String :=
  [ "cor44Prog", "cor44RoundProg", "cor44CufPhase", "cor44ExtPhase", "sec8Setup", "loadUFans3",
    "extendSetup", "extendTeardown", "extendCopyIn", "extendCopyOut", "extendWriteColHdr",
    "extendWriteUHdr", "subColCopyOut", "extractUFans3", "countSubUncol", "cor44Eta" ]

/-- Deterministic WordRAM module providing `cor44Prog` and all its helper procedures (in strict
caller-before-callee order). Expects the linked program to also provide `constructUFansExtend`,
`extendColoring` (meeting `extendProgOSpec w extCfg`), `ds9CoreMods`, and `sec8Mod`. -/
def cor44Mod (extCfg : ExtendProgCfg) : WordRAM.Module String := ⟨[
  ("cor44Prog", fun idx =>
    cor44Prog (idx "cor44Eta") (idx "countSubUncol") (idx "cor44RoundProg")),
  ("cor44RoundProg", fun idx =>
    cor44RoundProg (idx "cor44CufPhase") (idx "cor44ExtPhase")
      (idx "countSubUncol") (idx "ds9ArrZero")),
  ("cor44CufPhase", fun idx =>
    cor44CufPhase (idx "extendSetup") (idx "constructUFansExtend")
      (idx "extractUFans3") (idx "extendTeardown")),
  ("cor44ExtPhase", fun idx =>
    cor44ExtPhase extCfg.poolSlope extCfg.poolConst (idx "sec8Setup") (idx "loadUFans3")
      (idx "extendColoring") (idx "subColCopyOut") (idx "u3Clear") (idx "subColClear")),
  ("sec8Setup", fun idx =>
    sec8Setup (idx "extendCopyIn") (idx "subColWriteHeader") (idx "subColInit")
      (idx "ds9ArrZero") (idx "u3WriteHeader") (idx "u3Init")),
  ("loadUFans3", fun idx => loadUFans3 (idx "u3Insert")),
  ("extendSetup", fun idx =>
    extendSetup (idx "extendCopyIn") (idx "extendWriteColHdr") (idx "extendWriteUHdr")
      (idx "ds9Init") (idx "ds9ArrZero")),
  ("extendTeardown", fun idx =>
    extendTeardown (idx "extendCopyOut") (idx "ds9Clear")),
  ("extendCopyIn", fun _ => extendCopyIn),
  ("extendCopyOut", fun idx => extendCopyOut (idx "colGet")),
  ("extendWriteColHdr", fun idx => extendWriteColHdr (idx "vsetsInit")),
  ("extendWriteUHdr", fun idx => extendWriteUHdr (idx "vsetsInit")),
  ("subColCopyOut", fun _ => subColCopyOut),
  ("extractUFans3", fun _ => extractUFans3),
  ("countSubUncol", fun _ => countSubUncol),
  ("cor44Eta", fun _ => cor44EtaProg)
]⟩

theorem cor44Mod_names (extCfg : ExtendProgCfg) : (cor44Mod extCfg).names = cor44ModNames := rfl

theorem cor44Mod_noRand (extCfg : ExtendProgCfg) : (cor44Mod extCfg).NoRand := by
  unfold cor44Mod
  wram_no_rand

end VizingDet.Prog
