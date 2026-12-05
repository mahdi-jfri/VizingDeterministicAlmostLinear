module

public import VizingDet.Prog.Specs
public import VizingDet.Prog.Main.Cor44ExtHelpers
import Mathlib.Tactic.Linarith

/-!
# Phase 2 of Corollary 4.4 (`Extend-Coloring` on Section 8 with bounded dictionary)

Implements and verifies the Section 8 `Extend-Coloring` phase of Corollary 4.4 under the bounded
shared-dictionary invariant `detDictCleanInv dictH K dp.colorBound dp.keyBound` with **zero `Θ(n)`
and zero `Θ(μ)` memory or work** (see `README.md`, "Space"):

* **`extendProgK_ext`**, **`extPhaseEtaWords`**, **`extPhaseEdgeWords`**: step-constant and
  linear edge-indexed scratch sizing bridging `ExtendProgCfg` (`VizingDet/Prog/Specs.lean`) to
  Corollary 4.4 (using `η² ≤ 400 * m' + 1600` so `etaScr` fits in `O(m')` edge scratch).
* **`sec8Setup`** / **`sec8SetupOSpec`** / **`sec8Setup_omeets`**: builds `subColoringDS` and
  empty `ufan3DS` from `(eP, sP, cP)` in `20 * m' + 18` edge-indexed words (`O(m')` time, zero
  `O(n)` arrays), re-zeroing the temporary local edge arrays.
* **`cor44ExtPhase`** / **`cor44ExtPhaseOSpec`** / **`cor44ExtPhase_omeets`**: one complete
  Section 8 phase (`sec8Setup` → `loadUFans3` → `extendProgOSpec` → `subColCopyOut` → `u3Clear` →
  `subColClear`), restoring `detDictCleanInv` and zeroed scratch (`vScrP` and `eScrP`), and
  returning `col₂` satisfying `∃ s, ExtendDepthPost` on `localSubGraph x hsub`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.DS9 Vizing.ExtendProg VizingDet VizingDet.Sec8

namespace VizingDet.Prog

/-! ### 1. Step constant and scratch layout for `extendProgOSpec` -/

/-- Unified Lemma 4.3 real-log constant dominating both `extendCostBound_le_real` and
`extendDepthPost_to_extendPost` for an `ExtendProgCfg`. -/
def extendProgK_ext (extCfg : ExtendProgCfg) : ℕ :=
  max extCfg.C_empty
    (max (2 * max (2 * extCfg.K₁ + extCfg.C_ov) (2 * extCfg.K₂ + extCfg.C_base))
      (max (4 * extCfg.K₁ + 12) (20 * extCfg.K₂ + extCfg.C_base + 2)))

/-! ### 2. Section 8 scratch layout and `sec8Setup` -/

/-- `SubColCfg` placed at `eScrP` (`3 * m' + 7` words). -/
def cor44SubColCfg (n m' μ eScrP dictH dictK : ℕ) : SubColCfg where
  n := n
  m := m'
  μ := μ
  uArr := eScrP + 7
  vArr := eScrP + 7 + m'
  phiArr := eScrP + 7 + 2 * m'
  dictH := dictH
  dictK := dictK

/-- `UFan3Cfg` placed at `eScrP + 3 * m' + 7` (`13 * m' + 11` words). -/
def cor44UFan3Cfg (n m' μ eScrP dictH dictK : ℕ) : UFan3Cfg :=
  let uH := eScrP + 3 * m' + 7
  { n := n
    m := m'
    μ := μ
    recBase := uH + 9
    freeIdBase := uH + 9 + 9 * m'
    edgeOwnerBase := uH + 9 + 10 * m'
    activeFansBase := uH + 9 + 11 * m'
    dictH := dictH
    dictK := dictK }

/-- Total edge-indexed scratch words used by `SubColoringDS` (`3 * m' + 7`) and `UFan3DS`
(`13 * m' + 11`). -/
def sec8StructWords (m' : ℕ) : ℕ := 16 * m' + 18

/-- Total edge-indexed scratch words used by `sec8Setup` (`sec8StructWords m' + 4 * m'`). -/
def sec8SetupWords (m' : ℕ) : ℕ := 20 * m' + 18

/-- Linear-in-`m'` upper bound on `extCfg.etaSize η` whenever `η ^ 2 ≤ 400 * m' + 1600`. -/
def extPhaseEtaWords (extCfg : ExtendProgCfg) (m' : ℕ) : ℕ :=
  400 * extCfg.etaSlope * m' + (1600 * extCfg.etaSlope + extCfg.etaConst)

/-- Total edge-indexed scratch words used by `cor44ExtPhase`: Section 8 structures (`sec8Setup`),
`Extend-Coloring`'s linear pool (`extCfg.poolSize m'`), and `etaScr` (`extPhaseEtaWords`). -/
def extPhaseEdgeWords (extCfg : ExtendProgCfg) (m' : ℕ) : ℕ :=
  sec8SetupWords m' + extCfg.poolSize m' + extPhaseEtaWords extCfg m'

theorem free_split_subCol (n m' μ eScrP dictH dictK : ℕ) :
    let cCfg := cor44SubColCfg n m' μ eScrP dictH dictK
    Assn.free eScrP (3 * m' + 7) =
      Assn.free eScrP 7 *
      Assn.free cCfg.uArr m' *
      Assn.free cCfg.vArr m' *
      Assn.free cCfg.phiArr m' := by
  intro cCfg
  dsimp only [cCfg, cor44SubColCfg]
  have h1 : 3 * m' + 7 = 7 + (m' + (m' + m')) := by omega
  rw [h1, Assn.free_add', Assn.free_add', Assn.free_add']
  simp only [mul_assoc]
  rw [show eScrP + 7 + m' + m' = eScrP + 7 + 2 * m' by omega]

theorem free_split_ufan3 (n m' μ eScrP dictH dictK : ℕ) :
    let uH := eScrP + 3 * m' + 7
    let uCfg := cor44UFan3Cfg n m' μ eScrP dictH dictK
    Assn.free uH (13 * m' + 11) =
      Assn.free uH 9 *
      Assn.free uCfg.recBase (9 * m') *
      Assn.free uCfg.freeIdBase m' *
      Assn.free uCfg.edgeOwnerBase m' *
      Assn.free uCfg.activeFansBase (2 * m' + 2) := by
  intro uH uCfg
  dsimp only [uCfg, cor44UFan3Cfg]
  have h1 : 13 * m' + 11 = 9 + (9 * m' + (m' + (m' + (2 * m' + 2)))) := by omega
  rw [h1, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
  simp only [mul_assoc]
  rw [show uH + 9 + 9 * m' + m' = uH + 9 + 10 * m' by omega,
      show uH + 9 + 10 * m' + m' = uH + 9 + 11 * m' by omega]

theorem free_split_sec8Setup (eScrP m' : ℕ) :
    let uH := eScrP + 3 * m' + 7
    let locU := uH + 13 * m' + 11
    Assn.free eScrP (sec8SetupWords m') =
      Assn.free eScrP (3 * m' + 7) *
      Assn.free uH (13 * m' + 11) *
      Assn.free locU m' *
      Assn.free (locU + m') m' *
      Assn.free (locU + 2 * m') m' *
      Assn.free (locU + 3 * m') m' := by
  intro uH locU
  dsimp only [sec8SetupWords, uH, locU]
  have h1 : 20 * m' + 18 = (3 * m' + 7) + ((13 * m' + 11) + (m' + (m' + (m' + m')))) := by omega
  rw [h1]
  repeat rw [Assn.free_add']
  simp only [mul_assoc]
  rw [show eScrP + (3 * m' + 7) = eScrP + 3 * m' + 7 by omega,
      show eScrP + 3 * m' + 7 + (13 * m' + 11) = eScrP + 3 * m' + 7 + 13 * m' + 11 by omega,
      show eScrP + 3 * m' + 7 + 13 * m' + 11 + m' + m' =
        eScrP + 3 * m' + 7 + 13 * m' + 11 + 2 * m' by omega,
      show eScrP + 3 * m' + 7 + 13 * m' + 11 + 2 * m' + m' =
        eScrP + 3 * m' + 7 + 13 * m' + 11 + 3 * m' by omega]

/-- Build Section 8's `SubColoringDS` and empty `UFan3DS` from `(eP, sP, cP)` using the shared
open dictionary `dictH` in `O(m')` oracle steps and `20 * m' + 18` edge-indexed words, re-zeroing
the temporary local arrays before returning. -/
wram_def sec8Setup (fCopyIn fColHdr fColInit fArrZero fU3Hdr fU3Init : ℕ)
    (eP, n, sP, m', μ, cP, eScrP, dictH) {
  cH := eScrP
  uArr := cH + 7
  vArr := uArr + m'
  phiArr := vArr + m'
  uH := phiArr + m'
  recBase := uH + 9
  freeBase := recBase + 9 * m'
  ownBase := freeBase + m'
  actBase := ownBase + m'
  locU := uH + 13 * m' + 11
  locV := locU + m'
  locSub := locV + m'
  locCol := locSub + m'
  d1 := fCopyIn(eP, sP, m', cP, locU, locV, locSub, locCol)
  d2 := fColHdr(cH, n, m', μ, uArr, vArr, phiArr, dictH)
  d3 := fColInit(cH, locU, locV, locCol)
  d4 := fArrZero(locU, 4 * m')
  d5 := fU3Hdr(uH, recBase, freeBase, ownBase, actBase, m', μ, dictH)
  d6 := fU3Init(uH)
  return 0
}

theorem sec8Setup_noRand (fCopyIn fColHdr fColInit fArrZero fU3Hdr fU3Init : ℕ) :
    (sec8Setup fCopyIn fColHdr fColInit fArrZero fU3Hdr fU3Init).NoRand := by
  unfold sec8Setup; simp [Stmt.NoRand]

/-- Specification of `sec8Setup` under `detDictCleanInv dictH K colorBound keyBound`. -/
def sec8SetupOSpec (K : ℕ) (colorBound keyBound : Option ℕ) (w : ℕ) :
    OSpec DictState ((Σ x : ExtendToInput, PLift (∀ e ∈ x.sub, e < x.es.length)) × ℕ) where
  pre := fun (⟨x, ⟨_hsub⟩⟩, μ) args ds =>
    let H := x.graph
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, sP, x.sub.length, μ, cP, eScrP, dictH] ∧
        detDictCleanInv dictH K colorBound keyBound ds ∧
        ColorBoundGe colorBound μ ∧
        KeyBoundGe keyBound (4 * x.n) ∧
        16 * x.sub.length ≤ K ∧
        x.sub.Nodup ∧
        x.col.length = x.es.length ∧
        1 ≤ x.sub.length ∧
        1 ≤ μ ∧
        μ ≤ 2 * x.sub.length ∧
        H.IsPartialColoring μ (colOfList x.es.length x.col) ∧
        4 * x.n + 2 < 2 ^ w ∧
        20 * x.sub.length + 32 < 2 ^ w ∧
        2 * x.es.length + 1 < 2 ^ w ∧
        eScrP + sec8SetupWords x.sub.length ≤ 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.free eScrP (sec8SetupWords x.sub.length)
  post := fun (⟨x, ⟨hsub⟩⟩, μ) args _ v ds' =>
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      let m' := x.sub.length
      let cCfg := cor44SubColCfg x.n m' μ eScrP dictH K
      let uCfg := cor44UFan3Cfg x.n m' μ eScrP dictH K
      let uH := eScrP + 3 * m' + 7
      let locU := uH + 13 * m' + 11
      let G := localSubGraph x hsub
      let χ := localCol x hsub x.col
      ⌜args = [eP, x.n, sP, m', μ, cP, eScrP, dictH] ∧
        v = 0 ∧
        (∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds' k = none) ∧
        ds' keyDictColors = colorBound ∧
        ds' keyDictKeys = keyBound⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      subColoringDS w eScrP cCfg G χ ds' *
      ufan3DS w uH uCfg G ∅ (fun _ => none) ds' *
      Assn.free locU (4 * m')

theorem sec8Setup_omeets {K : ℕ} {colorBound keyBound : Option ℕ}
    {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyIn fColHdr fColInit fArrZero fU3Hdr fU3Init : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (sec8Setup fCopyIn fColHdr fColInit fArrZero fU3Hdr fU3Init))
    (isPriv : ℕ → Bool)
    (hCopyIn : OMeets (rdictOracle w dp isPriv) w p fCopyIn
      (((extendCopyInSpec w).withCost fun x _ => 80 * x.sub.length + 30).toOSpec DictState))
    (hColHdr : OMeets (rdictOracle w dp isPriv) w p fColHdr
      ((subColWriteHeaderSpec.withCost fun _ _ => 65).toOSpec DictState))
    (hColInit : OMeets (rdictOracle w dp isPriv) w p fColInit
      ((subColInitSpec w).withCost fun x _ => 130 * x.1.m + 65))
    (hArrZero : OMeets (rdictOracle w dp isPriv) w p fArrZero
      ((arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14).toOSpec DictState))
    (hU3Hdr : OMeets (rdictOracle w dp isPriv) w p fU3Hdr
      ((u3WriteHeaderSpec.withCost fun _ _ => 80).toOSpec DictState))
    (hU3Init : OMeets (rdictOracle w dp isPriv) w p fU3Init
      (((u3InitSpec w).withCost fun _ _ => 45).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((sec8SetupOSpec K colorBound keyBound w).withCost fun x _ =>
        450 * x.1.1.sub.length + 600) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨⟨x, ⟨hsub⟩⟩, μ⟩ with
    hclean hColB hKeyB hcapK hnd hcol hm'1 hμ1 hμ2m hproper h4n h20m h2m heScr_fit
  sep_words
  set m' := x.sub.length
  set cCfg := cor44SubColCfg x.n m' μ eScrP dictH K
  set uCfg := cor44UFan3Cfg x.n m' μ eScrP dictH K
  set G := localSubGraph x hsub
  set χ := localCol x hsub x.col
  have heScr_exp : eScrP + 20 * m' + 18 ≤ 2 ^ w := by unfold sec8SetupWords at heScr_fit; omega
  have hG_edges : G.edges = Finset.range m' := rfl
  have hG_proper : G.IsPartialColoring μ χ := localSubGraph_isPartialColoring hnd hsub hproper
  have hG_ends_lt : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < x.n := by
    intro e he v hv
    have hlt : e < m' := Finset.mem_range.mp he
    rw [localSubGraph_ends hlt, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> exact Fin.isLt _
  have hends_ok : ∀ e < m',
      (locUList x).getD e 0 < x.n ∧ (locVList x).getD e 0 < x.n ∧
      G.ends e = s((locUList x).getD e 0, (locVList x).getD e 0) ∧
      (locColList x).getD e 0 = (χ e).getD 0 := fun e he => by
    refine ⟨?_, ?_, ?_, locColList_getD he⟩
    · rw [locUList_getD (hsub := hsub) he]; exact Fin.isLt _
    · rw [locVList_getD (hsub := hsub) he]; exact Fin.isLt _
    · rw [localSubGraph_ends he, locUList_getD (hsub := hsub) he, locVList_getD (hsub := hsub) he]
  have hcW : SubColWordOk w cCfg := {
    key_lt := by change 4 * x.n + 1 < 2 ^ w; omega,
    m_lt := by change m' + 1 < 2 ^ w; omega,
    μ_lt := by change μ + 1 < 2 ^ w; omega,
    dictH_lt := by change dictH < 2 ^ w; omega,
    uArr_bound := by change eScrP + 7 + m' ≤ 2 ^ w; omega,
    vArr_bound := by change eScrP + 7 + m' + m' ≤ 2 ^ w; omega,
    phiArr_bound := by change eScrP + 7 + 2 * m' + m' ≤ 2 ^ w; omega }
  have huW : UFan3WordOk w uCfg := {
    key_lt := by change 4 * x.n + 1 < 2 ^ w; omega,
    rec_lt := by change 9 * m' + 9 < 2 ^ w; omega,
    μ_lt := by change μ + 1 < 2 ^ w; omega,
    dictH_lt := by change dictH < 2 ^ w; omega,
    rec_bound := by change (eScrP + 3 * m' + 7 + 9) + 9 * m' ≤ 2 ^ w; omega,
    free_bound := by change (eScrP + 3 * m' + 7 + 9 + 9 * m') + m' ≤ 2 ^ w; omega,
    owner_bound := by change (eScrP + 3 * m' + 7 + 9 + 10 * m') + m' ≤ 2 ^ w; omega,
    active_bound := by change (eScrP + 3 * m' + 7 + 9 + 11 * m') + (2 * m' + 2) ≤ 2 ^ w; omega }
  have hready_col : subColReadyState cCfg.dictH cCfg.dictK ds :=
    ⟨hclean.1, hclean.2.1, fun k hk => hclean.2.2.1 k (by omega)⟩
  have hfit_c : SubDictColorsFit cCfg.μ ds := fun κ hκ =>
    hColB κ (hclean.colors_eq.symm.trans hκ)
  have hfit_k : SubDictKeysFit cCfg.n ds := fun B hB =>
    hKeyB B (hclean.keys_eq.symm.trans hB)
  sep_apply free_split_sec8Setup eScrP m'
  sep_apply free_split_subCol x.n m' μ eScrP dictH K
  sep_apply free_split_ufan3 x.n m' μ eScrP dictH K
  -- Address arithmetic
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  subst hvArr
  rw [show eScrP + 7 + m' + m' + m' = eScrP + 3 * m' + 7 by omega] at huH; subst huH
  subst hfreeBase
  rw [show eScrP + 3 * m' + 7 + 9 + 9 * m' + m' + m' =
    eScrP + 3 * m' + 7 + 9 + 11 * m' by omega] at hactBase; subst hactBase
  subst hlocU
  rw [show eScrP + 3 * m' + 7 + 13 * m' + 11 + m' + m' =
    eScrP + 3 * m' + 7 + 13 * m' + 11 + 2 * m' by omega] at hlocSub; subst hlocSub
  have hphi_eq : eScrP + 7 + m' + m' = cCfg.phiArr := by change _ = eScrP + 7 + 2 * m'; omega
  have hown_eq : eScrP + 3 * m' + 7 + 9 + 9 * m' + m' = uCfg.edgeOwnerBase := by
    change _ = eScrP + 3 * m' + 7 + 9 + 10 * m'; omega
  have hlocCol_eq : eScrP + 3 * m' + 7 + 13 * m' + 11 + 2 * m' + m' =
      eScrP + 3 * m' + 7 + 13 * m' + 11 + 3 * m' := by omega
  -- Call 1: `extendCopyIn`
  sep_step from x
  -- Call 2: `subColWriteHeader`
  sep_step from cCfg
  -- Call 3: `subColInit`
  have huL_len : (locUList x).length = cCfg.m := locUList_length x
  have hvL_len : (locVList x).length = cCfg.m := locVList_length x
  have hcL_len : (locColList x).length = cCfg.m := locColList_length x
  have hcapK_c : 16 * cCfg.m ≤ cCfg.dictK := hcapK
  sep_step from (cCfg, G, χ, locUList x, locVList x, locColList x) with hpresPhi
  -- Call 4: `arrZero` on the 4 temporary local arrays
  sep_apply list_merge_four (eScrP + 3 * m' + 7 + 13 * m' + 11)
    (locUList x) (locVList x) (List.range m') (locColList x)
    (locUList_length x) (locVList_length x) List.length_range
  have h4len : (locUList x ++ locVList x ++ List.range m' ++ locColList x).length = 4 * m' := by
    simp [locUList_length, locVList_length, locColList_length]; omega
  sep_step from (locUList x ++ locVList x ++ List.range m' ++ locColList x)
  rw [h4len]
  -- Call 5: `u3WriteHeader`
  sep_step from uCfg
  -- Call 6: `u3Init`
  have hready_u3 : ufan3ReadyState uCfg.dictH uCfg.dictK ds_1 :=
    ⟨hpresPhi.eq_dictHandle.trans hclean.1,
     hpresPhi.eq_dictCap.trans hclean.2.1,
     fun k hk => (hpresPhi k (by omega)).trans (hclean.2.2.1 k (by omega))⟩
  have hfit_uc : SubDictColorsFit uCfg.μ ds_1 := fun κ hκ =>
    hfit_c κ (hpresPhi.eq_dictColors.symm.trans hκ)
  have hfit_uk : SubDictKeysFit uCfg.n ds_1 := fun B hB =>
    hfit_k B (hpresPhi.eq_dictKeys.symm.trans hB)
  have hG_edges_u : G.edges = Finset.range uCfg.m := rfl
  have hG_ends_u : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < uCfg.n := hG_ends_lt
  have hcapK_u : 16 * uCfg.m ≤ uCfg.dictK := hcapK
  sep_step from (uCfg, G, ds_1) with _
  have htag2' : ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds_1 k = none := fun k hk =>
    (hpresPhi k (by omega)).trans (hclean.2.2.1 k (by omega))
  have hcol'_eq : ds_1 keyDictColors = colorBound := hpresPhi.eq_dictColors.trans hclean.colors_eq
  have hkey'_eq : ds_1 keyDictKeys = keyBound := hpresPhi.eq_dictKeys.trans hclean.keys_eq
  sep_step

/-! ### 3. Complete Section 8 `Extend-Coloring` phase (`cor44ExtPhase`) -/

/-- Complete Section 8 phase of one Corollary 4.4 round: builds `SubColoringDS` + empty `UFan3DS`,
loads `cnt` u-fans from `outBuf`, calls `Extend-Coloring` (`extendProgOSpec`) with counter
`2 * (ΔH + 1) + 1`, linear pool `pool`, vertex scratch `vScrP`, and `η²` scratch `etaScr`, writes
the updated coloring back to `cP`, and clears both Section 8 structures (restoring
`detDictCleanInv` and zeroed scratch). -/
wram_def cor44ExtPhase (extPoolSlope extPoolConst : ℕ)
    (fSec8Setup fLoad fExt fCopyOut fU3Clear fColClear : ℕ)
    (eP, n, sP, m', ΔH, η, cP, vScrP, eScrP, outBuf, cnt, dictH) {
  μ := ΔH + 1
  cH := eScrP
  uH := eScrP + 3 * m' + 7
  pool := eScrP + 20 * m' + 18
  etaScr := pool + extPoolSlope * m' + extPoolConst
  ctr := 2 * μ + 1
  d1 := fSec8Setup(eP, n, sP, m', μ, cP, eScrP, dictH)
  d2 := fLoad(cH, uH, outBuf, cnt)
  d3 := fExt(ctr, cH, uH, η, pool, vScrP, etaScr)
  d4 := fCopyOut(cH, sP, m', cP)
  d5 := fU3Clear(uH)
  d6 := fColClear(cH)
  return 0
}

theorem cor44ExtPhase_noRand (extPoolSlope extPoolConst : ℕ)
    (fSec8Setup fLoad fExt fCopyOut fU3Clear fColClear : ℕ) :
    (cor44ExtPhase extPoolSlope extPoolConst fSec8Setup fLoad fExt fCopyOut fU3Clear fColClear).NoRand := by
  unfold cor44ExtPhase; simp [Stmt.NoRand]

/-- Step bound of `cor44ExtPhase`: `extendCostBound` plus `O(m')` Section 8 setup/load/teardown. -/
noncomputable def cor44ExtPhaseCost (extCfg : ExtendProgCfg) (m' ΔH η : ℕ)
    (isEmpty : Bool) : ℕ :=
  extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂ m' (ΔH + 1) η
    isEmpty + 2800 * m' + 1500

/-- Specification of `cor44ExtPhase` under `detDictCleanInv dictH K colorBound keyBound`. -/
def cor44ExtPhaseOSpec (extCfg : ExtendProgCfg) (K : ℕ)
    (colorBound keyBound : Option ℕ) (w : ℕ) :
    OSpec DictState ((Σ x : ExtendToInput, PLift (∀ e ∈ x.sub, e < x.es.length)) ×
      List (UFan3 ℕ ℕ) × ℕ) where
  pre := fun (⟨x, ⟨hsub⟩⟩, fans, η) args ds =>
    let H := x.graph
    let ΔH := H.maxDeg
    let G := localSubGraph x hsub
    let χ := localCol x hsub x.col
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (outBuf : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, sP, x.sub.length, ΔH, η, cP, vScrP, eScrP, outBuf, fans.length, dictH] ∧
        detDictCleanInv dictH K colorBound keyBound ds ∧
        ColorBoundGe colorBound (ΔH + 1) ∧
        KeyBoundGe keyBound (4 * x.n) ∧
        16 * x.sub.length ≤ K ∧
        x.sub.Nodup ∧
        x.col.length = x.es.length ∧
        1 ≤ x.sub.length ∧
        ΔH ≤ x.sub.length ∧
        10 ≤ η ∧
        η ^ 2 ≤ 400 * x.sub.length + 1600 ∧
        H.IsPartialColoring (ΔH + 1) (colOfList x.es.length x.col) ∧
        fans.length ≤ x.sub.length ∧
        IsSeparableUFans G (ΔH + 1) χ fans.toFinset ∧
        4 * x.n + 2 < 2 ^ w ∧
        100 * x.sub.length + 100 < 2 ^ w ∧
        (10 * η + 1) ^ 2 + 100 < 2 ^ w ∧
        2 * x.es.length + 1 < 2 ^ w ∧
        vScrP + extCfg.vSize x.n < 2 ^ w ∧
        eScrP + extPhaseEdgeWords extCfg x.sub.length < 2 ^ w ∧
        outBuf + 8 * x.sub.length ≤ 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.free vScrP (extCfg.vSize x.n) *
      Assn.free eScrP (extPhaseEdgeWords extCfg x.sub.length) *
      Assn.list outBuf (ufan3Buf x.sub.length fans)
  post := fun (⟨x, ⟨hsub⟩⟩, fans, η) args _ v ds' =>
    let H := x.graph
    let ΔH := H.maxDeg
    let G := localSubGraph x hsub
    let χ := localCol x hsub x.col
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (outBuf : ℕ) (dictH : ℕ) (col₂ : List ℕ),
      ⌜args = [eP, x.n, sP, x.sub.length, ΔH, η, cP, vScrP, eScrP, outBuf, fans.length, dictH] ∧
        v = 0 ∧
        detDictCleanInv dictH K colorBound keyBound ds' ∧
        AgreeOutsideSub x.sub x.col col₂ ∧
        ∃ s, ExtendDepthPost G (ΔH + 1) χ fans.toFinset η
          ⟨localCol x hsub col₂, s⟩ extCfg.K₁ extCfg.K₂⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP col₂ *
      Assn.free vScrP (extCfg.vSize x.n) *
      Assn.free eScrP (extPhaseEdgeWords extCfg x.sub.length) *
      Assn.list outBuf (ufan3Buf x.sub.length fans)

private theorem two_pow_extendDepth_le_two_mul_add_one {μ η : ℕ} (hη : 10 ≤ η) :
    2 ^ extendDepth μ η ≤ 2 * μ + 1 := by
  rcases eq_or_ne μ 0 with rfl | hμ0
  · rw [extendDepth_eq_zero_of_le (by omega) (by omega)]; simp
  · have hd_le : extendDepth μ η ≤ Nat.log η μ := extendDepth_le_natLog (by omega)
    have hlog_le : Nat.log η μ ≤ Nat.log 2 μ := Nat.log_anti_left (by omega) (by omega)
    have hpow : 2 ^ extendDepth μ η ≤ 2 ^ Nat.log 2 μ :=
      Nat.pow_le_pow_right (by norm_num) (le_trans hd_le hlog_le)
    have hμ_ge : 2 ^ Nat.log 2 μ ≤ μ := Nat.pow_log_le_self 2 hμ0
    omega

private theorem extendDepthPost_congr_coloring {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {χ χ₁ χ₂ : ℕ → Option ℕ} {U : Finset (UFan3 ℕ ℕ)} {η steps K₁ K₂ : ℕ}
    (heq : ∀ e ∈ G.edges, χ₂ e = χ₁ e)
    (h : ExtendDepthPost G μ χ U η ⟨χ₁, steps⟩ K₁ K₂) :
    ExtendDepthPost G μ χ U η ⟨χ₂, steps⟩ K₁ K₂ := by
  obtain ⟨⟨S, hSuncol, hSext, hScard⟩, h1, h2, h3⟩ := h
  refine ⟨⟨S, hSuncol, ?_, hScard⟩, h1, h2, h3⟩
  refine ⟨?_, fun e he => ?_, fun e he => ?_⟩
  · refine ⟨fun e he c hc => ?_, fun e₁ he₁ e₂ he₂ hne hsh c hc₁ hc₂ => ?_⟩
    · dsimp only at hc; rw [heq e he] at hc; exact hSext.1.1 e he c hc
    · dsimp only at hc₁ hc₂; rw [heq e₁ he₁] at hc₁; rw [heq e₂ he₂] at hc₂
      exact hSext.1.2 e₁ he₁ e₂ he₂ hne hsh c hc₁ hc₂
  · dsimp only
    rw [heq e (EdgeGraph.mem_uncolored.mp (hSuncol he)).1]
    exact hSext.2.1 e he
  · intro hne
    dsimp only
    rw [heq e he]
    exact hSext.2.2 e he hne

theorem cor44ExtPhase_omeets {extCfg : ExtendProgCfg} {K : ℕ}
    {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fSec8Setup fLoad fExt fCopyOut fU3Clear fColClear : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (cor44ExtPhase extCfg.poolSlope extCfg.poolConst
      fSec8Setup fLoad fExt fCopyOut fU3Clear fColClear))
    (isPriv : ℕ → Bool)
    (hSec8Setup : OMeets (rdictOracle w dp isPriv) w p fSec8Setup
      ((sec8SetupOSpec K dp.colorBound dp.keyBound w).withCost fun x _ =>
        450 * x.1.1.sub.length + 600))
    (hLoad : OMeets (rdictOracle w dp isPriv) w p fLoad
      ((loadUFans3OSpec w).withCost fun x _ => loadUFans3Cost x.2.2.2.2.length))
    (hExt : OMeets (rdictOracle w dp isPriv) w p fExt (extendProgOSpec w extCfg))
    (hCopyOut : OMeets (rdictOracle w dp isPriv) w p fCopyOut
      (((subColCopyOutSpec w).withCost fun x _ => subColCopyOutCost x.1.m).toOSpec DictState))
    (hU3Clear : OMeets (rdictOracle w dp isPriv) w p fU3Clear
      ((u3ClearSpec w).withCost fun x _ => 480 * x.1.m + 450))
    (hColClear : OMeets (rdictOracle w dp isPriv) w p fColClear
      ((subColClearSpec w).withCost fun x _ => 150 * x.1.m + 260)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((cor44ExtPhaseOSpec extCfg K dp.colorBound dp.keyBound w).withCost fun x _ =>
        cor44ExtPhaseCost extCfg x.1.1.sub.length x.1.1.graph.maxDeg x.2.2
          (decide (x.2.1.toFinset = ∅))) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨⟨x, ⟨hsub⟩⟩, fans, η⟩ with
    hclean hColB hKeyB hcapK hnd hcol hm'1 hΔ_le_m' hη10 hη_sq hproper hfans_le hsep h4n h100m
    hη_w h2m hvScr_fit heScr_fit hout_fit
  sep_words
  set H := x.graph
  set ΔH := H.maxDeg
  set m' := x.sub.length
  set G := localSubGraph x hsub
  set χ := localCol x hsub x.col
  set cCfg := cor44SubColCfg x.n m' (ΔH + 1) eScrP dictH K
  set uCfg := cor44UFan3Cfg x.n m' (ΔH + 1) eScrP dictH K
  have heta_sz_le : extCfg.etaSize η ≤ extPhaseEtaWords extCfg m' := by
    unfold ExtendProgCfg.etaSize extPhaseEtaWords
    have hmul := Nat.mul_le_mul_left extCfg.etaSlope hη_sq
    nlinarith
  have hsplit_ext :
      Assn.free eScrP (extPhaseEdgeWords extCfg m') =
      Assn.free eScrP (sec8SetupWords m') *
      Assn.free (eScrP + sec8SetupWords m') (extCfg.poolSize m') *
      Assn.free (eScrP + sec8SetupWords m' + extCfg.poolSize m') (extCfg.etaSize η) *
      Assn.free (eScrP + sec8SetupWords m' + extCfg.poolSize m' + extCfg.etaSize η)
        (extPhaseEtaWords extCfg m' - extCfg.etaSize η) := by
    have hlen_eta : extPhaseEtaWords extCfg m' =
        extCfg.etaSize η + (extPhaseEtaWords extCfg m' - extCfg.etaSize η) := by omega
    unfold extPhaseEdgeWords
    rw [Assn.free_add', Assn.free_add']
    conv_lhs => rw [hlen_eta]
    rw [Assn.free_add']
    simp only [mul_assoc, ← Nat.add_assoc]
  have h20m : 20 * m' + 32 < 2 ^ w := by omega
  have hfit_setup : eScrP + sec8SetupWords m' < 2 ^ w := by
    unfold extPhaseEdgeWords at heScr_fit; omega
  have hfit_setup_exp : eScrP + 20 * m' + 18 < 2 ^ w := by
    unfold sec8SetupWords at hfit_setup; omega
  have hfit_setup_le : eScrP + sec8SetupWords m' ≤ 2 ^ w := le_of_lt hfit_setup
  have hfit_pool : (eScrP + sec8SetupWords m') + extCfg.poolSize m' < 2 ^ w := by
    unfold extPhaseEdgeWords at heScr_fit; omega
  have hpoolSlope_mul_lt : extCfg.poolSlope * m' < 2 ^ w := by
    unfold ExtendProgCfg.poolSize at hfit_pool; omega
  have hpoolSlope_lt : extCfg.poolSlope < 2 ^ w := by
    have : extCfg.poolSlope ≤ extCfg.poolSlope * m' := Nat.le_mul_of_pos_right _ hm'1
    omega
  have hpoolConst_lt : extCfg.poolConst < 2 ^ w := by
    unfold ExtendProgCfg.poolSize at hfit_pool; omega
  have hpool_add_mul_lt : (eScrP + sec8SetupWords m') + extCfg.poolSlope * m' < 2 ^ w := by
    unfold ExtendProgCfg.poolSize at hfit_pool; omega
  have hpool_add_all_lt :
      eScrP + sec8SetupWords m' + extCfg.poolSlope * m' + extCfg.poolConst < 2 ^ w := by
    unfold ExtendProgCfg.poolSize at hfit_pool; omega
  have hfit_etaScr :
      (eScrP + sec8SetupWords m' + extCfg.poolSize m') + extCfg.etaSize η < 2 ^ w := by
    unfold extPhaseEdgeWords at heScr_fit; omega
  have hctr_le : 2 ^ extendDepth (ΔH + 1) η ≤ 2 * (ΔH + 1) + 1 :=
    two_pow_extendDepth_le_two_mul_add_one hη10
  sep_apply hsplit_ext
  -- Address arithmetic
  sep_step
  sep_step
  sep_step; subst huH
  sep_step
  rw [show eScrP + 20 * m' + 18 = eScrP + sec8SetupWords m' by unfold sec8SetupWords; omega] at hpool
  subst hpool
  sep_step
  rw [show eScrP + sec8SetupWords m' + extCfg.poolSlope * m' + extCfg.poolConst =
      eScrP + sec8SetupWords m' + extCfg.poolSize m' by
    unfold ExtendProgCfg.poolSize; omega] at hetaScr
  subst hetaScr
  sep_step; subst hctr
  -- Call 1: `sec8Setup`
  sep_step from (⟨x, ⟨hsub⟩⟩, ΔH + 1) with htag2_1 hcol1 hkey1
  -- Call 2: `loadUFans3`
  have hsep_base : IsSeparable G cCfg.μ χ fans.toFinset := hsep.toIsSeparable
  have hfans_c : fans.length ≤ cCfg.m := hfans_le
  have h8m_c : 8 * cCfg.m + 16 < 2 ^ w := by change 8 * m' + 16 < 2 ^ w; omega
  have hout_c_le : outBuf + 8 * cCfg.m ≤ 2 ^ w := hout_fit
  have hout_c : Assn.list outBuf (ufan3Buf m' fans) = Assn.list outBuf (ufan3Buf cCfg.m fans) := rfl
  sep_apply hout_c
  sep_step from (cCfg, uCfg, G, χ, fans) with hpresPsi2
  -- Call 3: `extendProgOSpec`
  have htag2_2 : DictTag2Empty ds_2 :=
    DictTag2Empty.of_preservesNonPsi hpresPsi2 htag2_1
  have hcfgMatch : CfgMatch cCfg uCfg := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hctr_c : 2 ^ extendDepth cCfg.μ η ≤ 2 * (ΔH + 1) + 1 := hctr_le
  have hextWordOk : ExtendWordOk w extCfg cCfg.n cCfg.m η (2 * (ΔH + 1) + 1)
      (eScrP + sec8SetupWords m') vScrP (eScrP + sec8SetupWords m' + extCfg.poolSize m') :=
    { ctr_lt := by omega
      m_bound := h100m
      eta_bound := hη_w
      pool_bound := hfit_pool
      vScr_bound := hvScr_fit
      etaScr_bound := hfit_etaScr }
  let extIn : ExtendProgInput :=
    { cCfg := cCfg, uCfg := uCfg, G := G, χ := χ, U := fans.toFinset, idMap := idMap', η := η }
  have hpool_c : Assn.free (eScrP + sec8SetupWords m') (extCfg.poolSize m') =
      Assn.free (eScrP + sec8SetupWords m') (extCfg.poolSize extIn.cCfg.m) := rfl
  have hv_c : Assn.free vScrP (extCfg.vSize x.n) =
      Assn.free vScrP (extCfg.vSize extIn.cCfg.n) := rfl
  sep_apply hpool_c
  sep_apply hv_c
  sep_step from extIn with htag2_3 hpresMeta3 hext_post_ex
  sep_apply hpool_c.symm
  sep_apply hv_c.symm
  sep_apply hout_c.symm
  have hcol3 : ds_3 keyDictColors = dp.colorBound :=
    hpresMeta3.eq_colors.trans (hpresPsi2.eq_dictColors.trans hcol1)
  have hkey3 : ds_3 keyDictKeys = dp.keyBound :=
    (hpresMeta3 keyDictKeys (by decide)).trans (hpresPsi2.eq_dictKeys.trans hkey1)
  -- Call 4: `subColCopyOut`
  have hsub_col : ∀ e ∈ x.sub, e < x.col.length := fun e he => hcol.symm ▸ hsub e he
  have hcH_fit : eScrP + 7 ≤ 2 ^ w := by unfold sec8SetupWords at hfit_setup; omega
  have hphi_fit : cCfg.phiArr + cCfg.m ≤ 2 ^ w := by
    change (eScrP + 7 + 2 * m') + m' ≤ 2 ^ w; unfold sec8SetupWords at hfit_setup; omega
  have hm_lt_c : cCfg.m + 2 < 2 ^ w := by change m' + 2 < 2 ^ w; omega
  have hsP_fit_c : sP + cCfg.m ≤ 2 ^ w :=
    hwords_2 (by intro h0; simp [m', h0] at hm'1)
  have hcP_fit_c : cP + x.col.length ≤ 2 ^ w :=
    hwords_3 (by
      intro h0
      have hlen0 : x.col.length = 0 := by simp [h0]
      have := hsub_col (x.sub[0]'(by omega)) (List.getElem_mem (by omega))
      omega)
  sep_step from (cCfg, G, χ', ds_3, x.sub, x.col)
  -- Call 5: `u3Clear`
  sep_step from (uCfg, G, (∅ : Finset (UFan3 ℕ ℕ)), idMap'_1) with hpresPsi4 hreadyU4
  -- Call 6: `subColClear`
  have hsub_ds4 : subColoringDS w eScrP cCfg G χ' ds_3 ≤ subColoringDS w eScrP cCfg G χ' ds_4 := by
    rw [subColoringDS_eq, subColoringDS_eq]
    refine iSup_le fun uL => iSup_le fun vL => iSup_le fun phiL => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hG4, hS4, hW4⟩ => ?_
    refine Assn.le_iSup_of uL (Assn.le_iSup_of vL (Assn.le_iSup_of phiL ?_))
    have hS4' : SubColStateInv cCfg G χ' phiL ds_4 := {
      phiL_len := hS4.phiL_len,
      phiL_eq := hS4.phiL_eq,
      proper := hS4.proper,
      phiDict := hpresPsi4.preserves_phiDict hS4.phiDict,
      dictOpen := hpresPsi4.eq_dictHandle.trans hS4.dictOpen,
      dictCap := hpresPsi4.eq_dictCap.trans hS4.dictCap,
      dictCap_ge := hS4.dictCap_ge,
      dictColorsFit := fun κ hκ =>
        hS4.dictColorsFit κ (hpresPsi4.eq_dictColors.symm.trans hκ),
      dictKeysFit := fun B hB =>
        hS4.dictKeysFit B (hpresPsi4.eq_dictKeys.symm.trans hB) }
    exact Assn.le_pure_mul ⟨hG4, hS4', hW4⟩ le_rfl
  sep_apply hsub_ds4
  sep_step from (cCfg, G, χ') with hpresPhi5 hreadyC5
  -- Restore `detDictCleanInv`
  have hclean5 : detDictCleanInv dictH K dp.colorBound dp.keyBound ds_5 :=
    ⟨hreadyC5.1, hreadyC5.2.1, fun k hk => by
        have hmod : k.1 % 4 = 0 ∨ k.1 % 4 = 1 ∨ k.1 % 4 = 2 := by omega
        rcases hmod with h0 | h1 | h2
        · exact hreadyC5.2.2 k h0
        · exact (hpresPhi5 k (by omega)).trans (hreadyU4.2.2 k h1)
        · exact (hpresPhi5 k (by omega)).trans ((hpresPsi4 k (by omega)).symm.trans (htag2_3 k h2)),
      hpresPhi5.eq_dictColors.trans (hpresPsi4.eq_dictColors.trans hcol3),
      hpresPhi5.eq_dictKeys.trans (hpresPsi4.eq_dictKeys.trans hkey3)⟩
  -- Reassemble scratch blocks
  have hmerge_c :
      Assn.free eScrP 7 * Assn.free cCfg.uArr cCfg.m * Assn.free cCfg.vArr cCfg.m *
      Assn.free cCfg.phiArr cCfg.m = Assn.free eScrP (3 * m' + 7) :=
    (free_split_subCol x.n m' (ΔH + 1) eScrP dictH K).symm
  have hmerge_u :
      Assn.free (eScrP + 3 * m' + 7) 9 * Assn.free uCfg.recBase (9 * uCfg.m) *
      Assn.free uCfg.freeIdBase uCfg.m * Assn.free uCfg.edgeOwnerBase uCfg.m *
      Assn.free uCfg.activeFansBase (2 * uCfg.m + 2) =
      Assn.free (eScrP + 3 * m' + 7) (13 * m' + 11) :=
    (free_split_ufan3 x.n m' (ΔH + 1) eScrP dictH K).symm
  have hmerge_all :
      Assn.free eScrP (3 * m' + 7) *
      Assn.free (eScrP + 3 * m' + 7) (13 * m' + 11) *
      Assn.free (eScrP + 3 * m' + 7 + 13 * m' + 11) (4 * m') =
      Assn.free eScrP (sec8SetupWords m') := by
    unfold sec8SetupWords
    rw [show eScrP + 3 * m' + 7 + 13 * m' + 11 = eScrP + ((3 * m' + 7) + (13 * m' + 11)) by omega]
    rw [show eScrP + 3 * m' + 7 = eScrP + (3 * m' + 7) by omega]
    rw [← Assn.free_add', ← Assn.free_add']
    congr 1; omega
  sep_apply hmerge_c
  sep_apply hmerge_u
  sep_apply hmerge_all
  sep_apply hsplit_ext.symm
  -- Bridge `writeBackPrefix` back to `localCol`
  obtain ⟨sExt, hext_post⟩ := hext_post_ex
  set col₂ := writeBackPrefix x.sub χ' x.col m'
  have hcol₂_agree : AgreeOutsideSub x.sub x.col col₂ := writeBackPrefix_agreeOutsideSub
  have hχ'_part : G.IsPartialColoring (ΔH + 1) χ' := by
    obtain ⟨⟨_, _, hSext, _⟩, _, _, _⟩ := hext_post
    exact hSext.1
  have hcol₂_local : ∀ e ∈ G.edges, localCol x hsub col₂ e = χ' e := fun e he => by
    have hlt : e < m' := Finset.mem_range.mp he
    simp only [localCol, col₂]
    split_ifs with h1
    · exact writeBackPrefix_colOfList_eq hnd hsub hcol hχ'_part hlt
    · exact absurd hlt h1
  have hext_col₂ : ∃ s, ExtendDepthPost G (ΔH + 1) χ fans.toFinset η
      ⟨localCol x hsub col₂, s⟩ extCfg.K₁ extCfg.K₂ :=
    ⟨sExt, extendDepthPost_congr_coloring hcol₂_local hext_post⟩
  sep_step
  dsimp only [cor44ExtPhaseCost, loadUFans3Cost, subColCopyOutCost, extIn, cCfg, uCfg,
    cor44SubColCfg, cor44UFan3Cfg]
  push_cast
  omega

end VizingDet.Prog
