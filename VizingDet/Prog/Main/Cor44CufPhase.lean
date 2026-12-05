module

public import VizingDet.Prog.Main.Cor44Helpers
import Mathlib.Tactic.Linarith

/-!
# Phase 1 of Corollary 4.4 (`Construct-U-Fans` on DS9 with bounded dictionary)

Implements and verifies the DS9 `Construct-U-Fans` phase of Corollary 4.4 under the bounded
shared-dictionary invariant `detDictCleanInv dictH K dp.colorBound dp.keyBound`:

* **`extendSetupDetOSpec`** / **`extendSetup_det_omeets`** and
  **`extendTeardownDetOSpec`** / **`extendTeardown_det_omeets`**: bounded-dictionary specs for
  `Vizing.ExtendProg.extendSetup` and `Vizing.ExtendProg.extendTeardown` from `VizingNearLinear`
  (reused verbatim in `.simple` mode, without duplicating procedure bodies).
* **`cor44CufPhase`** / **`cor44CufPhaseOSpec`** / **`cor44CufPhase_omeets`**: one complete DS9
  phase (`extendSetup` → `cufP` → `extractUFans3` → `extendTeardown`), restoring
  `detDictCleanInv` and zeroed scratch arrays between phases (see `README.md`, "Space" and
  "The dictionary").
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.DS9 Vizing.ExtendProg VizingDet

namespace VizingDet.Prog

/-! ### 1. Bounded-dictionary specs for imported `extendSetup` and `extendTeardown` -/

/-- Bounded-dictionary `.simple`-mode specification of `Vizing.ExtendProg.extendSetup` from
`VizingNearLinear`, preserving `ds keyDictColors = colorBound ∧ ds keyDictKeys = keyBound`. -/
def extendSetupDetOSpec (K : ℕ) (colorBound keyBound : Option ℕ) (w : ℕ) :
    OSpec DictState ((Σ x : ExtendToInput, PLift (∀ e ∈ x.sub, e < x.es.length)) × ℕ) where
  pre := fun (⟨x, ⟨hsub⟩⟩, κ) args ds =>
    let H := x.graph
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, κ, PaletteMode.simple.toNat,
          cP, vScrP, eScrP, dictH] ∧
        detDictCleanInv dictH K colorBound keyBound ds ∧
        ColorBoundGe colorBound κ ∧
        KeyBoundGe keyBound (4 * x.n) ∧
        16 * x.sub.length ≤ K ∧
        x.sub.Nodup ∧
        x.col.length = x.es.length ∧
        3 ≤ x.sub.length ∧
        1 ≤ κ ∧
        κ ≤ 2 * x.sub.length ∧
        H.IsPartialColoring κ (colOfList x.es.length x.col) ∧
        (∀ v < x.n, (localSubGraph x hsub).deg v + 1 ≤ κ) ∧
        4 * x.n + 2 < 2 ^ w ∧
        72 * x.sub.length + 200 < 2 ^ w ∧
        2 * x.es.length + 1 < 2 ^ w ∧
        vScrP + 3 * x.n ≤ 2 ^ w ∧
        eScrP + setupEdgeWords x.sub.length κ ≤ 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.free vScrP (3 * x.n) *
      Assn.free eScrP (setupEdgeWords x.sub.length κ)
  post := fun (⟨x, ⟨hsub⟩⟩, κ) args _ v ds' =>
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      let cCfg := extendColCfg x.n x.sub.length κ .simple vScrP eScrP dictH K
      let uCfg := extendUCfg x.n x.sub.length κ vScrP eScrP dictH K
      let G := localSubGraph x hsub
      let χ := localCol x hsub x.col
      let uH := eScrP + coloringScratchWords x.sub.length κ
      let cntBuf := uH + ucompScratchWords x.sub.length κ
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, κ, PaletteMode.simple.toNat,
          cP, vScrP, eScrP, dictH] ∧
        v = 0 ∧
        ds' keyDictColors = colorBound ∧
        ds' keyDictKeys = keyBound⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      coloringDS w eScrP cCfg G χ ds' *
      uCompDS w uH cCfg uCfg G χ ∅ (fun _ => none) ds' *
      Assn.free cntBuf (κ + 4 * x.sub.length)

theorem extendSetup_det_omeets {K : ℕ} {colorBound keyBound : Option ℕ}
    {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyIn fColHdr fUHdr fDs9Init fArrZero : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extendSetup fCopyIn fColHdr fUHdr fDs9Init fArrZero))
    (isPriv : ℕ → Bool)
    (hCopyIn : OMeets (rdictOracle w dp isPriv) w p fCopyIn
      (((extendCopyInSpec w).withCost fun x _ => 80 * x.sub.length + 30).toOSpec DictState))
    (hColHdr : OMeets (rdictOracle w dp isPriv) w p fColHdr
      (((extendWriteColHdrSpec w).withCost fun _ _ => 320).toOSpec DictState))
    (hUHdr : OMeets (rdictOracle w dp isPriv) w p fUHdr
      (((extendWriteUHdrSpec w).withCost fun _ _ => 280).toOSpec DictState))
    (hDs9Init : OMeets (rdictOracle w dp isPriv) w p fDs9Init
      ((ds9InitSpec w).withCost fun x _ => 2750 * x.1.m + 190 * x.1.κ + 900))
    (hArrZero : OMeets (rdictOracle w dp isPriv) w p fArrZero
      ((arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extendSetupDetOSpec K colorBound keyBound w).withCost fun x _ =>
        3600 * x.1.1.sub.length + 2200) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨⟨x, ⟨hsub⟩⟩, κ⟩ with
    hclean hColB hKeyB hcapK hnd hcol hm'3 hκ1 hκ2m hproper hsimpCap h4n h72m h2m hvScr_fit heScr_fit
  sep_words
  set m' := x.sub.length
  set cCfg := extendColCfg x.n m' κ .simple vScrP eScrP dictH K
  set uCfg := extendUCfg x.n m' κ vScrP eScrP dictH K
  set G := localSubGraph x hsub
  set χ := localCol x hsub x.col
  have huH_eq : eScrP + 22 * m' + 4 * κ + 26 = eScrP + coloringScratchWords m' κ := by
    unfold coloringScratchWords; omega
  have hcnt_eq : eScrP + coloringScratchWords m' κ + 28 * m' + κ + 21 =
      eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ := by
    unfold ucompScratchWords; omega
  have hfit_c : eScrP + coloringScratchWords m' κ ≤ 2 ^ w := by
    unfold setupEdgeWords ds9TotalWords at heScr_fit; omega
  have hfit_u : eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ ≤ 2 ^ w := by
    unfold setupEdgeWords ds9TotalWords at heScr_fit; omega
  have heScr_exp : eScrP + 54 * m' + 6 * κ + 47 ≤ 2 ^ w := by
    unfold setupEdgeWords ds9TotalWords coloringScratchWords ucompScratchWords at heScr_fit; omega
  have hcol_sub : ColoringWordOk w cCfg := {
    key_lt := h4n,
    m_lt := by simp [cCfg, extendColCfg, ColoringCfg.ofScratch]; wr_omega,
    κ_lt := by simp [cCfg, extendColCfg, ColoringCfg.ofScratch]; wr_omega,
    one_lt := by wr_omega,
    pool_pos := by simp [cCfg, extendColCfg, ColoringCfg.ofScratch] }
  have hu_sub : UCompWordOk w cCfg uCfg := {
    key_lt := h4n, rec_lt := by simp [uCfg, extendUCfg, UCompCfg.ofScratch]; wr_omega,
    κ_lt := by simp [uCfg, extendUCfg, UCompCfg.ofScratch]; wr_omega,
    pool_pos := by simp [uCfg, extendUCfg, UCompCfg.ofScratch] }
  have hG_proper : G.IsPartialColoring κ χ := localSubGraph_isPartialColoring hnd hsub hproper
  have hcap_le : ∀ u ∈ activeVerts G cCfg.n, cCfg.mode.cap cCfg.κ (G.deg u) ≤ cCfg.κ := fun u hu => by
    simp only [cCfg, extendColCfg, ColoringCfg.ofScratch, PaletteMode.cap]
    exact hsimpCap u (mem_activeVerts.mp hu).1
  have hends_ok : ∀ e < m',
      (List.range m').getD e 0 < (locUList x).length ∧
      (locUList x).getD ((List.range m').getD e 0) 0 < x.n ∧
      (locVList x).getD ((List.range m').getD e 0) 0 < x.n ∧
      G.ends e = s((locUList x).getD ((List.range m').getD e 0) 0,
                   (locVList x).getD ((List.range m').getD e 0) 0) ∧
      (locColList x).getD e 0 = (χ e).getD 0 := by
    intro e he
    have hr : (List.range m').getD e 0 = e := by
      rw [List.getD_eq_getElem _ _ (by simp [he]), List.getElem_range]
    rw [hr]
    refine ⟨by rw [locUList_length]; exact he, ?_, ?_, ?_, locColList_getD he⟩
    · rw [locUList_getD (hsub := hsub) he]; exact Fin.isLt _
    · rw [locVList_getD (hsub := hsub) he]; exact Fin.isLt _
    · rw [localSubGraph_ends he, locUList_getD (hsub := hsub) he, locVList_getD (hsub := hsub) he]
  have hsplit_col_cfg :
      Assn.free eScrP (coloringScratchWords m' κ) =
      Assn.free eScrP 16 *
      Assn.free cCfg.uArr cCfg.m * Assn.free cCfg.vArr cCfg.m *
      Assn.free cCfg.activeArr (2 * cCfg.m) * Assn.free cCfg.phiArr cCfg.m *
      Assn.free cCfg.ccHead (cCfg.κ + 1) * Assn.free cCfg.ccPrev cCfg.m * Assn.free cCfg.ccNext cCfg.m *
      Assn.free cCfg.ccBase (3 * cCfg.κ + cCfg.m + 4) *
      Assn.free (ColoringCfg.ofScratch eScrP x.n m' κ .simple vScrP (vScrP + x.n) dictH K).missH 5 *
      Assn.free (ColoringCfg.ofScratch eScrP x.n m' κ .simple vScrP (vScrP + x.n) dictH K).touchedMiss (2 * m') *
      Assn.free (ColoringCfg.ofScratch eScrP x.n m' κ .simple vScrP (vScrP + x.n) dictH K).poolMiss (12 * m') :=
    free_split_coloring eScrP x.n m' κ .simple vScrP (vScrP + x.n) dictH K
  have hsplit_u_cfg :
      Assn.free (eScrP + coloringScratchWords m' κ) (ucompScratchWords m' κ) =
      Assn.free (eScrP + coloringScratchWords m' κ) 13 *
      Assn.free uCfg.compRec (8 * uCfg.m) *
      Assn.free uCfg.freeId uCfg.m *
      Assn.free uCfg.edgeOwner uCfg.m *
      Assn.free uCfg.activeFans (2 * uCfg.m + 2) *
      Assn.free uCfg.ueHead (uCfg.κ + 1) *
      Assn.free uCfg.uePrev uCfg.m *
      Assn.free uCfg.ueNext uCfg.m *
      Assn.free (UCompCfg.ofScratch (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * x.n) dictH K).cbarH 5 *
      Assn.free (UCompCfg.ofScratch (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * x.n) dictH K).touchedCbar (2 * m') *
      Assn.free (UCompCfg.ofScratch (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * x.n) dictH K).poolCbar (12 * m') :=
    free_split_ucomp (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * x.n) dictH K
  sep_apply free_split_vert3 vScrP x.n
  sep_apply free_split_setupEdge eScrP m' κ
  sep_apply hsplit_col_cfg
  sep_apply hsplit_u_cfg
  sep_step
  sep_step; rw [show eScrP + 22 * m' + 4 * κ + 26 = eScrP + coloringScratchWords m' κ from huH_eq] at huH; subst huH
  sep_step; rw [show eScrP + coloringScratchWords m' κ + 28 * m' + κ + 21 =
    eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ from hcnt_eq] at hcntBuf; subst hcntBuf
  sep_step; subst hlocU
  sep_step; subst hlocV
  sep_step; rw [show eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ + κ + m' + m' =
    eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ + κ + 2 * m' by omega] at hlocSub; subst hlocSub
  sep_step; rw [show eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ + κ + 2 * m' + m' =
    eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ + κ + 3 * m' by omega] at hlocCol; subst hlocCol
  sep_step
  sep_step; subst haddrMiss
  sep_step; rw [show vScrP + x.n + x.n = vScrP + 2 * x.n by omega] at haddrCbar; subst haddrCbar
  sep_step from x
  have hfree_vert_cfg :
      Assn.free vScrP x.n * Assn.free (vScrP + x.n) x.n * Assn.free (vScrP + 2 * x.n) x.n =
      Assn.free cCfg.degArr cCfg.n *
      Assn.free (ColoringCfg.ofScratch eScrP x.n m' κ .simple vScrP (vScrP + x.n) dictH K).addrMiss x.n *
      Assn.free (UCompCfg.ofScratch (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * x.n) dictH K).addrCbar x.n := rfl
  sep_apply hfree_vert_cfg
  sep_step from (x.n, m', κ, PaletteMode.simple, vScrP, vScrP + x.n, dictH, K)
  sep_step from (x.n, m', κ, vScrP + 2 * x.n, dictH, K)
  have hfold_ds9 :
      Assn.list eScrP ((ColoringCfg.ofScratch eScrP x.n m' κ .simple vScrP (vScrP + x.n) dictH K).header 0) *
      vsets (ColoringCfg.ofScratch eScrP x.n m' κ .simple vScrP (vScrP + x.n) dictH K).missH
        (ColoringCfg.ofScratch eScrP x.n m' κ .simple vScrP (vScrP + x.n) dictH K).missVSetCfg VSetState.empty *
      Assn.list (eScrP + coloringScratchWords m' κ)
        ((UCompCfg.ofScratch (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * x.n) dictH K).header 0 0) *
      vsets (UCompCfg.ofScratch (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * x.n) dictH K).cbarH
        ((UCompCfg.ofScratch (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * x.n) dictH K).cbarVSetCfg x.n)
        VSetState.empty *
      Assn.free (eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ) κ =
      Assn.list eScrP (cCfg.header 0) *
      vsets cCfg.missH cCfg.missVSetCfg VSetState.empty *
      Assn.list (eScrP + coloringScratchWords m' κ) (uCfg.header 0 0) *
      vsets uCfg.cbarH (uCfg.cbarVSetCfg cCfg.n) VSetState.empty *
      Assn.free (eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ) cCfg.κ := rfl
  sep_apply hfold_ds9
  have hsub_len_c : (List.range m').length = cCfg.m := List.length_range
  have huv_len_c : (locUList x).length = (locVList x).length := by simp [locUList_length, locVList_length]
  have hcol_len_c : (locColList x).length = cCfg.m := locColList_length x
  have h1m_c : 1 ≤ cCfg.m := by change 1 ≤ m'; omega
  have h1κ_c : 1 ≤ cCfg.κ := hκ1
  have hready_ds : dictReadyState cCfg.mode cCfg.dictH cCfg.dictK ds := hclean.to_dictReadyState
  have hfit_ds : DictColorsFit cCfg.mode cCfg.κ ds := hclean.to_dictColorsFit hColB
  have hkfit_ds : DictKeysFit cCfg.mode cCfg.n ds := hclean.to_dictKeysFit hKeyB
  have hcapK_c : 16 * cCfg.m ≤ cCfg.dictK := hcapK
  sep_step from (cCfg, uCfg, G, χ, locUList x, locVList x, List.range m', locColList x) with _ hpresPhi
  sep_apply list_merge_four (eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ + κ)
    (locUList x) (locVList x) (List.range m') (locColList x)
    (locUList_length x) (locVList_length x) List.length_range
  have h4len : (locUList x ++ locVList x ++ List.range m' ++ locColList x).length = 4 * m' := by
    simp [locUList_length, locVList_length, locColList_length]; omega
  sep_step from (locUList x ++ locVList x ++ List.range m' ++ locColList x)
  rw [h4len]
  have hmerge_free :
      Assn.free (eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ) cCfg.κ *
      Assn.free (eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ + κ) (4 * m') =
      Assn.free (eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ) (κ + 4 * m') :=
    (Assn.free_add' _ κ (4 * m')).symm
  sep_apply hmerge_free
  have hcol'_eq : ds_1 keyDictColors = colorBound := hpresPhi.eq_dictColors.trans hclean.colors_eq
  have hkey'_eq : ds_1 keyDictKeys = keyBound := hpresPhi.eq_dictKeys.trans hclean.keys_eq
  sep_step
  have hcm : cCfg.m = m' := rfl
  have hcκ : cCfg.κ = κ := rfl
  wr_omega

/-- Bounded-dictionary `.simple`-mode specification of `Vizing.ExtendProg.extendTeardown` from
`VizingNearLinear`, restoring `detDictCleanInv dictH K colorBound keyBound ds'`. -/
def extendTeardownDetOSpec (K : ℕ) (colorBound keyBound : Option ℕ) (w : ℕ) :
    OSpec DictState ((Σ x : ExtendToInput, PLift (∀ e ∈ x.sub, e < x.es.length)) ×
      ℕ × ℕ × (ℕ → Option ℕ) × Finset (UComponent ℕ ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × ℕ × ℕ) where
  pre := fun (⟨x, ⟨hsub⟩⟩, κ, dictH, χ', U, idMap, vScrP, eScrP) args ds =>
    let cCfg := extendColCfg x.n x.sub.length κ .simple vScrP eScrP dictH K
    let uCfg := extendUCfg x.n x.sub.length κ vScrP eScrP dictH K
    let uH := eScrP + coloringScratchWords x.sub.length κ
    ⨆ (sP : ℕ) (cP : ℕ),
      ⌜args = [sP, x.sub.length, κ, cP, eScrP] ∧
        x.col.length = x.es.length ∧
        3 ≤ x.sub.length ∧
        1 ≤ κ ∧
        κ ≤ 2 * x.sub.length ∧
        ds keyDictColors = colorBound ∧
        ds keyDictKeys = keyBound ∧
        eScrP + ds9TotalWords x.sub.length κ ≤ 2 ^ w ∧
        72 * x.sub.length + 200 < 2 ^ w⌝ *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      coloringDS w eScrP cCfg (localSubGraph x hsub) χ' ds *
      uCompDS w uH cCfg uCfg (localSubGraph x hsub) χ' U idMap ds
  post := fun (⟨x, _⟩, κ, dictH, χ', _, _, vScrP, eScrP) args _ v ds' =>
    ⨆ (sP : ℕ) (cP : ℕ),
      ⌜args = [sP, x.sub.length, κ, cP, eScrP] ∧ v = 0 ∧
        detDictCleanInv dictH K colorBound keyBound ds'⌝ *
      Assn.list sP x.sub *
      Assn.list cP (writeBackPrefix x.sub χ' x.col x.sub.length) *
      Assn.free vScrP (3 * x.n) *
      Assn.free eScrP (ds9TotalWords x.sub.length κ)

theorem extendTeardown_det_omeets {K : ℕ} {colorBound keyBound : Option ℕ}
    {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyOut fDs9Clear : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extendTeardown fCopyOut fDs9Clear))
    (isPriv : ℕ → Bool)
    (hCopyOut : OMeets (rdictOracle w dp isPriv) w p fCopyOut
      (((extendCopyOutSpec w).withCost fun x _ => 70 * x.1.m + 30).toOSpec DictState))
    (hDs9Clear : OMeets (rdictOracle w dp isPriv) w p fDs9Clear
      ((ds9ClearSpec w).withCost fun x _ => 1860 * x.1.m + 130 * x.1.κ + 1630)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extendTeardownDetOSpec K colorBound keyBound w).withCost fun x _ =>
        2300 * x.1.1.sub.length + 2000) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨⟨x, ⟨hsub⟩⟩, κ, dictH, χ', U, idMap, vScrP, eScrP⟩ with
    hcol hm'3 hκ1 hκ2m hcolB hkeyB hfit h72m
  sep_words
  set m' := x.sub.length
  set cCfg := extendColCfg x.n m' κ .simple vScrP eScrP dictH K
  set uCfg := extendUCfg x.n m' κ vScrP eScrP dictH K
  set G := localSubGraph x hsub
  have huH_eq : eScrP + 22 * m' + 4 * κ + 26 = eScrP + coloringScratchWords m' κ := by
    unfold coloringScratchWords; omega
  have hfit_c : eScrP + coloringScratchWords m' κ ≤ 2 ^ w := by
    unfold ds9TotalWords at hfit; omega
  have hfit_exp : eScrP + 50 * m' + 5 * κ + 47 ≤ 2 ^ w := by
    unfold ds9TotalWords coloringScratchWords ucompScratchWords at hfit; omega
  have hsub_col : ∀ e ∈ x.sub, e < x.col.length := fun e he => hcol.symm ▸ hsub e he
  sep_step
  sep_step; rw [show eScrP + 22 * m' + 4 * κ + 26 = eScrP + coloringScratchWords m' κ from huH_eq] at huH; subst huH
  sep_step from (cCfg, G, χ', ds, x.sub, x.col)
  sep_step from (cCfg, uCfg, G, χ', U, idMap) with hreadyClear _ hpresClear
  have hclean' : detDictCleanInv dictH K colorBound keyBound ds_1 :=
    detDictCleanInv.of_ds9Clear hreadyClear hpresClear hcolB hkeyB
  have hmerge_col :
      Assn.free eScrP 16 *
      Assn.free cCfg.uArr cCfg.m * Assn.free cCfg.vArr cCfg.m *
      Assn.free cCfg.activeArr (2 * cCfg.m) * Assn.free cCfg.phiArr cCfg.m *
      Assn.free cCfg.ccHead (cCfg.κ + 1) * Assn.free cCfg.ccPrev cCfg.m * Assn.free cCfg.ccNext cCfg.m *
      Assn.free cCfg.ccBase (3 * cCfg.κ + cCfg.m + 4) *
      Assn.free cCfg.missH 5 * Assn.free cCfg.touchedMiss (2 * cCfg.m) * Assn.free cCfg.poolMiss (12 * cCfg.m) =
      Assn.free eScrP (coloringScratchWords m' κ) :=
    (free_split_coloring eScrP x.n m' κ .simple vScrP (vScrP + x.n) dictH K).symm
  have hmerge_u :
      Assn.free (eScrP + coloringScratchWords m' κ) 13 *
      Assn.free uCfg.compRec (8 * uCfg.m) *
      Assn.free uCfg.freeId uCfg.m *
      Assn.free uCfg.edgeOwner uCfg.m *
      Assn.free uCfg.activeFans (2 * uCfg.m + 2) *
      Assn.free uCfg.ueHead (uCfg.κ + 1) *
      Assn.free uCfg.uePrev uCfg.m *
      Assn.free uCfg.ueNext uCfg.m *
      Assn.free uCfg.cbarH 5 *
      Assn.free uCfg.touchedCbar (2 * uCfg.m) *
      Assn.free uCfg.poolCbar (12 * uCfg.m) =
      Assn.free (eScrP + coloringScratchWords m' κ) (ucompScratchWords m' κ) :=
    (free_split_ucomp (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * x.n) dictH K).symm
  have hmerge_v :
      Assn.free cCfg.degArr cCfg.n * Assn.free cCfg.addrMiss cCfg.n * Assn.free uCfg.addrCbar cCfg.n =
      Assn.free vScrP (3 * x.n) := (free_split_vert3 vScrP x.n).symm
  sep_apply hmerge_col
  sep_apply hmerge_u
  sep_apply hmerge_v
  sep_apply (free_split_ds9 eScrP m' κ).symm
  sep_step
  have hcm : cCfg.m = m' := rfl
  have hcκ : cCfg.κ = κ := rfl
  wr_omega

/-! ### 2. Complete DS9 `Construct-U-Fans` phase (`cor44CufPhase`) -/

/-- Edge-indexed zeroed scratch words needed by `cor44CufPhase` (excluding the separate `8 * m'`
handoff buffer `outBuf`). -/
def cufPhaseEdgeWords (cufCfg : ConstructUFansProgCfg) (m' : ℕ) : ℕ :=
  66 * m' + 54 + cufCfg.edgeScratchSize m'

/-- Vertex-indexed zeroed scratch words needed by `cor44CufPhase`. -/
def cufPhaseVertWords (cufCfg : ConstructUFansProgCfg) (n : ℕ) : ℕ :=
  3 * n + cufCfg.vertScratchSize n

theorem free_split_cufPhaseVert (cufCfg : ConstructUFansProgCfg) (vScrP n : ℕ) :
    Assn.free vScrP (cufPhaseVertWords cufCfg n) =
      Assn.free vScrP (3 * n) * Assn.free (vScrP + 3 * n) (cufCfg.vertScratchSize n) :=
  Assn.free_add' vScrP (3 * n) (cufCfg.vertScratchSize n)

theorem free_split_cufPhaseEdge (cufCfg : ConstructUFansProgCfg) {m' κ : ℕ}
    (hκ2m : κ ≤ 2 * m') (eScrP : ℕ) :
    Assn.free eScrP (cufPhaseEdgeWords cufCfg m') =
      Assn.free eScrP (setupEdgeWords m' κ) *
      Assn.free (eScrP + setupEdgeWords m' κ) (cufCfg.edgeScratchSize m') *
      Assn.free (eScrP + setupEdgeWords m' κ + cufCfg.edgeScratchSize m') (6 * (2 * m' - κ) + 7) := by
  have hsetup : setupEdgeWords m' κ = 54 * m' + 6 * κ + 47 := by
    unfold setupEdgeWords ds9TotalWords coloringScratchWords ucompScratchWords; omega
  have hlen : cufPhaseEdgeWords cufCfg m' =
      setupEdgeWords m' κ + (cufCfg.edgeScratchSize m' + (6 * (2 * m' - κ) + 7)) := by
    unfold cufPhaseEdgeWords; omega
  rw [hlen, Assn.free_add', Assn.free_add', mul_assoc]

/-- Complete DS9 phase of one Corollary 4.4 round: builds DS9, runs `Construct-U-Fans`, extracts
all u-fans into `outBuf[0 .. 8 * m' - 1]`, writes the updated coloring back to `cP`, and clears
DS9 (restoring `detDictCleanInv`). Returns the number of extracted u-fans. -/
wram_def cor44CufPhase (fSetup fCuf fExtract fTeardown : ℕ)
    (eP, n, m, sP, m', ΔH, cP, vScrP, eScrP, outBuf, dictH) {
  κ := ΔH + 1
  cH := eScrP
  uH := cH + 22 * m' + 4 * κ + 26
  vScrCuf := vScrP + 3 * n
  eScrCuf := eScrP + 54 * m' + 6 * κ + 47
  d1 := fSetup(eP, n, m, sP, m', κ, 0, cP, vScrP, eScrP, dictH)
  d2 := fCuf(cH, uH, ΔH, vScrCuf, eScrCuf)
  cnt := fExtract(uH, m', outBuf)
  d3 := fTeardown(sP, m', κ, cP, eScrP)
  return cnt
}

theorem cor44CufPhase_noRand (fSetup fCuf fExtract fTeardown : ℕ) :
    (cor44CufPhase fSetup fCuf fExtract fTeardown).NoRand := by
  unfold cor44CufPhase; simp [Stmt.NoRand]

/-- Step bound of `cor44CufPhase`: `cufCfg.constCuf * (m' + ΔH * lam + 1) + 6500 * m' + 4600`. -/
def cor44CufPhaseCost (cufCfg : ConstructUFansProgCfg) (x : ExtendToInput) : ℕ :=
  let H := x.graph
  cufCfg.constCuf * (x.sub.length + H.maxDeg * (H.uncolored (colOfList x.es.length x.col)).card + 1) +
    6500 * x.sub.length + 4600

/-- Specification of `cor44CufPhase` under `detDictCleanInv dictH K colorBound keyBound`. -/
def cor44CufPhaseOSpec (cufCfg : ConstructUFansProgCfg) (K : ℕ)
    (colorBound keyBound : Option ℕ) (w : ℕ) :
    OSpec DictState (Σ x : ExtendToInput, PLift (∀ e ∈ x.sub, e < x.es.length)) where
  pre := fun ⟨x, ⟨_hsub⟩⟩ args ds =>
    let H := x.graph
    let ΔH := H.maxDeg
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (outBuf : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, ΔH, cP, vScrP, eScrP, outBuf, dictH] ∧
        detDictCleanInv dictH K colorBound keyBound ds ∧
        ColorBoundGe colorBound (ΔH + 1) ∧
        KeyBoundGe keyBound (4 * x.n) ∧
        16 * x.sub.length ≤ K ∧
        x.sub.Nodup ∧
        x.col.length = x.es.length ∧
        H.IsSimple ∧
        3 ≤ ΔH ∧
        H.IsPartialColoring (ΔH + 1) (colOfList x.es.length x.col) ∧
        cufCfg.wordBound x.n x.sub.length < 2 ^ w ∧
        4 * x.n + 2 < 2 ^ w ∧
        72 * x.sub.length + 200 < 2 ^ w ∧
        2 * x.es.length + 1 < 2 ^ w ∧
        vScrP + cufPhaseVertWords cufCfg x.n < 2 ^ w ∧
        eScrP + cufPhaseEdgeWords cufCfg x.sub.length < 2 ^ w ∧
        outBuf + 8 * x.sub.length ≤ 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.free vScrP (cufPhaseVertWords cufCfg x.n) *
      Assn.free eScrP (cufPhaseEdgeWords cufCfg x.sub.length) *
      Assn.free outBuf (8 * x.sub.length)
  post := fun ⟨x, ⟨hsub⟩⟩ args _ cnt ds' =>
    let H := x.graph
    let ΔH := H.maxDeg
    let G := localSubGraph x hsub
    let χ := localCol x hsub x.col
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (outBuf : ℕ) (dictH : ℕ)
      (col₁ : List ℕ) (fans : List (UFan3 ℕ ℕ)),
      let χ₁ := localCol x hsub col₁
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, ΔH, cP, vScrP, eScrP, outBuf, dictH] ∧
        detDictCleanInv dictH K colorBound keyBound ds' ∧
        AgreeOutsideSub x.sub x.col col₁ ∧
        cnt = fans.length ∧
        fans.length ≤ x.sub.length ∧
        fans.Nodup ∧
        G.IsPartialColoring (ΔH + 1) χ₁ ∧
        (G.uncolored χ₁).card ≤ (G.uncolored χ).card ∧
        IsSeparableUFans G (ΔH + 1) χ₁ fans.toFinset ∧
        ((G.uncolored χ).card ≤ 18 * ((G.uncolored χ).card - (G.uncolored χ₁).card) ∨
          (G.uncolored χ).card ≤ 18 * fans.toFinset.card)⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP col₁ *
      Assn.free vScrP (cufPhaseVertWords cufCfg x.n) *
      Assn.free eScrP (cufPhaseEdgeWords cufCfg x.sub.length) *
      Assn.list outBuf (ufan3Buf x.sub.length fans)

theorem cor44CufPhase_omeets {cufCfg : ConstructUFansProgCfg} {K : ℕ}
    {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fSetup fCuf fExtract fTeardown : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (cor44CufPhase fSetup fCuf fExtract fTeardown))
    (isPriv : ℕ → Bool)
    (hSetup : OMeets (rdictOracle w dp isPriv) w p fSetup
      ((extendSetupDetOSpec K dp.colorBound dp.keyBound w).withCost fun x _ =>
        3600 * x.1.1.sub.length + 2200))
    (hCuf : ConstructUFansProgMeets cufCfg dp isPriv w p fCuf)
    (hExtract : OMeets (rdictOracle w dp isPriv) w p fExtract
      (((extractUFans3Spec w).withCost fun x _ => extractUFans3Cost x.1.m).toOSpec DictState))
    (hTeardown : OMeets (rdictOracle w dp isPriv) w p fTeardown
      ((extendTeardownDetOSpec K dp.colorBound dp.keyBound w).withCost fun x _ =>
        2300 * x.1.1.sub.length + 2000)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((cor44CufPhaseOSpec cufCfg K dp.colorBound dp.keyBound w).withCost fun x _ =>
        cor44CufPhaseCost cufCfg x.1) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hCufB := OMeets.rdictOracle_preserves_bounds hCuf
  sep_enter ⟨x, ⟨hsub⟩⟩ with
    hclean hColB hKeyB hcapK hnd hcol hsimp hΔ3 hproper hcufWb h4n h72m h2m hvScr_fit heScr_fit hout_fit
  sep_words
  set H := x.graph
  set ΔH := H.maxDeg
  set m' := x.sub.length
  set G := localSubGraph x hsub
  set χ := localCol x hsub x.col
  have hΔ_le_m' : ΔH ≤ m' := by
    have h1 : ΔH ≤ H.edges.card := Finset.sup_le fun v _ =>
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : H.edges.card = m' := subEdgeGraph_edges_card (hloop := x.hloop) hnd hsub
    omega
  have hm'3 : 3 ≤ m' := by omega
  have hκ2m : ΔH + 1 ≤ 2 * m' := by omega
  have hsetup_eq : setupEdgeWords m' (ΔH + 1) = 54 * m' + 6 * (ΔH + 1) + 47 := by
    unfold setupEdgeWords ds9TotalWords coloringScratchWords ucompScratchWords; omega
  have huH_eq : eScrP + 22 * m' + 4 * (ΔH + 1) + 26 = eScrP + coloringScratchWords m' (ΔH + 1) := by
    unfold coloringScratchWords; omega
  have hfit_v3 : vScrP + 3 * x.n < 2 ^ w := by unfold cufPhaseVertWords at hvScr_fit; omega
  have hfit_v3_le : vScrP + 3 * x.n ≤ 2 ^ w := le_of_lt hfit_v3
  have hfit_setup : eScrP + setupEdgeWords m' (ΔH + 1) < 2 ^ w := by
    unfold cufPhaseEdgeWords at heScr_fit; omega
  have hfit_setup_le : eScrP + setupEdgeWords m' (ΔH + 1) ≤ 2 ^ w := le_of_lt hfit_setup
  have hfit_ds9 : eScrP + ds9TotalWords m' (ΔH + 1) ≤ 2 ^ w := by
    unfold setupEdgeWords at hfit_setup_le; omega
  have hG_simp : G.IsSimple := localSubGraph_isSimple hnd hsub hsimp
  have hG_deg : ∀ v < x.n, G.deg v ≤ ΔH := fun v hv => localSubGraph_deg_le_maxDeg hnd hsub hv
  have hG_cap : ∀ v < x.n, G.deg v + 1 ≤ ΔH + 1 := fun v hv => by have := hG_deg v hv; omega
  have hG_edges_card : G.edges.card = m' := localSubGraph_edges_card x hsub
  have hG_uncol_eq : (G.uncolored χ).card = (H.uncolored (colOfList x.es.length x.col)).card :=
    localSubGraph_uncolored_card hnd hsub
  sep_apply free_split_cufPhaseVert cufCfg vScrP x.n
  sep_apply free_split_cufPhaseEdge cufCfg hκ2m eScrP
  sep_step
  sep_step
  sep_step; rw [show eScrP + 22 * m' + 4 * (ΔH + 1) + 26 =
    eScrP + coloringScratchWords m' (ΔH + 1) from huH_eq] at huH; subst huH
  sep_step; subst hvScrCuf
  sep_step
  rw [show eScrP + 54 * m' + 6 * (ΔH + 1) + 47 = eScrP + setupEdgeWords m' (ΔH + 1) by
    unfold setupEdgeWords ds9TotalWords coloringScratchWords ucompScratchWords; omega] at heScrCuf
  subst heScrCuf
  -- Call 1: `extendSetup`
  sep_step from (⟨x, ⟨hsub⟩⟩, ΔH + 1) with _ hds1_col hds1_key
  set cCfg := extendColCfg x.n m' (ΔH + 1) .simple vScrP eScrP dictH K
  set uCfg := extendUCfg x.n m' (ΔH + 1) vScrP eScrP dictH K
  have hscr_cuf :
      Assn.free (vScrP + 3 * x.n) (cufCfg.vertScratchSize x.n) *
      Assn.free (eScrP + setupEdgeWords m' (ΔH + 1)) (cufCfg.edgeScratchSize m') =
      Assn.free (vScrP + 3 * x.n) (cufCfg.vertScratchSize cCfg.n) *
      Assn.free (eScrP + setupEdgeWords m' (ΔH + 1)) (cufCfg.edgeScratchSize cCfg.m) := rfl
  sep_apply hscr_cuf
  -- Call 2: `cufP` (wrapped with `OMeets.rdictOracle_preserves_bounds`)
  have hbm1 : DictBoundsMatch dp ds_1 := fun _ => ⟨hds1_col, hds1_key⟩
  have hcufWb_c : cufCfg.wordBound cCfg.n cCfg.m < 2 ^ w := hcufWb
  have hG_deg_c : ∀ v < cCfg.n, G.deg v ≤ ΔH := hG_deg
  have hΔ_le_cm : ΔH ≤ cCfg.m := hΔ_le_m'
  sep_step from (cCfg, uCfg, G, χ, (fun _ => none), ΔH) with
    hbm2 hpart1 huncol1 hsep1 hufan1 hprog1
  sep_apply hscr_cuf.symm
  sep_apply coloringDS_dictOpen w eScrP cCfg G χ₁ ds_2
  have hds2_bounds : ds_2 keyDictColors = dp.colorBound ∧ ds_2 keyDictKeys = dp.keyBound :=
    hbm2 (by rw [h]; simp)
  -- Call 3: `extractUFans3`
  have huH_fit : eScrP + coloringScratchWords m' (ΔH + 1) + 13 ≤ 2 ^ w := by
    unfold ds9TotalWords ucompScratchWords at hfit_ds9; omega
  have hcomp_fit : uCfg.compRec + 8 * cCfg.m ≤ 2 ^ w := by
    change (eScrP + coloringScratchWords m' (ΔH + 1) + 13) + 8 * m' ≤ 2 ^ w
    unfold ds9TotalWords ucompScratchWords at hfit_ds9; omega
  have h8m_c : 8 * cCfg.m + 16 < 2 ^ w := by change 8 * m' + 16 < 2 ^ w; omega
  have hout_c_le : outBuf + 8 * cCfg.m ≤ 2 ^ w := hout_fit
  have hout_c : Assn.free outBuf (8 * m') = Assn.free outBuf (8 * cCfg.m) := rfl
  sep_apply hout_c
  sep_step from (cCfg, uCfg, G, χ₁, U₁, idMap₁, ds_2) with _ hfans_len hfans_nd hfans_fin
  -- Call 4: `extendTeardown`
  have hds2_col : ds_2 keyDictColors = dp.colorBound := hds2_bounds.1
  have hds2_key : ds_2 keyDictKeys = dp.keyBound := hds2_bounds.2
  sep_step from (⟨x, ⟨hsub⟩⟩, ΔH + 1, dictH, χ₁, U₁, idMap₁, vScrP, eScrP) with hclean3
  -- Reassemble scratch blocks
  have hmerge_setup :
      Assn.free eScrP (ds9TotalWords m' (ΔH + 1)) *
      Assn.free (eScrP + coloringScratchWords m' (ΔH + 1) + ucompScratchWords m' (ΔH + 1))
        (ΔH + 1 + 4 * m') =
      Assn.free eScrP (setupEdgeWords m' (ΔH + 1)) := by
    unfold setupEdgeWords ds9TotalWords
    rw [show eScrP + coloringScratchWords m' (ΔH + 1) + ucompScratchWords m' (ΔH + 1) =
        eScrP + (coloringScratchWords m' (ΔH + 1) + ucompScratchWords m' (ΔH + 1)) by omega,
      ← Assn.free_add']
    congr 1; omega
  have hout_back :
      Assn.list outBuf (ufan3Buf cCfg.m (extractUFans3Prefix idMap₁ cCfg.m)) =
      Assn.list outBuf (ufan3Buf m' (extractUFans3Prefix idMap₁ cCfg.m)) := rfl
  sep_apply hmerge_setup
  sep_apply (free_split_cufPhaseEdge cufCfg hκ2m eScrP).symm
  sep_apply (free_split_cufPhaseVert cufCfg vScrP x.n).symm
  sep_apply hout_back
  -- Bridge `writeBackPrefix` back to `localCol`
  set col₁ := writeBackPrefix x.sub χ₁ x.col m'
  have hcol₁_agree : AgreeOutsideSub x.sub x.col col₁ :=
    writeBackPrefix_agreeOutsideSub
  have hcol₁_local : ∀ i < m', localCol x hsub col₁ i = χ₁ i := fun i hi => by
    simp only [localCol, col₁]
    split_ifs with hlt
    · exact writeBackPrefix_colOfList_eq hnd hsub hcol hpart1 hi
    · exact absurd hi hlt
  have hpart_col1 : G.IsPartialColoring (ΔH + 1) (localCol x hsub col₁) := by
    refine ⟨fun e he c hc => ?_, fun e₁ he₁ e₂ he₂ hne hsh c hc₁ hc₂ => ?_⟩
    · have hlt : e < m' := Finset.mem_range.mp he
      rw [hcol₁_local e hlt] at hc
      exact hpart1.1 e he c hc
    · have h1 : e₁ < m' := Finset.mem_range.mp he₁
      have h2 : e₂ < m' := Finset.mem_range.mp he₂
      rw [hcol₁_local e₁ h1] at hc₁; rw [hcol₁_local e₂ h2] at hc₂
      exact hpart1.2 e₁ he₁ e₂ he₂ hne hsh c hc₁ hc₂
  have huncol_eq1 : G.uncolored (localCol x hsub col₁) = G.uncolored χ₁ := by
    ext e
    simp only [EdgeGraph.uncolored, Finset.mem_filter]
    constructor <;> rintro ⟨he, hc⟩
    · exact ⟨he, by rw [← hcol₁_local e (Finset.mem_range.mp he)]; exact hc⟩
    · exact ⟨he, by rw [hcol₁_local e (Finset.mem_range.mp he)]; exact hc⟩
  have huncol_le1 : (G.uncolored (localCol x hsub col₁)).card ≤ (G.uncolored χ).card :=
    huncol_eq1 ▸ huncol1
  have hsep_col1 : IsSeparableUFans G (ΔH + 1) (localCol x hsub col₁)
      (extractUFans3Prefix idMap₁ cCfg.m).toFinset := by
    rw [hfans_fin]
    have hsep_u : IsSeparableUFans G (ΔH + 1) χ₁ (ofUComponents U₁) :=
      isSeparableUFans_ofUComponents hsep1
    have hmiss_eq : ∀ u, G.miss (ΔH + 1) (localCol x hsub col₁) u = G.miss (ΔH + 1) χ₁ u := by
      intro u; ext c
      simp only [EdgeGraph.mem_miss]
      constructor <;> rintro ⟨hc, hni⟩
      · refine ⟨hc, fun e he hu => ?_⟩
        rw [← hcol₁_local e (Finset.mem_range.mp he)]
        exact hni e he hu
      · refine ⟨hc, fun e he hu => ?_⟩
        rw [hcol₁_local e (Finset.mem_range.mp he)]
        exact hni e he hu
    have hufan_local : ∀ f ∈ ofUComponents U₁, IsUFan G (ΔH + 1) (localCol x hsub col₁) f := by
      intro f hf
      have hf1 := hsep_u.mem_ufan f hf
      refine ⟨⟨hf1.center_ne_leaf₁, hf1.center_ne_leaf₂, hf1.leaf₁_ne_leaf₂, hf1.edge₁_mem,
        hf1.ends_edge₁, by rw [hcol₁_local _ (Finset.mem_range.mp hf1.edge₁_mem)]; exact hf1.uncolored_edge₁,
        hf1.edge₂_mem, hf1.ends_edge₂,
        by rw [hcol₁_local _ (Finset.mem_range.mp hf1.edge₂_mem)]; exact hf1.uncolored_edge₂,
        by rw [hmiss_eq]; exact hf1.colorCenter_miss,
        by rw [hmiss_eq]; exact hf1.colorLeaf₁_miss,
        by rw [hmiss_eq]; exact hf1.colorLeaf₂_miss⟩,
        hf1.colorCenter_ne_leaf₁, hf1.colorLeaf₁_eq_leaf₂⟩
    exact ⟨⟨fun f hf => (hufan_local f hf).toIsDamagedUFan,
      hsep_u.edge_disjoint, hsep_u.color_inj⟩, hufan_local⟩
  have hprog_col1 :
      (G.uncolored χ).card ≤ 18 * ((G.uncolored χ).card - (G.uncolored (localCol x hsub col₁)).card) ∨
      (G.uncolored χ).card ≤ 18 * (extractUFans3Prefix idMap₁ cCfg.m).toFinset.card := by
    rw [huncol_eq1, hfans_fin, card_ofUComponents_eq hufan1]
    rcases hprog1 with h1 | h2
    · exact Or.inl ((ceilDiv_le_iff (by omega : 1 ≤ 18)).mp h1)
    · exact Or.inr ((ceilDiv_le_iff (by omega : 1 ≤ 18)).mp h2)
  sep_step
  dsimp only [cor44CufPhaseCost, extractUFans3Cost, cCfg, extendColCfg, ColoringCfg.ofScratch]
  rw [hG_edges_card, hG_uncol_eq]
  push_cast
  have h1 : (cufCfg.constCuf : ℤ) * (↑m' + ↑ΔH * ↑(H.uncolored (colOfList x.es.length x.col)).card + 1) =
      (cufCfg.constCuf : ℤ) * (↑x.sub.length + ↑x.graph.maxDeg * ↑(x.graph.uncolored (colOfList x.es.length x.col)).card + 1) := rfl
  omega

end VizingDet.Prog
