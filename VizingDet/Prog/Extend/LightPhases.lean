module

public import VizingDet.Prog.Extend.SplitPhases

/-!
# Light-Child Execution Wrappers (`Extend-Coloring`)

Two straight-line 3-call wrapper procedures called before and after each recursive light-child
call inside `extendProg`'s light-child loop:

1. `extLoadLight`: unpacks a light child's 4-word edge slice from `lightEdges + 4 * eOff` into
   `tmpEdges`, initializes shrunk `(subColoringDS, ufan3DS)` via `extBuildSubDS` reusing the
   parent's cleared backing arrays (headers in `metaBuf[0..10]`), and zeroes `tmpEdges[0..3*mSub-1]`.
2. `extFinishLight`: decodes and writes the light child's returned colors back into `parentPhi`
   via `extWriteBackLight`, then clears both structures (`subColClear`, `u3Clear`).

Both run in `O(mSub + 1)` oracle steps and keep the parent's pool layout intact.
-/

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

@[expose] public section

/-! ### 1. `extLoadLight`: unpack light child edges, build DS, zero `tmpEdges` -/

/-- Load one light child `(mSub, uSub)` at offsets `(eOff, fOff)` into shrunk `(cH, uH)` and
restore `tmpEdges[0 .. 3 * mSub - 1]` to zero. -/
wram_def extLoadLight (fUnpack fBuild fZero : ℕ) (cH, uH, pool, m, twoR, mSub, uSub, eOff, fOff) {
  metaBuf := pool + 33 * m
  tmpU := pool + 30 * m
  tmpV := tmpU + mSub
  tmpPhi := tmpV + mSub
  lEdgePtr := pool + 18 * m + 4 * eOff
  lFanPtr := pool + 22 * m + 8 * fOff
  r := fUnpack(mSub, lEdgePtr, tmpU, tmpV, tmpPhi)
  r := fBuild(cH, uH, metaBuf, mSub, twoR, tmpU, tmpV, tmpPhi, lFanPtr, uSub)
  r := fZero(tmpU, 3 * mSub)
  return 0
}

/-- Input bundle for `extLoadLight`. -/
structure ExtLoadLightIn where
  cCfgPar : SubColCfg
  uCfgPar : UFan3Cfg
  GSub : EdgeGraph ℕ ℕ
  χSub : ℕ → Option ℕ
  mSub : ℕ
  twoR : ℕ
  eOff : ℕ
  fOff : ℕ
  edgeSlice : List ℕ
  fanListSub : List (UFan3 ℕ ℕ)

/-- Specification of `extLoadLight`. -/
def extLoadLightSpec (w : ℕ) : OSpec DictState ExtLoadLightIn where
  pre := fun q args ds =>
    let cSub := subColCfgShrink q.cCfgPar q.mSub q.twoR
    let uSub := ufan3CfgShrink q.uCfgPar q.mSub q.twoR
    ⨆ (cH : ℕ) (uH : ℕ) (pool : ℕ),
      ⌜args = [cH, uH, pool, q.cCfgPar.m, q.twoR, q.mSub, q.fanListSub.length, q.eOff, q.fOff] ∧
        CfgMatch q.cCfgPar q.uCfgPar ∧
        q.mSub ≤ q.cCfgPar.m ∧ q.twoR ≤ q.cCfgPar.μ ∧
        2 * q.fanListSub.length ≤ q.mSub ∧
        q.GSub.edges = Finset.range q.mSub ∧
        q.GSub.IsPartialColoring q.twoR q.χSub ∧
        q.edgeSlice.length = 4 * q.mSub ∧
        (∀ loc < q.mSub,
          q.edgeSlice.getD (4 * loc + 1) 0 < q.cCfgPar.n ∧
          q.edgeSlice.getD (4 * loc + 2) 0 < q.cCfgPar.n ∧
          q.GSub.ends loc = s(q.edgeSlice.getD (4 * loc + 1) 0, q.edgeSlice.getD (4 * loc + 2) 0) ∧
          q.edgeSlice.getD (4 * loc + 3) 0 = (q.χSub loc).getD 0) ∧
        q.fanListSub.Nodup ∧
        IsSeparable q.GSub q.twoR q.χSub q.fanListSub.toFinset ∧
        SubColWordOk w q.cCfgPar ∧ UFan3WordOk w q.uCfgPar ∧
        16 * q.cCfgPar.m ≤ q.cCfgPar.dictK ∧
        subColReadyState q.cCfgPar.dictH q.cCfgPar.dictK ds ∧
        ufan3ReadyState q.uCfgPar.dictH q.uCfgPar.dictK ds ∧
        SubDictColorsFit q.cCfgPar.μ ds ∧
        SubDictKeysFit q.cCfgPar.n ds ∧
        2 ≤ q.cCfgPar.m ∧
        q.eOff + q.mSub ≤ q.cCfgPar.m ∧
        8 * (q.fOff + q.fanListSub.length) ≤ 4 * q.cCfgPar.m ∧
        100 * q.cCfgPar.m + 100 < 2 ^ w ∧
        pool + 49 * q.cCfgPar.m < 2 ^ w⌝ *
      Assn.list (pool + 33 * q.cCfgPar.m) (parentMetaHeader q.cCfgPar q.uCfgPar) *
      Assn.free cH 7 *
      Assn.free cSub.uArr cSub.m * Assn.free cSub.vArr cSub.m * Assn.free cSub.phiArr cSub.m *
      Assn.free uH 9 *
      Assn.free uSub.recBase (9 * uSub.m) * Assn.free uSub.freeIdBase uSub.m *
      Assn.free uSub.edgeOwnerBase uSub.m * Assn.free uSub.activeFansBase (2 * uSub.m + 2) *
      Assn.free (pool + 30 * q.cCfgPar.m) (3 * q.mSub) *
      Assn.list (pool + 18 * q.cCfgPar.m + 4 * q.eOff) q.edgeSlice *
      Assn.list (pool + 22 * q.cCfgPar.m + 8 * q.fOff) (flatFans q.fanListSub)
  post := fun q args ds r ds' =>
    let cSub := subColCfgShrink q.cCfgPar q.mSub q.twoR
    let uSub := ufan3CfgShrink q.uCfgPar q.mSub q.twoR
    ⨆ (cH : ℕ) (uH : ℕ) (pool : ℕ) (idMap' : ℕ → Option (UFan3 ℕ ℕ)),
      ⌜args = [cH, uH, pool, q.cCfgPar.m, q.twoR, q.mSub, q.fanListSub.length, q.eOff, q.fOff] ∧
        r = 0 ∧
        DictPreservesMeta ds ds' ∧
        (DictTag2Empty ds → DictTag2Empty ds')⌝ *
      Assn.list (pool + 33 * q.cCfgPar.m) (parentMetaHeader q.cCfgPar q.uCfgPar) *
      subColoringDS w cH cSub q.GSub q.χSub ds' *
      ufan3DS w uH uSub q.GSub q.fanListSub.toFinset idMap' ds' *
      Assn.free (pool + 30 * q.cCfgPar.m) (3 * q.mSub) *
      Assn.list (pool + 18 * q.cCfgPar.m + 4 * q.eOff) q.edgeSlice *
      Assn.list (pool + 22 * q.cCfgPar.m + 8 * q.fOff) (flatFans q.fanListSub)

theorem extLoadLight_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fUnpack fBuild fZero : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extLoadLight fUnpack fBuild fZero))
    (isPriv : ℕ → Bool)
    (hUnpack : OMeets (rdictOracle w dp isPriv) w p fUnpack
      (((extUnpackLightEdgesSpec w).withCost fun x _ => 75 * x.1 + 35).toOSpec DictState))
    (hBuild : OMeets (rdictOracle w dp isPriv) w p fBuild
      ((extBuildSubDSSpec w).withCost fun x _ => 130 * x.1.m + 1480 * x.2.2.2.2.2.2.2.1.length + 460))
    (hZero : OMeets (rdictOracle w dp isPriv) w p fZero
      ((arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extLoadLightSpec w).withCost fun q _ => 1050 * q.mSub + 700) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter q with hmatch hmLe hmuLe h2u hGEdges hGCol hsLen hsEq hnd hSep
    hCW hUW hCap hSubR hU3R hFit hKFit hm2 heOffB hfOffB hmW hpoolW
  let cSub := subColCfgShrink q.cCfgPar q.mSub q.twoR
  let uSub := ufan3CfgShrink q.uCfgPar q.mSub q.twoR
  have hmatchSub : CfgMatch cSub uSub := CfgMatch.shrink hmatch q.mSub q.twoR
  have hCWSub : SubColWordOk w cSub := subColWordOk_shrink hCW hmLe hmuLe
  have hUWSub : UFan3WordOk w uSub := ufan3WordOk_shrink hUW (by rw [hmatch.2.1]; exact hmLe) (by rw [hmatch.2.2.1]; exact hmuLe)
  have hFitSub : SubDictColorsFit cSub.μ ds := subDictColorsFit_mono hmuLe hFit
  have hKFitSub : SubDictKeysFit cSub.n ds := hKFit
  have hCapSub : 16 * cSub.m ≤ cSub.dictK := by dsimp [cSub, subColCfgShrink]; omega
  have hParMeta : parentMetaHeader (subColCfgShrink cSub q.cCfgPar.m q.cCfgPar.μ)
      (ufan3CfgShrink uSub q.cCfgPar.m q.cCfgPar.μ) =
      parentMetaHeader q.cCfgPar q.uCfgPar := by
    simp [parentMetaHeader, subColCfgShrink, ufan3CfgShrink, cSub, uSub]
  -- Split `Assn.free (pool + 30 * m) (3 * mSub)` into 3 blocks of length `mSub`
  sep_apply (show Assn.free (pool + 30 * q.cCfgPar.m) (3 * q.mSub) =
      Assn.free (pool + 30 * q.cCfgPar.m) q.mSub *
      Assn.free (pool + 30 * q.cCfgPar.m + q.mSub) q.mSub *
      Assn.free (pool + 30 * q.cCfgPar.m + q.mSub + q.mSub) q.mSub by
    have h1 := free_split_exact (pool + 30 * q.cCfgPar.m) q.mSub (2 * q.mSub)
    have h2 := free_split_exact (pool + 30 * q.cCfgPar.m + q.mSub) q.mSub q.mSub
    have h3 : q.mSub + 2 * q.mSub = 3 * q.mSub := by omega
    have h4 : q.mSub + q.mSub = 2 * q.mSub := by omega
    rw [← h3, h1, ← h4, h2]; ac_rfl)
  sep_step; subst hmetaBuf
  sep_step; subst htmpU
  sep_step; subst htmpV
  sep_step; subst htmpPhi
  sep_step; subst hlEdgePtr
  sep_step; subst hlFanPtr
  sep_step from (q.mSub, q.edgeSlice) with huL hvL hpL hEqOut
  have huL' : uOut.length = cSub.m := huL
  have hvL' : vOut.length = cSub.m := hvL
  have hpL' : phiOut.length = cSub.m := hpL
  have hGEdges' : q.GSub.edges = Finset.range cSub.m := hGEdges
  have hGCol' : q.GSub.IsPartialColoring cSub.μ q.χSub := hGCol
  have hSep' : IsSeparable q.GSub cSub.μ q.χSub q.fanListSub.toFinset := hSep
  have hSubR' : subColReadyState cSub.dictH cSub.dictK ds := hSubR
  have hU3R' : ufan3ReadyState uSub.dictH uSub.dictK ds := hU3R
  have hEndsEq : ∀ e < cSub.m,
      uOut.getD e 0 < cSub.n ∧ vOut.getD e 0 < cSub.n ∧
      q.GSub.ends e = s(uOut.getD e 0, vOut.getD e 0) ∧
      phiOut.getD e 0 = (q.χSub e).getD 0 := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := hEqOut e he
    obtain ⟨hn1, hn2, hend, hphi⟩ := hsEq e he
    rw [h1, h2, h3]; exact ⟨hn1, hn2, hend, hphi⟩
  sep_apply (show Assn.list (pool + 33 * q.cCfgPar.m) (parentMetaHeader q.cCfgPar q.uCfgPar) =
      Assn.list (pool + 33 * q.cCfgPar.m)
        (parentMetaHeader (subColCfgShrink cSub q.cCfgPar.m q.cCfgPar.μ)
          (ufan3CfgShrink uSub q.cCfgPar.m q.cCfgPar.μ)) by
    rw [hParMeta])
  sep_step from (cSub, uSub, q.GSub, q.χSub, uOut, vOut, phiOut, q.fanListSub, q.cCfgPar.m, q.cCfgPar.μ)
    with hMeta hTag2
  sep_apply (show Assn.list (pool + 33 * q.cCfgPar.m)
        (parentMetaHeader (subColCfgShrink cSub q.cCfgPar.m q.cCfgPar.μ)
          (ufan3CfgShrink uSub q.cCfgPar.m q.cCfgPar.μ)) =
      Assn.list (pool + 33 * q.cCfgPar.m) (parentMetaHeader q.cCfgPar q.uCfgPar) by
    rw [hParMeta])
  -- Concatenate `uOut ++ vOut ++ phiOut` and zero with one `ds9ArrZero` call
  let tmpAll : List ℕ := uOut ++ vOut ++ phiOut
  have htmpAllLen : tmpAll.length = 3 * q.mSub := by simp [tmpAll, huL, hvL, hpL]; omega
  sep_apply (show Assn.list (pool + 30 * q.cCfgPar.m) uOut *
      Assn.list (pool + 30 * q.cCfgPar.m + q.mSub) vOut *
      Assn.list (pool + 30 * q.cCfgPar.m + q.mSub + q.mSub) phiOut =
      Assn.list (pool + 30 * q.cCfgPar.m) tmpAll by
    simp only [tmpAll, Assn.list_append, List.length_append, huL, hvL]
    have ha : pool + 30 * q.cCfgPar.m + (q.mSub + q.mSub) =
        pool + 30 * q.cCfgPar.m + q.mSub + q.mSub := by omega
    rw [ha])
  sep_step from tmpAll
  rw [htmpAllLen]
  sep_step

/-! ### 2. `extFinishLight`: write back decoded colors and clear shrunk DS -/

/-- Write a light child's returned colors back into `parentPhi` (`extWriteBackLight`) and clear
both shrunk data structures (`subColClear`, `u3Clear`). -/
wram_def extFinishLight (fWB fSubClr fU3Clr : ℕ) (cH, uH, pool, m, kSub, twoR, mSub, eOff) {
  lEdgePtr := pool + 18 * m + 4 * eOff
  parentPhi := pool + 8 * m
  r := fWB(cH, mSub, kSub, twoR, lEdgePtr, parentPhi)
  r := fSubClr(cH)
  r := fU3Clr(uH)
  return 0
}

/-- Input bundle for `extFinishLight`. -/
structure ExtFinishLightIn where
  cCfg : SubColCfg
  uCfg : UFan3Cfg
  GSub : EdgeGraph ℕ ℕ
  χSub : ℕ → Option ℕ
  idMap : ℕ → Option (UFan3 ℕ ℕ)
  E_k : Finset ℕ
  B : EdgeBij E_k cCfg.m
  edgeSlice : List ℕ
  parentPhiIn : List ℕ
  m : ℕ
  μ : ℕ
  η : ℕ
  kSub : ℕ
  eOff : ℕ

/-- Specification of `extFinishLight`. -/
def extFinishLightSpec (w : ℕ) : OSpec DictState ExtFinishLightIn where
  pre := fun q args ds =>
    let twoR := 2 * blockSize q.μ q.η
    ⨆ (cH : ℕ) (uH : ℕ) (pool : ℕ),
      ⌜args = [cH, uH, pool, q.m, q.kSub, twoR, q.cCfg.m, q.eOff] ∧
        CfgMatch q.cCfg q.uCfg ∧
        q.cCfg.μ = twoR ∧
        10 ≤ q.η ∧ 10 * q.η < q.μ ∧ q.kSub < q.η ∧
        q.E_k ⊆ Finset.range q.m ∧
        q.edgeSlice.length = 4 * q.cCfg.m ∧
        (∀ loc < q.cCfg.m, q.edgeSlice.getD (4 * loc) 0 = q.B.toOrig loc) ∧
        q.parentPhiIn.length = q.m ∧
        q.eOff + q.cCfg.m ≤ q.m ∧
        100 * q.m + 100 < 2 ^ w ∧ q.μ + 1 < 2 ^ w ∧ (10 * q.η + 1) ^ 2 + 100 < 2 ^ w ∧
        pool + 49 * q.m < 2 ^ w⌝ *
      subColoringDS w cH q.cCfg q.GSub q.χSub ds *
      ufan3DS w uH q.uCfg q.GSub ∅ q.idMap ds *
      Assn.list (pool + 18 * q.m + 4 * q.eOff) q.edgeSlice *
      Assn.list (pool + 8 * q.m) q.parentPhiIn
  post := fun q args ds r ds' =>
    let twoR := 2 * blockSize q.μ q.η
    ⨆ (cH : ℕ) (uH : ℕ) (pool : ℕ) (parentPhiOut : List ℕ),
      ⌜args = [cH, uH, pool, q.m, q.kSub, twoR, q.cCfg.m, q.eOff] ∧
        r = 0 ∧
        parentPhiOut.length = q.m ∧
        (∀ e ∈ q.E_k,
          parentPhiOut.getD e 0 = decodeOptColor q.μ q.η q.kSub (q.χSub (q.B.toLocal e))) ∧
        (∀ e < q.m, e ∉ q.E_k → parentPhiOut.getD e 0 = q.parentPhiIn.getD e 0) ∧
        subColReadyState q.cCfg.dictH q.cCfg.dictK ds' ∧
        ufan3ReadyState q.uCfg.dictH q.uCfg.dictK ds' ∧
        DictPreservesMeta ds ds' ∧
        (DictTag2Empty ds → DictTag2Empty ds')⌝ *
      Assn.free cH 7 *
      Assn.free q.cCfg.uArr q.cCfg.m * Assn.free q.cCfg.vArr q.cCfg.m * Assn.free q.cCfg.phiArr q.cCfg.m *
      Assn.free uH 9 *
      Assn.free q.uCfg.recBase (9 * q.uCfg.m) * Assn.free q.uCfg.freeIdBase q.uCfg.m *
      Assn.free q.uCfg.edgeOwnerBase q.uCfg.m * Assn.free q.uCfg.activeFansBase (2 * q.uCfg.m + 2) *
      Assn.list (pool + 18 * q.m + 4 * q.eOff) q.edgeSlice *
      Assn.list (pool + 8 * q.m) parentPhiOut

theorem extFinishLight_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fWB fSubClr fU3Clr : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extFinishLight fWB fSubClr fU3Clr))
    (isPriv : ℕ → Bool)
    (hWB : OMeets (rdictOracle w dp isPriv) w p fWB
      (((extWriteBackLightSpec w).withCost fun x _ => 95 * x.cfg.m + 60).toOSpec DictState))
    (hSubClr : OMeets (rdictOracle w dp isPriv) w p fSubClr
      ((subColClearSpec w).withCost fun x _ => 150 * x.1.m + 260))
    (hU3Clr : OMeets (rdictOracle w dp isPriv) w p fU3Clr
      ((u3ClearSpec w).withCost fun x _ => 480 * x.1.m + 450)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extFinishLightSpec w).withCost fun q _ => 760 * q.cCfg.m + 900) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter q with hmatch hcfgμ hη hμ hkSub hEsub hsLen hsOrig hpLen heOffB hmW hμW hηW hpoolW
  have hη2W : q.η + 2 < 2 ^ w := by nlinarith
  have hmEq : q.uCfg.m = q.cCfg.m := hmatch.2.1
  sep_step; subst hlEdgePtr
  sep_step; subst hparentPhi
  sep_step from (ExtWriteBackInput.mk q.cCfg q.GSub q.χSub ds q.E_k q.B q.edgeSlice q.parentPhiIn
      q.m q.μ q.η q.kSub) with hpOutL hwbIn hwbOut
  sep_step from (q.cCfg, q.GSub, q.χSub) with hNonPhi hSubReady
  sep_apply ufan3DS_of_preservesNonPhi hNonPhi
  sep_step from (q.uCfg, q.GSub, ∅, q.idMap) with hNonPsi hU3Ready
  have hPres : DictPreservesMeta ds ds_2 :=
    (DictPreservesMeta.of_preservesNonPhi hNonPhi).trans
      (DictPreservesMeta.of_preservesNonPsi hNonPsi)
  have hSubReady2 : subColReadyState q.cCfg.dictH q.cCfg.dictK ds_2 :=
    subColReadyState_of_nonPsi hNonPsi hSubReady
  have hTag2Imp : DictTag2Empty ds → DictTag2Empty ds_2 := fun h2 =>
    DictTag2Empty.of_preservesNonPsi hNonPsi (DictTag2Empty.of_preservesNonPhi hNonPhi h2)
  sep_step

end

end VizingDet.Prog
