module

public import VizingDet.Prog.Extend.CombineHeavy
public import VizingDet.Sec8.UFan3Delete

/-!
# Split-Phase Composed Procedures (`Extend-Coloring`)

Composes the low-level splitting procedures (`Extract`, `Classify`, `PickHeavy`, `BuildSwap`,
`PackEdges`, `PackFans`) into three straight-line procedures called directly by `extendProg`
immediately after `Sparsify-Types`:

1. `extSplitA`: snapshots parent headers into `metaBuf[0..10]`, extracts edges and u-fans from
   `(subColoringDS, ufan3DS)`, clears both structures (`subColClear`, `u3Clear`), and runs
   `extClassifyFans`.
2. `extSplitB`: runs `extClassifyEdges`, `extFindHeavy`, `extComputeOffsets`, and `extBuildSwapA`,
   recording `[kStar, mStar, uStar, tLight, s]` in `metaBuf[11..15]`.
3. `extSplitC`: runs `extBuildSwapB`, `extPackLightEdges`, `extPackFans`, and zeroes `etaScr[0..5η-1]`.

Each procedure has at most 6 calls, runs in `O(m + η + 1)` oracle steps, and uses only the
caller's `pool[0 .. 49 * m - 1]` and `etaScr[0 .. 5 * η - 1]` scratch regions.
-/

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

@[expose] public section

/-! ### Helper lemmas for `Assn.free` and `Assn.list` splitting/joining -/

theorem free_split_exact (a n₁ n₂ : ℕ) :
    Assn.free a (n₁ + n₂) = Assn.free a n₁ * Assn.free (a + n₁) n₂ := by
  have h := free_split_le a (show n₁ ≤ n₁ + n₂ by omega)
  rwa [Nat.add_sub_cancel_left] at h

theorem list_append_eq {a : ℕ} (xs ys : List ℕ) :
    Assn.list a (xs ++ ys) = Assn.list a xs * Assn.list (a + xs.length) ys :=
  Assn.list_append a xs ys

theorem subColReadyState_of_nonPsi {D K : ℕ} {ds ds' : DictState}
    (h : DictPreservesNonPsi ds ds') (hR : subColReadyState D K ds) :
    subColReadyState D K ds' :=
  ⟨by rw [← h (3, 0) (by decide)]; exact hR.1,
   by rw [← h (3, 1) (by decide)]; exact hR.2.1,
   fun k hk => by rw [← h k (by omega)]; exact hR.2.2 k hk⟩

theorem subDictColorsFit_of_meta {μ : ℕ} {ds ds' : DictState}
    (h : DictPreservesMeta ds ds') (hF : SubDictColorsFit μ ds) :
    SubDictColorsFit μ ds' := fun κB hsome => by
  rw [h.eq_colors] at hsome
  exact hF κB hsome

theorem subDictKeysFit_of_meta {n : ℕ} {ds ds' : DictState}
    (h : DictPreservesMeta ds ds') (hK : SubDictKeysFit n ds) :
    SubDictKeysFit n ds' :=
  hK.of_eq_keys (h keyDictKeys (by decide))

/-! ### 1. `extSplitA`: snapshot, extract, clear, and classify u-fans -/

/-- Phase A of splitting after `Sparsify-Types`: snapshot headers, extract edges and u-fans,
clear both structures (see `README.md`, "Space"), and classify u-fans into `edgeSub` and `fanCnt`. Returns
`lam = |Ũ|`. -/
wram_def extSplitA (fSaveH fExtE fExtF fSubClr fU3Clr fClsF : ℕ) (cH, uH, eta, pool, etaScr) {
  m := mem[cH + 1]
  mu := mem[cH + 2]
  twoR := 2 * (mu / (2 * eta))
  r := fSaveH(cH, uH, pool + 33 * m)
  r := fExtE(cH, pool + 6 * m, pool + 7 * m, pool + 8 * m)
  lam := fExtF(uH, pool + 30 * m, pool + 33 * m + 16, pool + 9 * m)
  r := fSubClr(cH)
  r := fU3Clr(uH)
  r := fClsF(lam, twoR, pool + 9 * m, pool + 13 * m, etaScr)
  return lam
}

/-- Input bundle for `extSplitA`. -/
structure ExtSplitAIn where
  cCfg : SubColCfg
  uCfg : UFan3Cfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  U : Finset (UFan3 ℕ ℕ)
  η : ℕ
  sp : SparsifyResult ℕ ℕ η
  K₁ : ℕ
  idMap : ℕ → Option (UFan3 ℕ ℕ)

/-- Output bundle for `extSplitA` (bundled to avoid deep `iSup` chains). -/
structure ExtSplitAOut where
  uL : List ℕ
  vL : List ℕ
  phiL : List ℕ
  fanList : List (UFan3 ℕ ℕ)
  edgeSubL : List ℕ
  fanCntL : List ℕ

/-- Specification of `extSplitA`. -/
def extSplitASpec (w : ℕ) : OSpec DictState ExtSplitAIn where
  pre := fun q args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (pool : ℕ) (etaScr : ℕ),
      ⌜args = [cH, uH, q.η, pool, etaScr] ∧
        CfgMatch q.cCfg q.uCfg ∧
        10 ≤ q.η ∧ 10 * q.η < q.cCfg.μ ∧
        q.sp.colorSets = (fun k : Fin q.η => colorPairBlock q.cCfg.μ q.η (k.val + 1)) ∧
        SparsifyPost q.G q.cCfg.μ q.χ q.U q.η q.sp q.K₁ ∧
        2 ≤ q.cCfg.m ∧
        DictTag2Empty ds ∧
        100 * q.cCfg.m + 100 < 2 ^ w ∧ q.cCfg.μ + 1 < 2 ^ w ∧
        (10 * q.η + 1) ^ 2 + 100 < 2 ^ w ∧
        pool + 49 * q.cCfg.m < 2 ^ w ∧ etaScr + 5 * q.η < 2 ^ w⌝ *
      subColoringDS w cH q.cCfg q.G q.sp.coloring ds *
      ufan3DS w uH q.uCfg q.G q.sp.ufans q.idMap ds *
      Assn.free (pool + 6 * q.cCfg.m) q.cCfg.m *
      Assn.free (pool + 7 * q.cCfg.m) q.cCfg.m *
      Assn.free (pool + 8 * q.cCfg.m) q.cCfg.m *
      Assn.free (pool + 9 * q.cCfg.m) (4 * q.cCfg.m) *
      Assn.free (pool + 13 * q.cCfg.m) q.cCfg.m *
      Assn.free (pool + 30 * q.cCfg.m) q.cCfg.m *
      Assn.free (pool + 33 * q.cCfg.m) 11 *
      Assn.free (pool + 33 * q.cCfg.m + 16) 9 *
      Assn.free etaScr q.η
  post := fun q args ds lamRet ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (pool : ℕ) (etaScr : ℕ) (out : ExtSplitAOut),
      let clsIn : ExtClassifyInput :=
        ⟨q.G, q.cCfg.m, q.cCfg.μ, q.χ, q.U, q.η, q.K₁, q.sp, out.phiL, out.fanList⟩
      ⌜args = [cH, uH, q.η, pool, etaScr] ∧
        lamRet = out.fanList.length ∧
        SubColGraphInv q.cCfg q.G out.uL out.vL ∧
        out.phiL.length = q.cCfg.m ∧
        (∀ e < q.cCfg.m, out.phiL.getD e 0 = (q.sp.coloring e).getD 0) ∧
        out.fanList.Nodup ∧ out.fanList.toFinset = q.sp.ufans ∧
        2 * out.fanList.length ≤ q.cCfg.m ∧
        ExtClassifyFansPost clsIn out.edgeSubL out.fanCntL ∧
        SubColWordOk w q.cCfg ∧ UFan3WordOk w q.uCfg ∧
        16 * q.cCfg.m ≤ q.cCfg.dictK ∧
        subColReadyState q.cCfg.dictH q.cCfg.dictK ds' ∧
        ufan3ReadyState q.uCfg.dictH q.uCfg.dictK ds' ∧
        SubDictColorsFit q.cCfg.μ ds' ∧
        SubDictKeysFit q.cCfg.n ds' ∧
        DictTag2Empty ds' ∧ DictPreservesMeta ds ds'⌝ *
      Assn.free cH 7 *
      Assn.free q.cCfg.uArr q.cCfg.m * Assn.free q.cCfg.vArr q.cCfg.m * Assn.free q.cCfg.phiArr q.cCfg.m *
      Assn.free uH 9 *
      Assn.free q.uCfg.recBase (9 * q.uCfg.m) * Assn.free q.uCfg.freeIdBase q.uCfg.m *
      Assn.free q.uCfg.edgeOwnerBase q.uCfg.m * Assn.free q.uCfg.activeFansBase (2 * q.uCfg.m + 2) *
      Assn.list (pool + 6 * q.cCfg.m) out.uL *
      Assn.list (pool + 7 * q.cCfg.m) out.vL *
      Assn.list (pool + 8 * q.cCfg.m) out.phiL *
      Assn.list (pool + 9 * q.cCfg.m) (flatFans out.fanList) *
      Assn.free (pool + 9 * q.cCfg.m + 8 * out.fanList.length) (4 * q.cCfg.m - 8 * out.fanList.length) *
      Assn.list (pool + 13 * q.cCfg.m) out.edgeSubL *
      Assn.free (pool + 30 * q.cCfg.m) q.cCfg.m *
      Assn.list (pool + 33 * q.cCfg.m) (parentMetaHeader q.cCfg q.uCfg) *
      Assn.free (pool + 33 * q.cCfg.m + 16) 9 *
      Assn.list etaScr out.fanCntL

set_option maxHeartbeats 350000 in
theorem extSplitA_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fSaveH fExtE fExtF fSubClr fU3Clr fClsF : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extSplitA fSaveH fExtE fExtF fSubClr fU3Clr fClsF))
    (isPriv : ℕ → Bool)
    (hSaveH : OMeets (rdictOracle w dp isPriv) w p fSaveH
      (((extSaveHeadersSpec w).withCost fun _ _ => 170).toOSpec DictState))
    (hExtE : OMeets (rdictOracle w dp isPriv) w p fExtE
      (((extExtractEdgesSpec w).withCost fun x _ => 65 * x.1.m + 75).toOSpec DictState))
    (hExtF : OMeets (rdictOracle w dp isPriv) w p fExtF
      (((extExtractFansSpec w).withCost fun x _ => 320 * x.2.2.1.card + 280).toOSpec DictState))
    (hSubClr : OMeets (rdictOracle w dp isPriv) w p fSubClr
      ((subColClearSpec w).withCost fun x _ => 150 * x.1.m + 260))
    (hU3Clr : OMeets (rdictOracle w dp isPriv) w p fU3Clr
      ((u3ClearSpec w).withCost fun x _ => 480 * x.1.m + 450))
    (hClsF : OMeets (rdictOracle w dp isPriv) w p fClsF
      (((extClassifyFansSpec w).withCost fun x _ => 110 * x.fanList.length + 35).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extSplitASpec w).withCost fun q _ => 1100 * q.cCfg.m + 2000) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter q with hmatch hη hμ hcs hsp hm2 htag2 hmW hμW hηW hpoolW hetaW
  -- Extract invariants from subColoringDS and ufan3DS
  sep_apply subColoringDS_eq w cH q.cCfg q.G q.sp.coloring ds
  have hGraph : SubColGraphInv q.cCfg q.G uL vL := h
  have hState : SubColStateInv q.cCfg q.G q.sp.coloring phiL ds := h_1
  have hCW : SubColWordOk w q.cCfg := h_2
  have hCapGe : 16 * q.cCfg.m ≤ q.cCfg.dictK := hState.dictCap_ge
  have hFit0 : SubDictColorsFit q.cCfg.μ ds := hState.dictColorsFit
  have hKFit0 : SubDictKeysFit q.cCfg.n ds := hState.dictKeysFit
  sep_step; dsimp [SubColCfg.header] at hm; subst hm
  sep_step; dsimp [SubColCfg.header] at hmu; subst hmu
  sep_apply subColoringDS_intro hGraph hState hCW
  sep_apply ufan3DS_eq w uH q.uCfg q.G q.sp.ufans q.idMap ds
  have hUInv := h_3; have hUW : UFan3WordOk w q.uCfg := h_4
  sep_apply ufan3DS_intro hUInv hUW
  have htwoR_eq : 2 * (q.cCfg.μ / (2 * q.η)) = 2 * blockSize q.cCfg.μ q.η := rfl
  have h2U_le : 2 * q.sp.ufans.card ≤ q.cCfg.m :=
    two_mul_ufans_le_m hGraph.edges_eq hsp.2.2.1
  have hη_lt : 2 * q.η < 2 ^ w := by nlinarith
  have h2r_lt : 2 * (q.cCfg.μ / (2 * q.η)) < 2 ^ w := by
    have := activeColors_le q.cCfg.μ q.η; rw [activeColors_eq_mul_twoR] at this
    change q.η * (2 * (q.cCfg.μ / (2 * q.η))) ≤ q.cCfg.μ at this; nlinarith
  sep_step; rw [htwoR_eq] at htwoR; subst htwoR
  sep_step from (q.cCfg, q.uCfg, q.G, q.sp.coloring, q.sp.ufans, q.idMap, ds)
  sep_step from (q.cCfg, q.G, q.sp.coloring, ds) with hGOut hphiOutL hphiOutEq
  have hmEq : q.uCfg.m = q.cCfg.m := hmatch.2.1
  sep_apply (show Assn.free (pool + 30 * q.cCfg.m) q.cCfg.m = Assn.free (pool + 30 * q.cCfg.m) q.uCfg.m by
    rw [hmEq])
  sep_apply (show Assn.free (pool + 9 * q.cCfg.m) (4 * q.cCfg.m) = Assn.free (pool + 9 * q.cCfg.m) (4 * q.uCfg.m) by
    rw [hmEq])
  sep_step from (q.uCfg, q.G, q.sp.ufans, q.idMap, ds) with hfl_nd hfl_fin
  sep_apply (show Assn.free (pool + 30 * q.cCfg.m) q.uCfg.m = Assn.free (pool + 30 * q.cCfg.m) q.cCfg.m by
    rw [hmEq])
  sep_apply (show Assn.free (pool + 9 * q.cCfg.m + 8 * fanList.length) (4 * q.uCfg.m - 8 * fanList.length) =
      Assn.free (pool + 9 * q.cCfg.m + 8 * fanList.length) (4 * q.cCfg.m - 8 * fanList.length) by
    rw [hmEq])
  have hfl_len : fanList.length = q.sp.ufans.card := by
    rw [← List.toFinset_card_of_nodup hfl_nd, hfl_fin]
  have h2fl_le : 2 * fanList.length ≤ q.cCfg.m := by omega
  sep_step from (q.cCfg, q.G, q.sp.coloring) with hNonPhi hSubReady
  -- Transport `ufan3DS` across `subColClear` via `DictPreservesNonPhi`
  have hPres1 : DictPreservesMeta ds ds_1 := DictPreservesMeta.of_preservesNonPhi hNonPhi
  have hTag2_1 : DictTag2Empty ds_1 := DictTag2Empty.of_preservesNonPhi hNonPhi htag2
  sep_apply ufan3DS_of_preservesNonPhi hNonPhi
  sep_step from (q.uCfg, q.G, q.sp.ufans, q.idMap) with hNonPsi hU3Ready
  have hPres2 : DictPreservesMeta ds_1 ds_2 := DictPreservesMeta.of_preservesNonPsi hNonPsi
  have hPresAll : DictPreservesMeta ds ds_2 := hPres1.trans hPres2
  have hTag2_2 : DictTag2Empty ds_2 := DictTag2Empty.of_preservesNonPsi hNonPsi hTag2_1
  have hSubReady2 : subColReadyState q.cCfg.dictH q.cCfg.dictK ds_2 :=
    subColReadyState_of_nonPsi hNonPsi hSubReady
  have hFit2 : SubDictColorsFit q.cCfg.μ ds_2 := subDictColorsFit_of_meta hPresAll hFit0
  have hKFit2 : SubDictKeysFit q.cCfg.n ds_2 := subDictKeysFit_of_meta hPresAll hKFit0
  have hGEdges : q.G.edges = Finset.range q.cCfg.m := hGraph.edges_eq
  sep_step from (ExtClassifyInput.mk q.G q.cCfg.m q.cCfg.μ q.χ q.U q.η q.K₁ q.sp phiL_1 fanList)
    with hClsFansPost
  sep_step
  sep_exists cH, uH, pool, etaScr, ⟨uL_1, vL_1, phiL_1, fanList, edgeSubL, fanCntL⟩

/-! ### 2a. `extSplitB1`: classify edges and pick heaviest non-empty subproblem `kStar` -/

/-- Phase B1 of splitting: classify edges (`extClassifyEdges`) and pick heaviest non-empty
subproblem `kStar` (`extFindHeavy`). Returns `kStar`. -/
wram_def extSplitB1 (fClsE fFindH : ℕ) (m, mu, eta, pool, etaScr) {
  twoR := 2 * (mu / (2 * eta))
  q := eta * twoR
  r := fClsE(m, twoR, q, pool + 8 * m, pool + 13 * m, etaScr + eta)
  kStar := fFindH(eta, etaScr, etaScr + eta)
  return kStar
}

/-- Input bundle for `extSplitB1`. -/
structure ExtSplitB1In where
  cls : ExtClassifyInput
  edgeSubIn : List ℕ
  fanCntL : List ℕ

/-- Named postcondition predicate of `extSplitB1`. -/
def ExtSplitB1Post (q : ExtSplitB1In) (edgeSubL edgeCntL : List ℕ) (kStar : ℕ) : Prop :=
  ExtClassifyEdgesPost q.cls edgeSubL edgeCntL ∧
  edgeCntL.sum ≤ q.cls.m ∧
  kStar < q.cls.η ∧ 0 < q.fanCntL.getD kStar 0 ∧
  edgeCntL.getD kStar 0 ≤ q.cls.m ∧
  (∀ k < q.cls.η, 0 < q.fanCntL.getD k 0 → edgeCntL.getD k 0 ≤ edgeCntL.getD kStar 0)

/-- Specification of `extSplitB1`. -/
def extSplitB1Spec (w : ℕ) : OSpec DictState ExtSplitB1In where
  pre := fun q args _ds =>
    ⨆ (pool : ℕ) (etaScr : ℕ),
      ⌜args = [q.cls.m, q.cls.μ, q.cls.η, pool, etaScr] ∧
        q.cls.G.edges = Finset.range q.cls.m ∧
        10 ≤ q.cls.η ∧ 10 * q.cls.η < q.cls.μ ∧
        q.cls.sp.colorSets = (fun k : Fin q.cls.η => colorPairBlock q.cls.μ q.cls.η (k.val + 1)) ∧
        SparsifyPost q.cls.G q.cls.μ q.cls.χ q.cls.U q.cls.η q.cls.sp q.cls.K₁ ∧
        q.cls.phiL.length = q.cls.m ∧
        (∀ e < q.cls.m, q.cls.phiL.getD e 0 = (q.cls.sp.coloring e).getD 0) ∧
        q.cls.fanList.Nodup ∧ q.cls.fanList.toFinset = q.cls.sp.ufans ∧
        0 < q.cls.fanList.length ∧ 2 * q.cls.fanList.length ≤ q.cls.m ∧
        ExtClassifyFansPost q.cls q.edgeSubIn q.fanCntL ∧
        100 * q.cls.m + 100 < 2 ^ w ∧ q.cls.μ + 1 < 2 ^ w ∧
        (10 * q.cls.η + 1) ^ 2 + 100 < 2 ^ w ∧
        pool + 49 * q.cls.m < 2 ^ w ∧ etaScr + 5 * q.cls.η < 2 ^ w⌝ *
      Assn.list (pool + 8 * q.cls.m) q.cls.phiL *
      Assn.list (pool + 13 * q.cls.m) q.edgeSubIn *
      Assn.list etaScr q.fanCntL *
      Assn.free (etaScr + q.cls.η) q.cls.η
  post := fun q args ds kStar ds' =>
    ⨆ (pool : ℕ) (etaScr : ℕ) (edgeSubL : List ℕ) (edgeCntL : List ℕ),
      ⌜args = [q.cls.m, q.cls.μ, q.cls.η, pool, etaScr] ∧
        ds' = ds ∧ ExtSplitB1Post q edgeSubL edgeCntL kStar⌝ *
      Assn.list (pool + 8 * q.cls.m) q.cls.phiL *
      Assn.list (pool + 13 * q.cls.m) edgeSubL *
      Assn.list etaScr q.fanCntL *
      Assn.list (etaScr + q.cls.η) edgeCntL

attribute [local irreducible] ExtSplitB1Post in
theorem extSplitB1_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fClsE fFindH : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extSplitB1 fClsE fFindH))
    (isPriv : ℕ → Bool)
    (hClsE : OMeets (rdictOracle w dp isPriv) w p fClsE
      (((extClassifyEdgesSpec w).withCost fun x _ => 110 * x.1.m + 30).toOSpec DictState))
    (hFindH : OMeets (rdictOracle w dp isPriv) w p fFindH
      (((extFindHeavySpec w).withCost fun x _ => 75 * x.1 + 35).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extSplitB1Spec w).withCost fun q _ => 125 * q.cls.m + 90 * q.cls.η + 120) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter q with hE hη hμ hcs hsp hphiL hphiEq hnd hfin hflPos h2fl hClsF hmW hμW hηW hpoolW hetaW
  obtain ⟨heSubInL, hfCntL, hinvIn, hleIn, hfCntEq⟩ := hClsF
  have hη_lt : 2 * q.cls.η < 2 ^ w := by nlinarith
  have hη2W : q.cls.η + 2 < 2 ^ w := by nlinarith
  have hq_le : q.cls.η * (2 * blockSize q.cls.μ q.cls.η) ≤ q.cls.μ := by
    have := activeColors_le q.cls.μ q.cls.η; rwa [activeColors_eq_mul_twoR] at this
  have htwoR_eq : 2 * (q.cls.μ / (2 * q.cls.η)) = 2 * blockSize q.cls.μ q.cls.η := rfl
  have hfSum : q.fanCntL.sum = q.cls.fanList.length :=
    sum_fanCnt_eq hnd hfin hsp ⟨heSubInL, hfCntL, hinvIn, hleIn, hfCntEq⟩
  have hexPos : ∃ k < q.cls.η, 0 < q.fanCntL.getD k 0 := exists_pos_fanCnt hfCntL (by omega)
  have h2r_lt : 2 * (q.cls.μ / (2 * q.cls.η)) < 2 ^ w := by
    change 2 * blockSize q.cls.μ q.cls.η < 2 ^ w; nlinarith
  sep_step; rw [htwoR_eq] at htwoR; subst htwoR
  sep_step; subst hq_1
  sep_step from (q.cls, q.edgeSubIn) with hClsEPost
  obtain ⟨heSubL, heCntL, hiffE, hleη, heCntEq⟩ := hClsEPost
  have hClsEPost' : ExtClassifyEdgesPost q.cls edgeSubL edgeCntL :=
    ⟨heSubL, heCntL, hiffE, hleη, heCntEq⟩
  have heSumLe : edgeCntL.sum ≤ q.cls.m := sum_edgeCnt_le_m hE hsp hClsEPost'
  have heW : ∀ k < q.cls.η, edgeCntL.getD k 0 + 2 < 2 ^ w := by
    intro k hk
    have h1 : edgeCntL.getD k 0 ≤ edgeCntL.sum := by
      rw [list_sum_eq_fin_sum heCntL]
      exact Finset.single_le_sum (f := fun j : Fin q.cls.η => edgeCntL.getD j.val 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨k, hk⟩ : Fin q.cls.η))
    omega
  sep_step from (q.cls.η, q.fanCntL, edgeCntL) with hkStar huStarPos hmaxK
  have hmStar_eq : edgeCntL.getD kStar 0 = (subEdges q.cls.G q.cls.sp ⟨kStar, hkStar⟩).card :=
    heCntEq ⟨kStar, hkStar⟩
  have hmStar_le : edgeCntL.getD kStar 0 ≤ q.cls.m := by
    rw [hmStar_eq, ← Finset.card_range q.cls.m]
    exact Finset.card_le_card (hE ▸ subEdges_subset_edges hsp.2.2.1 ⟨kStar, hkStar⟩)
  have hPost : ExtSplitB1Post q edgeSubL edgeCntL kStar := by
    unfold ExtSplitB1Post
    exact ⟨hClsEPost', heSumLe, hkStar, huStarPos, hmStar_le, hmaxK⟩
  sep_step

/-! ### 2b. `extSplitB2`: compute light offsets and build `swapA` -/

/-- Phase B2 of splitting: compute light offsets and `lightMeta` (`extComputeOffsets`) and build
`swapA` (`extBuildSwapA`), recording `[kStar, mStar, uStar, tLight]` in `metaBuf[11..14]`.
Returns `s = swapA.length`. -/
wram_def extSplitB2 (fCompOff fSwapA : ℕ) (m, eta, kStar, pool, etaScr) {
  r := fCompOff(eta, kStar, etaScr, etaScr + eta, etaScr + 2 * eta, etaScr + 3 * eta,
    pool + 15 * m, pool + 33 * m + 11)
  mStar := mem[pool + 33 * m + 12]
  s := fSwapA(mStar, kStar, pool + 13 * m, pool + 14 * m, pool)
  return s
}

/-- Input bundle for `extSplitB2`. -/
structure ExtSplitB2In where
  cls : ExtClassifyInput
  edgeSubL : List ℕ
  fanCntL : List ℕ
  edgeCntL : List ℕ
  kStar : ℕ

/-- Output bundle for `extSplitB2`. -/
structure ExtSplitB2Out where
  edgeOffL : List ℕ
  fanOffL : List ℕ
  lightMetaL : List ℕ
  edgeNewIdxL : List ℕ

/-- Named postcondition predicate of `extSplitB2`. -/
def ExtSplitB2Post (q : ExtSplitB2In) (out : ExtSplitB2Out) : Prop :=
  let mStar := q.edgeCntL.getD q.kStar 0
  let swA := swapAPrefix q.edgeSubL q.kStar mStar
  ExtOffsetsPost q.cls.η q.kStar (3 * q.cls.m) q.fanCntL q.edgeCntL
    out.edgeOffL out.fanOffL out.lightMetaL ∧
  out.edgeNewIdxL.length = q.cls.m ∧
  (∀ i < mStar, q.edgeSubL.getD i 0 = q.kStar + 1 → out.edgeNewIdxL.getD i 0 = i) ∧
  swA.length ≤ q.cls.m - mStar

/-- Specification of `extSplitB2`. -/
def extSplitB2Spec (w : ℕ) : OSpec DictState ExtSplitB2In where
  pre := fun q args _ds =>
    ⨆ (pool : ℕ) (etaScr : ℕ),
      ⌜args = [q.cls.m, q.cls.η, q.kStar, pool, etaScr] ∧
        q.cls.G.edges = Finset.range q.cls.m ∧
        10 ≤ q.cls.η ∧ 10 * q.cls.η < q.cls.μ ∧
        SparsifyPost q.cls.G q.cls.μ q.cls.χ q.cls.U q.cls.η q.cls.sp q.cls.K₁ ∧
        q.cls.fanList.Nodup ∧ q.cls.fanList.toFinset = q.cls.sp.ufans ∧
        2 * q.cls.fanList.length ≤ q.cls.m ∧
        q.fanCntL.length = q.cls.η ∧
        (∀ k : Fin q.cls.η, q.fanCntL.getD k.val 0 = (subUFansRaw q.cls.sp k).card) ∧
        ExtClassifyEdgesPost q.cls q.edgeSubL q.edgeCntL ∧
        q.edgeCntL.sum ≤ q.cls.m ∧
        q.kStar < q.cls.η ∧ q.edgeCntL.getD q.kStar 0 ≤ q.cls.m ∧
        2 ≤ q.cls.m ∧
        100 * q.cls.m + 100 < 2 ^ w ∧
        (10 * q.cls.η + 1) ^ 2 + 100 < 2 ^ w ∧
        pool + 49 * q.cls.m < 2 ^ w ∧ etaScr + 5 * q.cls.η < 2 ^ w⌝ *
      Assn.free pool (6 * q.cls.m) *
      Assn.list (pool + 13 * q.cls.m) q.edgeSubL *
      Assn.free (pool + 14 * q.cls.m) q.cls.m *
      Assn.free (pool + 15 * q.cls.m) (3 * q.cls.m) *
      Assn.free (pool + 33 * q.cls.m + 11) 4 *
      Assn.list etaScr q.fanCntL *
      Assn.list (etaScr + q.cls.η) q.edgeCntL *
      Assn.free (etaScr + 2 * q.cls.η) q.cls.η *
      Assn.free (etaScr + 3 * q.cls.η) q.cls.η
  post := fun q args ds sRet ds' =>
    let mStar := q.edgeCntL.getD q.kStar 0
    let uStar := q.fanCntL.getD q.kStar 0
    let tLight := (lightKsPrefix q.fanCntL q.kStar q.cls.η).length
    let swA := swapAPrefix q.edgeSubL q.kStar mStar
    ⨆ (pool : ℕ) (etaScr : ℕ) (out : ExtSplitB2Out),
      ⌜args = [q.cls.m, q.cls.η, q.kStar, pool, etaScr] ∧
        ds' = ds ∧ sRet = swA.length ∧ ExtSplitB2Post q out⌝ *
      Assn.list pool (swA ++ List.replicate ((q.cls.m - mStar) - swA.length) 0) *
      Assn.free (pool + (q.cls.m - mStar)) (6 * q.cls.m - (q.cls.m - mStar)) *
      Assn.list (pool + 13 * q.cls.m) q.edgeSubL *
      Assn.list (pool + 14 * q.cls.m) out.edgeNewIdxL *
      Assn.list (pool + 15 * q.cls.m) out.lightMetaL *
      Assn.list (pool + 33 * q.cls.m + 11) [q.kStar, mStar, uStar, tLight] *
      Assn.list etaScr q.fanCntL *
      Assn.list (etaScr + q.cls.η) q.edgeCntL *
      Assn.list (etaScr + 2 * q.cls.η) out.edgeOffL *
      Assn.list (etaScr + 3 * q.cls.η) out.fanOffL

attribute [local irreducible] swapAPrefix swapBPrefix lightKsPrefix lightMetaPrefix
  lightEdgeSumPrefix lightFanSumPrefix ExtSplitB2Post in
theorem extSplitB2_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCompOff fSwapA : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extSplitB2 fCompOff fSwapA))
    (isPriv : ℕ → Bool)
    (hCompOff : OMeets (rdictOracle w dp isPriv) w p fCompOff
      (((extComputeOffsetsSpec w).withCost fun x _ => 135 * x.1 + 75).toOSpec DictState))
    (hSwapA : OMeets (rdictOracle w dp isPriv) w p fSwapA
      (((extBuildSwapASpec w).withCost fun x _ => 65 * x.2.1 + 35).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extSplitB2Spec w).withCost fun q _ => 80 * q.cls.m + 150 * q.cls.η + 220) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter q with hE hη hμ hsp hnd hfin h2fl hfCntL hfCntEq hClsEPost heSumLe hkStar hmStarLe
    hm2 hmW hηW hpoolW hetaW
  obtain ⟨heSubL, heCntL, hiffE, hleη, heCntEq⟩ := hClsEPost
  have hη2W : q.cls.η + 2 < 2 ^ w := by nlinarith
  have hfSum : q.fanCntL.sum = q.cls.fanList.length := by
    rw [list_sum_eq_fin_sum hfCntL]
    have hsum : (∑ k : Fin q.cls.η, q.fanCntL.getD k.val 0) =
        ∑ k : Fin q.cls.η, (subUFansRaw q.cls.sp k).card :=
      Finset.sum_congr rfl fun k _ => hfCntEq k
    rw [hsum, sum_card_subUFansRaw hsp.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2.1, ← hfin,
      List.toFinset_card_of_nodup hnd]
  have hlmLe : 3 * (lightKsPrefix q.fanCntL q.kStar q.cls.η).length ≤ 3 * q.cls.m := by
    have h1 := lightKsPrefix_length_le_fanSum q.fanCntL q.kStar q.cls.η
    have h2 := lightFanSumPrefix_le_sum q.fanCntL q.kStar q.cls.η (by rw [hfCntL])
    omega
  have hmStar_eq : q.edgeCntL.getD q.kStar 0 = (subEdges q.cls.G q.cls.sp ⟨q.kStar, hkStar⟩).card :=
    heCntEq ⟨q.kStar, hkStar⟩
  have hSsub : subEdges q.cls.G q.cls.sp ⟨q.kStar, hkStar⟩ ⊆ Finset.range q.cls.m := by
    rw [← hE]; exact subEdges_subset_edges hsp.2.2.1 ⟨q.kStar, hkStar⟩
  have hswSpec : SwapSpec q.cls.m (q.edgeCntL.getD q.kStar 0) (subEdges q.cls.G q.cls.sp ⟨q.kStar, hkStar⟩)
      (swapAPrefix q.edgeSubL q.kStar (q.edgeCntL.getD q.kStar 0))
      (swapBPrefix q.edgeSubL q.kStar (q.edgeCntL.getD q.kStar 0) (q.cls.m - q.edgeCntL.getD q.kStar 0)) :=
    swapSpec_of_prefixes hSsub hmStar_eq.symm (fun e he => hiffE e he ⟨q.kStar, hkStar⟩)
  have hswLe : (swapAPrefix q.edgeSubL q.kStar (q.edgeCntL.getD q.kStar 0)).length ≤
      q.cls.m - q.edgeCntL.getD q.kStar 0 := hswSpec.length_le_sub
  sep_apply free_split_le pool (show q.cls.m - q.edgeCntL.getD q.kStar 0 ≤ 6 * q.cls.m by omega)
  sep_step from (q.cls.η, q.kStar, 3 * q.cls.m, q.fanCntL, q.edgeCntL) with hOffPost
  sep_step; dsimp only [List.getElem_cons_succ, List.getElem_cons_zero] at hmStar; subst hmStar
  sep_step from (q.cls.m, q.edgeCntL.getD q.kStar 0, q.kStar, q.edgeSubL) with heNewL hpreN
  have hB2Post : ExtSplitB2Post q ⟨edgeOffL, fanOffL, lightMetaL, edgeNewIdxL⟩ := by
    unfold ExtSplitB2Post
    exact ⟨hOffPost, heNewL, hpreN, hswLe⟩
  sep_step
  sep_exists pool, etaScr, ⟨edgeOffL, fanOffL, lightMetaL, edgeNewIdxL⟩

/-! ### 3a. `extSplitC1`: build `swapB` and pack light edges -/

/-- Phase C1 of splitting: build `swapB` (`extBuildSwapB`) and pack light edges
(`extPackLightEdges`). -/
wram_def extSplitC1 (fSwapB fPackE : ℕ) (m, mu, eta, kStar, mStar, pool, etaScr) {
  r := m - mStar
  twoR := 2 * (mu / (2 * eta))
  s2 := fSwapB(m, mStar, kStar, pool + 13 * m, pool + 14 * m, pool, pool + r)
  tmp := fPackE(m, kStar, twoR, pool + 6 * m, pool + 7 * m, pool + 8 * m,
    pool + 13 * m, etaScr, etaScr + 2 * eta, etaScr + 4 * eta, pool + 14 * m, pool + 18 * m)
  return 0
}

/-- Input bundle for `extSplitC1`. -/
structure ExtSplitC1In where
  cls : ExtClassifyInput
  uL : List ℕ
  vL : List ℕ
  edgeSubL : List ℕ
  fanCntL : List ℕ
  edgeCntL : List ℕ
  kStar : ℕ
  mStar : ℕ
  edgeOffL : List ℕ
  edgeNewIdxIn : List ℕ

/-- Output bundle for `extSplitC1`. -/
structure ExtSplitC1Out where
  localCntOut : List ℕ
  edgeNewIdxL : List ℕ
  lightEdgesL : List ℕ

/-- Named postcondition predicate of `extSplitC1`. -/
def ExtSplitC1Post (q : ExtSplitC1In) (out : ExtSplitC1Out) : Prop :=
  let swA := swapAPrefix q.edgeSubL q.kStar q.mStar
  let swB := swapBPrefix q.edgeSubL q.kStar q.mStar (q.cls.m - q.mStar)
  ∃ hkStar : q.kStar < q.cls.η,
    SwapSpec q.cls.m q.mStar (subEdges q.cls.G q.cls.sp ⟨q.kStar, hkStar⟩) swA swB ∧
    out.localCntOut.length = q.cls.η ∧
    out.edgeNewIdxL.length = q.cls.m ∧
    (∀ e ∈ subEdges q.cls.G q.cls.sp ⟨q.kStar, hkStar⟩,
      out.edgeNewIdxL.getD e 0 = swapInv swA swB e) ∧
    (∀ k : Fin q.cls.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
      ∀ e < q.cls.m, q.edgeSubL.getD e 0 = k.val + 1 →
        out.edgeNewIdxL.getD e 0 = (subEdgeList q.edgeSubL k.val e).length) ∧
    out.lightEdgesL.length = 4 * q.cls.m ∧
    (∀ k : Fin q.cls.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
      ∀ loc < (subEdgeList q.edgeSubL k.val q.cls.m).length,
        let orig := (subEdgeList q.edgeSubL k.val q.cls.m).getD loc 0
        let pos := 4 * (q.edgeOffL.getD k.val 0 + loc)
        out.lightEdgesL.getD pos 0 = orig ∧
        out.lightEdgesL.getD (pos + 1) 0 = q.uL.getD orig 0 ∧
        out.lightEdgesL.getD (pos + 2) 0 = q.vL.getD orig 0 ∧
        out.lightEdgesL.getD (pos + 3) 0 = (subColoring q.cls.sp k orig).getD 0)

/-- Specification of `extSplitC1`. -/
def extSplitC1Spec (w : ℕ) : OSpec DictState ExtSplitC1In where
  pre := fun q args _ds =>
    let swA := swapAPrefix q.edgeSubL q.kStar q.mStar
    ⨆ (pool : ℕ) (etaScr : ℕ),
      ⌜args = [q.cls.m, q.cls.μ, q.cls.η, q.kStar, q.mStar, pool, etaScr] ∧
        q.cls.G.edges = Finset.range q.cls.m ∧
        10 ≤ q.cls.η ∧ 10 * q.cls.η < q.cls.μ ∧
        q.cls.sp.colorSets = (fun k : Fin q.cls.η => colorPairBlock q.cls.μ q.cls.η (k.val + 1)) ∧
        SparsifyPost q.cls.G q.cls.μ q.cls.χ q.cls.U q.cls.η q.cls.sp q.cls.K₁ ∧
        q.uL.length = q.cls.m ∧ q.vL.length = q.cls.m ∧ q.cls.phiL.length = q.cls.m ∧
        (∀ e < q.cls.m, q.cls.phiL.getD e 0 = (q.cls.sp.coloring e).getD 0) ∧
        q.fanCntL.length = q.cls.η ∧
        ExtClassifyEdgesPost q.cls q.edgeSubL q.edgeCntL ∧
        q.edgeCntL.sum ≤ q.cls.m ∧
        q.kStar < q.cls.η ∧ q.mStar = q.edgeCntL.getD q.kStar 0 ∧ q.mStar ≤ q.cls.m ∧
        q.edgeOffL.length = q.cls.η ∧
        (∀ k < q.cls.η, q.edgeOffL.getD k 0 =
          if k ≠ q.kStar ∧ 0 < q.fanCntL.getD k 0
          then lightEdgeSumPrefix q.fanCntL q.edgeCntL q.kStar k else 0) ∧
        q.edgeNewIdxIn.length = q.cls.m ∧
        (∀ i < q.mStar, q.edgeSubL.getD i 0 = q.kStar + 1 → q.edgeNewIdxIn.getD i 0 = i) ∧
        100 * q.cls.m + 100 < 2 ^ w ∧ q.cls.μ + 1 < 2 ^ w ∧
        (10 * q.cls.η + 1) ^ 2 + 100 < 2 ^ w ∧
        pool + 49 * q.cls.m < 2 ^ w ∧ etaScr + 5 * q.cls.η < 2 ^ w⌝ *
      Assn.list pool (swA ++ List.replicate ((q.cls.m - q.mStar) - swA.length) 0) *
      Assn.free (pool + (q.cls.m - q.mStar)) (6 * q.cls.m - (q.cls.m - q.mStar)) *
      Assn.list (pool + 6 * q.cls.m) q.uL *
      Assn.list (pool + 7 * q.cls.m) q.vL *
      Assn.list (pool + 8 * q.cls.m) q.cls.phiL *
      Assn.list (pool + 13 * q.cls.m) q.edgeSubL *
      Assn.list (pool + 14 * q.cls.m) q.edgeNewIdxIn *
      Assn.free (pool + 18 * q.cls.m) (4 * q.cls.m) *
      Assn.list etaScr q.fanCntL *
      Assn.list (etaScr + 2 * q.cls.η) q.edgeOffL *
      Assn.free (etaScr + 4 * q.cls.η) q.cls.η
  post := fun q args ds ret ds' =>
    let swA := swapAPrefix q.edgeSubL q.kStar q.mStar
    let swB := swapBPrefix q.edgeSubL q.kStar q.mStar (q.cls.m - q.mStar)
    ⨆ (pool : ℕ) (etaScr : ℕ) (out : ExtSplitC1Out),
      ⌜args = [q.cls.m, q.cls.μ, q.cls.η, q.kStar, q.mStar, pool, etaScr] ∧
        ds' = ds ∧ ret = 0 ∧ ExtSplitC1Post q out⌝ *
      Assn.list pool (swA ++ List.replicate ((q.cls.m - q.mStar) - swA.length) 0) *
      Assn.list (pool + (q.cls.m - q.mStar)) (swB ++ List.replicate ((q.cls.m - q.mStar) - swB.length) 0) *
      Assn.free (pool + 2 * (q.cls.m - q.mStar)) (6 * q.cls.m - 2 * (q.cls.m - q.mStar)) *
      Assn.list (pool + 6 * q.cls.m) q.uL *
      Assn.list (pool + 7 * q.cls.m) q.vL *
      Assn.list (pool + 8 * q.cls.m) q.cls.phiL *
      Assn.list (pool + 13 * q.cls.m) q.edgeSubL *
      Assn.list (pool + 14 * q.cls.m) out.edgeNewIdxL *
      Assn.list (pool + 18 * q.cls.m) out.lightEdgesL *
      Assn.list etaScr q.fanCntL *
      Assn.list (etaScr + 2 * q.cls.η) q.edgeOffL *
      Assn.list (etaScr + 4 * q.cls.η) out.localCntOut

set_option maxHeartbeats 350000 in
attribute [local irreducible] swapAPrefix swapBPrefix subEdgeList
  lightEdgeSumPrefix ExtSplitC1Post in
theorem extSplitC1_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fSwapB fPackE : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extSplitC1 fSwapB fPackE))
    (isPriv : ℕ → Bool)
    (hSwapB : OMeets (rdictOracle w dp isPriv) w p fSwapB
      (((extBuildSwapBSpec w).withCost fun x _ => 85 * (x.1 - x.2.1) + 45).toOSpec DictState))
    (hPackE : OMeets (rdictOracle w dp isPriv) w p fPackE
      (((extPackLightEdgesSpec w).withCost fun x _ => 165 * x.x.m + 40).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extSplitC1Spec w).withCost fun q _ => 270 * q.cls.m + 180) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter q with hE hη hμ hcs hsp huL hvL hphiL hphiEq hfCntL
    hClsEPost heSumLe hkStar hmStarEq hmStar heOffL heOffEq heNewInL hpreN
    hmW hμW hηW hpoolW hetaW
  obtain ⟨heSubL, heCntL, hiffE, hleη, heCntEq⟩ := hClsEPost
  have hη_lt : 2 * q.cls.η < 2 ^ w := by nlinarith
  have hη2W : q.cls.η + 2 < 2 ^ w := by nlinarith
  have htwoR_eq : 2 * (q.cls.μ / (2 * q.cls.η)) = 2 * blockSize q.cls.μ q.cls.η := rfl
  have hSsub : subEdges q.cls.G q.cls.sp ⟨q.kStar, hkStar⟩ ⊆ Finset.range q.cls.m := by
    rw [← hE]; exact subEdges_subset_edges hsp.2.2.1 ⟨q.kStar, hkStar⟩
  have hScard : (subEdges q.cls.G q.cls.sp ⟨q.kStar, hkStar⟩).card = q.mStar := by
    rw [hmStarEq, heCntEq ⟨q.kStar, hkStar⟩]
  have hiffStar : ∀ e < q.cls.m,
      q.edgeSubL.getD e 0 = q.kStar + 1 ↔ e ∈ subEdges q.cls.G q.cls.sp ⟨q.kStar, hkStar⟩ :=
    fun e he => hiffE e he ⟨q.kStar, hkStar⟩
  have h2r_lt : 2 * (q.cls.μ / (2 * q.cls.η)) < 2 ^ w := by
    have := activeColors_le q.cls.μ q.cls.η; rw [activeColors_eq_mul_twoR] at this
    change q.cls.η * (2 * (q.cls.μ / (2 * q.cls.η))) ≤ q.cls.μ at this; nlinarith
  sep_apply free_split_le (pool + (q.cls.m - q.mStar))
    (show q.cls.m - q.mStar ≤ 6 * q.cls.m - (q.cls.m - q.mStar) by omega)
  sep_apply (show Assn.free (pool + (q.cls.m - q.mStar) + (q.cls.m - q.mStar))
      (6 * q.cls.m - (q.cls.m - q.mStar) - (q.cls.m - q.mStar)) =
      Assn.free (pool + 2 * (q.cls.m - q.mStar)) (6 * q.cls.m - 2 * (q.cls.m - q.mStar)) by
    congr 1 <;> omega)
  sep_step; subst hr
  sep_step; rw [htwoR_eq] at htwoR; subst htwoR
  sep_step from (q.cls.m, q.mStar, q.kStar, subEdges q.cls.G q.cls.sp ⟨q.kStar, hkStar⟩,
      q.edgeSubL, q.edgeNewIdxIn) with hswSpec heNewL1 hswNew
  sep_step from (ExtPackEdgesInput.mk q.cls q.uL q.vL q.edgeSubL q.fanCntL q.edgeCntL q.edgeOffL
      edgeNewIdxOut q.kStar) with hPackEPost
  obtain ⟨hlocL, heNewL2, hlELen, hpresStar, hlightNew, hlightE⟩ := hPackEPost
  have hstarNew : ∀ e ∈ subEdges q.cls.G q.cls.sp ⟨q.kStar, hkStar⟩,
      edgeNewIdxOut_1.getD e 0 =
        swapInv (swapAPrefix q.edgeSubL q.kStar q.mStar)
          (swapBPrefix q.edgeSubL q.kStar q.mStar (q.cls.m - q.mStar)) e := by
    intro e he
    have helt : e < q.cls.m := Finset.mem_range.mp (hSsub he)
    have heTag : q.edgeSubL.getD e 0 = q.kStar + 1 := (hiffE e helt ⟨q.kStar, hkStar⟩).mpr he
    rw [hpresStar e helt heTag, hswNew e he]
  have hPost : ExtSplitC1Post q ⟨localCntOut, edgeNewIdxOut_1, lightEdgesOut⟩ := by
    unfold ExtSplitC1Post
    exact ⟨hkStar, hswSpec, hlocL, heNewL2, hstarNew, hlightNew, hlELen, hlightE⟩
  sep_step
  sep_exists pool, etaScr, ⟨localCntOut, edgeNewIdxOut_1, lightEdgesOut⟩

/-! ### 3b. `extSplitC2`: pack u-fans and zero `etaScr` -/

/-- Phase C2 of splitting: pack heavy and light u-fans (`extPackFans`) and zero
`etaScr[0 .. 5η - 1]` (`ds9ArrZero`). -/
wram_def extSplitC2 (fPackF fZero : ℕ) (m, mu, eta, lam, kStar, pool, etaScr) {
  twoR := 2 * (mu / (2 * eta))
  uS := fPackF(lam, kStar, twoR, pool + 9 * m, pool + 14 * m, etaScr + 3 * eta,
    pool + 22 * m, pool + 26 * m)
  tmp := fZero(etaScr, 5 * eta)
  return 0
}

/-- Input bundle for `extSplitC2`. -/
structure ExtSplitC2In where
  cls : ExtClassifyInput
  edgeNewIdxL : List ℕ
  fanCntL : List ℕ
  edgeCntL : List ℕ
  edgeOffL : List ℕ
  fanOffL : List ℕ
  localCntL : List ℕ
  kStar : ℕ

/-- Named postcondition predicate of `extSplitC2`. -/
def ExtSplitC2Post (q : ExtSplitC2In) (lightFansOut starFansOut : List ℕ) : Prop :=
  ∃ hkStar : q.kStar < q.cls.η,
    lightFansOut.length = 4 * q.cls.m ∧
    starFansOut.length = 4 * q.cls.m ∧
    starFansOut.take (8 * q.fanCntL.getD q.kStar 0) =
      flatFans (renumSubFanList (fun e => q.edgeNewIdxL.getD e 0)
        q.cls.fanList q.cls.sp ⟨q.kStar, hkStar⟩) ∧
    (∀ k : Fin q.cls.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
      (lightFansOut.drop (8 * q.fanOffL.getD k.val 0)).take (8 * q.fanCntL.getD k.val 0) =
        flatFans (renumSubFanList (fun e => q.edgeNewIdxL.getD e 0)
          q.cls.fanList q.cls.sp k))

/-- Specification of `extSplitC2`. -/
def extSplitC2Spec (w : ℕ) : OSpec DictState ExtSplitC2In where
  pre := fun q args _ds =>
    ⨆ (pool : ℕ) (etaScr : ℕ),
      ⌜args = [q.cls.m, q.cls.μ, q.cls.η, q.cls.fanList.length, q.kStar, pool, etaScr] ∧
        q.cls.G.edges = Finset.range q.cls.m ∧
        10 ≤ q.cls.η ∧ 10 * q.cls.η < q.cls.μ ∧
        q.cls.sp.colorSets = (fun k : Fin q.cls.η => colorPairBlock q.cls.μ q.cls.η (k.val + 1)) ∧
        SparsifyPost q.cls.G q.cls.μ q.cls.χ q.cls.U q.cls.η q.cls.sp q.cls.K₁ ∧
        q.cls.fanList.Nodup ∧ q.cls.fanList.toFinset = q.cls.sp.ufans ∧
        2 * q.cls.fanList.length ≤ q.cls.m ∧
        q.edgeNewIdxL.length = q.cls.m ∧
        q.fanCntL.length = q.cls.η ∧ q.edgeCntL.length = q.cls.η ∧
        q.edgeOffL.length = q.cls.η ∧ q.fanOffL.length = q.cls.η ∧ q.localCntL.length = q.cls.η ∧
        q.kStar < q.cls.η ∧
        (∀ k : Fin q.cls.η, q.fanCntL.getD k.val 0 = (subUFansRaw q.cls.sp k).card) ∧
        (∀ k < q.cls.η, q.fanOffL.getD k 0 =
          if k ≠ q.kStar ∧ 0 < q.fanCntL.getD k 0
          then lightFanSumPrefix q.fanCntL q.kStar k else 0) ∧
        100 * q.cls.m + 100 < 2 ^ w ∧ q.cls.μ + 1 < 2 ^ w ∧
        (10 * q.cls.η + 1) ^ 2 + 100 < 2 ^ w ∧
        pool + 49 * q.cls.m < 2 ^ w ∧ etaScr + 5 * q.cls.η < 2 ^ w⌝ *
      Assn.list (pool + 9 * q.cls.m) (flatFans q.cls.fanList) *
      Assn.list (pool + 14 * q.cls.m) q.edgeNewIdxL *
      Assn.free (pool + 22 * q.cls.m) (4 * q.cls.m) *
      Assn.free (pool + 26 * q.cls.m) (4 * q.cls.m) *
      Assn.list etaScr q.fanCntL *
      Assn.list (etaScr + q.cls.η) q.edgeCntL *
      Assn.list (etaScr + 2 * q.cls.η) q.edgeOffL *
      Assn.list (etaScr + 3 * q.cls.η) q.fanOffL *
      Assn.list (etaScr + 4 * q.cls.η) q.localCntL
  post := fun q args ds ret ds' =>
    ⨆ (pool : ℕ) (etaScr : ℕ) (lightFansOut : List ℕ) (starFansOut : List ℕ),
      ⌜args = [q.cls.m, q.cls.μ, q.cls.η, q.cls.fanList.length, q.kStar, pool, etaScr] ∧
        ds' = ds ∧ ret = 0 ∧ ExtSplitC2Post q lightFansOut starFansOut⌝ *
      Assn.list (pool + 9 * q.cls.m) (flatFans q.cls.fanList) *
      Assn.list (pool + 14 * q.cls.m) q.edgeNewIdxL *
      Assn.list (pool + 22 * q.cls.m) lightFansOut *
      Assn.list (pool + 26 * q.cls.m) starFansOut *
      Assn.free etaScr (5 * q.cls.η)

attribute [local irreducible] subFanList lightFanSumPrefix flatFans renumSubFanList ExtSplitC2Post in
theorem extSplitC2_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fPackF fZero : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extSplitC2 fPackF fZero))
    (isPriv : ℕ → Bool)
    (hPackF : OMeets (rdictOracle w dp isPriv) w p fPackF
      (((extPackFansSpec w).withCost fun x _ => 310 * x.x.fanList.length + 50).toOSpec DictState))
    (hZero : OMeets (rdictOracle w dp isPriv) w p fZero
      ((arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extSplitC2Spec w).withCost fun q _ => 180 * q.cls.m + 110 * q.cls.η + 160) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter q with hE hη hμ hcs hsp hnd hfin h2fl heNewL hfCntL heCntL heOffL hfOffL hlocL
    hkStar hfCntEq hfOffEq hmW hμW hηW hpoolW hetaW
  have hη_lt : 2 * q.cls.η < 2 ^ w := by nlinarith
  have hη2W : q.cls.η + 2 < 2 ^ w := by nlinarith
  have htwoR_eq : 2 * (q.cls.μ / (2 * q.cls.η)) = 2 * blockSize q.cls.μ q.cls.η := rfl
  have h2r_lt : 2 * (q.cls.μ / (2 * q.cls.η)) < 2 ^ w := by
    have := activeColors_le q.cls.μ q.cls.η; rw [activeColors_eq_mul_twoR] at this
    change q.cls.η * (2 * (q.cls.μ / (2 * q.cls.η))) ≤ q.cls.μ at this; nlinarith
  have h8fl_le : 8 * q.cls.fanList.length ≤ 4 * q.cls.m := by omega
  sep_step; rw [htwoR_eq] at htwoR; subst htwoR
  sep_step from (ExtPackFansInput.mk q.cls q.edgeNewIdxL q.fanCntL q.fanOffL q.kStar (4 * q.cls.m))
    with hPackFEx
  obtain ⟨hkStar', hPackFPost⟩ := hPackFEx
  obtain ⟨hfOffOutL, hlFLen, hsFLen, huStarRet, hstarSlice, hlightSlices⟩ := hPackFPost
  have huStar_eq : q.fanCntL.getD q.kStar 0 =
      (subFanList q.cls.fanList q.cls.sp ⟨q.kStar, hkStar⟩ q.cls.fanList.length).length := by
    rw [subFanList_length_eq_card hnd hfin ⟨q.kStar, hkStar⟩, hfCntEq ⟨q.kStar, hkStar⟩]
  have hstarSlice' : starFansOut.take (8 * q.fanCntL.getD q.kStar 0) =
      flatFans (renumSubFanList (fun e => q.edgeNewIdxL.getD e 0)
        q.cls.fanList q.cls.sp ⟨q.kStar, hkStar⟩) := by
    rw [huStar_eq]; simpa [huStarRet] using hstarSlice
  let etaAll : List ℕ := q.fanCntL ++ q.edgeCntL ++ q.edgeOffL ++ fanOffOut ++ q.localCntL
  have hetaAllLen : etaAll.length = 5 * q.cls.η := by
    simp [etaAll, hfCntL, heCntL, heOffL, hfOffOutL, hlocL]; omega
  sep_apply (show Assn.list etaScr q.fanCntL *
      Assn.list (etaScr + q.cls.η) q.edgeCntL *
      Assn.list (etaScr + 2 * q.cls.η) q.edgeOffL *
      Assn.list (etaScr + 3 * q.cls.η) fanOffOut *
      Assn.list (etaScr + 4 * q.cls.η) q.localCntL = Assn.list etaScr etaAll by
    simp only [etaAll, Assn.list_append, List.length_append, hfCntL, heCntL, heOffL, hfOffOutL]
    have h2 : etaScr + (q.cls.η + q.cls.η) = etaScr + 2 * q.cls.η := by omega
    have h3 : etaScr + (q.cls.η + q.cls.η + q.cls.η) = etaScr + 3 * q.cls.η := by omega
    have h4 : etaScr + (q.cls.η + q.cls.η + q.cls.η + q.cls.η) = etaScr + 4 * q.cls.η := by omega
    rw [h2, h3, h4])
  sep_step from etaAll
  rw [hetaAllLen]
  have hPost : ExtSplitC2Post q lightFansOut starFansOut := by
    unfold ExtSplitC2Post
    exact ⟨hkStar, hlFLen, hsFLen, hstarSlice', hlightSlices⟩
  sep_step

end

end VizingDet.Prog
