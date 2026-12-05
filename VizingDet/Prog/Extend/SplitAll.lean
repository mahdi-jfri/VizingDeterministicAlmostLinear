module

public import VizingDet.Prog.Extend.ExtendLemmas

/-!
# Combined Splitting Phase (`extSplitAll`) for `Extend-Coloring`

Wraps the five straight-line splitting phases (`extSplitA`, `extSplitB1`, `extSplitB2`,
`extSplitC1`, `extSplitC2`) into a single non-recursive `O(m + η + 1)` WordRAM procedure
`extSplitAll` taking `(cH, uH, eta, pool, etaScr)`:

* Reads `m, mu` from `cH`, snapshots headers, extracts edges and u-fans, clears both parent data
  structures (see `README.md`, "Space"), classifies u-fans and edges, picks heavy `kStar`, computes
  light offsets and `lightMeta`, builds `(swapA, swapB)`, packs `lightEdges`, `lightFans`, and
  `starFans`, and zeroes `etaScr[0 .. 5 * η - 1]`.
* Returns `s = swapA.length` and bundles all outputs in `ExtSplitAllOut`, `ExtSplitAllPost`,
  `extSplitDSCleared` (cleared parent backing arrays), and `extSplitLightFrame` (the 14 parent pool
  regions untouched throughout the light-child loop).
-/

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

@[expose] public section

/-- Combined splitting phase after `Sparsify-Types`: runs `extSplitA`, `extSplitB1`, `extSplitB2`,
`extSplitC1`, `extSplitC2` in sequence and returns `s = swapA.length`. -/
wram_def extSplitAll (fSplitA fSplitB1 fSplitB2 fSplitC1 fSplitC2 : ℕ)
    (cH, uH, eta, pool, etaScr) {
  m := mem[cH + 1]
  mu := mem[cH + 2]
  lam := fSplitA(cH, uH, eta, pool, etaScr)
  kStar := fSplitB1(m, mu, eta, pool, etaScr)
  s := fSplitB2(m, eta, kStar, pool, etaScr)
  mStar := mem[pool + 33 * m + 12]
  r := fSplitC1(m, mu, eta, kStar, mStar, pool, etaScr)
  r := fSplitC2(m, mu, eta, lam, kStar, pool, etaScr)
  return s
}

/-- Bundled outputs of `extSplitAll`. -/
structure ExtSplitAllOut where
  uL : List ℕ
  vL : List ℕ
  phiL : List ℕ
  fanList : List (UFan3 ℕ ℕ)
  fanCntL : List ℕ
  edgeSubL : List ℕ
  edgeCntL : List ℕ
  kStar : ℕ
  edgeOffL : List ℕ
  fanOffL : List ℕ
  lightMetaL : List ℕ
  edgeNewIdxL : List ℕ
  lightEdgesL : List ℕ
  lightFansL : List ℕ
  starFansL : List ℕ

/-- Bundled cleared backing arrays of both parent data structures `(cCfg, uCfg)`. -/
def extSplitDSCleared (cH uH : ℕ) (cCfg : SubColCfg) (uCfg : UFan3Cfg) : Assn :=
  Assn.free cH 7 *
  Assn.free cCfg.uArr cCfg.m * Assn.free cCfg.vArr cCfg.m * Assn.free cCfg.phiArr cCfg.m *
  Assn.free uH 9 *
  Assn.free uCfg.recBase (9 * uCfg.m) * Assn.free uCfg.freeIdBase uCfg.m *
  Assn.free uCfg.edgeOwnerBase uCfg.m * Assn.free uCfg.activeFansBase (2 * uCfg.m + 2)

theorem extSplitDSCleared_eq (cH uH : ℕ) (cCfg : SubColCfg) (uCfg : UFan3Cfg) :
    extSplitDSCleared cH uH cCfg uCfg =
      Assn.free cH 7 *
      Assn.free cCfg.uArr cCfg.m * Assn.free cCfg.vArr cCfg.m * Assn.free cCfg.phiArr cCfg.m *
      Assn.free uH 9 *
      Assn.free uCfg.recBase (9 * uCfg.m) * Assn.free uCfg.freeIdBase uCfg.m *
      Assn.free uCfg.edgeOwnerBase uCfg.m * Assn.free uCfg.activeFansBase (2 * uCfg.m + 2) := rfl

/-- Bundled 13 parent pool regions that remain untouched throughout the light-child loop. -/
def extSplitLightFrame (pool m : ℕ) (out : ExtSplitAllOut) : Assn :=
  let mStar := out.edgeCntL.getD out.kStar 0
  let rGap := m - mStar
  let swA := swapAPrefix out.edgeSubL out.kStar mStar
  let swB := swapBPrefix out.edgeSubL out.kStar mStar rGap
  Assn.list pool (swA ++ List.replicate (rGap - swA.length) 0) *
  Assn.list (pool + rGap) (swB ++ List.replicate (rGap - swB.length) 0) *
  Assn.free (pool + 2 * rGap) (6 * m - 2 * rGap) *
  Assn.list (pool + 6 * m) out.uL *
  Assn.list (pool + 7 * m) out.vL *
  Assn.list (pool + 9 * m) (flatFans out.fanList) *
  Assn.free (pool + 9 * m + 8 * out.fanList.length) (4 * m - 8 * out.fanList.length) *
  Assn.list (pool + 13 * m) out.edgeSubL *
  Assn.list (pool + 14 * m) out.edgeNewIdxL *
  Assn.list (pool + 26 * m) out.starFansL *
  Assn.free (pool + 33 * m + 15) 1 *
  Assn.free (pool + 33 * m + 16) 9 *
  Assn.free (pool + 33 * m + 25) (16 * m - 25)

theorem extSplitLightFrame_eq (pool m : ℕ) (out : ExtSplitAllOut) :
    extSplitLightFrame pool m out =
      let mStar := out.edgeCntL.getD out.kStar 0
      let rGap := m - mStar
      let swA := swapAPrefix out.edgeSubL out.kStar mStar
      let swB := swapBPrefix out.edgeSubL out.kStar mStar rGap
      Assn.list pool (swA ++ List.replicate (rGap - swA.length) 0) *
      Assn.list (pool + rGap) (swB ++ List.replicate (rGap - swB.length) 0) *
      Assn.free (pool + 2 * rGap) (6 * m - 2 * rGap) *
      Assn.list (pool + 6 * m) out.uL *
      Assn.list (pool + 7 * m) out.vL *
      Assn.list (pool + 9 * m) (flatFans out.fanList) *
      Assn.free (pool + 9 * m + 8 * out.fanList.length) (4 * m - 8 * out.fanList.length) *
      Assn.list (pool + 13 * m) out.edgeSubL *
      Assn.list (pool + 14 * m) out.edgeNewIdxL *
      Assn.list (pool + 26 * m) out.starFansL *
      Assn.free (pool + 33 * m + 15) 1 *
      Assn.free (pool + 33 * m + 16) 9 *
      Assn.free (pool + 33 * m + 25) (16 * m - 25) := rfl

/-- Bundled pure postcondition of `extSplitAll` (a `structure` so field projections are O(1) and
do not pollute the local context during `sep_step`). -/
structure ExtSplitAllPost (w : ℕ) (q : ExtSplitAIn) (ds ds' : DictState) (out : ExtSplitAllOut) : Prop where
  graphInv : SubColGraphInv q.cCfg q.G out.uL out.vL
  phiL_len : out.phiL.length = q.cCfg.m
  phiL_eq : ∀ e < q.cCfg.m, out.phiL.getD e 0 = (q.sp.coloring e).getD 0
  fanList_nd : out.fanList.Nodup
  fanList_fin : out.fanList.toFinset = q.sp.ufans
  fanList_pos : 0 < out.fanList.length
  two_fanList_le : 2 * out.fanList.length ≤ q.cCfg.m
  fanCntL_len : out.fanCntL.length = q.η
  fanCntL_eq : ∀ k : Fin q.η, out.fanCntL.getD k.val 0 = (subUFansRaw q.sp k).card
  fanCntL_sum : out.fanCntL.sum = out.fanList.length
  edgeSubL_len : out.edgeSubL.length = q.cCfg.m
  edgeCntL_len : out.edgeCntL.length = q.η
  edgeSubL_iff : ∀ e < q.cCfg.m, ∀ k : Fin q.η, out.edgeSubL.getD e 0 = k.val + 1 ↔ e ∈ subEdges q.G q.sp k
  edgeCntL_eq : ∀ k : Fin q.η, out.edgeCntL.getD k.val 0 = (subEdges q.G q.sp k).card
  edgeCntL_sum : out.edgeCntL.sum ≤ q.cCfg.m
  kStar_lt : out.kStar < q.η
  uStar_pos : 0 < out.fanCntL.getD out.kStar 0
  mStar_le : out.edgeCntL.getD out.kStar 0 ≤ q.cCfg.m
  maxK : ∀ k < q.η, 0 < out.fanCntL.getD k 0 → out.edgeCntL.getD k 0 ≤ out.edgeCntL.getD out.kStar 0
  swapSpec : SwapSpec q.cCfg.m (out.edgeCntL.getD out.kStar 0)
    (subEdges q.G q.sp ⟨out.kStar, kStar_lt⟩)
    (swapAPrefix out.edgeSubL out.kStar (out.edgeCntL.getD out.kStar 0))
    (swapBPrefix out.edgeSubL out.kStar (out.edgeCntL.getD out.kStar 0)
      (q.cCfg.m - out.edgeCntL.getD out.kStar 0))
  edgeOffL_len : out.edgeOffL.length = q.η
  fanOffL_len : out.fanOffL.length = q.η
  edgeOffL_eq : ∀ k < q.η, out.edgeOffL.getD k 0 =
    if k ≠ out.kStar ∧ 0 < out.fanCntL.getD k 0
    then lightEdgeSumPrefix out.fanCntL out.edgeCntL out.kStar k else 0
  fanOffL_eq : ∀ k < q.η, out.fanOffL.getD k 0 =
    if k ≠ out.kStar ∧ 0 < out.fanCntL.getD k 0
    then lightFanSumPrefix out.fanCntL out.kStar k else 0
  lightMetaL_len : out.lightMetaL.length = 3 * q.cCfg.m
  lightMetaL_pre : out.lightMetaL.take (3 * (lightKsPrefix out.fanCntL out.kStar q.η).length) =
    lightMetaPrefix out.fanCntL out.edgeCntL out.kStar q.η
  edgeNewIdxL_len : out.edgeNewIdxL.length = q.cCfg.m
  starNew : ∀ e ∈ subEdges q.G q.sp ⟨out.kStar, kStar_lt⟩,
    out.edgeNewIdxL.getD e 0 =
      swapInv (swapAPrefix out.edgeSubL out.kStar (out.edgeCntL.getD out.kStar 0))
        (swapBPrefix out.edgeSubL out.kStar (out.edgeCntL.getD out.kStar 0)
          (q.cCfg.m - out.edgeCntL.getD out.kStar 0)) e
  lightNew : ∀ k : Fin q.η, k.val ≠ out.kStar → 0 < out.fanCntL.getD k.val 0 →
    ∀ e < q.cCfg.m, out.edgeSubL.getD e 0 = k.val + 1 →
      out.edgeNewIdxL.getD e 0 = (subEdgeList out.edgeSubL k.val e).length
  lightEdgesL_len : out.lightEdgesL.length = 4 * q.cCfg.m
  lightE : ∀ k : Fin q.η, k.val ≠ out.kStar → 0 < out.fanCntL.getD k.val 0 →
    ∀ loc < (subEdgeList out.edgeSubL k.val q.cCfg.m).length,
      let orig := (subEdgeList out.edgeSubL k.val q.cCfg.m).getD loc 0
      let pos := 4 * (out.edgeOffL.getD k.val 0 + loc)
      out.lightEdgesL.getD pos 0 = orig ∧
      out.lightEdgesL.getD (pos + 1) 0 = out.uL.getD orig 0 ∧
      out.lightEdgesL.getD (pos + 2) 0 = out.vL.getD orig 0 ∧
      out.lightEdgesL.getD (pos + 3) 0 = (subColoring q.sp k orig).getD 0
  lightFansL_len : out.lightFansL.length = 4 * q.cCfg.m
  starFansL_len : out.starFansL.length = 4 * q.cCfg.m
  starFSlice : out.starFansL.take (8 * out.fanCntL.getD out.kStar 0) =
    flatFans (renumSubFanList (fun e => out.edgeNewIdxL.getD e 0)
      out.fanList q.sp ⟨out.kStar, kStar_lt⟩)
  lightFSlices : ∀ k : Fin q.η, k.val ≠ out.kStar → 0 < out.fanCntL.getD k.val 0 →
    (out.lightFansL.drop (8 * out.fanOffL.getD k.val 0)).take (8 * out.fanCntL.getD k.val 0) =
      flatFans (renumSubFanList (fun e => out.edgeNewIdxL.getD e 0)
        out.fanList q.sp k)
  subColWordOk : SubColWordOk w q.cCfg
  ufan3WordOk : UFan3WordOk w q.uCfg
  dictCap_ge : 16 * q.cCfg.m ≤ q.cCfg.dictK
  subReady : subColReadyState q.cCfg.dictH q.cCfg.dictK ds'
  u3Ready : ufan3ReadyState q.uCfg.dictH q.uCfg.dictK ds'
  colorsFit : SubDictColorsFit q.cCfg.μ ds'
  keysFit : SubDictKeysFit q.cCfg.n ds'
  tag2Empty : DictTag2Empty ds'
  preservesMeta : DictPreservesMeta ds ds'

/-- Specification of `extSplitAll`. -/
def extSplitAllSpec (w : ℕ) : OSpec DictState ExtSplitAIn where
  pre := fun q args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (pool : ℕ) (etaScr : ℕ),
      ⌜args = [cH, uH, q.η, pool, etaScr] ∧
        CfgMatch q.cCfg q.uCfg ∧
        10 ≤ q.η ∧ 10 * q.η < q.cCfg.μ ∧
        q.sp.colorSets = (fun k : Fin q.η => colorPairBlock q.cCfg.μ q.η (k.val + 1)) ∧
        SparsifyPost q.G q.cCfg.μ q.χ q.U q.η q.sp q.K₁ ∧
        0 < q.sp.ufans.card ∧ 2 ≤ q.cCfg.m ∧
        DictTag2Empty ds ∧
        100 * q.cCfg.m + 100 < 2 ^ w ∧ q.cCfg.μ + 1 < 2 ^ w ∧
        (10 * q.η + 1) ^ 2 + 100 < 2 ^ w ∧
        pool + 49 * q.cCfg.m < 2 ^ w ∧ etaScr + 5 * q.η < 2 ^ w⌝ *
      subColoringDS w cH q.cCfg q.G q.sp.coloring ds *
      ufan3DS w uH q.uCfg q.G q.sp.ufans q.idMap ds *
      Assn.free pool (49 * q.cCfg.m) *
      Assn.free etaScr (5 * q.η)
  post := fun q args ds sRet ds' =>
    let m := q.cCfg.m
    ⨆ (cH : ℕ) (uH : ℕ) (pool : ℕ) (etaScr : ℕ) (out : ExtSplitAllOut),
      let mStar := out.edgeCntL.getD out.kStar 0
      let uStar := out.fanCntL.getD out.kStar 0
      let swA := swapAPrefix out.edgeSubL out.kStar mStar
      let tLight := (lightKsPrefix out.fanCntL out.kStar q.η).length
      ⌜args = [cH, uH, q.η, pool, etaScr] ∧
        sRet = swA.length ∧
        ExtSplitAllPost w q ds ds' out⌝ *
      extSplitDSCleared cH uH q.cCfg q.uCfg *
      extSplitLightFrame pool m out *
      Assn.list (pool + 8 * m) out.phiL *
      Assn.list (pool + 15 * m) out.lightMetaL *
      Assn.list (pool + 18 * m) out.lightEdgesL *
      Assn.list (pool + 22 * m) out.lightFansL *
      Assn.free (pool + 30 * m) (3 * m) *
      Assn.list (pool + 33 * m) (parentMetaHeader q.cCfg q.uCfg) *
      Assn.list (pool + 33 * m + 11) [out.kStar, mStar, uStar, tLight] *
      Assn.free etaScr (5 * q.η)

private def splitWrap (A : Assn) : Assn := A
private theorem splitWrap_eq (A : Assn) : splitWrap A = A := rfl

attribute [local irreducible] splitWrap extSplitDSCleared extSplitLightFrame
  ExtSplitB1Post ExtSplitB2Post ExtSplitC1Post ExtSplitC2Post
  lightKsPrefix lightMetaPrefix lightEdgeSumPrefix lightFanSumPrefix
  swapAPrefix swapBPrefix subEdgeList subFanList renumSubFanList flatFans in
theorem extSplitAll_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fSplitA fSplitB1 fSplitB2 fSplitC1 fSplitC2 : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extSplitAll fSplitA fSplitB1 fSplitB2 fSplitC1 fSplitC2))
    (isPriv : ℕ → Bool)
    (hSplitA : OMeets (rdictOracle w dp isPriv) w p fSplitA
      ((extSplitASpec w).withCost fun q _ => 1100 * q.cCfg.m + 2000))
    (hSplitB1 : OMeets (rdictOracle w dp isPriv) w p fSplitB1
      ((extSplitB1Spec w).withCost fun q _ => 125 * q.cls.m + 90 * q.cls.η + 120))
    (hSplitB2 : OMeets (rdictOracle w dp isPriv) w p fSplitB2
      ((extSplitB2Spec w).withCost fun q _ => 80 * q.cls.m + 150 * q.cls.η + 220))
    (hSplitC1 : OMeets (rdictOracle w dp isPriv) w p fSplitC1
      ((extSplitC1Spec w).withCost fun q _ => 270 * q.cls.m + 180))
    (hSplitC2 : OMeets (rdictOracle w dp isPriv) w p fSplitC2
      ((extSplitC2Spec w).withCost fun q _ => 180 * q.cls.m + 110 * q.cls.η + 160)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extSplitAllSpec w).withCost fun q _ => 1800 * q.cCfg.m + 400 * q.η + 2800) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter q with hmatch hη hμ hcs hsp hUpos hm2 htag2 hmW hμW hηW hpoolW hetaW
  set m := q.cCfg.m
  set μ := q.cCfg.μ
  set η := q.η
  -- Read `m := mem[cH + 1]` and `mu := mem[cH + 2]`
  sep_apply subColoringDS_eq w cH q.cCfg q.G q.sp.coloring ds
  have hGraph0 := h; have hState0 := h_1; have hCW0 := h_2
  sep_step; dsimp [SubColCfg.header] at hm_1; subst hm_1
  sep_step; dsimp [SubColCfg.header] at hmu; subst hmu
  sep_apply subColoringDS_intro hGraph0 hState0 hCW0
  -- Split `pool` (49m) and `etaScr` (5η)
  sep_apply pool_split_49m pool hm2
  sep_apply etaScr_split_5 etaScr η
  -- Call `fSplitA`
  sep_step from q
    with hGOutA hphiAL hphiAEq hflNd hflFin h2fl hClsF hCW_A hUW_A hCap_A
      hSubR_A hU3R_A hFit_A hKFit_A htag2_A hMeta_A
  have hGEdges : q.G.edges = Finset.range m := hGOutA.edges_eq
  have huAL : out.uL.length = m := hGOutA.uL_len
  have hvAL : out.vL.length = m := hGOutA.vL_len
  have hflPos : 0 < out.fanList.length := by
    have : out.fanList.length = q.sp.ufans.card := by
      rw [← List.toFinset_card_of_nodup hflNd, hflFin]
    omega
  -- Merge `pool + 30*m` (`m`) and `pool + 31*m` (`2*m`) into `3*m`
  sep_apply (show Assn.free (pool + 30 * m) m * Assn.free (pool + 31 * m) (2 * m) =
      Assn.free (pool + 30 * m) (3 * m) by
    rw [show 3 * m = m + 2 * m by omega, free_split_exact, show pool + 30 * m + m = pool + 31 * m by omega])
  -- Collapse cleared DS backing arrays into `extSplitDSCleared`, and static tail into `splitWrap`
  sep_apply (extSplitDSCleared_eq cH uH q.cCfg q.uCfg).symm
  let tailFrame : Assn :=
    Assn.free (pool + 9 * m + 8 * out.fanList.length) (4 * m - 8 * out.fanList.length) *
    Assn.free (pool + 30 * m) (3 * m) *
    Assn.list (pool + 33 * m) (parentMetaHeader q.cCfg q.uCfg) *
    Assn.free (pool + 33 * m + 15) 1 *
    Assn.free (pool + 33 * m + 16) 9 *
    Assn.free (pool + 33 * m + 25) (16 * m - 25)
  sep_apply (show Assn.free (pool + 9 * m + 8 * out.fanList.length) (4 * m - 8 * out.fanList.length) *
      Assn.free (pool + 30 * m) (3 * m) *
      Assn.list (pool + 33 * m) (parentMetaHeader q.cCfg q.uCfg) *
      Assn.free (pool + 33 * m + 15) 1 *
      Assn.free (pool + 33 * m + 16) 9 *
      Assn.free (pool + 33 * m + 25) (16 * m - 25) =
      splitWrap tailFrame from (splitWrap_eq tailFrame).symm)
  -- Call `fSplitB1`
  sep_step from (ExtSplitB1In.mk
      ⟨q.G, m, μ, q.χ, q.U, η, q.K₁, q.sp, out.phiL, out.fanList⟩
      out.edgeSubL out.fanCntL) with hB1Post
  have hB1Unf : ExtClassifyEdgesPost
        ⟨q.G, m, μ, q.χ, q.U, η, q.K₁, q.sp, out.phiL, out.fanList⟩ edgeSubL edgeCntL ∧
      edgeCntL.sum ≤ m ∧ kStar < η ∧ 0 < out.fanCntL.getD kStar 0 ∧
      edgeCntL.getD kStar 0 ≤ m ∧
      (∀ k < η, 0 < out.fanCntL.getD k 0 → edgeCntL.getD k 0 ≤ edgeCntL.getD kStar 0) := by
    unfold ExtSplitB1Post at hB1Post; exact hB1Post
  obtain ⟨hClsE, heSumLe, hkStarLt, huStarPos, hmStarLe, hmaxK⟩ := hB1Unf
  obtain ⟨heSubL, heCntL, hiffE, hleη, heCntEq⟩ := hClsE
  have hClsE' : ExtClassifyEdgesPost
      ⟨q.G, m, μ, q.χ, q.U, η, q.K₁, q.sp, out.phiL, out.fanList⟩ edgeSubL edgeCntL :=
    ⟨heSubL, heCntL, hiffE, hleη, heCntEq⟩
  have hfCntL : out.fanCntL.length = η := hClsF.2.1
  have hfCntEq : ∀ k : Fin η, out.fanCntL.getD k.val 0 = (subUFansRaw q.sp k).card := hClsF.2.2.2.2
  -- Call `fSplitB2`
  sep_step from (ExtSplitB2In.mk
      ⟨q.G, m, μ, q.χ, q.U, η, q.K₁, q.sp, out.phiL, out.fanList⟩
      edgeSubL out.fanCntL edgeCntL kStar) with hB2Post
  have hB2Unf : ExtOffsetsPost η kStar (3 * m) out.fanCntL edgeCntL
        out_1.edgeOffL out_1.fanOffL out_1.lightMetaL ∧
      out_1.edgeNewIdxL.length = m ∧
      (∀ i < edgeCntL.getD kStar 0, edgeSubL.getD i 0 = kStar + 1 → out_1.edgeNewIdxL.getD i 0 = i) ∧
      (swapAPrefix edgeSubL kStar (edgeCntL.getD kStar 0)).length ≤ m - edgeCntL.getD kStar 0 := by
    unfold ExtSplitB2Post at hB2Post; exact hB2Post
  obtain ⟨hOffPost, heNewInL, hpreN, hswALe⟩ := hB2Unf
  obtain ⟨heOffL, hfOffL, heOffEq, hfOffEq, hlmEq⟩ := hOffPost
  set mStar := edgeCntL.getD kStar 0
  have hfSum : out.fanCntL.sum = out.fanList.length := sum_fanCnt_eq hflNd hflFin hsp hClsF
  have hks_len_le_m : 2 * (lightKsPrefix out.fanCntL kStar η).length ≤ m := by
    have h1 := lightKsPrefix_length_le_fanSum out.fanCntL kStar η
    have h2 := lightFanSumPrefix_le_sum out.fanCntL kStar η (by rw [hfCntL])
    omega
  have hlmPre : out_1.lightMetaL.take (3 * (lightKsPrefix out.fanCntL kStar η).length) =
      lightMetaPrefix out.fanCntL edgeCntL kStar η := by
    rw [hlmEq, ← lightMetaPrefix_length out.fanCntL edgeCntL kStar η, List.take_left]
  have hlmL : out_1.lightMetaL.length = 3 * m := by
    rw [hlmEq, List.length_append, lightMetaPrefix_length, List.length_replicate]; omega
  -- Load `mStar := mem[pool + 33 * m + 12]`
  sep_step
  have hmIdx : pool + 33 * q.cCfg.m + 12 - (pool + 33 * m + 11) = 1 := by omega
  simp only [hmIdx, List.getElem_cons_succ, List.getElem_cons_zero] at hmStar_1
  subst hmStar_1
  -- Call `fSplitC1`
  sep_step from (ExtSplitC1In.mk
      ⟨q.G, m, μ, q.χ, q.U, η, q.K₁, q.sp, out.phiL, out.fanList⟩
      out.uL out.vL edgeSubL out.fanCntL edgeCntL
      kStar mStar out_1.edgeOffL out_1.edgeNewIdxL) with hC1Post
  have hC1Unf : ∃ hkS : kStar < η,
      SwapSpec m mStar (subEdges q.G q.sp ⟨kStar, hkS⟩)
        (swapAPrefix edgeSubL kStar mStar)
        (swapBPrefix edgeSubL kStar mStar (m - mStar)) ∧
      out_2.localCntOut.length = η ∧
      out_2.edgeNewIdxL.length = m ∧
      (∀ e ∈ subEdges q.G q.sp ⟨kStar, hkS⟩,
        out_2.edgeNewIdxL.getD e 0 =
          swapInv (swapAPrefix edgeSubL kStar mStar)
            (swapBPrefix edgeSubL kStar mStar (m - mStar)) e) ∧
      (∀ k : Fin η, k.val ≠ kStar → 0 < out.fanCntL.getD k.val 0 →
        ∀ e < m, edgeSubL.getD e 0 = k.val + 1 →
          out_2.edgeNewIdxL.getD e 0 = (subEdgeList edgeSubL k.val e).length) ∧
      out_2.lightEdgesL.length = 4 * m ∧
      (∀ k : Fin η, k.val ≠ kStar → 0 < out.fanCntL.getD k.val 0 →
        ∀ loc < (subEdgeList edgeSubL k.val m).length,
          let orig := (subEdgeList edgeSubL k.val m).getD loc 0
          let pos := 4 * (out_1.edgeOffL.getD k.val 0 + loc)
          out_2.lightEdgesL.getD pos 0 = orig ∧
          out_2.lightEdgesL.getD (pos + 1) 0 = out.uL.getD orig 0 ∧
          out_2.lightEdgesL.getD (pos + 2) 0 = out.vL.getD orig 0 ∧
          out_2.lightEdgesL.getD (pos + 3) 0 = (subColoring q.sp k orig).getD 0) := by
    unfold ExtSplitC1Post at hC1Post; exact hC1Post
  obtain ⟨_, hswSpec, hlocL, heNewL, hstarNew, hlightNew, hlELen, hlightE⟩ := hC1Unf
  -- Call `fSplitC2`
  sep_step from (ExtSplitC2In.mk
      ⟨q.G, m, μ, q.χ, q.U, η, q.K₁, q.sp, out.phiL, out.fanList⟩
      out_2.edgeNewIdxL out.fanCntL edgeCntL
      out_1.edgeOffL out_1.fanOffL out_2.localCntOut kStar) with _ hC2Post
  have hC2Unf : ∃ hkS : kStar < η,
      lightFansOut.length = 4 * m ∧
      starFansOut.length = 4 * m ∧
      starFansOut.take (8 * out.fanCntL.getD kStar 0) =
        flatFans (renumSubFanList (fun e => out_2.edgeNewIdxL.getD e 0)
          out.fanList q.sp ⟨kStar, hkS⟩) ∧
      (∀ k : Fin η, k.val ≠ kStar → 0 < out.fanCntL.getD k.val 0 →
        (lightFansOut.drop (8 * out_1.fanOffL.getD k.val 0)).take (8 * out.fanCntL.getD k.val 0) =
          flatFans (renumSubFanList (fun e => out_2.edgeNewIdxL.getD e 0)
            out.fanList q.sp k)) := by
    unfold ExtSplitC2Post at hC2Post; exact hC2Post
  obtain ⟨_, hlFLen, hsFLen, hstarFSlice, hlightFSlices⟩ := hC2Unf
  -- Unwrap `tailFrame` and pack the 14 untouched pool regions into `extSplitLightFrame`
  sep_apply (show splitWrap tailFrame =
      Assn.free (pool + 9 * m + 8 * out.fanList.length) (4 * m - 8 * out.fanList.length) *
      Assn.free (pool + 30 * m) (3 * m) *
      Assn.list (pool + 33 * m) (parentMetaHeader q.cCfg q.uCfg) *
      Assn.free (pool + 33 * m + 15) 1 *
      Assn.free (pool + 33 * m + 16) 9 *
      Assn.free (pool + 33 * m + 25) (16 * m - 25) from splitWrap_eq tailFrame)
  let outAll : ExtSplitAllOut :=
    ⟨out.uL, out.vL, out.phiL, out.fanList, out.fanCntL, edgeSubL, edgeCntL, kStar,
     out_1.edgeOffL, out_1.fanOffL, out_1.lightMetaL, out_2.edgeNewIdxL,
     out_2.lightEdgesL, lightFansOut, starFansOut⟩
  sep_apply (show Assn.list pool
        (swapAPrefix edgeSubL kStar mStar ++
          List.replicate (m - mStar - (swapAPrefix edgeSubL kStar mStar).length) 0) *
      Assn.list (pool + (m - mStar))
        (swapBPrefix edgeSubL kStar mStar (m - mStar) ++
          List.replicate (m - mStar - (swapBPrefix edgeSubL kStar mStar (m - mStar)).length) 0) *
      Assn.free (pool + 2 * (m - mStar)) (6 * m - 2 * (m - mStar)) *
      Assn.list (pool + 6 * m) out.uL *
      Assn.list (pool + 7 * m) out.vL *
      Assn.list (pool + 9 * m) (flatFans out.fanList) *
      Assn.free (pool + 9 * m + 8 * out.fanList.length) (4 * m - 8 * out.fanList.length) *
      Assn.list (pool + 13 * m) edgeSubL *
      Assn.list (pool + 14 * m) out_2.edgeNewIdxL *
      Assn.list (pool + 26 * m) starFansOut *
      Assn.free (pool + 33 * m + 15) 1 *
      Assn.free (pool + 33 * m + 16) 9 *
      Assn.free (pool + 33 * m + 25) (16 * m - 25) =
      extSplitLightFrame pool m outAll from (extSplitLightFrame_eq pool m outAll).symm)
  have hPostAll : ExtSplitAllPost w q ds ds_1 outAll :=
    ⟨hGOutA, hphiAL, hphiAEq, hflNd, hflFin, hflPos, h2fl, hfCntL, hfCntEq, hfSum,
     heSubL, heCntL, hiffE, heCntEq, heSumLe,
     hkStarLt, huStarPos, hmStarLe, hmaxK, hswSpec, heOffL, hfOffL, heOffEq, hfOffEq,
     hlmL, hlmPre, heNewL, hstarNew, hlightNew, hlELen, hlightE,
     hlFLen, hsFLen, hstarFSlice, hlightFSlices,
     hCW_A, hUW_A, hCap_A, hSubR_A, hU3R_A, hFit_A, hKFit_A, htag2_A, hMeta_A⟩
  sep_step

end

end VizingDet.Prog
