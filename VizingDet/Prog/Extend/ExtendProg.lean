module

public import VizingDet.Prog.Extend.SplitAll
public import WordRAM.Derec.Guard

/-!
# Guarded Recursive WordRAM `Extend-Coloring` (`extendProg`, Lemma 4.3, Section 7)

This file implements `Extend-Coloring` (`extend.tex`, Section 7.1–7.2) as a deterministic guarded
recursive WordRAM procedure `extendProg` meeting `extendProgOSpec` (`VizingDet/Prog/Specs.lean`)
under `Vizing.DS9.rdictOracle w dp isPriv`:

* `extendProg`: guarded on counter register `0` (`WordRAM.guarded 0 rest`), halving `ctr` on every
  recursive call (`ctr >>> 1`):
  1. **Empty guard (`U = ∅`)**: calls `u3Count(uH)` and returns `0` immediately in `O(1)` steps.
  2. **Base case (`U ≠ ∅`, `μ ≤ 10 * η`)**: delegates to `Color-Small` and returns `0`.
  3. **Recursive case (`U ≠ ∅`, `μ > 10 * η`)**:
     - calls `Sparsify-Types`,
     - calls `extSplitAll` (clearing both parent structures so subproblems reuse the shared
       dictionary and backing memory, packing all
       light/heavy subproblems, and zeroing `etaScr`),
     - loops over the light non-empty subproblems `k ≠ kStar` (each with `2 * m_k ≤ m`), loading
       into shrunk `(cH, uH)`, recursing with `pool + 49 * m` (linear-space pool), and writing
       decoded colors back into `parentPhi`,
     - saves non-star edges and prepares the heavy subproblem `kStar` (`extPrepHeavy`), zeroes
       `pool[6 * r .. 49 * m - 1]`, recurses on `kStar` with `pool + 6 * r`, extracts and clears
       the shrunk structures (`extFinishHeavyA`), and decodes / undoes swaps / restores non-star
       edges / rebuilds the parent `(subColoringDS, empty ufan3DS)` / zeroes `pool`
       (`extFinishHeavyB`).
* `extendProg_isGuarded`: proves `extendProg = WordRAM.guarded 0 rest` with `¬ rest.Writes 0` and
  `rest.HalvesAt self 0`.
* `extendProg_omeets`: proves `OMeets (rdictOracle w dp isPriv) w p self (extendProgOSpec w extCfg)`
  via well-founded induction `omeets_of_below` on `extendDepth x.cCfg.μ x.η`, combining all `η`
  subproblem results via `pullback_extendDepthPost`, `combine_light_heavy_eq`, and
  `extendDepthPost_rec`.
-/

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

@[expose] public section

/-! ### Guarded recursive WordRAM procedure `extendProg` -/

/-- Guarded recursive WordRAM implementation of `Extend-Coloring` (Lemma 4.3, Section 7).
Register `0` (`ctr`) is the halving guard counter (`2 ^ extendDepth μ η ≤ ctr`); registers `1..6`
hold `(cH, uH, eta, pool, vScr, etaScr)`. Returns `0`. -/
wram_def extendProg (self fU3Cnt fColorSmall fSparsify fSplitAll
    fLoadLight fFinishLight fPrepHeavy fFinishHeavyA fFinishHeavyB : ℕ)
    (ctr, cH, uH, eta, pool, vScr, etaScr) {
  if ctr {
    cnt := fU3Cnt(uH)
    if cnt == 0 {
      return 0
    } else {
      mu := mem[cH + 2]
      if mu < 10 * eta + 1 {
        r := fColorSmall(cH, uH, pool, vScr, etaScr)
        return 0
      } else {
        m := mem[cH + 1]
        twoR := 2 * (mu / (2 * eta))
        r := fSparsify(cH, uH, eta, pool, etaScr)
        s := fSplitAll(cH, uH, eta, pool, etaScr)
        kStar := mem[pool + 33 * m + 11]
        mStar := mem[pool + 33 * m + 12]
        uStar := mem[pool + 33 * m + 13]
        tLight := mem[pool + 33 * m + 14]
        eOff := 0
        fOff := 0
        poolLight := pool + 49 * m
        for t in 0 .. tLight {
          kSub := mem[pool + 15 * m + 3 * t]
          mSub := mem[pool + 15 * m + 3 * t + 1]
          uSub := mem[pool + 15 * m + 3 * t + 2]
          r := fLoadLight(cH, uH, pool, m, twoR, mSub, uSub, eOff, fOff)
          r := self(ctr >>> 1, cH, uH, eta, poolLight, vScr, etaScr)
          r := fFinishLight(cH, uH, pool, m, kSub, twoR, mSub, eOff)
          eOff := eOff + mSub
          fOff := fOff + uSub
        }
        r := fPrepHeavy(cH, uH, pool, m, kStar, twoR, mStar, uStar)
        rHeavy := m - mStar
        poolHeavy := pool + 6 * rHeavy
        r := self(ctr >>> 1, cH, uH, eta, poolHeavy, vScr, etaScr)
        r := fFinishHeavyA(cH, uH, pool, m)
        r := fFinishHeavyB(cH, uH, pool, m, mu, kStar, twoR, mStar, s)
        return 0
      }
    }
  } else {
    while 1 {
      skip
    }
  }
}

/-- `extendProg` is a guarded recursive procedure on counter register `0`, provided none of its
non-recursive callees alias `self`. -/
theorem extendProg_isGuarded {self fU3Cnt fColorSmall fSparsify fSplitAll
    fLoadLight fFinishLight fPrepHeavy fFinishHeavyA fFinishHeavyB : ℕ}
    (h1 : fU3Cnt ≠ self) (h2 : fColorSmall ≠ self) (h3 : fSparsify ≠ self)
    (h4 : fSplitAll ≠ self) (h5 : fLoadLight ≠ self) (h6 : fFinishLight ≠ self)
    (h7 : fPrepHeavy ≠ self) (h8 : fFinishHeavyA ≠ self) (h9 : fFinishHeavyB ≠ self) :
    ∃ rest, extendProg self fU3Cnt fColorSmall fSparsify fSplitAll
        fLoadLight fFinishLight fPrepHeavy fFinishHeavyA fFinishHeavyB =
      WordRAM.guarded 0 rest ∧ ¬ rest.Writes 0 ∧ rest.HalvesAt self 0 := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [forRange, forUp, Stmt.Writes]
  · simp [forRange, forUp, Stmt.HalvesAt, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-! ### Helper wrappers, loop invariant, and modular sub-phase proofs -/

private def frameWrap (A : Assn) : Assn := A
private theorem frameWrap_eq (A : Assn) : frameWrap A = A := rfl

private def edgeBijCast {S : Finset ℕ} {m₁ m₂ : ℕ} (B : EdgeBij S m₁) (h : m₁ = m₂) :
    EdgeBij S m₂ := h ▸ B

private theorem edgeBijCast_toOrig {S : Finset ℕ} {m₁ m₂ : ℕ} (B : EdgeBij S m₁) (h : m₁ = m₂)
    (loc : ℕ) : (edgeBijCast B h).toOrig loc = B.toOrig loc := by
  subst h; rfl

private theorem edgeBijCast_toLocal {S : Finset ℕ} {m₁ m₂ : ℕ} (B : EdgeBij S m₁) (h : m₁ = m₂)
    (e : ℕ) : (edgeBijCast B h).toLocal e = B.toLocal e := by
  subst h; rfl

private theorem subCol_free_to_shrink (cfg : SubColCfg) (m' μ' : ℕ) :
    Assn.free cfg.uArr m' * Assn.free cfg.vArr m' * Assn.free cfg.phiArr m' =
    Assn.free (subColCfgShrink cfg m' μ').uArr (subColCfgShrink cfg m' μ').m *
    Assn.free (subColCfgShrink cfg m' μ').vArr (subColCfgShrink cfg m' μ').m *
    Assn.free (subColCfgShrink cfg m' μ').phiArr (subColCfgShrink cfg m' μ').m := rfl

private theorem ufan3_free_to_shrink (uCfg : UFan3Cfg) (m' μ' : ℕ) :
    Assn.free uCfg.recBase (9 * m') * Assn.free uCfg.freeIdBase m' *
      Assn.free uCfg.edgeOwnerBase m' * Assn.free uCfg.activeFansBase (2 * m' + 2) =
    Assn.free (ufan3CfgShrink uCfg m' μ').recBase (9 * (ufan3CfgShrink uCfg m' μ').m) *
    Assn.free (ufan3CfgShrink uCfg m' μ').freeIdBase (ufan3CfgShrink uCfg m' μ').m *
    Assn.free (ufan3CfgShrink uCfg m' μ').edgeOwnerBase (ufan3CfgShrink uCfg m' μ').m *
    Assn.free (ufan3CfgShrink uCfg m' μ').activeFansBase (2 * (ufan3CfgShrink uCfg m' μ').m + 2) := rfl

/-- Bundled pure loop invariant at the start of iteration `t` (`0 ≤ t ≤ tLight`) of the light-child
loop in `extendProg` (a `structure` so projections are O(1) and do not pollute `sep_step`). -/
private structure ExtLightLoopInv (cCfg : SubColCfg) (uCfg : UFan3Cfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (U : Finset (UFan3 ℕ ℕ)) (η K₁ K₂ : ℕ)
    (sp : SparsifyResult ℕ ℕ η) (hsp : SparsifyPost G cCfg.μ χ U η sp K₁)
    (fanCntL edgeCntL : List ℕ) (kStar : ℕ) (dsBase : DictState)
    (t eOff fOff : ℕ) (phiC : List ℕ) (dsC : DictState) : Prop where
  eOff_eq : eOff = (((lightKsPrefix fanCntL kStar η).take t).map (edgeCntL.getD · 0)).sum
  fOff_eq : fOff = (((lightKsPrefix fanCntL kStar η).take t).map (fanCntL.getD · 0)).sum
  phiC_len : phiC.length = cCfg.m
  subReady : subColReadyState cCfg.dictH cCfg.dictK dsC
  u3Ready : ufan3ReadyState uCfg.dictH uCfg.dictK dsC
  colorsFit : SubDictColorsFit cCfg.μ dsC
  keysFit : SubDictKeysFit cCfg.n dsC
  tag2Empty : DictTag2Empty dsC
  preservesMeta : DictPreservesMeta dsBase dsC
  res_exists : ∃ resL : Fin η → ColorExtendResult ℕ,
    (∀ j < t, ∀ hk : (lightKsPrefix fanCntL kStar η).getD j 0 < η,
      let kFin : Fin η := ⟨(lightKsPrefix fanCntL kStar η).getD j 0, hk⟩
      ExtendDepthPost (subGraph G sp kFin (subEdges_subset_edges hsp.2.2.1 kFin))
        (sp.colorSets kFin).card (subColoring sp kFin) (subUFans sp kFin) η (resL kFin) K₁ K₂ ∧
      (∀ e ∈ subEdges G sp kFin,
        phiC.getD e 0 = decodeOptColor cCfg.μ η kFin.val ((resL kFin).coloring e))) ∧
    (∀ e < cCfg.m,
      (∀ j < t, ∀ hk : (lightKsPrefix fanCntL kStar η).getD j 0 < η,
        e ∉ subEdges G sp ⟨(lightKsPrefix fanCntL kStar η).getD j 0, hk⟩) →
      phiC.getD e 0 = (sp.coloring e).getD 0)

/-- Register names of `extendProg` (indices `0..25`). -/
private def extendProgNames : List String :=
  ["ctr", "cH", "uH", "eta", "pool", "vScr", "etaScr", "cnt", "mu", "r",
   "m", "twoR", "s", "kStar", "mStar", "uStar", "tLight", "eOff", "fOff",
   "poolLight", "t", "kSub", "mSub", "uSub", "rHeavy", "poolHeavy"]

/-- Exact AST of the tail of the light-child loop body (`fFinishLight; eOff += mSub; fOff += uSub`). -/
private def extendLightFinishStmt (fFinishLight : ℕ) : Stmt :=
  .seq (.call 9 fFinishLight [.reg 1, .reg 2, .reg 4, .reg 10, .reg 21, .reg 11, .reg 22, .reg 17])
  (.seq (.assign 17 (.bin .add (.reg 17) (.reg 22)))
        (.assign 18 (.bin .add (.reg 18) (.reg 23))))

/-- Exact AST of the light-child loop body in `extendProg`. -/
private def extendLightBodyStmt (self fLoadLight fFinishLight : ℕ) : Stmt :=
  let pool15m := Expr.bin .add (.reg 4) (.bin .mul (.const 15) (.reg 10))
  let idx3t := Expr.bin .add pool15m (.bin .mul (.const 3) (.reg 20))
  .seq (.assign 21 (.load idx3t))
  (.seq (.assign 22 (.load (.bin .add idx3t (.const 1))))
  (.seq (.assign 23 (.load (.bin .add idx3t (.const 2))))
  (.seq (.call 9 fLoadLight [.reg 1, .reg 2, .reg 4, .reg 10, .reg 11, .reg 22, .reg 23, .reg 17, .reg 18])
  (.seq (.call 9 self [.bin .shiftRight (.reg 0) (.const 1), .reg 1, .reg 2, .reg 3, .reg 19, .reg 5, .reg 6])
        (extendLightFinishStmt fFinishLight)))))

/-- Exact AST of the heavy-phase finish (`fFinishHeavyA; fFinishHeavyB; return 0`). -/
private def extendHeavyFinishStmt (fFinishHeavyA fFinishHeavyB : ℕ) : Stmt :=
  .seq (.call 9 fFinishHeavyA [.reg 1, .reg 2, .reg 4, .reg 10])
  (.seq (.call 9 fFinishHeavyB [.reg 1, .reg 2, .reg 4, .reg 10, .reg 8, .reg 13, .reg 11, .reg 14, .reg 12])
        (.ret (.const 0)))

/-- Exact AST of the post-loop heavy phase in `extendProg`. -/
private def extendHeavyPhaseStmt (self fPrepHeavy fFinishHeavyA fFinishHeavyB : ℕ) : Stmt :=
  .seq (.call 9 fPrepHeavy [.reg 1, .reg 2, .reg 4, .reg 10, .reg 13, .reg 11, .reg 14, .reg 15])
  (.seq (.assign 24 (.bin .sub (.reg 10) (.reg 14)))
  (.seq (.assign 25 (.bin .add (.reg 4) (.bin .mul (.const 6) (.reg 24))))
  (.seq (.call 9 self [.bin .shiftRight (.reg 0) (.const 1), .reg 1, .reg 2, .reg 3, .reg 25, .reg 5, .reg 6])
        (extendHeavyFinishStmt fFinishHeavyA fFinishHeavyB))))

/-- Bundled Case-3 context after `Sparsify-Types` and `extSplitAll`, shared between the light-loop
iteration theorem (`extendProg_light_iter`) and the heavy-phase theorem (`extendProg_heavy_phase`). -/
private structure ExtRecCtx (w : ℕ) (spCfg : SparsifyProgCfg) (csCfg : ColorSmallProgCfg) (N : ℕ) where
  x : ExtendProgInput
  ds : DictState
  ds₁ : DictState
  ds₂ : DictState
  ctr : ℕ
  cH : ℕ
  uH : ℕ
  pool : ℕ
  vScr : ℕ
  etaScr : ℕ
  cnt : ℕ
  s : ℕ
  sp : SparsifyResult ℕ ℕ x.η
  idMap' : ℕ → Option (UFan3 ℕ ℕ)
  out : ExtSplitAllOut
  hmatch : CfgMatch x.cCfg x.uCfg
  hU : IsSeparableUFans x.G x.cCfg.μ x.χ x.U
  hUne : x.U ≠ ∅
  hη : 10 ≤ x.η
  hμ_gt : 10 * x.η < x.cCfg.μ
  hμ_ltW : x.cCfg.μ + 1 < 2 ^ w
  hctr_half : 2 ^ extendDepth (2 * blockSize x.cCfg.μ x.η) x.η ≤ ctr >>> 1
  hdepth_sub_lt : extendDepth (2 * blockSize x.cCfg.μ x.η) x.η < N
  hExtW : ExtendWordOk w (extendProgCfgOf spCfg csCfg) x.cCfg.n x.cCfg.m x.η ctr pool vScr etaScr
  hm2 : 2 ≤ x.cCfg.m
  h49_le : 49 * x.cCfg.m ≤ (extendProgCfgOf spCfg csCfg).poolSize x.cCfg.m
  hpool49W : pool + 49 * x.cCfg.m < 2 ^ w
  hMeta₁ : DictPreservesMeta ds ds₁
  hcs : sp.colorSets = fun k : Fin x.η => colorPairBlock x.cCfg.μ x.η (k.val + 1)
  hSpPost : SparsifyPost x.G x.cCfg.μ x.χ x.U x.η sp spCfg.K₁
  hSP : ExtSplitAllPost w
    (ExtSplitAIn.mk x.cCfg x.uCfg x.G x.χ x.U x.η sp spCfg.K₁ idMap') ds₁ ds₂ out
  hs : s = (swapAPrefix out.edgeSubL out.kStar (out.edgeCntL.getD out.kStar 0)).length
  hks_len_le_m : 2 * (lightKsPrefix out.fanCntL out.kStar x.η).length ≤ x.cCfg.m
  hks_edge_sum : ((lightKsPrefix out.fanCntL out.kStar x.η).map (out.edgeCntL.getD · 0)).sum ≤ x.cCfg.m
  hks_fan_sum : 2 * ((lightKsPrefix out.fanCntL out.kStar x.η).map (out.fanCntL.getD · 0)).sum ≤ x.cCfg.m

/-- Light-child loop invariant `OSInv` parameterized by iteration `t` and loop state `st`. -/
private noncomputable def extendLightInv {w N : ℕ} {spCfg : SparsifyProgCfg} {csCfg : ColorSmallProgCfg}
    (ctx : ExtRecCtx w spCfg csCfg N) (t : ℕ)
    (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × DictState) : OSInv DictState :=
  let extCfg := extendProgCfgOf spCfg csCfg
  let m := ctx.x.cCfg.m
  let μ := ctx.x.cCfg.μ
  let η := ctx.x.η
  let twoR := 2 * blockSize μ η
  let kStarVal := ctx.out.kStar
  let mStar := ctx.out.edgeCntL.getD kStarVal 0
  let uStar := ctx.out.fanCntL.getD kStarVal 0
  let ks := lightKsPrefix ctx.out.fanCntL kStarVal η
  let (kSubv, mSubv, uSubv, rv, eOffv, fOffv, phiCv, dsCv) := st
  ⟨[ctx.ctr, ctx.cH, ctx.uH, η, ctx.pool, ctx.vScr, ctx.etaScr, ctx.cnt, μ, rv, m, twoR, ctx.s,
    kStarVal, mStar, uStar, ks.length, eOffv, fOffv, ctx.pool + 49 * m, t, kSubv, mSubv, uSubv, 0, 0],
   dsCv,
   t ≤ ks.length ∧
   ExtLightLoopInv ctx.x.cCfg ctx.x.uCfg ctx.x.G ctx.x.χ ctx.x.U η spCfg.K₁ csCfg.K₂
     ctx.sp ctx.hSpPost ctx.out.fanCntL ctx.out.edgeCntL kStarVal ctx.ds₂ t eOffv fOffv phiCv dsCv,
   (lightLoopCostRem extCfg twoR η ctx.out.edgeCntL ks t : ℤ) +
   (extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
     mStar twoR η false : ℤ) +
   (3700 * (m : ℤ) + 3300),
   [extSplitDSCleared ctx.cH ctx.uH ctx.x.cCfg ctx.x.uCfg,
    extSplitLightFrame ctx.pool m ctx.out,
    Assn.list (ctx.pool + 8 * m) phiCv,
    Assn.list (ctx.pool + 15 * m) ctx.out.lightMetaL,
    Assn.list (ctx.pool + 18 * m) ctx.out.lightEdgesL,
    Assn.list (ctx.pool + 22 * m) ctx.out.lightFansL,
    Assn.free (ctx.pool + 30 * m) (3 * m),
    Assn.list (ctx.pool + 33 * m) (parentMetaHeader ctx.x.cCfg ctx.x.uCfg),
    Assn.list (ctx.pool + 33 * m + 11) [kStarVal, mStar, uStar, ks.length],
    Assn.free (ctx.pool + 49 * m) (extCfg.poolSize m - 49 * m),
    Assn.free ctx.vScr (extCfg.vSize ctx.x.cCfg.n),
    Assn.free ctx.etaScr (extCfg.etaSize η)]⟩

/-! ### Phase 1a: Finish of a single light-child iteration (`extendProg_light_finish`) -/

attribute [local irreducible] frameWrap
  extSplitDSCleared extSplitLightFrame
  lightKsPrefix lightMetaPrefix lightEdgeSumPrefix lightFanSumPrefix lightLoopCostRem
  swapAPrefix swapBPrefix subEdgeList subFanList renumSubFanList flatFans
  renumGraph renumColoring renumUFans lightEdgeBij edgeBijCast SwapSpec.toEdgeBij
  extendCostBound extendDepth in
private theorem extendProg_light_finish {w N : ℕ} {dp : RDictProcs} {p : Program}
    {fFinishLight : ℕ} {spCfg : SparsifyProgCfg} {csCfg : ColorSmallProgCfg}
    {isPriv : ℕ → Bool} {R : ℕ → Regs → DictState → Assn}
    (hFinL : OMeets (rdictOracle w dp isPriv) w p fFinishLight
      ((extFinishLightSpec w).withCost fun q _ => 760 * q.cCfg.m + 900))
    (ctx : ExtRecCtx w spCfg csCfg N)
    (t eOffC fOffC : ℕ) (phiC : List ℕ) (dsC ds₁ : DictState)
    (ht : t < (lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).length)
    (hinv_1 : ExtLightLoopInv ctx.x.cCfg ctx.x.uCfg ctx.x.G ctx.x.χ ctx.x.U ctx.x.η
      spCfg.K₁ csCfg.K₂ ctx.sp ctx.hSpPost ctx.out.fanCntL ctx.out.edgeCntL
      ctx.out.kStar ctx.ds₂ t eOffC fOffC phiC dsC)
    (hkSub_lt : (lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0 < ctx.x.η)
    (B_k : EdgeBij
      (subEdges ctx.x.G ctx.sp ⟨(lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0, hkSub_lt⟩)
      (ctx.out.edgeCntL.getD ((lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0) 0))
    (χ' : ℕ → Option ℕ) (idMap' : ℕ → Option (UFan3 ℕ ℕ))
    (fanListSub : List (UFan3 ℕ ℕ)) (c : ℤ)
    (hE_k_sub : subEdges ctx.x.G ctx.sp
      ⟨(lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0, hkSub_lt⟩ ⊆ ctx.x.G.edges)
    (hE_k_range : subEdges ctx.x.G ctx.sp
      ⟨(lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0, hkSub_lt⟩ ⊆ Finset.range ctx.x.cCfg.m)
    (hcard_cs : (ctx.sp.colorSets
      ⟨(lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0, hkSub_lt⟩).card =
      2 * blockSize ctx.x.cCfg.μ ctx.x.η)
    (hUk_twoR : IsSeparableUFans
      (subGraph ctx.x.G ctx.sp
        ⟨(lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0, hkSub_lt⟩ hE_k_sub)
      (2 * blockSize ctx.x.cCfg.μ ctx.x.η)
      (subColoring ctx.sp ⟨(lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0, hkSub_lt⟩)
      (subUFans ctx.sp ⟨(lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0, hkSub_lt⟩))
    (heOff_add_le : eOffC + ctx.out.edgeCntL.getD
      ((lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0) 0 ≤ ctx.x.cCfg.m)
    (hfOff_add_le : 2 * (fOffC + ctx.out.fanCntL.getD
      ((lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0) 0) ≤ ctx.x.cCfg.m)
    (hedgeSlice_orig : ∀ loc < ctx.out.edgeCntL.getD
      ((lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0) 0,
      ((ctx.out.lightEdgesL.drop (4 * eOffC)).take
        (4 * ctx.out.edgeCntL.getD ((lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0) 0)).getD
        (4 * loc) 0 = B_k.toOrig loc)
    (hfanSlice_eq : (ctx.out.lightFansL.drop (8 * fOffC)).take
      (8 * ctx.out.fanCntL.getD ((lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0) 0) =
      flatFans fanListSub)
    (hTag2L2 : DictTag2Empty ds₁)
    (hMetaToSelf : DictPreservesMeta ctx.ds₂ ds₁)
    (hExtPostSub : ∃ sSub, ExtendDepthPost
      (renumGraph ctx.x.G hE_k_sub B_k) (2 * blockSize ctx.x.cCfg.μ ctx.x.η)
      (renumColoring (subColoring ctx.sp
        ⟨(lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0, hkSub_lt⟩) B_k.toOrig)
      (renumUFans (subUFans ctx.sp
        ⟨(lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0, hkSub_lt⟩) B_k.toLocal)
      ctx.x.η ⟨χ', sSub⟩ spCfg.K₁ csCfg.K₂)
    (hc : (760 * (ctx.out.edgeCntL.getD
        ((lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0) 0 : ℤ) + 930) +
        ((lightLoopCostRem (extendProgCfgOf spCfg csCfg) (2 * blockSize ctx.x.cCfg.μ ctx.x.η)
          ctx.x.η ctx.out.edgeCntL (lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η) (t + 1) : ℤ) +
        (extendCostBound (extendProgCfgOf spCfg csCfg).C_empty (extendProgCfgOf spCfg csCfg).C_base
          (extendProgCfgOf spCfg csCfg).C_ov (extendProgCfgOf spCfg csCfg).K₁ (extendProgCfgOf spCfg csCfg).K₂
          (ctx.out.edgeCntL.getD ctx.out.kStar 0) (2 * blockSize ctx.x.cCfg.μ ctx.x.η) ctx.x.η false : ℤ) +
        (3700 * (ctx.x.cCfg.m : ℤ) + 3300)) ≤ c) :
    let extCfg := extendProgCfgOf spCfg csCfg
    let x := ctx.x
    let m := x.cCfg.m
    let μ := x.cCfg.μ
    let η := x.η
    let twoR := 2 * blockSize μ η
    let out := ctx.out
    let kStarVal := out.kStar
    let mStar := out.edgeCntL.getD kStarVal 0
    let uStar := out.fanCntL.getD kStarVal 0
    let ks := lightKsPrefix out.fanCntL kStarVal η
    let kSub := ks.getD t 0
    let mSub := out.edgeCntL.getD kSub 0
    let uSub := out.fanCntL.getD kSub 0
    let cSub := subColCfgShrink x.cCfg mSub twoR
    let uSubCfg := ufan3CfgShrink x.uCfg mSub twoR
    let GSub := renumGraph x.G hE_k_sub B_k
    let edgeSlice := (out.lightEdgesL.drop (4 * eOffC)).take (4 * mSub)
    let iterFrame : Assn :=
      Assn.free (x.cCfg.uArr + mSub) (m - mSub) *
      Assn.free (x.cCfg.vArr + mSub) (m - mSub) *
      Assn.free (x.cCfg.phiArr + mSub) (m - mSub) *
      Assn.free (x.uCfg.recBase + 9 * mSub) (9 * x.uCfg.m - 9 * mSub) *
      Assn.free (x.uCfg.freeIdBase + mSub) (x.uCfg.m - mSub) *
      Assn.free (x.uCfg.edgeOwnerBase + mSub) (x.uCfg.m - mSub) *
      Assn.free (x.uCfg.activeFansBase + (2 * mSub + 2)) (2 * x.uCfg.m + 2 - (2 * mSub + 2)) *
      Assn.list (ctx.pool + 18 * m) (out.lightEdgesL.take (4 * eOffC)) *
      Assn.list (ctx.pool + 18 * m + (4 * eOffC + 4 * mSub)) (out.lightEdgesL.drop (4 * eOffC + 4 * mSub)) *
      Assn.list (ctx.pool + 22 * m) (out.lightFansL.take (8 * fOffC)) *
      Assn.list (ctx.pool + 22 * m + (8 * fOffC + 8 * uSub)) (out.lightFansL.drop (8 * fOffC + 8 * uSub)) *
      Assn.free (ctx.pool + 30 * m + 3 * mSub) (3 * m - 3 * mSub)
    let J := extendLightInv ctx
    OSE (rdictOracle w dp isPriv) w p extendProgNames
      [ctx.ctr, ctx.cH, ctx.uH, η, ctx.pool, ctx.vScr, ctx.etaScr, ctx.cnt, μ, 0, m, twoR, ctx.s,
       kStarVal, mStar, uStar, ks.length, eOffC, fOffC, ctx.pool + 49 * m, t, kSub, mSub, uSub, 0, 0]
      ds₁ c
      [frameWrap iterFrame,
       extSplitLightFrame ctx.pool m out,
       Assn.list (ctx.pool + 8 * m) phiC,
       Assn.list (ctx.pool + 15 * m) out.lightMetaL,
       Assn.list (ctx.pool + 33 * m + 11) [kStarVal, mStar, uStar, ks.length],
       Assn.free (ctx.pool + 49 * m) (extCfg.poolSize m - 49 * m),
       Assn.list (ctx.pool + 33 * m) (parentMetaHeader x.cCfg x.uCfg),
       Assn.free (ctx.pool + 30 * m) (3 * mSub),
       Assn.list (ctx.pool + 18 * m + 4 * eOffC) edgeSlice,
       Assn.list (ctx.pool + 22 * m + 8 * fOffC) (flatFans fanListSub),
       subColoringDS w ctx.cH cSub GSub χ' ds₁,
       ufan3DS w ctx.uH uSubCfg GSub ∅ idMap' ds₁,
       Assn.free ctx.vScr (extCfg.vSize x.cCfg.n),
       Assn.free ctx.etaScr (extCfg.etaSize η)]
      (extendLightFinishStmt fFinishLight)
      (outcomePostO (fun ρ ds' => ⨆ b', ((J (t + 1) b').setReg 20 t).assn ρ ds') R) := by
  dsimp only [extendProgNames, extendLightInv, extendLightFinishStmt]
  let extCfg := extendProgCfgOf spCfg csCfg
  let x := ctx.x
  let m := x.cCfg.m
  let μ := x.cCfg.μ
  let η := x.η
  let twoR := 2 * blockSize μ η
  let out := ctx.out
  let kStarVal := out.kStar
  let mStar := out.edgeCntL.getD kStarVal 0
  let uStar := out.fanCntL.getD kStarVal 0
  let ks := lightKsPrefix out.fanCntL kStarVal η
  let sp := ctx.sp
  let kSub := ks.getD t 0
  let mSub := out.edgeCntL.getD kSub 0
  let uSub := out.fanCntL.getD kSub 0
  let kFin : Fin η := ⟨kSub, hkSub_lt⟩
  let cSub := subColCfgShrink x.cCfg mSub twoR
  let uSubCfg := ufan3CfgShrink x.uCfg mSub twoR
  let GSub := renumGraph x.G hE_k_sub B_k
  let edgeSlice := (out.lightEdgesL.drop (4 * eOffC)).take (4 * mSub)
  let iterFrame : Assn :=
    Assn.free (x.cCfg.uArr + mSub) (m - mSub) *
    Assn.free (x.cCfg.vArr + mSub) (m - mSub) *
    Assn.free (x.cCfg.phiArr + mSub) (m - mSub) *
    Assn.free (x.uCfg.recBase + 9 * mSub) (9 * x.uCfg.m - 9 * mSub) *
    Assn.free (x.uCfg.freeIdBase + mSub) (x.uCfg.m - mSub) *
    Assn.free (x.uCfg.edgeOwnerBase + mSub) (x.uCfg.m - mSub) *
    Assn.free (x.uCfg.activeFansBase + (2 * mSub + 2)) (2 * x.uCfg.m + 2 - (2 * mSub + 2)) *
    Assn.list (ctx.pool + 18 * m) (out.lightEdgesL.take (4 * eOffC)) *
    Assn.list (ctx.pool + 18 * m + (4 * eOffC + 4 * mSub)) (out.lightEdgesL.drop (4 * eOffC + 4 * mSub)) *
    Assn.list (ctx.pool + 22 * m) (out.lightFansL.take (8 * fOffC)) *
    Assn.list (ctx.pool + 22 * m + (8 * fOffC + 8 * uSub)) (out.lightFansL.drop (8 * fOffC + 8 * uSub)) *
    Assn.free (ctx.pool + 30 * m + 3 * mSub) (3 * m - 3 * mSub)
  have hmatch := ctx.hmatch
  have hmatch_sub : CfgMatch cSub uSubCfg := hmatch.shrink mSub twoR
  have hη := ctx.hη
  have hμ_gt := ctx.hμ_gt
  have hμ_ltW := ctx.hμ_ltW
  have hm_bound : 100 * m + 100 < 2 ^ w := ctx.hExtW.m_bound
  have hη_bound : (10 * η + 1) ^ 2 + 100 < 2 ^ w := ctx.hExtW.eta_bound
  have hpool49W : ctx.pool + 49 * m < 2 ^ w := ctx.hpool49W
  have hlELen : out.lightEdgesL.length = 4 * m := ctx.hSP.lightEdgesL_len
  have hlFLen : out.lightFansL.length = 4 * m := ctx.hSP.lightFansL_len
  have hphiCLen : phiC.length = m := hinv_1.phiC_len
  have hm_eq : m = ctx.x.cCfg.m := rfl
  have hmSub_eq : mSub = ctx.out.edgeCntL.getD ((lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0) 0 := rfl
  have huSub_eq : uSub = ctx.out.fanCntL.getD ((lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0) 0 := rfl
  have hks_eq : ks.length = (lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).length := rfl
  have hmEqU : x.uCfg.m = m := hmatch.2.1
  have hmSub_le : mSub ≤ m := by omega
  have hmSub_leU : mSub ≤ x.uCfg.m := by omega
  have hcSub_m_eq : cSub.m = mSub := rfl
  have hedgeSlice_len : edgeSlice.length = 4 * mSub := by
    simp only [edgeSlice, List.length_take, List.length_drop, hlELen]; omega
  have hedgeSlice_len_cSub : edgeSlice.length = 4 * cSub.m := hedgeSlice_len
  have heOff_add_cSub : eOffC + cSub.m ≤ m := heOff_add_le
  have hedgeSlice_orig_cSub : ∀ loc < cSub.m, edgeSlice.getD (4 * loc) 0 = B_k.toOrig loc :=
    hedgeSlice_orig
  obtain ⟨sSub, hEDPSub⟩ := hExtPostSub
  have hEDP_pull : ExtendDepthPost (subGraph x.G sp kFin hE_k_sub) (sp.colorSets kFin).card
      (subColoring sp kFin) (subUFans sp kFin) η
      ⟨pullbackColoring χ' B_k.toLocal, sSub⟩ spCfg.K₁ csCfg.K₂ := by
    rw [hcard_cs]
    exact pullback_extendDepthPost hE_k_sub B_k hUk_twoR hEDPSub
  -- Call `fFinishLight`
  sep_step from (ExtFinishLightIn.mk cSub uSubCfg GSub χ' idMap'
      (subEdges x.G sp kFin) B_k edgeSlice phiC m μ η kSub eOffC)
    with _ hphiOutL hwbIn hwbOut hSubR2 hU3R2 hMetaL3 hTag2L3
  -- Unwrap `iterFrame` and reassemble all split slices + `extSplitDSCleared`
  sep_apply (show frameWrap iterFrame =
      Assn.free (x.cCfg.uArr + mSub) (m - mSub) *
      Assn.free (x.cCfg.vArr + mSub) (m - mSub) *
      Assn.free (x.cCfg.phiArr + mSub) (m - mSub) *
      Assn.free (x.uCfg.recBase + 9 * mSub) (9 * x.uCfg.m - 9 * mSub) *
      Assn.free (x.uCfg.freeIdBase + mSub) (x.uCfg.m - mSub) *
      Assn.free (x.uCfg.edgeOwnerBase + mSub) (x.uCfg.m - mSub) *
      Assn.free (x.uCfg.activeFansBase + (2 * mSub + 2)) (2 * x.uCfg.m + 2 - (2 * mSub + 2)) *
      Assn.list (ctx.pool + 18 * m) (out.lightEdgesL.take (4 * eOffC)) *
      Assn.list (ctx.pool + 18 * m + (4 * eOffC + 4 * mSub)) (out.lightEdgesL.drop (4 * eOffC + 4 * mSub)) *
      Assn.list (ctx.pool + 22 * m) (out.lightFansL.take (8 * fOffC)) *
      Assn.list (ctx.pool + 22 * m + (8 * fOffC + 8 * uSub)) (out.lightFansL.drop (8 * fOffC + 8 * uSub)) *
      Assn.free (ctx.pool + 30 * m + 3 * mSub) (3 * m - 3 * mSub) from
    frameWrap_eq iterFrame)
  sep_apply (subCol_free_to_shrink x.cCfg mSub twoR).symm
  sep_apply (ufan3_free_to_shrink x.uCfg mSub twoR).symm
  sep_apply (subCol_free_split_shrink ctx.cH x.cCfg hmSub_le).symm
  sep_apply (ufan3_free_split_shrink ctx.uH x.uCfg hmSub_leU).symm
  sep_apply (extSplitDSCleared_eq ctx.cH ctx.uH x.cCfg x.uCfg).symm
  sep_apply (free_split_le (ctx.pool + 30 * m) (show 3 * mSub ≤ 3 * m by omega)).symm
  sep_apply (show Assn.list (ctx.pool + 22 * m + 8 * fOffC) (flatFans fanListSub) =
      Assn.list (ctx.pool + 22 * m + 8 * fOffC) ((out.lightFansL.drop (8 * fOffC)).take (8 * uSub)) by
    rw [hfanSlice_eq])
  sep_apply (list_split3 (ctx.pool + 22 * m) out.lightFansL (off := 8 * fOffC) (len := 8 * uSub)
    (by omega)).symm
  sep_apply (list_split3 (ctx.pool + 18 * m) out.lightEdgesL (off := 4 * eOffC) (len := 4 * mSub)
    (by omega)).symm
  -- Update `eOff := eOff + mSub`, build next invariant, and execute final `fOff := fOff + uSub`
  sep_step
  obtain ⟨resL, hDoneL, hUntouchedL⟩ := hinv_1.res_exists
  let resL' : Fin η → ColorExtendResult ℕ :=
    Function.update resL kFin ⟨pullbackColoring χ' B_k.toLocal, sSub⟩
  have hMetaAll : DictPreservesMeta ctx.ds₂ ds := hMetaToSelf.trans hMetaL3
  have hFitAll : SubDictColorsFit μ ds := subDictColorsFit_of_meta hMetaAll ctx.hSP.colorsFit
  have hKFitAll : SubDictKeysFit x.cCfg.n ds := subDictKeysFit_of_meta hMetaAll ctx.hSP.keysFit
  have hTag2All : DictTag2Empty ds := hTag2L3 hTag2L2
  have hSubRAll : subColReadyState x.cCfg.dictH x.cCfg.dictK ds := hSubR2
  have hU3RAll : ufan3ReadyState x.uCfg.dictH x.uCfg.dictK ds := hU3R2
  have hinv_next : ExtLightLoopInv x.cCfg x.uCfg x.G x.χ x.U η spCfg.K₁ csCfg.K₂ sp ctx.hSpPost
      out.fanCntL out.edgeCntL kStarVal ctx.ds₂ (t + 1)
      (eOffC + mSub) (fOffC + uSub) parentPhiOut ds := by
    refine ⟨?_, ?_, hphiOutL, hSubRAll, hU3RAll, hFitAll, hKFitAll, hTag2All, hMetaAll, ⟨resL', ?_, ?_⟩⟩
    · rw [List.take_succ_eq_append_getElem ht, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton, ← hinv_1.eOff_eq, ← List.getD_eq_getElem _ _ ht]
    · rw [List.take_succ_eq_append_getElem ht, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton, ← hinv_1.fOff_eq, ← List.getD_eq_getElem _ _ ht]
    · intro j hj hkj
      by_cases hjt : j = t
      · subst hjt
        have hkf : (⟨ks.getD j 0, hkj⟩ : Fin η) = kFin := Fin.ext rfl
        rw [hkf]
        refine ⟨by simpa [resL'] using hEDP_pull, fun e he => ?_⟩
        simpa [resL', pullbackColoring] using hwbIn e he
      · have hj_lt : j < t := by omega
        have hne_val : ks.getD j 0 ≠ kSub := by
          rw [List.getD_eq_getElem _ _ (by omega), show kSub = ks[t]'ht from List.getD_eq_getElem _ _ ht]
          exact fun heq => hjt ((List.Nodup.getElem_inj_iff
            (lightKsPrefix_nodup out.fanCntL kStarVal η)).mp heq)
        have hne_fin : (⟨ks.getD j 0, hkj⟩ : Fin η) ≠ kFin :=
          fun heq => hne_val (congrArg Fin.val heq)
        obtain ⟨hedp_j, hphi_j⟩ := hDoneL j hj_lt hkj
        have hupd_ne : resL' ⟨ks.getD j 0, hkj⟩ = resL ⟨ks.getD j 0, hkj⟩ :=
          Function.update_of_ne hne_fin _ _
        refine ⟨by rw [hupd_ne]; exact hedp_j, fun e he => ?_⟩
        have he_lt : e < m := Finset.mem_range.mp
          (ctx.hSP.graphInv.edges_eq ▸ subEdges_subset_edges ctx.hSpPost.2.2.1 ⟨ks.getD j 0, hkj⟩ he)
        have hdisj_e : e ∉ subEdges x.G sp kFin :=
          Finset.disjoint_left.mp
            (pairwise_disjoint_subEdges ctx.hSpPost.2.2.1 ctx.hSpPost.2.2.2.2.1 hne_fin) he
        rw [hwbOut e he_lt hdisj_e, hupd_ne]
        exact hphi_j e he
    · intro e he hnotAny
      have hnotCur : e ∉ subEdges x.G sp kFin := hnotAny t (by omega) hkSub_lt
      rw [hwbOut e he hnotCur]
      exact hUntouchedL e he (fun j hj hkj => hnotAny j (by omega) hkj)
  sep_step

/-! ### Phase 1b: Single light-child iteration (`extendProg_light_iter`) -/

attribute [local irreducible] frameWrap
  extSplitDSCleared extSplitLightFrame
  lightKsPrefix lightMetaPrefix lightEdgeSumPrefix lightFanSumPrefix lightLoopCostRem
  swapAPrefix swapBPrefix subEdgeList subFanList renumSubFanList flatFans
  renumGraph renumColoring renumUFans lightEdgeBij edgeBijCast SwapSpec.toEdgeBij
  extendCostBound extendDepth in
private theorem extendProg_light_iter {w N : ℕ} {dp : RDictProcs} {p : Program}
    {self fLoadLight fFinishLight : ℕ} {spCfg : SparsifyProgCfg} {csCfg : ColorSmallProgCfg}
    {isPriv : ℕ → Bool} {R : ℕ → Regs → DictState → Assn}
    (hw : 15 < 2 ^ w)
    (hrec : OMeets (rdictOracle w dp isPriv) w p self
      ((extendProgOSpec w (extendProgCfgOf spCfg csCfg)).below
        (fun x _ => extendDepth x.cCfg.μ x.η) N))
    (hLoadL : OMeets (rdictOracle w dp isPriv) w p fLoadLight
      ((extLoadLightSpec w).withCost fun q _ => 1050 * q.mSub + 700))
    (hFinL : OMeets (rdictOracle w dp isPriv) w p fFinishLight
      ((extFinishLightSpec w).withCost fun q _ => 760 * q.cCfg.m + 900))
    (ctx : ExtRecCtx w spCfg csCfg N)
    (t : ℕ) (kSubv mSubv uSubv rv eOffC fOffC : ℕ) (phiC : List ℕ) (dsC : DictState)
    (ht : t < (lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).length)
    (hinv_1 : ExtLightLoopInv ctx.x.cCfg ctx.x.uCfg ctx.x.G ctx.x.χ ctx.x.U ctx.x.η
      spCfg.K₁ csCfg.K₂ ctx.sp ctx.hSpPost ctx.out.fanCntL ctx.out.edgeCntL
      ctx.out.kStar ctx.ds₂ t eOffC fOffC phiC dsC) :
    let J := extendLightInv ctx
    let st := (kSubv, mSubv, uSubv, rv, eOffC, fOffC, phiC, dsC)
    OSE (rdictOracle w dp isPriv) w p extendProgNames
      (J t st).regs (J t st).oracle (J t st).credits (J t st).own
      (extendLightBodyStmt self fLoadLight fFinishLight)
      (outcomePostO (fun ρ ds' => ⨆ b', ((J (t + 1) b').setReg 20 t).assn ρ ds') R) := by
  dsimp only [extendProgNames, extendLightInv, extendLightBodyStmt]
  set extCfg := extendProgCfgOf spCfg csCfg
  set x := ctx.x
  set m := x.cCfg.m
  set μ := x.cCfg.μ
  set η := x.η
  set twoR := 2 * blockSize μ η
  set out := ctx.out
  set kStarVal := out.kStar
  set mStar := out.edgeCntL.getD kStarVal 0
  set uStar := out.fanCntL.getD kStarVal 0
  set ks := lightKsPrefix out.fanCntL kStarVal η
  set sp := ctx.sp
  have hmatch := ctx.hmatch
  have hη := ctx.hη
  have hμ_gt := ctx.hμ_gt
  have hμ_ltW := ctx.hμ_ltW
  have hctr_half := ctx.hctr_half
  have hdepth_sub_lt := ctx.hdepth_sub_lt
  have hExtW := ctx.hExtW
  have hm_bound : 100 * m + 100 < 2 ^ w := hExtW.m_bound
  have hη_bound : (10 * η + 1) ^ 2 + 100 < 2 ^ w := hExtW.eta_bound
  have hm2 : 2 ≤ m := ctx.hm2
  have hpool49W : ctx.pool + 49 * m < 2 ^ w := ctx.hpool49W
  have hcs := ctx.hcs
  have hSpPost := ctx.hSpPost
  have hSP := ctx.hSP
  have hkStarLt : kStarVal < η := hSP.kStar_lt
  have hlmL : out.lightMetaL.length = 3 * m := hSP.lightMetaL_len
  have hlELen : out.lightEdgesL.length = 4 * m := hSP.lightEdgesL_len
  have hlFLen : out.lightFansL.length = 4 * m := hSP.lightFansL_len
  have hks_len_le_m : 2 * ks.length ≤ m := ctx.hks_len_le_m
  have hks_edge_sum : (ks.map (out.edgeCntL.getD · 0)).sum ≤ m := ctx.hks_edge_sum
  have hks_fan_sum : 2 * (ks.map (out.fanCntL.getD · 0)).sum ≤ m := ctx.hks_fan_sum
  have htwoR_le_μ : twoR ≤ μ := by
    have h1 := activeColors_le μ η
    rw [activeColors_eq_mul_twoR] at h1
    have h2 : twoR ≤ μ / η := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h1)
    exact le_trans h2 (Nat.div_le_self μ η)
  have hphiCLen : phiC.length = m := hinv_1.phiC_len
  set kSub := ks.getD t 0
  have hkSub_mem : kSub ∈ ks := by
    rw [show kSub = ks[t]'ht from List.getD_eq_getElem _ _ ht]
    exact List.getElem_mem ht
  have hkSub_props := mem_lightKsPrefix.mp hkSub_mem
  have hkSub_lt : kSub < η := hkSub_props.1
  have hkSub_ne : kSub ≠ kStarVal := hkSub_props.2.1
  have huSub_pos : 0 < out.fanCntL.getD kSub 0 := hkSub_props.2.2
  let kFin : Fin η := ⟨kSub, hkSub_lt⟩
  set mSub := out.edgeCntL.getD kSub 0
  set uSub := out.fanCntL.getD kSub 0
  have hmeta_t := lightMeta_getD_of_lt hSP.lightMetaL_pre ht
  have hkSub_get : out.lightMetaL.getD (3 * t) 0 = kSub := hmeta_t.1
  have hmSub_get : out.lightMetaL.getD (3 * t + 1) 0 = mSub := hmeta_t.2.1
  have huSub_get : out.lightMetaL.getD (3 * t + 2) 0 = uSub := hmeta_t.2.2
  have htake_eq : ks.take t = lightKsPrefix out.fanCntL kStarVal kSub :=
    lightKsPrefix_take_eq out.fanCntL kStarVal η ht
  have heOff_is_prefix : eOffC = lightEdgeSumPrefix out.fanCntL out.edgeCntL kStarVal kSub := by
    rw [hinv_1.eOff_eq, htake_eq]; unfold lightEdgeSumPrefix; rfl
  have hfOff_is_prefix : fOffC = lightFanSumPrefix out.fanCntL kStarVal kSub := by
    rw [hinv_1.fOff_eq, htake_eq]; unfold lightFanSumPrefix; rfl
  have heOff_eq_arr : out.edgeOffL.getD kSub 0 = eOffC := by
    rw [hSP.edgeOffL_eq kSub hkSub_lt, heOff_is_prefix]
    have hc : kSub ≠ ctx.out.kStar ∧ 0 < ctx.out.fanCntL.getD kSub 0 := ⟨hkSub_ne, huSub_pos⟩
    simp only [eq_true hc, ↓reduceIte]; rfl
  have hfOff_eq_arr : out.fanOffL.getD kSub 0 = fOffC := by
    rw [hSP.fanOffL_eq kSub hkSub_lt, hfOff_is_prefix]
    have hc : kSub ≠ ctx.out.kStar ∧ 0 < ctx.out.fanCntL.getD kSub 0 := ⟨hkSub_ne, huSub_pos⟩
    simp only [eq_true hc, ↓reduceIte]; rfl
  have h2mSub_le : 2 * mSub ≤ m :=
    two_mul_light_le hSP.edgeCntL_len hSP.edgeCntL_sum hkStarLt hkSub_lt hkSub_ne
      (hSP.maxK kSub hkSub_lt huSub_pos)
  have hmSub_le : mSub ≤ m := by omega
  have heOff_add_le : eOffC + mSub ≤ m := by
    have htake1 : ((ks.take (t + 1)).map (out.edgeCntL.getD · 0)).sum = eOffC + mSub := by
      rw [List.take_succ_eq_append_getElem ht, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton, ← hinv_1.eOff_eq, ← List.getD_eq_getElem _ _ ht]
    have hle_all : ((ks.take (t + 1)).map (out.edgeCntL.getD · 0)).sum ≤
        (ks.map (out.edgeCntL.getD · 0)).sum := by
      conv_rhs => rw [← List.take_append_drop (t + 1) ks, List.map_append, List.sum_append]
      omega
    omega
  have hfOff_add_le : 2 * (fOffC + uSub) ≤ m := by
    have htake1 : ((ks.take (t + 1)).map (out.fanCntL.getD · 0)).sum = fOffC + uSub := by
      rw [List.take_succ_eq_append_getElem ht, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton, ← hinv_1.fOff_eq, ← List.getD_eq_getElem _ _ ht]
    have hle_all : ((ks.take (t + 1)).map (out.fanCntL.getD · 0)).sum ≤
        (ks.map (out.fanCntL.getD · 0)).sum := by
      conv_rhs => rw [← List.take_append_drop (t + 1) ks, List.map_append, List.sum_append]
      omega
    omega
  -- Load `kSub, mSub, uSub`
  sep_step
  rw [← List.getD_eq_getElem _ _ (by omega), hkSub_get] at hkSub_1; subst hkSub_1
  sep_step
  rw [← List.getD_eq_getElem _ _ (by omega), hmSub_get] at hmSub_1; subst hmSub_1
  sep_step
  rw [← List.getD_eq_getElem _ _ (by omega), huSub_get] at huSub_1; subst huSub_1
  -- Build subproblem objects for `kFin` via `subproblem_renum_bundle`
  have hE_k_sub : subEdges x.G sp kFin ⊆ x.G.edges := subEdges_subset_edges hSpPost.2.2.1 kFin
  have hE_k_range : subEdges x.G sp kFin ⊆ Finset.range m := hSP.graphInv.edges_eq ▸ hE_k_sub
  have hiff_k : ∀ e < m, out.edgeSubL.getD e 0 = kSub + 1 ↔ e ∈ subEdges x.G sp kFin :=
    fun e he => hSP.edgeSubL_iff e he kFin
  let clsIn : ExtClassifyInput := ⟨x.G, m, μ, x.χ, x.U, η, spCfg.K₁, sp, out.phiL, out.fanList⟩
  have hmSub_card : (subEdges x.G sp kFin).card = mSub := (hSP.edgeCntL_eq kFin).symm
  have hsel_len : (subEdgeList out.edgeSubL kSub m).length = mSub :=
    (subEdgeList_length_eq_card (x := clsIn) hSP.graphInv.edges_eq hSpPost hSP.edgeSubL_iff kFin).trans
      hmSub_card
  let B_k : EdgeBij (subEdges x.G sp kFin) mSub :=
    edgeBijCast (lightEdgeBij (x := clsIn) hSP.graphInv.edges_eq hSpPost hSP.edgeSubL_iff kFin)
      hmSub_card
  have hB_toOrig : ∀ loc < mSub, B_k.toOrig loc = (subEdgeList out.edgeSubL kSub m).getD loc 0 :=
    fun loc _ => (edgeBijCast_toOrig _ hmSub_card loc).trans (by unfold lightEdgeBij; rfl)
  have hB_toLocal : ∀ e ∈ subEdges x.G sp kFin,
      B_k.toLocal e = (subEdgeList out.edgeSubL kSub e).length := by
    intro e he
    have helt : e < m := Finset.mem_range.mp (hE_k_range he)
    have heTag : out.edgeSubL.getD e 0 = kSub + 1 := (hiff_k e helt).mpr he
    rw [edgeBijCast_toLocal]
    unfold lightEdgeBij
    exact subEdgeList_idxOf_eq_length helt heTag
  let GSub := renumGraph x.G hE_k_sub B_k
  let χSub := renumColoring (subColoring sp kFin) B_k.toOrig
  let USub := renumUFans (subUFans sp kFin) B_k.toLocal
  let fanListSub := renumSubFanList B_k.toLocal out.fanList sp kFin
  obtain ⟨hcard_cs, hUk_twoR, hGSub_col, hUSub_sep, hUSub_ne, hfanSub_len0,
    hfanSub_nd, hfanSub_fin, h2uSub_le⟩ :=
    subproblem_renum_bundle hη hμ_gt hcs hSpPost hSP.fanList_nd hSP.fanList_fin B_k
      (by rw [← hSP.fanCntL_eq kFin]; exact huSub_pos)
  have hfanSub_len : fanListSub.length = uSub := hfanSub_len0.trans (hSP.fanCntL_eq kFin).symm
  have hfanList_congr : renumSubFanList (fun e => out.edgeNewIdxL.getD e 0)
      out.fanList sp kFin = fanListSub := by
    refine renumSubFanList_congr (G := x.G) hSP.fanList_fin fun e he => ?_
    have helt : e < m := Finset.mem_range.mp (hE_k_range he)
    have heTag : out.edgeSubL.getD e 0 = kSub + 1 := (hiff_k e helt).mpr he
    rw [hSP.lightNew kFin hkSub_ne huSub_pos e helt heTag, hB_toLocal e he]
  let edgeSlice := (out.lightEdgesL.drop (4 * eOffC)).take (4 * mSub)
  have hedgeSlice_len : edgeSlice.length = 4 * mSub := by
    simp only [edgeSlice, List.length_take, List.length_drop, hlELen]; omega
  have hedgeSlice_get : ∀ loc < mSub,
      edgeSlice.getD (4 * loc) 0 = B_k.toOrig loc ∧
      edgeSlice.getD (4 * loc + 1) 0 = out.uL.getD (B_k.toOrig loc) 0 ∧
      edgeSlice.getD (4 * loc + 2) 0 = out.vL.getD (B_k.toOrig loc) 0 ∧
      edgeSlice.getD (4 * loc + 3) 0 = (χSub loc).getD 0 := by
    intro loc hloc
    have hloc' : loc < (subEdgeList out.edgeSubL kSub m).length := by omega
    have hle := hSP.lightE kFin hkSub_ne huSub_pos loc hloc'
    rw [heOff_eq_arr] at hle
    have hgetj : ∀ j < 4, edgeSlice.getD (4 * loc + j) 0 =
        out.lightEdgesL.getD (4 * (eOffC + loc) + j) 0 := by
      intro j hj
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [edgeSlice, List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [← Nat.add_zero (4 * loc), hgetj 0 (by omega), hgetj 1 (by omega),
        hgetj 2 (by omega), hgetj 3 (by omega), Nat.add_zero]
    have horig_eq : B_k.toOrig loc = (subEdgeList out.edgeSubL kSub m).getD loc 0 :=
      hB_toOrig loc hloc
    simpa [χSub, renumColoring, horig_eq] using hle
  have hfanSlice_eq : (out.lightFansL.drop (8 * fOffC)).take (8 * uSub) =
      flatFans fanListSub := by
    have h1 := hSP.lightFSlices kFin hkSub_ne huSub_pos
    rwa [hfOff_eq_arr, hfanList_congr] at h1
  have hmEqU : x.uCfg.m = m := hmatch.2.1
  have hmSub_leU : mSub ≤ x.uCfg.m := by omega
  -- Split arrays for this light child
  sep_apply extSplitDSCleared_eq ctx.cH ctx.uH x.cCfg x.uCfg
  sep_apply subCol_free_split_shrink ctx.cH x.cCfg hmSub_le
  sep_apply ufan3_free_split_shrink ctx.uH x.uCfg hmSub_leU
  sep_apply subCol_free_to_shrink x.cCfg mSub twoR
  sep_apply ufan3_free_to_shrink x.uCfg mSub twoR
  sep_apply list_split3 (ctx.pool + 18 * m) out.lightEdgesL (off := 4 * eOffC) (len := 4 * mSub)
    (by omega)
  sep_apply list_split3 (ctx.pool + 22 * m) out.lightFansL (off := 8 * fOffC) (len := 8 * uSub)
    (by omega)
  sep_apply (show Assn.list (ctx.pool + 22 * m + 8 * fOffC)
      ((out.lightFansL.drop (8 * fOffC)).take (8 * uSub)) =
      Assn.list (ctx.pool + 22 * m + 8 * fOffC) (flatFans fanListSub) by rw [hfanSlice_eq])
  sep_apply free_split_le (ctx.pool + 30 * m) (show 3 * mSub ≤ 3 * m by omega)
  let iterFrame : Assn :=
    Assn.free (x.cCfg.uArr + mSub) (m - mSub) *
    Assn.free (x.cCfg.vArr + mSub) (m - mSub) *
    Assn.free (x.cCfg.phiArr + mSub) (m - mSub) *
    Assn.free (x.uCfg.recBase + 9 * mSub) (9 * x.uCfg.m - 9 * mSub) *
    Assn.free (x.uCfg.freeIdBase + mSub) (x.uCfg.m - mSub) *
    Assn.free (x.uCfg.edgeOwnerBase + mSub) (x.uCfg.m - mSub) *
    Assn.free (x.uCfg.activeFansBase + (2 * mSub + 2)) (2 * x.uCfg.m + 2 - (2 * mSub + 2)) *
    Assn.list (ctx.pool + 18 * m) (out.lightEdgesL.take (4 * eOffC)) *
    Assn.list (ctx.pool + 18 * m + (4 * eOffC + 4 * mSub)) (out.lightEdgesL.drop (4 * eOffC + 4 * mSub)) *
    Assn.list (ctx.pool + 22 * m) (out.lightFansL.take (8 * fOffC)) *
    Assn.list (ctx.pool + 22 * m + (8 * fOffC + 8 * uSub)) (out.lightFansL.drop (8 * fOffC + 8 * uSub)) *
    Assn.free (ctx.pool + 30 * m + 3 * mSub) (3 * m - 3 * mSub)
  sep_apply (show Assn.free (x.cCfg.uArr + mSub) (m - mSub) *
      Assn.free (x.cCfg.vArr + mSub) (m - mSub) *
      Assn.free (x.cCfg.phiArr + mSub) (m - mSub) *
      Assn.free (x.uCfg.recBase + 9 * mSub) (9 * x.uCfg.m - 9 * mSub) *
      Assn.free (x.uCfg.freeIdBase + mSub) (x.uCfg.m - mSub) *
      Assn.free (x.uCfg.edgeOwnerBase + mSub) (x.uCfg.m - mSub) *
      Assn.free (x.uCfg.activeFansBase + (2 * mSub + 2)) (2 * x.uCfg.m + 2 - (2 * mSub + 2)) *
      Assn.list (ctx.pool + 18 * m) (out.lightEdgesL.take (4 * eOffC)) *
      Assn.list (ctx.pool + 18 * m + (4 * eOffC + 4 * mSub)) (out.lightEdgesL.drop (4 * eOffC + 4 * mSub)) *
      Assn.list (ctx.pool + 22 * m) (out.lightFansL.take (8 * fOffC)) *
      Assn.list (ctx.pool + 22 * m + (8 * fOffC + 8 * uSub)) (out.lightFansL.drop (8 * fOffC + 8 * uSub)) *
      Assn.free (ctx.pool + 30 * m + 3 * mSub) (3 * m - 3 * mSub) =
      frameWrap iterFrame from (frameWrap_eq iterFrame).symm)
  -- Call `fLoadLight`
  have hGSub_ends_slice : ∀ loc < mSub,
      edgeSlice.getD (4 * loc + 1) 0 < x.cCfg.n ∧
      edgeSlice.getD (4 * loc + 2) 0 < x.cCfg.n ∧
      GSub.ends loc = s(edgeSlice.getD (4 * loc + 1) 0, edgeSlice.getD (4 * loc + 2) 0) ∧
      edgeSlice.getD (4 * loc + 3) 0 = (χSub loc).getD 0 := by
    intro loc hloc
    obtain ⟨_, huS, hvS, hpS⟩ := hedgeSlice_get loc hloc
    have horig_lt : B_k.toOrig loc < m := Finset.mem_range.mp (hE_k_range (B_k.toOrig_mem loc hloc))
    obtain ⟨hu1, hv1, hend1⟩ := hSP.graphInv.ends_eq _ horig_lt
    rw [huS, hvS, hpS]
    exact ⟨hu1, hv1, by rw [renumGraph_ends_of_lt x.G hE_k_sub B_k hloc]; exact hend1, rfl⟩
  have hGSub_edges : GSub.edges = Finset.range mSub := renumGraph_edges x.G hE_k_sub B_k
  have hfanSub_sep : IsSeparable GSub twoR χSub fanListSub.toFinset :=
    hfanSub_fin.symm ▸ hUSub_sep.toIsSeparable
  have h2fanSub_le : 2 * fanListSub.length ≤ mSub := h2uSub_le
  have hfOff_fan_le : 8 * (fOffC + fanListSub.length) ≤ 4 * m := by rw [hfanSub_len]; omega
  have hCW_A : SubColWordOk w x.cCfg := hSP.subColWordOk
  have hUW_A : UFan3WordOk w x.uCfg := hSP.ufan3WordOk
  have hCap_A : 16 * m ≤ x.cCfg.dictK := hSP.dictCap_ge
  have hSubRC := hinv_1.subReady
  have hU3RC := hinv_1.u3Ready
  have hFitC := hinv_1.colorsFit
  have hKFitC := hinv_1.keysFit
  have htag2C := hinv_1.tag2Empty
  sep_step from (ExtLoadLightIn.mk x.cCfg x.uCfg GSub χSub mSub twoR eOffC fOffC
      edgeSlice fanListSub) with _ hMetaL1 hTag2L1
  -- Split light-child pool `pool + 49 * m` into `extCfg.poolSize mSub` + tail
  have hlight_pool_le : extCfg.poolSize mSub ≤ extCfg.poolSize m - 49 * m :=
    Nat.le_sub_of_add_le' (extendProgCfgOf_light_pool_le spCfg csCfg h2mSub_le)
  sep_apply free_split_le (ctx.pool + 49 * m) hlight_pool_le
  -- Recursive call `self(ctr >>> 1, cH, uH, eta, poolLight, vScr, etaScr)`
  let cSub := subColCfgShrink x.cCfg mSub twoR
  let uSubCfg := ufan3CfgShrink x.uCfg mSub twoR
  have hmatch_sub : CfgMatch cSub uSubCfg := hmatch.shrink mSub twoR
  have hExtW_light := extendWordOk_light hExtW h2mSub_le
  have hctr_sub : 2 ^ extendDepth cSub.μ η ≤ ctx.ctr >>> 1 := hctr_half
  have hdepth_sub : extendDepth cSub.μ η < N := hdepth_sub_lt
  have hcost_light_eq : extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov
      extCfg.K₁ extCfg.K₂ cSub.m cSub.μ η (decide (USub = ∅)) =
      extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov
        extCfg.K₁ extCfg.K₂ mSub twoR η false := by
    simp only [cSub, subColCfgShrink]; rw [decide_eq_false hUSub_ne]
  have hrem_step := lightLoopCostRem_step (extCfg := extCfg) (twoR := twoR) (η := η)
    (edgeCntL := out.edgeCntL) ht
  sep_apply (show ufan3DS w ctx.uH uSubCfg GSub fanListSub.toFinset idMap' ds =
      ufan3DS w ctx.uH uSubCfg GSub USub idMap' ds by rw [hfanSub_fin])
  sep_apply (show Assn.free (ctx.pool + 49 * m) (extCfg.poolSize mSub) *
      Assn.free ctx.vScr (extCfg.vSize x.cCfg.n) =
      Assn.free (ctx.pool + 49 * m) (extCfg.poolSize cSub.m) *
      Assn.free ctx.vScr (extCfg.vSize cSub.n) from rfl)
  have hTag2_ds : DictTag2Empty ds := hTag2L1 htag2C
  sep_step from (ExtendProgInput.mk cSub uSubCfg GSub χSub USub idMap' η)
    with hTag2L2 hMetaL2 hExtPostSub
  sep_apply (show Assn.free (ctx.pool + 49 * m) (extCfg.poolSize cSub.m) *
      Assn.free ctx.vScr (extCfg.vSize cSub.n) =
      Assn.free (ctx.pool + 49 * m) (extCfg.poolSize mSub) *
      Assn.free ctx.vScr (extCfg.vSize x.cCfg.n) from rfl)
  sep_apply (free_split_le (ctx.pool + 49 * m) hlight_pool_le).symm
  have hrem_z : (lightLoopCostRem extCfg twoR ctx.x.η out.edgeCntL ks t : ℤ) =
      1850 * (mSub : ℤ) + 1800 +
      (extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
        mSub twoR η false : ℤ) +
      (lightLoopCostRem extCfg twoR ctx.x.η out.edgeCntL ks (t + 1) : ℤ) := by
    exact_mod_cast hrem_step
  have hMetaToSelf : DictPreservesMeta ctx.ds₂ ds_1 :=
    hinv_1.preservesMeta.trans (hMetaL1.trans hMetaL2)
  have hedgeSlice_orig : ∀ loc < mSub, edgeSlice.getD (4 * loc) 0 = B_k.toOrig loc :=
    fun loc hloc => (hedgeSlice_get loc hloc).1
  rw [hcost_light_eq]
  have hm_eq_ctx : m = ctx.x.cCfg.m := rfl
  have hmSub_eq_ctx : mSub = ctx.out.edgeCntL.getD ((lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).getD t 0) 0 := rfl
  have hrem_eq_ctx : lightLoopCostRem extCfg twoR ctx.x.η out.edgeCntL ks (t + 1) =
      lightLoopCostRem (extendProgCfgOf spCfg csCfg) (2 * blockSize ctx.x.cCfg.μ ctx.x.η)
        ctx.x.η ctx.out.edgeCntL (lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η) (t + 1) := rfl
  have hstar_eq_ctx : extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
        mStar twoR ctx.x.η false =
      extendCostBound (extendProgCfgOf spCfg csCfg).C_empty (extendProgCfgOf spCfg csCfg).C_base
        (extendProgCfgOf spCfg csCfg).C_ov (extendProgCfgOf spCfg csCfg).K₁ (extendProgCfgOf spCfg csCfg).K₂
        (ctx.out.edgeCntL.getD ctx.out.kStar 0) (2 * blockSize ctx.x.cCfg.μ ctx.x.η) ctx.x.η false := rfl
  refine extendProg_light_finish hFinL ctx t eOffC fOffC phiC dsC ds_1 ht hinv_1 hkSub_lt
    B_k χ' idMap'_1 fanListSub _ hE_k_sub hE_k_range hcard_cs hUk_twoR heOff_add_le hfOff_add_le
    hedgeSlice_orig hfanSlice_eq hTag2L2 hMetaToSelf hExtPostSub ?_
  omega

/-! ### Phase 2a: Heavy-phase finish (`extendProg_heavy_finish`) -/

attribute [local irreducible] frameWrap
  extSplitDSCleared extSplitLightFrame
  lightKsPrefix lightMetaPrefix lightEdgeSumPrefix lightFanSumPrefix lightLoopCostRem
  swapAPrefix swapBPrefix subEdgeList subFanList renumSubFanList flatFans
  renumGraph renumColoring renumUFans lightEdgeBij edgeBijCast SwapSpec.toEdgeBij
  extendCostBound extendDepth in
private theorem extendProg_heavy_finish {w N : ℕ} {dp : RDictProcs} {p : Program}
    {fFinishHeavyA fFinishHeavyB : ℕ}
    {spCfg : SparsifyProgCfg} {csCfg : ColorSmallProgCfg} {isPriv : ℕ → Bool}
    (hFinHA : OMeets (rdictOracle w dp isPriv) w p fFinishHeavyA
      ((extFinishHeavyASpec w).withCost fun q _ => 730 * q.cCfg.m + 1150))
    (hFinHB : OMeets (rdictOracle w dp isPriv) w p fFinishHeavyB
      ((extFinishHeavyBSpec w).withCost fun q _ => 600 * q.cCfg.m + 1000))
    (ctx : ExtRecCtx w spCfg csCfg N)
    (kSubv mSubv uSubv eOffC fOffC : ℕ) (phiF savedOut : List ℕ) (dsC ds₁ : DictState)
    (hinv_1 : ExtLightLoopInv ctx.x.cCfg ctx.x.uCfg ctx.x.G ctx.x.χ ctx.x.U ctx.x.η
      spCfg.K₁ csCfg.K₂ ctx.sp ctx.hSpPost ctx.out.fanCntL ctx.out.edgeCntL
      ctx.out.kStar ctx.ds₂ (lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).length
      eOffC fOffC phiF dsC)
    (hE_star_sub : subEdges ctx.x.G ctx.sp ⟨ctx.out.kStar, ctx.hSP.kStar_lt⟩ ⊆ ctx.x.G.edges)
    (χ' : ℕ → Option ℕ) (idMap' : ℕ → Option (UFan3 ℕ ℕ)) (c : ℤ)
    (hsavedL : savedOut.length = 4 * (ctx.x.cCfg.m - ctx.out.edgeCntL.getD ctx.out.kStar 0))
    (hsavedEq : ∀ idx < ctx.x.cCfg.m - ctx.out.edgeCntL.getD ctx.out.kStar 0,
      let orig := (nonStarList ctx.out.edgeSubL ctx.out.kStar ctx.x.cCfg.m).getD idx 0
      savedOut.getD (4 * idx) 0 = orig ∧
      savedOut.getD (4 * idx + 1) 0 = ctx.out.uL.getD orig 0 ∧
      savedOut.getD (4 * idx + 2) 0 = ctx.out.vL.getD orig 0 ∧
      savedOut.getD (4 * idx + 3) 0 = phiF.getD orig 0)
    (hTag2H2 : DictTag2Empty ds₁)
    (hMetaToSelf : DictPreservesMeta ctx.ds₂ ds₁)
    (hExtPostStar : ∃ sStar, ExtendDepthPost
      (renumGraph ctx.x.G hE_star_sub ctx.hSP.swapSpec.toEdgeBij)
      (2 * blockSize ctx.x.cCfg.μ ctx.x.η)
      (renumColoring (subColoring ctx.sp ⟨ctx.out.kStar, ctx.hSP.kStar_lt⟩)
        ctx.hSP.swapSpec.toEdgeBij.toOrig)
      (renumUFans (subUFans ctx.sp ⟨ctx.out.kStar, ctx.hSP.kStar_lt⟩)
        ctx.hSP.swapSpec.toEdgeBij.toLocal)
      ctx.x.η ⟨χ', sStar⟩ spCfg.K₁ csCfg.K₂)
    (hc : (1330 * (ctx.x.cCfg.m : ℤ) + 2200) ≤ c) :
    let extCfg := extendProgCfgOf spCfg csCfg
    let x := ctx.x
    let m := x.cCfg.m
    let μ := x.cCfg.μ
    let η := x.η
    let twoR := 2 * blockSize μ η
    let out := ctx.out
    let kStarVal := out.kStar
    let mStar := out.edgeCntL.getD kStarVal 0
    let uStar := out.fanCntL.getD kStarVal 0
    let ks := lightKsPrefix out.fanCntL kStarVal η
    let rGap := m - mStar
    let swA := swapAPrefix out.edgeSubL kStarVal mStar
    let swB := swapBPrefix out.edgeSubL kStarVal mStar rGap
    let cStar := subColCfgShrink x.cCfg mStar twoR
    let uStarCfg := ufan3CfgShrink x.uCfg mStar twoR
    let GStar := renumGraph x.G hE_star_sub ctx.hSP.swapSpec.toEdgeBij
    let heavyBackTails : Assn :=
      Assn.free (x.cCfg.uArr + mStar) (m - mStar) *
      Assn.free (x.cCfg.vArr + mStar) (m - mStar) *
      Assn.free (x.cCfg.phiArr + mStar) (m - mStar) *
      Assn.free (x.uCfg.recBase + 9 * mStar) (9 * x.uCfg.m - 9 * mStar) *
      Assn.free (x.uCfg.freeIdBase + mStar) (x.uCfg.m - mStar) *
      Assn.free (x.uCfg.edgeOwnerBase + mStar) (x.uCfg.m - mStar) *
      Assn.free (x.uCfg.activeFansBase + (2 * mStar + 2)) (2 * x.uCfg.m + 2 - (2 * mStar + 2))
    OSE (rdictOracle w dp isPriv) w p extendProgNames
      [ctx.ctr, ctx.cH, ctx.uH, η, ctx.pool, ctx.vScr, ctx.etaScr, ctx.cnt, μ, 0, m, twoR, ctx.s,
       kStarVal, mStar, uStar, ks.length, eOffC, fOffC, ctx.pool + 49 * m, ks.length,
       kSubv, mSubv, uSubv, rGap, ctx.pool + 6 * rGap]
      ds₁ c
      [frameWrap heavyBackTails,
       Assn.list ctx.pool (swA ++ List.replicate (rGap - swA.length) 0),
       Assn.list (ctx.pool + rGap) (swB ++ List.replicate (rGap - swB.length) 0),
       Assn.free (ctx.pool + 6 * rGap) (extCfg.poolSize m - 6 * rGap),
       Assn.list (ctx.pool + 2 * rGap) savedOut,
       subColoringDS w ctx.cH cStar GStar χ' ds₁,
       ufan3DS w ctx.uH uStarCfg GStar ∅ idMap' ds₁,
       Assn.free ctx.vScr (extCfg.vSize x.cCfg.n),
       Assn.free ctx.etaScr (extCfg.etaSize η)]
      (extendHeavyFinishStmt fFinishHeavyA fFinishHeavyB)
      (fun o _ ds' =>
        (extendProgOSpec w extCfg).post x
          [ctx.ctr, ctx.cH, ctx.uH, η, ctx.pool, ctx.vScr, ctx.etaScr] ctx.ds o.value ds') := by
  dsimp only [extendProgNames, extendHeavyFinishStmt]
  set extCfg := extendProgCfgOf spCfg csCfg
  set x := ctx.x
  set m := x.cCfg.m
  set μ := x.cCfg.μ
  set η := x.η
  set twoR := 2 * blockSize μ η
  set out := ctx.out
  set kStarVal := out.kStar
  set mStar := out.edgeCntL.getD kStarVal 0
  set uStar := out.fanCntL.getD kStarVal 0
  set ks := lightKsPrefix out.fanCntL kStarVal η
  set rGap := m - mStar
  set swA := swapAPrefix out.edgeSubL kStarVal mStar
  set swB := swapBPrefix out.edgeSubL kStarVal mStar rGap
  set sp := ctx.sp
  let kStarFin : Fin η := ⟨kStarVal, ctx.hSP.kStar_lt⟩
  let cStar := subColCfgShrink x.cCfg mStar twoR
  let uStarCfg := ufan3CfgShrink x.uCfg mStar twoR
  let BStar : EdgeBij (subEdges x.G sp kStarFin) mStar := ctx.hSP.swapSpec.toEdgeBij
  let GStar := renumGraph x.G hE_star_sub BStar
  let heavyBackTails : Assn :=
    Assn.free (x.cCfg.uArr + mStar) (m - mStar) *
    Assn.free (x.cCfg.vArr + mStar) (m - mStar) *
    Assn.free (x.cCfg.phiArr + mStar) (m - mStar) *
    Assn.free (x.uCfg.recBase + 9 * mStar) (9 * x.uCfg.m - 9 * mStar) *
    Assn.free (x.uCfg.freeIdBase + mStar) (x.uCfg.m - mStar) *
    Assn.free (x.uCfg.edgeOwnerBase + mStar) (x.uCfg.m - mStar) *
    Assn.free (x.uCfg.activeFansBase + (2 * mStar + 2)) (2 * x.uCfg.m + 2 - (2 * mStar + 2))
  have hmatch := ctx.hmatch
  have hmatch_star : CfgMatch cStar uStarCfg := hmatch.shrink mStar twoR
  have hU := ctx.hU
  have hUne := ctx.hUne
  have hη := ctx.hη
  have hμ_gt := ctx.hμ_gt
  have hμ_ltW := ctx.hμ_ltW
  have hm_bound : 100 * m + 100 < 2 ^ w := ctx.hExtW.m_bound
  have hη_bound : (10 * η + 1) ^ 2 + 100 < 2 ^ w := ctx.hExtW.eta_bound
  have hm2 : 2 ≤ m := ctx.hm2
  have hpool49W : ctx.pool + 49 * m < 2 ^ w := ctx.hpool49W
  have hSP := ctx.hSP
  have hs := ctx.hs
  have hkStarLt : kStarVal < η := hSP.kStar_lt
  have hmStarLe : mStar ≤ m := hSP.mStar_le
  have hmEqU : x.uCfg.m = m := hmatch.2.1
  have hmStar_leU : mStar ≤ x.uCfg.m := by omega
  have hCW_A : SubColWordOk w x.cCfg := hSP.subColWordOk
  have hUW_A : UFan3WordOk w x.uCfg := hSP.ufan3WordOk
  have hCap_A : 16 * m ≤ x.cCfg.dictK := hSP.dictCap_ge
  have hGOutA := hSP.graphInv
  have hG_edges_m : x.G.edges = Finset.range x.cCfg.m := hGOutA.edges_eq
  have hswSpec := hSP.swapSpec
  obtain ⟨resLF, hDoneAll, hUntouchedAll⟩ := hinv_1.res_exists
  have hfinH_le : 3 * m + 11 ≤ extCfg.poolSize m - 6 * rGap :=
    Nat.le_sub_of_add_le' (extendProgCfgOf_heavy_finish_le spCfg csCfg hmStarLe)
  sep_apply free_split_le (ctx.pool + 6 * rGap) hfinH_le
  sep_apply (show Assn.free (ctx.pool + 6 * rGap) (3 * m + 11) =
      Assn.free (ctx.pool + 6 * (m - cStar.m)) (3 * m + 11) from rfl)
  -- Call `fFinishHeavyA`
  have hcStar_m_le : cStar.m ≤ m := hmStarLe
  have hcStar_m_eq : cStar.m = mStar := rfl
  have hm_eq_x : m = x.cCfg.m := rfl
  sep_step from (ExtFinishHeavyAIn.mk cStar uStarCfg GStar χ' idMap' m)
    with hGStarOut hphiStarL hphiStarEq hSubRH3 hU3RH3 hMetaH3 hTag2H3
  have huStarL_len : uStarL.length = mStar := hGStarOut.uL_len
  have hvStarL_len : vStarL.length = mStar := hGStarOut.vL_len
  have hphiStarL_len : phiStarL.length = mStar := hphiStarL
  -- Restore full parent-size cleared backing arrays
  sep_apply (show frameWrap heavyBackTails =
      Assn.free (x.cCfg.uArr + mStar) (m - mStar) *
      Assn.free (x.cCfg.vArr + mStar) (m - mStar) *
      Assn.free (x.cCfg.phiArr + mStar) (m - mStar) *
      Assn.free (x.uCfg.recBase + 9 * mStar) (9 * x.uCfg.m - 9 * mStar) *
      Assn.free (x.uCfg.freeIdBase + mStar) (x.uCfg.m - mStar) *
      Assn.free (x.uCfg.edgeOwnerBase + mStar) (x.uCfg.m - mStar) *
      Assn.free (x.uCfg.activeFansBase + (2 * mStar + 2)) (2 * x.uCfg.m + 2 - (2 * mStar + 2)) from
    frameWrap_eq heavyBackTails)
  sep_apply (subCol_free_to_shrink x.cCfg mStar twoR).symm
  sep_apply (ufan3_free_to_shrink x.uCfg mStar twoR).symm
  sep_apply (subCol_free_split_shrink ctx.cH x.cCfg hmStarLe).symm
  sep_apply (ufan3_free_split_shrink ctx.uH x.uCfg hmStar_leU).symm
  -- Combine all `η` subproblems via `heavy_combine_bundle`
  obtain ⟨χComb, uRefComb, vRefComb, hPostFinal, hGComb_col, horigL_len, horigL_nd,
    horigL_fin, hsavedEqComb, hphiStar_le_twoR, hEndsRefComb, hStarAgree, hNonStarAgree⟩ :=
    heavy_combine_bundle hU hη hUne hμ_gt ctx.hcs ctx.hSpPost hGOutA hSP.fanCntL_eq hSP.edgeSubL_iff
      hSP.uStar_pos hswSpec hDoneAll hUntouchedAll hGStarOut hphiStarEq hExtPostStar hsavedEq
  have hMetaToH3 : DictPreservesMeta ctx.ds₂ ds := hMetaToSelf.trans hMetaH3
  have hFitH3 : SubDictColorsFit μ ds := subDictColorsFit_of_meta hMetaToH3 hSP.colorsFit
  have hKFitH3 : SubDictKeysFit x.cCfg.n ds := subDictKeysFit_of_meta hMetaToH3 hSP.keysFit
  have hTag2H3' : DictTag2Empty ds := hTag2H3 hTag2H2
  sep_apply (show
      Assn.list (ctx.pool + 6 * (m - cStar.m)) (uStarL ++ List.replicate (m - cStar.m) 0) *
      Assn.list (ctx.pool + 6 * (m - cStar.m) + m) (vStarL ++ List.replicate (m - cStar.m) 0) *
      Assn.list (ctx.pool + 6 * (m - cStar.m) + 2 * m) (phiStarL ++ List.replicate (m - cStar.m) 0) *
      Assn.list (ctx.pool + 6 * (m - cStar.m) + 3 * m) (parentMetaHeader cStar uStarCfg) =
      Assn.list (ctx.pool + 6 * (x.cCfg.m - mStar)) (uStarL ++ List.replicate (x.cCfg.m - mStar) 0) *
      Assn.list (ctx.pool + 6 * (x.cCfg.m - mStar) + x.cCfg.m) (vStarL ++ List.replicate (x.cCfg.m - mStar) 0) *
      Assn.list (ctx.pool + 6 * (x.cCfg.m - mStar) + 2 * x.cCfg.m) (phiStarL ++ List.replicate (x.cCfg.m - mStar) 0) *
      Assn.list (ctx.pool + 6 * (x.cCfg.m - mStar) + 3 * x.cCfg.m)
        (parentMetaHeader (subColCfgShrink x.cCfg mStar (2 * blockSize x.cCfg.μ η))
          (ufan3CfgShrink x.uCfg mStar (2 * blockSize x.cCfg.μ η))) from rfl)
  -- Call `fFinishHeavyB`
  sep_step from (ExtFinishHeavyBIn.mk x.cCfg x.uCfg x.G χComb η kStarVal mStar
      (subEdges x.G sp kStarFin) swA swB (nonStarList out.edgeSubL kStarVal m) savedOut
      uRefComb vRefComb phiF uStarL vStarL phiStarL)
    with _ hMetaH4 hTag2H4
  sep_apply (show Assn.free ctx.pool (6 * rGap + 3 * m + 11) *
      Assn.free (ctx.pool + 6 * rGap + (3 * m + 11)) (extCfg.poolSize m - 6 * rGap - (3 * m + 11)) =
      Assn.free ctx.pool (extCfg.poolSize m) by
    have h1 := free_split_le ctx.pool (show 6 * rGap + 3 * m + 11 ≤ extCfg.poolSize m by
      have := extendProgCfgOf_heavy_finish_le spCfg csCfg hmStarLe; omega)
    rw [show ctx.pool + (6 * rGap + 3 * m + 11) = ctx.pool + 6 * rGap + (3 * m + 11) by omega,
        show extCfg.poolSize m - (6 * rGap + 3 * m + 11) =
          extCfg.poolSize m - 6 * rGap - (3 * m + 11) by omega] at h1
    exact h1.symm)
  have hMetaFinal : DictPreservesMeta ctx.ds ds_1 :=
    ctx.hMeta₁.trans (hSP.preservesMeta.trans (hMetaToH3.trans hMetaH4))
  have hTag2Final : DictTag2Empty ds_1 := hTag2H4 hTag2H3'
  sep_step

/-! ### Phase 2b: Post-loop heavy child preparation & recursion (`extendProg_heavy_phase`) -/

attribute [local irreducible] frameWrap
  extSplitDSCleared extSplitLightFrame
  lightKsPrefix lightMetaPrefix lightEdgeSumPrefix lightFanSumPrefix lightLoopCostRem
  swapAPrefix swapBPrefix subEdgeList subFanList renumSubFanList flatFans
  renumGraph renumColoring renumUFans lightEdgeBij edgeBijCast SwapSpec.toEdgeBij
  extendCostBound extendDepth in
private theorem extendProg_heavy_phase {w N : ℕ} {dp : RDictProcs} {p : Program}
    {self fPrepHeavy fFinishHeavyA fFinishHeavyB : ℕ}
    {spCfg : SparsifyProgCfg} {csCfg : ColorSmallProgCfg} {isPriv : ℕ → Bool}
    (hw : 15 < 2 ^ w)
    (hrec : OMeets (rdictOracle w dp isPriv) w p self
      ((extendProgOSpec w (extendProgCfgOf spCfg csCfg)).below
        (fun x _ => extendDepth x.cCfg.μ x.η) N))
    (hPrepH : OMeets (rdictOracle w dp isPriv) w p fPrepHeavy
      ((extPrepHeavySpec w).withCost fun q _ => 2050 * q.cCfgPar.m + 800))
    (hFinHA : OMeets (rdictOracle w dp isPriv) w p fFinishHeavyA
      ((extFinishHeavyASpec w).withCost fun q _ => 730 * q.cCfg.m + 1150))
    (hFinHB : OMeets (rdictOracle w dp isPriv) w p fFinishHeavyB
      ((extFinishHeavyBSpec w).withCost fun q _ => 600 * q.cCfg.m + 1000))
    (ctx : ExtRecCtx w spCfg csCfg N)
    (kSubv mSubv uSubv rv eOffC fOffC : ℕ) (phiC : List ℕ) (dsC : DictState)
    (hinv_1 : ExtLightLoopInv ctx.x.cCfg ctx.x.uCfg ctx.x.G ctx.x.χ ctx.x.U ctx.x.η
      spCfg.K₁ csCfg.K₂ ctx.sp ctx.hSpPost ctx.out.fanCntL ctx.out.edgeCntL
      ctx.out.kStar ctx.ds₂ (lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η).length
      eOffC fOffC phiC dsC) :
    let J := extendLightInv ctx
    let ks := lightKsPrefix ctx.out.fanCntL ctx.out.kStar ctx.x.η
    let st := (kSubv, mSubv, uSubv, rv, eOffC, fOffC, phiC, dsC)
    OSE (rdictOracle w dp isPriv) w p extendProgNames
      (J ks.length st).regs (J ks.length st).oracle (J ks.length st).credits (J ks.length st).own
      (extendHeavyPhaseStmt self fPrepHeavy fFinishHeavyA fFinishHeavyB)
      (fun o _ ds' =>
        (extendProgOSpec w (extendProgCfgOf spCfg csCfg)).post ctx.x
          [ctx.ctr, ctx.cH, ctx.uH, ctx.x.η, ctx.pool, ctx.vScr, ctx.etaScr] ctx.ds o.value ds') := by
  dsimp only [extendProgNames, extendLightInv, extendHeavyPhaseStmt]
  set extCfg := extendProgCfgOf spCfg csCfg
  set x := ctx.x
  set m := x.cCfg.m
  set μ := x.cCfg.μ
  set η := x.η
  set twoR := 2 * blockSize μ η
  set out := ctx.out
  set kStarVal := out.kStar
  set mStar := out.edgeCntL.getD kStarVal 0
  set uStar := out.fanCntL.getD kStarVal 0
  set ks := lightKsPrefix out.fanCntL kStarVal η
  set rGap := m - mStar
  set swA := swapAPrefix out.edgeSubL kStarVal mStar
  set swB := swapBPrefix out.edgeSubL kStarVal mStar rGap
  set sp := ctx.sp
  let phiF := phiC
  have hmatch := ctx.hmatch
  have hU := ctx.hU
  have hUne := ctx.hUne
  have hη := ctx.hη
  have hμ_gt := ctx.hμ_gt
  have hμ_ltW := ctx.hμ_ltW
  have hctr_half := ctx.hctr_half
  have hdepth_sub_lt := ctx.hdepth_sub_lt
  have hExtW := ctx.hExtW
  have hm_bound : 100 * m + 100 < 2 ^ w := hExtW.m_bound
  have hη_bound : (10 * η + 1) ^ 2 + 100 < 2 ^ w := hExtW.eta_bound
  have hm2 : 2 ≤ m := ctx.hm2
  have h49_le : 49 * m ≤ extCfg.poolSize m := ctx.h49_le
  have hpool49W : ctx.pool + 49 * m < 2 ^ w := ctx.hpool49W
  have hcs := ctx.hcs
  have hSpPost := ctx.hSpPost
  have hSP := ctx.hSP
  have hs := ctx.hs
  have hkStarLt : kStarVal < η := hSP.kStar_lt
  have hmStarLe : mStar ≤ m := hSP.mStar_le
  have h2fl : 2 * out.fanList.length ≤ m := hSP.two_fanList_le
  have hlmL : out.lightMetaL.length = 3 * m := hSP.lightMetaL_len
  have hlELen : out.lightEdgesL.length = 4 * m := hSP.lightEdgesL_len
  have hlFLen : out.lightFansL.length = 4 * m := hSP.lightFansL_len
  have hsFLen : out.starFansL.length = 4 * m := hSP.starFansL_len
  have heSubL : out.edgeSubL.length = m := hSP.edgeSubL_len
  have heNewL : out.edgeNewIdxL.length = m := hSP.edgeNewIdxL_len
  have hphiFLen : phiF.length = m := hinv_1.phiC_len
  have hSubRF := hinv_1.subReady
  have hU3RF := hinv_1.u3Ready
  have hFitF := hinv_1.colorsFit
  have hKFitF := hinv_1.keysFit
  have htag2F := hinv_1.tag2Empty
  have hCW_A : SubColWordOk w x.cCfg := hSP.subColWordOk
  have hUW_A : UFan3WordOk w x.uCfg := hSP.ufan3WordOk
  have hCap_A : 16 * m ≤ x.cCfg.dictK := hSP.dictCap_ge
  have hGOutA := hSP.graphInv
  have hG_edges_m : x.G.edges = Finset.range x.cCfg.m := hGOutA.edges_eq
  have hswSpec := hSP.swapSpec
  obtain ⟨resLF, hDoneAll, hUntouchedAll⟩ := hinv_1.res_exists
  sep_apply extSplitDSCleared_eq ctx.cH ctx.uH x.cCfg x.uCfg
  sep_apply extSplitLightFrame_eq ctx.pool m out
  -- Build heavy-child mathematical objects via `subproblem_renum_bundle`
  let kStarFin : Fin η := ⟨kStarVal, hkStarLt⟩
  have hE_star_sub : subEdges x.G sp kStarFin ⊆ x.G.edges :=
    subEdges_subset_edges hSpPost.2.2.1 kStarFin
  have hE_star_range : subEdges x.G sp kStarFin ⊆ Finset.range m :=
    hGOutA.edges_eq ▸ hE_star_sub
  let BStar : EdgeBij (subEdges x.G sp kStarFin) mStar := hswSpec.toEdgeBij
  let GStar := renumGraph x.G hE_star_sub BStar
  let χStar := renumColoring (subColoring sp kStarFin) BStar.toOrig
  let UStar := renumUFans (subUFans sp kStarFin) BStar.toLocal
  let starFanList := renumSubFanList BStar.toLocal out.fanList sp kStarFin
  obtain ⟨hcard_csStar, hUStar_twoR, hGStar_col, hUStar_sep, hUStar_ne, hstarFan_len0,
    hstarFan_nd, hstarFan_fin, h2uStar_le⟩ :=
    subproblem_renum_bundle hη hμ_gt hcs hSpPost hSP.fanList_nd hSP.fanList_fin BStar
      (by rw [← hSP.fanCntL_eq kStarFin]; exact hSP.uStar_pos)
  have hstarFan_len : starFanList.length = uStar := hstarFan_len0.trans (hSP.fanCntL_eq kStarFin).symm
  have hstarFan_congr : renumSubFanList (fun e => out.edgeNewIdxL.getD e 0)
      out.fanList sp kStarFin = starFanList :=
    renumSubFanList_congr (G := x.G) hSP.fanList_fin fun e he => by
      unfold BStar SwapSpec.toEdgeBij; exact hSP.starNew e he
  -- Prepare `junk1`, `junk2`, `starFansTail`, `junk3` for `extPrepHeavy`
  let junk1 : List ℕ := flatFans out.fanList ++ List.replicate (4 * m - 8 * out.fanList.length) 0
  have hj1Len : junk1.length = 4 * m := by
    simp only [junk1, List.length_append, flatFans_length, List.length_replicate]; omega
  sep_apply (show Assn.list (ctx.pool + 9 * m) (flatFans out.fanList) *
      Assn.free (ctx.pool + 9 * m + 8 * out.fanList.length) (4 * m - 8 * out.fanList.length) =
      Assn.list (ctx.pool + 9 * m) junk1 by
    rw [Assn.free, Assn.list_append, flatFans_length])
  let junk2 : List ℕ := out.lightMetaL ++ out.lightEdgesL ++ out.lightFansL
  have hj2Len : junk2.length = 11 * m := by
    simp only [junk2, List.length_append, hlmL, hlELen, hlFLen]; omega
  sep_apply (show Assn.list (ctx.pool + 15 * m) out.lightMetaL *
      Assn.list (ctx.pool + 18 * m) out.lightEdgesL *
      Assn.list (ctx.pool + 22 * m) out.lightFansL = Assn.list (ctx.pool + 15 * m) junk2 by
    simp only [junk2, Assn.list_append, List.length_append, hlmL, hlELen]
    rw [show ctx.pool + 15 * m + 3 * m = ctx.pool + 18 * m by omega,
        show ctx.pool + 15 * m + (3 * m + 4 * m) = ctx.pool + 22 * m by omega])
  let starFansTail := out.starFansL.drop (8 * starFanList.length)
  have hsfTailLen : starFansTail.length = 4 * m - 8 * starFanList.length := by
    simp only [starFansTail, List.length_drop, hsFLen]
  sep_apply (show Assn.list (ctx.pool + 26 * m) out.starFansL =
      Assn.list (ctx.pool + 26 * m) (flatFans starFanList) *
      Assn.list (ctx.pool + 26 * m + 8 * starFanList.length) starFansTail by
    have htake : out.starFansL.take (8 * starFanList.length) = flatFans starFanList := by
      rw [hstarFan_len, hSP.starFSlice, hstarFan_congr]
    conv_lhs => rw [← List.take_append_drop (8 * starFanList.length) out.starFansL,
      htake, Assn.list_append, flatFans_length])
  let junk3 : List ℕ := [kStarVal, mStar, uStar, ks.length] ++ List.replicate 1 0 ++
    List.replicate 9 0 ++ List.replicate (16 * m - 25) 0
  have hj3Len : junk3.length = 16 * m - 11 := by
    simp only [junk3, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate]; omega
  sep_apply (show Assn.list (ctx.pool + 33 * m + 11) [kStarVal, mStar, uStar, ks.length] *
      Assn.free (ctx.pool + 33 * m + 15) 1 * Assn.free (ctx.pool + 33 * m + 16) 9 *
      Assn.free (ctx.pool + 33 * m + 25) (16 * m - 25) =
      Assn.list (ctx.pool + 33 * m + 11) junk3 by
    simp only [junk3, Assn.free, Assn.list_append, List.length_append,
      List.length_cons, List.length_nil, List.length_replicate])
  -- Split backing arrays to size `mStar` and wrap tails into 1 atom
  have hmEqU : x.uCfg.m = m := hmatch.2.1
  have hmStar_leU : mStar ≤ x.uCfg.m := by omega
  sep_apply subCol_free_split_shrink ctx.cH x.cCfg hmStarLe
  sep_apply ufan3_free_split_shrink ctx.uH x.uCfg hmStar_leU
  sep_apply subCol_free_to_shrink x.cCfg mStar twoR
  sep_apply ufan3_free_to_shrink x.uCfg mStar twoR
  let heavyBackTails : Assn :=
    Assn.free (x.cCfg.uArr + mStar) (m - mStar) *
    Assn.free (x.cCfg.vArr + mStar) (m - mStar) *
    Assn.free (x.cCfg.phiArr + mStar) (m - mStar) *
    Assn.free (x.uCfg.recBase + 9 * mStar) (9 * x.uCfg.m - 9 * mStar) *
    Assn.free (x.uCfg.freeIdBase + mStar) (x.uCfg.m - mStar) *
    Assn.free (x.uCfg.edgeOwnerBase + mStar) (x.uCfg.m - mStar) *
    Assn.free (x.uCfg.activeFansBase + (2 * mStar + 2)) (2 * x.uCfg.m + 2 - (2 * mStar + 2))
  sep_apply (show Assn.free (x.cCfg.uArr + mStar) (m - mStar) *
      Assn.free (x.cCfg.vArr + mStar) (m - mStar) *
      Assn.free (x.cCfg.phiArr + mStar) (m - mStar) *
      Assn.free (x.uCfg.recBase + 9 * mStar) (9 * x.uCfg.m - 9 * mStar) *
      Assn.free (x.uCfg.freeIdBase + mStar) (x.uCfg.m - mStar) *
      Assn.free (x.uCfg.edgeOwnerBase + mStar) (x.uCfg.m - mStar) *
      Assn.free (x.uCfg.activeFansBase + (2 * mStar + 2)) (2 * x.uCfg.m + 2 - (2 * mStar + 2)) =
      frameWrap heavyBackTails from (frameWrap_eq heavyBackTails).symm)
  have hphiF_star : ∀ e ∈ subEdges x.G sp kStarFin, phiF.getD e 0 = (sp.coloring e).getD 0 := by
    intro e he
    have helt : e < m := Finset.mem_range.mp (hE_star_range he)
    refine hUntouchedAll e helt fun j hj hkj hej => ?_
    have hmem_j : ks.getD j 0 ∈ ks := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have hne_val : ks.getD j 0 ≠ kStarVal := (mem_lightKsPrefix.mp hmem_j).2.1
    have hne_fin : (⟨ks.getD j 0, hkj⟩ : Fin η) ≠ kStarFin :=
      fun heq => hne_val (congrArg Fin.val heq)
    exact Finset.disjoint_left.mp
      (pairwise_disjoint_subEdges hSpPost.2.2.1 hSpPost.2.2.2.2.1 hne_fin) hej he
  have hGStar_ends_ref : ∀ loc < mStar,
      out.uL.getD (BStar.toOrig loc) 0 < x.cCfg.n ∧
      out.vL.getD (BStar.toOrig loc) 0 < x.cCfg.n ∧
      GStar.ends loc = s(out.uL.getD (BStar.toOrig loc) 0, out.vL.getD (BStar.toOrig loc) 0) ∧
      (subColoring sp kStarFin (BStar.toOrig loc)).getD 0 = (χStar loc).getD 0 := by
    intro loc hloc
    have horig_lt : BStar.toOrig loc < m := Finset.mem_range.mp (hE_star_range (BStar.toOrig_mem loc hloc))
    obtain ⟨hu1, hv1, hend1⟩ := hGOutA.ends_eq _ horig_lt
    exact ⟨hu1, hv1, by rw [renumGraph_ends_of_lt x.G hE_star_sub BStar hloc]; exact hend1,
      by unfold χStar renumColoring; rfl⟩
  have hGStar_edges : GStar.edges = Finset.range mStar := renumGraph_edges x.G hE_star_sub BStar
  have hstarFan_sep : IsSeparable GStar twoR χStar starFanList.toFinset :=
    hstarFan_fin.symm ▸ hUStar_sep.toIsSeparable
  have h2starFan_le : 2 * starFanList.length ≤ mStar := h2uStar_le
  have huL_len : out.uL.length = m := hGOutA.uL_len
  have hvL_len : out.vL.length = m := hGOutA.vL_len
  have hG_edges_m : x.G.edges = Finset.range m := hGOutA.edges_eq
  have hiff_star : ∀ e < m, out.edgeSubL.getD e 0 = kStarFin.val + 1 ↔
      e ∈ subEdges x.G sp kStarFin := fun e he => hSP.edgeSubL_iff e he kStarFin
  have hstar_new_phi : ∀ e ∈ subEdges x.G sp kStarFin,
      out.edgeNewIdxL.getD e 0 = BStar.toLocal e ∧ phiF.getD e 0 = (sp.coloring e).getD 0 :=
    fun e he => ⟨by unfold BStar SwapSpec.toEdgeBij; exact hSP.starNew e he, hphiF_star e he⟩
  -- Call `fPrepHeavy`
  sep_step from (ExtPrepHeavyIn.mk x.cCfg x.uCfg
      ⟨⟨x.G, m, μ, x.χ, x.U, η, spCfg.K₁, sp, out.phiL, out.fanList⟩,
        out.uL, out.vL, phiF, out.edgeSubL, out.edgeNewIdxL, kStarFin, mStar, BStar⟩
      GStar χStar starFanList starFansTail junk1 junk2 junk3)
    with _ hsavedL hsavedEq hMetaH1 hTag2H1
  -- Merge `pool + 6*rGap` (`49*m - 6*rGap`) with `pool + 49*m` (`poolSize m - 49*m`)
  sep_apply (show Assn.free (ctx.pool + 6 * rGap) (49 * m - 6 * rGap) *
      Assn.free (ctx.pool + 49 * m) (extCfg.poolSize m - 49 * m) =
      Assn.free (ctx.pool + 6 * rGap) (extCfg.poolSize m - 6 * rGap) by
    have h1 := free_split_le (ctx.pool + 6 * rGap)
      (show 49 * m - 6 * rGap ≤ extCfg.poolSize m - 6 * rGap by omega)
    rw [show ctx.pool + 6 * rGap + (49 * m - 6 * rGap) = ctx.pool + 49 * m by omega,
        show extCfg.poolSize m - 6 * rGap - (49 * m - 6 * rGap) = extCfg.poolSize m - 49 * m by omega] at h1
    exact h1.symm)
  have hheavy_pool_le : extCfg.poolSize mStar ≤ extCfg.poolSize m - 6 * rGap :=
    Nat.le_sub_of_add_le' (extendProgCfgOf_heavy_pool_le spCfg csCfg hmStarLe)
  sep_apply free_split_le (ctx.pool + 6 * rGap) hheavy_pool_le
  sep_step
  sep_step; subst hpoolHeavy
  -- Recursive call on heavy child `self(ctr >>> 1, cH, uH, eta, poolHeavy, vScr, etaScr)`
  let cStar := subColCfgShrink x.cCfg mStar twoR
  let uStarCfg := ufan3CfgShrink x.uCfg mStar twoR
  have hmatch_star : CfgMatch cStar uStarCfg := hmatch.shrink mStar twoR
  have hExtW_heavy := extendWordOk_heavy hExtW hmStarLe
  have hctr_star : 2 ^ extendDepth cStar.μ η ≤ ctx.ctr >>> 1 := hctr_half
  have hdepth_star : extendDepth cStar.μ η < N := hdepth_sub_lt
  have hcost_heavy_eq : extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov
      extCfg.K₁ extCfg.K₂ cStar.m cStar.μ η (decide (UStar = ∅)) =
      extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov
        extCfg.K₁ extCfg.K₂ mStar twoR η false := by
    simp only [cStar, subColCfgShrink]; rw [decide_eq_false hUStar_ne]
  sep_apply (show ufan3DS w ctx.uH uStarCfg GStar starFanList.toFinset idMap' ds =
      ufan3DS w ctx.uH uStarCfg GStar UStar idMap' ds by rw [hstarFan_fin])
  sep_apply (show Assn.free (ctx.pool + 6 * rGap) (extCfg.poolSize mStar) *
      Assn.free ctx.vScr (extCfg.vSize x.cCfg.n) =
      Assn.free (ctx.pool + 6 * rGap) (extCfg.poolSize cStar.m) *
      Assn.free ctx.vScr (extCfg.vSize cStar.n) from rfl)
  have hTag2_ds : DictTag2Empty ds := hTag2H1 htag2F
  sep_step from (ExtendProgInput.mk cStar uStarCfg GStar χStar UStar idMap' η)
    with hTag2H2 hMetaH2 hExtPostStar
  sep_apply (show Assn.free (ctx.pool + 6 * rGap) (extCfg.poolSize cStar.m) *
      Assn.free ctx.vScr (extCfg.vSize cStar.n) =
      Assn.free (ctx.pool + 6 * rGap) (extCfg.poolSize mStar) *
      Assn.free ctx.vScr (extCfg.vSize x.cCfg.n) from rfl)
  sep_apply (free_split_le (ctx.pool + 6 * rGap) hheavy_pool_le).symm
  have hMetaToSelf : DictPreservesMeta ctx.ds₂ ds_1 :=
    hinv_1.preservesMeta.trans (hMetaH1.trans hMetaH2)
  have hrem0 : lightLoopCostRem extCfg twoR ctx.x.η out.edgeCntL ks ks.length = 0 :=
    lightLoopCostRem_of_le (le_refl _)
  rw [hcost_heavy_eq, hrem0]
  have hm_eq_ctx : m = ctx.x.cCfg.m := rfl
  refine extendProg_heavy_finish hFinHA hFinHB ctx kSubv mSubv uSubv eOffC fOffC phiF savedOut
    dsC ds_1 hinv_1 hE_star_sub χ' idMap'_1 _ hsavedL hsavedEq hTag2H2 hMetaToSelf
    hExtPostStar ?_
  omega

/-! ### Main specification theorem `extendProg_omeets` -/

attribute [local irreducible] frameWrap
  extSplitDSCleared extSplitLightFrame
  lightKsPrefix lightMetaPrefix lightEdgeSumPrefix lightFanSumPrefix lightLoopCostRem
  swapAPrefix swapBPrefix subEdgeList subFanList renumSubFanList flatFans
  extendCostBound extendDepth in
/-- **Main oracle specification theorem for `extendProg` (Lemma 4.3, Section 7)**:
given `u3Count`, `Color-Small` (`colorSmallProgOSpec`), `Sparsify-Types` (`sparsifyProgOSpec`),
`extSplitAll`, and the 5 light/heavy wrapper procedures under `rdictOracle w dp isPriv`,
`extendProg` meets `extendProgOSpec w (extendProgCfgOf spCfg csCfg)`. -/
theorem extendProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {self fU3Cnt fColorSmall fSparsify fSplitAll
     fLoadLight fFinishLight fPrepHeavy fFinishHeavyA fFinishHeavyB : ℕ}
    {spCfg : SparsifyProgCfg} {csCfg : ColorSmallProgCfg}
    (hw : 15 < 2 ^ w) (hf : dp.isHash self = false)
    (hp : p.procs[self]? = some (extendProg self fU3Cnt fColorSmall fSparsify fSplitAll
      fLoadLight fFinishLight fPrepHeavy fFinishHeavyA fFinishHeavyB))
    (isPriv : ℕ → Bool)
    (hU3Cnt : OMeets (rdictOracle w dp isPriv) w p fU3Cnt
      (((u3CountSpec w).withCost fun _ _ => 35).toOSpec DictState))
    (hCS : OMeets (rdictOracle w dp isPriv) w p fColorSmall
      (colorSmallProgOSpec w csCfg))
    (hSp : OMeets (rdictOracle w dp isPriv) w p fSparsify
      (sparsifyProgOSpec w spCfg))
    (hSplitAll : OMeets (rdictOracle w dp isPriv) w p fSplitAll
      ((extSplitAllSpec w).withCost fun q _ => 1800 * q.cCfg.m + 400 * q.η + 2800))
    (hLoadL : OMeets (rdictOracle w dp isPriv) w p fLoadLight
      ((extLoadLightSpec w).withCost fun q _ => 1050 * q.mSub + 700))
    (hFinL : OMeets (rdictOracle w dp isPriv) w p fFinishLight
      ((extFinishLightSpec w).withCost fun q _ => 760 * q.cCfg.m + 900))
    (hPrepH : OMeets (rdictOracle w dp isPriv) w p fPrepHeavy
      ((extPrepHeavySpec w).withCost fun q _ => 2050 * q.cCfgPar.m + 800))
    (hFinHA : OMeets (rdictOracle w dp isPriv) w p fFinishHeavyA
      ((extFinishHeavyASpec w).withCost fun q _ => 730 * q.cCfg.m + 1150))
    (hFinHB : OMeets (rdictOracle w dp isPriv) w p fFinishHeavyB
      ((extFinishHeavyBSpec w).withCost fun q _ => 600 * q.cCfg.m + 1000)) :
    OMeets (rdictOracle w dp isPriv) w p self
      (extendProgOSpec w (extendProgCfgOf spCfg csCfg)) := by
  set extCfg := extendProgCfgOf spCfg csCfg
  have hO : (rdictOracle w dp isPriv).call self = none := rdictOracle_call_of_not_isHash hf
  refine omeets_of_below (fun x _ => extendDepth x.cCfg.μ x.η) hO hp fun N hrec => ?_
  sep_enter x with hdepthLt hmatch hU hη hctr htag2 hExtW
  have hctr_pos : 0 < ctr := lt_of_lt_of_le (Nat.two_pow_pos _) hctr
  have hctr_lt : ctr < 2 ^ w := hExtW.ctr_lt
  have hm_bound : 100 * x.cCfg.m + 100 < 2 ^ w := hExtW.m_bound
  have hη_bound : (10 * x.η + 1) ^ 2 + 100 < 2 ^ w := hExtW.eta_bound
  have hpool_bound : pool + extCfg.poolSize x.cCfg.m < 2 ^ w := hExtW.pool_bound
  have hvScr_bound : vScr + extCfg.vSize x.cCfg.n < 2 ^ w := hExtW.vScr_bound
  have hetaScr_bound : etaScr + extCfg.etaSize x.η < 2 ^ w := hExtW.etaScr_bound
  -- `if ctr`: automatically closes `ctr = 0` branch since `0 < ctr`
  sep_step
  -- `cnt := fU3Cnt(uH)`
  sep_step from (x.uCfg, x.G, x.U, x.idMap, ds)
  -- `if cnt == 0`
  sep_step
  · -- Case 1: `x.U = ∅`
    have hUempty : x.U = ∅ := Finset.card_eq_zero.mp (hcnt ▸ hcond_1)
    have hcost_empty : extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov
        extCfg.K₁ extCfg.K₂ x.cCfg.m x.cCfg.μ x.η (decide (x.U = ∅)) = 200 := by
      unfold extendCostBound
      simp only [hUempty, decide_true, ↓reduceIte]; rfl
    sep_apply subColoringDS_eq w cH x.cCfg x.G x.χ ds
    have hGraph0 := h; have hState0 := h_1; have hCW0 := h_2
    have hχ0 : x.G.IsPartialColoring x.cCfg.μ x.χ := hState0.proper
    sep_apply subColoringDS_intro hGraph0 hState0 hCW0
    have hPost0 : ∃ s, ExtendDepthPost x.G x.cCfg.μ x.χ x.U x.η ⟨x.χ, s⟩ extCfg.K₁ extCfg.K₂ :=
      ⟨1, hUempty ▸ extendDepthPost_empty hχ0⟩
    rw [hcost_empty]
    sep_step
  · -- `x.U ≠ ∅`: load `mu := mem[cH + 2]`, branch on `mu < 10 * eta + 1`
    have hUne : x.U ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_ne_zero.mp (hcnt ▸ hcond_1))
    have h10η1_lt : 10 * x.η + 1 < 2 ^ w := by
      have hsq : 10 * x.η + 1 ≤ (10 * x.η + 1) ^ 2 := Nat.le_self_pow (by decide) _
      omega
    sep_apply subColoringDS_eq w cH x.cCfg x.G x.χ ds
    have hGraph0 := h; have hState0 := h_1; have hCW0 := h_2
    have hμ_ltW : x.cCfg.μ + 1 < 2 ^ w := hCW0.μ_lt
    sep_step; dsimp [SubColCfg.header] at hmu; subst hmu
    sep_apply subColoringDS_intro hGraph0 hState0 hCW0
    sep_step
    · -- Case 2: `μ ≤ 10 * η` (`Color-Small` base case)
      have hμ_le : x.cCfg.μ ≤ 10 * x.η := by omega
      have hcost_base : extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov
          extCfg.K₁ extCfg.K₂ x.cCfg.m x.cCfg.μ x.η (decide (x.U = ∅)) =
          200 + csCfg.K₂ * (x.cCfg.m * x.cCfg.μ ^ 2 + 1) := by
        unfold extendCostBound
        simp only [hUne, decide_false, Bool.false_eq_true, ↓reduceIte, hμ_le]; rfl
      have hcsW := extendWordOk_to_colorSmall hExtW hη hμ_le
      have hpool_le := extendProgCfgOf_cs_eSize_le spCfg csCfg x.cCfg.m
      have heta_le := extendProgCfgOf_cs_muSize_le spCfg csCfg hη hμ_le
      sep_apply free_split_le pool hpool_le
      sep_apply free_split_le etaScr heta_le
      have hv_eq : extCfg.vSize x.cCfg.n = csCfg.vSize x.cCfg.n := rfl
      sep_apply (show Assn.free vScr (extCfg.vSize x.cCfg.n) =
          Assn.free vScr (csCfg.vSize x.cCfg.n) by rw [hv_eq])
      rw [hcost_base]
      sep_step from (ColorSmallProgInput.mk x.cCfg x.uCfg x.G x.χ x.U x.idMap)
        with htag2' hMeta' hCSPost
      sep_apply (free_split_le pool hpool_le).symm
      sep_apply (free_split_le etaScr heta_le).symm
      sep_apply (show Assn.free vScr (csCfg.vSize x.cCfg.n) =
          Assn.free vScr (extCfg.vSize x.cCfg.n) by rw [hv_eq])
      have hPostBase : ∃ s, ExtendDepthPost x.G x.cCfg.μ x.χ x.U x.η ⟨χ', s⟩ extCfg.K₁ extCfg.K₂ :=
        ⟨1 + csCfg.K₂ * (x.cCfg.m * x.cCfg.μ ^ 2 + 1),
          extendDepthPost_base hU hη hUne hμ_le hCSPost⟩
      sep_step
    · -- Case 3: `10 * η < μ` (recursive case)
      have hμ_gt : 10 * x.η < x.cCfg.μ := by omega
      have hη_ltW : 2 * x.η < 2 ^ w := by omega
      have htwoR_eq : 2 * (x.cCfg.μ / (2 * x.η)) = 2 * blockSize x.cCfg.μ x.η := rfl
      sep_apply subColoringDS_eq w cH x.cCfg x.G x.χ ds
      have hGraph1 := h_3; have hState1 := h_4; have hCW1 := h_5
      sep_step; dsimp [SubColCfg.header] at hm; subst hm
      sep_apply subColoringDS_intro hGraph1 hState1 hCW1
      have htwoR_le_div0 : 2 * blockSize x.cCfg.μ x.η ≤ x.cCfg.μ / x.η := by
        have h1 := activeColors_le x.cCfg.μ x.η
        rw [activeColors_eq_mul_twoR] at h1
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h1)
      have h2r_ltW : 2 * (x.cCfg.μ / (2 * x.η)) < 2 ^ w := by
        change 2 * blockSize x.cCfg.μ x.η < 2 ^ w
        have := Nat.div_le_self x.cCfg.μ x.η; omega
      sep_step; rw [htwoR_eq] at htwoR; subst htwoR
      set m := x.cCfg.m
      set μ := x.cCfg.μ
      set η := x.η
      set twoR := 2 * blockSize μ η
      have htwoR_le_div : twoR ≤ μ / η := htwoR_le_div0
      have hdepth_pos : 1 ≤ extendDepth μ η := extendDepth_pos_of_gt (by omega) hμ_gt
      have hdepth_sub_lt : extendDepth twoR η < N := by
        have h1 := extendDepth_le_pred_of_le_div (by omega : 2 ≤ η) hμ_gt htwoR_le_div
        omega
      have hctr_half : 2 ^ extendDepth twoR η ≤ ctr >>> 1 :=
        ctr_halved_ge_pow_depth hη hμ_gt hctr
      -- Call `fSparsify(cH, uH, eta, pool, etaScr)`
      have hspW := extendWordOk_to_sparsify hExtW
      have hsp_eLe := extendProgCfgOf_sp_eSize_le spCfg csCfg m
      have hsp_ηLe := extendProgCfgOf_sp_etaSize_le spCfg csCfg η
      sep_apply free_split_le pool hsp_eLe
      sep_apply free_split_le etaScr hsp_ηLe
      sep_step from (SparsifyProgInput.mk x.cCfg x.uCfg x.G x.χ x.U x.idMap η)
        with htag2_1 hMeta_1 hSpPost
      sep_apply (free_split_le pool hsp_eLe).symm
      sep_apply (free_split_le etaScr hsp_ηLe).symm
      set sp : SparsifyResult ℕ ℕ η :=
        ⟨χ', U', fun k => colorPairBlock μ η (k.val + 1), spCfg.K₁ * (m * η ^ 4 + 1)⟩
      have hcs : sp.colorSets = fun k : Fin η => colorPairBlock μ η (k.val + 1) := rfl
      have hU'_pos : 1 ≤ U'.card := by
        have h1 : 1 ≤ x.U.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hUne)
        have h2 : x.U.card ≤ 100 * U'.card := hSpPost.2.2.2.2.2.2.2.1
        omega
      have hm2 : 2 ≤ m := by
        have h1 : 2 * U'.card ≤ m := two_mul_ufans_le_m hGraph1.edges_eq hSpPost.2.2.1
        omega
      -- Split `pool` into `49*m` + tail and `etaScr` into `5*η` + tail, then call `fSplitAll`
      have h49_le : 49 * m ≤ extCfg.poolSize m := extendProgCfgOf_49m_le spCfg csCfg m
      have h5η_le : 5 * η ≤ extCfg.etaSize η := extendProgCfgOf_5eta_le spCfg csCfg hη
      have hpool49W : pool + 49 * m < 2 ^ w := by omega
      have heta5W : etaScr + 5 * η < 2 ^ w := by omega
      sep_apply free_split_le pool h49_le
      sep_apply free_split_le etaScr h5η_le
      sep_step from (ExtSplitAIn.mk x.cCfg x.uCfg x.G x.χ x.U η sp spCfg.K₁ idMap')
        with hSP
      sep_apply (free_split_le etaScr h5η_le).symm
      set kStarVal := out.kStar
      set mStar := out.edgeCntL.getD kStarVal 0
      set uStar := out.fanCntL.getD kStarVal 0
      set ks := lightKsPrefix out.fanCntL kStarVal η
      have hkStarLt : kStarVal < η := hSP.kStar_lt
      have hmStarLe : mStar ≤ m := hSP.mStar_le
      have h2fl : 2 * out.fanList.length ≤ m := hSP.two_fanList_le
      -- Read `[kStar, mStar, uStar, tLight]` directly from top-level atom `pool + 33*m + 11`
      sep_step
      simp only [List.getElem_cons_zero] at hkStar; subst hkStar
      sep_step
      have hk1 : pool + 33 * m + 12 - (pool + 33 * x.cCfg.m + 11) = 1 := by omega
      simp only [hk1, List.getElem_cons_succ, List.getElem_cons_zero] at hmStar_1; subst hmStar_1
      sep_step
      have hk2 : pool + 33 * m + 13 - (pool + 33 * x.cCfg.m + 11) = 2 := by omega
      simp only [hk2, List.getElem_cons_succ, List.getElem_cons_zero] at huStar_1; subst huStar_1
      sep_step
      have hk3 : pool + 33 * m + 14 - (pool + 33 * x.cCfg.m + 11) = 3 := by omega
      simp only [hk3, List.getElem_cons_succ, List.getElem_cons_zero] at htLight; subst htLight
      sep_step
      sep_step
      sep_step; subst hpoolLight
      -- Global recursive cost budget and loop entry invariant
      have hmPos : ∀ k < η, 0 < out.fanCntL.getD k 0 → 1 ≤ out.edgeCntL.getD k 0 := by
        intro k hk hpos
        rw [hSP.fanCntL_eq ⟨k, hk⟩] at hpos
        rw [hSP.edgeCntL_eq ⟨k, hk⟩]
        obtain ⟨f0, hf0⟩ := Finset.card_pos.mp hpos
        exact Finset.card_pos.mpr ⟨f0.edge₁, mem_subEdges.mpr (Or.inr ⟨f0, hf0, by simp [UFan3.edges]⟩)⟩
      have hCostMaster := extendProg_cost_rec (spCfg := spCfg) (csCfg := csCfg)
        hη hμ_gt hm2 hSP.fanCntL_len hSP.edgeCntL_len hSP.edgeCntL_sum
        (by have h1 := hSP.fanCntL_sum; omega)
        hkStarLt hSP.uStar_pos hmPos
      have hks_len_le_m : 2 * ks.length ≤ m := by
        have h1 : ks.length ≤ lightFanSumPrefix out.fanCntL kStarVal η :=
          lightKsPrefix_length_le_fanSum out.fanCntL kStarVal η
        have h2 := lightFanSumPrefix_le_sum out.fanCntL kStarVal η (by rw [hSP.fanCntL_len])
        have h3 := hSP.fanCntL_sum; omega
      have hks_edge_sum : (ks.map (out.edgeCntL.getD · 0)).sum ≤ m := by
        have h1 := lightEdgeSumPrefix_le_sum out.fanCntL out.edgeCntL kStarVal η (by rw [hSP.edgeCntL_len])
        unfold lightEdgeSumPrefix at h1
        exact le_trans h1 hSP.edgeCntL_sum
      have hks_fan_sum : 2 * (ks.map (out.fanCntL.getD · 0)).sum ≤ m := by
        have h1 := lightFanSumPrefix_le_sum out.fanCntL kStarVal η (by rw [hSP.fanCntL_len])
        unfold lightFanSumPrefix at h1
        change (ks.map (out.fanCntL.getD · 0)).sum ≤ out.fanCntL.sum at h1
        have h2 := hSP.fanCntL_sum; omega
      have hcost_rec : extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov
          extCfg.K₁ extCfg.K₂ m μ η (decide (x.U = ∅)) =
          extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov
            extCfg.K₁ extCfg.K₂ m μ η false := by
        simp [hUne]
      rw [hcost_rec]
      have hcm : ((spCfg.K₁ * (x.cCfg.m * η ^ 4 + 1) : ℕ) : ℤ) +
          (6500 * (x.cCfg.m : ℤ) + 500 * (η : ℤ) + 7000) +
          (lightLoopCostRem extCfg twoR η out.edgeCntL ks 0 : ℤ) +
          (extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
            mStar twoR η false : ℤ) ≤
          (extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
            m μ η false : ℤ) := by
        exact_mod_cast hCostMaster
      have hinv0 : ExtLightLoopInv x.cCfg x.uCfg x.G x.χ x.U η spCfg.K₁ csCfg.K₂ sp hSpPost
          out.fanCntL out.edgeCntL kStarVal ds_2 0 0 0 out.phiL ds_2 := by
        refine ⟨by simp, by simp, hSP.phiL_len, hSP.subReady, hSP.u3Ready, hSP.colorsFit,
          hSP.keysFit, hSP.tag2Empty, DictPreservesMeta.refl ds_2, ⟨fun k => ⟨subColoring sp k, 1⟩, ?_, ?_⟩⟩
        · intro j hj; omega
        · intro e he _; exact hSP.phiL_eq e he
      let ctx : ExtRecCtx w spCfg csCfg N :=
        ⟨x, ds, ds_1, ds_2, ctr, cH, uH, pool, vScr, etaScr, cnt, s, sp, idMap', out,
         hmatch, hU, hUne, hη, hμ_gt, hμ_ltW, hctr_half, hdepth_sub_lt, hExtW, hm2,
         h49_le, hpool49W, hMeta_1, hcs, hSpPost, hSP, hs,
         hks_len_le_m, hks_edge_sum, hks_fan_sum⟩
      -- Light-child loop `for t in 0 .. ks.length`, delegating body and heavy phase to modular helpers
      sep_for
        (fun t (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × DictState) =>
          let (kSubv, mSubv, uSubv, rv, eOffv, fOffv, phiCv, dsCv) := st
          ⟨[ctr, cH, uH, η, pool, vScr, etaScr, cnt, μ, rv, m, twoR, s,
            kStarVal, mStar, uStar, ks.length, eOffv, fOffv, pool + 49 * m, t, kSubv, mSubv, uSubv, 0, 0],
           dsCv,
           t ≤ ks.length ∧
           ExtLightLoopInv x.cCfg x.uCfg x.G x.χ x.U η spCfg.K₁ csCfg.K₂
             sp hSpPost out.fanCntL out.edgeCntL kStarVal ds_2 t eOffv fOffv phiCv dsCv,
           (lightLoopCostRem extCfg twoR η out.edgeCntL ks t : ℤ) +
           (extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
             mStar twoR η false : ℤ) +
           (3700 * (m : ℤ) + 3300),
           [extSplitDSCleared cH uH x.cCfg x.uCfg,
            extSplitLightFrame pool m out,
            Assn.list (pool + 8 * m) phiCv,
            Assn.list (pool + 15 * m) out.lightMetaL,
            Assn.list (pool + 18 * m) out.lightEdgesL,
            Assn.list (pool + 22 * m) out.lightFansL,
            Assn.free (pool + 30 * m) (3 * m),
            Assn.list (pool + 33 * m) (parentMetaHeader x.cCfg x.uCfg),
            Assn.list (pool + 33 * m + 11) [kStarVal, mStar, uStar, ks.length],
            Assn.free (pool + 49 * m) (extCfg.poolSize m - 49 * m),
            Assn.free vScr (extCfg.vSize x.cCfg.n),
            Assn.free etaScr (extCfg.etaSize η)]⟩)
        with ⟨kSubv, mSubv, uSubv, rv, eOffC, fOffC, phiC, dsC⟩
      · exact extendProg_light_iter hw hrec hLoadL hFinL ctx t
          kSubv mSubv uSubv rv eOffC fOffC phiC dsC hhi hinv_1
      · exact extendProg_heavy_phase hw hrec hPrepH hFinHA hFinHB ctx
          kSubv mSubv uSubv rv eOffC fOffC phiC dsC hinv_1

end

end VizingDet.Prog
