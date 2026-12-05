module

public import VizingDet.Prog.Extend.LightPhases

/-!
# Heavy-Child Execution and Parent-Reconstruction Wrappers (`Extend-Coloring`)

Three straight-line wrapper procedures (3 to 5 calls each) implementing the heavy-child phase of
`extendProg`:

1. `extPrepHeavy`: saves the `r = m - mStar` non-star edges into `pool + 2 * r`, packs `kStar`'s
   edges into `(starU, starV, starPhi)`, initializes shrunk `(subColoringDS, ufan3DS)` for `kStar`,
   and zeroes `pool[6 * r .. 49 * m - 1]` so only `6 * r` words remain live across the heavy-child
   recursive call.
2. `extFinishHeavyA`: snapshots the heavy child's headers into `metaBuf2 = pool + 6 * r + 3 * m`,
   extracts `kStar`'s `(u, v, updated_phi)` into `recU/V/Phi` at `pool + 6 * r`, and clears the
   heavy child's `(subColoringDS, ufan3DS)`.
3. `extFinishHeavyB`: decodes `kStar`'s colors, undoes the `s` swaps, restores the `r` saved
   non-star edges, rebuilds the parent's `(subColoringDS, empty ufan3DS)` with the combined
   coloring, and zeroes `pool[0 .. 6 * r + 3 * m + 10]`.
-/

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

@[expose] public section

/-! ### 1. `extPrepHeavy`: pack heavy child, build shrunk DS, zero `pool[6*r .. 49*m - 1]` -/

/-- Pack the heavy child `kStar`, build its shrunk `(subColoringDS, ufan3DS)`, save the `r = m - mStar`
non-star edges at `pool + 2 * r`, and zero `pool[6 * r .. 49 * m - 1]`, in `O(m + 1)` oracle steps. -/
wram_def extPrepHeavy (fPackStar fBuild fZero : ℕ)
    (cH, uH, pool, m, kStar, twoR, mStar, uStar) {
  r := m - mStar
  savedNonStar := pool + 2 * r
  starU := pool + 30 * m
  starV := starU + mStar
  starPhi := starV + mStar
  starFans := pool + 26 * m
  metaBuf := pool + 33 * m
  rOut := fPackStar(m, kStar, twoR, pool + 6 * m, pool + 7 * m, pool + 8 * m,
    pool + 13 * m, pool + 14 * m, savedNonStar, starU, starV, starPhi)
  tmp := fBuild(cH, uH, metaBuf, mStar, twoR, starU, starV, starPhi, starFans, uStar)
  tmp := fZero(pool + 6 * r, 49 * m - 6 * r)
  return 0
}

/-- Input bundle for `extPrepHeavy`. -/
structure ExtPrepHeavyIn where
  cCfgPar : SubColCfg
  uCfgPar : UFan3Cfg
  pack : ExtPackStarIn
  GStar : EdgeGraph ℕ ℕ
  χStar : ℕ → Option ℕ
  starFanList : List (UFan3 ℕ ℕ)
  starFansTail : List ℕ
  junk1 : List ℕ
  junk2 : List ℕ
  junk3 : List ℕ

/-- Specification of `extPrepHeavy`. -/
def extPrepHeavySpec (w : ℕ) : OSpec DictState ExtPrepHeavyIn where
  pre := fun q args ds =>
    let m := q.cCfgPar.m
    let twoR := 2 * blockSize q.pack.x.μ q.pack.x.η
    let r := m - q.pack.mStar
    let cSub := subColCfgShrink q.cCfgPar q.pack.mStar twoR
    let uSub := ufan3CfgShrink q.uCfgPar q.pack.mStar twoR
    ⨆ (cH : ℕ) (uH : ℕ) (pool : ℕ),
      ⌜args = [cH, uH, pool, m, q.pack.kStarFin.val, twoR, q.pack.mStar, q.starFanList.length] ∧
        CfgMatch q.cCfgPar q.uCfgPar ∧
        q.pack.x.m = m ∧ q.pack.x.μ = q.cCfgPar.μ ∧
        q.pack.x.G.edges = Finset.range m ∧
        10 ≤ q.pack.x.η ∧ 10 * q.pack.x.η < q.pack.x.μ ∧
        q.pack.x.sp.colorSets = (fun k : Fin q.pack.x.η => colorPairBlock q.pack.x.μ q.pack.x.η (k.val + 1)) ∧
        SparsifyPost q.pack.x.G q.pack.x.μ q.pack.x.χ q.pack.x.U q.pack.x.η q.pack.x.sp q.pack.x.K₁ ∧
        q.pack.mStar ≤ m ∧ 2 ≤ m ∧
        q.pack.uL.length = m ∧ q.pack.vL.length = m ∧ q.pack.pPhiL.length = m ∧
        q.pack.edgeSubL.length = m ∧ q.pack.edgeNewIdxL.length = m ∧
        (∀ e < m, q.pack.edgeSubL.getD e 0 = q.pack.kStarFin.val + 1 ↔
          e ∈ subEdges q.pack.x.G q.pack.x.sp q.pack.kStarFin) ∧
        (∀ e ∈ subEdges q.pack.x.G q.pack.x.sp q.pack.kStarFin,
          q.pack.edgeNewIdxL.getD e 0 = q.pack.B.toLocal e ∧
          q.pack.pPhiL.getD e 0 = (q.pack.x.sp.coloring e).getD 0) ∧
        q.GStar.edges = Finset.range q.pack.mStar ∧
        q.GStar.IsPartialColoring twoR q.χStar ∧
        (∀ loc < q.pack.mStar,
          let orig := q.pack.B.toOrig loc
          q.pack.uL.getD orig 0 < q.cCfgPar.n ∧ q.pack.vL.getD orig 0 < q.cCfgPar.n ∧
          q.GStar.ends loc = s(q.pack.uL.getD orig 0, q.pack.vL.getD orig 0) ∧
          (subColoring q.pack.x.sp q.pack.kStarFin orig).getD 0 = (q.χStar loc).getD 0) ∧
        q.starFanList.Nodup ∧
        2 * q.starFanList.length ≤ q.pack.mStar ∧
        IsSeparable q.GStar twoR q.χStar q.starFanList.toFinset ∧
        q.starFansTail.length = 4 * m - 8 * q.starFanList.length ∧
        q.junk1.length = 4 * m ∧ q.junk2.length = 11 * m ∧ q.junk3.length = 16 * m - 11 ∧
        SubColWordOk w q.cCfgPar ∧ UFan3WordOk w q.uCfgPar ∧
        16 * m ≤ q.cCfgPar.dictK ∧
        subColReadyState q.cCfgPar.dictH q.cCfgPar.dictK ds ∧
        ufan3ReadyState q.uCfgPar.dictH q.uCfgPar.dictK ds ∧
        SubDictColorsFit q.cCfgPar.μ ds ∧
        SubDictKeysFit q.cCfgPar.n ds ∧
        100 * m + 100 < 2 ^ w ∧ q.pack.x.μ + 1 < 2 ^ w ∧
        (10 * q.pack.x.η + 1) ^ 2 + 100 < 2 ^ w ∧
        pool + 49 * m < 2 ^ w⌝ *
      Assn.free cH 7 *
      Assn.free cSub.uArr cSub.m * Assn.free cSub.vArr cSub.m * Assn.free cSub.phiArr cSub.m *
      Assn.free uH 9 *
      Assn.free uSub.recBase (9 * uSub.m) * Assn.free uSub.freeIdBase uSub.m *
      Assn.free uSub.edgeOwnerBase uSub.m * Assn.free uSub.activeFansBase (2 * uSub.m + 2) *
      Assn.free (pool + 2 * r) (6 * m - 2 * r) *
      Assn.list (pool + 6 * m) q.pack.uL *
      Assn.list (pool + 7 * m) q.pack.vL *
      Assn.list (pool + 8 * m) q.pack.pPhiL *
      Assn.list (pool + 9 * m) q.junk1 *
      Assn.list (pool + 13 * m) q.pack.edgeSubL *
      Assn.list (pool + 14 * m) q.pack.edgeNewIdxL *
      Assn.list (pool + 15 * m) q.junk2 *
      Assn.list (pool + 26 * m) (flatFans q.starFanList) *
      Assn.list (pool + 26 * m + 8 * q.starFanList.length) q.starFansTail *
      Assn.free (pool + 30 * m) (3 * m) *
      Assn.list (pool + 33 * m) (parentMetaHeader q.cCfgPar q.uCfgPar) *
      Assn.list (pool + 33 * m + 11) q.junk3
  post := fun q args ds ret ds' =>
    let m := q.cCfgPar.m
    let twoR := 2 * blockSize q.pack.x.μ q.pack.x.η
    let r := m - q.pack.mStar
    let cSub := subColCfgShrink q.cCfgPar q.pack.mStar twoR
    let uSub := ufan3CfgShrink q.uCfgPar q.pack.mStar twoR
    ⨆ (cH : ℕ) (uH : ℕ) (pool : ℕ) (savedOut : List ℕ) (idMap' : ℕ → Option (UFan3 ℕ ℕ)),
      ⌜args = [cH, uH, pool, m, q.pack.kStarFin.val, twoR, q.pack.mStar, q.starFanList.length] ∧
        ret = 0 ∧
        savedOut.length = 4 * r ∧
        (∀ idx < r,
          let orig := (nonStarList q.pack.edgeSubL q.pack.kStarFin.val m).getD idx 0
          savedOut.getD (4 * idx) 0 = orig ∧
          savedOut.getD (4 * idx + 1) 0 = q.pack.uL.getD orig 0 ∧
          savedOut.getD (4 * idx + 2) 0 = q.pack.vL.getD orig 0 ∧
          savedOut.getD (4 * idx + 3) 0 = q.pack.pPhiL.getD orig 0) ∧
        DictPreservesMeta ds ds' ∧
        (DictTag2Empty ds → DictTag2Empty ds')⌝ *
      subColoringDS w cH cSub q.GStar q.χStar ds' *
      ufan3DS w uH uSub q.GStar q.starFanList.toFinset idMap' ds' *
      Assn.list (pool + 2 * r) savedOut *
      Assn.free (pool + 6 * r) (49 * m - 6 * r)

set_option maxHeartbeats 350000 in
attribute [local irreducible] nonStarList flatFans in
theorem extPrepHeavy_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fPackStar fBuild fZero : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extPrepHeavy fPackStar fBuild fZero))
    (isPriv : ℕ → Bool)
    (hPackStar : OMeets (rdictOracle w dp isPriv) w p fPackStar
      (((extSaveNonStarAndPackStarSpec w).withCost fun x _ => 135 * x.x.m + 55).toOSpec DictState))
    (hBuild : OMeets (rdictOracle w dp isPriv) w p fBuild
      ((extBuildSubDSSpec w).withCost fun x _ => 130 * x.1.m + 1480 * x.2.2.2.2.2.2.2.1.length + 460))
    (hZero : OMeets (rdictOracle w dp isPriv) w p fZero
      ((arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extPrepHeavySpec w).withCost fun q _ => 2050 * q.cCfgPar.m + 800) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter q with hmatch hmEq hmuEq hE hη hμ hcs hsp hmStar hm2 huL hvL hpPhiL heSubL heNewL
    hiff hstarInfo hGStarE hGStarCol hGStarEnds hnd h2u hSep hsfTail hj1 hj2 hj3
    hCW hUW hCap hSubR hU3R hFit hKFit hmW hμW hηW hpoolW
  set m := q.cCfgPar.m
  set twoR := 2 * blockSize q.pack.x.μ q.pack.x.η
  set rGap := m - q.pack.mStar
  have htwoR_le : twoR ≤ q.cCfgPar.μ := by
    have h1 := activeColors_le q.pack.x.μ q.pack.x.η
    rw [activeColors_eq_mul_twoR] at h1
    have h2 : twoR ≤ q.pack.x.η * twoR := by
      simpa using Nat.mul_le_mul_right twoR (by omega : 1 ≤ q.pack.x.η)
    have h3 : q.pack.x.η * twoR ≤ q.pack.x.μ := h1
    omega
  have hη2W : q.pack.x.η + 2 < 2 ^ w := by nlinarith
  let cSub := subColCfgShrink q.cCfgPar q.pack.mStar twoR
  let uSub := ufan3CfgShrink q.uCfgPar q.pack.mStar twoR
  have hmatchSub : CfgMatch cSub uSub := CfgMatch.shrink hmatch q.pack.mStar twoR
  have hCWSub : SubColWordOk w cSub := subColWordOk_shrink hCW hmStar htwoR_le
  have hUWSub : UFan3WordOk w uSub := ufan3WordOk_shrink hUW
    (by rw [hmatch.2.1]; exact hmStar) (by rw [hmatch.2.2.1]; exact htwoR_le)
  have hFitSub : SubDictColorsFit cSub.μ ds := subDictColorsFit_mono htwoR_le hFit
  have hKFitSub : SubDictKeysFit cSub.n ds := hKFit
  have hCapSub : 16 * cSub.m ≤ cSub.dictK := by dsimp [cSub, subColCfgShrink]; omega
  have hParMeta : parentMetaHeader (subColCfgShrink cSub m q.cCfgPar.μ)
      (ufan3CfgShrink uSub m q.cCfgPar.μ) = parentMetaHeader q.cCfgPar q.uCfgPar := by
    simp [parentMetaHeader, subColCfgShrink, ufan3CfgShrink, cSub, uSub, m]
  -- Split `pool + 2*rGap` (`6*m - 2*rGap`) into `4*rGap` (savedNonStar) and `6*m - 6*rGap`
  sep_apply (show Assn.free (pool + 2 * rGap) (6 * m - 2 * rGap) =
      Assn.free (pool + 2 * rGap) (4 * rGap) * Assn.free (pool + 6 * rGap) (6 * m - 6 * rGap) by
    have h := free_split_le (pool + 2 * rGap) (show 4 * rGap ≤ 6 * m - 2 * rGap by omega)
    have ha : pool + 2 * rGap + 4 * rGap = pool + 6 * rGap := by omega
    have hb : 6 * m - 2 * rGap - 4 * rGap = 6 * m - 6 * rGap := by omega
    rw [ha, hb] at h; exact h)
  -- Split `pool + 30*m` (`3*m`) into `mStar, mStar, mStar, 3*m - 3*mStar`
  sep_apply (show Assn.free (pool + 30 * m) (3 * m) =
      Assn.free (pool + 30 * m) q.pack.mStar *
      Assn.free (pool + 30 * m + q.pack.mStar) q.pack.mStar *
      Assn.free (pool + 30 * m + q.pack.mStar + q.pack.mStar) q.pack.mStar *
      Assn.free (pool + 30 * m + 3 * q.pack.mStar) (3 * m - 3 * q.pack.mStar) by
    have h1 := free_split_le (pool + 30 * m) (show 3 * q.pack.mStar ≤ 3 * m by omega)
    have h2 := free_split_exact (pool + 30 * m) q.pack.mStar (2 * q.pack.mStar)
    have h3 := free_split_exact (pool + 30 * m + q.pack.mStar) q.pack.mStar q.pack.mStar
    have ha : q.pack.mStar + 2 * q.pack.mStar = 3 * q.pack.mStar := by omega
    have hb : q.pack.mStar + q.pack.mStar = 2 * q.pack.mStar := by omega
    rw [h1, ← ha, h2, ← hb, h3]; ac_rfl)
  sep_step; subst hr
  sep_step; subst hsavedNonStar
  sep_step; subst hstarU
  sep_step; subst hstarV
  sep_step; subst hstarPhi
  sep_step; subst hstarFans
  sep_step; subst hmetaBuf
  have hE' : q.pack.x.G.edges = Finset.range q.pack.x.m := hmEq ▸ hE
  have hmStar' : q.pack.mStar ≤ q.pack.x.m := hmEq ▸ hmStar
  have huL' : q.pack.uL.length = q.pack.x.m := hmEq ▸ huL
  have hvL' : q.pack.vL.length = q.pack.x.m := hmEq ▸ hvL
  have hpPhiL' : q.pack.pPhiL.length = q.pack.x.m := hmEq ▸ hpPhiL
  have heSubL' : q.pack.edgeSubL.length = q.pack.x.m := hmEq ▸ heSubL
  have heNewL' : q.pack.edgeNewIdxL.length = q.pack.x.m := hmEq ▸ heNewL
  have hiff' : ∀ e < q.pack.x.m, q.pack.edgeSubL.getD e 0 = q.pack.kStarFin.val + 1 ↔
      e ∈ subEdges q.pack.x.G q.pack.x.sp q.pack.kStarFin := hmEq ▸ hiff
  sep_apply (show Assn.free (pool + 2 * rGap) (4 * rGap) =
      Assn.free (pool + 2 * rGap) (4 * (q.pack.x.m - q.pack.mStar)) by rw [hmEq])
  sep_step from q.pack with _ hPackPost
  obtain ⟨_, hsavedL, hsUL, hsVL, hsPL, hstarEq, hsavedEq⟩ := hPackPost
  have hsavedL' : savedOut.length = 4 * rGap := by rw [hsavedL, hmEq]
  have hsavedEq' : ∀ idx < rGap,
      let orig := (nonStarList q.pack.edgeSubL q.pack.kStarFin.val m).getD idx 0
      savedOut.getD (4 * idx) 0 = orig ∧
      savedOut.getD (4 * idx + 1) 0 = q.pack.uL.getD orig 0 ∧
      savedOut.getD (4 * idx + 2) 0 = q.pack.vL.getD orig 0 ∧
      savedOut.getD (4 * idx + 3) 0 = q.pack.pPhiL.getD orig 0 := by
    intro idx hidx; rw [← hmEq]; exact hsavedEq idx (by omega)
  have hsUL' : starUOut.length = cSub.m := hsUL
  have hsVL' : starVOut.length = cSub.m := hsVL
  have hsPL' : starPhiOut.length = cSub.m := hsPL
  have hGStarE' : q.GStar.edges = Finset.range cSub.m := hGStarE
  have hGStarCol' : q.GStar.IsPartialColoring cSub.μ q.χStar := hGStarCol
  have hSep' : IsSeparable q.GStar cSub.μ q.χStar q.starFanList.toFinset := hSep
  have hSubR' : subColReadyState cSub.dictH cSub.dictK ds := hSubR
  have hU3R' : ufan3ReadyState uSub.dictH uSub.dictK ds := hU3R
  have hEndsStar : ∀ e < cSub.m,
      starUOut.getD e 0 < cSub.n ∧ starVOut.getD e 0 < cSub.n ∧
      q.GStar.ends e = s(starUOut.getD e 0, starVOut.getD e 0) ∧
      starPhiOut.getD e 0 = (q.χStar e).getD 0 := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := hstarEq e he
    obtain ⟨hn1, hn2, hend, hphi⟩ := hGStarEnds e he
    rw [h1, h2, h3]; exact ⟨hn1, hn2, hend, hphi⟩
  sep_apply (show Assn.list (pool + 33 * m) (parentMetaHeader q.cCfgPar q.uCfgPar) =
      Assn.list (pool + 33 * m)
        (parentMetaHeader (subColCfgShrink cSub m q.cCfgPar.μ)
          (ufan3CfgShrink uSub m q.cCfgPar.μ)) by
    rw [hParMeta])
  sep_step from (cSub, uSub, q.GStar, q.χStar, starUOut, starVOut, starPhiOut, q.starFanList, m, q.cCfgPar.μ)
    with hMeta hTag2
  sep_apply (show Assn.list (pool + 33 * m)
        (parentMetaHeader (subColCfgShrink cSub m q.cCfgPar.μ)
          (ufan3CfgShrink uSub m q.cCfgPar.μ)) =
      Assn.list (pool + 33 * m) (parentMetaHeader q.cCfgPar q.uCfgPar) by
    rw [hParMeta])
  -- Merge `pool[6 * rGap .. 49 * m - 1]` in three small chunks and zero it in one call
  let wipeA : List ℕ :=
    List.replicate (6 * m - 6 * rGap) 0 ++ q.pack.uL ++ q.pack.vL ++ q.pack.pPhiL ++ q.junk1
  have hwipeALen : wipeA.length = 13 * m - 6 * rGap := by
    simp only [wipeA, List.length_append, List.length_replicate, huL, hvL, hpPhiL, hj1]; omega
  sep_apply (show Assn.free (pool + 6 * rGap) (6 * m - 6 * rGap) *
      Assn.list (pool + 6 * m) q.pack.uL * Assn.list (pool + 7 * m) q.pack.vL *
      Assn.list (pool + 8 * m) q.pack.pPhiL * Assn.list (pool + 9 * m) q.junk1 =
      Assn.list (pool + 6 * rGap) wipeA by
    simp only [wipeA, Assn.free, Assn.list_append, List.length_append, List.length_replicate,
      huL, hvL, hpPhiL]
    rw [show pool + 6 * rGap + (6 * m - 6 * rGap) = pool + 6 * m by omega,
        show pool + 6 * rGap + (6 * m - 6 * rGap + m) = pool + 7 * m by omega,
        show pool + 6 * rGap + (6 * m - 6 * rGap + m + m) = pool + 8 * m by omega,
        show pool + 6 * rGap + (6 * m - 6 * rGap + m + m + m) = pool + 9 * m by omega])
  let wipeB : List ℕ :=
    q.pack.edgeSubL ++ q.pack.edgeNewIdxL ++ q.junk2 ++ flatFans q.starFanList ++ q.starFansTail
  have hflatL : (flatFans q.starFanList).length = 8 * q.starFanList.length := flatFans_length _
  have hwipeBLen : wipeB.length = 17 * m := by
    simp only [wipeB, List.length_append, heSubL, heNewL, hj2, hflatL, hsfTail]; omega
  sep_apply (show Assn.list (pool + 13 * m) q.pack.edgeSubL *
      Assn.list (pool + 14 * m) q.pack.edgeNewIdxL * Assn.list (pool + 15 * m) q.junk2 *
      Assn.list (pool + 26 * m) (flatFans q.starFanList) *
      Assn.list (pool + 26 * m + 8 * q.starFanList.length) q.starFansTail =
      Assn.list (pool + 13 * m) wipeB by
    simp only [wipeB, Assn.list_append, List.length_append, heSubL, heNewL, hj2, hflatL]
    rw [show pool + 13 * m + m = pool + 14 * m by omega,
        show pool + 13 * m + (m + m) = pool + 15 * m by omega,
        show pool + 13 * m + (m + m + 11 * m) = pool + 26 * m by omega,
        show pool + 13 * m + (m + m + 11 * m + 8 * q.starFanList.length) =
          pool + 26 * m + 8 * q.starFanList.length by omega])
  let wipeC : List ℕ :=
    starUOut ++ starVOut ++ starPhiOut ++ List.replicate (3 * m - 3 * q.pack.mStar) 0 ++
    parentMetaHeader q.cCfgPar q.uCfgPar ++ q.junk3
  have hmetaL : (parentMetaHeader q.cCfgPar q.uCfgPar).length = 11 := by simp [parentMetaHeader]
  have hwipeCLen : wipeC.length = 19 * m := by
    simp only [wipeC, List.length_append, List.length_replicate, hsUL, hsVL, hsPL, hmetaL, hj3]
    omega
  sep_apply (show Assn.list (pool + 30 * m) starUOut *
      Assn.list (pool + 30 * m + q.pack.mStar) starVOut *
      Assn.list (pool + 30 * m + q.pack.mStar + q.pack.mStar) starPhiOut *
      Assn.free (pool + 30 * m + 3 * q.pack.mStar) (3 * m - 3 * q.pack.mStar) *
      Assn.list (pool + 33 * m) (parentMetaHeader q.cCfgPar q.uCfgPar) *
      Assn.list (pool + 33 * m + 11) q.junk3 =
      Assn.list (pool + 30 * m) wipeC by
    simp only [wipeC, Assn.free, Assn.list_append, List.length_append, List.length_replicate,
      hsUL, hsVL, hsPL, hmetaL]
    rw [show pool + 30 * m + (q.pack.mStar + q.pack.mStar) =
          pool + 30 * m + q.pack.mStar + q.pack.mStar by omega,
        show pool + 30 * m + (q.pack.mStar + q.pack.mStar + q.pack.mStar) =
          pool + 30 * m + 3 * q.pack.mStar by omega,
        show pool + 30 * m + (q.pack.mStar + q.pack.mStar + q.pack.mStar + (3 * m - 3 * q.pack.mStar)) =
          pool + 33 * m by omega,
        show pool + 30 * m + (q.pack.mStar + q.pack.mStar + q.pack.mStar + (3 * m - 3 * q.pack.mStar) + 11) =
          pool + 33 * m + 11 by omega])
  let wipeL : List ℕ := wipeA ++ wipeB ++ wipeC
  have hwipeLen : wipeL.length = 49 * m - 6 * rGap := by
    simp only [wipeL, List.length_append, hwipeALen, hwipeBLen, hwipeCLen]; omega
  sep_apply (show Assn.list (pool + 6 * rGap) wipeA * Assn.list (pool + 13 * m) wipeB *
      Assn.list (pool + 30 * m) wipeC = Assn.list (pool + 6 * rGap) wipeL by
    simp only [wipeL, Assn.list_append, List.length_append, hwipeALen, hwipeBLen]
    rw [show pool + 6 * rGap + (13 * m - 6 * rGap) = pool + 13 * m by omega,
        show pool + 6 * rGap + (13 * m - 6 * rGap + 17 * m) = pool + 30 * m by omega])
  sep_step from wipeL
  rw [hwipeLen]
  sep_step

/-! ### 2. `extFinishHeavyA`: save heavy headers, extract heavy edges, clear heavy DS -/

/-- After the heavy child returns, snapshot its headers into `metaBuf2 = pool + 6 * r + 3 * m`,
extract its `mStar` edges into `recU/V/Phi` at `pool + 6 * r`, and clear its shrunk
`(subColoringDS, ufan3DS)`. Returns `mStar`. -/
wram_def extFinishHeavyA (fSaveH fExtE fSubClr fU3Clr : ℕ) (cH, uH, pool, m) {
  mStar := mem[cH + 1]
  r := m - mStar
  recU := pool + 6 * r
  recV := recU + m
  recPhi := recV + m
  metaBuf2 := recPhi + m
  tmp := fSaveH(cH, uH, metaBuf2)
  tmp := fExtE(cH, recU, recV, recPhi)
  tmp := fSubClr(cH)
  tmp := fU3Clr(uH)
  return mStar
}

/-- Input bundle for `extFinishHeavyA`. -/
structure ExtFinishHeavyAIn where
  cCfg : SubColCfg
  uCfg : UFan3Cfg
  GStar : EdgeGraph ℕ ℕ
  χStar : ℕ → Option ℕ
  idMap : ℕ → Option (UFan3 ℕ ℕ)
  m : ℕ

/-- Specification of `extFinishHeavyA`. -/
def extFinishHeavyASpec (w : ℕ) : OSpec DictState ExtFinishHeavyAIn where
  pre := fun q args ds =>
    let r := q.m - q.cCfg.m
    ⨆ (cH : ℕ) (uH : ℕ) (pool : ℕ),
      ⌜args = [cH, uH, pool, q.m] ∧
        CfgMatch q.cCfg q.uCfg ∧
        q.cCfg.m ≤ q.m ∧
        100 * q.m + 100 < 2 ^ w ∧
        pool + 6 * r + 3 * q.m + 11 ≤ 2 ^ w⌝ *
      subColoringDS w cH q.cCfg q.GStar q.χStar ds *
      ufan3DS w uH q.uCfg q.GStar ∅ q.idMap ds *
      Assn.free (pool + 6 * r) (3 * q.m + 11)
  post := fun q args ds mStarRet ds' =>
    let r := q.m - q.cCfg.m
    ⨆ (cH : ℕ) (uH : ℕ) (pool : ℕ) (uStarL : List ℕ) (vStarL : List ℕ) (phiStarL : List ℕ),
      ⌜args = [cH, uH, pool, q.m] ∧
        mStarRet = q.cCfg.m ∧
        SubColGraphInv q.cCfg q.GStar uStarL vStarL ∧
        phiStarL.length = q.cCfg.m ∧
        (∀ e < q.cCfg.m, phiStarL.getD e 0 = (q.χStar e).getD 0) ∧
        subColReadyState q.cCfg.dictH q.cCfg.dictK ds' ∧
        ufan3ReadyState q.uCfg.dictH q.uCfg.dictK ds' ∧
        DictPreservesMeta ds ds' ∧
        (DictTag2Empty ds → DictTag2Empty ds')⌝ *
      Assn.free cH 7 *
      Assn.free q.cCfg.uArr q.cCfg.m * Assn.free q.cCfg.vArr q.cCfg.m * Assn.free q.cCfg.phiArr q.cCfg.m *
      Assn.free uH 9 *
      Assn.free q.uCfg.recBase (9 * q.uCfg.m) * Assn.free q.uCfg.freeIdBase q.uCfg.m *
      Assn.free q.uCfg.edgeOwnerBase q.uCfg.m * Assn.free q.uCfg.activeFansBase (2 * q.uCfg.m + 2) *
      Assn.list (pool + 6 * r) (uStarL ++ List.replicate r 0) *
      Assn.list (pool + 6 * r + q.m) (vStarL ++ List.replicate r 0) *
      Assn.list (pool + 6 * r + 2 * q.m) (phiStarL ++ List.replicate r 0) *
      Assn.list (pool + 6 * r + 3 * q.m) (parentMetaHeader q.cCfg q.uCfg)

theorem extFinishHeavyA_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fSaveH fExtE fSubClr fU3Clr : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extFinishHeavyA fSaveH fExtE fSubClr fU3Clr))
    (isPriv : ℕ → Bool)
    (hSaveH : OMeets (rdictOracle w dp isPriv) w p fSaveH
      (((extSaveHeadersSpec w).withCost fun _ _ => 170).toOSpec DictState))
    (hExtE : OMeets (rdictOracle w dp isPriv) w p fExtE
      (((extExtractEdgesSpec w).withCost fun x _ => 65 * x.1.m + 75).toOSpec DictState))
    (hSubClr : OMeets (rdictOracle w dp isPriv) w p fSubClr
      ((subColClearSpec w).withCost fun x _ => 150 * x.1.m + 260))
    (hU3Clr : OMeets (rdictOracle w dp isPriv) w p fU3Clr
      ((u3ClearSpec w).withCost fun x _ => 480 * x.1.m + 450)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extFinishHeavyASpec w).withCost fun q _ => 730 * q.cCfg.m + 1150) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter q with hmatch hmStar hmW hpoolW
  set rGap := q.m - q.cCfg.m
  have hmEq : q.uCfg.m = q.cCfg.m := hmatch.2.1
  -- Split `pool + 6 * rGap` (`3 * m + 11`) into `mStar, rGap, mStar, rGap, mStar, rGap, 11`
  sep_apply (show Assn.free (pool + 6 * rGap) (3 * q.m + 11) =
      Assn.free (pool + 6 * rGap) q.cCfg.m *
      Assn.free (pool + 6 * rGap + q.cCfg.m) rGap *
      Assn.free (pool + 6 * rGap + q.m) q.cCfg.m *
      Assn.free (pool + 6 * rGap + q.m + q.cCfg.m) rGap *
      Assn.free (pool + 6 * rGap + 2 * q.m) q.cCfg.m *
      Assn.free (pool + 6 * rGap + 2 * q.m + q.cCfg.m) rGap *
      Assn.free (pool + 6 * rGap + 3 * q.m) 11 by
    have h1 := free_split_exact (pool + 6 * rGap) (3 * q.m) 11
    have h2 := free_split_exact (pool + 6 * rGap) q.m (2 * q.m)
    have h3 := free_split_exact (pool + 6 * rGap + q.m) q.m q.m
    have h4 : Assn.free (pool + 6 * rGap) q.m =
        Assn.free (pool + 6 * rGap) q.cCfg.m * Assn.free (pool + 6 * rGap + q.cCfg.m) rGap :=
      free_split_le (pool + 6 * rGap) hmStar
    have h5 : Assn.free (pool + 6 * rGap + q.m) q.m =
        Assn.free (pool + 6 * rGap + q.m) q.cCfg.m *
          Assn.free (pool + 6 * rGap + q.m + q.cCfg.m) rGap :=
      free_split_le (pool + 6 * rGap + q.m) hmStar
    have h6 : Assn.free (pool + 6 * rGap + 2 * q.m) q.m =
        Assn.free (pool + 6 * rGap + 2 * q.m) q.cCfg.m *
          Assn.free (pool + 6 * rGap + 2 * q.m + q.cCfg.m) rGap :=
      free_split_le (pool + 6 * rGap + 2 * q.m) hmStar
    have h2_eq : Assn.free (pool + 6 * rGap) (3 * q.m) =
        Assn.free (pool + 6 * rGap) q.m * Assn.free (pool + 6 * rGap + q.m) (2 * q.m) := by
      rw [show 3 * q.m = q.m + 2 * q.m by omega]; exact h2
    have h3_eq : Assn.free (pool + 6 * rGap + q.m) (2 * q.m) =
        Assn.free (pool + 6 * rGap + q.m) q.m * Assn.free (pool + 6 * rGap + 2 * q.m) q.m := by
      have h2m : 2 * q.m = q.m + q.m := by omega
      rw [h2m, h3]
      congr 2; omega
    rw [h1, h2_eq, h3_eq, h4, h5, h6]; ac_rfl)
  sep_apply subColoringDS_eq w cH q.cCfg q.GStar q.χStar ds
  have hGraph := h; have hState := h_1; have hCW := h_2
  sep_step; dsimp [SubColCfg.header] at hmStar_1; subst hmStar_1
  sep_apply subColoringDS_intro hGraph hState hCW
  sep_step; subst hr
  sep_step; subst hrecU
  sep_step; subst hrecV
  sep_step; subst hrecPhi
  sep_step; subst hmetaBuf2
  sep_apply (show Assn.free (pool + 6 * rGap + 2 * q.m) q.cCfg.m =
      Assn.free (pool + 6 * rGap + q.m + q.m) q.cCfg.m by congr 1; omega)
  sep_apply (show Assn.free (pool + 6 * rGap + 3 * q.m) 11 =
      Assn.free (pool + 6 * rGap + q.m + q.m + q.m) 11 by congr 1; omega)
  sep_step from (q.cCfg, q.uCfg, q.GStar, q.χStar, ∅, q.idMap, ds)
  sep_step from (q.cCfg, q.GStar, q.χStar, ds) with hGOut hphiOutL hphiOutEq
  sep_step from (q.cCfg, q.GStar, q.χStar) with hNonPhi hSubReady
  sep_apply ufan3DS_of_preservesNonPhi hNonPhi
  sep_step from (q.uCfg, q.GStar, ∅, q.idMap) with hNonPsi hU3Ready
  have hPres : DictPreservesMeta ds ds_2 :=
    (DictPreservesMeta.of_preservesNonPhi hNonPhi).trans
      (DictPreservesMeta.of_preservesNonPsi hNonPsi)
  have hSubReady2 : subColReadyState q.cCfg.dictH q.cCfg.dictK ds_2 :=
    subColReadyState_of_nonPsi hNonPsi hSubReady
  have hTag2Imp : DictTag2Empty ds → DictTag2Empty ds_2 := fun h2 =>
    DictTag2Empty.of_preservesNonPsi hNonPsi (DictTag2Empty.of_preservesNonPhi hNonPhi h2)
  -- Merge `(uStarL, rGap zeros)` etc. into length-`m` lists
  sep_apply (show Assn.list (pool + 6 * rGap) uL_1 * Assn.free (pool + 6 * rGap + q.cCfg.m) rGap =
      Assn.list (pool + 6 * rGap) (uL_1 ++ List.replicate rGap 0) by
    rw [Assn.free, Assn.list_append, hGOut.uL_len])
  sep_apply (show Assn.list (pool + 6 * rGap + q.m) vL_1 * Assn.free (pool + 6 * rGap + q.m + q.cCfg.m) rGap =
      Assn.list (pool + 6 * rGap + q.m) (vL_1 ++ List.replicate rGap 0) by
    rw [Assn.free, Assn.list_append, hGOut.vL_len])
  sep_apply (show Assn.list (pool + 6 * rGap + q.m + q.m) phiL_1 * Assn.free (pool + 6 * rGap + 2 * q.m + q.cCfg.m) rGap =
      Assn.list (pool + 6 * rGap + 2 * q.m) (phiL_1 ++ List.replicate rGap 0) by
    have ha : pool + 6 * rGap + q.m + q.m = pool + 6 * rGap + 2 * q.m := by omega
    rw [ha, Assn.free, Assn.list_append, hphiOutL])
  sep_apply (show Assn.list (pool + 6 * rGap + q.m + q.m + q.m) (parentMetaHeader q.cCfg q.uCfg) =
      Assn.list (pool + 6 * rGap + 3 * q.m) (parentMetaHeader q.cCfg q.uCfg) by congr 1; omega)
  sep_step

/-! ### 3. `extFinishHeavyB`: decode, undo swaps, restore non-star, rebuild parent DS, zero pool -/

/-- Reconstruct the parent's `(u, v, combineColorings)` arrays, rebuild the parent's
`(subColoringDS, empty ufan3DS)`, and zero `pool[0 .. 6 * r + 3 * m + 10]`, in `O(m + 1)` oracle
steps. -/
wram_def extFinishHeavyB (fDec fUndo fRest fBuild fZero : ℕ)
    (cH, uH, pool, m, mu, kStar, twoR, mStar, s) {
  r := m - mStar
  recU := pool + 6 * r
  recV := recU + m
  recPhi := recV + m
  metaBuf2 := recPhi + m
  tmp := fDec(mStar, kStar, twoR, recPhi)
  tmp := fUndo(s, pool, pool + r, recU, recV, recPhi)
  tmp := fRest(r, pool + 2 * r, recU, recV, recPhi)
  tmp := fBuild(cH, uH, metaBuf2, m, mu, recU, recV, recPhi, 0, 0)
  tmp := fZero(pool, 6 * r + 3 * m + 11)
  return 0
}

/-- Input bundle for `extFinishHeavyB`. -/
structure ExtFinishHeavyBIn where
  cCfg : SubColCfg
  uCfg : UFan3Cfg
  G : EdgeGraph ℕ ℕ
  χComb : ℕ → Option ℕ
  η : ℕ
  kStar : ℕ
  mStar : ℕ
  S : Finset ℕ
  swA : List ℕ
  swB : List ℕ
  origL : List ℕ
  savedL : List ℕ
  uRef : List ℕ
  vRef : List ℕ
  pPhiRef : List ℕ
  uStarL : List ℕ
  vStarL : List ℕ
  phiStarL : List ℕ

/-- Specification of `extFinishHeavyB`. -/
def extFinishHeavyBSpec (w : ℕ) : OSpec DictState ExtFinishHeavyBIn where
  pre := fun q args ds =>
    let m := q.cCfg.m
    let twoR := 2 * blockSize q.cCfg.μ q.η
    let r := m - q.mStar
    ⨆ (cH : ℕ) (uH : ℕ) (pool : ℕ),
      ⌜args = [cH, uH, pool, m, q.cCfg.μ, q.kStar, twoR, q.mStar, q.swA.length] ∧
        CfgMatch q.cCfg q.uCfg ∧
        10 ≤ q.η ∧ 10 * q.η < q.cCfg.μ ∧ q.kStar < q.η ∧ q.mStar ≤ m ∧
        SwapSpec m q.mStar q.S q.swA q.swB ∧
        q.origL.length = r ∧ q.origL.Nodup ∧ q.origL.toFinset = Finset.range m \ q.S ∧
        q.savedL.length = 4 * r ∧
        (∀ idx < r,
          let orig := q.origL.getD idx 0
          q.savedL.getD (4 * idx) 0 = orig ∧
          q.savedL.getD (4 * idx + 1) 0 = q.uRef.getD orig 0 ∧
          q.savedL.getD (4 * idx + 2) 0 = q.vRef.getD orig 0 ∧
          q.savedL.getD (4 * idx + 3) 0 = q.pPhiRef.getD orig 0) ∧
        q.uStarL.length = q.mStar ∧ q.vStarL.length = q.mStar ∧ q.phiStarL.length = q.mStar ∧
        (∀ i < q.mStar, q.phiStarL.getD i 0 ≤ twoR) ∧
        q.G.edges = Finset.range m ∧
        q.G.IsPartialColoring q.cCfg.μ q.χComb ∧
        (∀ e < m,
          q.uRef.getD e 0 < q.cCfg.n ∧ q.vRef.getD e 0 < q.cCfg.n ∧
          q.G.ends e = s(q.uRef.getD e 0, q.vRef.getD e 0)) ∧
        (∀ e ∈ q.S,
          q.uStarL.getD (swapInv q.swA q.swB e) 0 = q.uRef.getD e 0 ∧
          q.vStarL.getD (swapInv q.swA q.swB e) 0 = q.vRef.getD e 0 ∧
          (if 0 < q.phiStarL.getD (swapInv q.swA q.swB e) 0
            then q.kStar * twoR + q.phiStarL.getD (swapInv q.swA q.swB e) 0 else 0) =
            (q.χComb e).getD 0) ∧
        (∀ e < m, e ∉ q.S → q.pPhiRef.getD e 0 = (q.χComb e).getD 0) ∧
        SubColWordOk w q.cCfg ∧ UFan3WordOk w q.uCfg ∧
        16 * m ≤ q.cCfg.dictK ∧
        subColReadyState q.cCfg.dictH q.cCfg.dictK ds ∧
        ufan3ReadyState q.uCfg.dictH q.uCfg.dictK ds ∧
        SubDictColorsFit q.cCfg.μ ds ∧
        SubDictKeysFit q.cCfg.n ds ∧
        100 * m + 100 < 2 ^ w ∧ q.cCfg.μ + 1 < 2 ^ w ∧ (10 * q.η + 1) ^ 2 + 100 < 2 ^ w ∧
        pool + 6 * r + 3 * m + 11 ≤ 2 ^ w⌝ *
      Assn.free cH 7 *
      Assn.free q.cCfg.uArr m * Assn.free q.cCfg.vArr m * Assn.free q.cCfg.phiArr m *
      Assn.free uH 9 *
      Assn.free q.uCfg.recBase (9 * q.uCfg.m) * Assn.free q.uCfg.freeIdBase q.uCfg.m *
      Assn.free q.uCfg.edgeOwnerBase q.uCfg.m * Assn.free q.uCfg.activeFansBase (2 * q.uCfg.m + 2) *
      Assn.list pool (q.swA ++ List.replicate (r - q.swA.length) 0) *
      Assn.list (pool + r) (q.swB ++ List.replicate (r - q.swB.length) 0) *
      Assn.list (pool + 2 * r) q.savedL *
      Assn.list (pool + 6 * r) (q.uStarL ++ List.replicate r 0) *
      Assn.list (pool + 6 * r + m) (q.vStarL ++ List.replicate r 0) *
      Assn.list (pool + 6 * r + 2 * m) (q.phiStarL ++ List.replicate r 0) *
      Assn.list (pool + 6 * r + 3 * m)
        (parentMetaHeader (subColCfgShrink q.cCfg q.mStar twoR) (ufan3CfgShrink q.uCfg q.mStar twoR))
  post := fun q args ds ret ds' =>
    let m := q.cCfg.m
    let twoR := 2 * blockSize q.cCfg.μ q.η
    let r := m - q.mStar
    ⨆ (cH : ℕ) (uH : ℕ) (pool : ℕ) (idMap' : ℕ → Option (UFan3 ℕ ℕ)),
      ⌜args = [cH, uH, pool, m, q.cCfg.μ, q.kStar, twoR, q.mStar, q.swA.length] ∧
        ret = 0 ∧
        DictPreservesMeta ds ds' ∧
        (DictTag2Empty ds → DictTag2Empty ds')⌝ *
      subColoringDS w cH q.cCfg q.G q.χComb ds' *
      ufan3DS w uH q.uCfg q.G ∅ idMap' ds' *
      Assn.free pool (6 * r + 3 * m + 11)

theorem extFinishHeavyB_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fDec fUndo fRest fBuild fZero : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extFinishHeavyB fDec fUndo fRest fBuild fZero))
    (isPriv : ℕ → Bool)
    (hDec : OMeets (rdictOracle w dp isPriv) w p fDec
      (((extDecodeStarColorsSpec w).withCost fun x _ => 65 * x.2.1 + 35).toOSpec DictState))
    (hUndo : OMeets (rdictOracle w dp isPriv) w p fUndo
      (((extUndoSwapsSpec w).withCost fun x _ => 85 * x.2.2.2.1.length + 35).toOSpec DictState))
    (hRest : OMeets (rdictOracle w dp isPriv) w p fRest
      (((extRestoreNonStarSpec w).withCost fun x _ => 85 * x.r + 35).toOSpec DictState))
    (hBuild : OMeets (rdictOracle w dp isPriv) w p fBuild
      ((extBuildSubDSSpec w).withCost fun x _ => 130 * x.1.m + 1480 * x.2.2.2.2.2.2.2.1.length + 460))
    (hZero : OMeets (rdictOracle w dp isPriv) w p fZero
      ((arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extFinishHeavyBSpec w).withCost fun q _ => 600 * q.cCfg.m + 1000) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter q with hmatch hη hμ hkStar hmStar hswSpec horigL hnd hfin hsavedL hsavedEq
    huSL hvSL hpSL hpLe hGEdges hGCol hEndsRef hStarAgree hNonStarAgree
    hCW hUW hCap hSubR hU3R hFit hKFit hmW hμW hηW hpoolW
  set m := q.cCfg.m
  set twoR := 2 * blockSize q.cCfg.μ q.η
  set rGap := m - q.mStar
  have hswLenEq : q.swA.length = q.swB.length := hswSpec.length_eq
  have hswLenLe : q.swA.length ≤ rGap := hswSpec.length_le_sub
  have hη2W : q.η + 2 < 2 ^ w := by nlinarith
  have hmEq : q.uCfg.m = m := hmatch.2.1
  -- Split `swapA` and `swapB` into active prefixes of length `s` and zero tails
  sep_apply (show Assn.list pool (q.swA ++ List.replicate (rGap - q.swA.length) 0) =
      Assn.list pool q.swA * Assn.list (pool + q.swA.length) (List.replicate (rGap - q.swA.length) 0) by
    exact Assn.list_append _ _ _)
  sep_apply (show Assn.list (pool + rGap) (q.swB ++ List.replicate (rGap - q.swB.length) 0) =
      Assn.list (pool + rGap) q.swB * Assn.list (pool + rGap + q.swB.length) (List.replicate (rGap - q.swB.length) 0) by
    exact Assn.list_append _ _ _)
  sep_step; subst hr
  sep_step; subst hrecU
  sep_step; subst hrecV
  sep_step; subst hrecPhi
  sep_step; subst hmetaBuf2
  sep_apply (show Assn.list (pool + 6 * rGap + 2 * m) (q.phiStarL ++ List.replicate rGap 0) =
      Assn.list (pool + 6 * rGap + m + m) (q.phiStarL ++ List.replicate rGap 0) by congr 1; omega)
  sep_apply (show Assn.list (pool + 6 * rGap + 3 * m)
        (parentMetaHeader (subColCfgShrink q.cCfg q.mStar twoR) (ufan3CfgShrink q.uCfg q.mStar twoR)) =
      Assn.list (pool + 6 * rGap + m + m + m)
        (parentMetaHeader (subColCfgShrink q.cCfg q.mStar twoR) (ufan3CfgShrink q.uCfg q.mStar twoR)) by
    congr 1; omega)
  have hphiPadLe : ∀ i < q.mStar, (q.phiStarL ++ List.replicate rGap 0).getD i 0 ≤ twoR := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simp [hpSL]; omega), List.getElem_append_left (by omega),
      ← List.getD_eq_getElem _ _ (by omega)]
    exact hpLe i hi
  sep_step from (m, q.mStar, q.cCfg.μ, q.η, q.kStar, q.phiStarL ++ List.replicate rGap 0)
    with hphiDecL hphiDecLow hphiDecHigh
  sep_step from (m, q.mStar, q.S, q.swA, q.swB,
      q.uStarL ++ List.replicate rGap 0, q.vStarL ++ List.replicate rGap 0, phiOut)
    with hu1L hv1L hp1L hUndoEq
  sep_step from (ExtRestoreNonStarIn.mk m rGap q.S q.origL q.savedL q.uRef q.vRef q.pPhiRef
      uOut vOut phiOut_1)
    with hu2L hv2L hp2L hRestStar hRestOther
  -- Prove reconstructed `(uOut_1, vOut_1, phiOut_2)` matches `(G, χComb)` on all `e < m`
  have hRecMatch : ∀ e < m,
      uOut_1.getD e 0 < q.cCfg.n ∧ vOut_1.getD e 0 < q.cCfg.n ∧
      q.G.ends e = s(uOut_1.getD e 0, vOut_1.getD e 0) ∧
      phiOut_2.getD e 0 = (q.χComb e).getD 0 := by
    intro e he
    obtain ⟨huRef_lt, hvRef_lt, hGends_e⟩ := hEndsRef e he
    by_cases heS : e ∈ q.S
    · obtain ⟨hru, hrv, hrp⟩ := hRestStar e heS
      obtain ⟨huu, hvv, hpp⟩ := hUndoEq e heS
      have hloc_lt : swapInv q.swA q.swB e < q.mStar := hswSpec.toEdgeBij.toLocal_lt e heS
      have huPad : (q.uStarL ++ List.replicate rGap 0).getD (swapInv q.swA q.swB e) 0 =
          q.uStarL.getD (swapInv q.swA q.swB e) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [huSL]; omega), List.getElem_append_left (by omega),
          ← List.getD_eq_getElem _ _ (by omega)]
      have hvPad : (q.vStarL ++ List.replicate rGap 0).getD (swapInv q.swA q.swB e) 0 =
          q.vStarL.getD (swapInv q.swA q.swB e) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hvSL]; omega), List.getElem_append_left (by omega),
          ← List.getD_eq_getElem _ _ (by omega)]
      have hpPad : (q.phiStarL ++ List.replicate rGap 0).getD (swapInv q.swA q.swB e) 0 =
          q.phiStarL.getD (swapInv q.swA q.swB e) 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hpSL]; omega), List.getElem_append_left (by omega),
          ← List.getD_eq_getElem _ _ (by omega)]
      obtain ⟨hau, hav, hap⟩ := hStarAgree e heS
      rw [hru, hrv, hrp, huu, hvv, hpp, huPad, hvPad, hphiDecLow _ hloc_lt, hpPad, hau, hav, hap]
      exact ⟨huRef_lt, hvRef_lt, hGends_e, rfl⟩
    · obtain ⟨hru, hrv, hrp⟩ := hRestOther e he heS
      rw [hru, hrv, hrp, hNonStarAgree e he heS]
      exact ⟨huRef_lt, hvRef_lt, hGends_e, rfl⟩
  have hSepEmpty : IsSeparable q.G q.cCfg.μ q.χComb ([] : List (UFan3 ℕ ℕ)).toFinset :=
    ⟨by simp, by simp, by simp⟩
  sep_apply (show Assn.free cH 7 = Assn.free cH 7 * Assn.list 0 (flatFans ([] : List (UFan3 ℕ ℕ))) by
    simp [flatFans])
  sep_step from (q.cCfg, q.uCfg, q.G, q.χComb, uOut_1, vOut_1, phiOut_2,
      ([] : List (UFan3 ℕ ℕ)), q.mStar, twoR) with hMeta hTag2
  -- Reassemble `pool[0 .. 6 * rGap + 3 * m + 10]` and zero it in one call
  let wipeAll : List ℕ :=
    q.swA ++ List.replicate (rGap - q.swA.length) 0 ++
    q.swB ++ List.replicate (rGap - q.swB.length) 0 ++
    q.savedL ++ uOut_1 ++ vOut_1 ++ phiOut_2 ++
    parentMetaHeader (subColCfgShrink q.cCfg q.mStar twoR) (ufan3CfgShrink q.uCfg q.mStar twoR)
  have hmetaL : (parentMetaHeader (subColCfgShrink q.cCfg q.mStar twoR)
      (ufan3CfgShrink q.uCfg q.mStar twoR)).length = 11 := by simp [parentMetaHeader]
  have hwipeAllLen : wipeAll.length = 6 * rGap + 3 * m + 11 := by
    simp only [wipeAll, List.length_append, List.length_replicate, hsavedL, hu2L, hv2L, hp2L, hmetaL]
    omega
  sep_apply (show Assn.list pool q.swA *
      Assn.list (pool + q.swA.length) (List.replicate (rGap - q.swA.length) 0) *
      Assn.list (pool + rGap) q.swB *
      Assn.list (pool + rGap + q.swB.length) (List.replicate (rGap - q.swB.length) 0) *
      Assn.list (pool + 2 * rGap) q.savedL *
      Assn.list (pool + 6 * rGap) uOut_1 *
      Assn.list (pool + 6 * rGap + m) vOut_1 *
      Assn.list (pool + 6 * rGap + m + m) phiOut_2 *
      Assn.list (pool + 6 * rGap + m + m + m)
        (parentMetaHeader (subColCfgShrink q.cCfg q.mStar twoR) (ufan3CfgShrink q.uCfg q.mStar twoR)) =
      Assn.list pool wipeAll by
    simp only [wipeAll, Assn.list_append, List.length_append, List.length_replicate,
      hsavedL, hu2L, hv2L, hp2L]
    have h1 : pool + (q.swA.length + (rGap - q.swA.length)) = pool + rGap := by omega
    have h2 : pool + (q.swA.length + (rGap - q.swA.length) + q.swB.length) = pool + rGap + q.swB.length := by omega
    have h3 : pool + (q.swA.length + (rGap - q.swA.length) + q.swB.length + (rGap - q.swB.length)) = pool + 2 * rGap := by omega
    have h4 : pool + (q.swA.length + (rGap - q.swA.length) + q.swB.length + (rGap - q.swB.length) + 4 * rGap) =
        pool + 6 * rGap := by omega
    have h5 : pool + (q.swA.length + (rGap - q.swA.length) + q.swB.length + (rGap - q.swB.length) + 4 * rGap + m) =
        pool + 6 * rGap + m := by omega
    have h6 : pool + (q.swA.length + (rGap - q.swA.length) + q.swB.length + (rGap - q.swB.length) + 4 * rGap + m + m) =
        pool + 6 * rGap + m + m := by omega
    have h7 : pool + (q.swA.length + (rGap - q.swA.length) + q.swB.length + (rGap - q.swB.length) + 4 * rGap + m + m + m) =
        pool + 6 * rGap + m + m + m := by omega
    rw [h1, h2, h3, h4, h5, h6, h7])
  sep_step from wipeAll
  rw [hwipeAllLen]
  sep_step

end

end VizingDet.Prog
