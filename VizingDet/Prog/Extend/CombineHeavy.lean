module

public import VizingDet.Prog.Extend.CombineLight

/-!
# Heavy-Child Packing and Parent Reconstruction (`Extend-Coloring`)

After all light children have finished and written their decoded colors back into `parentPhi`,
this file prepares the heavy child `kStar` and, after the heavy child returns, reconstructs the
parent's full `(u, v, phi)` arrays matching `combineColorings`:

1. `extSaveNonStarAndPackStar`: scans `e ∈ [0, m)`, copying `kStar`'s edges into `(starU, starV,
   starPhi)` at `edgeNewIdx[e] = swapInv swA swB e` (with colors encoded `c - kStar * twoR`) and
   saving the `r = m - mStar` non-star edges `[e, u, v, parentPhi[e]]` into `savedNonStar`
   (`4 * r` words).
2. `extDecodeStarColors`: decodes `recPhi[0 .. mStar - 1]` in place (`c > 0 ↦ kStar * twoR + c`).
3. `extUndoSwaps`: for `t ∈ [0, s)`, copies `(recU, recV, recPhi)` from `swapA[t]` to `swapB[t]`.
4. `extRestoreNonStar`: for `i ∈ [0, r)`, writes `[orig, u, v, col]` from `savedNonStar` back to
   `(recU, recV, recPhi)[orig]`.
5. `reconstruct_eq_combineColorings`: proves the reconstructed `recPhi` matches
   `combineColorings G sp χ_sub` on every edge `e < m`.
-/

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

@[expose] public section

/-! ### Non-star edge list prefix lemmas -/

/-- Ordered list of edges `e < n` not in `kStar` (`edgeSubL[e] ≠ kStar + 1`). -/
def nonStarList (edgeSubL : List ℕ) (kStar n : ℕ) : List ℕ :=
  (List.range n).filter (fun e => decide (edgeSubL.getD e 0 ≠ kStar + 1))

@[simp] theorem nonStarList_zero (edgeSubL : List ℕ) (kStar : ℕ) :
    nonStarList edgeSubL kStar 0 = [] := rfl

theorem nonStarList_succ (edgeSubL : List ℕ) (kStar n : ℕ) :
    nonStarList edgeSubL kStar (n + 1) =
      if edgeSubL.getD n 0 = kStar + 1 then nonStarList edgeSubL kStar n
      else nonStarList edgeSubL kStar n ++ [n] := by
  unfold nonStarList
  rw [List.range_succ, List.filter_append]
  simp only [List.filter_cons, List.filter_nil]
  by_cases h : edgeSubL.getD n 0 = kStar + 1
  · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.append_nil]
  · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]

theorem nonStarList_nodup (edgeSubL : List ℕ) (kStar n : ℕ) :
    (nonStarList edgeSubL kStar n).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem mem_nonStarList {edgeSubL : List ℕ} {kStar n e : ℕ} :
    e ∈ nonStarList edgeSubL kStar n ↔ e < n ∧ edgeSubL.getD e 0 ≠ kStar + 1 := by
  simp [nonStarList]

theorem nonStarList_prefix (edgeSubL : List ℕ) (kStar : ℕ) {a b : ℕ} (hab : a ≤ b) :
    nonStarList edgeSubL kStar a <+: nonStarList edgeSubL kStar b := by
  have hsplit : List.range b = List.range a ++ (List.range (b - a)).map (a + ·) := by
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
    rw [List.getElem_range]
    by_cases h1 : i < a
    · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_range, List.getElem_map, List.getElem_range]; omega
  unfold nonStarList
  rw [hsplit, List.filter_append]
  exact List.prefix_append _ _

theorem nonStarList_length_le_full (edgeSubL : List ℕ) (kStar m e : ℕ) (he : e ≤ m) :
    (nonStarList edgeSubL kStar e).length ≤ (nonStarList edgeSubL kStar m).length :=
  (nonStarList_prefix edgeSubL kStar he).length_le

theorem nonStarList_toFinset {m kStar : ℕ} {S : Finset ℕ} {edgeSubL : List ℕ}
    (hiff : ∀ e < m, edgeSubL.getD e 0 = kStar + 1 ↔ e ∈ S) :
    (nonStarList edgeSubL kStar m).toFinset = Finset.range m \ S := by
  ext e
  simp only [List.mem_toFinset, mem_nonStarList, Finset.mem_sdiff, Finset.mem_range]
  constructor
  · rintro ⟨he, hne⟩; exact ⟨he, fun hS => hne ((hiff e he).mpr hS)⟩
  · rintro ⟨he, hnotS⟩; exact ⟨he, fun heq => hnotS ((hiff e he).mp heq)⟩

theorem nonStarList_length_eq {m mStar kStar : ℕ} {S : Finset ℕ} {edgeSubL : List ℕ}
    (hsub : S ⊆ Finset.range m) (hcard : S.card = mStar)
    (hiff : ∀ e < m, edgeSubL.getD e 0 = kStar + 1 ↔ e ∈ S) :
    (nonStarList edgeSubL kStar m).length = m - mStar := by
  rw [← List.toFinset_card_of_nodup (nonStarList_nodup edgeSubL kStar m),
    nonStarList_toFinset hiff, Finset.card_sdiff_of_subset hsub, Finset.card_range, hcard]

theorem nonStarList_getElem_of_ne {edgeSubL : List ℕ} {kStar e m : ℕ}
    (he : e < m) (hne : edgeSubL.getD e 0 ≠ kStar + 1) :
    let idx := (nonStarList edgeSubL kStar e).length
    have hlt : idx < (nonStarList edgeSubL kStar m).length := by
      have h1 : idx + 1 = (nonStarList edgeSubL kStar (e + 1)).length := by
        rw [nonStarList_succ]; simp only [hne, ↓reduceIte, List.length_append, List.length_singleton]; rfl
      have h2 := nonStarList_length_le_full edgeSubL kStar m (e + 1) (by omega)
      omega
    (nonStarList edgeSubL kStar m)[idx]'hlt = e := by
  intro idx hlt
  have hpre := nonStarList_prefix edgeSubL kStar (show e + 1 ≤ m by omega)
  have hlt1 : idx < (nonStarList edgeSubL kStar (e + 1)).length := by
    rw [nonStarList_succ]; simp only [hne, ↓reduceIte, List.length_append, List.length_singleton]
    omega
  rw [← hpre.getElem hlt1]
  simp only [nonStarList_succ, hne, ↓reduceIte]
  rw [List.getElem_append_right (le_refl _)]
  simp

/-! ### 1. `extSaveNonStarAndPackStar`: save non-star edges and pack heavy child -/

/-- Scan `e ∈ [0, m)`: if `edgeSub[e] == kStar + 1`, store `(u, v, encC)` at `edgeNewIdx[e]` in
`(starU, starV, starPhi)`; otherwise append `[e, u, v, parentPhi[e]]` to `savedNonStar`.
Runs in `O(m + 1)` steps. -/
wram_def extSaveNonStarAndPackStar (m, kStar, twoR, parentU, parentV, parentPhi,
    edgeSub, edgeNewIdx, savedNonStar, starU, starV, starPhi) {
  rIdx := 0
  target := kStar + 1
  off := kStar * twoR
  for e in 0 .. m {
    tag := mem[edgeSub + e]
    if tag == target {
      loc := mem[edgeNewIdx + e]
      mem[starU + loc] := mem[parentU + e]
      mem[starV + loc] := mem[parentV + e]
      c := mem[parentPhi + e]
      if 0 < c {
        c := c - off
      }
      mem[starPhi + loc] := c
    } else {
      pos := 4 * rIdx
      mem[savedNonStar + pos] := e
      mem[savedNonStar + pos + 1] := mem[parentU + e]
      mem[savedNonStar + pos + 2] := mem[parentV + e]
      mem[savedNonStar + pos + 3] := mem[parentPhi + e]
      rIdx := rIdx + 1
    }
  }
  return rIdx
}

/-- Input bundle for `extSaveNonStarAndPackStar` (using `kStarFin : Fin x.η`). -/
structure ExtPackStarIn where
  x : ExtClassifyInput
  uL : List ℕ
  vL : List ℕ
  pPhiL : List ℕ
  edgeSubL : List ℕ
  edgeNewIdxL : List ℕ
  kStarFin : Fin x.η
  mStar : ℕ
  B : EdgeBij (subEdges x.G x.sp kStarFin) mStar

/-- Postcondition predicate of `extSaveNonStarAndPackStar`. -/
def ExtPackStarPost (q : ExtPackStarIn) (savedOut starUOut starVOut starPhiOut : List ℕ)
    (rRet : ℕ) : Prop :=
  rRet = q.x.m - q.mStar ∧
  savedOut.length = 4 * (q.x.m - q.mStar) ∧
  starUOut.length = q.mStar ∧ starVOut.length = q.mStar ∧ starPhiOut.length = q.mStar ∧
  (∀ loc < q.mStar,
    let orig := q.B.toOrig loc
    starUOut.getD loc 0 = q.uL.getD orig 0 ∧
    starVOut.getD loc 0 = q.vL.getD orig 0 ∧
    starPhiOut.getD loc 0 = (subColoring q.x.sp q.kStarFin orig).getD 0) ∧
  (∀ idx (_hidx : idx < q.x.m - q.mStar),
    let orig := (nonStarList q.edgeSubL q.kStarFin.val q.x.m).getD idx 0
    savedOut.getD (4 * idx) 0 = orig ∧
    savedOut.getD (4 * idx + 1) 0 = q.uL.getD orig 0 ∧
    savedOut.getD (4 * idx + 2) 0 = q.vL.getD orig 0 ∧
    savedOut.getD (4 * idx + 3) 0 = q.pPhiL.getD orig 0)

/-- Specification of `extSaveNonStarAndPackStar`. -/
def extSaveNonStarAndPackStarSpec (w : ℕ) : Spec ExtPackStarIn where
  pre := fun q args =>
    let twoR := 2 * blockSize q.x.μ q.x.η
    ⨆ (parentU : ℕ) (parentV : ℕ) (parentPhi : ℕ) (edgeSub : ℕ) (edgeNewIdx : ℕ)
      (savedNonStar : ℕ) (starU : ℕ) (starV : ℕ) (starPhi : ℕ),
      ⌜args = [q.x.m, q.kStarFin.val, twoR, parentU, parentV, parentPhi,
          edgeSub, edgeNewIdx, savedNonStar, starU, starV, starPhi] ∧
        q.x.G.edges = Finset.range q.x.m ∧
        10 ≤ q.x.η ∧ 10 * q.x.η < q.x.μ ∧
        q.x.sp.colorSets = (fun k : Fin q.x.η => colorPairBlock q.x.μ q.x.η (k.val + 1)) ∧
        SparsifyPost q.x.G q.x.μ q.x.χ q.x.U q.x.η q.x.sp q.x.K₁ ∧
        q.mStar ≤ q.x.m ∧
        q.uL.length = q.x.m ∧ q.vL.length = q.x.m ∧ q.pPhiL.length = q.x.m ∧
        q.edgeSubL.length = q.x.m ∧ q.edgeNewIdxL.length = q.x.m ∧
        (∀ e < q.x.m, q.edgeSubL.getD e 0 = q.kStarFin.val + 1 ↔ e ∈ subEdges q.x.G q.x.sp q.kStarFin) ∧
        (∀ e ∈ subEdges q.x.G q.x.sp q.kStarFin,
          q.edgeNewIdxL.getD e 0 = q.B.toLocal e ∧
          q.pPhiL.getD e 0 = (q.x.sp.coloring e).getD 0) ∧
        4 * q.x.m + 4 < 2 ^ w ∧ q.x.μ + 1 < 2 ^ w ∧ q.x.η + 2 < 2 ^ w ∧
        parentU + q.x.m ≤ 2 ^ w ∧ parentV + q.x.m ≤ 2 ^ w ∧ parentPhi + q.x.m ≤ 2 ^ w ∧
        edgeSub + q.x.m ≤ 2 ^ w ∧ edgeNewIdx + q.x.m ≤ 2 ^ w ∧
        savedNonStar + 4 * (q.x.m - q.mStar) ≤ 2 ^ w ∧
        starU + q.mStar ≤ 2 ^ w ∧ starV + q.mStar ≤ 2 ^ w ∧ starPhi + q.mStar ≤ 2 ^ w⌝ *
      Assn.list parentU q.uL *
      Assn.list parentV q.vL *
      Assn.list parentPhi q.pPhiL *
      Assn.list edgeSub q.edgeSubL *
      Assn.list edgeNewIdx q.edgeNewIdxL *
      Assn.free savedNonStar (4 * (q.x.m - q.mStar)) *
      Assn.free starU q.mStar *
      Assn.free starV q.mStar *
      Assn.free starPhi q.mStar
  post := fun q args rRet =>
    let twoR := 2 * blockSize q.x.μ q.x.η
    ⨆ (parentU : ℕ) (parentV : ℕ) (parentPhi : ℕ) (edgeSub : ℕ) (edgeNewIdx : ℕ)
      (savedNonStar : ℕ) (starU : ℕ) (starV : ℕ) (starPhi : ℕ)
      (savedOut : List ℕ) (starUOut : List ℕ) (starVOut : List ℕ) (starPhiOut : List ℕ),
      ⌜args = [q.x.m, q.kStarFin.val, twoR, parentU, parentV, parentPhi,
          edgeSub, edgeNewIdx, savedNonStar, starU, starV, starPhi] ∧
        ExtPackStarPost q savedOut starUOut starVOut starPhiOut rRet⌝ *
      Assn.list parentU q.uL *
      Assn.list parentV q.vL *
      Assn.list parentPhi q.pPhiL *
      Assn.list edgeSub q.edgeSubL *
      Assn.list edgeNewIdx q.edgeNewIdxL *
      Assn.list savedNonStar savedOut *
      Assn.list starU starUOut *
      Assn.list starV starVOut *
      Assn.list starPhi starPhiOut

private abbrev packStarStep (q : ExtPackStarIn)
    (twoR parentU parentV parentPhi edgeSub edgeNewIdx savedNonStar starU starV starPhi : ℕ)
    (e : ℕ) (st : ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) : WordRAM.OSInv Unit :=
  let (tagv, locv, cv, posv, savedC, sUC, sVC, sPhiC) := st
  let rI := (nonStarList q.edgeSubL q.kStarFin.val e).length
  ⟨[q.x.m, q.kStarFin.val, twoR, parentU, parentV, parentPhi,
    edgeSub, edgeNewIdx, savedNonStar, starU, starV, starPhi,
    rI, q.kStarFin.val + 1, q.kStarFin.val * twoR, e, tagv, locv, cv, posv],
   (),
   e ≤ q.x.m ∧ savedC.length = 4 * (q.x.m - q.mStar) ∧
   sUC.length = q.mStar ∧ sVC.length = q.mStar ∧ sPhiC.length = q.mStar ∧
   (∀ loc < q.mStar, q.B.toOrig loc < e →
     sUC.getD loc 0 = q.uL.getD (q.B.toOrig loc) 0 ∧
     sVC.getD loc 0 = q.vL.getD (q.B.toOrig loc) 0 ∧
     sPhiC.getD loc 0 = (subColoring q.x.sp q.kStarFin (q.B.toOrig loc)).getD 0) ∧
   (∀ idx < rI,
     let orig := (nonStarList q.edgeSubL q.kStarFin.val q.x.m).getD idx 0
     savedC.getD (4 * idx) 0 = orig ∧
     savedC.getD (4 * idx + 1) 0 = q.uL.getD orig 0 ∧
     savedC.getD (4 * idx + 2) 0 = q.vL.getD orig 0 ∧
     savedC.getD (4 * idx + 3) 0 = q.pPhiL.getD orig 0),
   115 * (q.x.m - e) + 25,
   [Assn.list parentU q.uL, Assn.list parentV q.vL, Assn.list parentPhi q.pPhiL,
    Assn.list edgeSub q.edgeSubL, Assn.list edgeNewIdx q.edgeNewIdxL,
    Assn.list savedNonStar savedC, Assn.list starU sUC, Assn.list starV sVC, Assn.list starPhi sPhiC]⟩

private theorem packStar_store_col {w : ℕ} {prog : Program} {isPriv : ℕ → Bool}
    {q : ExtPackStarIn}
    {parentU parentV parentPhi edgeSub edgeNewIdx savedNonStar starU starV starPhi : ℕ}
    {e tagv posv : ℕ} {savedC sU1 sV1 sPhiC : List ℕ} {z : ℤ}
    {Qret : ℕ → Regs → Unit → Assn}
    (he : e < q.x.m) (heMem : e ∈ subEdges q.x.G q.x.sp q.kStarFin)
    (heTag : q.edgeSubL.getD e 0 = q.kStarFin.val + 1)
    (hsavedL : savedC.length = 4 * (q.x.m - q.mStar))
    (hsUL : sU1.length = q.mStar) (hsVL : sV1.length = q.mStar) (hsPL : sPhiC.length = q.mStar)
    (_hstarPAddr : starPhi + q.mStar ≤ 2 ^ w)
    (hinvStarOld : ∀ loc < q.mStar, q.B.toOrig loc < e →
      sU1.getD loc 0 = q.uL.getD (q.B.toOrig loc) 0 ∧
      sV1.getD loc 0 = q.vL.getD (q.B.toOrig loc) 0 ∧
      sPhiC.getD loc 0 = (subColoring q.x.sp q.kStarFin (q.B.toOrig loc)).getD 0)
    (hcurU : sU1.getD (q.B.toLocal e) 0 = q.uL.getD e 0)
    (hcurV : sV1.getD (q.B.toLocal e) 0 = q.vL.getD e 0)
    (hinvSaved : ∀ idx < (nonStarList q.edgeSubL q.kStarFin.val e).length,
      let orig := (nonStarList q.edgeSubL q.kStarFin.val q.x.m).getD idx 0
      savedC.getD (4 * idx) 0 = orig ∧
      savedC.getD (4 * idx + 1) 0 = q.uL.getD orig 0 ∧
      savedC.getD (4 * idx + 2) 0 = q.vL.getD orig 0 ∧
      savedC.getD (4 * idx + 3) 0 = q.pPhiL.getD orig 0)
    (hz : (20 : ℤ) + 115 * ((q.x.m : ℤ) - ((e : ℤ) + 1)) + 25 ≤ z) :
    let twoR := 2 * blockSize q.x.μ q.x.η
    let loc0 := q.B.toLocal e
    let cEnc := (subColoring q.x.sp q.kStarFin e).getD 0
    WordRAM.OSE (Oracle.priv isPriv) w prog
      ["m", "kStar", "twoR", "parentU", "parentV", "parentPhi",
       "edgeSub", "edgeNewIdx", "savedNonStar", "starU", "starV", "starPhi",
       "rIdx", "target", "off", "e", "tag", "loc", "c", "pos"]
      [q.x.m, q.kStarFin.val, twoR, parentU, parentV, parentPhi,
       edgeSub, edgeNewIdx, savedNonStar, starU, starV, starPhi,
       (nonStarList q.edgeSubL q.kStarFin.val e).length, q.kStarFin.val + 1,
       q.kStarFin.val * twoR, e, tagv, loc0, cEnc, posv] () z
      [Assn.list parentU q.uL, Assn.list parentV q.vL, Assn.list parentPhi q.pPhiL,
       Assn.list edgeSub q.edgeSubL, Assn.list edgeNewIdx q.edgeNewIdxL,
       Assn.list savedNonStar savedC, Assn.list starU sU1, Assn.list starV sV1, Assn.list starPhi sPhiC]
      (Stmt.store (Expr.bin BinOp.add (Expr.reg 11) (Expr.reg 17)) (Expr.reg 18))
      (WordRAM.outcomePostO
        (fun ρ ds' => ⨆ s',
          ((packStarStep q twoR parentU parentV parentPhi
              edgeSub edgeNewIdx savedNonStar starU starV starPhi (e + 1) s').setReg 15 e).assn ρ ds')
        Qret) := by
  intro twoR loc0 cEnc
  have hloc0_lt : loc0 < q.mStar := q.B.toLocal_lt e heMem
  have hns_same : nonStarList q.edgeSubL q.kStarFin.val (e + 1) =
      nonStarList q.edgeSubL q.kStarFin.val e := by
    rw [nonStarList_succ]; simp only [heTag, ↓reduceIte]
  sep_step
  · intro loc hloc hlt
    by_cases hcur : loc = loc0
    · subst hcur
      have horig : q.B.toOrig loc0 = e := q.B.toOrig_toLocal e heMem
      rw [horig]
      exact ⟨hcurU, hcurV, getD_set_eq (by wr_omega)⟩
    · have hne_e : q.B.toOrig loc ≠ e := fun heq => hcur (by
        have := congrArg q.B.toLocal heq; rwa [q.B.toLocal_toOrig loc hloc] at this)
      have hlt_e : q.B.toOrig loc < e := by omega
      obtain ⟨h1, h2, h3⟩ := hinvStarOld loc hloc hlt_e
      exact ⟨h1, h2, by rw [getD_set_ne (Ne.symm hcur)]; exact h3⟩
  · rw [hns_same]; exact hinvSaved

theorem extSaveNonStarAndPackStar_meetsPriv {w : ℕ} {prog : Program} {f : ℕ} (hw : 15 < 2 ^ w)
    (hp : prog.procs[f]? = some extSaveNonStarAndPackStar) :
    MeetsPriv w prog f ((extSaveNonStarAndPackStarSpec w).withCost fun q _ => 135 * q.x.m + 55) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter q with hE hη hμ hcs hsp hmStar huL hvL hpPhiL heSubL heNewL hiff hstarInfo
    hm4W hμW hηW hpuW hpvW hppW heSubW heNewW hsavedW hsUW hsVW hsPW
  set twoR := 2 * blockSize q.x.μ q.x.η with htwoR_def
  have hSsub : subEdges q.x.G q.x.sp q.kStarFin ⊆ Finset.range q.x.m := by
    rw [← hE]; exact subEdges_subset_edges hsp.2.2.1 q.kStarFin
  have hScard : (subEdges q.x.G q.x.sp q.kStarFin).card = q.mStar := q.B.card_eq
  have hnsLen : (nonStarList q.edgeSubL q.kStarFin.val q.x.m).length = q.x.m - q.mStar :=
    nonStarList_length_eq hSsub hScard hiff
  have hoff_w : q.kStarFin.val * twoR < 2 ^ w := by
    have h1 : q.kStarFin.val * twoR ≤ q.x.η * twoR :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt q.kStarFin.isLt)
    have h2 := activeColors_le q.x.μ q.x.η
    rw [activeColors_eq_mul_twoR, ← htwoR_def] at h2; omega
  rw [Assn.free, Assn.free, Assn.free, Assn.free]
  sep_words
  sep_step; sep_step; sep_step; subst hoff
  sep_for (packStarStep q twoR parentU parentV parentPhi
      edgeSub edgeNewIdx savedNonStar starU starV starPhi)
    with ⟨tagv, locv, cv, posv, savedC, sUC, sVC, sPhiC⟩
  · obtain ⟨_, hsavedL, hsUL, hsVL, hsPL, hinvStar, hinvSaved⟩ := hinv
    have htag_eq : q.edgeSubL[e]'(by wr_omega) = q.edgeSubL.getD e 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hu_eq : q.uL[e]'(by wr_omega) = q.uL.getD e 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hv_eq : q.vL[e]'(by wr_omega) = q.vL.getD e 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hp_eq : q.pPhiL[e]'(by wr_omega) = q.pPhiL.getD e 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step; rw [htag_eq] at htag; subst htag
    sep_step
    · -- Branch 1: `e ∈ subEdges G sp kStarFin`
      have heMem : e ∈ subEdges q.x.G q.x.sp q.kStarFin := (hiff e hhi).mp hcond
      obtain ⟨hnew_e, hphi_e⟩ := hstarInfo e heMem
      have hloc_eq : q.edgeNewIdxL[e]'(by wr_omega) = q.B.toLocal e := by
        rwa [← List.getD_eq_getElem _ _ (by wr_omega)]
      have hloc0_lt : q.B.toLocal e < q.mStar := q.B.toLocal_lt e heMem
      have hcol := subColoring_getD_of_mem_subEdges hη hμ hcs hsp heMem
      rw [← htwoR_def] at hcol
      have hinvStar1 : ∀ loc < q.mStar, q.B.toOrig loc < e →
          (sUC.set (q.B.toLocal e) (q.uL.getD e 0)).getD loc 0 = q.uL.getD (q.B.toOrig loc) 0 ∧
          (sVC.set (q.B.toLocal e) (q.vL.getD e 0)).getD loc 0 = q.vL.getD (q.B.toOrig loc) 0 ∧
          sPhiC.getD loc 0 = (subColoring q.x.sp q.kStarFin (q.B.toOrig loc)).getD 0 := by
        intro loc hloc hlt
        have hne : q.B.toLocal e ≠ loc := fun heq => by
          have := congrArg q.B.toOrig heq
          rw [q.B.toOrig_toLocal e heMem] at this; omega
        rw [getD_set_ne hne, getD_set_ne hne]
        exact hinvStar loc hloc hlt
      have hcurU : (sUC.set (q.B.toLocal e) (q.uL.getD e 0)).getD (q.B.toLocal e) 0 = q.uL.getD e 0 :=
        getD_set_eq (by wr_omega)
      have hcurV : (sVC.set (q.B.toLocal e) (q.vL.getD e 0)).getD (q.B.toLocal e) 0 = q.vL.getD e 0 :=
        getD_set_eq (by wr_omega)
      sep_step; rw [hloc_eq] at hloc; subst hloc
      sep_step; rw [hu_eq]
      sep_step; rw [hv_eq]
      sep_step; rw [hp_eq, hphi_e] at hc; subst hc
      sep_step
      · have ⟨hlt_c, hsub_c⟩ := hcol.1 hcond_1
        sep_step; rw [hsub_c] at hc; subst hc
        exact packStar_store_col hhi heMem hcond hsavedL (by simp [hsUL]) (by simp [hsVL]) hsPL
          hsPW hinvStar1 hcurU hcurV hinvSaved (by dsimp only [packStarStep]; wr_omega)
      · have hc0 : (q.x.sp.coloring e).getD 0 = 0 := by omega
        have hsub0 : (subColoring q.x.sp q.kStarFin e).getD 0 = 0 := hcol.2 hc0
        have hc_eq : (q.x.sp.coloring e).getD 0 = (subColoring q.x.sp q.kStarFin e).getD 0 :=
          hc0.trans hsub0.symm
        sep_step
        rw [hc_eq]
        exact packStar_store_col hhi heMem hcond hsavedL (by simp [hsUL]) (by simp [hsVL]) hsPL
          hsPW hinvStar1 hcurU hcurV hinvSaved (by dsimp only [packStarStep]; wr_omega)
    · -- Branch 2: `e ∉ subEdges G sp kStarFin` (save to `savedNonStar`)
      have hne : q.edgeSubL.getD e 0 ≠ q.kStarFin.val + 1 := hcond
      have hns_succ : (nonStarList q.edgeSubL q.kStarFin.val (e + 1)).length =
          (nonStarList q.edgeSubL q.kStarFin.val e).length + 1 := by
        rw [nonStarList_succ]; simp only [hne, ↓reduceIte, List.length_append, List.length_singleton]
      have hrI_lt : (nonStarList q.edgeSubL q.kStarFin.val e).length < q.x.m - q.mStar := by
        have := nonStarList_length_le_full q.edgeSubL q.kStarFin.val q.x.m (e + 1) (by omega)
        omega
      have hpos_lt : 4 * (nonStarList q.edgeSubL q.kStarFin.val e).length + 3 < 4 * (q.x.m - q.mStar) := by
        omega
      sep_step; subst hpos
      sep_step
      sep_step; rw [hu_eq]
      sep_step; rw [hv_eq]
      sep_step; rw [hp_eq]
      sep_step
      · intro loc hloc hlt
        have hne_e : q.B.toOrig loc ≠ e := fun heq =>
          hne ((hiff e hhi).mpr (heq ▸ q.B.toOrig_mem loc hloc))
        exact hinvStar loc hloc (by omega)
      · intro idx hidx
        by_cases hcur : idx = (nonStarList q.edgeSubL q.kStarFin.val e).length
        · subst hcur
          have horig : (nonStarList q.edgeSubL q.kStarFin.val q.x.m).getD
              (nonStarList q.edgeSubL q.kStarFin.val e).length 0 = e := by
            have hget := nonStarList_getElem_of_ne hhi hne
            dsimp only at hget
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact hget
          rw [horig]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega),
              getD_set_eq (by wr_omega)]
          · rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_eq (by simp [hsavedL]; omega)]
          · rw [getD_set_ne (by omega), getD_set_eq (by simp [hsavedL]; omega)]
          · rw [getD_set_eq (by simp [hsavedL]; omega)]
        · have hidx_lt : idx < (nonStarList q.edgeSubL q.kStarFin.val e).length := by omega
          have hold := hinvSaved idx hidx_lt
          dsimp only at hold ⊢
          rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega),
            getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega),
            getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega),
            getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega)]
          exact hold
  · obtain ⟨_, hsavedL, hsUL, hsVL, hsPL, hinvStar, hinvSaved⟩ := hinv
    sep_run
    refine ⟨hnsLen, hsavedL, hsUL, hsVL, hsPL, ?_, ?_⟩
    · intro loc hloc
      exact hinvStar loc hloc (Finset.mem_range.mp (hSsub (q.B.toOrig_mem loc hloc)))
    · intro idx hidx
      exact hinvSaved idx (by omega)
  · simp [nonStarList_zero]

/-! ### 2. `extDecodeStarColors`: decode `recPhi[0 .. mStar - 1]` in place -/

/-- Decode positive colors in `recPhi[0 .. mStar - 1]` via `c ↦ kStar * twoR + c`, leaving
`recPhi[mStar .. m - 1]` untouched, in `O(mStar + 1)` steps. -/
wram_def extDecodeStarColors (mStar, kStar, twoR, recPhi) {
  off := kStar * twoR
  for i in 0 .. mStar {
    c := mem[recPhi + i]
    if 0 < c {
      mem[recPhi + i] := off + c
    }
  }
  return 0
}

/-- Specification of `extDecodeStarColors`. -/
def extDecodeStarColorsSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (m, mStar, μ, η, kStar, phiIn) args =>
    let twoR := 2 * blockSize μ η
    ⨆ (recPhi : ℕ),
      ⌜args = [mStar, kStar, twoR, recPhi] ∧
        mStar ≤ m ∧ 10 ≤ η ∧ 10 * η < μ ∧ kStar < η ∧
        phiIn.length = m ∧
        (∀ i < mStar, phiIn.getD i 0 ≤ twoR) ∧
        m + 2 < 2 ^ w ∧ μ + 1 < 2 ^ w ∧ η + 2 < 2 ^ w ∧
        recPhi + m ≤ 2 ^ w⌝ *
      Assn.list recPhi phiIn
  post := fun (m, mStar, μ, η, kStar, phiIn) args r =>
    let twoR := 2 * blockSize μ η
    ⨆ (recPhi : ℕ) (phiOut : List ℕ),
      ⌜args = [mStar, kStar, twoR, recPhi] ∧ r = 0 ∧
        phiOut.length = m ∧
        (∀ i < mStar, phiOut.getD i 0 =
          if 0 < phiIn.getD i 0 then kStar * twoR + phiIn.getD i 0 else 0) ∧
        (∀ i, mStar ≤ i → i < m → phiOut.getD i 0 = phiIn.getD i 0)⌝ *
      Assn.list recPhi phiOut

theorem extDecodeStarColors_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 15 < 2 ^ w)
    (hp : p.procs[f]? = some extDecodeStarColors) :
    MeetsPriv w p f ((extDecodeStarColorsSpec w).withCost fun x _ => 65 * x.2.1 + 35) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨m, mStar, μ, η, kStar, phiIn⟩ with hmStar hη hμ hkStar hlen hle hmW hμW hηW hrW
  set twoR := 2 * blockSize μ η with htwoR_def
  have hoff_add : kStar * twoR + twoR ≤ μ := by
    have h1 : (kStar + 1) * twoR ≤ η * twoR := Nat.mul_le_mul_right _ hkStar
    have h2 := activeColors_le μ η
    rw [activeColors_eq_mul_twoR, ← htwoR_def] at h2
    have h3 : (kStar + 1) * twoR = kStar * twoR + twoR := by ring
    omega
  sep_words
  sep_step
  sep_for
    (fun i (st : ℕ × List ℕ) =>
      let (cv, phiC) := st
      ⟨[mStar, kStar, twoR, recPhi, kStar * twoR, i, cv],
       (),
       i ≤ mStar ∧ phiC.length = m ∧
       (∀ j < i, phiC.getD j 0 = if 0 < phiIn.getD j 0 then kStar * twoR + phiIn.getD j 0 else 0) ∧
       (∀ j, i ≤ j → j < m → phiC.getD j 0 = phiIn.getD j 0),
       50 * (mStar - i) + 15,
       [Assn.list recPhi phiC]⟩)
    with ⟨cv, phiC⟩
  · have hpL := hinv_1; have hdone := hinv_2; have hrem := hinv_3
    have hci : phiC[i]'(by wr_omega) = phiIn.getD i 0 := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hrem i le_rfl (by omega)
    have hci_le : phiIn.getD i 0 ≤ twoR := hle i hhi
    sep_step; rw [hci]
    sep_step
    · sep_step
      · intro j hj
        by_cases hji : j = i
        · subst hji; rw [getD_set_eq (by wr_omega)]; simp only [hcond, ↓reduceIte]
        · rw [getD_set_ne (Ne.symm hji)]; exact hdone j (by omega)
      · intro j hj1 hj2; rw [getD_set_ne (by omega)]; exact hrem j (by omega) hj2
    · sep_step
      · intro j hj
        by_cases hji : j = i
        · subst hji
          have hnot : ¬ (0 < phiIn.getD j 0) := by omega
          rw [hrem j le_rfl (by omega)]; simp only [hnot, ↓reduceIte]; omega
        · exact hdone j (by omega)
      · intro j hj1 hj2; exact hrem j (by omega) hj2
  · sep_run

/-! ### 3. `extUndoSwaps`: copy `(recU, recV, recPhi)` from `swapA[t]` to `swapB[t]` -/

/-- Undo the `s` swaps of `SwapSpec`: for `t ∈ [0, s)`, copy `(recU, recV, recPhi)[swapA[t]]`
to index `swapB[t]`, in `O(s + 1)` steps. -/
wram_def extUndoSwaps (s, swapA, swapB, recU, recV, recPhi) {
  for t in 0 .. s {
    a := mem[swapA + t]
    b := mem[swapB + t]
    mem[recU + b] := mem[recU + a]
    mem[recV + b] := mem[recV + a]
    mem[recPhi + b] := mem[recPhi + a]
  }
  return 0
}

/-- Specification of `extUndoSwaps`. -/
def extUndoSwapsSpec (w : ℕ) :
    Spec (ℕ × ℕ × Finset ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (m, mStar, S, swA, swB, uIn, vIn, phiIn) args =>
    ⨆ (swapA : ℕ) (swapB : ℕ) (recU : ℕ) (recV : ℕ) (recPhi : ℕ),
      ⌜args = [swA.length, swapA, swapB, recU, recV, recPhi] ∧
        SwapSpec m mStar S swA swB ∧
        uIn.length = m ∧ vIn.length = m ∧ phiIn.length = m ∧
        m + 2 < 2 ^ w ∧
        swapA + swA.length ≤ 2 ^ w ∧ swapB + swB.length ≤ 2 ^ w ∧
        recU + m ≤ 2 ^ w ∧ recV + m ≤ 2 ^ w ∧ recPhi + m ≤ 2 ^ w⌝ *
      Assn.list swapA swA *
      Assn.list swapB swB *
      Assn.list recU uIn *
      Assn.list recV vIn *
      Assn.list recPhi phiIn
  post := fun (m, _mStar, S, swA, swB, uIn, vIn, phiIn) args r =>
    ⨆ (swapA : ℕ) (swapB : ℕ) (recU : ℕ) (recV : ℕ) (recPhi : ℕ)
      (uOut : List ℕ) (vOut : List ℕ) (phiOut : List ℕ),
      ⌜args = [swA.length, swapA, swapB, recU, recV, recPhi] ∧ r = 0 ∧
        uOut.length = m ∧ vOut.length = m ∧ phiOut.length = m ∧
        (∀ e ∈ S,
          uOut.getD e 0 = uIn.getD (swapInv swA swB e) 0 ∧
          vOut.getD e 0 = vIn.getD (swapInv swA swB e) 0 ∧
          phiOut.getD e 0 = phiIn.getD (swapInv swA swB e) 0)⌝ *
      Assn.list swapA swA *
      Assn.list swapB swB *
      Assn.list recU uOut *
      Assn.list recV vOut *
      Assn.list recPhi phiOut

theorem extUndoSwaps_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 15 < 2 ^ w)
    (hp : p.procs[f]? = some extUndoSwaps) :
    MeetsPriv w p f ((extUndoSwapsSpec w).withCost fun x _ => 85 * x.2.2.2.1.length + 35) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨m, mStar, S, swA, swB, uIn, vIn, phiIn⟩
    with hspec huL hvL hpL hmW hswAW hswBW hrUW hrVW hrPW
  have hlenEq : swA.length = swB.length := hspec.length_eq
  have hmStar : mStar ≤ m := by
    rw [← hspec.card_eq, ← Finset.card_range m]; exact Finset.card_le_card hspec.sub
  sep_words
  sep_for
    (fun t (st : ℕ × ℕ × List ℕ × List ℕ × List ℕ) =>
      let (av, bv, uC, vC, phiC) := st
      ⟨[swA.length, swapA, swapB, recU, recV, recPhi, t, av, bv],
       (),
       t ≤ swA.length ∧ uC.length = m ∧ vC.length = m ∧ phiC.length = m ∧
       (∀ j < mStar, uC.getD j 0 = uIn.getD j 0 ∧ vC.getD j 0 = vIn.getD j 0 ∧
         phiC.getD j 0 = phiIn.getD j 0) ∧
       (∀ k < t,
         let a := swA.getD k 0
         let b := swB.getD k 0
         uC.getD b 0 = uIn.getD a 0 ∧ vC.getD b 0 = vIn.getD a 0 ∧ phiC.getD b 0 = phiIn.getD a 0),
       70 * (swA.length - t) + 15,
       [Assn.list swapA swA, Assn.list swapB swB,
        Assn.list recU uC, Assn.list recV vC, Assn.list recPhi phiC]⟩)
    with ⟨av, bv, uC, vC, phiC⟩
  · have huCL := hinv_1; have hvCL := hinv_2; have hpCL := hinv_3
    have hlow := hinv_4; have hdone := hinv_5
    have ha_lt : swA[t]'hhi < mStar := (hspec.mem_A_lt (List.getElem_mem hhi)).1
    have hb_ge : mStar ≤ swB[t]'(by omega) ∧ swB[t]'(by omega) < m :=
      ⟨(hspec.mem_B_ge (List.getElem_mem (by omega))).1,
       (hspec.mem_B_ge (List.getElem_mem (by omega))).2.2⟩
    have hua : uC[swA[t]'hhi]'(by wr_omega) = uIn.getD (swA[t]'hhi) 0 := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact (hlow _ ha_lt).1
    have hva : vC[swA[t]'hhi]'(by wr_omega) = vIn.getD (swA[t]'hhi) 0 := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact (hlow _ ha_lt).2.1
    have hpa : phiC[swA[t]'hhi]'(by wr_omega) = phiIn.getD (swA[t]'hhi) 0 := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact (hlow _ ha_lt).2.2
    sep_step
    sep_step
    sep_step; rw [hua]
    sep_step; rw [hva]
    sep_step
    · intro j hj
      rw [getD_set_ne (by omega), getD_set_ne (by omega), getD_set_ne (by omega)]
      exact hlow j hj
    · intro k hk
      by_cases hkt : k = t
      · subst hkt
        rw [List.getD_eq_getElem swA 0 hhi, List.getD_eq_getElem swB 0 (by omega)]
        rw [getD_set_eq (by wr_omega), getD_set_eq (by wr_omega), getD_set_eq (by wr_omega), hpa]
        exact ⟨rfl, rfl, rfl⟩
      · have hne_b : swB[t]'(by omega) ≠ swB.getD k 0 := by
          rw [List.getD_eq_getElem swB 0 (by omega)]
          intro heq; exact hkt ((List.Nodup.getElem_inj_iff hspec.nodupB).mp heq).symm
        rw [getD_set_ne hne_b, getD_set_ne hne_b, getD_set_ne hne_b]
        exact hdone k (by omega)
  · have huCL := hinv_1; have hvCL := hinv_2; have hpCL := hinv_3
    have hlow := hinv_4; have hdone := hinv_5
    sep_run
    intro e heS
    by_cases hlt : e < mStar
    · have hnotA : e ∉ swA := fun hA => (hspec.mem_A_lt hA).2 heS
      have hnotB : e ∉ swB := fun hB => by have := (hspec.mem_B_ge hB).1; omega
      simp only [swapInv, hnotA, hnotB, ↓reduceIte]
      exact hlow e hlt
    · have hmemB : e ∈ swB := List.mem_toFinset.mp (hspec.setB.symm ▸ Finset.mem_sdiff.mpr
        ⟨heS, by simp [Finset.mem_range]; omega⟩)
      obtain ⟨k, hk, hbk⟩ := List.getElem_of_mem hmemB
      have hinv_e : swapInv swA swB e = swA[k]'(by omega) := by
        rw [← hbk]; exact hspec.swapInv_at_B hk
      have hd := hdone k (by omega)
      rw [List.getD_eq_getElem swA 0 (by omega), List.getD_eq_getElem swB 0 hk, hbk] at hd
      rw [hinv_e]
      exact hd

/-! ### 4. `extRestoreNonStar`: restore the `r = m - mStar` non-star edges -/

/-- Restore `r` 4-word records `[orig, u, v, col]` from `savedNonStar` into `(recU, recV, recPhi)`,
leaving all edges in `S` untouched, in `O(r + 1)` steps. -/
wram_def extRestoreNonStar (r, savedNonStar, recU, recV, recPhi) {
  for i in 0 .. r {
    base := 4 * i
    orig := mem[savedNonStar + base]
    mem[recU + orig] := mem[savedNonStar + base + 1]
    mem[recV + orig] := mem[savedNonStar + base + 2]
    mem[recPhi + orig] := mem[savedNonStar + base + 3]
  }
  return 0
}

/-- Input bundle for `extRestoreNonStar`. -/
structure ExtRestoreNonStarIn where
  m : ℕ
  r : ℕ
  S : Finset ℕ
  origL : List ℕ
  savedL : List ℕ
  uRef : List ℕ
  vRef : List ℕ
  pPhiRef : List ℕ
  uIn : List ℕ
  vIn : List ℕ
  phiIn : List ℕ

/-- Specification of `extRestoreNonStar`. -/
def extRestoreNonStarSpec (w : ℕ) : Spec ExtRestoreNonStarIn where
  pre := fun q args =>
    ⨆ (savedNonStar : ℕ) (recU : ℕ) (recV : ℕ) (recPhi : ℕ),
      ⌜args = [q.r, savedNonStar, recU, recV, recPhi] ∧
        q.origL.length = q.r ∧ q.origL.Nodup ∧ q.origL.toFinset = Finset.range q.m \ q.S ∧
        q.savedL.length = 4 * q.r ∧
        (∀ idx < q.r,
          let orig := q.origL.getD idx 0
          q.savedL.getD (4 * idx) 0 = orig ∧
          q.savedL.getD (4 * idx + 1) 0 = q.uRef.getD orig 0 ∧
          q.savedL.getD (4 * idx + 2) 0 = q.vRef.getD orig 0 ∧
          q.savedL.getD (4 * idx + 3) 0 = q.pPhiRef.getD orig 0) ∧
        q.uIn.length = q.m ∧ q.vIn.length = q.m ∧ q.phiIn.length = q.m ∧
        4 * q.r + 4 < 2 ^ w ∧ q.m + 2 < 2 ^ w ∧
        savedNonStar + 4 * q.r ≤ 2 ^ w ∧ recU + q.m ≤ 2 ^ w ∧ recV + q.m ≤ 2 ^ w ∧ recPhi + q.m ≤ 2 ^ w⌝ *
      Assn.list savedNonStar q.savedL *
      Assn.list recU q.uIn *
      Assn.list recV q.vIn *
      Assn.list recPhi q.phiIn
  post := fun q args ret =>
    ⨆ (savedNonStar : ℕ) (recU : ℕ) (recV : ℕ) (recPhi : ℕ)
      (uOut : List ℕ) (vOut : List ℕ) (phiOut : List ℕ),
      ⌜args = [q.r, savedNonStar, recU, recV, recPhi] ∧ ret = 0 ∧
        uOut.length = q.m ∧ vOut.length = q.m ∧ phiOut.length = q.m ∧
        (∀ e ∈ q.S, uOut.getD e 0 = q.uIn.getD e 0 ∧ vOut.getD e 0 = q.vIn.getD e 0 ∧
          phiOut.getD e 0 = q.phiIn.getD e 0) ∧
        (∀ e < q.m, e ∉ q.S → uOut.getD e 0 = q.uRef.getD e 0 ∧ vOut.getD e 0 = q.vRef.getD e 0 ∧
          phiOut.getD e 0 = q.pPhiRef.getD e 0)⌝ *
      Assn.list savedNonStar q.savedL *
      Assn.list recU uOut *
      Assn.list recV vOut *
      Assn.list recPhi phiOut

theorem extRestoreNonStar_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 15 < 2 ^ w)
    (hp : p.procs[f]? = some extRestoreNonStar) :
    MeetsPriv w p f ((extRestoreNonStarSpec w).withCost fun q _ => 85 * q.r + 35) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter q with horigL hnd hfin hsavedL hsavedEq huL hvL hpL hr4W hmW hsavedW hrUW hrVW hrPW
  sep_words
  sep_for
    (fun i (st : ℕ × ℕ × List ℕ × List ℕ × List ℕ) =>
      let (basev, origv, uC, vC, phiC) := st
      ⟨[q.r, savedNonStar, recU, recV, recPhi, i, basev, origv],
       (),
       i ≤ q.r ∧ uC.length = q.m ∧ vC.length = q.m ∧ phiC.length = q.m ∧
       (∀ e ∈ q.S, uC.getD e 0 = q.uIn.getD e 0 ∧ vC.getD e 0 = q.vIn.getD e 0 ∧
         phiC.getD e 0 = q.phiIn.getD e 0) ∧
       (∀ j < i,
         let orig := q.origL.getD j 0
         uC.getD orig 0 = q.uRef.getD orig 0 ∧ vC.getD orig 0 = q.vRef.getD orig 0 ∧
         phiC.getD orig 0 = q.pPhiRef.getD orig 0),
       70 * (q.r - i) + 15,
       [Assn.list savedNonStar q.savedL, Assn.list recU uC, Assn.list recV vC, Assn.list recPhi phiC]⟩)
    with ⟨basev, origv, uC, vC, phiC⟩
  · have huCL := hinv_1; have hvCL := hinv_2; have hpCL := hinv_3
    have hstarKeep := hinv_4; have hdone := hinv_5
    have hmem : q.origL.getD i 0 ∈ Finset.range q.m \ q.S := by
      rw [← hfin, List.mem_toFinset, List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.getElem_mem (by wr_omega)
    have horig_lt : q.origL.getD i 0 < q.m := Finset.mem_range.mp (Finset.mem_sdiff.mp hmem).1
    have horig_notS : q.origL.getD i 0 ∉ q.S := (Finset.mem_sdiff.mp hmem).2
    obtain ⟨hs0, hs1, hs2, hs3⟩ := hsavedEq i hhi
    have h0 : q.savedL[4 * i]'(by wr_omega) = q.origL.getD i 0 := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hs0
    have h1 : q.savedL[4 * i + 1]'(by wr_omega) = q.uRef.getD (q.origL.getD i 0) 0 := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hs1
    have h2 : q.savedL[4 * i + 2]'(by wr_omega) = q.vRef.getD (q.origL.getD i 0) 0 := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hs2
    have h3 : q.savedL[4 * i + 3]'(by wr_omega) = q.pPhiRef.getD (q.origL.getD i 0) 0 := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hs3
    sep_step
    sep_step; rw [h0] at horig; subst horig
    sep_step; rw [h1]
    sep_step; rw [h2]
    sep_step
    · intro e heS
      have hne : q.origL.getD i 0 ≠ e := fun heq => horig_notS (heq ▸ heS)
      rw [getD_set_ne hne, getD_set_ne hne, getD_set_ne hne]
      exact hstarKeep e heS
    · intro j hj
      by_cases hji : j = i
      · subst hji
        rw [getD_set_eq (by wr_omega), getD_set_eq (by wr_omega), getD_set_eq (by wr_omega), h3]
        exact ⟨rfl, rfl, rfl⟩
      · have hne : q.origL.getD i 0 ≠ q.origL.getD j 0 := by
          rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
          intro heq; exact hji ((List.Nodup.getElem_inj_iff hnd).mp heq).symm
        rw [getD_set_ne hne, getD_set_ne hne, getD_set_ne hne]
        exact hdone j (by omega)
  · have huCL := hinv_1; have hvCL := hinv_2; have hpCL := hinv_3
    have hstarKeep := hinv_4; have hdone := hinv_5
    sep_run
    intro e he hnotS
    have hmem : e ∈ q.origL := List.mem_toFinset.mp (hfin.symm ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_range.mpr he, hnotS⟩)
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
    have hget : q.origL.getD j 0 = e := by rw [List.getD_eq_getElem _ _ hj]; exact hjeq
    have hd := hdone j (by omega)
    rwa [hget] at hd

/-! ### 5. Mathematical equivalence with `combineColorings` -/

/-- If `recPhi` holds decoded returned colors from every non-empty subproblem `k` (`|Ũ_k| > 0`)
and preserves `sp.coloring` on all remaining edges, then `recPhi` matches
`combineColorings G sp χ_sub` on every edge `e < m`. -/
theorem reconstruct_eq_combineColorings {G : EdgeGraph ℕ ℕ} {m μ η : ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UFan3 ℕ ℕ)} {sp : SparsifyResult ℕ ℕ η} {K₁ : ℕ}
    (hcs : sp.colorSets = fun k : Fin η => colorPairBlock μ η (k.val + 1))
    (hsp : SparsifyPost G μ χ U η sp K₁)
    (χ_sub : Fin η → ℕ → Option ℕ)
    (hsub_empty : ∀ k : Fin η, subUFansRaw sp k = ∅ → χ_sub k = subColoring sp k)
    (recPhi : List ℕ)
    (hrec_ne : ∀ k : Fin η, (subUFansRaw sp k).Nonempty → ∀ e ∈ subEdges G sp k,
      recPhi.getD e 0 = decodeOptColor μ η k.val (χ_sub k e))
    (hrec_other : ∀ e < m, (∀ k : Fin η, (subUFansRaw sp k).Nonempty → e ∉ subEdges G sp k) →
      recPhi.getD e 0 = (sp.coloring e).getD 0) :
    ∀ e < m, recPhi.getD e 0 = (combineColorings G sp χ_sub e).getD 0 := by
  intro e he
  by_cases hex : ∃ k : Fin η, e ∈ subEdges G sp k
  · obtain ⟨k, hek⟩ := hex
    rw [combineColorings_of_mem (pairwise_disjoint_subEdges hsp.2.2.1 hsp.2.2.2.2.1) χ_sub hek]
    by_cases hne : (subUFansRaw sp k).Nonempty
    · rw [hrec_ne k hne e hek]
      rcases Option.eq_none_or_eq_some (χ_sub k e) with h0 | ⟨d, hd⟩
      · simp [decodeOptColor, h0]
      · simp [decodeOptColor, hd, hcs]
    · have hemp : subUFansRaw sp k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hnot_any : ∀ k' : Fin η, (subUFansRaw sp k').Nonempty → e ∉ subEdges G sp k' := by
        intro k' hne' hek'
        have hkk : k' = k := by
          by_contra hneq
          have hdisj := pairwise_disjoint_subEdges hsp.2.2.1 hsp.2.2.2.2.1 hneq
          exact Finset.disjoint_left.mp hdisj hek' hek
        subst hkk; exact hne hne'
      rw [hrec_other e he hnot_any, hsub_empty k hemp]
      rcases Option.eq_none_or_eq_some (sp.coloring e) with h0 | ⟨c, hc⟩
      · simp [subColoring, h0]
      · have hcmem := color_mem_colorSets_of_mem_subEdges hsp.2.2.1 hek hc
        simp [subColoring, hc, decodeColor_encodeColor hcmem]
  · push Not at hex
    rw [combineColorings_of_notMem χ_sub hex]
    exact hrec_other e he (fun k _ => hex k)

end

end VizingDet.Prog
