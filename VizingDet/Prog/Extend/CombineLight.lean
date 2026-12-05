module

public import VizingDet.Prog.Extend.PackFans

/-!
# Light-Subproblem Unpacking and Color Write-Back (`Extend-Coloring`)

Before and after each recursive light-child call `k ≠ kStar`, these two single-loop linear-time
procedures unpack the child's edge arrays from its 4-word slice in `lightEdges` and write the
decoded returned colors back into `parentPhi`:

1. `extUnpackLightEdges (mSub, lightEdgesPtr, dstU, dstV, dstPhi)`: copies `u, v, encC` from
   `lightEdgesPtr[4*loc + 1 .. 4*loc + 3]` into `dstU[loc], dstV[loc], dstPhi[loc]` in `O(mSub + 1)`
   steps, producing exact inputs for `extBuildSubDS` on `(renumGraph, renumColoring (subColoring sp k))`.
2. `extWriteBackLight (cH, mSub, kSub, twoR, lightEdgesPtr, parentPhi)`: reads each updated color
   `c := phiArr[loc]` directly from the child's `subColoringDS` (via `phiArr := mem[cH + 5]`),
   decodes `c > 0 → kSub * twoR + c` (`decodeColor` on `colorPairBlock μ η (kSub + 1)`), and writes
   it to `parentPhi[orig]` (`orig = lightEdgesPtr[4*loc]`), leaving all edges outside `E_{kSub}`
   untouched, in `O(mSub + 1)` steps.
-/

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

@[expose] public section

/-! ### 1. `extUnpackLightEdges`: unpack a light child's 4-word slice into `(dstU, dstV, dstPhi)` -/

/-- Unpack `mSub` 4-word records `[orig, u, v, encC]` at `lightEdgesPtr` into three separate
length-`mSub` arrays `dstU`, `dstV`, `dstPhi`, in `O(mSub + 1)` steps. -/
wram_def extUnpackLightEdges (mSub, lightEdgesPtr, dstU, dstV, dstPhi) {
  for loc in 0 .. mSub {
    base := 4 * loc
    mem[dstU + loc] := mem[lightEdgesPtr + base + 1]
    mem[dstV + loc] := mem[lightEdgesPtr + base + 2]
    mem[dstPhi + loc] := mem[lightEdgesPtr + base + 3]
  }
  return 0
}

/-- Specification of `extUnpackLightEdges`. -/
def extUnpackLightEdgesSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (mSub, sliceL) args =>
    ⨆ (lightEdgesPtr : ℕ) (dstU : ℕ) (dstV : ℕ) (dstPhi : ℕ),
      ⌜args = [mSub, lightEdgesPtr, dstU, dstV, dstPhi] ∧
        sliceL.length = 4 * mSub ∧
        4 * mSub + 4 < 2 ^ w ∧
        lightEdgesPtr + 4 * mSub ≤ 2 ^ w ∧
        dstU + mSub ≤ 2 ^ w ∧ dstV + mSub ≤ 2 ^ w ∧ dstPhi + mSub ≤ 2 ^ w⌝ *
      Assn.list lightEdgesPtr sliceL *
      Assn.free dstU mSub *
      Assn.free dstV mSub *
      Assn.free dstPhi mSub
  post := fun (mSub, sliceL) args r =>
    ⨆ (lightEdgesPtr : ℕ) (dstU : ℕ) (dstV : ℕ) (dstPhi : ℕ)
      (uOut : List ℕ) (vOut : List ℕ) (phiOut : List ℕ),
      ⌜args = [mSub, lightEdgesPtr, dstU, dstV, dstPhi] ∧ r = 0 ∧
        uOut.length = mSub ∧ vOut.length = mSub ∧ phiOut.length = mSub ∧
        (∀ loc < mSub,
          uOut.getD loc 0 = sliceL.getD (4 * loc + 1) 0 ∧
          vOut.getD loc 0 = sliceL.getD (4 * loc + 2) 0 ∧
          phiOut.getD loc 0 = sliceL.getD (4 * loc + 3) 0)⌝ *
      Assn.list lightEdgesPtr sliceL *
      Assn.list dstU uOut *
      Assn.list dstV vOut *
      Assn.list dstPhi phiOut

theorem extUnpackLightEdges_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 15 < 2 ^ w)
    (hp : p.procs[f]? = some extUnpackLightEdges) :
    MeetsPriv w p f ((extUnpackLightEdgesSpec w).withCost fun x _ => 75 * x.1 + 35) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨mSub, sliceL⟩ with hsLen hm4W hsAddr huAddr hvAddr hpAddr
  rw [Assn.free, Assn.free, Assn.free]
  sep_words
  sep_for
    (fun loc (st : ℕ × List ℕ × List ℕ × List ℕ) =>
      let (basev, uC, vC, phiC) := st
      ⟨[mSub, lightEdgesPtr, dstU, dstV, dstPhi, loc, basev],
       (),
       loc ≤ mSub ∧ uC.length = mSub ∧ vC.length = mSub ∧ phiC.length = mSub ∧
       (∀ j < loc,
         uC.getD j 0 = sliceL.getD (4 * j + 1) 0 ∧
         vC.getD j 0 = sliceL.getD (4 * j + 2) 0 ∧
         phiC.getD j 0 = sliceL.getD (4 * j + 3) 0),
       60 * (mSub - loc) + 15,
       [Assn.list lightEdgesPtr sliceL, Assn.list dstU uC, Assn.list dstV vC, Assn.list dstPhi phiC]⟩)
    with ⟨basev, uC, vC, phiC⟩
  · have huL := hinv_1; have hvL := hinv_2; have hpL := hinv_3; have hdone := hinv_4
    have h1 : sliceL[4 * loc + 1]'(by wr_omega) = sliceL.getD (4 * loc + 1) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have h2 : sliceL[4 * loc + 2]'(by wr_omega) = sliceL.getD (4 * loc + 2) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have h3 : sliceL[4 * loc + 3]'(by wr_omega) = sliceL.getD (4 * loc + 3) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step
    sep_step; rw [h1]
    sep_step; rw [h2]
    sep_step; rw [h3]
    intro j hj
    by_cases hjl : j = loc
    · subst hjl
      rw [getD_set_eq (by wr_omega), getD_set_eq (by wr_omega), getD_set_eq (by wr_omega)]
      exact ⟨rfl, rfl, rfl⟩
    · rw [getD_set_ne (Ne.symm hjl), getD_set_ne (Ne.symm hjl), getD_set_ne (Ne.symm hjl)]
      exact hdone j (by omega)
  · sep_run

/-! ### 2. `extWriteBackLight`: decode child colors and scatter into `parentPhi` -/

/-- Read `mSub` updated colors from `subColoringDS` at `cH`, decode each positive color
`c ↦ kSub * twoR + c`, and write it into `parentPhi[orig]` where `orig = lightEdgesPtr[4*loc]`,
in `O(mSub + 1)` steps. -/
wram_def extWriteBackLight (cH, mSub, kSub, twoR, lightEdgesPtr, parentPhi) {
  phiArr := mem[cH + 5]
  off := kSub * twoR
  for loc in 0 .. mSub {
    orig := mem[lightEdgesPtr + 4 * loc]
    c := mem[phiArr + loc]
    if 0 < c {
      mem[parentPhi + orig] := off + c
    } else {
      mem[parentPhi + orig] := 0
    }
  }
  return 0
}

/-- Input bundle for `extWriteBackLight`. -/
structure ExtWriteBackInput where
  cfg : SubColCfg
  GSub : EdgeGraph ℕ ℕ
  χSub : ℕ → Option ℕ
  ds : DictState
  E_k : Finset ℕ
  B : EdgeBij E_k cfg.m
  sliceL : List ℕ
  parentPhiIn : List ℕ
  m : ℕ
  μ : ℕ
  η : ℕ
  kSub : ℕ

/-- Decoded color value written to `parentPhi` for a color `o : Option ℕ` in block `kSub`. -/
def decodeOptColor (μ η kSub : ℕ) (o : Option ℕ) : ℕ :=
  match o with
  | none => 0
  | some d => decodeColor (colorPairBlock μ η (kSub + 1)) d

theorem decodeOptColor_eq {μ η kSub : ℕ} {o : Option ℕ}
    (hb : ∀ d, o = some d → 1 ≤ d ∧ d ≤ 2 * blockSize μ η) :
    decodeOptColor μ η kSub o =
      if 0 < o.getD 0 then kSub * (2 * blockSize μ η) + o.getD 0 else 0 := by
  rcases Option.eq_none_or_eq_some o with rfl | ⟨d, rfl⟩
  · simp [decodeOptColor]
  · obtain ⟨hd1, hd2⟩ := hb d rfl
    simp only [decodeOptColor, Option.getD_some, show 0 < d by omega, ↓reduceIte]
    exact decodeColor_colorPairBlock hd1 hd2

/-- Specification of `extWriteBackLight`: leaves `subColoringDS` untouched, writes
`decodeOptColor μ η kSub (χSub (B.toLocal e))` at every `e ∈ E_k`, and preserves `parentPhi`
at every `e ∉ E_k`. -/
def extWriteBackLightSpec (w : ℕ) : Spec ExtWriteBackInput where
  pre := fun q args =>
    let twoR := 2 * blockSize q.μ q.η
    ⨆ (cH : ℕ) (lightEdgesPtr : ℕ) (parentPhi : ℕ),
      ⌜args = [cH, q.cfg.m, q.kSub, twoR, lightEdgesPtr, parentPhi] ∧
        q.cfg.μ = twoR ∧
        10 ≤ q.η ∧ 10 * q.η < q.μ ∧ q.kSub < q.η ∧
        q.E_k ⊆ Finset.range q.m ∧
        q.sliceL.length = 4 * q.cfg.m ∧
        (∀ loc < q.cfg.m, q.sliceL.getD (4 * loc) 0 = q.B.toOrig loc) ∧
        q.parentPhiIn.length = q.m ∧
        4 * q.cfg.m + 4 < 2 ^ w ∧ q.m + 2 < 2 ^ w ∧ q.μ + 1 < 2 ^ w ∧ q.η + 2 < 2 ^ w ∧
        lightEdgesPtr + 4 * q.cfg.m ≤ 2 ^ w ∧ parentPhi + q.m ≤ 2 ^ w⌝ *
      subColoringDS w cH q.cfg q.GSub q.χSub q.ds *
      Assn.list lightEdgesPtr q.sliceL *
      Assn.list parentPhi q.parentPhiIn
  post := fun q args r =>
    let twoR := 2 * blockSize q.μ q.η
    ⨆ (cH : ℕ) (lightEdgesPtr : ℕ) (parentPhi : ℕ) (parentPhiOut : List ℕ),
      ⌜args = [cH, q.cfg.m, q.kSub, twoR, lightEdgesPtr, parentPhi] ∧ r = 0 ∧
        parentPhiOut.length = q.m ∧
        (∀ e ∈ q.E_k,
          parentPhiOut.getD e 0 = decodeOptColor q.μ q.η q.kSub (q.χSub (q.B.toLocal e))) ∧
        (∀ e < q.m, e ∉ q.E_k → parentPhiOut.getD e 0 = q.parentPhiIn.getD e 0)⌝ *
      subColoringDS w cH q.cfg q.GSub q.χSub q.ds *
      Assn.list lightEdgesPtr q.sliceL *
      Assn.list parentPhi parentPhiOut

theorem extWriteBackLight_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 15 < 2 ^ w)
    (hp : p.procs[f]? = some extWriteBackLight) :
    MeetsPriv w p f ((extWriteBackLightSpec w).withCost fun q _ => 95 * q.cfg.m + 60) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter q with hcfgμ hη hμ hkSub hEsub hsLen hsOrig hpLen hmSub4W hmW hμW hηW hsAddr hpAddr
  set twoR := 2 * blockSize q.μ q.η with htwoR_def
  sep_apply subColoringDS_eq w cH q.cfg q.GSub q.χSub q.ds
  sep_words
  have hpl := h_1.phiL_len
  have hoff_w : q.kSub * twoR + twoR ≤ q.μ := by
    have h1 : (q.kSub + 1) * twoR ≤ q.η * twoR := Nat.mul_le_mul_right _ hkSub
    have h2 := activeColors_le q.μ q.η
    rw [activeColors_eq_mul_twoR, ← htwoR_def] at h2
    have h3 : (q.kSub + 1) * twoR = q.kSub * twoR + twoR := by ring
    omega
  sep_step
  dsimp [SubColCfg.header] at hphiArr; subst hphiArr
  sep_step; subst hoff
  sep_for
    (fun loc (st : ℕ × ℕ × List ℕ) =>
      let (origv, cv, pPhiC) := st
      ⟨[cH, q.cfg.m, q.kSub, twoR, lightEdgesPtr, parentPhi,
        q.cfg.phiArr, q.kSub * twoR, loc, origv, cv],
       (),
       loc ≤ q.cfg.m ∧ pPhiC.length = q.m ∧
       (∀ j < loc,
         pPhiC.getD (q.B.toOrig j) 0 = decodeOptColor q.μ q.η q.kSub (q.χSub j)) ∧
       (∀ e < q.m, (∀ j < loc, q.B.toOrig j ≠ e) → pPhiC.getD e 0 = q.parentPhiIn.getD e 0),
       75 * (q.cfg.m - loc) + 30,
       [Assn.list cH q.cfg.header, Assn.list q.cfg.uArr uL, Assn.list q.cfg.vArr vL,
        Assn.list q.cfg.phiArr phiL,
        Assn.list lightEdgesPtr q.sliceL, Assn.list parentPhi pPhiC]⟩)
    with ⟨origv, cv, pPhiC⟩
  · have hpCL := hinv_1; have hdone := hinv_2; have hrem := hinv_3
    have horig_eq : q.sliceL[4 * loc]'(by wr_omega) = q.B.toOrig loc := by
      have := hsOrig loc hhi; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    have horig_mem : q.B.toOrig loc ∈ q.E_k := q.B.toOrig_mem loc hhi
    have horig_lt : q.B.toOrig loc < q.m := Finset.mem_range.mp (hEsub horig_mem)
    have hc_eq : phiL[loc]'(by wr_omega) = (q.χSub loc).getD 0 := by
      have := h_1.phiL_eq loc hhi; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    have hcb : ∀ d, q.χSub loc = some d → 1 ≤ d ∧ d ≤ 2 * blockSize q.μ q.η := by
      intro d hd
      have hb := h_1.proper.color_bounds (h.edges_eq ▸ Finset.mem_range.mpr hhi) hd
      omega
    have hdec_eq := decodeOptColor_eq (μ := q.μ) (η := q.η) (kSub := q.kSub) hcb
    rw [← htwoR_def] at hdec_eq
    have hc_le_twoR : (q.χSub loc).getD 0 ≤ twoR := by
      rcases Option.eq_none_or_eq_some (q.χSub loc) with h0 | ⟨d, hd⟩
      · simp [h0]
      · have := hcb d hd; rw [hd]; dsimp only [Option.getD_some]; omega
    sep_step; rw [horig_eq] at horig; subst horig
    sep_step; rw [hc_eq]
    sep_step
    · have hdec_pos : decodeOptColor q.μ q.η q.kSub (q.χSub loc) =
          q.kSub * twoR + (q.χSub loc).getD 0 := by
        rw [hdec_eq]; simp only [hcond, ↓reduceIte]
      sep_step
      · intro j hj
        by_cases hjl : j = loc
        · subst hjl; rw [getD_set_eq (by wr_omega), hdec_pos]
        · have hne : q.B.toOrig loc ≠ q.B.toOrig j := fun heq =>
            hjl (q.B.toOrig_injOn hhi (by omega) heq).symm
          rw [getD_set_ne hne]; exact hdone j (by omega)
      · intro e he hnot
        have hne : q.B.toOrig loc ≠ e := hnot loc (by omega)
        rw [getD_set_ne hne]
        exact hrem e he fun j hj => hnot j (by omega)
    · have hdec_zero : decodeOptColor q.μ q.η q.kSub (q.χSub loc) = 0 := by
        have hnot : ¬ (0 < (q.χSub loc).getD 0) := by omega
        rw [hdec_eq]; simp only [hnot, ↓reduceIte]
      sep_step
      · intro j hj
        by_cases hjl : j = loc
        · subst hjl; rw [getD_set_eq (by wr_omega), hdec_zero]
        · have hne : q.B.toOrig loc ≠ q.B.toOrig j := fun heq =>
            hjl (q.B.toOrig_injOn hhi (by omega) heq).symm
          rw [getD_set_ne hne]; exact hdone j (by omega)
      · intro e he hnot
        have hne : q.B.toOrig loc ≠ e := hnot loc (by omega)
        rw [getD_set_ne hne]
        exact hrem e he fun j hj => hnot j (by omega)
  · have hpCL := hinv_1; have hdone := hinv_2; have hrem := hinv_3
    sep_run
    sep_apply subColoringDS_intro h h_1 h_2
    sep_entail
    · intro e he
      have hloc_lt : q.B.toLocal e < q.cfg.m := q.B.toLocal_lt e he
      have h1 := hdone (q.B.toLocal e) hloc_lt
      rwa [q.B.toOrig_toLocal e he] at h1
    · intro e he hnot
      exact hrem e he fun j hj heq => hnot (heq ▸ q.B.toOrig_mem j hj)

end

end VizingDet.Prog
