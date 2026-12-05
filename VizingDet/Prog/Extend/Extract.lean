module

public import VizingDet.Prog.Extend.Renumber
public import VizingDet.Sec8.SubColoringInit
public import VizingDet.Sec8.UFan3Ops
public import VizingDet.Sec8.UFan3Insert
public import Vizing.DS9.IntrusiveDLL

/-!
# Extracting from and building `SubColoringDS * UFan3DS` for `Extend-Coloring`

Low-level WordRAM procedures for snapshotting headers, extracting edge arrays and u-fan lists
from `SubColoringDS * UFan3DS`, and rebuilding `(SubColoringDS, UFan3DS)` for a renumbered
subproblem in `O(m' + 1)` time and linear space (see `README.md`, "Space"):

* `ufan8` / `flatFans`: flat 8-word encoding `[u, v, w, e1, e2, cu, cv, cw]` of a list of u-fans.
* `extSaveHeaders`: snapshots the 11 parent layout words from `cH` and `uH` into `metaBuf[0..10]`
  (`MeetsPriv`, cost `170`).
* `extExtractEdges`: copies `uArr`, `vArr`, `phiArr` out of `subColoringDS` (`MeetsPriv`, cost
  `65 * m + 75`).
* `extExtractFans`: extracts all live u-fans from `ufan3DS` as `flatFans fanList` (`MeetsPriv`,
  cost `310 * |U| + 260`).
* `extInsertFans`: inserts a duplicate-free list of u-fans forming a separable collection into an
  empty `ufan3DS` (`OMeets`, cost `1480 * |U| + 45`).
* `extBuildSubDS`: builds `(subColoringDS, ufan3DS)` for a renumbered subproblem from cleared
  parent backing arrays (`OMeets`, cost `130 * m' + 1480 * |U'| + 440`).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Flat 8-word u-fan list encoding (`ufan8`, `flatFans`) -/

/-- Flat 8-word RAM encoding `[u, v, w, e1, e2, cu, cv, cw]` of a `UFan3 ℕ ℕ`. -/
def ufan8 (f : UFan3 ℕ ℕ) : List ℕ :=
  [f.center, f.leaf₁, f.leaf₂, f.edge₁, f.edge₂, f.colorCenter, f.colorLeaf₁, f.colorLeaf₂]

@[simp, sep_len] theorem ufan8_length (f : UFan3 ℕ ℕ) : (ufan8 f).length = 8 := rfl

/-- Concatenation of 8-word encodings of a list of u-fans. -/
def flatFans (fs : List (UFan3 ℕ ℕ)) : List ℕ :=
  fs.flatMap ufan8

@[simp, sep_len] theorem flatFans_length (fs : List (UFan3 ℕ ℕ)) :
    (flatFans fs).length = 8 * fs.length := by
  induction fs with
  | nil => rfl
  | cons f t ih =>
    simp only [flatFans, List.flatMap_cons, List.length_append, ufan8_length, List.length_cons]
    change 8 + (flatFans t).length = 8 * (t.length + 1)
    omega

theorem flatFans_nil : flatFans [] = [] := rfl

theorem flatFans_append (fs₁ fs₂ : List (UFan3 ℕ ℕ)) :
    flatFans (fs₁ ++ fs₂) = flatFans fs₁ ++ flatFans fs₂ :=
  List.flatMap_append ..

theorem flatFans_singleton (f : UFan3 ℕ ℕ) : flatFans [f] = ufan8 f := by
  simp [flatFans]

theorem flatFans_getElem {fs : List (UFan3 ℕ ℕ)} {i j : ℕ}
    (hi : i < fs.length) (hj : j < 8) :
    (flatFans fs)[8 * i + j]'(by rw [flatFans_length]; omega) = (ufan8 (fs[i]'hi))[j]'hj := by
  induction fs generalizing i with
  | nil => cases hi
  | cons f t ih =>
    cases i with
    | zero =>
      simp only [flatFans, List.flatMap_cons, Nat.mul_zero, Nat.zero_add]
      rw [List.getElem_append_left (by simp [hj])]
      rfl
    | succ i' =>
      have hi' : i' < t.length := by simpa using hi
      simp only [flatFans, List.flatMap_cons]
      have hge : (ufan8 f).length ≤ 8 * (i' + 1) + j := by simp; omega
      rw [List.getElem_append_right hge]
      have hidx : 8 * (i' + 1) + j - (ufan8 f).length = 8 * i' + j := by simp; omega
      simp only [hidx]
      exact ih hi'

theorem flatFans_getD {fs : List (UFan3 ℕ ℕ)} {i j : ℕ}
    (hi : i < fs.length) (hj : j < 8) :
    (flatFans fs).getD (8 * i + j) 0 = (ufan8 (fs[i]'hi)).getD j 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [flatFans_length]; omega),
      List.getD_eq_getElem _ _ (by simp [hj])]
  exact flatFans_getElem hi hj

/-- The 11-word parent configuration snapshot stored in `metaBuf[0..10]` (padded to 16 words). -/
def parentMetaHeader (cCfg : SubColCfg) (uCfg : UFan3Cfg) : List ℕ :=
  [cCfg.n, cCfg.m, cCfg.μ, cCfg.uArr, cCfg.vArr, cCfg.phiArr, cCfg.dictH,
   uCfg.recBase, uCfg.freeIdBase, uCfg.edgeOwnerBase, uCfg.activeFansBase]

@[simp, sep_len] theorem parentMetaHeader_length (cCfg : SubColCfg) (uCfg : UFan3Cfg) :
    (parentMetaHeader cCfg uCfg).length = 11 := rfl

/-! ### 1. `extSaveHeaders`: snapshot parent header fields into `metaBuf[0..10]` -/

/-- Copy the 11 parent header fields `[n, m, mu, uArr, vArr, phiArr, D, recBase, freeIdBase,
edgeOwnerBase, activeFansBase]` from `cH[0..6]` and `uH[2..5]` into `metaBuf[0..10]`. -/
wram_def extSaveHeaders (cH, uH, metaBuf) {
  mem[metaBuf] := mem[cH]
  mem[metaBuf + 1] := mem[cH + 1]
  mem[metaBuf + 2] := mem[cH + 2]
  mem[metaBuf + 3] := mem[cH + 3]
  mem[metaBuf + 4] := mem[cH + 4]
  mem[metaBuf + 5] := mem[cH + 5]
  mem[metaBuf + 6] := mem[cH + 6]
  mem[metaBuf + 7] := mem[uH + 2]
  mem[metaBuf + 8] := mem[uH + 3]
  mem[metaBuf + 9] := mem[uH + 4]
  mem[metaBuf + 10] := mem[uH + 5]
  return 0
}

def extSaveHeadersSpec (w : ℕ) :
    Spec (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) × DictState) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, ds) args =>
    ⨆ (cH : ℕ) (uH : ℕ) (metaBuf : ℕ),
      ⌜args = [cH, uH, metaBuf]⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.free metaBuf 11
  post := fun (cCfg, uCfg, G, χ, U, idMap, ds) args r =>
    ⨆ (cH : ℕ) (uH : ℕ) (metaBuf : ℕ),
      ⌜args = [cH, uH, metaBuf] ∧ r = 0⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list metaBuf (parentMetaHeader cCfg uCfg)

theorem extSaveHeaders_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 15 < 2 ^ w)
    (hp : p.procs[f]? = some extSaveHeaders) :
    MeetsPriv w p f ((extSaveHeadersSpec w).withCost fun _ _ => 170) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, ds⟩
  rw [Assn.free]
  sep_words
  sep_apply subColoringDS_eq w cH cCfg G χ ds
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  sep_apply subColoringDS_intro h h_1 h_2
  sep_apply ufan3DS_intro h_3 h_4
  sep_run
  rfl

/-! ### 2. `extExtractEdges`: copy `(uArr, vArr, phiArr)` out of `subColoringDS` -/

/-- Copy `uArr[0..m-1]`, `vArr[0..m-1]`, `phiArr[0..m-1]` out of `subColoringDS` at `cH` into
zeroed arrays `dstU`, `dstV`, `dstPhi` in `O(m + 1)` time. -/
wram_def extExtractEdges (cH, dstU, dstV, dstPhi) {
  m := mem[cH + 1]
  uArr := mem[cH + 3]
  vArr := mem[cH + 4]
  phiArr := mem[cH + 5]
  for j in 0 .. m {
    mem[dstU + j] := mem[uArr + j]
    mem[dstV + j] := mem[vArr + j]
    mem[dstPhi + j] := mem[phiArr + j]
  }
  return 0
}

def extExtractEdgesSpec (w : ℕ) :
    Spec (SubColCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState) where
  pre := fun (cfg, G, χ, ds) args =>
    ⨆ (cH : ℕ) (dstU : ℕ) (dstV : ℕ) (dstPhi : ℕ),
      ⌜args = [cH, dstU, dstV, dstPhi]⌝ *
      subColoringDS w cH cfg G χ ds *
      Assn.free dstU cfg.m * Assn.free dstV cfg.m * Assn.free dstPhi cfg.m
  post := fun (cfg, G, χ, ds) args r =>
    ⨆ (cH : ℕ) (dstU : ℕ) (dstV : ℕ) (dstPhi : ℕ)
      (uL : List ℕ) (vL : List ℕ) (phiL : List ℕ),
      ⌜args = [cH, dstU, dstV, dstPhi] ∧ r = 0 ∧
        SubColGraphInv cfg G uL vL ∧
        phiL.length = cfg.m ∧
        (∀ e < cfg.m, phiL.getD e 0 = (χ e).getD 0)⌝ *
      subColoringDS w cH cfg G χ ds *
      Assn.list dstU uL * Assn.list dstV vL * Assn.list dstPhi phiL

theorem extExtractEdges_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 6 < 2 ^ w)
    (hp : p.procs[f]? = some extExtractEdges) :
    MeetsPriv w p f ((extExtractEdgesSpec w).withCost fun x _ => 65 * x.1.m + 75) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, χ, ds⟩
  rw [Assn.free, Assn.free, Assn.free]
  sep_words
  sep_apply subColoringDS_eq w cH cfg G χ ds
  have hG : SubColGraphInv cfg G uL vL := h
  have hS : SubColStateInv cfg G χ phiL ds := h_1
  have hW : SubColWordOk w cfg := h_2
  have hul := hG.uL_len; have hvl := hG.vL_len; have hpl := hS.phiL_len
  sep_step; dsimp [SubColCfg.header] at hm; subst hm
  sep_step; dsimp [SubColCfg.header] at huArr; subst huArr
  sep_step; dsimp [SubColCfg.header] at hvArr; subst hvArr
  sep_step; dsimp [SubColCfg.header] at hphiArr; subst hphiArr
  sep_apply (show Assn.list dstU (List.replicate cfg.m 0) = Assn.list dstU (copyPrefix uL 0) by
    rw [copyPrefix_zero, hul])
  sep_apply (show Assn.list dstV (List.replicate cfg.m 0) = Assn.list dstV (copyPrefix vL 0) by
    rw [copyPrefix_zero, hvl])
  sep_apply (show Assn.list dstPhi (List.replicate cfg.m 0) = Assn.list dstPhi (copyPrefix phiL 0) by
    rw [copyPrefix_zero, hpl])
  sep_for
    (fun j =>
      ⟨[cH, dstU, dstV, dstPhi, cfg.m, cfg.uArr, cfg.vArr, cfg.phiArr, j],
       (),
       j ≤ cfg.m,
       50 * (cfg.m - j) + 10,
       [Assn.list cH cfg.header, Assn.list cfg.uArr uL, Assn.list cfg.vArr vL,
        Assn.list cfg.phiArr phiL,
        Assn.list dstU (copyPrefix uL j),
        Assn.list dstV (copyPrefix vL j),
        Assn.list dstPhi (copyPrefix phiL j)]⟩)
  · have hlu : (copyPrefix uL j).length = cfg.m := by rw [length_copyPrefix (by wr_omega), hul]
    have hlv : (copyPrefix vL j).length = cfg.m := by rw [length_copyPrefix (by wr_omega), hvl]
    have hlc : (copyPrefix phiL j).length = cfg.m := by rw [length_copyPrefix (by wr_omega), hpl]
    sep_step; sep_step; sep_step
    · exact set_copyPrefix (by wr_omega : j < uL.length)
    · exact set_copyPrefix (by wr_omega : j < vL.length)
    · exact set_copyPrefix (by wr_omega : j < phiL.length)
  · sep_apply (show Assn.list dstU (copyPrefix uL cfg.m) = Assn.list dstU uL by
      rw [← hul, copyPrefix_full])
    sep_apply (show Assn.list dstV (copyPrefix vL cfg.m) = Assn.list dstV vL by
      rw [← hvl, copyPrefix_full])
    sep_apply (show Assn.list dstPhi (copyPrefix phiL cfg.m) = Assn.list dstPhi phiL by
      rw [← hpl, copyPrefix_full])
    sep_apply subColoringDS_intro hG hS hW
    sep_run
    exact hS.phiL_eq

/-! ### 3. `extExtractFans`: copy all live u-fans out of `ufan3DS` as flat 8-tuples -/

/-- Copy all `lam = |U|` live u-fan 8-tuples out of `ufan3DS` into `rawFans[0 .. 8*lam - 1]`
using scratch `idBuf[0..m-1]` and `tmp9[0..8]` (both restored to zero), returning `lam`. -/
wram_def extExtractFans (fCopyIds fReadRec fZero : ℕ) (uH, idBuf, tmp9, rawFans) {
  lam := fCopyIds(uH, idBuf)
  for i in 0 .. lam {
    id := mem[idBuf + i]
    live := fReadRec(uH, id, tmp9)
    base := rawFans + 8 * i
    mem[base] := mem[tmp9 + 1]
    mem[base + 1] := mem[tmp9 + 2]
    mem[base + 2] := mem[tmp9 + 3]
    mem[base + 3] := mem[tmp9 + 4]
    mem[base + 4] := mem[tmp9 + 5]
    mem[base + 5] := mem[tmp9 + 6]
    mem[base + 6] := mem[tmp9 + 7]
    mem[base + 7] := mem[tmp9 + 8]
    d := 0
  }
  r := fZero(idBuf, lam)
  r := fZero(tmp9, 9)
  return lam
}

private theorem set_copyPrefix8 {fs : List (UFan3 ℕ ℕ)} {i : ℕ} (hi : i < fs.length) :
    let f := fs[i]'hi
    let cur := flatFans (fs.take i) ++ List.replicate (8 * (fs.length - i)) 0
    ((((((((cur.set (8 * i) f.center).set (8 * i + 1) f.leaf₁).set (8 * i + 2) f.leaf₂).set
      (8 * i + 3) f.edge₁).set (8 * i + 4) f.edge₂).set (8 * i + 5) f.colorCenter).set
      (8 * i + 6) f.colorLeaf₁).set (8 * i + 7) f.colorLeaf₂) =
    flatFans (fs.take (i + 1)) ++ List.replicate (8 * (fs.length - (i + 1))) 0 := by
  intro f cur
  have hcur_len : cur.length = 8 * fs.length := by
    simp only [cur, List.length_append, flatFans_length, List.length_take, List.length_replicate]
    omega
  have htake : fs.take (i + 1) = fs.take i ++ [f] := List.take_succ_eq_append_getElem hi
  rw [htake, flatFans_append, flatFans_singleton, List.append_assoc]
  have hright_len : (flatFans (fs.take i) ++ (ufan8 f ++ List.replicate (8 * (fs.length - (i + 1))) 0)).length =
      8 * fs.length := by
    simp only [List.length_append, flatFans_length, List.length_take, ufan8_length, List.length_replicate]
    omega
  refine List.ext_getElem (by simp [hcur_len, hright_len]) fun k hk1 hk2 => ?_
  have hk_lt : k < 8 * fs.length := by rwa [hright_len] at hk2
  by_cases hlt : k < 8 * i
  · have hne0 : 8 * i ≠ k := by omega
    have hne1 : 8 * i + 1 ≠ k := by omega
    have hne2 : 8 * i + 2 ≠ k := by omega
    have hne3 : 8 * i + 3 ≠ k := by omega
    have hne4 : 8 * i + 4 ≠ k := by omega
    have hne5 : 8 * i + 5 ≠ k := by omega
    have hne6 : 8 * i + 6 ≠ k := by omega
    have hne7 : 8 * i + 7 ≠ k := by omega
    simp only [List.getElem_set_ne hne7, List.getElem_set_ne hne6, List.getElem_set_ne hne5,
      List.getElem_set_ne hne4, List.getElem_set_ne hne3, List.getElem_set_ne hne2,
      List.getElem_set_ne hne1, List.getElem_set_ne hne0]
    have hlen_t : (flatFans (fs.take i)).length = 8 * i := by
      rw [flatFans_length, List.length_take]; omega
    simp only [cur, List.getElem_append_left (by rw [hlen_t]; exact hlt)]
  · by_cases hmid : k < 8 * i + 8
    · have hlen_t : (flatFans (fs.take i)).length = 8 * i := by
        rw [flatFans_length, List.length_take]; omega
      rw [List.getElem_append_right (by rw [hlen_t]; omega),
          List.getElem_append_left (by rw [hlen_t, ufan8_length]; omega)]
      have hdiff : k - (flatFans (fs.take i)).length = k - 8 * i := by rw [hlen_t]
      simp only [hdiff]
      obtain ⟨j, rfl, hj⟩ : ∃ j, k = 8 * i + j ∧ j < 8 := ⟨k - 8 * i, by omega, by omega⟩
      have hsub : 8 * i + j - 8 * i = j := by omega
      simp only [hsub]
      interval_cases j <;>
        simp [ufan8, List.getElem_set_self, List.getElem_set_ne]
    · have hne0 : 8 * i ≠ k := by omega
      have hne1 : 8 * i + 1 ≠ k := by omega
      have hne2 : 8 * i + 2 ≠ k := by omega
      have hne3 : 8 * i + 3 ≠ k := by omega
      have hne4 : 8 * i + 4 ≠ k := by omega
      have hne5 : 8 * i + 5 ≠ k := by omega
      have hne6 : 8 * i + 6 ≠ k := by omega
      have hne7 : 8 * i + 7 ≠ k := by omega
      simp only [List.getElem_set_ne hne7, List.getElem_set_ne hne6, List.getElem_set_ne hne5,
        List.getElem_set_ne hne4, List.getElem_set_ne hne3, List.getElem_set_ne hne2,
        List.getElem_set_ne hne1, List.getElem_set_ne hne0]
      have hlen_t : (flatFans (fs.take i)).length = 8 * i := by
        rw [flatFans_length, List.length_take]; omega
      simp only [cur]
      rw [List.getElem_append_right (by rw [hlen_t]; omega),
          List.getElem_append_right (by rw [hlen_t]; omega),
          List.getElem_append_right (by rw [hlen_t, ufan8_length]; omega)]
      simp

def extExtractFansSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × DictState) where
  pre := fun (uCfg, G, U, idMap, ds) args =>
    ⨆ (uH : ℕ) (idBuf : ℕ) (tmp9 : ℕ) (rawFans : ℕ),
      ⌜args = [uH, idBuf, tmp9, rawFans] ∧ rawFans + 4 * uCfg.m ≤ 2 ^ w⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.free idBuf uCfg.m *
      Assn.free tmp9 9 *
      Assn.free rawFans (4 * uCfg.m)
  post := fun (uCfg, G, U, idMap, ds) args lam =>
    ⨆ (uH : ℕ) (idBuf : ℕ) (tmp9 : ℕ) (rawFans : ℕ) (fanList : List (UFan3 ℕ ℕ)),
      ⌜args = [uH, idBuf, tmp9, rawFans] ∧
        lam = U.card ∧
        fanList.Nodup ∧
        fanList.toFinset = U ∧
        fanList.length = U.card ∧
        8 * U.card ≤ 4 * uCfg.m⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.free idBuf uCfg.m *
      Assn.free tmp9 9 *
      Assn.list rawFans (flatFans fanList) *
      Assn.free (rawFans + 8 * U.card) (4 * uCfg.m - 8 * U.card)

theorem extExtractFans_meetsPriv {w : ℕ} {p : Program} {f fCopyIds fReadRec fZero : ℕ}
    (hw : 15 < 2 ^ w)
    (hp : p.procs[f]? = some (extExtractFans fCopyIds fReadRec fZero))
    (hCopyIds : MeetsPriv w p fCopyIds
      ((u3CopyActiveIdsSpec w).withCost fun x _ => 30 * x.2.2.1.card + 55))
    (hReadRec : MeetsPriv w p fReadRec
      ((u3ReadRecSpec w).withCost fun _ _ => 135))
    (hZero : MeetsPriv w p fZero
      (arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14)) :
    MeetsPriv w p f ((extExtractFansSpec w).withCost fun x _ => 320 * x.2.2.1.card + 280) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hC := hCopyIds isPriv
  have hR := hReadRec isPriv
  have hZ := hZero isPriv
  sep_enter ⟨uCfg, G, U, idMap, ds⟩ with hraw_w
  sep_words
  have hE : G.edges = Finset.range uCfg.m := by assumption
  have hStruct : IsStructurallySeparable3 G uCfg.μ U := by assumption
  have hW : UFan3WordOk w uCfg := by assumption
  have hid_mem : ∀ id f, idMap id = some f → f ∈ U := by assumption
  have hid_surj : ∀ f ∈ U, ∃ id < uCfg.m, idMap id = some f := by assumption
  have hid_inj : ∀ id1 id2 f, idMap id1 = some f → idMap id2 = some f → id1 = id2 := by assumption
  have h2U : 2 * U.card ≤ uCfg.m := by
    have := hStruct.two_mul_card_le_edges; rwa [hE, Finset.card_range] at this
  have hU_le : U.card ≤ uCfg.m := by omega
  have h8U : 8 * U.card ≤ 4 * uCfg.m := by omega
  sep_apply free_split_le idBuf hU_le
  sep_apply free_split_le rawFans h8U
  sep_apply (show Assn.free idBuf U.card = Assn.list idBuf (List.replicate U.card 0) by rfl)
  sep_apply (show Assn.free tmp9 9 = Assn.list tmp9 (List.replicate 9 0) by rfl)
  sep_step from (uCfg, G, U, idMap, ds, List.replicate U.card 0) with hl_nd hl_fin
  have hl_len : l.length = U.card := by
    have hcard : (ufan3IdSet uCfg.m idMap).card = U.card := by assumption
    rw [← List.toFinset_card_of_nodup hl_nd, hl_fin, hcard]
  -- Build `fanList` by mapping each ID `id ∈ l` to its u-fan `f` (`idMap id = some f`).
  have hl_some : ∀ id ∈ l, id < uCfg.m ∧ ∃ g, idMap id = some g := by
    intro id hid
    have hmem : id ∈ ufan3IdSet uCfg.m idMap := hl_fin ▸ List.mem_toFinset.mpr hid
    exact mem_ufan3IdSet.mp hmem
  let fanOfId : ℕ → UFan3 ℕ ℕ := fun id =>
    (idMap id).getD ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  let fanList : List (UFan3 ℕ ℕ) := l.map fanOfId
  have hfl_len : fanList.length = U.card := by simp [fanList, hl_len]
  have hfl_get : ∀ i (hi : i < U.card),
      idMap (l[i]'(by omega)) = some (fanList[i]'(by omega)) := by
    intro i hi
    obtain ⟨_, g, hg⟩ := hl_some (l[i]'(by omega)) (List.getElem_mem (by omega))
    have hfi : fanList[i]'(by omega) = g := by simp [fanList, fanOfId, hg]
    rw [hfi]; exact hg
  have hfl_nd : fanList.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha : a.val < U.card := by omega
    have hb : b.val < U.card := by omega
    have h1 := hfl_get a.val ha
    have h2 := hfl_get b.val hb
    dsimp only at hab
    rw [hab] at h1
    have hid_eq : l[a.val]'(by omega) = l[b.val]'(by omega) := hid_inj _ _ _ h1 h2
    exact Fin.ext ((List.Nodup.getElem_inj_iff hl_nd).mp hid_eq)
  have hfl_fin : fanList.toFinset = U := by
    ext g
    simp only [List.mem_toFinset, fanList, List.mem_map]
    constructor
    · rintro ⟨id, hid, rfl⟩
      obtain ⟨_, g', hg'⟩ := hl_some id hid
      simpa [fanOfId, hg'] using hid_mem id g' hg'
    · intro hgU
      obtain ⟨id, hid_lt, hslot⟩ := hid_surj g hgU
      have hid_mem_l : id ∈ l :=
        List.mem_toFinset.mp (hl_fin.symm ▸ mem_ufan3IdSet.mpr ⟨hid_lt, g, hslot⟩)
      exact ⟨id, hid_mem_l, by simp [fanOfId, hslot]⟩
  sep_apply (show Assn.free rawFans (8 * U.card) =
      Assn.list rawFans (flatFans (fanList.take 0) ++ List.replicate (8 * (fanList.length - 0)) 0) by
    rw [Assn.free]; simp [flatFans_nil, hfl_len])
  sep_for
    (fun i (s : ℕ × ℕ × ℕ × ℕ × List ℕ) =>
      let (idv, livev, basev, dv, tmpL) := s
      ⟨[uH, idBuf, tmp9, rawFans, U.card, i, idv, livev, basev, dv, 0],
       (),
       i ≤ U.card ∧ tmpL.length = 9,
       255 * (U.card - i) + 18 * U.card + 200,
       [ufan3DS w uH uCfg G U idMap ds,
        Assn.list idBuf l,
        Assn.list tmp9 tmpL,
        Assn.list rawFans (flatFans (fanList.take i) ++ List.replicate (8 * (fanList.length - i)) 0),
        Assn.free (idBuf + U.card) (uCfg.m - U.card),
        Assn.free (rawFans + 8 * U.card) (4 * uCfg.m - 8 * U.card)]⟩)
    with ⟨idv, livev, basev, dv, tmpL⟩
  · have htmp_len : tmpL.length = 9 := hinv_1
    have hid_lt : l[i]'(by wr_omega) < uCfg.m := (hl_some _ (List.getElem_mem (by wr_omega))).1
    have hslot_i : idMap (l[i]'(by wr_omega)) = some (fanList[i]'(by wr_omega)) := hfl_get i hhi
    have h8i_w : rawFans + 8 * i + 7 < 2 ^ w := by wr_omega
    have hcur_len : (flatFans (fanList.take i) ++ List.replicate (8 * (fanList.length - i)) 0).length =
        8 * U.card := by
      simp only [List.length_append, flatFans_length, List.length_take, List.length_replicate, hfl_len]
      omega
    sep_step
    sep_step from (uCfg, G, U, idMap, ds, tmpL) with _ _ _
    rw [hslot_i]
    sep_step; subst hbase
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have hstep_eq := set_copyPrefix8 (fs := fanList) (i := i) (by wr_omega)
    dsimp only at hstep_eq
    sep_apply (show Assn.list rawFans _ =
        Assn.list rawFans (flatFans (fanList.take (i + 1)) ++ List.replicate (8 * (fanList.length - (i + 1))) 0) by
      exact congrArg (Assn.list rawFans) hstep_eq)
    sep_run
  · have htmp_len : tmpL.length = 9 := hinv_1
    sep_apply (show Assn.list rawFans
        (flatFans (fanList.take U.card) ++ List.replicate (8 * (fanList.length - U.card)) 0) =
        Assn.list rawFans (flatFans fanList) by
      rw [← hfl_len, List.take_length, Nat.sub_self]; simp)
    sep_step from l
    sep_step from tmpL
    rw [hl_len, htmp_len]
    sep_apply (free_split_le idBuf hU_le).symm
    sep_run

/-! ### 4. `extInsertFans`: insert a list of u-fans into an empty `ufan3DS` -/

/-- Insert `uSub` u-fans encoded as 8-word tuples in `fansArr[0 .. 8*uSub - 1]` into `ufan3DS`
at `uH` (paired with `subColoringDS` at `cH`) via `u3Insert`, in `O(uSub + 1)` oracle steps. -/
wram_def extInsertFans (fU3Ins : ℕ) (cH, uH, fansArr, uSub) {
  for i in 0 .. uSub {
    base := fansArr + 8 * i
    u := mem[base]
    v := mem[base + 1]
    wv := mem[base + 2]
    e1 := mem[base + 3]
    e2 := mem[base + 4]
    cu := mem[base + 5]
    cv := mem[base + 6]
    cw := mem[base + 7]
    r := fU3Ins(cH, uH, u, v, wv, e1, e2, cu, cv, cw)
    d := 0
  }
  return 0
}

def extInsertFansSpec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      List (UFan3 ℕ ℕ)) where
  pre := fun (cCfg, uCfg, G, χ, fanList) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fansArr : ℕ),
      ⌜args = [cH, uH, fansArr, fanList.length] ∧
        CfgMatch cCfg uCfg ∧
        fanList.Nodup ∧
        IsSeparable G cCfg.μ χ fanList.toFinset ∧
        fansArr + 8 * fanList.length ≤ 2 ^ w⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G ∅ (fun _ => none) ds *
      Assn.list fansArr (flatFans fanList)
  post := fun (cCfg, uCfg, G, χ, fanList) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fansArr : ℕ) (idMap' : ℕ → Option (UFan3 ℕ ℕ)),
      ⌜args = [cH, uH, fansArr, fanList.length] ∧
        r = 0 ∧ DictPreservesNonPsi ds ds'⌝ *
      subColoringDS w cH cCfg G χ ds' *
      ufan3DS w uH uCfg G fanList.toFinset idMap' ds' *
      Assn.list fansArr (flatFans fanList)

private theorem isSeparable_subset {G : EdgeGraph ℕ ℕ} {μ : ℕ} {χ : ℕ → Option ℕ}
    {U₁ U₂ : Finset (UFan3 ℕ ℕ)} (hsub : U₁ ⊆ U₂) (hSep : IsSeparable G μ χ U₂) :
    IsSeparable G μ χ U₁ :=
  ⟨fun f hf => hSep.mem_damaged f (hsub hf),
   fun f₁ hf₁ f₂ hf₂ hne => hSep.edge_disjoint f₁ (hsub hf₁) f₂ (hsub hf₂) hne,
   fun x f₁ hf₁ f₂ hf₂ c hc₁ hc₂ => hSep.color_inj x f₁ (hsub hf₁) f₂ (hsub hf₂) c hc₁ hc₂⟩

theorem extInsertFans_omeets {w : ℕ} {dp : RDictProcs} {p : Program} {f fU3Ins : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extInsertFans fU3Ins)) (isPriv : ℕ → Bool)
    (hIns : OMeets (rdictOracle w dp isPriv) w p fU3Ins
      ((u3InsertSpec w).withCost fun _ _ => 1350)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extInsertFansSpec w).withCost fun x _ => 1480 * x.2.2.2.2.length + 45) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, fanList⟩ with hMatch hnd hSep hfans_w
  sep_words
  have htake0 : (fanList.take 0).toFinset = ∅ := by simp
  sep_apply (show ufan3DS w uH uCfg G ∅ (fun _ => none) ds =
      ufan3DS w uH uCfg G (fanList.take 0).toFinset (fun _ => none) ds by rw [htake0])
  sep_for
    (fun i (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × (ℕ → Option (UFan3 ℕ ℕ)) × DictState) =>
      let (bv, uv, vv, wval, e1v, e2v, cuv, cvv, cwv, rv, dv, idM, dsCur) := s
      ⟨[cH, uH, fansArr, fanList.length, i, bv, uv, vv, wval, e1v, e2v, cuv, cvv, cwv, rv, dv],
       dsCur,
       i ≤ fanList.length ∧ DictPreservesNonPsi ds dsCur,
       1465 * (fanList.length - i) + 15,
       [subColoringDS w cH cCfg G χ dsCur,
        ufan3DS w uH uCfg G (fanList.take i).toFinset idM dsCur,
        Assn.list fansArr (flatFans fanList)]⟩)
    with ⟨bv, uv, vv, wval, e1v, e2v, cuv, cvv, cwv, rv, dv, idM, dsCur⟩
  · have hpres_i : DictPreservesNonPsi ds dsCur := hinv_1
    have h8i_w : fansArr + 8 * i + 7 < 2 ^ w := by wr_omega
    have hsub_i : (fanList.take i).toFinset ⊆ fanList.toFinset := by
      intro g hg; exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hg))
    have hSep_i : IsSeparable G cCfg.μ χ (fanList.take i).toFinset :=
      isSeparable_subset hsub_i hSep
    have htake_succ : (fanList.take (i + 1)).toFinset =
        insert (fanList[i]'hhi) (fanList.take i).toFinset := by
      ext g
      simp only [List.take_succ_eq_append_getElem hhi, List.mem_toFinset, List.mem_append,
        List.mem_singleton, Finset.mem_insert]
      tauto
    have hSep_next : IsSeparable G cCfg.μ χ (insert (fanList[i]'hhi) (fanList.take i).toFinset) := by
      rw [← htake_succ]
      refine isSeparable_subset ?_ hSep
      intro g hg; exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hg))
    sep_step; subst hbase
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    have hg0 : (flatFans fanList)[8 * i]'(by rw [flatFans_length]; omega) = (fanList[i]'hhi).center :=
      flatFans_getElem (j := 0) hhi (by omega)
    have hg1 : (flatFans fanList)[8 * i + 1]'(by rw [flatFans_length]; omega) = (fanList[i]'hhi).leaf₁ :=
      flatFans_getElem (j := 1) hhi (by omega)
    have hg2 : (flatFans fanList)[8 * i + 2]'(by rw [flatFans_length]; omega) = (fanList[i]'hhi).leaf₂ :=
      flatFans_getElem (j := 2) hhi (by omega)
    have hg3 : (flatFans fanList)[8 * i + 3]'(by rw [flatFans_length]; omega) = (fanList[i]'hhi).edge₁ :=
      flatFans_getElem (j := 3) hhi (by omega)
    have hg4 : (flatFans fanList)[8 * i + 4]'(by rw [flatFans_length]; omega) = (fanList[i]'hhi).edge₂ :=
      flatFans_getElem (j := 4) hhi (by omega)
    have hg5 : (flatFans fanList)[8 * i + 5]'(by rw [flatFans_length]; omega) = (fanList[i]'hhi).colorCenter :=
      flatFans_getElem (j := 5) hhi (by omega)
    have hg6 : (flatFans fanList)[8 * i + 6]'(by rw [flatFans_length]; omega) = (fanList[i]'hhi).colorLeaf₁ :=
      flatFans_getElem (j := 6) hhi (by omega)
    have hg7 : (flatFans fanList)[8 * i + 7]'(by rw [flatFans_length]; omega) = (fanList[i]'hhi).colorLeaf₂ :=
      flatFans_getElem (j := 7) hhi (by omega)
    rw [hg0] at hu; rw [hg1] at hv; rw [hg2] at hwv; rw [hg3] at he1
    rw [hg4] at he2; rw [hg5] at hcu; rw [hg6] at hcv; rw [hg7] at hcw
    subst hu; subst hv; subst hwv; subst he1; subst he2; subst hcu; subst hcv; subst hcw
    have hnE := hMatch.1; have hmE := hMatch.2.1; have hμE := hMatch.2.2.1
    have hDE := hMatch.2.2.2.1; have hKE := hMatch.2.2.2.2
    sep_step from (cCfg, uCfg, G, χ, (fanList.take i).toFinset, idM) with hpres_s hins_res hzero _
    have hU'_eq : U' = (fanList.take (i + 1)).toFinset := by
      have hf_eq : (⟨(fanList[i]'hhi).center, (fanList[i]'hhi).leaf₁, (fanList[i]'hhi).leaf₂,
          (fanList[i]'hhi).edge₁, (fanList[i]'hhi).edge₂, (fanList[i]'hhi).colorCenter,
          (fanList[i]'hhi).colorLeaf₁, (fanList[i]'hhi).colorLeaf₂⟩ : UFan3 ℕ ℕ) = fanList[i]'hhi := by
        cases fanList[i]'hhi; rfl
      rw [hf_eq] at hins_res
      have hok := hins_res.1 hSep_next
      by_cases hr0 : r = 0
      · simp [hr0] at hok
      · simp only [hr0, ↓reduceIte, Option.some.injEq] at hok
        rw [hok, htake_succ]
    rw [hU'_eq]
    have hpres_next : DictPreservesNonPsi ds ds_1 := fun k hk => (hpres_i k hk).trans (hpres_s k hk)
    sep_run
  · have hpres_f : DictPreservesNonPsi ds dsCur := hinv_1
    rw [List.take_length]
    sep_run

/-! ### 5. `extBuildSubDS`: initialize `(SubColoringDS, UFan3DS)` for a subproblem -/

/-- Build `(subColoringDS, ufan3DS)` for a subproblem `(mSub, muSub)` reusing the cleared parent
backing arrays whose base pointers are stored in `metaBuf[0..10]`. -/
wram_def extBuildSubDS (fSubW fSubI fU3W fU3I fInsFans : ℕ)
    (cH, uH, metaBuf, mSub, muSub, subU, subV, subPhi, fansArr, uSub) {
  n := mem[metaBuf]
  uArr := mem[metaBuf + 3]
  vArr := mem[metaBuf + 4]
  phiArr := mem[metaBuf + 5]
  D := mem[metaBuf + 6]
  recBase := mem[metaBuf + 7]
  freeIdBase := mem[metaBuf + 8]
  ownerBase := mem[metaBuf + 9]
  activeBase := mem[metaBuf + 10]
  r := fSubW(cH, n, mSub, muSub, uArr, vArr, phiArr, D)
  r := fSubI(cH, subU, subV, subPhi)
  r := fU3W(uH, recBase, freeIdBase, ownerBase, activeBase, mSub, muSub, D)
  r := fU3I(uH)
  r := fInsFans(cH, uH, fansArr, uSub)
  return 0
}

def extBuildSubDSSpec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      List ℕ × List ℕ × List ℕ × List (UFan3 ℕ ℕ) × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, uL, vL, phiL, fanList, mPar, muPar) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (metaBuf : ℕ) (subU : ℕ) (subV : ℕ) (subPhi : ℕ) (fansArr : ℕ),
      ⌜args = [cH, uH, metaBuf, cCfg.m, cCfg.μ, subU, subV, subPhi, fansArr, fanList.length] ∧
        CfgMatch cCfg uCfg ∧
        G.edges = Finset.range cCfg.m ∧
        G.IsPartialColoring cCfg.μ χ ∧
        uL.length = cCfg.m ∧ vL.length = cCfg.m ∧ phiL.length = cCfg.m ∧
        (∀ e < cCfg.m,
          uL.getD e 0 < cCfg.n ∧ vL.getD e 0 < cCfg.n ∧
          G.ends e = s(uL.getD e 0, vL.getD e 0) ∧
          phiL.getD e 0 = (χ e).getD 0) ∧
        fanList.Nodup ∧
        IsSeparable G cCfg.μ χ fanList.toFinset ∧
        SubColWordOk w cCfg ∧ UFan3WordOk w uCfg ∧
        16 * cCfg.m ≤ cCfg.dictK ∧
        subColReadyState cCfg.dictH cCfg.dictK ds ∧
        ufan3ReadyState uCfg.dictH uCfg.dictK ds ∧
        SubDictColorsFit cCfg.μ ds ∧
        SubDictKeysFit cCfg.n ds ∧
        fansArr + 8 * fanList.length ≤ 2 ^ w⌝ *
      Assn.list metaBuf (parentMetaHeader (subColCfgShrink cCfg mPar muPar) (ufan3CfgShrink uCfg mPar muPar)) *
      Assn.free cH 7 *
      Assn.free cCfg.uArr cCfg.m * Assn.free cCfg.vArr cCfg.m * Assn.free cCfg.phiArr cCfg.m *
      Assn.free uH 9 *
      Assn.free uCfg.recBase (9 * uCfg.m) * Assn.free uCfg.freeIdBase uCfg.m *
      Assn.free uCfg.edgeOwnerBase uCfg.m * Assn.free uCfg.activeFansBase (2 * uCfg.m + 2) *
      Assn.list subU uL * Assn.list subV vL * Assn.list subPhi phiL *
      Assn.list fansArr (flatFans fanList)
  post := fun (cCfg, uCfg, G, χ, uL, vL, phiL, fanList, mPar, muPar) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (metaBuf : ℕ) (subU : ℕ) (subV : ℕ) (subPhi : ℕ) (fansArr : ℕ)
      (idMap' : ℕ → Option (UFan3 ℕ ℕ)),
      ⌜args = [cH, uH, metaBuf, cCfg.m, cCfg.μ, subU, subV, subPhi, fansArr, fanList.length] ∧
        r = 0 ∧
        DictPreservesMeta ds ds' ∧
        (DictTag2Empty ds → DictTag2Empty ds')⌝ *
      Assn.list metaBuf (parentMetaHeader (subColCfgShrink cCfg mPar muPar) (ufan3CfgShrink uCfg mPar muPar)) *
      subColoringDS w cH cCfg G χ ds' *
      ufan3DS w uH uCfg G fanList.toFinset idMap' ds' *
      Assn.list subU uL * Assn.list subV vL * Assn.list subPhi phiL *
      Assn.list fansArr (flatFans fanList)

theorem extBuildSubDS_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fSubW fSubI fU3W fU3I fInsFans : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extBuildSubDS fSubW fSubI fU3W fU3I fInsFans))
    (isPriv : ℕ → Bool)
    (hSubW : OMeets (rdictOracle w dp isPriv) w p fSubW
      ((subColWriteHeaderSpec.withCost fun _ _ => 65).toOSpec DictState))
    (hSubI : OMeets (rdictOracle w dp isPriv) w p fSubI
      ((subColInitSpec w).withCost fun x _ => 130 * x.1.m + 65))
    (hU3W : OMeets (rdictOracle w dp isPriv) w p fU3W
      ((u3WriteHeaderSpec.withCost fun _ _ => 80).toOSpec DictState))
    (hU3I : OMeets (rdictOracle w dp isPriv) w p fU3I
      (((u3InitSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hInsFans : OMeets (rdictOracle w dp isPriv) w p fInsFans
      ((extInsertFansSpec w).withCost fun x _ => 1480 * x.2.2.2.2.length + 45)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extBuildSubDSSpec w).withCost fun x _ =>
        130 * x.1.m + 1480 * x.2.2.2.2.2.2.2.1.length + 460) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, uL, vL, phiL, fanList, mPar, muPar⟩ with
    hMatch hE hprop huLen hvLen hphiLen hends hnd hSep hcW huW hKm hsubR hu3R hfit hkfit hfans_w
  sep_words
  have hnE := hMatch.1; have hmE := hMatch.2.1; have hμE := hMatch.2.2.1
  have hDE := hMatch.2.2.2.1; have hKE := hMatch.2.2.2.2
  sep_step; dsimp [parentMetaHeader, subColCfgShrink] at hn; subst hn
  sep_step; dsimp [parentMetaHeader, subColCfgShrink] at huArr; subst huArr
  sep_step; dsimp [parentMetaHeader, subColCfgShrink] at hvArr; subst hvArr
  sep_step; dsimp [parentMetaHeader, subColCfgShrink] at hphiArr; subst hphiArr
  sep_step; dsimp [parentMetaHeader, subColCfgShrink] at hD; subst hD
  sep_step; dsimp [parentMetaHeader, ufan3CfgShrink] at hrecBase; subst hrecBase
  sep_step; dsimp [parentMetaHeader, ufan3CfgShrink] at hfreeIdBase; subst hfreeIdBase
  sep_step; dsimp [parentMetaHeader, ufan3CfgShrink] at hownerBase; subst hownerBase
  sep_step; dsimp [parentMetaHeader, ufan3CfgShrink] at hactiveBase; subst hactiveBase
  sep_step from cCfg
  sep_step from (cCfg, G, χ, uL, vL, phiL) with hpres0
  have hu3R1 : ufan3ReadyState uCfg.dictH uCfg.dictK ds_1 :=
    ⟨hpres0.eq_dictHandle.trans hu3R.1, hpres0.eq_dictCap.trans hu3R.2.1,
     fun k hk => (hpres0 k (by omega)).trans (hu3R.2.2 k hk)⟩
  have hfit1 : SubDictColorsFit uCfg.μ ds_1 := hμE ▸ hfit.of_preservesNonPhi hpres0
  have hkfit1 : SubDictKeysFit uCfg.n ds_1 := hnE ▸ hkfit.of_preservesNonPhi hpres0
  have hends_lt : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < uCfg.n := by
    intro e he x hx
    have hlt : e < cCfg.m := Finset.mem_range.mp (hE ▸ he)
    obtain ⟨hu, hv, hend, _⟩ := hends e hlt
    rw [hend, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl <;> omega
  sep_step from uCfg
  sep_apply (show Assn.free uCfg.recBase (9 * cCfg.m) = Assn.free uCfg.recBase (9 * uCfg.m) by rw [hmE])
  sep_apply (show Assn.free uCfg.freeIdBase cCfg.m = Assn.free uCfg.freeIdBase uCfg.m by rw [hmE])
  sep_apply (show Assn.free uCfg.edgeOwnerBase cCfg.m = Assn.free uCfg.edgeOwnerBase uCfg.m by rw [hmE])
  sep_apply (show Assn.free uCfg.activeFansBase (2 * cCfg.m + 2) = Assn.free uCfg.activeFansBase (2 * uCfg.m + 2) by rw [hmE])
  have hEu : G.edges = Finset.range uCfg.m := hmE.symm ▸ hE
  have hKu : 16 * uCfg.m ≤ uCfg.dictK := by omega
  sep_step from (uCfg, G, ds_1) with _
  sep_step from (cCfg, uCfg, G, χ, fanList) with hpres1
  sep_run
  · exact (DictPreservesMeta.of_preservesNonPhi hpres0).trans
      (DictPreservesMeta.of_preservesNonPsi hpres1)
  · intro h2; exact (h2.of_preservesNonPhi hpres0).of_preservesNonPsi hpres1

end VizingDet.Prog
