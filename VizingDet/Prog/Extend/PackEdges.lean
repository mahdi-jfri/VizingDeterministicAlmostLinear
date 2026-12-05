module

public import VizingDet.Prog.Extend.BuildSwap

/-!
# Packing Light-Subproblem Edges (`Extend-Coloring`)

After `extClassifyEdges`, `extComputeOffsets`, and `extBuildSwapB`, this file packs all edges of
light non-empty subproblems (`k ≠ kStar ∧ 0 < |Ũ_k|`) into `lightEdges[0 .. 4*m - 1]` (4 words
per edge: `[origE, u, v, encodedColor]`), assigns each light edge its local index
`edgeNewIdx[origE] = loc < m_k`, and preserves `edgeNewIdx` on all heavy-child edges (`kStar`).

Main definitions and theorems:
* `subEdgeList`, `lightEdgeBij`: the canonical `EdgeBij (subEdges G sp k) |E_k|` induced by
  scanning edges `0 .. m - 1` in order.
* `extPackLightEdges` and `extPackLightEdges_meetsPriv`: single-loop `O(m + 1)` procedure proving
  each light subproblem's slice in `lightEdges` matches `(renumGraph, renumColoring (subColoring sp k))`
  under `lightEdgeBij`.
-/

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

@[expose] public section

/-! ### Canonical edge bijection `lightEdgeBij` and interval disjointness -/

/-- Ordered list of edges `e < n` classified into subproblem `k` (`edgeSubL[e] = k + 1`). -/
def subEdgeList (edgeSubL : List ℕ) (k n : ℕ) : List ℕ :=
  (List.range n).filter (fun e => decide (edgeSubL.getD e 0 = k + 1))

@[simp] theorem subEdgeList_zero (edgeSubL : List ℕ) (k : ℕ) : subEdgeList edgeSubL k 0 = [] := rfl

theorem subEdgeList_succ (edgeSubL : List ℕ) (k n : ℕ) :
    subEdgeList edgeSubL k (n + 1) =
      if edgeSubL.getD n 0 = k + 1 then subEdgeList edgeSubL k n ++ [n]
      else subEdgeList edgeSubL k n := by
  unfold subEdgeList
  rw [List.range_succ, List.filter_append]
  simp only [List.filter_cons, List.filter_nil]
  by_cases h : edgeSubL.getD n 0 = k + 1
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]

theorem subEdgeList_nodup (edgeSubL : List ℕ) (k n : ℕ) : (subEdgeList edgeSubL k n).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem mem_subEdgeList {edgeSubL : List ℕ} {k n e : ℕ} :
    e ∈ subEdgeList edgeSubL k n ↔ e < n ∧ edgeSubL.getD e 0 = k + 1 := by
  simp [subEdgeList]

theorem subEdgeList_prefix (edgeSubL : List ℕ) (k : ℕ) {a b : ℕ} (hab : a ≤ b) :
    subEdgeList edgeSubL k a <+: subEdgeList edgeSubL k b := by
  have hsplit : List.range b = List.range a ++ (List.range (b - a)).map (a + ·) := by
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
    rw [List.getElem_range]
    by_cases h1 : i < a
    · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_range, List.getElem_map, List.getElem_range]; omega
  unfold subEdgeList
  rw [hsplit, List.filter_append]
  exact List.prefix_append _ _

theorem subEdgeList_length_mono (edgeSubL : List ℕ) (k : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (subEdgeList edgeSubL k a).length ≤ (subEdgeList edgeSubL k b).length :=
  (subEdgeList_prefix edgeSubL k hab).length_le

theorem subEdgeList_toFinset {x : ExtClassifyInput} {edgeSubL : List ℕ}
    (hE : x.G.edges = Finset.range x.m)
    (hsp : SparsifyPost x.G x.μ x.χ x.U x.η x.sp x.K₁)
    (hiff : ∀ e < x.m, ∀ k : Fin x.η, edgeSubL.getD e 0 = k.val + 1 ↔ e ∈ subEdges x.G x.sp k)
    (k : Fin x.η) :
    (subEdgeList edgeSubL k.val x.m).toFinset = subEdges x.G x.sp k := by
  ext e
  simp only [List.mem_toFinset, mem_subEdgeList]
  constructor
  · rintro ⟨he, heq⟩; exact (hiff e he k).mp heq
  · intro he
    have hlt : e < x.m := Finset.mem_range.mp (hE ▸ subEdges_subset_edges hsp.2.2.1 k he)
    exact ⟨hlt, (hiff e hlt k).mpr he⟩

theorem subEdgeList_length_eq_card {x : ExtClassifyInput} {edgeSubL : List ℕ}
    (hE : x.G.edges = Finset.range x.m)
    (hsp : SparsifyPost x.G x.μ x.χ x.U x.η x.sp x.K₁)
    (hiff : ∀ e < x.m, ∀ k : Fin x.η, edgeSubL.getD e 0 = k.val + 1 ↔ e ∈ subEdges x.G x.sp k)
    (k : Fin x.η) :
    (subEdgeList edgeSubL k.val x.m).length = (subEdges x.G x.sp k).card := by
  rw [← List.toFinset_card_of_nodup (subEdgeList_nodup edgeSubL k.val x.m),
    subEdgeList_toFinset hE hsp hiff k]

theorem subEdgeList_getElem_of_eq {edgeSubL : List ℕ} {k e m : ℕ}
    (he : e < m) (heq : edgeSubL.getD e 0 = k + 1) :
    let loc := (subEdgeList edgeSubL k e).length
    have hlt : loc < (subEdgeList edgeSubL k m).length := by
      have h1 : loc + 1 = (subEdgeList edgeSubL k (e + 1)).length := by
        rw [subEdgeList_succ]; simp only [heq, ↓reduceIte, List.length_append, List.length_singleton]
        rfl
      have h2 := subEdgeList_length_mono edgeSubL k (show e + 1 ≤ m by omega)
      omega
    (subEdgeList edgeSubL k m)[loc]'hlt = e := by
  intro loc hlt
  have hpre := subEdgeList_prefix edgeSubL k (show e + 1 ≤ m by omega)
  have hlt1 : loc < (subEdgeList edgeSubL k (e + 1)).length := by
    rw [subEdgeList_succ]; simp only [heq, ↓reduceIte, List.length_append, List.length_singleton]
    omega
  rw [← hpre.getElem hlt1]
  simp only [subEdgeList_succ, heq, ↓reduceIte]
  rw [List.getElem_append_right (le_refl _)]
  simp

theorem subEdgeList_idxOf_eq_length {edgeSubL : List ℕ} {k e m : ℕ}
    (he : e < m) (heq : edgeSubL.getD e 0 = k + 1) :
    (subEdgeList edgeSubL k m).idxOf e = (subEdgeList edgeSubL k e).length := by
  have hget := subEdgeList_getElem_of_eq he heq
  dsimp only at hget
  have hlt : (subEdgeList edgeSubL k e).length < (subEdgeList edgeSubL k m).length := by
    have h1 : (subEdgeList edgeSubL k e).length + 1 = (subEdgeList edgeSubL k (e + 1)).length := by
      rw [subEdgeList_succ]; simp only [heq, ↓reduceIte, List.length_append, List.length_singleton]
    have h2 := subEdgeList_length_mono edgeSubL k (show e + 1 ≤ m by omega)
    omega
  conv_lhs => rw [← hget]
  exact List.Nodup.idxOf_getElem (subEdgeList_nodup edgeSubL k m) _ hlt

/-- Canonical edge bijection for subproblem `k` induced by `subEdgeList edgeSubL k.val x.m`. -/
def lightEdgeBij {x : ExtClassifyInput} {edgeSubL : List ℕ}
    (hE : x.G.edges = Finset.range x.m)
    (hsp : SparsifyPost x.G x.μ x.χ x.U x.η x.sp x.K₁)
    (hiff : ∀ e < x.m, ∀ k : Fin x.η, edgeSubL.getD e 0 = k.val + 1 ↔ e ∈ subEdges x.G x.sp k)
    (k : Fin x.η) : EdgeBij (subEdges x.G x.sp k) (subEdges x.G x.sp k).card where
  toOrig := fun loc => (subEdgeList edgeSubL k.val x.m).getD loc 0
  toLocal := fun orig => (subEdgeList edgeSubL k.val x.m).idxOf orig
  toOrig_mem := by
    intro loc hloc
    have hlen := subEdgeList_length_eq_card hE hsp hiff k
    rw [List.getD_eq_getElem _ _ (by omega)]
    have hmem := List.getElem_mem (l := subEdgeList edgeSubL k.val x.m) (n := loc) (by omega)
    rw [← subEdgeList_toFinset hE hsp hiff k]
    exact List.mem_toFinset.mpr hmem
  toLocal_lt := by
    intro orig horig
    have hlen := subEdgeList_length_eq_card hE hsp hiff k
    have hmem : orig ∈ subEdgeList edgeSubL k.val x.m :=
      List.mem_toFinset.mp ((subEdgeList_toFinset hE hsp hiff k).symm ▸ horig)
    rw [← hlen]; exact List.idxOf_lt_length_of_mem hmem
  toLocal_toOrig := by
    intro loc hloc
    have hlen := subEdgeList_length_eq_card hE hsp hiff k
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.Nodup.idxOf_getElem (subEdgeList_nodup edgeSubL k.val x.m) loc (by omega)
  toOrig_toLocal := by
    intro orig horig
    have hmem : orig ∈ subEdgeList edgeSubL k.val x.m :=
      List.mem_toFinset.mp ((subEdgeList_toFinset hE hsp hiff k).symm ▸ horig)
    have hlt := List.idxOf_lt_length_of_mem hmem
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]

theorem lightEdgeSumPrefix_mono_add (fanCntL edgeCntL : List ℕ) (kStar : ℕ)
    {k1 k2 : ℕ} (h12 : k1 < k2) (hlight1 : k1 ≠ kStar ∧ 0 < fanCntL.getD k1 0) :
    lightEdgeSumPrefix fanCntL edgeCntL kStar k1 + edgeCntL.getD k1 0 ≤
      lightEdgeSumPrefix fanCntL edgeCntL kStar k2 := by
  induction k2 with
  | zero => omega
  | succ k2 ih =>
    by_cases heq : k1 = k2
    · subst heq
      rw [lightEdgeSumPrefix_succ]; simp only [eq_true hlight1, ↓reduceIte]; exact le_refl _
    · have h1 := ih (by omega)
      rw [lightEdgeSumPrefix_succ]
      split_ifs <;> omega

theorem lightEdgeSumPrefix_disjoint {fanCntL edgeCntL : List ℕ} {kStar k1 k2 loc1 loc2 : ℕ}
    (hne : k1 ≠ k2)
    (hlight1 : k1 ≠ kStar ∧ 0 < fanCntL.getD k1 0)
    (hlight2 : k2 ≠ kStar ∧ 0 < fanCntL.getD k2 0)
    (hl1 : loc1 < edgeCntL.getD k1 0) (hl2 : loc2 < edgeCntL.getD k2 0) :
    lightEdgeSumPrefix fanCntL edgeCntL kStar k1 + loc1 ≠
      lightEdgeSumPrefix fanCntL edgeCntL kStar k2 + loc2 := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := lightEdgeSumPrefix_mono_add fanCntL edgeCntL kStar hlt hlight1; omega
  · have := lightEdgeSumPrefix_mono_add fanCntL edgeCntL kStar hgt hlight2; omega

theorem subColoring_getD_of_mem_subEdges {x : ExtClassifyInput}
    (hη : 10 ≤ x.η) (hμ : 10 * x.η < x.μ)
    (hcs : x.sp.colorSets = fun k : Fin x.η => colorPairBlock x.μ x.η (k.val + 1))
    (hsp : SparsifyPost x.G x.μ x.χ x.U x.η x.sp x.K₁)
    {k : Fin x.η} {e : ℕ} (he : e ∈ subEdges x.G x.sp k) :
    let twoR := 2 * blockSize x.μ x.η
    (0 < (x.sp.coloring e).getD 0 →
      k.val * twoR < (x.sp.coloring e).getD 0 ∧
      (x.sp.coloring e).getD 0 - k.val * twoR = (subColoring x.sp k e).getD 0) ∧
    ((x.sp.coloring e).getD 0 = 0 → (subColoring x.sp k e).getD 0 = 0) := by
  intro twoR
  have hr : 0 < blockSize x.μ x.η := blockSize_pos (by omega) (by omega)
  constructor
  · intro hpos
    rcases Option.eq_none_or_eq_some (x.sp.coloring e) with h0 | ⟨c, hc⟩
    · rw [h0] at hpos; simp at hpos
    · rw [hc] at hpos ⊢; dsimp only [Option.getD_some] at hpos ⊢
      have hcmem : c ∈ x.sp.colorSets k :=
        color_mem_colorSets_of_mem_subEdges hsp.2.2.1 he hc
      have hblk : c ∈ colorPairBlock x.μ x.η (k.val + 1) := by rwa [hcs] at hcmem
      have hb := (mem_colorPairBlock_iff (by omega)).mp hblk
      simp only [Nat.add_sub_cancel] at hb
      refine ⟨by dsimp only [twoR]; omega, ?_⟩
      have hsub_eq : subColoring x.sp k e = some (encodeColor (x.sp.colorSets k) c) := by
        simp [subColoring, hc]
      rw [hsub_eq, Option.getD_some, hcs]
      exact (encodeColor_colorPairBlock hblk).symm
  · intro h0
    rcases Option.eq_none_or_eq_some (x.sp.coloring e) with hnone | ⟨c, hc⟩
    · simp [subColoring, hnone]
    · rw [hc] at h0; dsimp only [Option.getD_some] at h0
      have hcmem := color_mem_colorSets_of_mem_subEdges hsp.2.2.1 he hc
      rw [hcs] at hcmem
      have hb := (mem_colorPairBlock_iff (by omega)).mp hcmem
      omega

/-! ### `extPackLightEdges`: pack light-subproblem edges and assign local indices -/

/-- Pack all edges of light non-empty subproblems (`k ≠ kStar ∧ 0 < fanCnt[k]`) into `lightEdges`
(4 words per edge: `[origE, u, v, encodedColor]`), set `edgeNewIdx[e] := loc`, and leave
`edgeNewIdx[e]` untouched for `kStar`, in `O(m + 1)` steps. -/
wram_def extPackLightEdges (m, kStar, twoR, parentU, parentV, parentPhi,
    edgeSub, fanCnt, edgeOff, localCnt, edgeNewIdx, lightEdges) {
  for e in 0 .. m {
    tag := mem[edgeSub + e]
    if 0 < tag {
      k := tag - 1
      if k == kStar {
        skip
      } else {
        fc := mem[fanCnt + k]
        if 0 < fc {
          loc := mem[localCnt + k]
          mem[localCnt + k] := loc + 1
          mem[edgeNewIdx + e] := loc
          pos := 4 * (mem[edgeOff + k] + loc)
          mem[lightEdges + pos] := e
          mem[lightEdges + pos + 1] := mem[parentU + e]
          mem[lightEdges + pos + 2] := mem[parentV + e]
          c := mem[parentPhi + e]
          if 0 < c {
            c := c - k * twoR
          }
          mem[lightEdges + pos + 3] := c
        }
      }
    }
  }
  return 0
}

/-- Input bundle for `extPackLightEdges`. -/
structure ExtPackEdgesInput where
  x : ExtClassifyInput
  uL : List ℕ
  vL : List ℕ
  edgeSubL : List ℕ
  fanCntL : List ℕ
  edgeCntL : List ℕ
  edgeOffL : List ℕ
  edgeNewIdxIn : List ℕ
  kStar : ℕ

/-- Postcondition predicate of `extPackLightEdges`: `edgeNewIdx` preserves `kStar` and matches
`lightEdgeBij.toLocal` on every light non-empty subproblem, and `lightEdges` holds the exact
renumbered 4-tuples `[orig, u, v, encodedColor]` for every light non-empty subproblem. -/
def ExtPackLightEdgesPost (p : ExtPackEdgesInput)
    (localCntOut edgeNewIdxOut lightEdgesOut : List ℕ) : Prop :=
  localCntOut.length = p.x.η ∧
  edgeNewIdxOut.length = p.x.m ∧
  lightEdgesOut.length = 4 * p.x.m ∧
  (∀ e < p.x.m, p.edgeSubL.getD e 0 = p.kStar + 1 →
    edgeNewIdxOut.getD e 0 = p.edgeNewIdxIn.getD e 0) ∧
  (∀ k : Fin p.x.η, k.val ≠ p.kStar → 0 < p.fanCntL.getD k.val 0 →
    ∀ e < p.x.m, p.edgeSubL.getD e 0 = k.val + 1 →
      edgeNewIdxOut.getD e 0 = (subEdgeList p.edgeSubL k.val e).length) ∧
  (∀ k : Fin p.x.η, k.val ≠ p.kStar → 0 < p.fanCntL.getD k.val 0 →
    ∀ loc < (subEdgeList p.edgeSubL k.val p.x.m).length,
      let orig := (subEdgeList p.edgeSubL k.val p.x.m).getD loc 0
      let pos := 4 * (p.edgeOffL.getD k.val 0 + loc)
      lightEdgesOut.getD pos 0 = orig ∧
      lightEdgesOut.getD (pos + 1) 0 = p.uL.getD orig 0 ∧
      lightEdgesOut.getD (pos + 2) 0 = p.vL.getD orig 0 ∧
      lightEdgesOut.getD (pos + 3) 0 = (subColoring p.x.sp k orig).getD 0)

/-- Specification of `extPackLightEdges`. -/
def extPackLightEdgesSpec (w : ℕ) : Spec ExtPackEdgesInput where
  pre := fun p args =>
    let twoR := 2 * blockSize p.x.μ p.x.η
    ⨆ (parentU : ℕ) (parentV : ℕ) (parentPhi : ℕ) (edgeSub : ℕ)
      (fanCnt : ℕ) (edgeOff : ℕ) (localCnt : ℕ) (edgeNewIdx : ℕ) (lightEdges : ℕ),
      ⌜args = [p.x.m, p.kStar, twoR, parentU, parentV, parentPhi,
          edgeSub, fanCnt, edgeOff, localCnt, edgeNewIdx, lightEdges] ∧
        p.x.G.edges = Finset.range p.x.m ∧
        10 ≤ p.x.η ∧ 10 * p.x.η < p.x.μ ∧
        p.x.sp.colorSets = (fun k : Fin p.x.η => colorPairBlock p.x.μ p.x.η (k.val + 1)) ∧
        SparsifyPost p.x.G p.x.μ p.x.χ p.x.U p.x.η p.x.sp p.x.K₁ ∧
        p.uL.length = p.x.m ∧ p.vL.length = p.x.m ∧ p.x.phiL.length = p.x.m ∧
        (∀ e < p.x.m, p.x.phiL.getD e 0 = (p.x.sp.coloring e).getD 0) ∧
        p.edgeSubL.length = p.x.m ∧ p.fanCntL.length = p.x.η ∧
        p.edgeCntL.length = p.x.η ∧ p.edgeOffL.length = p.x.η ∧
        p.edgeNewIdxIn.length = p.x.m ∧
        p.kStar < p.x.η ∧
        (∀ e < p.x.m, ∀ k : Fin p.x.η,
          p.edgeSubL.getD e 0 = k.val + 1 ↔ e ∈ subEdges p.x.G p.x.sp k) ∧
        (∀ e < p.x.m, p.edgeSubL.getD e 0 ≤ p.x.η) ∧
        (∀ k : Fin p.x.η, p.edgeCntL.getD k.val 0 = (subEdges p.x.G p.x.sp k).card) ∧
        p.edgeCntL.sum ≤ p.x.m ∧
        (∀ k < p.x.η, p.edgeOffL.getD k 0 =
          if k ≠ p.kStar ∧ 0 < p.fanCntL.getD k 0
          then lightEdgeSumPrefix p.fanCntL p.edgeCntL p.kStar k else 0) ∧
        4 * p.x.m + 4 < 2 ^ w ∧ p.x.μ + 1 < 2 ^ w ∧ p.x.η + 2 < 2 ^ w ∧
        parentU + p.x.m ≤ 2 ^ w ∧ parentV + p.x.m ≤ 2 ^ w ∧ parentPhi + p.x.m ≤ 2 ^ w ∧
        edgeSub + p.x.m ≤ 2 ^ w ∧ fanCnt + p.x.η ≤ 2 ^ w ∧
        edgeOff + p.x.η ≤ 2 ^ w ∧ localCnt + p.x.η ≤ 2 ^ w ∧
        edgeNewIdx + p.x.m ≤ 2 ^ w ∧ lightEdges + 4 * p.x.m ≤ 2 ^ w⌝ *
      Assn.list parentU p.uL *
      Assn.list parentV p.vL *
      Assn.list parentPhi p.x.phiL *
      Assn.list edgeSub p.edgeSubL *
      Assn.list fanCnt p.fanCntL *
      Assn.list edgeOff p.edgeOffL *
      Assn.free localCnt p.x.η *
      Assn.list edgeNewIdx p.edgeNewIdxIn *
      Assn.free lightEdges (4 * p.x.m)
  post := fun p args r =>
    let twoR := 2 * blockSize p.x.μ p.x.η
    ⨆ (parentU : ℕ) (parentV : ℕ) (parentPhi : ℕ) (edgeSub : ℕ)
      (fanCnt : ℕ) (edgeOff : ℕ) (localCnt : ℕ) (edgeNewIdx : ℕ) (lightEdges : ℕ)
      (localCntOut : List ℕ) (edgeNewIdxOut : List ℕ) (lightEdgesOut : List ℕ),
      ⌜args = [p.x.m, p.kStar, twoR, parentU, parentV, parentPhi,
          edgeSub, fanCnt, edgeOff, localCnt, edgeNewIdx, lightEdges] ∧ r = 0 ∧
        ExtPackLightEdgesPost p localCntOut edgeNewIdxOut lightEdgesOut⌝ *
      Assn.list parentU p.uL *
      Assn.list parentV p.vL *
      Assn.list parentPhi p.x.phiL *
      Assn.list edgeSub p.edgeSubL *
      Assn.list fanCnt p.fanCntL *
      Assn.list edgeOff p.edgeOffL *
      Assn.list localCnt localCntOut *
      Assn.list edgeNewIdx edgeNewIdxOut *
      Assn.list lightEdges lightEdgesOut

private abbrev packLightEdgesStep (q : ExtPackEdgesInput)
    (twoR parentU parentV parentPhi edgeSub fanCnt edgeOff localCnt edgeNewIdx lightEdges : ℕ)
    (e : ℕ) (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) : WordRAM.OSInv Unit :=
  let (tagv, kv, fcv, locv, posv, cv, locCntL, eNewL, lEdgesL) := st
  ⟨[q.x.m, q.kStar, twoR, parentU, parentV, parentPhi,
    edgeSub, fanCnt, edgeOff, localCnt, edgeNewIdx, lightEdges,
    e, tagv, kv, fcv, locv, posv, cv],
   (),
   e ≤ q.x.m ∧ locCntL.length = q.x.η ∧ eNewL.length = q.x.m ∧ lEdgesL.length = 4 * q.x.m ∧
   (∀ j < q.x.m, q.edgeSubL.getD j 0 = q.kStar + 1 → eNewL.getD j 0 = q.edgeNewIdxIn.getD j 0) ∧
   (∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
     locCntL.getD k.val 0 = (subEdgeList q.edgeSubL k.val e).length) ∧
   (∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
     ∀ j < e, q.edgeSubL.getD j 0 = k.val + 1 →
       eNewL.getD j 0 = (subEdgeList q.edgeSubL k.val j).length) ∧
   (∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
     ∀ loc < (subEdgeList q.edgeSubL k.val e).length,
       let orig := (subEdgeList q.edgeSubL k.val q.x.m).getD loc 0
       let pos := 4 * (q.edgeOffL.getD k.val 0 + loc)
       lEdgesL.getD pos 0 = orig ∧
       lEdgesL.getD (pos + 1) 0 = q.uL.getD orig 0 ∧
       lEdgesL.getD (pos + 2) 0 = q.vL.getD orig 0 ∧
       lEdgesL.getD (pos + 3) 0 = (subColoring q.x.sp k orig).getD 0),
   145 * (q.x.m - e) + 20,
   [Assn.list parentU q.uL, Assn.list parentV q.vL, Assn.list parentPhi q.x.phiL,
    Assn.list edgeSub q.edgeSubL, Assn.list fanCnt q.fanCntL, Assn.list edgeOff q.edgeOffL,
    Assn.list localCnt locCntL, Assn.list edgeNewIdx eNewL, Assn.list lightEdges lEdgesL]⟩

/-- Helper for the final store `mem[lightEdges + pos + 3] := c` inside the active branch of
`extPackLightEdges`, factored out so both branches of `if 0 < c` share one postcondition proof. -/
private theorem packLightEdges_store_col {w : ℕ} {prog : Program} {isPriv : ℕ → Bool}
    {q : ExtPackEdgesInput}
    {parentU parentV parentPhi edgeSub fanCnt edgeOff localCnt edgeNewIdx lightEdges : ℕ}
    {e tagv fcv : ℕ} {k0 : Fin q.x.η} {locCnt1 eNew1 lEdges3 : List ℕ} {z : ℤ}
    {Qret : ℕ → Regs → Unit → Assn}
    (he : e < q.x.m)
    (heTag : q.edgeSubL.getD e 0 = k0.val + 1)
    (hk0_ne : k0.val ≠ q.kStar) (hk0_fc : 0 < q.fanCntL.getD k0.val 0)
    (hE : q.x.G.edges = Finset.range q.x.m)
    (hsp : SparsifyPost q.x.G q.x.μ q.x.χ q.x.U q.x.η q.x.sp q.x.K₁)
    (hiff : ∀ j < q.x.m, ∀ k : Fin q.x.η, q.edgeSubL.getD j 0 = k.val + 1 ↔ j ∈ subEdges q.x.G q.x.sp k)
    (heCntEq : ∀ k : Fin q.x.η, q.edgeCntL.getD k.val 0 = (subEdges q.x.G q.x.sp k).card)
    (heOffEq : ∀ k < q.x.η, q.edgeOffL.getD k 0 =
      if k ≠ q.kStar ∧ 0 < q.fanCntL.getD k 0
      then lightEdgeSumPrefix q.fanCntL q.edgeCntL q.kStar k else 0)
    (hlocLen : locCnt1.length = q.x.η) (heNewLen : eNew1.length = q.x.m)
    (hlELen : lEdges3.length = 4 * q.x.m)
    (hpos_lt : 4 * (q.edgeOffL.getD k0.val 0 + (subEdgeList q.edgeSubL k0.val e).length) + 3 < 4 * q.x.m)
    (hlEAddr : lightEdges + 4 * q.x.m ≤ 2 ^ w)
    (hinvStar : ∀ j < q.x.m, q.edgeSubL.getD j 0 = q.kStar + 1 → eNew1.getD j 0 = q.edgeNewIdxIn.getD j 0)
    (hinvLoc : ∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
      locCnt1.getD k.val 0 = (subEdgeList q.edgeSubL k.val (e + 1)).length)
    (hinvNew : ∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
      ∀ j < e + 1, q.edgeSubL.getD j 0 = k.val + 1 →
        eNew1.getD j 0 = (subEdgeList q.edgeSubL k.val j).length)
    (hinvOld : ∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
      ∀ loc < (subEdgeList q.edgeSubL k.val e).length,
        let orig := (subEdgeList q.edgeSubL k.val q.x.m).getD loc 0
        let pos := 4 * (q.edgeOffL.getD k.val 0 + loc)
        lEdges3.getD pos 0 = orig ∧
        lEdges3.getD (pos + 1) 0 = q.uL.getD orig 0 ∧
        lEdges3.getD (pos + 2) 0 = q.vL.getD orig 0 ∧
        lEdges3.getD (pos + 3) 0 = (subColoring q.x.sp k orig).getD 0)
    (hcur0 : lEdges3.getD (4 * (q.edgeOffL.getD k0.val 0 + (subEdgeList q.edgeSubL k0.val e).length)) 0 = e)
    (hcur1 : lEdges3.getD (4 * (q.edgeOffL.getD k0.val 0 + (subEdgeList q.edgeSubL k0.val e).length) + 1) 0 = q.uL.getD e 0)
    (hcur2 : lEdges3.getD (4 * (q.edgeOffL.getD k0.val 0 + (subEdgeList q.edgeSubL k0.val e).length) + 2) 0 = q.vL.getD e 0)
    (hz : (20 : ℤ) + 145 * ((q.x.m : ℤ) - ((e : ℤ) + 1)) + 20 ≤ z) :
    let twoR := 2 * blockSize q.x.μ q.x.η
    let loc0 := (subEdgeList q.edgeSubL k0.val e).length
    let pos0 := 4 * (q.edgeOffL.getD k0.val 0 + loc0)
    let cEnc := (subColoring q.x.sp k0 e).getD 0
    WordRAM.OSE (Oracle.priv isPriv) w prog
      ["m", "kStar", "twoR", "parentU", "parentV", "parentPhi",
       "edgeSub", "fanCnt", "edgeOff", "localCnt", "edgeNewIdx", "lightEdges",
       "e", "tag", "k", "fc", "loc", "pos", "c"]
      [q.x.m, q.kStar, twoR, parentU, parentV, parentPhi,
       edgeSub, fanCnt, edgeOff, localCnt, edgeNewIdx, lightEdges,
       e, tagv, k0.val, fcv, loc0, pos0, cEnc] () z
      [Assn.list parentU q.uL, Assn.list parentV q.vL, Assn.list parentPhi q.x.phiL,
       Assn.list edgeSub q.edgeSubL, Assn.list fanCnt q.fanCntL, Assn.list edgeOff q.edgeOffL,
       Assn.list localCnt locCnt1, Assn.list edgeNewIdx eNew1, Assn.list lightEdges lEdges3]
      (Stmt.store (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 11) (Expr.reg 17)) (Expr.const 3))
        (Expr.reg 18))
      (WordRAM.outcomePostO
        (fun ρ ds' => ⨆ s',
          ((packLightEdgesStep q twoR parentU parentV parentPhi
              edgeSub fanCnt edgeOff localCnt edgeNewIdx lightEdges (e + 1) s').setReg 12 e).assn ρ ds')
        Qret) := by
  intro twoR loc0 pos0 cEnc
  sep_step
  intro k hk_ne hk_fc loc hloc
  by_cases hkk : k = k0
  · subst k
    have hlen_succ : (subEdgeList q.edgeSubL k0.val (e + 1)).length = loc0 + 1 := by
      rw [subEdgeList_succ]; simp only [heTag, ↓reduceIte, List.length_append, List.length_singleton]
      rfl
    by_cases hloc_eq : loc = loc0
    · subst hloc_eq
      have horig : (subEdgeList q.edgeSubL k0.val q.x.m).getD loc0 0 = e := by
        have hget := subEdgeList_getElem_of_eq he heTag
        dsimp only at hget
        have hlt_m : loc0 < (subEdgeList q.edgeSubL k0.val q.x.m).length := by
          have := subEdgeList_length_mono q.edgeSubL k0.val (show e + 1 ≤ q.x.m by omega)
          omega
        rw [List.getD_eq_getElem _ _ hlt_m]
        exact hget
      rw [horig]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [getD_set_ne (by omega)]; exact hcur0
      · rw [getD_set_ne (by omega)]; exact hcur1
      · rw [getD_set_ne (by omega)]; exact hcur2
      · rw [getD_set_eq (by wr_omega)]
    · have hloc_lt : loc < loc0 := by omega
      have hne0 : pos0 + 3 ≠ 4 * (q.edgeOffL.getD k0.val 0 + loc) := by omega
      have hne1 : pos0 + 3 ≠ 4 * (q.edgeOffL.getD k0.val 0 + loc) + 1 := by omega
      have hne2 : pos0 + 3 ≠ 4 * (q.edgeOffL.getD k0.val 0 + loc) + 2 := by omega
      have hne3 : pos0 + 3 ≠ 4 * (q.edgeOffL.getD k0.val 0 + loc) + 3 := by omega
      have hold := hinvOld k0 hk_ne hk_fc loc hloc_lt
      dsimp only at hold ⊢
      rw [getD_set_ne hne0, getD_set_ne hne1, getD_set_ne hne2, getD_set_ne hne3]
      exact hold
  · have hne_tag : q.edgeSubL.getD e 0 ≠ k.val + 1 := by
      intro heq; apply hkk; exact Fin.ext (by omega)
    have hlen_same : (subEdgeList q.edgeSubL k.val (e + 1)).length =
        (subEdgeList q.edgeSubL k.val e).length := by
      rw [subEdgeList_succ]; simp only [hne_tag, ↓reduceIte]
    have hloc_lt : loc < (subEdgeList q.edgeSubL k.val e).length := by omega
    have hloc_lt_cnt : loc < q.edgeCntL.getD k.val 0 := by
      rw [heCntEq k, ← subEdgeList_length_eq_card hE hsp hiff k]
      exact lt_of_lt_of_le hloc_lt (subEdgeList_length_mono q.edgeSubL k.val (by omega))
    have hloc0_lt_cnt : loc0 < q.edgeCntL.getD k0.val 0 := by
      rw [heCntEq k0, ← subEdgeList_length_eq_card hE hsp hiff k0]
      have h1 : loc0 + 1 = (subEdgeList q.edgeSubL k0.val (e + 1)).length := by
        rw [subEdgeList_succ]; simp only [heTag, ↓reduceIte, List.length_append, List.length_singleton]
        rfl
      have h2 := subEdgeList_length_mono q.edgeSubL k0.val (show e + 1 ≤ q.x.m by omega)
      omega
    have hk0_light : k0.val ≠ q.kStar ∧ 0 < q.fanCntL.getD k0.val 0 := ⟨hk0_ne, hk0_fc⟩
    have hk_light : k.val ≠ q.kStar ∧ 0 < q.fanCntL.getD k.val 0 := ⟨hk_ne, hk_fc⟩
    have hoff_k0 : q.edgeOffL.getD k0.val 0 = lightEdgeSumPrefix q.fanCntL q.edgeCntL q.kStar k0.val := by
      rw [heOffEq k0.val k0.isLt]; simp only [eq_true hk0_light, ↓reduceIte]
    have hoff_k : q.edgeOffL.getD k.val 0 = lightEdgeSumPrefix q.fanCntL q.edgeCntL q.kStar k.val := by
      rw [heOffEq k.val k.isLt]; simp only [eq_true hk_light, ↓reduceIte]
    have hdisj := lightEdgeSumPrefix_disjoint
      (fun h => hkk (Fin.ext h.symm)) ⟨hk0_ne, hk0_fc⟩ ⟨hk_ne, hk_fc⟩ hloc0_lt_cnt hloc_lt_cnt
    have hne0 : pos0 + 3 ≠ 4 * (q.edgeOffL.getD k.val 0 + loc) := by
      dsimp only [pos0]; rw [hoff_k0, hoff_k]; omega
    have hne1 : pos0 + 3 ≠ 4 * (q.edgeOffL.getD k.val 0 + loc) + 1 := by
      dsimp only [pos0]; rw [hoff_k0, hoff_k]; omega
    have hne2 : pos0 + 3 ≠ 4 * (q.edgeOffL.getD k.val 0 + loc) + 2 := by
      dsimp only [pos0]; rw [hoff_k0, hoff_k]; omega
    have hne3 : pos0 + 3 ≠ 4 * (q.edgeOffL.getD k.val 0 + loc) + 3 := by
      dsimp only [pos0]; rw [hoff_k0, hoff_k]; omega
    have hold := hinvOld k hk_ne hk_fc loc hloc_lt
    dsimp only at hold ⊢
    rw [getD_set_ne hne0, getD_set_ne hne1, getD_set_ne hne2, getD_set_ne hne3]
    exact hold

/-- Helper proving preservation of `packLightEdgesStep` when edge `e` is NOT in any light
non-empty subproblem (no memory writes occur). -/
private theorem packLightEdges_skip_step {q : ExtPackEdgesInput} {e : ℕ}
    (hskip : ∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
      q.edgeSubL.getD e 0 ≠ k.val + 1)
    {locCntL eNewL lEdgesL : List ℕ}
    (hinvLoc : ∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
      locCntL.getD k.val 0 = (subEdgeList q.edgeSubL k.val e).length)
    (hinvNew : ∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
      ∀ j < e, q.edgeSubL.getD j 0 = k.val + 1 →
        eNewL.getD j 0 = (subEdgeList q.edgeSubL k.val j).length)
    (hinvOld : ∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
      ∀ loc < (subEdgeList q.edgeSubL k.val e).length,
        let orig := (subEdgeList q.edgeSubL k.val q.x.m).getD loc 0
        let pos := 4 * (q.edgeOffL.getD k.val 0 + loc)
        lEdgesL.getD pos 0 = orig ∧
        lEdgesL.getD (pos + 1) 0 = q.uL.getD orig 0 ∧
        lEdgesL.getD (pos + 2) 0 = q.vL.getD orig 0 ∧
        lEdgesL.getD (pos + 3) 0 = (subColoring q.x.sp k orig).getD 0) :
    (∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
      locCntL.getD k.val 0 = (subEdgeList q.edgeSubL k.val (e + 1)).length) ∧
    (∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
      ∀ j < e + 1, q.edgeSubL.getD j 0 = k.val + 1 →
        eNewL.getD j 0 = (subEdgeList q.edgeSubL k.val j).length) ∧
    (∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
      ∀ loc < (subEdgeList q.edgeSubL k.val (e + 1)).length,
        let orig := (subEdgeList q.edgeSubL k.val q.x.m).getD loc 0
        let pos := 4 * (q.edgeOffL.getD k.val 0 + loc)
        lEdgesL.getD pos 0 = orig ∧
        lEdgesL.getD (pos + 1) 0 = q.uL.getD orig 0 ∧
        lEdgesL.getD (pos + 2) 0 = q.vL.getD orig 0 ∧
        lEdgesL.getD (pos + 3) 0 = (subColoring q.x.sp k orig).getD 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hne hfc
    rw [subEdgeList_succ]; simp only [hskip k hne hfc, ↓reduceIte]
    exact hinvLoc k hne hfc
  · intro k hne hfc j hj hjeq
    by_cases hje : j = e
    · subst hje; exfalso; exact hskip k hne hfc hjeq
    · exact hinvNew k hne hfc j (by omega) hjeq
  · intro k hne hfc loc hloc
    rw [subEdgeList_succ] at hloc; simp only [hskip k hne hfc, ↓reduceIte] at hloc
    exact hinvOld k hne hfc loc hloc

theorem extPackLightEdges_meetsPriv {w : ℕ} {prog : Program} {f : ℕ} (hw : 15 < 2 ^ w)
    (hp : prog.procs[f]? = some extPackLightEdges) :
    MeetsPriv w prog f ((extPackLightEdgesSpec w).withCost fun q _ => 165 * q.x.m + 40) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter q with hE hη hμ hcs hsp huL hvL hphiL hphiEq heSubL hfCntL heCntL heOffL heNewInL
    hkStar hiff hleη heCntEq heSumLe heOffEq hm4W hμW hηW hpuW hpvW hppW heSubW hfCntW heOffW
    hlocW heNewW hlEW
  set twoR := 2 * blockSize q.x.μ q.x.η with htwoR_def
  rw [Assn.free, Assn.free]
  sep_words
  sep_for (packLightEdgesStep q twoR parentU parentV parentPhi
      edgeSub fanCnt edgeOff localCnt edgeNewIdx lightEdges)
    with ⟨tagv, kv, fcv, locv, posv, cv, locCntL, eNewL, lEdgesL⟩
  · obtain ⟨_, hlocLen, heNewLen, hlELen, hinvStar, hinvLoc, hinvNew, hinvOld⟩ := hinv
    have htag_eq : q.edgeSubL[e]'(by wr_omega) = q.edgeSubL.getD e 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have htag_le : q.edgeSubL.getD e 0 ≤ q.x.η := hleη e hhi
    sep_step; rw [htag_eq] at htag; subst htag
    sep_step
    · have hk0_lt : q.edgeSubL.getD e 0 - 1 < q.x.η := by omega
      let k0 : Fin q.x.η := ⟨q.edgeSubL.getD e 0 - 1, hk0_lt⟩
      have heTag : q.edgeSubL.getD e 0 = k0.val + 1 := by dsimp [k0]; omega
      have hfc_eq : q.fanCntL[k0.val]'(by wr_omega) = q.fanCntL.getD k0.val 0 :=
        (List.getD_eq_getElem _ _ (by wr_omega)).symm
      sep_step; subst hk
      sep_step
      · have hskip : ∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
            q.edgeSubL.getD e 0 ≠ k.val + 1 := fun k hne _ heq => hne (by omega)
        obtain ⟨h1, h2, h3⟩ := packLightEdges_skip_step hskip hinvLoc hinvNew hinvOld
        sep_run
      · have hk0_ne : k0.val ≠ q.kStar := by dsimp [k0]; omega
        sep_step
        change q.fanCntL[q.edgeSubL.getD e 0 - 1]'(by wr_omega) = q.fanCntL.getD k0.val 0 at hfc_eq
        rw [hfc_eq] at hfc; subst hfc
        sep_step
        · have hk0_fc : 0 < q.fanCntL.getD k0.val 0 := hcond_2
          have hloc_eq : locCntL[q.edgeSubL.getD e 0 - 1]'(by wr_omega) = (subEdgeList q.edgeSubL k0.val e).length := by
            have := hinvLoc k0 hk0_ne hk0_fc
            rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
          have hloc0_lt_cnt : (subEdgeList q.edgeSubL k0.val e).length < q.edgeCntL.getD k0.val 0 := by
            rw [heCntEq k0, ← subEdgeList_length_eq_card hE hsp hiff k0]
            have h1 : (subEdgeList q.edgeSubL k0.val e).length + 1 =
                (subEdgeList q.edgeSubL k0.val (e + 1)).length := by
              rw [subEdgeList_succ]; simp only [heTag, ↓reduceIte, List.length_append, List.length_singleton]
            have h2 := subEdgeList_length_mono q.edgeSubL k0.val (show e + 1 ≤ q.x.m by omega)
            omega
          have hoff_k0 : q.edgeOffL[q.edgeSubL.getD e 0 - 1]'(by wr_omega) = q.edgeOffL.getD k0.val 0 :=
            (List.getD_eq_getElem _ _ (by wr_omega)).symm
          have hk0_light : k0.val ≠ q.kStar ∧ 0 < q.fanCntL.getD k0.val 0 := ⟨hk0_ne, hk0_fc⟩
          have hoff_val : q.edgeOffL.getD k0.val 0 =
              lightEdgeSumPrefix q.fanCntL q.edgeCntL q.kStar k0.val := by
            rw [heOffEq k0.val k0.isLt]; simp only [eq_true hk0_light, ↓reduceIte]
          have hsum_bound : q.edgeOffL.getD k0.val 0 + (subEdgeList q.edgeSubL k0.val e).length < q.x.m := by
            have h1 := lightEdgeSumPrefix_mono_add q.fanCntL q.edgeCntL q.kStar k0.isLt ⟨hk0_ne, hk0_fc⟩
            have h2 := lightEdgeSumPrefix_le_sum q.fanCntL q.edgeCntL q.kStar q.x.η (by omega)
            omega
          have hpos_lt : 4 * (q.edgeOffL.getD k0.val 0 + (subEdgeList q.edgeSubL k0.val e).length) + 3 <
              4 * q.x.m := by omega
          have hu_eq : q.uL[e]'(by wr_omega) = q.uL.getD e 0 :=
            (List.getD_eq_getElem _ _ (by wr_omega)).symm
          have hv_eq : q.vL[e]'(by wr_omega) = q.vL.getD e 0 :=
            (List.getD_eq_getElem _ _ (by wr_omega)).symm
          have hphi_eq : q.x.phiL[e]'(by wr_omega) = (q.x.sp.coloring e).getD 0 := by
            rw [← List.getD_eq_getElem _ _ (by wr_omega)]; exact hphiEq e hhi
          have he_mem : e ∈ subEdges q.x.G q.x.sp k0 := (hiff e hhi k0).mp heTag
          have hcol := subColoring_getD_of_mem_subEdges hη hμ hcs hsp he_mem
          rw [← htwoR_def] at hcol
          -- Prove updated invariants for locCnt1, eNew1, and lEdges3
          have hinvStar1 : ∀ j < q.x.m, q.edgeSubL.getD j 0 = q.kStar + 1 →
              (eNewL.set e (subEdgeList q.edgeSubL k0.val e).length).getD j 0 = q.edgeNewIdxIn.getD j 0 := by
            intro j hj hjs
            have hne : e ≠ j := fun h => hk0_ne (by subst h; omega)
            rw [getD_set_ne hne]; exact hinvStar j hj hjs
          have hinvLoc1 : ∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
              (locCntL.set k0.val ((subEdgeList q.edgeSubL k0.val e).length + 1)).getD k.val 0 =
                (subEdgeList q.edgeSubL k.val (e + 1)).length := by
            intro k hne hfc
            by_cases hkk : k = k0
            · subst k
              rw [getD_set_eq (by wr_omega), subEdgeList_succ]
              simp only [heTag, ↓reduceIte, List.length_append, List.length_singleton]
            · have hk_ne_k0 : k0.val ≠ k.val := fun h => hkk (Fin.ext h.symm)
              have hne_tag : q.edgeSubL.getD e 0 ≠ k.val + 1 := by omega
              rw [getD_set_ne hk_ne_k0, subEdgeList_succ]; simp only [hne_tag, ↓reduceIte]
              exact hinvLoc k hne hfc
          have hinvNew1 : ∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
              ∀ j < e + 1, q.edgeSubL.getD j 0 = k.val + 1 →
                (eNewL.set e (subEdgeList q.edgeSubL k0.val e).length).getD j 0 =
                  (subEdgeList q.edgeSubL k.val j).length := by
            intro k hne hfc j hj hjeq
            by_cases hje : j = e
            · subst hje
              have hkk : k = k0 := Fin.ext (by omega)
              subst k; rw [getD_set_eq (by wr_omega)]
            · rw [getD_set_ne (Ne.symm hje)]; exact hinvNew k hne hfc j (by omega) hjeq
          set pos0 := 4 * (q.edgeOffL.getD k0.val 0 + (subEdgeList q.edgeSubL k0.val e).length)
          set lEdges3 := ((lEdgesL.set pos0 e).set (pos0 + 1) (q.uL.getD e 0)).set (pos0 + 2) (q.vL.getD e 0)
          have hinvOld3 : ∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
              ∀ loc < (subEdgeList q.edgeSubL k.val e).length,
                let orig := (subEdgeList q.edgeSubL k.val q.x.m).getD loc 0
                let pos := 4 * (q.edgeOffL.getD k.val 0 + loc)
                lEdges3.getD pos 0 = orig ∧
                lEdges3.getD (pos + 1) 0 = q.uL.getD orig 0 ∧
                lEdges3.getD (pos + 2) 0 = q.vL.getD orig 0 ∧
                lEdges3.getD (pos + 3) 0 = (subColoring q.x.sp k orig).getD 0 := by
            intro k hne hfc loc hloc
            have hdisj_slot : q.edgeOffL.getD k0.val 0 + (subEdgeList q.edgeSubL k0.val e).length ≠
                q.edgeOffL.getD k.val 0 + loc := by
              by_cases hkk : k = k0
              · subst hkk; omega
              · have hk_light : k.val ≠ q.kStar ∧ 0 < q.fanCntL.getD k.val 0 := ⟨hne, hfc⟩
                have hoff_k : q.edgeOffL.getD k.val 0 =
                    lightEdgeSumPrefix q.fanCntL q.edgeCntL q.kStar k.val := by
                  rw [heOffEq k.val k.isLt]; simp only [eq_true hk_light, ↓reduceIte]
                have hloc_lt_c : loc < q.edgeCntL.getD k.val 0 := by
                  rw [heCntEq k, ← subEdgeList_length_eq_card hE hsp hiff k]
                  exact lt_of_lt_of_le hloc (subEdgeList_length_mono q.edgeSubL k.val (by omega))
                rw [hoff_val, hoff_k]
                exact lightEdgeSumPrefix_disjoint (fun h => hkk (Fin.ext h.symm))
                  ⟨hk0_ne, hk0_fc⟩ ⟨hne, hfc⟩ hloc0_lt_cnt hloc_lt_c
            have hold := hinvOld k hne hfc loc hloc
            dsimp only at hold ⊢
            simp only [lEdges3,
              getD_set_ne (show pos0 + 2 ≠ 4 * (q.edgeOffL.getD k.val 0 + loc) by omega),
              getD_set_ne (show pos0 + 1 ≠ 4 * (q.edgeOffL.getD k.val 0 + loc) by omega),
              getD_set_ne (show pos0 ≠ 4 * (q.edgeOffL.getD k.val 0 + loc) by omega),
              getD_set_ne (show pos0 + 2 ≠ 4 * (q.edgeOffL.getD k.val 0 + loc) + 1 by omega),
              getD_set_ne (show pos0 + 1 ≠ 4 * (q.edgeOffL.getD k.val 0 + loc) + 1 by omega),
              getD_set_ne (show pos0 ≠ 4 * (q.edgeOffL.getD k.val 0 + loc) + 1 by omega),
              getD_set_ne (show pos0 + 2 ≠ 4 * (q.edgeOffL.getD k.val 0 + loc) + 2 by omega),
              getD_set_ne (show pos0 + 1 ≠ 4 * (q.edgeOffL.getD k.val 0 + loc) + 2 by omega),
              getD_set_ne (show pos0 ≠ 4 * (q.edgeOffL.getD k.val 0 + loc) + 2 by omega),
              getD_set_ne (show pos0 + 2 ≠ 4 * (q.edgeOffL.getD k.val 0 + loc) + 3 by omega),
              getD_set_ne (show pos0 + 1 ≠ 4 * (q.edgeOffL.getD k.val 0 + loc) + 3 by omega),
              getD_set_ne (show pos0 ≠ 4 * (q.edgeOffL.getD k.val 0 + loc) + 3 by omega)]
            exact hold
          have hpos0_lt : pos0 + 3 < 4 * q.x.m := hpos_lt
          have hcur0 : lEdges3.getD pos0 0 = e := by
            simp only [lEdges3, getD_set_ne (show pos0 + 2 ≠ pos0 by omega),
              getD_set_ne (show pos0 + 1 ≠ pos0 by omega),
              getD_set_eq (show pos0 < lEdgesL.length by omega)]
          have hcur1 : lEdges3.getD (pos0 + 1) 0 = q.uL.getD e 0 := by
            simp only [lEdges3, getD_set_ne (show pos0 + 2 ≠ pos0 + 1 by omega),
              getD_set_eq (show pos0 + 1 < (lEdgesL.set pos0 e).length by simp only [List.length_set]; omega)]
          have hcur2 : lEdges3.getD (pos0 + 2) 0 = q.vL.getD e 0 := by
            simp only [lEdges3, getD_set_eq (show pos0 + 2 < ((lEdgesL.set pos0 e).set (pos0 + 1) (q.uL.getD e 0)).length by simp only [List.length_set]; omega)]
          -- Execute the active branch statements up to `if 0 < c`
          sep_step; rw [hloc_eq] at hloc; subst hloc
          sep_step; sep_step
          sep_step; rw [hoff_k0] at hpos; subst hpos
          sep_step
          sep_step; rw [hu_eq]
          sep_step; rw [hv_eq]
          sep_step; rw [hphi_eq] at hc; subst hc
          sep_step
          · have ⟨hlt_c, hsub_c⟩ := hcol.1 hcond_3
            have hmul_w : k0.val * twoR < 2 ^ w := by
              have h1 : k0.val * twoR ≤ q.x.η * twoR := Nat.mul_le_mul_right _ (Nat.le_of_lt k0.isLt)
              have h2 := activeColors_le q.x.μ q.x.η
              rw [activeColors_eq_mul_twoR, ← htwoR_def] at h2
              omega
            sep_step; rw [hsub_c] at hc; subst hc
            exact packLightEdges_store_col hhi heTag hk0_ne hk0_fc hE hsp hiff heCntEq heOffEq
              (by simp [hlocLen]) (by simp [heNewLen]) (by simp [hlELen]) hpos_lt hlEW
              hinvStar1 hinvLoc1 hinvNew1 hinvOld3 hcur0 hcur1 hcur2
              (by dsimp only [packLightEdgesStep]; wr_omega)
          · have hc0 : (q.x.sp.coloring e).getD 0 = 0 := by omega
            have hsub0 : (subColoring q.x.sp k0 e).getD 0 = 0 := hcol.2 hc0
            have hc_eq : (q.x.sp.coloring e).getD 0 = (subColoring q.x.sp k0 e).getD 0 :=
              hc0.trans hsub0.symm
            sep_step
            rw [hc_eq]
            exact packLightEdges_store_col hhi heTag hk0_ne hk0_fc hE hsp hiff heCntEq heOffEq
              (by simp [hlocLen]) (by simp [heNewLen]) (by simp [hlELen]) hpos_lt hlEW
              hinvStar1 hinvLoc1 hinvNew1 hinvOld3 hcur0 hcur1 hcur2
              (by dsimp only [packLightEdgesStep]; wr_omega)
        · have hskip : ∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
              q.edgeSubL.getD e 0 ≠ k.val + 1 := by
            intro k _ hfc heq; have hkk : k = k0 := Fin.ext (by omega); subst hkk; omega
          obtain ⟨h1, h2, h3⟩ := packLightEdges_skip_step hskip hinvLoc hinvNew hinvOld
          sep_run
    · have hskip : ∀ k : Fin q.x.η, k.val ≠ q.kStar → 0 < q.fanCntL.getD k.val 0 →
          q.edgeSubL.getD e 0 ≠ k.val + 1 := fun _ _ _ heq => by omega
      obtain ⟨h1, h2, h3⟩ := packLightEdges_skip_step hskip hinvLoc hinvNew hinvOld
      sep_run
  · obtain ⟨_, hlocLen, heNewLen, hlELen, hinvStar, _, hinvNew, hinvOld⟩ := hinv
    sep_run
    exact ⟨hlocLen, heNewLen, hlELen, hinvStar, hinvNew, hinvOld⟩
  · simp [subEdgeList_zero]

end

end VizingDet.Prog
