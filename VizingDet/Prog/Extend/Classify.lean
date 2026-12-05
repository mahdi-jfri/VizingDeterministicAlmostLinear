module

public import VizingDet.Prog.Extend.Extract

/-!
# Subproblem classification procedures (`extClassifyFans`, `extClassifyEdges`)

Pure array (`MeetsPriv`) single-loop WordRAM procedures implementing the classification step of
`Extend-Coloring` (Section 7.1; zero `O(n)` and zero `O(μ)` work; see `README.md`, "Space"):

* `extClassifyFans`: scans the `lam = |Ũ|` extracted u-fans in `rawFans`, setting
  `fanCnt[k] = |Ũ_k|` and marking `edgeSub[e1] = edgeSub[e2] = k + 1` in `O(lam + 1)` time.
* `extClassifyEdges`: scans the `m` edges in `parentPhi`, setting `edgeSub[e] = k + 1` for
  colored edges with color in `colorPairBlock μ η (k + 1)` and counting `edgeCnt[k] = |E_k|` in
  `O(m + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Shared list-update helper lemmas -/

theorem getD_set_eq {xs : List ℕ} {i v : ℕ} (hi : i < xs.length) :
    (xs.set i v).getD i 0 = v := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]

theorem getD_set_ne {xs : List ℕ} {i j v : ℕ} (hne : i ≠ j) :
    (xs.set i v).getD j 0 = xs.getD j 0 := by
  by_cases hj : j < xs.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj,
        List.getElem_set_ne hne]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem list_set_take_append {xs : List ℕ} {k v : ℕ} (hk : k < xs.length) :
    (xs.set k v).take (k + 1) = xs.take k ++ [v] := by
  refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
  simp only [List.getElem_take, List.getElem_set]
  by_cases hlt : j < k
  · have hne : k ≠ j := by omega
    simp only [hne, ↓reduceIte]
    rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  · have hj_eq : j = k := by simp at hj1; omega
    subst hj_eq
    simp only [↓reduceIte]
    rw [List.getElem_append_right (by simp)]
    have hlen : (xs.take j).length = j := by rw [List.length_take]; omega
    simp [hlen]

/-! ### Shared classification input and postcondition predicates -/

/-- Logical input bundle for `extClassifyFans` and `extClassifyEdges`. -/
structure ExtClassifyInput where
  G : EdgeGraph ℕ ℕ
  m : ℕ
  μ : ℕ
  χ : ℕ → Option ℕ
  U : Finset (UFan3 ℕ ℕ)
  η : ℕ
  K₁ : ℕ
  sp : SparsifyResult ℕ ℕ η
  phiL : List ℕ
  fanList : List (UFan3 ℕ ℕ)

/-- Postcondition after `extClassifyFans` (and precondition of `extClassifyEdges`). -/
def ExtClassifyFansPost (x : ExtClassifyInput) (edgeSubL fanCntL : List ℕ) : Prop :=
  edgeSubL.length = x.m ∧
  fanCntL.length = x.η ∧
  (∀ e < x.m, ∀ k : Fin x.η,
    edgeSubL.getD e 0 = k.val + 1 ↔ ∃ f ∈ x.fanList, f ∈ subUFansRaw x.sp k ∧ e ∈ f.edges) ∧
  (∀ e < x.m, edgeSubL.getD e 0 ≤ x.η) ∧
  (∀ k : Fin x.η, fanCntL.getD k.val 0 = (subUFansRaw x.sp k).card)

/-- Postcondition after `extClassifyEdges`. -/
def ExtClassifyEdgesPost (x : ExtClassifyInput) (edgeSubL edgeCntL : List ℕ) : Prop :=
  edgeSubL.length = x.m ∧
  edgeCntL.length = x.η ∧
  (∀ e < x.m, ∀ k : Fin x.η, edgeSubL.getD e 0 = k.val + 1 ↔ e ∈ subEdges x.G x.sp k) ∧
  (∀ e < x.m, edgeSubL.getD e 0 ≤ x.η) ∧
  (∀ k : Fin x.η, edgeCntL.getD k.val 0 = (subEdges x.G x.sp k).card)

/-! ### 1. `extClassifyFans`: classify u-fans into `0 .. η - 1` -/

/-- Classify `lam` extracted u-fans in `rawFans`, updating `fanCnt[k]` and marking
`edgeSub[e1] = edgeSub[e2] = k + 1` where `k = (cu - 1) / twoR`, in `O(lam + 1)` time. -/
wram_def extClassifyFans (lam, twoR, rawFans, edgeSub, fanCnt) {
  for i in 0 .. lam {
    base := rawFans + 8 * i
    e1 := mem[base + 3]
    e2 := mem[base + 4]
    cu := mem[base + 5]
    k := (cu - 1) / twoR
    mem[fanCnt + k] := mem[fanCnt + k] + 1
    mem[edgeSub + e1] := k + 1
    mem[edgeSub + e2] := k + 1
  }
  return 0
}

def extClassifyFansSpec (w : ℕ) : Spec ExtClassifyInput where
  pre := fun x args =>
    let twoR := 2 * blockSize x.μ x.η
    ⨆ (rawFans : ℕ) (edgeSub : ℕ) (fanCnt : ℕ),
      ⌜args = [x.fanList.length, twoR, rawFans, edgeSub, fanCnt] ∧
        x.G.edges = Finset.range x.m ∧
        10 ≤ x.η ∧ 10 * x.η < x.μ ∧
        x.sp.colorSets = (fun k : Fin x.η => colorPairBlock x.μ x.η (k.val + 1)) ∧
        SparsifyPost x.G x.μ x.χ x.U x.η x.sp x.K₁ ∧
        x.fanList.Nodup ∧ x.fanList.toFinset = x.sp.ufans ∧
        x.m + 2 < 2 ^ w ∧ x.μ + 1 < 2 ^ w ∧ x.η + 2 < 2 ^ w ∧
        rawFans + 8 * x.fanList.length ≤ 2 ^ w ∧
        edgeSub + x.m ≤ 2 ^ w ∧ fanCnt + x.η ≤ 2 ^ w⌝ *
      Assn.list rawFans (flatFans x.fanList) *
      Assn.free edgeSub x.m *
      Assn.free fanCnt x.η
  post := fun x args r =>
    let twoR := 2 * blockSize x.μ x.η
    ⨆ (rawFans : ℕ) (edgeSub : ℕ) (fanCnt : ℕ) (edgeSubL : List ℕ) (fanCntL : List ℕ),
      ⌜args = [x.fanList.length, twoR, rawFans, edgeSub, fanCnt] ∧
        r = 0 ∧ ExtClassifyFansPost x edgeSubL fanCntL⌝ *
      Assn.list rawFans (flatFans x.fanList) *
      Assn.list edgeSub edgeSubL *
      Assn.list fanCnt fanCntL

private theorem classifyFans_edgeSub_step {x : ExtClassifyInput}
    (hE : x.G.edges = Finset.range x.m) (hη : 10 ≤ x.η) (hμ : 10 * x.η < x.μ)
    (hcs : x.sp.colorSets = fun k : Fin x.η => colorPairBlock x.μ x.η (k.val + 1))
    (hsp : SparsifyPost x.G x.μ x.χ x.U x.η x.sp x.K₁)
    (hfin : x.fanList.toFinset = x.sp.ufans)
    {i : ℕ} (hi : i < x.fanList.length) {eSub : List ℕ} (heSubL : eSub.length = x.m)
    (hinvE : ∀ e < x.m, ∀ k : Fin x.η,
      eSub.getD e 0 = k.val + 1 ↔ ∃ f ∈ x.fanList.take i, f ∈ subUFansRaw x.sp k ∧ e ∈ f.edges)
    (hinvE_le : ∀ e < x.m, eSub.getD e 0 ≤ x.η) :
    let fi := x.fanList[i]'hi
    let k0 := (fi.colorCenter - 1) / (2 * blockSize x.μ x.η)
    let eSub' := (eSub.set fi.edge₁ (k0 + 1)).set fi.edge₂ (k0 + 1)
    (∀ e < x.m, ∀ k : Fin x.η,
      eSub'.getD e 0 = k.val + 1 ↔
        ∃ f ∈ x.fanList.take (i + 1), f ∈ subUFansRaw x.sp k ∧ e ∈ f.edges) ∧
    (∀ e < x.m, eSub'.getD e 0 ≤ x.η) := by
  intro fi k0 eSub'
  have hfi_mem : fi ∈ x.sp.ufans := hfin ▸ List.mem_toFinset.mpr (List.getElem_mem hi)
  have hfi_uf := hsp.2.2.1.mem_ufan fi hfi_mem
  have he1_lt : fi.edge₁ < x.m := Finset.mem_range.mp (hE ▸ hfi_uf.edge₁_mem)
  have he2_lt : fi.edge₂ < x.m := Finset.mem_range.mp (hE ▸ hfi_uf.edge₂_mem)
  have hspec := ufan_subIdx_spec hη hμ hcs hsp hfi_mem
  have hk0_lt : k0 < x.η := hspec.2.2.1
  have hfi_k0 : fi ∈ subUFansRaw x.sp ⟨k0, hk0_lt⟩ := (hspec.2.2.2.1 ⟨k0, hk0_lt⟩).mpr rfl
  have htake_eq : x.fanList.take (i + 1) = x.fanList.take i ++ [fi] :=
    List.take_succ_eq_append_getElem hi
  constructor
  · intro e he k
    by_cases he2 : e = fi.edge₂
    · subst he2
      rw [show eSub'.getD fi.edge₂ 0 = k0 + 1 from getD_set_eq (by simp [heSubL]; exact he2_lt)]
      constructor
      · intro heq
        have hkk : k = ⟨k0, hk0_lt⟩ := Fin.ext (by dsimp; omega)
        subst hkk; exact ⟨fi, by rw [htake_eq]; simp, hfi_k0, by simp [UFan3.edges]⟩
      · rintro ⟨g, _, hgk, heg⟩
        have hgU : g ∈ x.sp.ufans := (mem_subUFansRaw.mp hgk).1
        have hgeq : g = fi := by
          by_contra hne
          exact Finset.disjoint_left.mp (hsp.2.2.1.edge_disjoint g hgU fi hfi_mem hne)
            heg (by simp [UFan3.edges])
        subst hgeq
        have := (hspec.2.2.2.1 k).mp hgk; omega
    · rw [show eSub'.getD e 0 = (eSub.set fi.edge₁ (k0 + 1)).getD e 0 from getD_set_ne (Ne.symm he2)]
      by_cases he1 : e = fi.edge₁
      · subst he1
        rw [getD_set_eq (by rw [heSubL]; exact he1_lt)]
        constructor
        · intro heq
          have hkk : k = ⟨k0, hk0_lt⟩ := Fin.ext (by dsimp; omega)
          subst hkk; exact ⟨fi, by rw [htake_eq]; simp, hfi_k0, by simp [UFan3.edges]⟩
        · rintro ⟨g, _, hgk, heg⟩
          have hgU : g ∈ x.sp.ufans := (mem_subUFansRaw.mp hgk).1
          have hgeq : g = fi := by
            by_contra hne
            exact Finset.disjoint_left.mp (hsp.2.2.1.edge_disjoint g hgU fi hfi_mem hne)
              heg (by simp [UFan3.edges])
          subst hgeq
          have := (hspec.2.2.2.1 k).mp hgk; omega
      · rw [getD_set_ne (Ne.symm he1), hinvE e he k, htake_eq]
        constructor
        · rintro ⟨g, hg, hgk, heg⟩; exact ⟨g, List.mem_append_left _ hg, hgk, heg⟩
        · rintro ⟨g, hg, hgk, heg⟩
          rcases List.mem_append.mp hg with hg1 | hg2
          · exact ⟨g, hg1, hgk, heg⟩
          · simp only [List.mem_singleton] at hg2; subst hg2
            simp only [UFan3.edges, Finset.mem_insert, Finset.mem_singleton] at heg
            rcases heg with rfl | rfl <;> [exact absurd rfl he1; exact absurd rfl he2]
  · intro e he
    by_cases he2 : e = fi.edge₂
    · subst he2
      rw [show eSub'.getD fi.edge₂ 0 = k0 + 1 from getD_set_eq (by simp [heSubL]; exact he2_lt)]
      omega
    · rw [show eSub'.getD e 0 = (eSub.set fi.edge₁ (k0 + 1)).getD e 0 from getD_set_ne (Ne.symm he2)]
      by_cases he1 : e = fi.edge₁
      · subst he1; rw [getD_set_eq (by rw [heSubL]; exact he1_lt)]; omega
      · rw [getD_set_ne (Ne.symm he1)]; exact hinvE_le e he

private theorem classifyFans_fanCnt_step {x : ExtClassifyInput}
    (hη : 10 ≤ x.η) (hμ : 10 * x.η < x.μ)
    (hcs : x.sp.colorSets = fun k : Fin x.η => colorPairBlock x.μ x.η (k.val + 1))
    (hsp : SparsifyPost x.G x.μ x.χ x.U x.η x.sp x.K₁)
    (hnd : x.fanList.Nodup) (hfin : x.fanList.toFinset = x.sp.ufans)
    {i : ℕ} (hi : i < x.fanList.length) {fCnt : List ℕ} (hfCntL : fCnt.length = x.η)
    (hinvF : ∀ k : Fin x.η,
      fCnt.getD k.val 0 = ((x.fanList.take i).toFinset.filter (fun f => f ∈ subUFansRaw x.sp k)).card) :
    let fi := x.fanList[i]'hi
    let k0 := (fi.colorCenter - 1) / (2 * blockSize x.μ x.η)
    ∀ k : Fin x.η,
      (fCnt.set k0 (fCnt.getD k0 0 + 1)).getD k.val 0 =
        ((x.fanList.take (i + 1)).toFinset.filter (fun f => f ∈ subUFansRaw x.sp k)).card := by
  intro fi k0 k
  have hfi_mem : fi ∈ x.sp.ufans := hfin ▸ List.mem_toFinset.mpr (List.getElem_mem hi)
  have hspec := ufan_subIdx_spec hη hμ hcs hsp hfi_mem
  have hk0_lt : k0 < x.η := hspec.2.2.1
  have hfi_not_take : fi ∉ x.fanList.take i := by
    intro hm
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hm
    have hjlt : j < i := by simp [List.length_take] at hj; omega
    have hge : x.fanList[j]'(by omega) = x.fanList[i]'hi := by simpa [List.getElem_take] using hj_eq
    have := (List.Nodup.getElem_inj_iff hnd).mp hge; omega
  have hfin_succ : (x.fanList.take (i + 1)).toFinset = insert fi (x.fanList.take i).toFinset := by
    ext g
    simp only [List.take_succ_eq_append_getElem hi, List.mem_toFinset, List.mem_append,
      List.mem_singleton, Finset.mem_insert]
    tauto
  rw [hfin_succ, Finset.filter_insert]
  by_cases hkk : k.val = k0
  · have hfk : fi ∈ subUFansRaw x.sp k := (hspec.2.2.2.1 k).mpr hkk.symm
    simp only [hfk, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp [hfi_not_take]), hkk,
        getD_set_eq (by omega), ← hkk, hinvF k]
  · have hfk : fi ∉ subUFansRaw x.sp k := fun hm => hkk ((hspec.2.2.2.1 k).mp hm).symm
    simp only [hfk, ↓reduceIte]
    rw [getD_set_ne (Ne.symm hkk), hinvF k]

theorem extClassifyFans_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 15 < 2 ^ w)
    (hp : p.procs[f]? = some extClassifyFans) :
    MeetsPriv w p f ((extClassifyFansSpec w).withCost fun x _ => 110 * x.fanList.length + 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter x with hE hη hμ hcs hsp hnd hfin hmW hμW hηW hrawW heSubW hfcW
  set twoR := 2 * blockSize x.μ x.η
  have h2U : 2 * x.fanList.length ≤ x.m := by
    have h1 := hsp.2.2.1.toIsSeparable.two_mul_card_le_edges
    rw [hE, Finset.card_range, ← hfin, List.toFinset_card_of_nodup hnd] at h1; exact h1
  rw [Assn.free, Assn.free]
  sep_words
  sep_for
    (fun i (s : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) =>
      let (bv, e1v, e2v, cuv, kv, eSub, fCnt) := s
      ⟨[x.fanList.length, twoR, rawFans, edgeSub, fanCnt, i, bv, e1v, e2v, cuv, kv],
       (),
       i ≤ x.fanList.length ∧ eSub.length = x.m ∧ fCnt.length = x.η ∧
       (∀ e < x.m, ∀ k : Fin x.η,
         eSub.getD e 0 = k.val + 1 ↔ ∃ f ∈ x.fanList.take i, f ∈ subUFansRaw x.sp k ∧ e ∈ f.edges) ∧
       (∀ e < x.m, eSub.getD e 0 ≤ x.η) ∧
       (∀ k : Fin x.η,
         fCnt.getD k.val 0 = ((x.fanList.take i).toFinset.filter (fun f => f ∈ subUFansRaw x.sp k)).card),
       95 * (x.fanList.length - i) + 15,
       [Assn.list rawFans (flatFans x.fanList), Assn.list edgeSub eSub, Assn.list fanCnt fCnt]⟩)
    with ⟨bv, e1v, e2v, cuv, kv, eSub, fCnt⟩
  · have heSubL := hinv_1; have hfCntL := hinv_2; have hinvE := hinv_3
    have hinvE_le := hinv_4; have hinvF := hinv_5
    let fi := x.fanList[i]'hhi
    have hfi_mem : fi ∈ x.sp.ufans := hfin ▸ List.mem_toFinset.mpr (List.getElem_mem hhi)
    have hfi_uf := hsp.2.2.1.mem_ufan fi hfi_mem
    have he1_lt : fi.edge₁ < x.m := Finset.mem_range.mp (hE ▸ hfi_uf.edge₁_mem)
    have he2_lt : fi.edge₂ < x.m := Finset.mem_range.mp (hE ▸ hfi_uf.edge₂_mem)
    have hspec_fi := ufan_subIdx_spec hη hμ hcs hsp hfi_mem
    have hcu1 : 1 ≤ fi.colorCenter := hspec_fi.1
    have hk_lt : (fi.colorCenter - 1) / twoR < x.η := hspec_fi.2.2.1
    have h8i_w : rawFans + 8 * i + 7 < 2 ^ w := by wr_omega
    have hfc_val_lt : fCnt[(fi.colorCenter - 1) / twoR]'(by wr_omega) + 1 < 2 ^ w := by
      have h1 := hinvF ⟨(fi.colorCenter - 1) / twoR, hk_lt⟩
      dsimp only at h1
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1
      have hcard_le :
          ((x.fanList.take i).toFinset.filter
            (fun f => f ∈ subUFansRaw x.sp ⟨(fi.colorCenter - 1) / twoR, hk_lt⟩)).card ≤
          x.fanList.length :=
        le_trans (Finset.card_le_card (Finset.filter_subset _ _))
          (le_trans (List.toFinset_card_le _) (by simp))
      omega
    have hstepE := classifyFans_edgeSub_step hE hη hμ hcs hsp hfin hhi heSubL hinvE hinvE_le
    have hstepF := classifyFans_fanCnt_step hη hμ hcs hsp hnd hfin hhi hfCntL hinvF
    sep_step; subst hbase
    sep_step; sep_step; sep_step
    have hg3 : (flatFans x.fanList)[8 * i + 3]'(by rw [flatFans_length]; omega) = fi.edge₁ :=
      flatFans_getElem (j := 3) hhi (by omega)
    have hg4 : (flatFans x.fanList)[8 * i + 4]'(by rw [flatFans_length]; omega) = fi.edge₂ :=
      flatFans_getElem (j := 4) hhi (by omega)
    have hg5 : (flatFans x.fanList)[8 * i + 5]'(by rw [flatFans_length]; omega) = fi.colorCenter :=
      flatFans_getElem (j := 5) hhi (by omega)
    rw [hg3] at he1; rw [hg4] at he2; rw [hg5] at hcu
    subst he1; subst he2; subst hcu
    sep_step; subst hk
    sep_step; sep_step; sep_step
    · exact hstepE.1
    · exact hstepE.2
    · intro k
      have hget : fCnt[(fi.colorCenter - 1) / twoR]'(by wr_omega) =
          fCnt.getD ((fi.colorCenter - 1) / twoR) 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      rw [hget]; exact hstepF k
  · have heSubL := hinv_1; have hfCntL := hinv_2; have hinvE := hinv_3
    have hinvE_le := hinv_4; have hinvF := hinv_5
    rw [List.take_length] at hinvE hinvF
    have hfanCnt_done : ∀ k : Fin x.η, fCnt.getD k.val 0 = (subUFansRaw x.sp k).card := by
      intro k; rw [hinvF k, hfin]
      congr 1; ext g; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hg; exact (mem_subUFansRaw.mp hg).1
    sep_run
    exact ⟨heSubL, hfCntL, hinvE, hinvE_le, hfanCnt_done⟩

/-! ### 2. `extClassifyEdges`: classify colored edges and count `edgeCnt` -/

/-- Classify colored edges in `parentPhi[0..m-1]` into `edgeSub` and count `edgeCnt[k] = |E_k|`,
in `O(m + 1)` time. -/
wram_def extClassifyEdges (m, twoR, q, parentPhi, edgeSub, edgeCnt) {
  for e in 0 .. m {
    c := mem[parentPhi + e]
    tag := mem[edgeSub + e]
    if 0 < c {
      if c < q + 1 {
        tag := (c - 1) / twoR + 1
        mem[edgeSub + e] := tag
      }
    }
    if 0 < tag {
      k := tag - 1
      mem[edgeCnt + k] := mem[edgeCnt + k] + 1
    }
  }
  return 0
}

def extClassifyEdgesSpec (w : ℕ) : Spec (ExtClassifyInput × List ℕ) where
  pre := fun (x, edgeSubIn) args =>
    let twoR := 2 * blockSize x.μ x.η
    let q := x.η * twoR
    ⨆ (parentPhi : ℕ) (edgeSub : ℕ) (edgeCnt : ℕ),
      ⌜args = [x.m, twoR, q, parentPhi, edgeSub, edgeCnt] ∧
        x.G.edges = Finset.range x.m ∧
        10 ≤ x.η ∧ 10 * x.η < x.μ ∧
        x.sp.colorSets = (fun k : Fin x.η => colorPairBlock x.μ x.η (k.val + 1)) ∧
        SparsifyPost x.G x.μ x.χ x.U x.η x.sp x.K₁ ∧
        x.phiL.length = x.m ∧
        (∀ e < x.m, x.phiL.getD e 0 = (x.sp.coloring e).getD 0) ∧
        x.fanList.toFinset = x.sp.ufans ∧
        edgeSubIn.length = x.m ∧
        (∀ e < x.m, ∀ k : Fin x.η,
          edgeSubIn.getD e 0 = k.val + 1 ↔ ∃ f ∈ x.fanList, f ∈ subUFansRaw x.sp k ∧ e ∈ f.edges) ∧
        (∀ e < x.m, edgeSubIn.getD e 0 ≤ x.η) ∧
        x.m + 2 < 2 ^ w ∧ x.μ + 1 < 2 ^ w ∧ x.η + 2 < 2 ^ w ∧
        edgeSub + x.m ≤ 2 ^ w ∧ edgeCnt + x.η ≤ 2 ^ w⌝ *
      Assn.list parentPhi x.phiL *
      Assn.list edgeSub edgeSubIn *
      Assn.free edgeCnt x.η
  post := fun (x, _) args r =>
    let twoR := 2 * blockSize x.μ x.η
    let q := x.η * twoR
    ⨆ (parentPhi : ℕ) (edgeSub : ℕ) (edgeCnt : ℕ) (edgeSubL : List ℕ) (edgeCntL : List ℕ),
      ⌜args = [x.m, twoR, q, parentPhi, edgeSub, edgeCnt] ∧
        r = 0 ∧ ExtClassifyEdgesPost x edgeSubL edgeCntL⌝ *
      Assn.list parentPhi x.phiL *
      Assn.list edgeSub edgeSubL *
      Assn.list edgeCnt edgeCntL

private theorem classifyEdges_tag_active {x : ExtClassifyInput}
    (hE : x.G.edges = Finset.range x.m) (hη : 10 ≤ x.η) (hμ : 10 * x.η < x.μ)
    (hcs : x.sp.colorSets = fun k : Fin x.η => colorPairBlock x.μ x.η (k.val + 1))
    (hsp : SparsifyPost x.G x.μ x.χ x.U x.η x.sp x.K₁)
    {e : ℕ} (he : e < x.m)
    (hpos : 0 < (x.sp.coloring e).getD 0)
    (hle : (x.sp.coloring e).getD 0 ≤ x.η * (2 * blockSize x.μ x.η)) :
    (∀ k : Fin x.η,
      ((x.sp.coloring e).getD 0 - 1) / (2 * blockSize x.μ x.η) + 1 = k.val + 1 ↔
      e ∈ subEdges x.G x.sp k) ∧
    ((x.sp.coloring e).getD 0 - 1) / (2 * blockSize x.μ x.η) + 1 ≤ x.η := by
  have hr : 0 < blockSize x.μ x.η := blockSize_pos (by omega) (by omega)
  have heG : e ∈ x.G.edges := hE ▸ Finset.mem_range.mpr he
  rcases Option.eq_none_or_eq_some (x.sp.coloring e) with h0 | ⟨c, hc⟩
  · rw [h0] at hpos; simp at hpos
  · rw [hc] at hpos hle ⊢; dsimp only [Option.getD_some] at hpos hle ⊢
    obtain ⟨hdiv_lt, hmem_blk⟩ := mem_colorPairBlock_of_active hr hpos hle
    refine ⟨fun k => ?_, by omega⟩
    rw [mem_subEdges]
    constructor
    · intro heq; left; refine ⟨heG, c, ?_, hc⟩
      have hkk : (c - 1) / (2 * blockSize x.μ x.η) = k.val := by omega
      rw [hcs]; dsimp only; rw [← hkk]; exact hmem_blk
    · rintro (⟨_, c', hc', hc'eq⟩ | ⟨f, hfk, hef⟩)
      · rw [hc, Option.some.injEq] at hc'eq; subst hc'eq
        rw [hcs] at hc'; have := div_twoR_of_mem_colorPairBlock hr hc'; omega
      · have huf := hsp.2.2.1.mem_ufan f (mem_subUFansRaw.mp hfk).1
        simp only [UFan3.edges, Finset.mem_insert, Finset.mem_singleton] at hef
        rcases hef with rfl | rfl
        · rw [huf.uncolored_edge₁] at hc; cases hc
        · rw [huf.uncolored_edge₂] at hc; cases hc

private theorem classifyEdges_tag_inactive {x : ExtClassifyInput}
    (hcs : x.sp.colorSets = fun k : Fin x.η => colorPairBlock x.μ x.η (k.val + 1))
    (hfin : x.fanList.toFinset = x.sp.ufans)
    {eSubIn : List ℕ}
    (hinvE : ∀ e < x.m, ∀ k : Fin x.η,
      eSubIn.getD e 0 = k.val + 1 ↔ ∃ f ∈ x.fanList, f ∈ subUFansRaw x.sp k ∧ e ∈ f.edges)
    {e : ℕ} (he : e < x.m)
    (hnot : ¬ (0 < (x.sp.coloring e).getD 0 ∧
      (x.sp.coloring e).getD 0 ≤ x.η * (2 * blockSize x.μ x.η))) :
    ∀ k : Fin x.η, eSubIn.getD e 0 = k.val + 1 ↔ e ∈ subEdges x.G x.sp k := by
  intro k
  rw [hinvE e he k, mem_subEdges]
  constructor
  · rintro ⟨f, _, hfk, hef⟩; exact Or.inr ⟨f, hfk, hef⟩
  · rintro (⟨_, c, hc_mem, hc⟩ | ⟨f, hfk, hef⟩)
    · exfalso
      rw [hcs] at hc_mem
      have hb := (mem_colorPairBlock_iff (by omega)).mp hc_mem
      have hle_q : (k.val + 1) * (2 * blockSize x.μ x.η) ≤ x.η * (2 * blockSize x.μ x.η) :=
        Nat.mul_le_mul_right _ k.isLt
      apply hnot; rw [hc]; dsimp only [Option.getD_some]; exact ⟨by omega, by omega⟩
    · exact ⟨f, List.mem_toFinset.mp (hfin.symm ▸ (mem_subUFansRaw.mp hfk).1), hfk, hef⟩

private abbrev classifyEdgesStep (x : ExtClassifyInput) (eSubIn : List ℕ)
    (twoR q parentPhi edgeSub edgeCnt : ℕ)
    (e : ℕ) (s : ℕ × ℕ × ℕ × List ℕ × List ℕ) : WordRAM.OSInv Unit :=
  let (cv, tv, kv, eSubC, eCnt) := s
  ⟨[x.m, twoR, q, parentPhi, edgeSub, edgeCnt, e, cv, tv, kv],
   (),
   e ≤ x.m ∧ eSubC.length = x.m ∧ eCnt.length = x.η ∧
   (∀ j < e, ∀ k : Fin x.η, eSubC.getD j 0 = k.val + 1 ↔ j ∈ subEdges x.G x.sp k) ∧
   (∀ j, e ≤ j → j < x.m → eSubC.getD j 0 = eSubIn.getD j 0) ∧
   (∀ j < x.m, eSubC.getD j 0 ≤ x.η) ∧
   (∀ k : Fin x.η,
     eCnt.getD k.val 0 = ((Finset.range e).filter (fun j => j ∈ subEdges x.G x.sp k)).card),
   95 * (x.m - e) + 15,
   [Assn.list parentPhi x.phiL, Assn.list edgeSub eSubC, Assn.list edgeCnt eCnt]⟩

/-- Shared post-`if` suffix of `extClassifyEdges`'s loop body (`if 0 < tag { k := tag - 1; ... }`). -/
private theorem classifyEdges_tag_tail {w : ℕ} {p : Program} {isPriv : ℕ → Bool}
    {x : ExtClassifyInput} {eSubIn : List ℕ}
    {twoR q parentPhi edgeSub edgeCnt e cv tagVal kv : ℕ}
    {eSub1 eCnt : List ℕ} {z : ℤ} {Qret : ℕ → Regs → Unit → Assn}
    (he : e < x.m) (heSub1L : eSub1.length = x.m) (heCntL : eCnt.length = x.η)
    (hmW : x.m + 2 < 2 ^ w) (_hηW : x.η + 2 < 2 ^ w) (_hecW : edgeCnt + x.η ≤ 2 ^ w)
    (htag_iff : ∀ k : Fin x.η, tagVal = k.val + 1 ↔ e ∈ subEdges x.G x.sp k)
    (htag_le : tagVal ≤ x.η)
    (hdone1 : ∀ j < e + 1, ∀ k : Fin x.η, eSub1.getD j 0 = k.val + 1 ↔ j ∈ subEdges x.G x.sp k)
    (hrem1 : ∀ j, e + 1 ≤ j → j < x.m → eSub1.getD j 0 = eSubIn.getD j 0)
    (hle1 : ∀ j < x.m, eSub1.getD j 0 ≤ x.η)
    (hcntE : ∀ k : Fin x.η,
      eCnt.getD k.val 0 = ((Finset.range e).filter (fun j => j ∈ subEdges x.G x.sp k)).card)
    (hz : (30 : ℤ) + 95 * ((x.m : ℤ) - ((e : ℤ) + 1)) + 15 ≤ z) :
    WordRAM.OSE (Oracle.priv isPriv) w p
      ["m", "twoR", "q", "parentPhi", "edgeSub", "edgeCnt", "e", "c", "tag", "k"]
      [x.m, twoR, q, parentPhi, edgeSub, edgeCnt, e, cv, tagVal, kv] () z
      [Assn.list parentPhi x.phiL, Assn.list edgeSub eSub1, Assn.list edgeCnt eCnt]
      (Stmt.cond (Expr.bin BinOp.lt (Expr.const 0) (Expr.reg 8))
        (Stmt.assign 9 (Expr.bin BinOp.sub (Expr.reg 8) (Expr.const 1)) ;;
         Stmt.store (Expr.bin BinOp.add (Expr.reg 5) (Expr.reg 9))
           (Expr.bin BinOp.add (Expr.load (Expr.bin BinOp.add (Expr.reg 5) (Expr.reg 9))) (Expr.const 1)))
        Stmt.nop)
      (WordRAM.outcomePostO
        (fun ρ ds' => ⨆ s',
          ((classifyEdgesStep x eSubIn twoR q parentPhi edgeSub edgeCnt (e + 1) s').setReg 6 e).assn ρ ds')
        Qret) := by
  sep_step
  · have hk0_lt : tagVal - 1 < x.η := by omega
    let k0 : Fin x.η := ⟨tagVal - 1, hk0_lt⟩
    have he_in : e ∈ subEdges x.G x.sp k0 := (htag_iff k0).mp (by dsimp [k0]; omega)
    have hval_lt : eCnt[tagVal - 1]'(by wr_omega) + 1 < 2 ^ w := by
      have h1 := hcntE k0
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1
      have hcard : ((Finset.range e).filter (fun j => j ∈ subEdges x.G x.sp k0)).card ≤ e :=
        le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
      have h1' : eCnt[tagVal - 1]'(by wr_omega) =
          ((Finset.range e).filter (fun j => j ∈ subEdges x.G x.sp k0)).card := h1
      omega
    sep_step
    sep_step
    intro k
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hkk : k = k0
    · subst hkk
      simp only [he_in, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp)]
      have h1 := hcntE k0
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1
      dsimp only [k0] at h1 ⊢
      rw [getD_set_eq (by wr_omega)]; omega
    · have hne : tagVal - 1 ≠ k.val := fun h => hkk (Fin.ext (by dsimp [k0]; omega))
      have hnot : e ∉ subEdges x.G x.sp k := fun hm =>
        hne (by have := (htag_iff k).mpr hm; omega)
      simp only [hnot, ↓reduceIte]
      rw [getD_set_ne hne]; exact hcntE k
  · sep_step
    intro k
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnot : e ∉ subEdges x.G x.sp k := fun hm => by have := (htag_iff k).mpr hm; omega
    simp only [hnot, ↓reduceIte]; exact hcntE k

theorem extClassifyEdges_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 15 < 2 ^ w)
    (hp : p.procs[f]? = some extClassifyEdges) :
    MeetsPriv w p f ((extClassifyEdgesSpec w).withCost fun x _ => 110 * x.1.m + 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨x, eSubIn⟩ with hE hη hμ hcs hsp hphiLen hphiEq hfin heSubInL hinvIn hleIn hmW hμW hηW heSubW hecW
  set twoR := 2 * blockSize x.μ x.η with htwoR_def
  have htwoR_pos : 0 < twoR := by
    have := blockSize_pos (by omega : 0 < x.η) (by omega : 2 * x.η ≤ x.μ); omega
  set q := x.η * twoR with hq_def
  have hq_le : q ≤ x.μ := by have := activeColors_le x.μ x.η; rwa [activeColors_eq_mul_twoR] at this
  rw [Assn.free]
  sep_words
  sep_for (classifyEdgesStep x eSubIn twoR q parentPhi edgeSub edgeCnt)
    with ⟨cv, tv, kv, eSubC, eCnt⟩
  · obtain ⟨_, heSubCL, heCntL, hdoneE, hremE, hleE, hcntE⟩ := hinv
    have hce : x.phiL[e]'(by wr_omega) = (x.sp.coloring e).getD 0 := by
      have := hphiEq e hhi; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    have heSub_eq : eSubC.getD e 0 = eSubIn.getD e 0 := hremE e le_rfl hhi
    have hte : eSubC[e]'(by wr_omega) = eSubIn.getD e 0 := by
      rw [← heSub_eq, List.getD_eq_getElem _ _ (by wr_omega)]
    sep_step; rw [hce] at hc; subst hc
    sep_step; rw [hte]
    sep_step
    · sep_step
      · have hle_q : (x.sp.coloring e).getD 0 ≤ x.η * (2 * blockSize x.μ x.η) := by
          rw [← htwoR_def, ← hq_def]; omega
        obtain ⟨hspec1, hspec2⟩ := classifyEdges_tag_active hE hη hμ hcs hsp hhi hcond hle_q
        rw [← htwoR_def] at hspec1 hspec2
        sep_step
        sep_step; subst htag
        sep_step
        refine classifyEdges_tag_tail hhi (by simp [heSubCL]) heCntL hmW hηW hecW hspec1 hspec2 ?_ ?_ ?_ hcntE (by dsimp only [classifyEdgesStep]; wr_omega)
        · intro j hj k
          by_cases hje : j = e
          · subst hje; rw [getD_set_eq (by wr_omega)]; exact hspec1 k
          · rw [getD_set_ne (Ne.symm hje)]; exact hdoneE j (by omega) k
        · intro j hj1 hj2; rw [getD_set_ne (by omega)]; exact hremE j (by omega) hj2
        · intro j hj
          by_cases hje : j = e
          · subst hje; rw [getD_set_eq (by wr_omega)]; exact hspec2
          · rw [getD_set_ne (Ne.symm hje)]; exact hleE j hj
      · have hnot : ¬ (0 < (x.sp.coloring e).getD 0 ∧
            (x.sp.coloring e).getD 0 ≤ x.η * (2 * blockSize x.μ x.η)) := by
          rw [← htwoR_def, ← hq_def]; omega
        have hspec1 := classifyEdges_tag_inactive hcs hfin hinvIn hhi hnot
        have hspec2 := hleIn e hhi
        sep_step
        refine classifyEdges_tag_tail hhi heSubCL heCntL hmW hηW hecW hspec1 hspec2 ?_ ?_ hleE hcntE (by dsimp only [classifyEdgesStep]; wr_omega)
        · intro j hj k
          by_cases hje : j = e
          · subst hje; rw [heSub_eq]; exact hspec1 k
          · exact hdoneE j (by omega) k
        · intro j hj1 hj2; exact hremE j (by omega) hj2
    · have hnot : ¬ (0 < (x.sp.coloring e).getD 0 ∧
          (x.sp.coloring e).getD 0 ≤ x.η * (2 * blockSize x.μ x.η)) := by
        rw [← htwoR_def, ← hq_def]; omega
      have hspec1 := classifyEdges_tag_inactive hcs hfin hinvIn hhi hnot
      have hspec2 := hleIn e hhi
      sep_step
      refine classifyEdges_tag_tail hhi heSubCL heCntL hmW hηW hecW hspec1 hspec2 ?_ ?_ hleE hcntE (by dsimp only [classifyEdgesStep]; wr_omega)
      · intro j hj k
        by_cases hje : j = e
        · subst hje; rw [heSub_eq]; exact hspec1 k
        · exact hdoneE j (by omega) k
      · intro j hj1 hj2; exact hremE j (by omega) hj2
  · obtain ⟨_, heSubCL, heCntL, hdoneE, _, hleE, hcntE⟩ := hinv
    have hEdgeCnt_done : ∀ k : Fin x.η, eCnt.getD k.val 0 = (subEdges x.G x.sp k).card := by
      intro k; rw [hcntE k]
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      intro hj; exact Finset.mem_range.mp (hE ▸ subEdges_subset_edges hsp.2.2.1 k hj)
    sep_run
    exact ⟨heSubCL, heCntL, hdoneE, hleE, hEdgeCnt_done⟩

end VizingDet.Prog
