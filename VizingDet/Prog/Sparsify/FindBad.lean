module

public import VizingDet.Prog.Sparsify.Common

/-!
# Sparsify-Types iteration, part 1: choosing `k*` and finding `ℬ_{k*}` (Section 5.4)

Implements the first half of one iteration of Algorithm 4 (`amplify.tex:150-152`, Section 5.4
"Finding `k`-Bad U-Fans") in `O(1)` extra space beyond the `m`-word `badFlag` array:

* `spPickK`: chooses `k* ∈ argmin_{k ∈ [1, η]} |Û_k|` in `O(η · |U| + η + 1)` time (`MeetsPriv`)
  without allocating a counter array (see `README.md`, "Space").
* `spCheckTargetMark`: performs the far-endpoint `Find-U-Fan_𝒰(y, c_out)` lookup, checks
  `¬ IsSocial` and `targetBlockAt = ℓ_in`, and sets `badFlag[fid] := 1` in `O(1)` oracle time.
* `spMarkBadWalk`: walks a single `k*`-relevant `{c, C_p(j)}`-alternating path from `x` via
  `subAltPathWalk` and marks any discovered bad u-fan via `spCheckTargetMark`.
* `spMarkBadInK` and `spMarkBadVertex`: walk all `p ∈ relevantPartnerBlocks η k* (colorBlockIdx μ η c)`
  from `(x, c)` and mark every discovered bad u-fan (`2η - 2` walks if `c ∈ 𝒞_{k*}`, `2` walks
  otherwise).
* `spFindBad`: scans active u-fans, marks all social u-fans `Û` in `badFlag`, and runs
  `spMarkBadVertex` on all 3 vertices of each `f' ∈ Û`, computing `findBadUFans = badUFans`
  in `O(findBadSteps G μ η χ U k* + 1)` oracle steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Pure helpers for `badFlag`, `targetBlockAt`, and 3-vertex sums -/

private lemma pairBlockOfColor_eq_div_two_mul (r c : ℕ) :
    (c - 1) / (2 * r) + 1 = pairBlockOfColor r c := by
  unfold pairBlockOfColor
  rw [Nat.mul_comm 2 r, Nat.div_div_eq_div_mul]

/-- The subset of `U` whose active slot IDs are marked nonzero in `badL`. -/
def markedUFans (m : ℕ) (U : Finset (UFan3 ℕ ℕ)) (idMap : ℕ → Option (UFan3 ℕ ℕ))
    (badL : List ℕ) : Finset (UFan3 ℕ ℕ) :=
  U.filter fun f => ∃ id < m, idMap id = some f ∧ badL.getD id 0 ≠ 0

/-- Only active slot IDs may be nonzero in `badL` (so clearing active IDs restores all-zero). -/
def BadFlagActiveOnly (m : ℕ) (idMap : ℕ → Option (UFan3 ℕ ℕ)) (badL : List ℕ) : Prop :=
  badL.length = m ∧ ∀ id < m, idMap id = none → badL.getD id 0 = 0

private lemma markedUFans_replicate_zero (m : ℕ) (U : Finset (UFan3 ℕ ℕ))
    (idMap : ℕ → Option (UFan3 ℕ ℕ)) :
    markedUFans m U idMap (List.replicate m 0) = ∅ := by
  ext f
  simp only [markedUFans, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_exists]
  intro _ id hid _
  rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_replicate]
  simp

private lemma badFlagActiveOnly_replicate_zero (m : ℕ) (idMap : ℕ → Option (UFan3 ℕ ℕ)) :
    BadFlagActiveOnly m idMap (List.replicate m 0) :=
  ⟨List.length_replicate, fun id hid _ => by
    rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_replicate]⟩

private lemma markedUFans_set_one {m : ℕ} {U : Finset (UFan3 ℕ ℕ)}
    {idMap : ℕ → Option (UFan3 ℕ ℕ)} {badL : List ℕ} {id : ℕ} {f0 : UFan3 ℕ ℕ}
    (hlen : badL.length = m) (hid : id < m) (hf0U : f0 ∈ U) (hslot : idMap id = some f0) :
    markedUFans m U idMap (badL.set id 1) = markedUFans m U idMap badL ∪ {f0} := by
  ext f
  simp only [markedUFans, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
  constructor
  · rintro ⟨hfU, j, hj, hjs, hnz⟩
    by_cases hji : j = id
    · subst hji; rw [hslot] at hjs; cases hjs; exact Or.inr rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji),
        ← List.getD_eq_getElem?_getD] at hnz
      exact Or.inl ⟨hfU, j, hj, hjs, hnz⟩
  · rintro (⟨hfU, j, hj, hjs, hnz⟩ | rfl)
    · refine ⟨hfU, j, hj, hjs, ?_⟩
      by_cases hji : j = id
      · subst hji; rw [List.getD_eq_getElem _ 0 (by simp [hlen]; omega), List.getElem_set_self]; omega
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji),
          ← List.getD_eq_getElem?_getD]; exact hnz
    · refine ⟨hf0U, id, hid, hslot, ?_⟩
      rw [List.getD_eq_getElem _ 0 (by simp [hlen]; omega), List.getElem_set_self]; omega

private lemma badFlagActiveOnly_set {m : ℕ} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {badL : List ℕ}
    {id : ℕ} {f0 : UFan3 ℕ ℕ} (hact : BadFlagActiveOnly m idMap badL)
    (hslot : idMap id = some f0) :
    BadFlagActiveOnly m idMap (badL.set id 1) := by
  refine ⟨by simp [hact.1], fun j hj hnone => ?_⟩
  have hji : j ≠ id := by rintro rfl; rw [hslot] at hnone; cases hnone
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hji), ← List.getD_eq_getElem?_getD]
  exact hact.2 j hj hnone

/-- Per-vertex walk edge-length sum in `socialWalkCost`. -/
noncomputable def vertexWalkCost (G : EdgeGraph ℕ ℕ) (μ η : ℕ) (χ : ℕ → Option ℕ) (k : ℕ)
    (x c : ℕ) : ℕ :=
  ∑ p ∈ relevantPartnerBlocks η k (colorBlockIdx μ η c),
    (G.maxAltPath μ χ c (blockColor μ η p (colorBlockOffset μ η c)) x).length

/-- Per-vertex walk count in `socialWalkCount`. -/
def vertexWalkCount (μ η k c : ℕ) : ℕ :=
  (relevantPartnerBlocks η k (colorBlockIdx μ η c)).card

/-- Per-vertex discovered bad u-fans in `badUFansForSocial`. -/
noncomputable def vertexBadUFans (G : EdgeGraph ℕ ℕ) (μ η : ℕ) (χ : ℕ → Option ℕ)
    (U : Finset (UFan3 ℕ ℕ)) (k x c : ℕ) : Finset (UFan3 ℕ ℕ) :=
  (relevantPartnerBlocks η k (colorBlockIdx μ η c)).biUnion fun p =>
    socialWalkCandidate G μ η χ U k x c p

private lemma badUFansForSocial_eq_three {G : EdgeGraph ℕ ℕ} {μ η k : ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UFan3 ℕ ℕ)} {f : UFan3 ℕ ℕ}
    (huf : IsUFan G μ χ f) :
    badUFansForSocial G μ η χ U k f =
      vertexBadUFans G μ η χ U k f.center f.colorCenter ∪
      vertexBadUFans G μ η χ U k f.leaf₁ f.colorLeaf₁ ∪
      vertexBadUFans G μ η χ U k f.leaf₂ f.colorLeaf₁ := by
  unfold badUFansForSocial vertexBadUFans
  have h1 := huf.center_ne_leaf₁
  have h2 := huf.center_ne_leaf₂
  have h3 := huf.leaf₁_ne_leaf₂
  have hcl : f.colorLeaf₂ = f.colorLeaf₁ := huf.colorLeaf₁_eq_leaf₂.symm
  simp only [UFan3.vertices, Finset.biUnion_insert, Finset.singleton_biUnion,
    UFan3.colorAt, ↓reduceIte, h1.symm, h2.symm, h3.symm, hcl]
  ac_rfl

private lemma vertexWalkCost_sum_three {G : EdgeGraph ℕ ℕ} {μ η k : ℕ}
    {χ : ℕ → Option ℕ} {f : UFan3 ℕ ℕ} (huf : IsUFan G μ χ f) :
    (∑ x ∈ f.vertices, match f.colorAt x with
      | none => 0
      | some c => ∑ p ∈ relevantPartnerBlocks η k (colorBlockIdx μ η c),
          (G.maxAltPath μ χ c (blockColor μ η p (colorBlockOffset μ η c)) x).length) =
      vertexWalkCost G μ η χ k f.center f.colorCenter +
      vertexWalkCost G μ η χ k f.leaf₁ f.colorLeaf₁ +
      vertexWalkCost G μ η χ k f.leaf₂ f.colorLeaf₁ := by
  unfold vertexWalkCost
  have h1 := huf.center_ne_leaf₁
  have h2 := huf.center_ne_leaf₂
  have h3 := huf.leaf₁_ne_leaf₂
  have hcl : f.colorLeaf₂ = f.colorLeaf₁ := huf.colorLeaf₁_eq_leaf₂.symm
  have hm1 : f.center ∉ ({f.leaf₁, f.leaf₂} : Finset ℕ) := by simp [h1, h2]
  have hm2 : f.leaf₁ ∉ ({f.leaf₂} : Finset ℕ) := by simp [h3]
  simp only [UFan3.vertices, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton,
    UFan3.colorAt, ↓reduceIte, h1.symm, h2.symm, h3.symm, hcl]
  omega

private lemma vertexWalkCount_sum_three {G : EdgeGraph ℕ ℕ} {μ η k : ℕ}
    {χ : ℕ → Option ℕ} {f : UFan3 ℕ ℕ} (huf : IsUFan G μ χ f) :
    (∑ x ∈ f.vertices, match f.colorAt x with
      | none => 0
      | some c => (relevantPartnerBlocks η k (colorBlockIdx μ η c)).card) =
      vertexWalkCount μ η k f.colorCenter +
      vertexWalkCount μ η k f.colorLeaf₁ +
      vertexWalkCount μ η k f.colorLeaf₁ := by
  unfold vertexWalkCount
  have h1 := huf.center_ne_leaf₁
  have h2 := huf.center_ne_leaf₂
  have h3 := huf.leaf₁_ne_leaf₂
  have hcl : f.colorLeaf₂ = f.colorLeaf₁ := huf.colorLeaf₁_eq_leaf₂.symm
  have hm1 : f.center ∉ ({f.leaf₁, f.leaf₂} : Finset ℕ) := by simp [h1, h2]
  have hm2 : f.leaf₁ ∉ ({f.leaf₂} : Finset ℕ) := by simp [h3]
  simp only [UFan3.vertices, Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton,
    UFan3.colorAt, ↓reduceIte, h1.symm, h2.symm, h3.symm, hcl]
  omega

private lemma targetBlockAt_branch_eq {μ η k : ℕ} {f : UFan3 ℕ ℕ} {y : ℕ}
    (hne : colorBlockIdx μ η f.colorCenter ≠ colorBlockIdx μ η f.colorLeaf₁) :
    let iu := colorBlockIdx μ η f.colorCenter
    let iv := colorBlockIdx μ η f.colorLeaf₁
    let iMin := if iu < iv then iu else iv
    let iMax := if iu < iv then iv else iu
    let lLo := if iMin = 2 * k ∨ iMax = 2 * k - 1 then 2 * k else 2 * k - 1
    let lHi := if iMin = 2 * k ∨ iMax = 2 * k - 1 then 2 * k - 1 else 2 * k
    let lu := if iu < iv then lLo else lHi
    let lv := if iu < iv then lHi else lLo
    (if y = f.center then lu else lv) = targetBlockAt μ η k f y := by
  dsimp only [targetBlockAt, targetBlocks, targetBlocksOrdered]
  by_cases hlt : colorBlockIdx μ η f.colorCenter < colorBlockIdx μ η f.colorLeaf₁
  · have hle : colorBlockIdx μ η f.colorCenter ≤ colorBlockIdx μ η f.colorLeaf₁ := le_of_lt hlt
    have hmin : min (colorBlockIdx μ η f.colorCenter) (colorBlockIdx μ η f.colorLeaf₁) =
        colorBlockIdx μ η f.colorCenter := min_eq_left hle
    have hmax : max (colorBlockIdx μ η f.colorCenter) (colorBlockIdx μ η f.colorLeaf₁) =
        colorBlockIdx μ η f.colorLeaf₁ := max_eq_right hle
    simp only [hlt, hle, hmin, hmax, ↓reduceIte]
    split_ifs <;> rfl
  · have hgt : colorBlockIdx μ η f.colorLeaf₁ < colorBlockIdx μ η f.colorCenter := by omega
    have hnle : ¬ (colorBlockIdx μ η f.colorCenter ≤ colorBlockIdx μ η f.colorLeaf₁) := by omega
    have hmin : min (colorBlockIdx μ η f.colorCenter) (colorBlockIdx μ η f.colorLeaf₁) =
        colorBlockIdx μ η f.colorLeaf₁ := min_eq_right (le_of_lt hgt)
    have hmax : max (colorBlockIdx μ η f.colorCenter) (colorBlockIdx μ η f.colorLeaf₁) =
        colorBlockIdx μ η f.colorCenter := max_eq_left (le_of_lt hgt)
    simp only [hlt, hnle, hmin, hmax, ↓reduceIte]
    split_ifs <;> rfl

/-! ### Procedure 1: `spPickK` (`O(1)`-space argmin over `k ∈ [1, η]`) -/

/-- Choose `k* ∈ argmin_{k ∈ [1, η]} |Û_k|` via an `O(1)`-space nested scan over `k ∈ [1, η]`
and active IDs `ids[0..sz-1]` (`MeetsPriv`). -/
wram_def spPickK (fReadRec : ℕ) (uH, r, eta, ids, sz, recBuf) {
  bestK := 1
  bestCnt := sz + 1
  r2 := 2 * r
  for kIdx in 0 .. eta {
    k := kIdx + 1
    cnt := 0
    for t in 0 .. sz {
      id := mem[ids + t]
      lv := fReadRec(uH, id, recBuf)
      cu := mem[recBuf + 6]
      cv := mem[recBuf + 7]
      pu := (cu - 1) / r2 + 1
      pv := (cv - 1) / r2 + 1
      if pu == k {
        if pv == k {
          cnt := cnt + 1
        }
      }
    }
    if cnt < bestCnt {
      bestCnt := cnt
      bestK := k
    }
  }
  return bestK
}

/-- Specification of `spPickK`. -/
def spPickKSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × DictState × ℕ × List ℕ × List ℕ) where
  pre := fun (uCfg, G, χ, U, idMap, ds, η, idsL, recL0) args =>
    ⨆ (uH : ℕ) (ids : ℕ) (recBuf : ℕ),
      ⌜args = [uH, blockSize uCfg.μ η, η, ids, U.card, recBuf] ∧
        1 ≤ η ∧ 2 * η ≤ uCfg.μ ∧
        IsSeparableUFans G uCfg.μ χ U ∧
        TypesInActive uCfg.μ η U ∧
        idsL.Nodup ∧ idsL.toFinset = ufan3IdSet uCfg.m idMap ∧
        recL0.length = 9⌝ *
      ufan3DS w uH uCfg G U idMap ds * Assn.list ids idsL * Assn.list recBuf recL0
  post := fun (uCfg, G, _, U, idMap, ds, η, idsL, _) args kStar =>
    ⨆ (uH : ℕ) (ids : ℕ) (recBuf : ℕ) (recL : List ℕ),
      ⌜args = [uH, blockSize uCfg.μ η, η, ids, U.card, recBuf] ∧
        kStar ∈ Finset.Icc 1 η ∧
        (∀ k ∈ Finset.Icc 1 η,
          (socialUFansAt uCfg.μ η kStar U).card ≤ (socialUFansAt uCfg.μ η k U).card) ∧
        recL.length = 9⌝ *
      ufan3DS w uH uCfg G U idMap ds * Assn.list ids idsL * Assn.list recBuf recL

private structure PickKOuterInv (uCfg : UFan3Cfg) (η : ℕ) (U : Finset (UFan3 ℕ ℕ))
    (kIdx bestKv bestCntv : ℕ) (recL : List ℕ) : Prop where
  kIdx_le : kIdx ≤ η
  bestK_mem : bestKv ∈ Finset.Icc 1 η
  bestCnt_eq : (kIdx = 0 ∧ bestCntv = U.card + 1) ∨
    (0 < kIdx ∧ bestCntv = (socialUFansAt uCfg.μ η bestKv U).card)
  best_min : ∀ k, 1 ≤ k → k ≤ kIdx → bestCntv ≤ (socialUFansAt uCfg.μ η k U).card
  rec_len : recL.length = 9

theorem spPickK_meetsPriv {w : ℕ} {p : Program} {f fReadRec : ℕ} (hw : 8 < 2 ^ w)
    (hp : p.procs[f]? = some (spPickK fReadRec))
    (hReadRec : MeetsPriv w p fReadRec ((u3ReadRecSpec w).withCost fun _ _ => 135)) :
    MeetsPriv w p f ((spPickKSpec w).withCost fun x _ =>
      let (_, _, _, U, _, _, η, _, _) := x
      220 * η * U.card + 60 * η + 40) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hRead := hReadRec isPriv
  sep_enter ⟨uCfg, G, χ, U, idMap, ds, η, idsL, recL0⟩ with
    hη hμ hU hAct hidsNd hidsFin hrecL0
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hI := h; have hW := h_1
  sep_apply ufan3DS_intro hI hW
  have hE := hI.edges_eq
  have hidsLen : idsL.length = U.card := ids_length_eq_card hI.card_idSet_eq hidsNd hidsFin
  have h2U : 2 * U.card ≤ uCfg.m := by
    have := hU.toIsSeparable.two_mul_card_le_edges; rw [hE, Finset.card_range] at this; exact this
  have hsz1_w : U.card + 1 < 2 ^ w := by have := hW.rec_lt; omega
  have hr_pos : 0 < blockSize uCfg.μ η := blockSize_pos hη hμ
  have h2r_le : 2 * blockSize uCfg.μ η ≤ uCfg.μ := by
    have h1 : 2 * η * blockSize uCfg.μ η ≤ uCfg.μ := Nat.mul_div_le uCfg.μ (2 * η)
    have h2 : 2 * blockSize uCfg.μ η ≤ 2 * η * blockSize uCfg.μ η :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have h2r_w : 2 * blockSize uCfg.μ η < 2 ^ w := by have := hW.μ_lt; omega
  have h2r_pos : 0 < 2 * blockSize uCfg.μ η := by omega
  sep_step; sep_step; subst hbestCnt; sep_step
  -- Outer loop: `kIdx in 0 .. η`
  sep_for
    (fun kIdx (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) =>
      let (bk, bc, kv, cntv, tv, idv, lvv, cuv, cvv, puv, pvv, rL) := st
      ⟨[uH, blockSize uCfg.μ η, η, ids, U.card, recBuf,
        bk, bc, 2 * blockSize uCfg.μ η, kIdx, kv, cntv, tv, idv, lvv, cuv, cvv, puv, pvv],
       (),
       PickKOuterInv uCfg η U kIdx bk bc rL,
       (220 * U.card + 45) * (η - kIdx) + 10,
       [ufan3DS w uH uCfg G U idMap ds, Assn.list ids idsL, Assn.list recBuf rL]⟩)
    with ⟨bk, bc, kv, cntv, tv, idv, lvv, cuv, cvv, puv, pvv, rL⟩
  · have hk_w : kIdx + 1 < 2 ^ w := by have := hW.μ_lt; omega
    have hk_mem : kIdx + 1 ∈ Finset.Icc 1 η := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    sep_step; sep_step
    -- Inner loop: count `|socialUFansAt μ η (kIdx + 1) U|` across `ids[0..U.card-1]`
    sep_for
      (fun t (ist : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) =>
        let (cvIn, idIn, lvIn, cuIn, cv2In, puIn, pvIn, rIn) := ist
        ⟨[uH, blockSize uCfg.μ η, η, ids, U.card, recBuf,
          bk, bc, 2 * blockSize uCfg.μ η, kIdx, kIdx + 1, cvIn,
          t, idIn, lvIn, cuIn, cv2In, puIn, pvIn],
         (),
         t ≤ U.card ∧ rIn.length = 9 ∧
           cvIn = (idsL.take t).countP (fun id => match idMap id with
             | some f => decide (f ∈ socialUFansAt uCfg.μ η (kIdx + 1) U)
             | none => false),
         200 * (U.card - t) + (220 * U.card + 45) * (η - (kIdx + 1)) + 30,
         [ufan3DS w uH uCfg G U idMap ds, Assn.list ids idsL, Assn.list recBuf rIn]⟩)
      with ⟨cvIn, idIn, lvIn, cuIn, cv2In, puIn, pvIn, rIn⟩
    · have ht_ids : t < idsL.length := by omega
      obtain ⟨hid_lt_m, f0, hslot⟩ := ids_mem_spec hidsFin (List.getElem_mem ht_ids)
      have hf0U : f0 ∈ U := hI.id_mem_U _ _ hslot
      have huf0 : IsUFan G uCfg.μ χ f0 := hU.mem_ufan f0 hf0U
      have hcu1 : 1 ≤ f0.colorCenter := (EdgeGraph.mem_miss.mp huf0.colorCenter_miss).1.1
      have hcv1 : 1 ≤ f0.colorLeaf₁ := (EdgeGraph.mem_miss.mp huf0.colorLeaf₁_miss).1.1
      have hcuμ : f0.colorCenter ≤ uCfg.μ := (EdgeGraph.mem_miss.mp huf0.colorCenter_miss).1.2
      have hcvμ : f0.colorLeaf₁ ≤ uCfg.μ := (EdgeGraph.mem_miss.mp huf0.colorLeaf₁_miss).1.2
      have hpu_w : (f0.colorCenter - 1) / (2 * blockSize uCfg.μ η) + 1 < 2 ^ w := by
        have : (f0.colorCenter - 1) / (2 * blockSize uCfg.μ η) ≤ f0.colorCenter - 1 := Nat.div_le_self _ _
        have := hW.μ_lt; omega
      have hpv_w : (f0.colorLeaf₁ - 1) / (2 * blockSize uCfg.μ η) + 1 < 2 ^ w := by
        have : (f0.colorLeaf₁ - 1) / (2 * blockSize uCfg.μ η) ≤ f0.colorLeaf₁ - 1 := Nat.div_le_self _ _
        have := hW.μ_lt; omega
      have hcnt_le_t : cvIn ≤ t := by
        rw [hinv_1_2]
        calc (idsL.take t).countP _ ≤ (idsL.take t).length := List.countP_le_length
          _ ≤ t := by simp
      have hcnt1_w : cvIn + 1 < 2 ^ w := by omega
      have hmem_iff : f0 ∈ socialUFansAt uCfg.μ η (kIdx + 1) U ↔
          (f0.colorCenter - 1) / (2 * blockSize uCfg.μ η) + 1 = kIdx + 1 ∧
          (f0.colorLeaf₁ - 1) / (2 * blockSize uCfg.μ η) + 1 = kIdx + 1 := by
        rw [pairBlockOfColor_eq_div_two_mul, pairBlockOfColor_eq_div_two_mul]
        exact mem_socialUFansAt_iff_pairBlock hη hμ hk_mem hU hAct hf0U
      have hrec_eq : ufan3Record (some f0) =
          [1, f0.center, f0.leaf₁, f0.leaf₂, f0.edge₁, f0.edge₂,
           f0.colorCenter, f0.colorLeaf₁, f0.colorLeaf₂] := rfl
      sep_step
      sep_step from (uCfg, G, U, idMap, ds, rIn)
      rw [hslot]
      sep_step; simp only [hrec_eq] at hcu; subst hcu
      sep_step; simp only [hrec_eq] at hcv; subst hcv
      sep_step; subst hpu
      sep_step; subst hpv
      sep_step
      · sep_step
        · -- Both `pu = k` and `pv = k`: `f0 ∈ socialUFansAt`
          have hmem : f0 ∈ socialUFansAt uCfg.μ η (kIdx + 1) U :=
            hmem_iff.mpr ⟨hcond, hcond_1⟩
          sep_run
          rw [countP_take_succ _ ht_ids, hslot, hinv_1_2]; simp [hmem]
        · -- `pu = k` but `pv ≠ k`: `f0 ∉ socialUFansAt`
          have hnmem : f0 ∉ socialUFansAt uCfg.μ η (kIdx + 1) U := fun hm =>
            hcond_1 (hmem_iff.mp hm).2
          sep_run
          rw [countP_take_succ _ ht_ids, hslot, hinv_1_2]; simp [hnmem]
      · -- `pu ≠ k`: `f0 ∉ socialUFansAt`
        have hnmem : f0 ∉ socialUFansAt uCfg.μ η (kIdx + 1) U := fun hm =>
          hcond (hmem_iff.mp hm).1
        sep_run
        rw [countP_take_succ _ ht_ids, hslot, hinv_1_2]; simp [hnmem]
    · -- Inner loop exit: `cvIn = (socialUFansAt μ η (kIdx + 1) U).card`
      have hsub_soc : socialUFansAt uCfg.μ η (kIdx + 1) U ⊆ U := by
        intro f hf
        unfold socialUFansAt ufansOfBlockPair at hf
        simp only [Finset.mem_union, Finset.mem_filter] at hf
        rcases hf with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
      have hUmem : ∀ f ∈ U, ∃ id < uCfg.m, idMap id = some f := fun f hfU => by
        obtain ⟨id, hid_lt, hslot⟩ := hI.U_mem_id f hfU
        exact ⟨id, by have := hI.fresh_le; omega, hslot⟩
      have hcnt_eq : cvIn = (socialUFansAt uCfg.μ η (kIdx + 1) U).card := by
        rw [hinv_1_2, ← hidsLen, List.take_length]
        have hbij := count_ids_eq_card_filter hidsNd hidsFin hI.id_mem_U hUmem hI.id_inj
          (P := fun f => f ∈ socialUFansAt uCfg.μ η (kIdx + 1) U)
        refine Eq.trans ?_ (congrArg Finset.card (by
          ext f; simp only [Finset.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
          exact fun hm => hsub_soc hm :
          U.filter (fun f => decide (f ∈ socialUFansAt uCfg.μ η (kIdx + 1) U) = true) =
            socialUFansAt uCfg.μ η (kIdx + 1) U))
        convert hbij using 2
        funext id; cases idMap id <;> simp
      sep_step
      · -- `cvIn < bc`: update `(bestCnt, bestK) := (cvIn, kIdx + 1)`
        sep_run
        exact {
          kIdx_le := by omega
          bestK_mem := hk_mem
          bestCnt_eq := Or.inr ⟨by omega, hcnt_eq⟩
          best_min := fun k hk1 hk2 => by
            by_cases hkeq : k = kIdx + 1
            · subst hkeq; omega
            · have := hinv.best_min k hk1 (by omega); omega
          rec_len := hinv_1_1
        }
      · -- `bc ≤ cvIn`: keep `(bestCnt, bestK)`
        have hbc_lt_card : bc ≤ U.card := by
          have hle_U : (socialUFansAt uCfg.μ η (kIdx + 1) U).card ≤ U.card :=
            Finset.card_le_card hsub_soc
          omega
        have hbc_eq : bc = (socialUFansAt uCfg.μ η bk U).card := by
          rcases hinv.bestCnt_eq with ⟨_, h0⟩ | ⟨_, heq⟩
          · omega
          · exact heq
        sep_run
        exact {
          kIdx_le := by omega
          bestK_mem := hinv.bestK_mem
          bestCnt_eq := Or.inr ⟨by omega, hbc_eq⟩
          best_min := fun k hk1 hk2 => by
            by_cases hkeq : k = kIdx + 1
            · subst hkeq; omega
            · exact hinv.best_min k hk1 (by omega)
          rec_len := hinv_1_1
        }
    · -- Inner loop entry
      have hrlen := hinv.rec_len
      simp [hrlen]
  · -- Outer loop exit: `kIdx = η`
    have hbk_mem := hinv.bestK_mem
    have hbc_eq : bc = (socialUFansAt uCfg.μ η bk U).card := by
      rcases hinv.bestCnt_eq with ⟨h0, _⟩ | ⟨_, heq⟩
      · omega
      · exact heq
    have hmin : ∀ k ∈ Finset.Icc 1 η,
        (socialUFansAt uCfg.μ η bk U).card ≤ (socialUFansAt uCfg.μ η k U).card := fun k hk => by
      have hk_b := Finset.mem_Icc.mp hk
      rw [← hbc_eq]; exact hinv.best_min k hk_b.1 hk_b.2
    have hrlen := hinv.rec_len
    sep_run
  · -- Outer loop entry
    exact {
      kIdx_le := Nat.zero_le _
      bestK_mem := Finset.mem_Icc.mpr ⟨le_rfl, hη⟩
      bestCnt_eq := Or.inl ⟨rfl, rfl⟩
      best_min := fun _ h1 h2 => by omega
      rec_len := hrecL0
    }

/-! ### Procedure 2: `spCheckTargetMark` (`O(1)` far-endpoint check & mark) -/

/-- Pure helper computing the target block index of vertex `y` in a non-social u-fan with
center `u` and distinct block indices `iu ≠ iv`. -/
wram_def spTargetBlock (iu, iv, kStar, y, u) {
  k1 := 2 * kStar - 1
  k2 := 2 * kStar
  if iu < iv {
    if iu == k2 {
      if y == u { return k2 } else { return k1 }
    } else {
      if iv == k1 {
        if y == u { return k2 } else { return k1 }
      } else {
        if y == u { return k1 } else { return k2 }
      }
    }
  } else {
    if iv == k2 {
      if y == u { return k1 } else { return k2 }
    } else {
      if iu == k1 {
        if y == u { return k1 } else { return k2 }
      } else {
        if y == u { return k2 } else { return k1 }
      }
    }
  }
}

/-- Specification of `spTargetBlock`. -/
def spTargetBlockSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (iu, iv, kStar, y, u) args =>
    ⌜args = [iu, iv, kStar, y, u] ∧ 1 ≤ kStar ∧ 2 * kStar < 2 ^ w ∧ iu ≠ iv⌝
  post := fun (iu, iv, kStar, y, u) args r =>
    let iMin := if iu < iv then iu else iv
    let iMax := if iu < iv then iv else iu
    let lLo := if iMin = 2 * kStar ∨ iMax = 2 * kStar - 1 then 2 * kStar else 2 * kStar - 1
    let lHi := if iMin = 2 * kStar ∨ iMax = 2 * kStar - 1 then 2 * kStar - 1 else 2 * kStar
    let lu := if iu < iv then lLo else lHi
    let lv := if iu < iv then lHi else lLo
    ⌜args = [iu, iv, kStar, y, u] ∧ r = (if y = u then lu else lv)⌝

theorem spTargetBlock_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 8 < 2 ^ w)
    (hp : p.procs[f]? = some spTargetBlock) :
    MeetsPriv w p f ((spTargetBlockSpec w).withCost fun _ _ => 40) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := by simp [Oracle.priv]
  sep_enter ⟨iu, iv, kStar, y, u⟩ with hk1 hk2w hne
  sep_words
  sep_run
  all_goals (split_ifs <;> omega)

/-- Far-endpoint lookup and check for `socialWalkCandidate`: queries `Find-U-Fan_𝒰(y, cOut)`,
checks `¬ IsSocial` and `targetBlockAt = lIn`, and sets `badFlag[fid] := 1`. -/
wram_def spCheckTargetMark (fFindUFan fReadRec fTargetBlock : ℕ)
    (uH, r, kStar, y, cOut, lIn, badFlag, recBuf) {
  res := fFindUFan(uH, y, cOut)
  if res == 0 {
    return 0
  }
  fid := res - 1
  lv := fReadRec(uH, fid, recBuf)
  u := mem[recBuf + 1]
  cu := mem[recBuf + 6]
  cv := mem[recBuf + 7]
  r2 := 2 * r
  pu := (cu - 1) / r2 + 1
  pv := (cv - 1) / r2 + 1
  if pu == pv {
    return 0
  }
  iu := (cu - 1) / r + 1
  iv := (cv - 1) / r + 1
  tgt := fTargetBlock(iu, iv, kStar, y, u)
  if tgt == lIn {
    mem[badFlag + fid] := 1
  }
  return 0
}

/-- Specification of `spCheckTargetMark`. -/
def spCheckTargetMarkSpec (w : ℕ) :
    OSpec DictState (UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (uCfg, G, χ, U, idMap, η, kStar, y, cOut, lIn, badL, recL0) args ds =>
    ⨆ (uH : ℕ) (badFlag : ℕ) (recBuf : ℕ),
      ⌜args = [uH, blockSize uCfg.μ η, kStar, y, cOut, lIn, badFlag, recBuf] ∧
        1 ≤ η ∧ 2 * η ≤ uCfg.μ ∧ kStar ∈ Finset.Icc 1 η ∧
        IsSeparableUFans G uCfg.μ χ U ∧ TypesInActive uCfg.μ η U ∧
        y < uCfg.n ∧ cOut < 2 ^ w ∧
        BadFlagActiveOnly uCfg.m idMap badL ∧ recL0.length = 9⌝ *
      ufan3DS w uH uCfg G U idMap ds * Assn.list badFlag badL * Assn.list recBuf recL0
  post := fun (uCfg, G, _, U, idMap, η, kStar, y, cOut, lIn, badL, _) args ds r ds' =>
    ⨆ (uH : ℕ) (badFlag : ℕ) (recBuf : ℕ) (badL' : List ℕ) (recL : List ℕ),
      let cand := match findUFan U y cOut with
        | none => (∅ : Finset (UFan3 ℕ ℕ))
        | some f => if ¬ IsSocial uCfg.μ η f ∧ targetBlockAt uCfg.μ η kStar f y = lIn then {f} else ∅
      ⌜args = [uH, blockSize uCfg.μ η, kStar, y, cOut, lIn, badFlag, recBuf] ∧
        r = 0 ∧ ds' = ds ∧
        BadFlagActiveOnly uCfg.m idMap badL' ∧ recL.length = 9 ∧
        markedUFans uCfg.m U idMap badL' = markedUFans uCfg.m U idMap badL ∪ cand⌝ *
      ufan3DS w uH uCfg G U idMap ds * Assn.list badFlag badL' * Assn.list recBuf recL

theorem spCheckTargetMark_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fFindUFan fReadRec fTargetBlock : ℕ} (hw : 8 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (spCheckTargetMark fFindUFan fReadRec fTargetBlock)) (isPriv : ℕ → Bool)
    (hFindUFan : OMeets (rdictOracle w dp isPriv) w p fFindUFan
      ((u3FindUFanSpec w).withCost fun _ _ => 55))
    (hReadRec : OMeets (rdictOracle w dp isPriv) w p fReadRec
      (((u3ReadRecSpec w).withCost fun _ _ => 135).toOSpec DictState))
    (hTargetBlock : OMeets (rdictOracle w dp isPriv) w p fTargetBlock
      (((spTargetBlockSpec w).withCost fun _ _ => 40).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((spCheckTargetMarkSpec w).withCost fun _ _ => 380) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨uCfg, G, χ, U, idMap, η, kStar, y, cOut, lIn, badL, recL0⟩ with
    hη hμ hk hU hAct hy hcOut hbadAct hrecL0
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hI := h; have hW := h_1
  sep_apply ufan3DS_intro hI hW
  have hk_b := Finset.mem_Icc.mp hk
  have hr_pos : 0 < blockSize uCfg.μ η := blockSize_pos hη hμ
  have h2r_le : 2 * blockSize uCfg.μ η ≤ uCfg.μ := by
    have h1 : 2 * η * blockSize uCfg.μ η ≤ uCfg.μ := Nat.mul_div_le uCfg.μ (2 * η)
    have h2 : 2 * blockSize uCfg.μ η ≤ 2 * η * blockSize uCfg.μ η :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have h2r_w : 2 * blockSize uCfg.μ η < 2 ^ w := by have := hW.μ_lt; omega
  have h2r_pos : 0 < 2 * blockSize uCfg.μ η := by omega
  have h2k_w : 2 * kStar < 2 ^ w := by have := hW.μ_lt; omega
  sep_step from (uCfg, G, U, idMap) with hfind hzero hsome
  sep_step
  · -- `res == 0`: `findUFan U y cOut = none`
    have hnone : findUFan U y cOut = none := by
      have hnone_all := hzero.mp hcond
      have hfs := findUFan_spec U y cOut
      rcases hopt : findUFan U y cOut with _ | f0
      · rfl
      · exfalso
        have hmem := hfs.1 f0 hopt
        exact hnone_all f0 hmem.1 hmem.2
    sep_run
  · -- `res > 0`: `res = fid + 1` with `idMap fid = some f0` and `findUFan U y cOut = some f0`
    obtain ⟨hfid_lt, f0, hslot, hcol_f0⟩ := (hsome (res - 1)).mp (by omega)
    have hf0U : f0 ∈ U := hI.id_mem_U _ _ hslot
    have hfind_eq : findUFan U y cOut = some f0 := by
      have hfs := findUFan_spec U y cOut
      rcases hopt : findUFan U y cOut with _ | f1
      · exact absurd hcol_f0 (hfs.2 hopt f0 hf0U)
      · have hmem1 := hfs.1 f1 hopt
        have heq := hU.toIsSeparable.color_inj y f1 hmem1.1 f0 hf0U cOut hmem1.2 hcol_f0
        rw [heq]
    have huf0 : IsUFan G uCfg.μ χ f0 := hU.mem_ufan f0 hf0U
    have hcu1 : 1 ≤ f0.colorCenter := (EdgeGraph.mem_miss.mp huf0.colorCenter_miss).1.1
    have hcv1 : 1 ≤ f0.colorLeaf₁ := (EdgeGraph.mem_miss.mp huf0.colorLeaf₁_miss).1.1
    have hcuμ : f0.colorCenter ≤ uCfg.μ := (EdgeGraph.mem_miss.mp huf0.colorCenter_miss).1.2
    have hcvμ : f0.colorLeaf₁ ≤ uCfg.μ := (EdgeGraph.mem_miss.mp huf0.colorLeaf₁_miss).1.2
    have hpu_w : (f0.colorCenter - 1) / (2 * blockSize uCfg.μ η) + 1 < 2 ^ w := by
      have : (f0.colorCenter - 1) / (2 * blockSize uCfg.μ η) ≤ f0.colorCenter - 1 := Nat.div_le_self _ _
      have := hW.μ_lt; omega
    have hpv_w : (f0.colorLeaf₁ - 1) / (2 * blockSize uCfg.μ η) + 1 < 2 ^ w := by
      have : (f0.colorLeaf₁ - 1) / (2 * blockSize uCfg.μ η) ≤ f0.colorLeaf₁ - 1 := Nat.div_le_self _ _
      have := hW.μ_lt; omega
    have hiu_w : (f0.colorCenter - 1) / blockSize uCfg.μ η + 1 < 2 ^ w := by
      have : (f0.colorCenter - 1) / blockSize uCfg.μ η ≤ f0.colorCenter - 1 := Nat.div_le_self _ _
      have := hW.μ_lt; omega
    have hiv_w : (f0.colorLeaf₁ - 1) / blockSize uCfg.μ η + 1 < 2 ^ w := by
      have : (f0.colorLeaf₁ - 1) / blockSize uCfg.μ η ≤ f0.colorLeaf₁ - 1 := Nat.div_le_self _ _
      have := hW.μ_lt; omega
    have hrec_eq : ufan3Record (some f0) =
        [1, f0.center, f0.leaf₁, f0.leaf₂, f0.edge₁, f0.edge₂,
         f0.colorCenter, f0.colorLeaf₁, f0.colorLeaf₂] := rfl
    sep_step; sep_step
    sep_step from (uCfg, G, U, idMap, ds, recL0)
    rw [hslot]
    sep_step; simp only [hrec_eq] at hu; subst hu
    sep_step; simp only [hrec_eq] at hcu; subst hcu
    sep_step; simp only [hrec_eq] at hcv; subst hcv
    sep_step; subst hr2
    sep_step; subst hpu
    sep_step; subst hpv
    have hsoc_iff : IsSocial uCfg.μ η f0 ↔
        (f0.colorCenter - 1) / (2 * blockSize uCfg.μ η) + 1 =
        (f0.colorLeaf₁ - 1) / (2 * blockSize uCfg.μ η) + 1 := by
      rw [pairBlockOfColor_eq_div_two_mul, pairBlockOfColor_eq_div_two_mul]
      exact isSocial_iff_pairBlock_eq hη hμ huf0 (hAct f0 hf0U)
    sep_step
    · -- `pu == pv`: `IsSocial uCfg.μ η f0`, so candidate is `∅`
      have hsoc : IsSocial uCfg.μ η f0 := hsoc_iff.mpr hcond_1
      sep_run
    · -- `pu ≠ pv`: `¬ IsSocial uCfg.μ η f0`
      have hnsoc : ¬ IsSocial uCfg.μ η f0 := fun hs => hcond_1 (hsoc_iff.mp hs)
      have hiu_ne_iv : colorBlockIdx uCfg.μ η f0.colorCenter ≠ colorBlockIdx uCfg.μ η f0.colorLeaf₁ := by
        intro heq
        apply hcond_1
        have h1 : (f0.colorCenter - 1) / (2 * blockSize uCfg.μ η) =
            ((f0.colorCenter - 1) / blockSize uCfg.μ η) / 2 := by
          rw [Nat.mul_comm 2, Nat.div_div_eq_div_mul]
        have h2 : (f0.colorLeaf₁ - 1) / (2 * blockSize uCfg.μ η) =
            ((f0.colorLeaf₁ - 1) / blockSize uCfg.μ η) / 2 := by
          rw [Nat.mul_comm 2, Nat.div_div_eq_div_mul]
        unfold colorBlockIdx at heq
        rw [h1, h2]; omega
      have hbadLen : badL.length = uCfg.m := hbadAct.1
      have hlt_bad : res - 1 < badL.length := by omega
      have htb := targetBlockAt_branch_eq (k := kStar) (y := y) hiu_ne_iv
      sep_step
      sep_step
      sep_step
      sep_step from (colorBlockIdx uCfg.μ η f0.colorCenter, colorBlockIdx uCfg.μ η f0.colorLeaf₁,
        kStar, y, f0.center) with htgt_eq
      subst htgt
      have htgt_val : (let iu := colorBlockIdx uCfg.μ η f0.colorCenter
          let iv := colorBlockIdx uCfg.μ η f0.colorLeaf₁
          let iMin := if iu < iv then iu else iv
          let iMax := if iu < iv then iv else iu
          let lLo := if iMin = 2 * kStar ∨ iMax = 2 * kStar - 1 then 2 * kStar else 2 * kStar - 1
          let lHi := if iMin = 2 * kStar ∨ iMax = 2 * kStar - 1 then 2 * kStar - 1 else 2 * kStar
          let lu := if iu < iv then lLo else lHi
          let lv := if iu < iv then lHi else lLo
          if y = f0.center then lu else lv) = targetBlockAt uCfg.μ η kStar f0 y := htb
      sep_step
      · -- `tgt == lIn`: mark `badFlag[fid] := 1`
        sep_run
        · exact badFlagActiveOnly_set hbadAct hslot
        · rw [hfind_eq, markedUFans_set_one hbadLen hfid_lt hf0U hslot]
          simp only [hnsoc, not_false_eq_true, true_and, ← htgt_val, hcond_2, ↓reduceIte]
      · -- `tgt ≠ lIn`: leave `badFlag` unchanged
        sep_run
        rw [hfind_eq]
        simp only [hnsoc, not_false_eq_true, true_and, ← htgt_val, hcond_2, ↓reduceIte,
          Finset.union_empty]

/-! ### Procedure 3: `spMarkBadWalk` (one `k*`-relevant walk + far-endpoint check) -/

/-- Walk one `k*`-relevant `{c, C_p(j)}`-alternating path from `x` and mark any discovered
`k*`-bad u-fan at its far endpoint (`socialWalkCandidate`). -/
wram_def spMarkBadWalk (fWalk fCheckMark : ℕ)
    (cH, uH, r, kStar, x, c, p, badFlag, recBuf, outBuf) {
  mBlk := (c - 1) / r + 1
  jOff := (c - 1) % r + 1
  c2 := (p - 1) * r + jOff
  y := fWalk(cH, x, c, c2, outBuf)
  k1 := 2 * kStar - 1
  k2 := 2 * kStar
  if mBlk == k1 {
    cOut := c2
    lIn := mBlk
  } else {
    if mBlk == k2 {
      cOut := c2
      lIn := mBlk
    } else {
      cOut := c
      lIn := p
    }
  }
  z := fCheckMark(uH, r, kStar, y, cOut, lIn, badFlag, recBuf)
  return 0
}

/-- Specification of `spMarkBadWalk`. -/
def spMarkBadWalkSpec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) ×
      ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, η, kStar, x, c, p, badL, recL0, v0, v1) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (badFlag : ℕ) (recBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, blockSize uCfg.μ η, kStar, x, c, p, badFlag, recBuf, outBuf] ∧
        SubColUFan3Compat cCfg uCfg ∧
        1 ≤ η ∧ 2 * η ≤ uCfg.μ ∧ kStar ∈ Finset.Icc 1 η ∧
        IsSeparableUFans G uCfg.μ χ U ∧ TypesInActive uCfg.μ η U ∧
        x < uCfg.n ∧ c ∈ Finset.Icc 1 (activeColors uCfg.μ η) ∧
        c ∈ G.miss uCfg.μ χ x ∧
        p ∈ relevantPartnerBlocks η kStar (colorBlockIdx uCfg.μ η c) ∧
        BadFlagActiveOnly uCfg.m idMap badL ∧ recL0.length = 9⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list badFlag badL * Assn.list recBuf recL0 *
      (outBuf ↦ v0) * (outBuf + 1 ↦ v1)
  post := fun (cCfg, uCfg, G, χ, U, idMap, η, kStar, x, c, p, badL, _, _, _) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (badFlag : ℕ) (recBuf : ℕ) (outBuf : ℕ)
      (badL' : List ℕ) (recL : List ℕ) (w0 : ℕ) (w1 : ℕ),
      ⌜args = [cH, uH, blockSize uCfg.μ η, kStar, x, c, p, badFlag, recBuf, outBuf] ∧
        r = 0 ∧ ds' = ds ∧
        BadFlagActiveOnly uCfg.m idMap badL' ∧ recL.length = 9 ∧
        markedUFans uCfg.m U idMap badL' =
          markedUFans uCfg.m U idMap badL ∪ socialWalkCandidate G uCfg.μ η χ U kStar x c p⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list badFlag badL' * Assn.list recBuf recL *
      (outBuf ↦ w0) * (outBuf + 1 ↦ w1)

theorem spMarkBadWalk_omeets {w : ℕ} {dp : RDictProcs} {pProg : Program}
    {f fWalk fCheckMark : ℕ} (hw : 8 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : pProg.procs[f]? = some (spMarkBadWalk fWalk fCheckMark)) (isPriv : ℕ → Bool)
    (hWalk : OMeets (rdictOracle w dp isPriv) w pProg fWalk
      ((subAltPathWalkSpec w).withCost fun x _ =>
        let (cfg, G, χ, x0, a, b, _, _) := x
        150 * (G.maxAltPath cfg.μ χ a b x0).length + 180))
    (hCheckMark : OMeets (rdictOracle w dp isPriv) w pProg fCheckMark
      ((spCheckTargetMarkSpec w).withCost fun _ _ => 380)) :
    OMeets (rdictOracle w dp isPriv) w pProg f
      ((spMarkBadWalkSpec w).withCost fun x _ =>
        let (_, uCfg, G, χ, _, _, η, _, x0, c, pb, _, _, _, _) := x
        150 * (G.maxAltPath uCfg.μ χ c (blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c)) x0).length + 720) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, η, kStar, x, c, pb, badL, recL0, v0, v1⟩ with
    hcompat hη hμ hk hU hAct hx hcAct hcmiss hpb hbadAct hrecL0
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hI := h; have hW := h_1
  sep_apply ufan3DS_intro hI hW
  have hr_pos : 0 < blockSize uCfg.μ η := blockSize_pos hη hμ
  have hact_le : activeColors uCfg.μ η ≤ uCfg.μ := activeColors_le uCfg.μ η
  have hc_b := Finset.mem_Icc.mp hcAct
  have hc_le_μ : c ≤ uCfg.μ := le_trans hc_b.2 hact_le
  have hpb_Icc := Finset.mem_Icc.mp (mem_relevantPartnerBlocks_Icc hk hpb)
  have hk_b := Finset.mem_Icc.mp hk
  have hj_Icc : colorBlockOffset uCfg.μ η c ∈ Finset.Icc 1 (blockSize uCfg.μ η) := by
    unfold colorBlockOffset; rw [Finset.mem_Icc]
    exact ⟨by omega, by have := Nat.mod_lt (c - 1) hr_pos; omega⟩
  have hc2_mem : blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c) ∈ Finset.Icc 1 (activeColors uCfg.μ η) :=
    blockColor_mem_activeColors (Finset.mem_Icc.mpr hpb_Icc) hj_Icc
  have hc2_b := Finset.mem_Icc.mp hc2_mem
  have hc2_le_μ : blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c) ≤ uCfg.μ :=
    le_trans hc2_b.2 hact_le
  have hne_blk : pb ≠ colorBlockIdx uCfg.μ η c := by
    unfold relevantPartnerBlocks at hpb
    split_ifs at hpb with hin
    · have hfilt := (Finset.mem_filter.mp hpb).2
      rcases hin with h1 | h2 <;> omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpb
      push Not at hin
      rcases hpb with rfl | rfl <;> omega
  have hc_ne_c2 : c ≠ blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c) := by
    intro heq
    have hidx := colorBlockIdx_blockColor hpb_Icc.1 hj_Icc
    rw [← heq] at hidx
    exact hne_blk hidx.symm
  have hmBlk_w : (c - 1) / blockSize uCfg.μ η + 1 < 2 ^ w := by
    have : (c - 1) / blockSize uCfg.μ η ≤ c - 1 := Nat.div_le_self _ _
    have := hW.μ_lt; omega
  have hjOff_w : (c - 1) % blockSize uCfg.μ η + 1 < 2 ^ w := by
    have := Nat.mod_lt (c - 1) hr_pos; have := hW.μ_lt; omega
  have hpr_w : (pb - 1) * blockSize uCfg.μ η < 2 ^ w := by
    have : (pb - 1) * blockSize uCfg.μ η ≤ blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c) := by
      unfold blockColor; omega
    have := hW.μ_lt; omega
  have hc2_w : blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c) < 2 ^ w := by
    have := hW.μ_lt; omega
  have hc2_w' : (pb - 1) * blockSize uCfg.μ η + ((c - 1) % blockSize uCfg.μ η + 1) < 2 ^ w := hc2_w
  have h2k_w : 2 * kStar < 2 ^ w := by have := hW.μ_lt; omega
  have hx_c : x < cCfg.n := hcompat.n_eq ▸ hx
  have hc_cμ : c ≤ cCfg.μ := hcompat.μ_eq ▸ hc_le_μ
  have hc2_cμ : blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c) ≤ cCfg.μ :=
    hcompat.μ_eq ▸ hc2_le_μ
  have hcmiss_c : c ∈ G.miss cCfg.μ χ x := hcompat.μ_eq ▸ hcmiss
  have hcmiss_or : c ∈ G.miss cCfg.μ χ x ∨
      blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c) ∈ G.miss cCfg.μ χ x :=
    Or.inl hcmiss_c
  sep_step; subst hmBlk
  sep_step; subst hjOff
  sep_step; subst hc2
  have hμ_eq := hcompat.μ_eq
  sep_step from (cCfg, G, χ, x, c, blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c), v0, v1) with _ hy_lt
  subst hy
  have hy_u : G.maxAltPathEnd cCfg.μ χ c (blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c)) x < uCfg.n :=
    hcompat.n_eq.symm ▸ hy_lt
  have hy_eq_u : G.maxAltPathEnd cCfg.μ χ c (blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c)) x =
      G.maxAltPathEnd uCfg.μ χ c (blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c)) x := by
    rw [hμ_eq]
  sep_step; subst hk1
  sep_step; sep_step
  · -- `mBlk == 2 * kStar - 1`
    sep_step; sep_step; sep_step
    sep_step from (uCfg, G, χ, U, idMap, η, kStar,
        G.maxAltPathEnd cCfg.μ χ c (blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c)) x,
        blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c), colorBlockIdx uCfg.μ η c, badL, recL0) with
      _ _ hbadAct' hrecLen' hmark'
    sep_run
    · rw [hμ_eq]; omega
    · rw [hmark', hy_eq_u]; unfold socialWalkCandidate
      dsimp only; simp only [show colorBlockIdx uCfg.μ η c = 2 * kStar - 1 from hcond, true_or, ↓reduceIte]
      congr 1; cases findUFan U _ _ <;> simp
  · sep_step
    · -- `mBlk == 2 * kStar`
      sep_step; sep_step; sep_step
      sep_step from (uCfg, G, χ, U, idMap, η, kStar,
          G.maxAltPathEnd cCfg.μ χ c (blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c)) x,
          blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c), colorBlockIdx uCfg.μ η c, badL, recL0) with
        _ _ hbadAct' hrecLen' hmark'
      sep_run
      · rw [hμ_eq]; omega
      · rw [hmark', hy_eq_u]; unfold socialWalkCandidate
        dsimp only; simp only [show colorBlockIdx uCfg.μ η c = 2 * kStar from hcond_1, or_true, ↓reduceIte]
        congr 1; cases findUFan U _ _ <;> simp
    · -- `mBlk ∉ {2 * kStar - 1, 2 * kStar}`
      sep_step; sep_step; sep_step
      sep_step from (uCfg, G, χ, U, idMap, η, kStar,
          G.maxAltPathEnd cCfg.μ χ c (blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c)) x,
          c, pb, badL, recL0) with
        hbadAct' hrecLen' hmark'
      sep_run
      · rw [hμ_eq]; omega
      · rw [hmark', hy_eq_u]; unfold socialWalkCandidate
        dsimp only
        have hnot : ¬ (colorBlockIdx uCfg.μ η c = 2 * kStar - 1 ∨ colorBlockIdx uCfg.μ η c = 2 * kStar) :=
          not_or.mpr ⟨hcond, hcond_1⟩
        simp only [hnot, ↓reduceIte]
        congr 1; cases findUFan U _ _ <;> simp

/-! ### Procedure 4: `spMarkBadInK` & `spMarkBadVertex` (all `k*`-relevant walks from one vertex) -/

/-- Walk all `2η - 2` blocks outside `{2k* - 1, 2k*}` from `(x, c)` when `c ∈ 𝒞_{k*}`. -/
wram_def spMarkBadInK (fMarkWalk : ℕ)
    (cH, uH, r, eta, kStar, x, c, badFlag, recBuf, outBuf) {
  k1 := 2 * kStar - 1
  k2 := 2 * kStar
  bCnt := 2 * eta
  for pIdx in 0 .. bCnt {
    p := pIdx + 1
    if p == k1 {
      skip
    } else {
      if p == k2 {
        skip
      } else {
        z := fMarkWalk(cH, uH, r, kStar, x, c, p, badFlag, recBuf, outBuf)
        z := 0
      }
    }
  }
  return 0
}

/-- Specification of `spMarkBadInK` (for `colorBlockIdx μ η c ∈ {2k* - 1, 2k*}`). -/
def spMarkBadInKSpec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) ×
      ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, η, kStar, x, c, badL, recL0, v0, v1) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (badFlag : ℕ) (recBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, blockSize uCfg.μ η, η, kStar, x, c, badFlag, recBuf, outBuf] ∧
        SubColUFan3Compat cCfg uCfg ∧
        1 ≤ η ∧ 2 * η ≤ uCfg.μ ∧ kStar ∈ Finset.Icc 1 η ∧
        IsSeparableUFans G uCfg.μ χ U ∧ TypesInActive uCfg.μ η U ∧
        x < uCfg.n ∧ c ∈ Finset.Icc 1 (activeColors uCfg.μ η) ∧
        c ∈ G.miss uCfg.μ χ x ∧
        (colorBlockIdx uCfg.μ η c = 2 * kStar - 1 ∨ colorBlockIdx uCfg.μ η c = 2 * kStar) ∧
        BadFlagActiveOnly uCfg.m idMap badL ∧ recL0.length = 9⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list badFlag badL * Assn.list recBuf recL0 *
      (outBuf ↦ v0) * (outBuf + 1 ↦ v1)
  post := fun (cCfg, uCfg, G, χ, U, idMap, η, kStar, x, c, badL, _, _, _) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (badFlag : ℕ) (recBuf : ℕ) (outBuf : ℕ)
      (badL' : List ℕ) (recL : List ℕ) (w0 : ℕ) (w1 : ℕ),
      ⌜args = [cH, uH, blockSize uCfg.μ η, η, kStar, x, c, badFlag, recBuf, outBuf] ∧
        r = 0 ∧ ds' = ds ∧
        BadFlagActiveOnly uCfg.m idMap badL' ∧ recL.length = 9 ∧
        markedUFans uCfg.m U idMap badL' =
          markedUFans uCfg.m U idMap badL ∪ vertexBadUFans G uCfg.μ η χ U kStar x c⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list badFlag badL' * Assn.list recBuf recL *
      (outBuf ↦ w0) * (outBuf + 1 ↦ w1)

private def prefixRelBlocks (kStar pIdx : ℕ) : Finset ℕ :=
  (Finset.Icc 1 pIdx).filter fun p => p ≠ 2 * kStar - 1 ∧ p ≠ 2 * kStar

private def suffixRelBlocks (η kStar pIdx : ℕ) : Finset ℕ :=
  (Finset.Icc (pIdx + 1) (2 * η)).filter fun p => p ≠ 2 * kStar - 1 ∧ p ≠ 2 * kStar

private lemma suffixRelBlocks_split {η kStar pIdx : ℕ} (hp : pIdx < 2 * η) :
    suffixRelBlocks η kStar pIdx =
      (if pIdx + 1 ≠ 2 * kStar - 1 ∧ pIdx + 1 ≠ 2 * kStar then {pIdx + 1} else ∅) ∪
      suffixRelBlocks η kStar (pIdx + 1) := by
  ext q
  simp only [suffixRelBlocks, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
  split_ifs with hcond
  · simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hne⟩
      by_cases hq : q = pIdx + 1
      · exact Or.inl hq
      · exact Or.inr ⟨⟨by omega, h2⟩, hne⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hne⟩)
      · exact ⟨⟨le_rfl, by omega⟩, hcond⟩
      · exact ⟨⟨by omega, h2⟩, hne⟩
  · simp only [Finset.notMem_empty, false_or]
    constructor
    · rintro ⟨⟨h1, h2⟩, hne⟩
      have hq : q ≠ pIdx + 1 := by rintro rfl; exact hcond hne
      exact ⟨⟨by omega, h2⟩, hne⟩
    · rintro ⟨⟨h1, h2⟩, hne⟩
      exact ⟨⟨by omega, h2⟩, hne⟩

private lemma prefixRelBlocks_step {kStar pIdx : ℕ} :
    prefixRelBlocks kStar (pIdx + 1) =
      prefixRelBlocks kStar pIdx ∪
      (if pIdx + 1 ≠ 2 * kStar - 1 ∧ pIdx + 1 ≠ 2 * kStar then {pIdx + 1} else ∅) := by
  ext q
  simp only [prefixRelBlocks, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
  split_ifs with hcond
  · simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hne⟩
      by_cases hq : q = pIdx + 1
      · exact Or.inr hq
      · exact Or.inl ⟨⟨h1, by omega⟩, hne⟩
    · rintro (⟨⟨h1, h2⟩, hne⟩ | rfl)
      · exact ⟨⟨h1, by omega⟩, hne⟩
      · exact ⟨⟨by omega, le_rfl⟩, hcond⟩
  · simp only [Finset.notMem_empty, or_false]
    constructor
    · rintro ⟨⟨h1, h2⟩, hne⟩
      have hq : q ≠ pIdx + 1 := by rintro rfl; exact hcond hne
      exact ⟨⟨h1, by omega⟩, hne⟩
    · rintro ⟨⟨h1, h2⟩, hne⟩
      exact ⟨⟨h1, by omega⟩, hne⟩

theorem spMarkBadInK_omeets {w : ℕ} {dp : RDictProcs} {pProg : Program}
    {f fMarkWalk : ℕ} (hw : 8 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : pProg.procs[f]? = some (spMarkBadInK fMarkWalk)) (isPriv : ℕ → Bool)
    (hMarkWalk : OMeets (rdictOracle w dp isPriv) w pProg fMarkWalk
      ((spMarkBadWalkSpec w).withCost fun x _ =>
        let (_, uCfg, G, χ, _, _, η, _, x0, c, pb, _, _, _, _) := x
        150 * (G.maxAltPath uCfg.μ χ c (blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c)) x0).length + 720)) :
    OMeets (rdictOracle w dp isPriv) w pProg f
      ((spMarkBadInKSpec w).withCost fun x _ =>
        let (_, uCfg, G, χ, _, _, η, kStar, x0, c, _, _, _, _) := x
        150 * vertexWalkCost G uCfg.μ η χ kStar x0 c + 820 * vertexWalkCount uCfg.μ η kStar c + 150) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, η, kStar, x, c, badL, recL0, v0, v1⟩ with
    hcompat hη hμ hk hU hAct hx hcAct hcmiss hin hbadAct hrecL0
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hI := h; have hW := h_1
  sep_apply ufan3DS_intro hI hW
  have hk_b := Finset.mem_Icc.mp hk
  have h2k_w : 2 * kStar < 2 ^ w := by have := hW.μ_lt; omega
  have h2η_w : 2 * η < 2 ^ w := by have := hW.μ_lt; omega
  sep_step; sep_step; sep_step
  have hrel_eq : relevantPartnerBlocks η kStar (colorBlockIdx uCfg.μ η c) =
      suffixRelBlocks η kStar 0 := by
    unfold relevantPartnerBlocks suffixRelBlocks
    simp only [hin, ↓reduceIte]
  have hrel_pre : relevantPartnerBlocks η kStar (colorBlockIdx uCfg.μ η c) =
      prefixRelBlocks kStar (2 * η) := by
    unfold relevantPartnerBlocks prefixRelBlocks
    simp only [hin, ↓reduceIte]
  sep_for
    (fun pIdx (st : ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      let (pv, zv, bCur, rCur, w0, w1) := st
      ⟨[cH, uH, blockSize uCfg.μ η, η, kStar, x, c, badFlag, recBuf, outBuf,
        2 * kStar - 1, 2 * kStar, 2 * η, pIdx, pv, zv],
       ds,
       pIdx ≤ 2 * η ∧ BadFlagActiveOnly uCfg.m idMap bCur ∧ rCur.length = 9 ∧
         markedUFans uCfg.m U idMap bCur =
           markedUFans uCfg.m U idMap badL ∪
           (prefixRelBlocks kStar pIdx).biUnion (socialWalkCandidate G uCfg.μ η χ U kStar x c),
       150 * (∑ pb ∈ suffixRelBlocks η kStar pIdx,
           (G.maxAltPath uCfg.μ χ c (blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c)) x).length) +
         770 * (suffixRelBlocks η kStar pIdx).card + 35 * (2 * η - pIdx) + 10,
       [subColoringDS w cH cCfg G χ ds, ufan3DS w uH uCfg G U idMap ds,
        Assn.list badFlag bCur, Assn.list recBuf rCur, (outBuf ↦ w0), (outBuf + 1 ↦ w1)]⟩)
    with ⟨pv, zv, bCur, rCur, w0, w1⟩
  · have hp1_w : pIdx + 1 < 2 ^ w := by omega
    have hsuf_eq := suffixRelBlocks_split (kStar := kStar) hhi
    have hpre_eq := prefixRelBlocks_step (kStar := kStar) (pIdx := pIdx)
    sep_step
    sep_step
    · -- `p = 2 * kStar - 1`: skip
      have hnot : ¬ (pIdx + 1 ≠ 2 * kStar - 1 ∧ pIdx + 1 ≠ 2 * kStar) := fun h => h.1 hcond
      simp only [hnot, ↓reduceIte, Finset.empty_union, Finset.union_empty] at hsuf_eq hpre_eq
      sep_run
      · rw [hsuf_eq]; omega
      · rw [hpre_eq]; exact hinv_3
    · sep_step
      · -- `p = 2 * kStar`: skip
        have hnot : ¬ (pIdx + 1 ≠ 2 * kStar - 1 ∧ pIdx + 1 ≠ 2 * kStar) := fun h => h.2 hcond_1
        simp only [hnot, ↓reduceIte, Finset.empty_union, Finset.union_empty] at hsuf_eq hpre_eq
        sep_run
        · rw [hsuf_eq]; omega
        · rw [hpre_eq]; exact hinv_3
      · -- `p ∉ {2 * kStar - 1, 2 * kStar}`: walk `p`
        have hok : pIdx + 1 ≠ 2 * kStar - 1 ∧ pIdx + 1 ≠ 2 * kStar := ⟨hcond, hcond_1⟩
        have hmem_rel : pIdx + 1 ∈ relevantPartnerBlocks η kStar (colorBlockIdx uCfg.μ η c) := by
          unfold relevantPartnerBlocks; simp only [hin, ↓reduceIte, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, hok⟩
        have hnot_in_suf : pIdx + 1 ∉ suffixRelBlocks η kStar (pIdx + 1) := by
          simp only [suffixRelBlocks, Finset.mem_filter, Finset.mem_Icc]; omega
        have hcond_t : (pIdx + 1 ≠ 2 * kStar - 1 ∧ pIdx + 1 ≠ 2 * kStar) = True := eq_true hok
        simp only [hcond_t, ↓reduceIte] at hsuf_eq hpre_eq
        have hsum_split :
            (∑ pb ∈ suffixRelBlocks η kStar pIdx,
              (G.maxAltPath uCfg.μ χ c (blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c)) x).length) =
            (G.maxAltPath uCfg.μ χ c (blockColor uCfg.μ η (pIdx + 1) (colorBlockOffset uCfg.μ η c)) x).length +
            (∑ pb ∈ suffixRelBlocks η kStar (pIdx + 1),
              (G.maxAltPath uCfg.μ χ c (blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c)) x).length) := by
          rw [hsuf_eq, Finset.singleton_union, Finset.sum_insert hnot_in_suf]
        have hcard_split :
            (suffixRelBlocks η kStar pIdx).card = (suffixRelBlocks η kStar (pIdx + 1)).card + 1 := by
          rw [hsuf_eq, Finset.singleton_union, Finset.card_insert_of_notMem hnot_in_suf]
        sep_step from (cCfg, uCfg, G, χ, U, idMap, η, kStar, x, c, pIdx + 1, bCur, rCur, w0, w1) with
          hbadNext hrecNext hmarkNext
        sep_run
        rw [hmarkNext, hinv_3, hpre_eq, Finset.union_biUnion, Finset.singleton_biUnion,
          Finset.union_assoc]
  · -- Loop exit
    sep_run
    rw [hinv_3, ← hrel_pre]; rfl
  · -- Loop entry
    have hcost_eq : vertexWalkCost G uCfg.μ η χ kStar x c =
        ∑ pb ∈ suffixRelBlocks η kStar 0,
          (G.maxAltPath uCfg.μ χ c (blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c)) x).length := by
      unfold vertexWalkCost; rw [hrel_eq]
    have hcnt_eq : vertexWalkCount uCfg.μ η kStar c = (suffixRelBlocks η kStar 0).card := by
      unfold vertexWalkCount; rw [hrel_eq]
    have hcard_val : (suffixRelBlocks η kStar 0).card = 2 * η - 2 := by
      rw [← hrel_eq]; exact card_relevantPartnerBlocks_of_mem hk hin
    rw [hcost_eq, hcnt_eq]; omega
  · simp [prefixRelBlocks]

/-- Walk all `k*`-relevant alternating paths from `(x, c)` (`2η - 2` walks via `spMarkBadInK` when
`c ∈ 𝒞_{k*}`, `2` walks via `spMarkBadWalk` otherwise) and mark every discovered `k*`-bad u-fan. -/
wram_def spMarkBadVertex (fMarkInK fMarkWalk : ℕ)
    (cH, uH, r, eta, kStar, x, c, badFlag, recBuf, outBuf) {
  mBlk := (c - 1) / r + 1
  k1 := 2 * kStar - 1
  k2 := 2 * kStar
  if mBlk == k1 {
    z := fMarkInK(cH, uH, r, eta, kStar, x, c, badFlag, recBuf, outBuf)
    return 0
  } else {
    if mBlk == k2 {
      z := fMarkInK(cH, uH, r, eta, kStar, x, c, badFlag, recBuf, outBuf)
      return 0
    } else {
      z := fMarkWalk(cH, uH, r, kStar, x, c, k1, badFlag, recBuf, outBuf)
      z := fMarkWalk(cH, uH, r, kStar, x, c, k2, badFlag, recBuf, outBuf)
      return 0
    }
  }
}

/-- Specification of `spMarkBadVertex`. -/
def spMarkBadVertexSpec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) ×
      ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, η, kStar, x, c, badL, recL0, v0, v1) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (badFlag : ℕ) (recBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, blockSize uCfg.μ η, η, kStar, x, c, badFlag, recBuf, outBuf] ∧
        SubColUFan3Compat cCfg uCfg ∧
        1 ≤ η ∧ 2 * η ≤ uCfg.μ ∧ kStar ∈ Finset.Icc 1 η ∧
        IsSeparableUFans G uCfg.μ χ U ∧ TypesInActive uCfg.μ η U ∧
        x < uCfg.n ∧ c ∈ Finset.Icc 1 (activeColors uCfg.μ η) ∧
        c ∈ G.miss uCfg.μ χ x ∧
        BadFlagActiveOnly uCfg.m idMap badL ∧ recL0.length = 9⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list badFlag badL * Assn.list recBuf recL0 *
      (outBuf ↦ v0) * (outBuf + 1 ↦ v1)
  post := fun (cCfg, uCfg, G, χ, U, idMap, η, kStar, x, c, badL, _, _, _) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (badFlag : ℕ) (recBuf : ℕ) (outBuf : ℕ)
      (badL' : List ℕ) (recL : List ℕ) (w0 : ℕ) (w1 : ℕ),
      ⌜args = [cH, uH, blockSize uCfg.μ η, η, kStar, x, c, badFlag, recBuf, outBuf] ∧
        r = 0 ∧ ds' = ds ∧
        BadFlagActiveOnly uCfg.m idMap badL' ∧ recL.length = 9 ∧
        markedUFans uCfg.m U idMap badL' =
          markedUFans uCfg.m U idMap badL ∪ vertexBadUFans G uCfg.μ η χ U kStar x c⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list badFlag badL' * Assn.list recBuf recL *
      (outBuf ↦ w0) * (outBuf + 1 ↦ w1)

theorem spMarkBadVertex_omeets {w : ℕ} {dp : RDictProcs} {pProg : Program}
    {f fMarkInK fMarkWalk : ℕ} (hw : 8 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : pProg.procs[f]? = some (spMarkBadVertex fMarkInK fMarkWalk)) (isPriv : ℕ → Bool)
    (hMarkInK : OMeets (rdictOracle w dp isPriv) w pProg fMarkInK
      ((spMarkBadInKSpec w).withCost fun x _ =>
        let (_, uCfg, G, χ, _, _, η, kStar, x0, c, _, _, _, _) := x
        150 * vertexWalkCost G uCfg.μ η χ kStar x0 c + 820 * vertexWalkCount uCfg.μ η kStar c + 150))
    (hMarkWalk : OMeets (rdictOracle w dp isPriv) w pProg fMarkWalk
      ((spMarkBadWalkSpec w).withCost fun x _ =>
        let (_, uCfg, G, χ, _, _, η, _, x0, c, pb, _, _, _, _) := x
        150 * (G.maxAltPath uCfg.μ χ c (blockColor uCfg.μ η pb (colorBlockOffset uCfg.μ η c)) x0).length + 720)) :
    OMeets (rdictOracle w dp isPriv) w pProg f
      ((spMarkBadVertexSpec w).withCost fun x _ =>
        let (_, uCfg, G, χ, _, _, η, kStar, x0, c, _, _, _, _) := x
        150 * vertexWalkCost G uCfg.μ η χ kStar x0 c + 820 * vertexWalkCount uCfg.μ η kStar c + 200) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, η, kStar, x, c, badL, recL0, v0, v1⟩ with
    hcompat hη hμ hk hU hAct hx hcAct hcmiss hbadAct hrecL0
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hI := h; have hW := h_1
  sep_apply ufan3DS_intro hI hW
  have hr_pos : 0 < blockSize uCfg.μ η := blockSize_pos hη hμ
  have hact_le : activeColors uCfg.μ η ≤ uCfg.μ := activeColors_le uCfg.μ η
  have hc_b := Finset.mem_Icc.mp hcAct
  have hk_b := Finset.mem_Icc.mp hk
  have hmBlk_w : (c - 1) / blockSize uCfg.μ η + 1 < 2 ^ w := by
    have : (c - 1) / blockSize uCfg.μ η ≤ c - 1 := Nat.div_le_self _ _
    have := hW.μ_lt; omega
  have h2k_w : 2 * kStar < 2 ^ w := by have := hW.μ_lt; omega
  sep_step; subst hmBlk
  sep_step; subst hk1
  sep_step
  sep_step
  · have hin : colorBlockIdx uCfg.μ η c = 2 * kStar - 1 ∨ colorBlockIdx uCfg.μ η c = 2 * kStar :=
      Or.inl hcond
    sep_step from (cCfg, uCfg, G, χ, U, idMap, η, kStar, x, c, badL, recL0, v0, v1) with
      hrec1 hbad1 hmark1
    sep_run
  · sep_step
    · have hin : colorBlockIdx uCfg.μ η c = 2 * kStar - 1 ∨ colorBlockIdx uCfg.μ η c = 2 * kStar :=
        Or.inr hcond_1
      sep_step from (cCfg, uCfg, G, χ, U, idMap, η, kStar, x, c, badL, recL0, v0, v1) with
        hrec1 hbad1 hmark1
      sep_run
    · have hnot : ¬ (colorBlockIdx uCfg.μ η c = 2 * kStar - 1 ∨ colorBlockIdx uCfg.μ η c = 2 * kStar) :=
        not_or.mpr ⟨hcond, hcond_1⟩
      have hrel_pair : relevantPartnerBlocks η kStar (colorBlockIdx uCfg.μ η c) = {2 * kStar - 1, 2 * kStar} := by
        unfold relevantPartnerBlocks; simp only [hnot, ↓reduceIte]
      have hk1_mem : 2 * kStar - 1 ∈ relevantPartnerBlocks η kStar (colorBlockIdx uCfg.μ η c) := by
        rw [hrel_pair]; simp
      have hk2_mem : 2 * kStar ∈ relevantPartnerBlocks η kStar (colorBlockIdx uCfg.μ η c) := by
        rw [hrel_pair]; simp
      have hk12_ne : 2 * kStar - 1 ≠ 2 * kStar := by omega
      have hcost_pair : vertexWalkCost G uCfg.μ η χ kStar x c =
          (G.maxAltPath uCfg.μ χ c (blockColor uCfg.μ η (2 * kStar - 1) (colorBlockOffset uCfg.μ η c)) x).length +
          (G.maxAltPath uCfg.μ χ c (blockColor uCfg.μ η (2 * kStar) (colorBlockOffset uCfg.μ η c)) x).length := by
        unfold vertexWalkCost; rw [hrel_pair, Finset.sum_pair hk12_ne]
      have hcnt_pair : vertexWalkCount uCfg.μ η kStar c = 2 := by
        unfold vertexWalkCount; rw [hrel_pair, Finset.card_pair hk12_ne]
      sep_step from (cCfg, uCfg, G, χ, U, idMap, η, kStar, x, c, 2 * kStar - 1, badL, recL0, v0, v1) with
        hbad1 hrec1 hmark1
      sep_step from (cCfg, uCfg, G, χ, U, idMap, η, kStar, x, c, 2 * kStar, badL', recL_1, w0, w1) with
        hbad2 hrec2 hmark2
      sep_run
      rw [hmark2, hmark1]; unfold vertexBadUFans
      rw [hrel_pair, Finset.biUnion_insert, Finset.singleton_biUnion, Finset.union_assoc]

/-! ### Procedure 5: `spFindBad` (full Section 5.4 `ℬ_{k*}` search) -/

/-- Mark every `f ∈ badUFans G μ η χ U kStar` in `badFlag[0..m-1]` via Section 5.4's
`findBadUFans` algorithm, in `O(findBadSteps G μ η χ U kStar + 1)` oracle steps. -/
wram_def spFindBad (fReadRec fMarkVertex : ℕ)
    (cH, uH, r, eta, kStar, ids, sz, badFlag, recBuf, outBuf) {
  r2 := 2 * r
  for t in 0 .. sz {
    id := mem[ids + t]
    lv := fReadRec(uH, id, recBuf)
    cu := mem[recBuf + 6]
    cv := mem[recBuf + 7]
    pu := (cu - 1) / r2 + 1
    pv := (cv - 1) / r2 + 1
    if pu == pv {
      mem[badFlag + id] := 1
      u := mem[recBuf + 1]
      v := mem[recBuf + 2]
      wv := mem[recBuf + 3]
      z := fMarkVertex(cH, uH, r, eta, kStar, u, cu, badFlag, recBuf, outBuf)
      z := fMarkVertex(cH, uH, r, eta, kStar, v, cv, badFlag, recBuf, outBuf)
      z := fMarkVertex(cH, uH, r, eta, kStar, wv, cv, badFlag, recBuf, outBuf)
      z := 0
    }
  }
  return 0
}

/-- Specification of `spFindBad`: marks exactly `badUFans G μ η χ U kStar` in `badFlag`,
leaving all inactive slots `0`, in `O(findBadSteps G μ η χ U kStar + 1)` oracle time. -/
def spFindBadSpec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) × ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, η, kStar, idsL, recL0, v0, v1) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (ids : ℕ) (badFlag : ℕ) (recBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, blockSize uCfg.μ η, η, kStar, ids, U.card, badFlag, recBuf, outBuf] ∧
        SubColUFan3Compat cCfg uCfg ∧
        1 ≤ η ∧ 2 * η ≤ uCfg.μ ∧ kStar ∈ Finset.Icc 1 η ∧
        IsSeparableUFans G uCfg.μ χ U ∧ TypesInActive uCfg.μ η U ∧
        idsL.Nodup ∧ idsL.toFinset = ufan3IdSet uCfg.m idMap ∧
        recL0.length = 9⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list ids idsL * Assn.free badFlag uCfg.m *
      Assn.list recBuf recL0 * (outBuf ↦ v0) * (outBuf + 1 ↦ v1)
  post := fun (cCfg, uCfg, G, χ, U, idMap, η, kStar, idsL, _, _, _) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (ids : ℕ) (badFlag : ℕ) (recBuf : ℕ) (outBuf : ℕ)
      (badL : List ℕ) (recL : List ℕ) (w0 : ℕ) (w1 : ℕ),
      ⌜args = [cH, uH, blockSize uCfg.μ η, η, kStar, ids, U.card, badFlag, recBuf, outBuf] ∧
        r = 0 ∧ ds' = ds ∧
        BadFlagActiveOnly uCfg.m idMap badL ∧ recL.length = 9 ∧
        markedUFans uCfg.m U idMap badL = badUFans G uCfg.μ η χ U kStar⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list ids idsL * Assn.list badFlag badL *
      Assn.list recBuf recL * (outBuf ↦ w0) * (outBuf + 1 ↦ w1)

private def prefixFans (idMap : ℕ → Option (UFan3 ℕ ℕ)) (idsL : List ℕ) (t : ℕ) :
    Finset (UFan3 ℕ ℕ) :=
  ((idsL.take t).filterMap idMap).toFinset

private def suffixFans (idMap : ℕ → Option (UFan3 ℕ ℕ)) (idsL : List ℕ) (t : ℕ) :
    Finset (UFan3 ℕ ℕ) :=
  ((idsL.drop t).filterMap idMap).toFinset

private lemma prefixFans_step {idMap : ℕ → Option (UFan3 ℕ ℕ)} {idsL : List ℕ} {t : ℕ}
    {f0 : UFan3 ℕ ℕ} (ht : t < idsL.length) (hslot : idMap (idsL[t]'ht) = some f0) :
    prefixFans idMap idsL (t + 1) = prefixFans idMap idsL t ∪ {f0} := by
  unfold prefixFans
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, List.filterMap_append,
    List.filterMap_cons, hslot, List.filterMap_nil, List.toFinset_append]
  ext x; simp

private lemma suffixFans_step {idMap : ℕ → Option (UFan3 ℕ ℕ)} {idsL : List ℕ} {t : ℕ}
    {f0 : UFan3 ℕ ℕ} (ht : t < idsL.length) (hnd : idsL.Nodup)
    (hinj : ∀ i1 i2 g, idMap i1 = some g → idMap i2 = some g → i1 = i2)
    (hslot : idMap (idsL[t]'ht) = some f0) :
    f0 ∉ suffixFans idMap idsL (t + 1) ∧
    suffixFans idMap idsL t = insert f0 (suffixFans idMap idsL (t + 1)) := by
  have hnot : f0 ∉ suffixFans idMap idsL (t + 1) := by
    simp only [suffixFans, List.mem_toFinset, List.mem_filterMap]
    rintro ⟨id', hid', hid'_slot⟩
    have heq_id : id' = idsL[t]'ht := hinj id' (idsL[t]'ht) f0 hid'_slot hslot
    subst heq_id
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hid'
    rw [List.length_drop] at hj
    rw [List.getElem_drop] at hget
    have hfin : (⟨t + 1 + j, by omega⟩ : Fin idsL.length) = ⟨t, ht⟩ :=
      List.nodup_iff_injective_getElem.mp hnd hget
    have hval := congrArg Fin.val hfin
    dsimp at hval; omega
  refine ⟨hnot, ?_⟩
  unfold suffixFans
  rw [List.drop_eq_getElem_cons ht, List.filterMap_cons, hslot, List.toFinset_cons]

private lemma prefixFans_full {m : ℕ} {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)}
    {idsL : List ℕ} (hfin : idsL.toFinset = ufan3IdSet m idMap)
    (hmemU : ∀ id f, idMap id = some f → f ∈ U)
    (hUmem : ∀ f ∈ U, ∃ id < m, idMap id = some f) :
    prefixFans idMap idsL idsL.length = U := by
  unfold prefixFans
  rw [List.take_length]
  ext f
  simp only [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨id, _, hslot⟩; exact hmemU id f hslot
  · intro hfU
    obtain ⟨id, hid_lt, hslot⟩ := hUmem f hfU
    refine ⟨id, ?_, hslot⟩
    rw [← List.mem_toFinset, hfin, mem_ufan3IdSet]
    exact ⟨hid_lt, f, hslot⟩

private lemma suffixFans_zero {m : ℕ} {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)}
    {idsL : List ℕ} (hfin : idsL.toFinset = ufan3IdSet m idMap)
    (hmemU : ∀ id f, idMap id = some f → f ∈ U)
    (hUmem : ∀ f ∈ U, ∃ id < m, idMap id = some f) :
    suffixFans idMap idsL 0 = U := by
  have := prefixFans_full hfin hmemU hUmem
  unfold prefixFans at this; rw [List.take_length] at this
  unfold suffixFans; simpa using this

private lemma suffixWalkCost_step {G : EdgeGraph ℕ ℕ} {μ η kStar : ℕ} {χ : ℕ → Option ℕ}
    {S : Finset (UFan3 ℕ ℕ)} {f0 : UFan3 ℕ ℕ} (hnot : f0 ∉ S) :
    socialWalkCost G μ η χ (insert f0 S) kStar =
    (if IsSocial μ η f0 then
      ∑ x ∈ f0.vertices, match f0.colorAt x with
        | none => 0
        | some c => ∑ p ∈ relevantPartnerBlocks η kStar (colorBlockIdx μ η c),
            (G.maxAltPath μ χ c (blockColor μ η p (colorBlockOffset μ η c)) x).length
      else 0) +
    socialWalkCost G μ η χ S kStar := by
  unfold socialWalkCost socialUFans
  rw [Finset.filter_insert]
  split_ifs with hsoc
  · have hnot' : f0 ∉ S.filter (IsSocial μ η) := fun hm => hnot (Finset.mem_filter.mp hm).1
    rw [Finset.sum_insert hnot']; rfl
  · simp

private lemma suffixWalkCount_step {μ η kStar : ℕ}
    {S : Finset (UFan3 ℕ ℕ)} {f0 : UFan3 ℕ ℕ} (hnot : f0 ∉ S) :
    socialWalkCount μ η (insert f0 S) kStar =
    (if IsSocial μ η f0 then
      ∑ x ∈ f0.vertices, match f0.colorAt x with
        | none => 0
        | some c => (relevantPartnerBlocks η kStar (colorBlockIdx μ η c)).card
      else 0) +
    socialWalkCount μ η S kStar := by
  unfold socialWalkCount socialUFans
  rw [Finset.filter_insert]
  split_ifs with hsoc
  · have hnot' : f0 ∉ S.filter (IsSocial μ η) := fun hm => hnot (Finset.mem_filter.mp hm).1
    rw [Finset.sum_insert hnot']; rfl
  · simp

private lemma social_union_mark_step {G : EdgeGraph ℕ ℕ} {μ η kStar : ℕ}
    {χ : ℕ → Option ℕ} {U P : Finset (UFan3 ℕ ℕ)} {f0 : UFan3 ℕ ℕ}
    (huf0 : IsUFan G μ χ f0) (hsoc : IsSocial μ η f0) :
    (socialUFans μ η P ∪ (socialUFans μ η P).biUnion (badUFansForSocial G μ η χ U kStar)) ∪
      {f0} ∪ vertexBadUFans G μ η χ U kStar f0.center f0.colorCenter ∪
      vertexBadUFans G μ η χ U kStar f0.leaf₁ f0.colorLeaf₁ ∪
      vertexBadUFans G μ η χ U kStar f0.leaf₂ f0.colorLeaf₁ =
    socialUFans μ η (P ∪ {f0}) ∪
      (socialUFans μ η (P ∪ {f0})).biUnion (badUFansForSocial G μ η χ U kStar) := by
  have hsoc_un : socialUFans μ η (P ∪ {f0}) = socialUFans μ η P ∪ {f0} := by
    ext g; simp only [socialUFans, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | rfl, hs⟩
      · exact Or.inl ⟨h1, hs⟩
      · exact Or.inr rfl
    · rintro (⟨h1, hs⟩ | rfl)
      · exact ⟨Or.inl h1, hs⟩
      · exact ⟨Or.inr rfl, hsoc⟩
  rw [hsoc_un, Finset.union_biUnion, Finset.singleton_biUnion, badUFansForSocial_eq_three huf0]
  ac_rfl

theorem spFindBad_omeets {w : ℕ} {dp : RDictProcs} {pProg : Program}
    {f fReadRec fMarkVertex : ℕ} (hw : 8 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : pProg.procs[f]? = some (spFindBad fReadRec fMarkVertex)) (isPriv : ℕ → Bool)
    (hReadRec : OMeets (rdictOracle w dp isPriv) w pProg fReadRec
      (((u3ReadRecSpec w).withCost fun _ _ => 135).toOSpec DictState))
    (hMarkVertex : OMeets (rdictOracle w dp isPriv) w pProg fMarkVertex
      ((spMarkBadVertexSpec w).withCost fun x _ =>
        let (_, uCfg, G, χ, _, _, η, kStar, x0, c, _, _, _, _) := x
        150 * vertexWalkCost G uCfg.μ η χ kStar x0 c + 820 * vertexWalkCount uCfg.μ η kStar c + 200)) :
    OMeets (rdictOracle w dp isPriv) w pProg f
      ((spFindBadSpec w).withCost fun x _ =>
        let (_, uCfg, G, χ, U, _, η, kStar, _, _, _, _) := x
        1000 * findBadSteps G uCfg.μ η χ U kStar + 60) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, η, kStar, idsL, recL0, v0, v1⟩ with
    hcompat hη hμ hk hU hAct hidsNd hidsFin hrecL0
  rw [Assn.free]
  sep_words
  sep_apply subColoringDS_eq w cH cCfg G χ ds
  have hGC := h; have hSC := h_1; have hWC := h_2
  sep_apply subColoringDS_intro hGC hSC hWC
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hI := h_3; have hW := h_4
  sep_apply ufan3DS_intro hI hW
  have hproper_u : G.IsPartialColoring uCfg.μ χ := hcompat.μ_eq.symm ▸ hSC.proper
  have hidsLen : idsL.length = U.card := ids_length_eq_card hI.card_idSet_eq hidsNd hidsFin
  have hr_pos : 0 < blockSize uCfg.μ η := blockSize_pos hη hμ
  have h2r_le : 2 * blockSize uCfg.μ η ≤ uCfg.μ := by
    have h1 : 2 * η * blockSize uCfg.μ η ≤ uCfg.μ := Nat.mul_div_le uCfg.μ (2 * η)
    have h2 : 2 * blockSize uCfg.μ η ≤ 2 * η * blockSize uCfg.μ η :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have h2r_w : 2 * blockSize uCfg.μ η < 2 ^ w := by have := hW.μ_lt; omega
  have h2r_pos : 0 < 2 * blockSize uCfg.μ η := by omega
  have hUmem : ∀ f ∈ U, ∃ id < uCfg.m, idMap id = some f := fun f hfU => by
    obtain ⟨id, hid_lt, hslot⟩ := hI.U_mem_id f hfU
    exact ⟨id, by have := hI.fresh_le; omega, hslot⟩
  sep_step; subst hr2
  sep_for
    (fun t (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      let (idv, lvv, cuv, cvv, puv, pvv, uv, vv, wvv, zv, bCur, rCur, w0, w1) := st
      ⟨[cH, uH, blockSize uCfg.μ η, η, kStar, ids, U.card, badFlag, recBuf, outBuf,
        2 * blockSize uCfg.μ η, t, idv, lvv, cuv, cvv, puv, pvv, uv, vv, wvv, zv],
       ds,
       t ≤ U.card ∧ BadFlagActiveOnly uCfg.m idMap bCur ∧ rCur.length = 9 ∧
         markedUFans uCfg.m U idMap bCur =
           socialUFans uCfg.μ η (prefixFans idMap idsL t) ∪
             (socialUFans uCfg.μ η (prefixFans idMap idsL t)).biUnion (badUFansForSocial G uCfg.μ η χ U kStar),
       900 * (U.card - t) +
         150 * socialWalkCost G uCfg.μ η χ (suffixFans idMap idsL t) kStar +
         820 * socialWalkCount uCfg.μ η (suffixFans idMap idsL t) kStar + 20,
       [subColoringDS w cH cCfg G χ ds, ufan3DS w uH uCfg G U idMap ds,
        Assn.list ids idsL, Assn.list badFlag bCur, Assn.list recBuf rCur,
        (outBuf ↦ w0), (outBuf + 1 ↦ w1)]⟩)
    with ⟨idv, lvv, cuv, cvv, puv, pvv, uv, vv, wvv, zv, bCur, rCur, w0, w1⟩
  · have ht_ids : t < idsL.length := by omega
    obtain ⟨hid_lt_m, f0, hslot⟩ := ids_mem_spec hidsFin (List.getElem_mem ht_ids)
    have hf0U : f0 ∈ U := hI.id_mem_U _ _ hslot
    have huf0 : IsUFan G uCfg.μ χ f0 := hU.mem_ufan f0 hf0U
    have hcu_miss := huf0.colorCenter_miss
    have hcv_miss := huf0.colorLeaf₁_miss
    have hcw_miss : f0.colorLeaf₁ ∈ G.miss uCfg.μ χ f0.leaf₂ := by
      rw [huf0.colorLeaf₁_eq_leaf₂]; exact huf0.colorLeaf₂_miss
    have hcu1 : 1 ≤ f0.colorCenter := (EdgeGraph.mem_miss.mp hcu_miss).1.1
    have hcv1 : 1 ≤ f0.colorLeaf₁ := (EdgeGraph.mem_miss.mp hcv_miss).1.1
    have hcuμ : f0.colorCenter ≤ uCfg.μ := (EdgeGraph.mem_miss.mp hcu_miss).1.2
    have hcvμ : f0.colorLeaf₁ ≤ uCfg.μ := (EdgeGraph.mem_miss.mp hcv_miss).1.2
    have hsub_act : f0.type ⊆ Finset.Icc 1 (activeColors uCfg.μ η) :=
      huf0.type_mem_colorTypes_self_iff.mp (hAct f0 hf0U)
    have hcu_act : f0.colorCenter ∈ Finset.Icc 1 (activeColors uCfg.μ η) :=
      hsub_act (by simp [UFan3.type])
    have hcv_act : f0.colorLeaf₁ ∈ Finset.Icc 1 (activeColors uCfg.μ η) :=
      hsub_act (by simp [UFan3.type])
    have hu_lt : f0.center < uCfg.n :=
      hI.ends_lt f0.edge₁ huf0.edge₁_mem f0.center (huf0.ends_edge₁ ▸ Sym2.mem_mk_left _ _)
    have hv_lt : f0.leaf₁ < uCfg.n :=
      hI.ends_lt f0.edge₁ huf0.edge₁_mem f0.leaf₁ (huf0.ends_edge₁ ▸ Sym2.mem_mk_right _ _)
    have hw_lt : f0.leaf₂ < uCfg.n :=
      hI.ends_lt f0.edge₂ huf0.edge₂_mem f0.leaf₂ (huf0.ends_edge₂ ▸ Sym2.mem_mk_right _ _)
    have hpu_w : (f0.colorCenter - 1) / (2 * blockSize uCfg.μ η) + 1 < 2 ^ w := by
      have : (f0.colorCenter - 1) / (2 * blockSize uCfg.μ η) ≤ f0.colorCenter - 1 := Nat.div_le_self _ _
      have := hW.μ_lt; omega
    have hpv_w : (f0.colorLeaf₁ - 1) / (2 * blockSize uCfg.μ η) + 1 < 2 ^ w := by
      have : (f0.colorLeaf₁ - 1) / (2 * blockSize uCfg.μ η) ≤ f0.colorLeaf₁ - 1 := Nat.div_le_self _ _
      have := hW.μ_lt; omega
    have hpre_step := prefixFans_step ht_ids hslot
    obtain ⟨hnot_suf, hsuf_step⟩ := suffixFans_step ht_ids hidsNd hI.id_inj hslot
    have hsoc_iff : IsSocial uCfg.μ η f0 ↔
        (f0.colorCenter - 1) / (2 * blockSize uCfg.μ η) + 1 =
        (f0.colorLeaf₁ - 1) / (2 * blockSize uCfg.μ η) + 1 := by
      rw [pairBlockOfColor_eq_div_two_mul, pairBlockOfColor_eq_div_two_mul]
      exact isSocial_iff_pairBlock_eq hη hμ huf0 (hAct f0 hf0U)
    have hrec_eq : ufan3Record (some f0) =
        [1, f0.center, f0.leaf₁, f0.leaf₂, f0.edge₁, f0.edge₂,
         f0.colorCenter, f0.colorLeaf₁, f0.colorLeaf₂] := rfl
    sep_step
    sep_step from (uCfg, G, U, idMap, ds, rCur)
    rw [hslot]
    sep_step; simp only [hrec_eq] at hcu; subst hcu
    sep_step; simp only [hrec_eq] at hcv; subst hcv
    sep_step; subst hpu
    sep_step; subst hpv
    sep_step
    · -- `pu == pv`: `f0` is social
      have hsoc : IsSocial uCfg.μ η f0 := hsoc_iff.mpr hcond
      have hbLen : bCur.length = uCfg.m := hinv_1.1
      sep_step
      sep_step; simp only [hrec_eq] at hu; subst hu
      sep_step; simp only [hrec_eq] at hv; subst hv
      sep_step; simp only [hrec_eq] at hwv; subst hwv
      have hbad1 : BadFlagActiveOnly uCfg.m idMap (bCur.set (idsL[t]'ht_ids) 1) :=
        badFlagActiveOnly_set hinv_1 hslot
      have hrec9 : (ufan3Record (some f0)).length = 9 := by simp [ufan3Record]
      sep_step from (cCfg, uCfg, G, χ, U, idMap, η, kStar, f0.center, f0.colorCenter,
          bCur.set (idsL[t]'ht_ids) 1, ufan3Record (some f0), w0, w1) with
        hbad2 hrec2 hmark2
      sep_step from (cCfg, uCfg, G, χ, U, idMap, η, kStar, f0.leaf₁, f0.colorLeaf₁,
          badL', recL_1, w0_1, w1_1) with
        hbad3 hrec3 hmark3
      sep_step from (cCfg, uCfg, G, χ, U, idMap, η, kStar, f0.leaf₂, f0.colorLeaf₁,
          badL'_1, recL_2, w0_2, w1_2) with
        hbad4 hrec4 hmark4
      have hmark_all : markedUFans uCfg.m U idMap badL'_2 =
          socialUFans uCfg.μ η (prefixFans idMap idsL (t + 1)) ∪
            (socialUFans uCfg.μ η (prefixFans idMap idsL (t + 1))).biUnion
              (badUFansForSocial G uCfg.μ η χ U kStar) := by
        rw [hmark4, hmark3, hmark2, markedUFans_set_one hbLen hid_lt_m hf0U hslot,
          hinv_3, hpre_step]
        exact social_union_mark_step huf0 hsoc
      have hcost_step : socialWalkCost G uCfg.μ η χ (suffixFans idMap idsL t) kStar =
          vertexWalkCost G uCfg.μ η χ kStar f0.center f0.colorCenter +
          vertexWalkCost G uCfg.μ η χ kStar f0.leaf₁ f0.colorLeaf₁ +
          vertexWalkCost G uCfg.μ η χ kStar f0.leaf₂ f0.colorLeaf₁ +
          socialWalkCost G uCfg.μ η χ (suffixFans idMap idsL (t + 1)) kStar := by
        rw [hsuf_step]
        have h1 := suffixWalkCost_step (G := G) (μ := uCfg.μ) (η := η) (kStar := kStar)
          (χ := χ) hnot_suf
        simp only [hsoc, ↓reduceIte, vertexWalkCost_sum_three huf0] at h1
        exact h1
      have hcnt_step : socialWalkCount uCfg.μ η (suffixFans idMap idsL t) kStar =
          vertexWalkCount uCfg.μ η kStar f0.colorCenter +
          vertexWalkCount uCfg.μ η kStar f0.colorLeaf₁ +
          vertexWalkCount uCfg.μ η kStar f0.colorLeaf₁ +
          socialWalkCount uCfg.μ η (suffixFans idMap idsL (t + 1)) kStar := by
        rw [hsuf_step]
        have h1 := suffixWalkCount_step (μ := uCfg.μ) (η := η) (kStar := kStar) hnot_suf
        simp only [hsoc, ↓reduceIte, vertexWalkCount_sum_three huf0] at h1
        exact h1
      sep_run
    · -- `pu ≠ pv`: `f0` is non-social
      have hnsoc : ¬ IsSocial uCfg.μ η f0 := fun hs => hcond (hsoc_iff.mp hs)
      have hsoc_eq : socialUFans uCfg.μ η (prefixFans idMap idsL (t + 1)) =
          socialUFans uCfg.μ η (prefixFans idMap idsL t) := by
        rw [hpre_step]; ext g; simp only [socialUFans, Finset.mem_filter, Finset.mem_union,
          Finset.mem_singleton]
        constructor
        · rintro ⟨h1 | rfl, hs⟩
          · exact ⟨h1, hs⟩
          · exact absurd hs hnsoc
        · rintro ⟨h1, hs⟩; exact ⟨Or.inl h1, hs⟩
      have hcost_eq : socialWalkCost G uCfg.μ η χ (suffixFans idMap idsL t) kStar =
          socialWalkCost G uCfg.μ η χ (suffixFans idMap idsL (t + 1)) kStar := by
        rw [hsuf_step]
        have h1 := suffixWalkCost_step (G := G) (μ := uCfg.μ) (η := η) (kStar := kStar)
          (χ := χ) hnot_suf
        simpa [hnsoc] using h1
      have hcnt_eq : socialWalkCount uCfg.μ η (suffixFans idMap idsL t) kStar =
          socialWalkCount uCfg.μ η (suffixFans idMap idsL (t + 1)) kStar := by
        rw [hsuf_step]
        have h1 := suffixWalkCount_step (μ := uCfg.μ) (η := η) (kStar := kStar) hnot_suf
        simpa [hnsoc] using h1
      sep_run
      rw [hsoc_eq]; exact hinv_3
  · -- Loop exit: `t = U.card`
    have hpre_full : prefixFans idMap idsL U.card = U := by
      rw [← hidsLen]; exact prefixFans_full hidsFin hI.id_mem_U hUmem
    have hmark_eq : markedUFans uCfg.m U idMap bCur = badUFans G uCfg.μ η χ U kStar := by
      rw [hinv_3, hpre_full]
      exact findBadUFans_eq_badUFans hη hμ hk hproper_u hU hAct
    sep_run
  · -- Loop entry
    have hsuf0 : suffixFans idMap idsL 0 = U := suffixFans_zero hidsFin hI.id_mem_U hUmem
    rw [hsuf0]; unfold findBadSteps; omega
  · simp [markedUFans_replicate_zero, prefixFans, socialUFans]

end VizingDet.Prog
