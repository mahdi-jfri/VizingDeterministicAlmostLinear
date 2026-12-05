module

public import VizingDet.Prog.Sparsify.FindBad

/-!
# Batch pair selection and collection for `Sparsify-Types` (Algorithm 4, lines 4–5)

This file implements lines 4–5 of Algorithm 4 (`Sparsify-Types`) in `O(1)` extra working space
(no `O(η²)` counter table; see `README.md`, "Space"):

* `spCountPairGood` (`MeetsPriv`, cost `220 * |U| + 45`): counts `|𝒰_{i,j} \ marked|` for one
  ordered block pair `1 ≤ i < j ≤ 2η` by scanning the active-ID list `ids[0..|U|-1]`.
* `spPickPair` (`MeetsPriv`, cost `450 * η² * |U| + 350 * η² + 60`): iterates over all
  `1 ≤ i < j ≤ 2η` in `O(1)` extra space, calling `spCountPairGood`, and writes a maximizing
  pair `(i*, i'*) ∈ argmax_{1 ≤ i < j ≤ 2η} |𝒰_{i,j} \ marked|` to `pairOut[0..1]`.
* `spCollectBatch` (`MeetsPriv`, cost `250 * |U| + 60`): scans `ids[0..|U|-1]` once, collecting
  the slot IDs of `𝒱 = 𝒰_{i*,i'*} \ marked` into `batchIds[0..bSz-1]` while zeroing every active
  slot of `badFlag[0..m-1]` on the fly so `badFlag` is returned as `Assn.free badFlag m`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Helper lemmas for `markedUFans`, `orderedBlockPairs`, and prefix scans -/

theorem mem_markedUFans_iff_getD_ne_zero {m : ℕ} {U : Finset (UFan3 ℕ ℕ)}
    {idMap : ℕ → Option (UFan3 ℕ ℕ)} {badL : List ℕ}
    (hMem : ∀ id f, idMap id = some f → f ∈ U)
    (hInj : ∀ id₁ id₂ f, idMap id₁ = some f → idMap id₂ = some f → id₁ = id₂)
    {id : ℕ} {f : UFan3 ℕ ℕ} (hid : id < m) (hslot : idMap id = some f) :
    f ∈ markedUFans m U idMap badL ↔ badL.getD id 0 ≠ 0 := by
  unfold markedUFans
  simp only [Finset.mem_filter, hMem id f hslot, true_and]
  constructor
  · rintro ⟨id', _, hslot', hne⟩
    have heq : id' = id := hInj id' id f hslot' hslot
    subst heq; exact hne
  · intro hne
    exact ⟨id, hid, hslot, hne⟩

theorem mem_ufansOfBlockPair_iff_or {G : EdgeGraph ℕ ℕ} {μ η i j : ℕ}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i < j)
    {χ : ℕ → Option ℕ} {U : Finset (UFan3 ℕ ℕ)}
    (hU : IsSeparableUFans G μ χ U) {f : UFan3 ℕ ℕ} (hfU : f ∈ U) :
    f ∈ ufansOfBlockPair μ η i j U ↔
      (colorBlockIdx μ η f.colorCenter = i ∧ colorBlockIdx μ η f.colorLeaf₁ = j) ∨
      (colorBlockIdx μ η f.colorCenter = j ∧ colorBlockIdx μ η f.colorLeaf₁ = i) := by
  rw [mem_ufansOfBlockPair_iff_minmax hη hμ hi hj hij hU hfU]
  omega

/-- Number of ordered pairs `(a, b)` with `iIdx < a < b ≤ bCnt`. -/
def remainingPairs (bCnt iIdx : ℕ) : ℕ :=
  (bCnt - iIdx) * (bCnt - iIdx - 1) / 2

theorem remainingPairs_step {bCnt iIdx : ℕ} (hi : iIdx < bCnt) :
    remainingPairs bCnt iIdx = (bCnt - (iIdx + 1)) + remainingPairs bCnt (iIdx + 1) := by
  unfold remainingPairs
  set k := bCnt - (iIdx + 1) with hk_def
  have h1 : bCnt - iIdx = k + 1 := by omega
  rw [h1, Nat.add_sub_cancel]
  cases k with
  | zero => simp
  | succ k' =>
    have hmul : (k' + 2) * (k' + 1) = 2 * (k' + 1) + (k' + 1) * k' := by ring
    rw [hmul, Nat.mul_add_div (by omega : 0 < 2)]
    simp

theorem remainingPairs_zero_le (η : ℕ) :
    remainingPairs (2 * η) 0 ≤ 2 * η ^ 2 := by
  unfold remainingPairs
  have h1 : (2 * η - 0) * (2 * η - 0 - 1) ≤ 2 * (2 * η ^ 2) := by
    have : 2 * η - 0 - 1 ≤ 2 * η := by omega
    calc (2 * η - 0) * (2 * η - 0 - 1) ≤ (2 * η) * (2 * η) := by
          apply Nat.mul_le_mul (by omega) this
      _ = 2 * (2 * η ^ 2) := by ring
  exact Nat.div_le_of_le_mul h1

theorem remainingPairs_self (bCnt : ℕ) : remainingPairs bCnt bCnt = 0 := by
  simp [remainingPairs]

/-- Set of ordered pairs `(a, b) ∈ orderedBlockPairs η` processed before row `iIdx`
(i.e. `1 ≤ a ≤ iIdx` and `a < b ≤ 2η`). -/
def pairsBeforeRow (η iIdx : ℕ) : Finset (ℕ × ℕ) :=
  (orderedBlockPairs η).filter fun p => p.1 ≤ iIdx

/-- Set of ordered pairs processed before `(iIdx + 1, iIdx + 1 + jOff + 1)`:
all pairs with `p.1 ≤ iIdx`, plus pairs `(iIdx + 1, b)` with `b ≤ iIdx + 1 + jOff`. -/
def pairsBeforeCell (η iIdx jOff : ℕ) : Finset (ℕ × ℕ) :=
  (orderedBlockPairs η).filter fun p =>
    p.1 ≤ iIdx ∨ (p.1 = iIdx + 1 ∧ p.2 ≤ iIdx + 1 + jOff)

theorem pairsBeforeRow_zero (η : ℕ) : pairsBeforeRow η 0 = ∅ := by
  ext ⟨a, b⟩
  simp only [pairsBeforeRow, Finset.mem_filter, mem_orderedBlockPairs, Finset.notMem_empty,
    iff_false]
  omega

theorem pairsBeforeRow_all (η : ℕ) : pairsBeforeRow η (2 * η) = orderedBlockPairs η := by
  ext ⟨a, b⟩
  simp only [pairsBeforeRow, Finset.mem_filter, mem_orderedBlockPairs, and_iff_left_iff_imp]
  omega

theorem pairsBeforeCell_zero (η iIdx : ℕ) :
    pairsBeforeCell η iIdx 0 = pairsBeforeRow η iIdx := by
  ext ⟨a, b⟩
  simp only [pairsBeforeCell, pairsBeforeRow, Finset.mem_filter, mem_orderedBlockPairs]
  omega

theorem pairsBeforeCell_end {η iIdx : ℕ} (hi : iIdx < 2 * η) :
    pairsBeforeCell η iIdx (2 * η - (iIdx + 1)) = pairsBeforeRow η (iIdx + 1) := by
  ext ⟨a, b⟩
  simp only [pairsBeforeCell, pairsBeforeRow, Finset.mem_filter, mem_orderedBlockPairs]
  omega

theorem pairsBeforeCell_succ {η iIdx jOff : ℕ} (hj : iIdx + 1 + jOff + 1 ≤ 2 * η) :
    pairsBeforeCell η iIdx (jOff + 1) =
      insert (iIdx + 1, iIdx + 1 + jOff + 1) (pairsBeforeCell η iIdx jOff) := by
  ext ⟨a, b⟩
  simp only [pairsBeforeCell, Finset.mem_insert, Finset.mem_filter, mem_orderedBlockPairs,
    Prod.mk.injEq]
  omega

/-! ### Procedure 1: `spCountPairGood` (count `|𝒰_{i,j} \ marked|` for one pair `(i, j)`) -/

/-- Count the active u-fans in `𝒰_{i,j}` whose `badFlag` entry is `0`. -/
wram_def spCountPairGood (fReadRec : ℕ) (uH, r, i, j, ids, sz, badFlag, recBuf) {
  cnt := 0
  for t in 0 .. sz {
    id := mem[ids + t]
    bf := mem[badFlag + id]
    if bf == 0 {
      lv := fReadRec(uH, id, recBuf)
      cu := mem[recBuf + 6]
      cv := mem[recBuf + 7]
      iu := (cu - 1) / r + 1
      iv := (cv - 1) / r + 1
      if iu == i {
        if iv == j {
          cnt := cnt + 1
        }
      } else {
        if iu == j {
          if iv == i {
            cnt := cnt + 1
          }
        }
      }
    }
  }
  return cnt
}

/-- Specification of `spCountPairGood`. -/
def spCountPairGoodSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × DictState × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (uCfg, G, χ, U, idMap, ds, η, i, j, idsL, badL, recL0) args =>
    ⨆ (uH : ℕ) (ids : ℕ) (badFlag : ℕ) (recBuf : ℕ),
      ⌜args = [uH, blockSize uCfg.μ η, i, j, ids, U.card, badFlag, recBuf] ∧
        1 ≤ η ∧ 2 * η ≤ uCfg.μ ∧ (i, j) ∈ orderedBlockPairs η ∧
        IsSeparableUFans G uCfg.μ χ U ∧ TypesInActive uCfg.μ η U ∧
        idsL.Nodup ∧ idsL.toFinset = ufan3IdSet uCfg.m idMap ∧
        BadFlagActiveOnly uCfg.m idMap badL ∧ recL0.length = 9⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list ids idsL * Assn.list badFlag badL * Assn.list recBuf recL0
  post := fun (uCfg, G, _, U, idMap, ds, η, i, j, idsL, badL, _) args r =>
    ⨆ (uH : ℕ) (ids : ℕ) (badFlag : ℕ) (recBuf : ℕ) (recL : List ℕ),
      ⌜args = [uH, blockSize uCfg.μ η, i, j, ids, U.card, badFlag, recBuf] ∧
        r = (ufansOfBlockPair uCfg.μ η i j U \ markedUFans uCfg.m U idMap badL).card ∧
        recL.length = 9⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list ids idsL * Assn.list badFlag badL * Assn.list recBuf recL

theorem spCountPairGood_meetsPriv {w : ℕ} {p : Program} {f fReadRec : ℕ} (hw : 8 < 2 ^ w)
    (hp : p.procs[f]? = some (spCountPairGood fReadRec))
    (hReadRec : MeetsPriv w p fReadRec ((u3ReadRecSpec w).withCost fun _ _ => 135)) :
    MeetsPriv w p f ((spCountPairGoodSpec w).withCost fun x _ =>
      let (_, _, _, U, _, _, _, _, _, _, _, _) := x
      220 * U.card + 45) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hRead := hReadRec isPriv
  sep_enter ⟨uCfg, G, χ, U, idMap, ds, η, i, j, idsL, badL, recL0⟩ with
    hη hμ hij hU hAct hidsNd hidsFin hbadAct hrecL0
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hI := h; have hW := h_1
  sep_apply ufan3DS_intro hI hW
  have hr_pos : 0 < blockSize uCfg.μ η := blockSize_pos hη hμ
  have hidsLen : idsL.length = U.card := ids_length_eq_card hI.card_idSet_eq hidsNd hidsFin
  have hij' : 1 ≤ i ∧ i < j ∧ j ≤ 2 * η := mem_orderedBlockPairs.mp hij
  have hbLen : badL.length = uCfg.m := hbadAct.1
  have h2U : 2 * U.card ≤ uCfg.m := by
    have := hU.toIsSeparable.two_mul_card_le_edges
    rw [hI.edges_eq, Finset.card_range] at this; exact this
  have hcard_lt : U.card < 2 ^ w := by have := hW.rec_lt; omega
  let goodPred : ℕ → Bool := fun id =>
    match idMap id with
    | some f => decide (f ∈ ufansOfBlockPair uCfg.μ η i j U \ markedUFans uCfg.m U idMap badL)
    | none => false
  sep_step
  sep_for
    (fun t (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) =>
      let (cntv, idv, bfv, lvv, cuv, cvv, iuv, ivv, rCur) := st
      ⟨[uH, blockSize uCfg.μ η, i, j, ids, U.card, badFlag, recBuf,
        cntv, t, idv, bfv, lvv, cuv, cvv, iuv, ivv],
       (),
       t ≤ U.card ∧ rCur.length = 9 ∧ cntv = (idsL.take t).countP goodPred,
       (U.card - t) * 210 + 25,
       [ufan3DS w uH uCfg G U idMap ds, Assn.list ids idsL, Assn.list badFlag badL,
        Assn.list recBuf rCur]⟩)
    with ⟨cntv, idv, bfv, lvv, cuv, cvv, iuv, ivv, rCur⟩
  · -- Loop body
    have ht_ids : t < idsL.length := by omega
    obtain ⟨hid_lt_m, f0, hslot⟩ := ids_mem_spec hidsFin (List.getElem_mem ht_ids)
    have hf0U : f0 ∈ U := hI.id_mem_U (idsL[t]'ht_ids) f0 hslot
    have huf0 : IsUFan G uCfg.μ χ f0 := hU.mem_ufan f0 hf0U
    have hid_lt_bad : idsL[t]'ht_ids < badL.length := by omega
    have hcnt_le : (idsL.take t).countP goodPred ≤ U.card := by
      calc (idsL.take t).countP goodPred ≤ (idsL.take t).length := List.countP_le_length
        _ ≤ U.card := by simp [List.length_take, hidsLen]
    have hmarked_iff : f0 ∈ markedUFans uCfg.m U idMap badL ↔ badL.getD (idsL[t]'ht_ids) 0 ≠ 0 :=
      mem_markedUFans_iff_getD_ne_zero hI.id_mem_U hI.id_inj hid_lt_m hslot
    have hgetD_eq : badL.getD (idsL[t]'ht_ids) 0 = badL[idsL[t]'ht_ids]'hid_lt_bad :=
      List.getD_eq_getElem badL 0 hid_lt_bad
    sep_step
    sep_step
    sep_step
    · -- `bf == 0`: not marked bad
      have hnmark : f0 ∉ markedUFans uCfg.m U idMap badL := by
        rw [hmarked_iff, hgetD_eq]; omega
      have hrec_eq : ufan3Record (some f0) =
          [1, f0.center, f0.leaf₁, f0.leaf₂, f0.edge₁, f0.edge₂,
           f0.colorCenter, f0.colorLeaf₁, f0.colorLeaf₂] := rfl
      have hpair_iff := mem_ufansOfBlockPair_iff_or hη hμ hij'.1 (by omega) hij'.2.1 hU hf0U
      sep_step from (uCfg, G, U, idMap, ds, rCur)
      rw [hslot]
      sep_step; simp only [hrec_eq] at hcu; subst hcu
      sep_step; simp only [hrec_eq] at hcv; subst hcv
      have hcu_ge : 1 ≤ f0.colorCenter := (EdgeGraph.mem_miss.mp huf0.colorCenter_miss).1.1
      have hcv_ge : 1 ≤ f0.colorLeaf₁ := (EdgeGraph.mem_miss.mp huf0.colorLeaf₁_miss).1.1
      have hiu_w : (f0.colorCenter - 1) / blockSize uCfg.μ η + 1 < 2 ^ w := by
        have hle : f0.colorCenter ≤ uCfg.μ := (EdgeGraph.mem_miss.mp huf0.colorCenter_miss).1.2
        have : (f0.colorCenter - 1) / blockSize uCfg.μ η ≤ f0.colorCenter - 1 := Nat.div_le_self _ _
        have := hW.μ_lt; omega
      have hiv_w : (f0.colorLeaf₁ - 1) / blockSize uCfg.μ η + 1 < 2 ^ w := by
        have hle : f0.colorLeaf₁ ≤ uCfg.μ := (EdgeGraph.mem_miss.mp huf0.colorLeaf₁_miss).1.2
        have : (f0.colorLeaf₁ - 1) / blockSize uCfg.μ η ≤ f0.colorLeaf₁ - 1 := Nat.div_le_self _ _
        have := hW.μ_lt; omega
      sep_step; subst hiu
      sep_step; subst hiv
      sep_step
      · -- `iu == i`
        sep_step
        · -- `iv == j`: in `𝒰_{i,j} \ marked`
          have hmem : f0 ∈ ufansOfBlockPair uCfg.μ η i j U \ markedUFans uCfg.m U idMap badL :=
            Finset.mem_sdiff.mpr ⟨hpair_iff.mpr (Or.inl ⟨hcond_1, hcond_2⟩), hnmark⟩
          have hgp : goodPred (idsL[t]'ht_ids) = true := by
            simp only [goodPred, hslot, decide_eq_true_eq]; exact hmem
          sep_run
          rw [countP_take_succ _ ht_ids, hinv_2, hgp]; simp
        · -- `iv ≠ j`: not in `𝒰_{i,j} \ marked`
          have hnmem : f0 ∉ ufansOfBlockPair uCfg.μ η i j U \ markedUFans uCfg.m U idMap badL := by
            intro hm
            rcases hpair_iff.mp (Finset.mem_sdiff.mp hm).1 with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hcond_2 h2
            · unfold colorBlockIdx at h1; omega
          have hgp : goodPred (idsL[t]'ht_ids) = false := by
            simp only [goodPred, hslot, decide_eq_false_iff_not]; exact hnmem
          sep_run
          rw [countP_take_succ _ ht_ids, hinv_2, hgp]; simp
      · -- `iu ≠ i`
        sep_step
        · -- `iu == j`
          sep_step
          · -- `iv == i`: in `𝒰_{i,j} \ marked`
            have hmem : f0 ∈ ufansOfBlockPair uCfg.μ η i j U \ markedUFans uCfg.m U idMap badL :=
              Finset.mem_sdiff.mpr ⟨hpair_iff.mpr (Or.inr ⟨hcond_2, hcond_3⟩), hnmark⟩
            have hgp : goodPred (idsL[t]'ht_ids) = true := by
              simp only [goodPred, hslot, decide_eq_true_eq]; exact hmem
            sep_run
            rw [countP_take_succ _ ht_ids, hinv_2, hgp]; simp
          · -- `iv ≠ i`: not in `𝒰_{i,j} \ marked`
            have hnmem : f0 ∉ ufansOfBlockPair uCfg.μ η i j U \ markedUFans uCfg.m U idMap badL := by
              intro hm
              rcases hpair_iff.mp (Finset.mem_sdiff.mp hm).1 with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hcond_1 h1
              · exact hcond_3 h2
            have hgp : goodPred (idsL[t]'ht_ids) = false := by
              simp only [goodPred, hslot, decide_eq_false_iff_not]; exact hnmem
            sep_run
            rw [countP_take_succ _ ht_ids, hinv_2, hgp]; simp
        · -- `iu ≠ i ∧ iu ≠ j`: not in `𝒰_{i,j} \ marked`
          have hnmem : f0 ∉ ufansOfBlockPair uCfg.μ η i j U \ markedUFans uCfg.m U idMap badL := by
            intro hm
            rcases hpair_iff.mp (Finset.mem_sdiff.mp hm).1 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hcond_1 h1
            · exact hcond_2 h1
          have hgp : goodPred (idsL[t]'ht_ids) = false := by
            simp only [goodPred, hslot, decide_eq_false_iff_not]; exact hnmem
          sep_run
          rw [countP_take_succ _ ht_ids, hinv_2, hgp]; simp
    · -- `bf ≠ 0`: marked bad
      have hmark : f0 ∈ markedUFans uCfg.m U idMap badL := by
        rw [hmarked_iff, hgetD_eq]; omega
      have hnmem : f0 ∉ ufansOfBlockPair uCfg.μ η i j U \ markedUFans uCfg.m U idMap badL :=
        fun hm => (Finset.mem_sdiff.mp hm).2 hmark
      have hgp : goodPred (idsL[t]'ht_ids) = false := by
        simp only [goodPred, hslot, decide_eq_false_iff_not]; exact hnmem
      sep_run
      rw [countP_take_succ _ ht_ids, hinv_2, hgp]; simp
  · -- Loop exit
    have hUmem : ∀ f ∈ U, ∃ id < uCfg.m, idMap id = some f := fun f hfU => by
      obtain ⟨id, hid_lt, hslot⟩ := hI.U_mem_id f hfU
      exact ⟨id, by have := hI.fresh_le; omega, hslot⟩
    have hsub : ufansOfBlockPair uCfg.μ η i j U \ markedUFans uCfg.m U idMap badL ⊆ U := by
      intro f hf
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).1
    have hcnt_eq : (idsL.take U.card).countP goodPred =
        (ufansOfBlockPair uCfg.μ η i j U \ markedUFans uCfg.m U idMap badL).card := by
      rw [← hidsLen, List.take_length]
      have hbij := count_ids_eq_card_filter hidsNd hidsFin hI.id_mem_U hUmem hI.id_inj
        (P := fun f => f ∈ ufansOfBlockPair uCfg.μ η i j U \ markedUFans uCfg.m U idMap badL)
      refine Eq.trans ?_ (congrArg Finset.card (by
        ext f; simp only [Finset.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
        exact fun hm => hsub hm :
        U.filter (fun f => decide (f ∈ ufansOfBlockPair uCfg.μ η i j U \
            markedUFans uCfg.m U idMap badL) = true) =
          ufansOfBlockPair uCfg.μ η i j U \ markedUFans uCfg.m U idMap badL))
      convert hbij using 2
      funext id; dsimp only [goodPred]; cases idMap id <;> simp
    have hcnt_final : cntv =
        (ufansOfBlockPair uCfg.μ η i j U \ markedUFans uCfg.m U idMap badL).card :=
      hinv_2.trans hcnt_eq
    sep_run

/-! ### Procedure 2: `spPickPair` (`argmax_{1 ≤ i < j ≤ 2η} |𝒰_{i,j} \ marked|` in `O(1)` space) -/

/-- Pick a maximizing ordered block pair `(i*, i'*) ∈ argmax_{1 ≤ i < j ≤ 2η} |𝒰_{i,j} \ marked|`
in `O(1)` extra space, writing `(i*, i'*)` to `pairOut[0..1]`. -/
wram_def spPickPair (fCountPairGood : ℕ)
    (uH, r, eta, ids, sz, badFlag, recBuf, pairOut) {
  bestI := 1
  bestJ := 2
  bestCnt := 0
  bCnt := 2 * eta
  for iIdx in 0 .. bCnt {
    i := iIdx + 1
    jLen := bCnt - i
    for jOff in 0 .. jLen {
      j := i + jOff + 1
      cnt := fCountPairGood(uH, r, i, j, ids, sz, badFlag, recBuf)
      if bestCnt < cnt {
        bestI := i
        bestJ := j
        bestCnt := cnt
      }
    }
  }
  mem[pairOut] := bestI
  mem[pairOut + 1] := bestJ
  return 0
}

/-- Specification of `spPickPair`. -/
def spPickPairSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × DictState × ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (uCfg, G, χ, U, idMap, ds, η, idsL, badL, recL0, p0, p1) args =>
    ⨆ (uH : ℕ) (ids : ℕ) (badFlag : ℕ) (recBuf : ℕ) (pairOut : ℕ),
      ⌜args = [uH, blockSize uCfg.μ η, η, ids, U.card, badFlag, recBuf, pairOut] ∧
        1 ≤ η ∧ 2 * η ≤ uCfg.μ ∧
        IsSeparableUFans G uCfg.μ χ U ∧ TypesInActive uCfg.μ η U ∧
        idsL.Nodup ∧ idsL.toFinset = ufan3IdSet uCfg.m idMap ∧
        BadFlagActiveOnly uCfg.m idMap badL ∧ recL0.length = 9⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list ids idsL * Assn.list badFlag badL * Assn.list recBuf recL0 *
      (pairOut ↦ p0) * (pairOut + 1 ↦ p1)
  post := fun (uCfg, G, _, U, idMap, ds, η, idsL, badL, _, _, _) args r =>
    ⨆ (uH : ℕ) (ids : ℕ) (badFlag : ℕ) (recBuf : ℕ) (pairOut : ℕ)
      (recL : List ℕ) (iStar : ℕ) (iStar2 : ℕ),
      ⌜args = [uH, blockSize uCfg.μ η, η, ids, U.card, badFlag, recBuf, pairOut] ∧
        r = 0 ∧ recL.length = 9 ∧
        (iStar, iStar2) ∈ orderedBlockPairs η ∧
        ∀ q ∈ orderedBlockPairs η,
          (ufansOfBlockPair uCfg.μ η q.1 q.2 U \ markedUFans uCfg.m U idMap badL).card ≤
            (ufansOfBlockPair uCfg.μ η iStar iStar2 U \ markedUFans uCfg.m U idMap badL).card⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list ids idsL * Assn.list badFlag badL * Assn.list recBuf recL *
      (pairOut ↦ iStar) * (pairOut + 1 ↦ iStar2)

/-- Loop invariant for `spPickPair` after scanning all ordered pairs in `S ⊆ orderedBlockPairs η`. -/
private structure PickPairInv (m μ η : ℕ) (U : Finset (UFan3 ℕ ℕ))
    (idMap : ℕ → Option (UFan3 ℕ ℕ)) (badL : List ℕ) (S : Finset (ℕ × ℕ))
    (bi bj bc : ℕ) : Prop where
  mem_pair : (bi, bj) ∈ orderedBlockPairs η
  cnt_empty : S = ∅ → bi = 1 ∧ bj = 2 ∧ bc = 0
  cnt_nonempty : S.Nonempty →
    bc = (ufansOfBlockPair μ η bi bj U \ markedUFans m U idMap badL).card
  max_so_far : ∀ q ∈ S,
    (ufansOfBlockPair μ η q.1 q.2 U \ markedUFans m U idMap badL).card ≤ bc

private theorem pickPair_inner_entry_credit {η iIdx card : ℕ} (hi : iIdx < 2 * η) :
    (0 : ℤ) ≤
      ↑(remainingPairs (2 * η) iIdx) * (220 * ↑card + 90) + (2 * ↑η - ↑iIdx) * 40 + 40 - 10 -
          ↑((2 * η - (iIdx + 1) - 0) * 9 + 7) -
        ((2 * ↑η - (↑iIdx + 1) - ↑0) * (220 * ↑card + 80) +
              ↑(remainingPairs (2 * η) (iIdx + 1)) * (220 * ↑card + 90) +
            (2 * ↑η - (↑iIdx + 1)) * 40 +
          40) := by
  have hrem := remainingPairs_step (bCnt := 2 * η) hi
  have hrem_z : (remainingPairs (2 * η) iIdx : ℤ) =
      (2 * (η : ℤ) - (iIdx + 1)) + remainingPairs (2 * η) (iIdx + 1) := by
    have h1 : (remainingPairs (2 * η) iIdx : ℤ) =
        ((2 * η - (iIdx + 1) : ℕ) : ℤ) + remainingPairs (2 * η) (iIdx + 1) := by
      exact_mod_cast hrem
    have h2 : ((2 * η - (iIdx + 1) : ℕ) : ℤ) = 2 * (η : ℤ) - (iIdx + 1) := by omega
    omega
  have hsub_z : (((2 * η - (iIdx + 1) - 0) * 9 + 7 : ℕ) : ℤ) =
      (2 * (η : ℤ) - (iIdx + 1)) * 9 + 7 := by
    have h2 : ((2 * η - (iIdx + 1) - 0 : ℕ) : ℤ) = 2 * (η : ℤ) - (iIdx + 1) := by omega
    push_cast; rw [h2]
  rw [hrem_z, hsub_z]
  have hge : (0 : ℤ) ≤ 2 * (η : ℤ) - (iIdx + 1) := by omega
  nlinarith

private theorem pickPair_outer_nat_le {η card : ℕ} (hη : 1 ≤ η) :
    remainingPairs (2 * η) 0 * (220 * card + 90) + (2 * η - 0) * 40 + 40 + ((2 * η - 0) * 9 + 7) + 25 ≤
      450 * η ^ 2 * card + 350 * η ^ 2 + 60 := by
  have hrem0 : remainingPairs (2 * η) 0 ≤ 2 * η ^ 2 := remainingPairs_zero_le η
  have hmul : remainingPairs (2 * η) 0 * (220 * card + 90) ≤
      (2 * η ^ 2) * (220 * card + 90) := Nat.mul_le_mul_right _ hrem0
  have h1 : (2 * η ^ 2) * (220 * card + 90) = 440 * η ^ 2 * card + 180 * η ^ 2 := by ring
  have h2 : 440 * η ^ 2 * card ≤ 450 * η ^ 2 * card :=
    Nat.mul_le_mul_right card (Nat.mul_le_mul_right (η ^ 2) (by omega))
  have h3 : η ≤ η ^ 2 := by nlinarith
  have h4 : 1 ≤ η ^ 2 := by nlinarith
  omega

theorem spPickPair_meetsPriv {w : ℕ} {p : Program} {f fCountPairGood : ℕ} (hw : 8 < 2 ^ w)
    (hp : p.procs[f]? = some (spPickPair fCountPairGood))
    (hCountPair : MeetsPriv w p fCountPairGood ((spCountPairGoodSpec w).withCost fun x _ =>
      let (_, _, _, U, _, _, _, _, _, _, _, _) := x
      220 * U.card + 45)) :
    MeetsPriv w p f ((spPickPairSpec w).withCost fun x _ =>
      let (_, _, _, U, _, _, η, _, _, _, _, _) := x
      450 * η ^ 2 * U.card + 350 * η ^ 2 + 60) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hCnt := hCountPair isPriv
  sep_enter ⟨uCfg, G, χ, U, idMap, ds, η, idsL, badL, recL0, p0, p1⟩ with
    hη hμ hU hAct hidsNd hidsFin hbadAct hrecL0
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hI := h; have hW := h_1
  sep_apply ufan3DS_intro hI hW
  have h2η_w : 2 * η < 2 ^ w := by have := hW.μ_lt; omega
  have h12_mem : (1, 2) ∈ orderedBlockPairs η :=
    mem_orderedBlockPairs.mpr ⟨le_rfl, by omega, by omega⟩
  sep_step; sep_step; sep_step; sep_step
  sep_for
    (fun iIdx (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) =>
      let (bi, bj, bc, iv, jlv, jov, jv, cv, rCur) := st
      ⟨[uH, blockSize uCfg.μ η, η, ids, U.card, badFlag, recBuf, pairOut,
        bi, bj, bc, 2 * η, iIdx, iv, jlv, jov, jv, cv],
       (),
       iIdx ≤ 2 * η ∧ rCur.length = 9 ∧
         PickPairInv uCfg.m uCfg.μ η U idMap badL (pairsBeforeRow η iIdx) bi bj bc,
       remainingPairs (2 * η) iIdx * (220 * U.card + 90) + (2 * η - iIdx) * 40 + 40,
       [ufan3DS w uH uCfg G U idMap ds, Assn.list ids idsL, Assn.list badFlag badL,
        Assn.list recBuf rCur, pairOut ↦ p0, pairOut + 1 ↦ p1]⟩)
    with ⟨bi, bj, bc, iv, jlv, jov, jv, cv, rCur⟩
  · -- Outer loop body (`iIdx < 2 * η`)
    have hrem_step := remainingPairs_step (bCnt := 2 * η) (by omega : iIdx < 2 * η)
    sep_step
    sep_step; subst hjLen
    sep_for
      (fun jOff (ist : ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) =>
        let (biIn, bjIn, bcIn, jvIn, cvIn, rIn) := ist
        ⟨[uH, blockSize uCfg.μ η, η, ids, U.card, badFlag, recBuf, pairOut,
          biIn, bjIn, bcIn, 2 * η, iIdx, iIdx + 1, 2 * η - (iIdx + 1), jOff, jvIn, cvIn],
         (),
         jOff ≤ 2 * η - (iIdx + 1) ∧ rIn.length = 9 ∧
           PickPairInv uCfg.m uCfg.μ η U idMap badL (pairsBeforeCell η iIdx jOff) biIn bjIn bcIn,
         (2 * η - (iIdx + 1) - jOff) * (220 * U.card + 80) +
           remainingPairs (2 * η) (iIdx + 1) * (220 * U.card + 90) +
           (2 * η - (iIdx + 1)) * 40 + 40,
         [ufan3DS w uH uCfg G U idMap ds, Assn.list ids idsL, Assn.list badFlag badL,
          Assn.list recBuf rIn, pairOut ↦ p0, pairOut + 1 ↦ p1]⟩)
      with ⟨biIn, bjIn, bcIn, jvIn, cvIn, rIn⟩
    · -- Inner loop body (`jOff < 2 * η - (iIdx + 1)`)
      have hij_mem : (iIdx + 1, iIdx + 1 + jOff + 1) ∈ orderedBlockPairs η :=
        mem_orderedBlockPairs.mpr ⟨by omega, by omega, by omega⟩
      have hcell_succ := pairsBeforeCell_succ (η := η) (iIdx := iIdx) (jOff := jOff) (by omega)
      sep_step; subst hj
      sep_step from (uCfg, G, χ, U, idMap, ds, η, iIdx + 1, iIdx + 1 + jOff + 1, idsL, badL, rIn) with
        hrecIn
      sep_step
      · -- `bestCnt < cnt`: update `(bestI, bestJ, bestCnt)`
        sep_run
        subst_vars
        exact {
          mem_pair := hij_mem
          cnt_empty := fun hemp => by
            exfalso
            have hmem : (iIdx + 1, iIdx + 1 + jOff + 1) ∈ pairsBeforeCell η iIdx (jOff + 1) := by
              rw [hcell_succ]; exact Finset.mem_insert_self _ _
            rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
          cnt_nonempty := fun _ => rfl
          max_so_far := fun q hq => by
            rw [hcell_succ, Finset.mem_insert] at hq
            rcases hq with rfl | hq'
            · exact le_rfl
            · have := hinv_3_2.max_so_far q hq'; omega
        }
      · -- `cnt ≤ bestCnt`: keep `(bestI, bestJ, bestCnt)`
        sep_run
        refine {
          mem_pair := hinv_3_2.mem_pair
          cnt_empty := fun hemp => by
            exfalso
            have hmem : (iIdx + 1, iIdx + 1 + jOff + 1) ∈ pairsBeforeCell η iIdx (jOff + 1) := by
              rw [hcell_succ]; exact Finset.mem_insert_self _ _
            rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
          cnt_nonempty := fun _ => ?_
          max_so_far := fun q hq => by
            rw [hcell_succ, Finset.mem_insert] at hq
            rcases hq with rfl | hq'
            · dsimp only; omega
            · exact hinv_3_2.max_so_far q hq'
        }
        by_cases hne : (pairsBeforeCell η iIdx jOff).Nonempty
        · exact hinv_3_2.cnt_nonempty hne
        · have hemp : pairsBeforeCell η iIdx jOff = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
          have h0 := hinv_3_2.cnt_empty hemp
          have hi0 : iIdx = 0 := by
            by_contra hne0
            have : (1, 2) ∈ pairsBeforeCell η iIdx jOff := by
              simp only [pairsBeforeCell, Finset.mem_filter, h12_mem, true_and]; omega
            rw [hemp] at this; exact Finset.notMem_empty _ this
          have hj0 : jOff = 0 := by
            by_contra hne0
            have : (1, 2) ∈ pairsBeforeCell η iIdx jOff := by
              simp only [pairsBeforeCell, Finset.mem_filter, h12_mem, true_and]; omega
            rw [hemp] at this; exact Finset.notMem_empty _ this
          subst hi0; subst hj0
          rw [h0.1, h0.2.1, h0.2.2]
          subst_vars
          rw [h0.2.2] at hcond
          exact (Nat.le_zero.mp hcond).symm
    · -- Inner loop entry credit
      exact pickPair_inner_entry_credit (by omega : iIdx < 2 * η)
    · -- Inner loop entry inv
      rw [pairsBeforeCell_zero]; exact hinv_2
    · -- Inner loop exit inv
      rw [← pairsBeforeCell_end (by omega : iIdx < 2 * η)]
      exact hinv_3_2
  · -- Outer loop exit (`iIdx = 2 * η`)
    have hbi_w : bi < 2 ^ w := by
      have := mem_orderedBlockPairs.mp hinv_2.mem_pair; omega
    have hbj_w : bj < 2 ^ w := by
      have := mem_orderedBlockPairs.mp hinv_2.mem_pair; omega
    have hall := pairsBeforeRow_all η
    have hne_all : (orderedBlockPairs η).Nonempty := orderedBlockPairs_nonempty hη
    have hbc_eq : bc =
        (ufansOfBlockPair uCfg.μ η bi bj U \ markedUFans uCfg.m U idMap badL).card :=
      hinv_2.cnt_nonempty (hall.symm ▸ hne_all)
    sep_run
    · exact hinv_2.mem_pair
    · intro q hq
      rw [← hbc_eq]
      exact hinv_2.max_so_far q (hall.symm ▸ hq)
  · -- Outer loop entry (`iIdx = 0`)
    have hle := pickPair_outer_nat_le (card := U.card) hη
    have hle_z : (remainingPairs (2 * η) 0 : ℤ) * (220 * ↑U.card + 90) +
        2 * ↑η * 40 + 40 + (2 * ↑η * 9 + 7) + 25 ≤
        450 * ↑(η ^ 2) * ↑U.card + 350 * ↑(η ^ 2) + 60 := by
      have h1 : ((remainingPairs (2 * η) 0 * (220 * U.card + 90) + (2 * η - 0) * 40 + 40 +
          ((2 * η - 0) * 9 + 7) + 25 : ℕ) : ℤ) ≤
          ((450 * η ^ 2 * U.card + 350 * η ^ 2 + 60 : ℕ) : ℤ) := by exact_mod_cast hle
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.sub_zero] using h1
    have hcast1 : ((450 * η ^ 2 * U.card + 350 * η ^ 2 + 60 : ℕ) : ℤ) =
        450 * ↑(η ^ 2) * ↑U.card + 350 * ↑(η ^ 2) + 60 := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have hcast2 : (((2 * η - 0) * 9 + 8 : ℕ) : ℤ) = 2 * ↑η * 9 + 8 := by omega
    rw [hcast1, hcast2]
    omega
  · -- Initial `PickPairInv` at `iIdx = 0`
    refine ⟨h12_mem, fun _ => ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
    · intro hne; rw [pairsBeforeRow_zero] at hne; exact (Finset.not_nonempty_empty hne).elim
    · intro q hq; rw [pairsBeforeRow_zero] at hq; exact (Finset.notMem_empty _ hq).elim

/-! ### Procedure 3: `spCollectBatch` (collect `𝒱 = 𝒰_{i*,i'*} \ marked` and clear `badFlag`) -/

/-- Collect slot IDs of `𝒱 = 𝒰_{i*,i'*} \ marked` into `batchIds[0..bSz-1]` and simultaneously
zero `badFlag[id]` for every active ID `id`, restoring `Assn.free badFlag m`. Returns `bSz`. -/
wram_def spCollectBatch (fReadRec : ℕ)
    (uH, r, iStar, iStar2, ids, sz, badFlag, batchIds, recBuf) {
  bSz := 0
  for t in 0 .. sz {
    id := mem[ids + t]
    bf := mem[badFlag + id]
    mem[badFlag + id] := 0
    if bf == 0 {
      lv := fReadRec(uH, id, recBuf)
      cu := mem[recBuf + 6]
      cv := mem[recBuf + 7]
      iu := (cu - 1) / r + 1
      iv := (cv - 1) / r + 1
      if iu == iStar {
        if iv == iStar2 {
          mem[batchIds + bSz] := id
          bSz := bSz + 1
        }
      } else {
        if iu == iStar2 {
          if iv == iStar {
            mem[batchIds + bSz] := id
            bSz := bSz + 1
          }
        }
      }
    }
  }
  return bSz
}

/-- Specification of `spCollectBatch`. -/
def spCollectBatchSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × DictState × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (uCfg, G, χ, U, idMap, ds, η, iStar, iStar2, idsL, badL, recL0) args =>
    ⨆ (uH : ℕ) (ids : ℕ) (badFlag : ℕ) (batchIds : ℕ) (recBuf : ℕ),
      ⌜args = [uH, blockSize uCfg.μ η, iStar, iStar2, ids, U.card, badFlag, batchIds, recBuf] ∧
        1 ≤ η ∧ 2 * η ≤ uCfg.μ ∧ (iStar, iStar2) ∈ orderedBlockPairs η ∧
        IsSeparableUFans G uCfg.μ χ U ∧ TypesInActive uCfg.μ η U ∧
        idsL.Nodup ∧ idsL.toFinset = ufan3IdSet uCfg.m idMap ∧
        BadFlagActiveOnly uCfg.m idMap badL ∧ recL0.length = 9⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list ids idsL * Assn.list badFlag badL *
      Assn.free batchIds uCfg.m * Assn.list recBuf recL0
  post := fun (uCfg, G, _, U, idMap, ds, η, iStar, iStar2, idsL, badL, _) args r =>
    ⨆ (uH : ℕ) (ids : ℕ) (badFlag : ℕ) (batchIds : ℕ) (recBuf : ℕ)
      (batchL : List ℕ) (recL : List ℕ),
      let V' := ufansOfBlockPair uCfg.μ η iStar iStar2 U \ markedUFans uCfg.m U idMap badL
      ⌜args = [uH, blockSize uCfg.μ η, iStar, iStar2, ids, U.card, badFlag, batchIds, recBuf] ∧
        r = V'.card ∧ batchL.length = uCfg.m ∧ recL.length = 9 ∧
        (batchL.take r).Nodup ∧
        (batchL.take r).toFinset =
          (ufan3IdSet uCfg.m idMap).filter (fun id =>
            (match idMap id with | some f => decide (f ∈ V') | none => false) = true)⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list ids idsL * Assn.free badFlag uCfg.m *
      Assn.list batchIds batchL * Assn.list recBuf recL

private theorem take_succ_append {α : Type*} (l : List α) {t : ℕ} (ht : t < l.length) :
    l.take (t + 1) = l.take t ++ [l[t]'ht] := by
  apply List.ext_getElem
  · simp [List.length_take, ht]
  · intro idx h1 h2
    simp only [List.length_take] at h1
    by_cases hlt : idx < t
    · rw [List.getElem_take, List.getElem_append_left (by simp [List.length_take]; omega),
        List.getElem_take]
    · have heq : idx = t := by omega
      subst heq
      rw [List.getElem_take, List.getElem_append_right (by simp [List.length_take, Nat.le_of_lt ht])]
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt ht)]

private theorem take_set_succ {α : Type*} (l : List α) {k : ℕ} (hk : k < l.length) (x : α) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  apply List.ext_getElem
  · simp [List.length_take]; omega
  · intro idx h1 h2
    simp only [List.length_take, List.length_set] at h1
    by_cases hlt : idx < k
    · rw [List.getElem_take, List.getElem_set_of_ne (by omega),
        List.getElem_append_left (by simp [List.length_take]; omega), List.getElem_take]
    · have heq : idx = k := by omega
      subst heq
      rw [List.getElem_take, List.getElem_set_self,
        List.getElem_append_right (by simp [List.length_take, Nat.le_of_lt hk])]
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]

private theorem list_eq_replicate_zero_of_getElem_zero {l : List ℕ} {m : ℕ}
    (hlen : l.length = m) (hz : ∀ i (hi : i < l.length), l[i] = 0) :
    l = List.replicate m 0 := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp [hz i h1]

theorem spCollectBatch_meetsPriv {w : ℕ} {p : Program} {f fReadRec : ℕ} (hw : 8 < 2 ^ w)
    (hp : p.procs[f]? = some (spCollectBatch fReadRec))
    (hReadRec : MeetsPriv w p fReadRec ((u3ReadRecSpec w).withCost fun _ _ => 135)) :
    MeetsPriv w p f ((spCollectBatchSpec w).withCost fun x _ =>
      let (_, _, _, U, _, _, _, _, _, _, _, _) := x
      250 * U.card + 60) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hRead := hReadRec isPriv
  sep_enter ⟨uCfg, G, χ, U, idMap, ds, η, iStar, iStar2, idsL, badL, recL0⟩ with
    hη hμ hij hU hAct hidsNd hidsFin hbadAct hrecL0
  sep_apply (show Assn.free batchIds uCfg.m = Assn.list batchIds (List.replicate uCfg.m 0) by rfl)
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hI := h; have hW := h_1
  sep_apply ufan3DS_intro hI hW
  have hr_pos : 0 < blockSize uCfg.μ η := blockSize_pos hη hμ
  have hidsLen : idsL.length = U.card := ids_length_eq_card hI.card_idSet_eq hidsNd hidsFin
  have hij' : 1 ≤ iStar ∧ iStar < iStar2 ∧ iStar2 ≤ 2 * η := mem_orderedBlockPairs.mp hij
  have hbLen : badL.length = uCfg.m := hbadAct.1
  have h2U : 2 * U.card ≤ uCfg.m := by
    have := hU.toIsSeparable.two_mul_card_le_edges
    rw [hI.edges_eq, Finset.card_range] at this; exact this
  have hcard_lt : U.card < 2 ^ w := by have := hW.rec_lt; omega
  let V' : Finset (UFan3 ℕ ℕ) :=
    ufansOfBlockPair uCfg.μ η iStar iStar2 U \ markedUFans uCfg.m U idMap badL
  let goodPred : ℕ → Bool := fun id =>
    match idMap id with
    | some f => decide (f ∈ V')
    | none => false
  sep_step
  sep_for
    (fun t (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) =>
      let (bSzv, idv, bfv, lvv, cuv, cvv, iuv, ivv, bCur, batchCur, rCur) := st
      ⟨[uH, blockSize uCfg.μ η, iStar, iStar2, ids, U.card, badFlag, batchIds, recBuf,
        bSzv, t, idv, bfv, lvv, cuv, cvv, iuv, ivv],
       (),
       t ≤ U.card ∧ bCur.length = uCfg.m ∧ batchCur.length = uCfg.m ∧ rCur.length = 9 ∧
         (∀ id < uCfg.m, bCur.getD id 0 = if id ∈ idsL.take t then 0 else badL.getD id 0) ∧
         bSzv = ((idsL.take t).filter goodPred).length ∧
         batchCur.take bSzv = (idsL.take t).filter goodPred,
       (U.card - t) * 240 + 35,
       [ufan3DS w uH uCfg G U idMap ds, Assn.list ids idsL, Assn.list badFlag bCur,
        Assn.list batchIds batchCur, Assn.list recBuf rCur]⟩)
    with ⟨bSzv, idv, bfv, lvv, cuv, cvv, iuv, ivv, bCur, batchCur, rCur⟩
  · -- Loop body
    have ht_ids : t < idsL.length := by omega
    obtain ⟨hid_lt_m, f0, hslot⟩ := ids_mem_spec hidsFin (List.getElem_mem ht_ids)
    have hf0U : f0 ∈ U := hI.id_mem_U (idsL[t]'ht_ids) f0 hslot
    have huf0 : IsUFan G uCfg.μ χ f0 := hU.mem_ufan f0 hf0U
    have hid_lt_bCur : idsL[t]'ht_ids < bCur.length := by omega
    have hnot_in_take : idsL[t]'ht_ids ∉ idsL.take t := by
      intro hmem
      rw [List.mem_iff_getElem] at hmem
      rcases hmem with ⟨s, hs, hget⟩
      simp only [List.length_take] at hs
      rw [List.getElem_take] at hget
      have hsq : s = t := (List.nodup_iff_injective_getElem.mp hidsNd)
        (a₁ := ⟨s, by omega⟩) (a₂ := ⟨t, ht_ids⟩) hget |> congrArg Fin.val
      omega
    have hbf_eq : bCur[idsL[t]'ht_ids]'hid_lt_bCur = badL.getD (idsL[t]'ht_ids) 0 := by
      have h1 := hinv_4 (idsL[t]'ht_ids) hid_lt_m
      simp only [hnot_in_take, ↓reduceIte] at h1
      rw [← List.getD_eq_getElem bCur 0 hid_lt_bCur]
      exact h1
    have htake_succ : idsL.take (t + 1) = idsL.take t ++ [idsL[t]'ht_ids] :=
      take_succ_append idsL ht_ids
    have hzero_next : ∀ id < uCfg.m,
        (bCur.set (idsL[t]'ht_ids) 0).getD id 0 =
          if id ∈ idsL.take (t + 1) then 0 else badL.getD id 0 := by
      intro id hid
      have hlt_set : id < (bCur.set (idsL[t]'ht_ids) 0).length := by simp [hinv_1, hid]
      have hlt_b : id < bCur.length := by omega
      rw [List.getD_eq_getElem _ 0 hlt_set]
      by_cases heq : id = idsL[t]'ht_ids
      · subst heq
        have hmem_s : idsL[t]'ht_ids ∈ idsL.take (t + 1) := by
          simp only [htake_succ, List.mem_append, List.mem_singleton, or_true]
        simp [hmem_s]
      · have hmem_iff : (id ∈ idsL.take (t + 1)) ↔ (id ∈ idsL.take t) := by
          simp only [htake_succ, List.mem_append, List.mem_singleton, heq, or_false]
        rw [List.getElem_set_of_ne (Ne.symm heq), ← List.getD_eq_getElem bCur 0 hlt_b,
          hinv_4 id hid, if_congr hmem_iff rfl rfl]
    have hbSz_le_t : bSzv ≤ t := by
      rw [hinv_5]
      calc ((idsL.take t).filter goodPred).length ≤ (idsL.take t).length :=
            List.length_filter_le _ _
        _ ≤ t := by simp [List.length_take]
    have hbSz_lt_m : bSzv < batchCur.length := by omega
    have hmarked_iff : f0 ∈ markedUFans uCfg.m U idMap badL ↔ badL.getD (idsL[t]'ht_ids) 0 ≠ 0 :=
      mem_markedUFans_iff_getD_ne_zero hI.id_mem_U hI.id_inj hid_lt_m hslot
    sep_step
    sep_step
    sep_step
    sep_step
    · -- `bf == 0`: not marked bad
      have hnmark : f0 ∉ markedUFans uCfg.m U idMap badL := by
        rw [hmarked_iff, ← hbf_eq]; omega
      have hrec_eq : ufan3Record (some f0) =
          [1, f0.center, f0.leaf₁, f0.leaf₂, f0.edge₁, f0.edge₂,
           f0.colorCenter, f0.colorLeaf₁, f0.colorLeaf₂] := rfl
      have hpair_iff := mem_ufansOfBlockPair_iff_or hη hμ hij'.1 (by omega) hij'.2.1 hU hf0U
      sep_step from (uCfg, G, U, idMap, ds, rCur)
      rw [hslot]
      sep_step; simp only [hrec_eq] at hcu; subst hcu
      sep_step; simp only [hrec_eq] at hcv; subst hcv
      have hcu_ge : 1 ≤ f0.colorCenter := (EdgeGraph.mem_miss.mp huf0.colorCenter_miss).1.1
      have hcv_ge : 1 ≤ f0.colorLeaf₁ := (EdgeGraph.mem_miss.mp huf0.colorLeaf₁_miss).1.1
      have hiu_w : (f0.colorCenter - 1) / blockSize uCfg.μ η + 1 < 2 ^ w := by
        have hle : f0.colorCenter ≤ uCfg.μ := (EdgeGraph.mem_miss.mp huf0.colorCenter_miss).1.2
        have : (f0.colorCenter - 1) / blockSize uCfg.μ η ≤ f0.colorCenter - 1 := Nat.div_le_self _ _
        have := hW.μ_lt; omega
      have hiv_w : (f0.colorLeaf₁ - 1) / blockSize uCfg.μ η + 1 < 2 ^ w := by
        have hle : f0.colorLeaf₁ ≤ uCfg.μ := (EdgeGraph.mem_miss.mp huf0.colorLeaf₁_miss).1.2
        have : (f0.colorLeaf₁ - 1) / blockSize uCfg.μ η ≤ f0.colorLeaf₁ - 1 := Nat.div_le_self _ _
        have := hW.μ_lt; omega
      sep_step; subst hiu
      sep_step; subst hiv
      sep_step
      · -- `iu == iStar`
        sep_step
        · -- `iv == iStar2`: add to `batchIds`
          have hmem : f0 ∈ V' :=
            Finset.mem_sdiff.mpr ⟨hpair_iff.mpr (Or.inl ⟨hcond_1, hcond_2⟩), hnmark⟩
          have hgp : goodPred (idsL[t]'ht_ids) = true := by
            simp only [goodPred, hslot, decide_eq_true_eq]; exact hmem
          sep_run
          · rw [htake_succ, List.filter_append, List.filter_cons_of_pos hgp, List.filter_nil,
              List.length_append, List.length_singleton, hinv_5]
          · rw [take_set_succ _ hbSz_lt_m, hinv_6, htake_succ, List.filter_append,
              List.filter_cons_of_pos hgp, List.filter_nil]
        · -- `iv ≠ iStar2`: skip
          have hnmem : f0 ∉ V' := by
            intro hm
            rcases hpair_iff.mp (Finset.mem_sdiff.mp hm).1 with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hcond_2 h2
            · unfold colorBlockIdx at h1; omega
          have hgp : goodPred (idsL[t]'ht_ids) = false := by
            simp only [goodPred, hslot, decide_eq_false_iff_not]; exact hnmem
          sep_run
          · rw [htake_succ, List.filter_append, List.filter_cons_of_neg (by simp [hgp]),
              List.filter_nil, List.append_nil, hinv_5]
          · rw [htake_succ, List.filter_append, List.filter_cons_of_neg (by simp [hgp]),
              List.filter_nil, List.append_nil, hinv_6]
      · -- `iu ≠ iStar`
        sep_step
        · -- `iu == iStar2`
          sep_step
          · -- `iv == iStar`: add to `batchIds`
            have hmem : f0 ∈ V' :=
              Finset.mem_sdiff.mpr ⟨hpair_iff.mpr (Or.inr ⟨hcond_2, hcond_3⟩), hnmark⟩
            have hgp : goodPred (idsL[t]'ht_ids) = true := by
              simp only [goodPred, hslot, decide_eq_true_eq]; exact hmem
            sep_run
            · rw [htake_succ, List.filter_append, List.filter_cons_of_pos hgp, List.filter_nil,
                List.length_append, List.length_singleton, hinv_5]
            · rw [take_set_succ _ hbSz_lt_m, hinv_6, htake_succ, List.filter_append,
                List.filter_cons_of_pos hgp, List.filter_nil]
          · -- `iv ≠ iStar`: skip
            have hnmem : f0 ∉ V' := by
              intro hm
              rcases hpair_iff.mp (Finset.mem_sdiff.mp hm).1 with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hcond_1 h1
              · exact hcond_3 h2
            have hgp : goodPred (idsL[t]'ht_ids) = false := by
              simp only [goodPred, hslot, decide_eq_false_iff_not]; exact hnmem
            sep_run
            · rw [htake_succ, List.filter_append, List.filter_cons_of_neg (by simp [hgp]),
                List.filter_nil, List.append_nil, hinv_5]
            · rw [htake_succ, List.filter_append, List.filter_cons_of_neg (by simp [hgp]),
                List.filter_nil, List.append_nil, hinv_6]
        · -- `iu ≠ iStar ∧ iu ≠ iStar2`: skip
          have hnmem : f0 ∉ V' := by
            intro hm
            rcases hpair_iff.mp (Finset.mem_sdiff.mp hm).1 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hcond_1 h1
            · exact hcond_2 h1
          have hgp : goodPred (idsL[t]'ht_ids) = false := by
            simp only [goodPred, hslot, decide_eq_false_iff_not]; exact hnmem
          sep_run
          · rw [htake_succ, List.filter_append, List.filter_cons_of_neg (by simp [hgp]),
              List.filter_nil, List.append_nil, hinv_5]
          · rw [htake_succ, List.filter_append, List.filter_cons_of_neg (by simp [hgp]),
              List.filter_nil, List.append_nil, hinv_6]
    · -- `bf ≠ 0`: marked bad
      have hmark : f0 ∈ markedUFans uCfg.m U idMap badL := by
        rw [hmarked_iff, ← hbf_eq]; omega
      have hnmem : f0 ∉ V' := fun hm => (Finset.mem_sdiff.mp hm).2 hmark
      have hgp : goodPred (idsL[t]'ht_ids) = false := by
        simp only [goodPred, hslot, decide_eq_false_iff_not]; exact hnmem
      sep_run
      · rw [htake_succ, List.filter_append, List.filter_cons_of_neg (by simp [hgp]),
          List.filter_nil, List.append_nil, hinv_5]
      · rw [htake_succ, List.filter_append, List.filter_cons_of_neg (by simp [hgp]),
          List.filter_nil, List.append_nil, hinv_6]
  · -- Loop exit (`t = U.card`)
    have hbEnd_zero : bCur = List.replicate uCfg.m 0 := by
      apply list_eq_replicate_zero_of_getElem_zero hinv_1
      intro id hid
      have hid_m : id < uCfg.m := by omega
      have hval := hinv_4 id hid_m
      rw [← hidsLen, List.take_length, List.getD_eq_getElem bCur 0 hid] at hval
      rw [hval]
      split_ifs with hmem
      · rfl
      · by_cases hslot : idMap id = none
        · exact hbadAct.2 id hid_m hslot
        · exfalso; apply hmem
          rw [← List.mem_toFinset, hidsFin]
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hid_m, by cases h : idMap id <;> simp_all⟩
    have htake_full : batchCur.take bSzv = idsL.filter goodPred := by
      rw [hinv_6, ← hidsLen, List.take_length]
    have hUmem : ∀ f ∈ U, ∃ id < uCfg.m, idMap id = some f := fun f hfU => by
      obtain ⟨id, hid_lt, hslot⟩ := hI.U_mem_id f hfU
      exact ⟨id, by have := hI.fresh_le; omega, hslot⟩
    have hsub : V' ⊆ U := fun f hf => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).1
    have hbSz_eq : bSzv = V'.card := by
      rw [hinv_5, ← hidsLen, List.take_length, ← List.countP_eq_length_filter]
      have hbij := count_ids_eq_card_filter hidsNd hidsFin hI.id_mem_U hUmem hI.id_inj
        (P := fun f => f ∈ V')
      refine Eq.trans ?_ (congrArg Finset.card (by
        ext f; simp only [Finset.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
        exact fun hm => hsub hm :
        U.filter (fun f => decide (f ∈ V') = true) = V'))
      convert hbij using 2
    have hnd_batch : (batchCur.take bSzv).Nodup := by
      rw [htake_full]; exact hidsNd.filter goodPred
    have hfin_batch : (batchCur.take bSzv).toFinset =
        (ufan3IdSet uCfg.m idMap).filter (fun id =>
          (match idMap id with | some f => decide (f ∈ V') | none => false) = true) := by
      rw [htake_full, ← hidsFin]
      ext id
      simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, goodPred]
    rw [hbEnd_zero]
    sep_apply (show Assn.list badFlag (List.replicate uCfg.m 0) = Assn.free badFlag uCfg.m by rfl)
    sep_run

end VizingDet.Prog
