module

public import VizingDet.Prog.Extend.Classify

/-!
# Heavy-Child Selection and Light-Subproblem Offsets (`Extend-Coloring`)

After `extClassifyFans` and `extClassifyEdges` compute `fanCnt[k] = |Ũ_k|` and `edgeCnt[k] = |E_k|`
for `k < η`, this file selects a heaviest non-empty subproblem `kStar` and computes the packed
offsets for all remaining ("light") non-empty subproblems:

1. `extFindHeavy (eta, fanCnt, edgeCnt)`: scans `k ∈ [0, η)` and returns `kStar < η` maximizing
   `edgeCnt[k]` among `k` with `0 < fanCnt[k]`. Every light subproblem `k ≠ kStar` then satisfies
   `2 * |E_k| ≤ m`.
2. `extComputeOffsets (eta, kStar, fanCnt, edgeCnt, edgeOff, fanOff, lightMeta, outBuf)`: computes
   the prefix-sum offsets `edgeOff[k]`, `fanOff[k]`, fills `lightMeta[3*t .. 3*t+2] = [k, |E_k|, |Ũ_k|]`
   for each light non-empty subproblem, and writes `[kStar, |E_{kStar}|, |Ũ_{kStar}|, tLight]`
   into `outBuf[0..3]`.

Both procedures run in `O(η + 1)` steps with zero dynamic allocation.
-/

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

@[expose] public section

/-! ### Deterministic prefix definitions for light subproblems -/

/-- Whether subproblem `k` is a light (non-heavy) non-empty subproblem. -/
def isLightNonEmpty (fanCntL : List ℕ) (kStar k : ℕ) : Bool :=
  decide (k ≠ kStar ∧ 0 < fanCntL.getD k 0)

/-- Ordered list of light non-empty subproblem indices `< n`. -/
def lightKsPrefix (fanCntL : List ℕ) (kStar n : ℕ) : List ℕ :=
  (List.range n).filter (isLightNonEmpty fanCntL kStar)

/-- Total edges in light non-empty subproblems `< n`. -/
def lightEdgeSumPrefix (fanCntL edgeCntL : List ℕ) (kStar n : ℕ) : ℕ :=
  ((lightKsPrefix fanCntL kStar n).map (fun j => edgeCntL.getD j 0)).sum

/-- Total u-fans in light non-empty subproblems `< n`. -/
def lightFanSumPrefix (fanCntL : List ℕ) (kStar n : ℕ) : ℕ :=
  ((lightKsPrefix fanCntL kStar n).map (fun j => fanCntL.getD j 0)).sum

/-- Flattened 3-word metadata `[k, edgeCnt[k], fanCnt[k]]` for light non-empty subproblems `< n`. -/
def lightMetaPrefix (fanCntL edgeCntL : List ℕ) (kStar n : ℕ) : List ℕ :=
  (lightKsPrefix fanCntL kStar n).flatMap (fun j => [j, edgeCntL.getD j 0, fanCntL.getD j 0])

theorem mem_lightKsPrefix {fanCntL : List ℕ} {kStar n k : ℕ} :
    k ∈ lightKsPrefix fanCntL kStar n ↔ k < n ∧ k ≠ kStar ∧ 0 < fanCntL.getD k 0 := by
  simp [lightKsPrefix, isLightNonEmpty]

theorem lightKsPrefix_nodup (fanCntL : List ℕ) (kStar n : ℕ) :
    (lightKsPrefix fanCntL kStar n).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem lightKsPrefix_zero (fanCntL : List ℕ) (kStar : ℕ) :
    lightKsPrefix fanCntL kStar 0 = [] := rfl

theorem lightKsPrefix_succ (fanCntL : List ℕ) (kStar n : ℕ) :
    lightKsPrefix fanCntL kStar (n + 1) =
      if n ≠ kStar ∧ 0 < fanCntL.getD n 0 then lightKsPrefix fanCntL kStar n ++ [n]
      else lightKsPrefix fanCntL kStar n := by
  unfold lightKsPrefix
  rw [List.range_succ, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, isLightNonEmpty, decide_eq_true_eq]
  split_ifs <;> simp

theorem lightEdgeSumPrefix_zero (fanCntL edgeCntL : List ℕ) (kStar : ℕ) :
    lightEdgeSumPrefix fanCntL edgeCntL kStar 0 = 0 := rfl

theorem lightEdgeSumPrefix_succ (fanCntL edgeCntL : List ℕ) (kStar n : ℕ) :
    lightEdgeSumPrefix fanCntL edgeCntL kStar (n + 1) =
      if n ≠ kStar ∧ 0 < fanCntL.getD n 0
      then lightEdgeSumPrefix fanCntL edgeCntL kStar n + edgeCntL.getD n 0
      else lightEdgeSumPrefix fanCntL edgeCntL kStar n := by
  unfold lightEdgeSumPrefix
  rw [lightKsPrefix_succ]
  split_ifs <;> simp

theorem lightFanSumPrefix_zero (fanCntL : List ℕ) (kStar : ℕ) :
    lightFanSumPrefix fanCntL kStar 0 = 0 := rfl

theorem lightFanSumPrefix_succ (fanCntL : List ℕ) (kStar n : ℕ) :
    lightFanSumPrefix fanCntL kStar (n + 1) =
      if n ≠ kStar ∧ 0 < fanCntL.getD n 0
      then lightFanSumPrefix fanCntL kStar n + fanCntL.getD n 0
      else lightFanSumPrefix fanCntL kStar n := by
  unfold lightFanSumPrefix
  rw [lightKsPrefix_succ]
  split_ifs <;> simp

theorem lightMetaPrefix_zero (fanCntL edgeCntL : List ℕ) (kStar : ℕ) :
    lightMetaPrefix fanCntL edgeCntL kStar 0 = [] := rfl

theorem lightMetaPrefix_succ (fanCntL edgeCntL : List ℕ) (kStar n : ℕ) :
    lightMetaPrefix fanCntL edgeCntL kStar (n + 1) =
      if n ≠ kStar ∧ 0 < fanCntL.getD n 0
      then lightMetaPrefix fanCntL edgeCntL kStar n ++ [n, edgeCntL.getD n 0, fanCntL.getD n 0]
      else lightMetaPrefix fanCntL edgeCntL kStar n := by
  unfold lightMetaPrefix
  rw [lightKsPrefix_succ]
  split_ifs <;> simp

theorem lightMetaPrefix_length (fanCntL edgeCntL : List ℕ) (kStar n : ℕ) :
    (lightMetaPrefix fanCntL edgeCntL kStar n).length =
      3 * (lightKsPrefix fanCntL kStar n).length := by
  induction n with
  | zero => simp [lightMetaPrefix_zero, lightKsPrefix_zero]
  | succ n ih =>
    rw [lightMetaPrefix_succ, lightKsPrefix_succ]
    split_ifs <;> simp [ih]; omega

theorem lightKsPrefix_length_le_fanSum (fanCntL : List ℕ) (kStar n : ℕ) :
    (lightKsPrefix fanCntL kStar n).length ≤ lightFanSumPrefix fanCntL kStar n := by
  induction n with
  | zero => simp [lightKsPrefix_zero, lightFanSumPrefix_zero]
  | succ n ih =>
    rw [lightKsPrefix_succ, lightFanSumPrefix_succ]
    split_ifs with h
    · simp only [List.length_append, List.length_singleton]; omega
    · exact ih

theorem list_sum_take_succ (xs : List ℕ) {n : ℕ} (hn : n < xs.length) :
    (xs.take (n + 1)).sum = (xs.take n).sum + xs.getD n 0 := by
  rw [List.take_succ_eq_append_getElem hn, List.sum_append, List.sum_singleton,
    List.getD_eq_getElem _ _ hn]

theorem lightEdgeSumPrefix_le_take_sum (fanCntL edgeCntL : List ℕ) (kStar n : ℕ)
    (hn : n ≤ edgeCntL.length) :
    lightEdgeSumPrefix fanCntL edgeCntL kStar n ≤ (edgeCntL.take n).sum := by
  induction n with
  | zero => simp [lightEdgeSumPrefix_zero]
  | succ n ih =>
    rw [lightEdgeSumPrefix_succ, list_sum_take_succ edgeCntL (by omega)]
    have := ih (by omega)
    split_ifs <;> omega

theorem lightEdgeSumPrefix_le_sum (fanCntL edgeCntL : List ℕ) (kStar n : ℕ)
    (hn : n ≤ edgeCntL.length) :
    lightEdgeSumPrefix fanCntL edgeCntL kStar n ≤ edgeCntL.sum := by
  have h1 := lightEdgeSumPrefix_le_take_sum fanCntL edgeCntL kStar n hn
  have h2 : (edgeCntL.take n).sum ≤ edgeCntL.sum := by
    conv_rhs => rw [← List.take_append_drop n edgeCntL, List.sum_append]
    omega
  omega

theorem lightFanSumPrefix_le_take_sum (fanCntL : List ℕ) (kStar n : ℕ)
    (hn : n ≤ fanCntL.length) :
    lightFanSumPrefix fanCntL kStar n ≤ (fanCntL.take n).sum := by
  induction n with
  | zero => simp [lightFanSumPrefix_zero]
  | succ n ih =>
    rw [lightFanSumPrefix_succ, list_sum_take_succ fanCntL (by omega)]
    have := ih (by omega)
    split_ifs <;> omega

theorem lightFanSumPrefix_le_sum (fanCntL : List ℕ) (kStar n : ℕ)
    (hn : n ≤ fanCntL.length) :
    lightFanSumPrefix fanCntL kStar n ≤ fanCntL.sum := by
  have h1 := lightFanSumPrefix_le_take_sum fanCntL kStar n hn
  have h2 : (fanCntL.take n).sum ≤ fanCntL.sum := by
    conv_rhs => rw [← List.take_append_drop n fanCntL, List.sum_append]
    omega
  omega

theorem list_sum_eq_fin_sum {xs : List ℕ} {η : ℕ} (hlen : xs.length = η) :
    xs.sum = ∑ k : Fin η, xs.getD k.val 0 := by
  subst hlen
  rw [Fin.sum_univ_eq_sum_range (fun i => xs.getD i 0) xs.length]
  have htake : ∀ n ≤ xs.length, (xs.take n).sum = ∑ i ∈ Finset.range n, xs.getD i 0 := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [list_sum_take_succ xs (by omega), Finset.sum_range_succ, ih (by omega)]
  have h := htake xs.length le_rfl
  rwa [List.take_length] at h

theorem sum_edgeCnt_le_m {x : ExtClassifyInput} {edgeSubL edgeCntL : List ℕ}
    (hE : x.G.edges = Finset.range x.m)
    (hsp : SparsifyPost x.G x.μ x.χ x.U x.η x.sp x.K₁)
    (hpost : ExtClassifyEdgesPost x edgeSubL edgeCntL) :
    edgeCntL.sum ≤ x.m := by
  rw [list_sum_eq_fin_sum hpost.2.1]
  have hsum : (∑ k : Fin x.η, edgeCntL.getD k.val 0) =
      ∑ k : Fin x.η, (subEdges x.G x.sp k).card :=
    Finset.sum_congr rfl fun k _ => hpost.2.2.2.2 k
  rw [hsum]
  have hle := sum_card_subEdges_le hsp.2.2.1 hsp.2.2.2.2.1
  rwa [hE, Finset.card_range] at hle

theorem sum_fanCnt_eq {x : ExtClassifyInput} {edgeSubL fanCntL : List ℕ}
    (hnd : x.fanList.Nodup) (hfin : x.fanList.toFinset = x.sp.ufans)
    (hsp : SparsifyPost x.G x.μ x.χ x.U x.η x.sp x.K₁)
    (hpost : ExtClassifyFansPost x edgeSubL fanCntL) :
    fanCntL.sum = x.fanList.length := by
  rw [list_sum_eq_fin_sum hpost.2.1]
  have hsum : (∑ k : Fin x.η, fanCntL.getD k.val 0) =
      ∑ k : Fin x.η, (subUFansRaw x.sp k).card :=
    Finset.sum_congr rfl fun k _ => hpost.2.2.2.2 k
  rw [hsum, sum_card_subUFansRaw hsp.2.2.1 hsp.2.2.2.2.1 hsp.2.2.2.2.2.2.1, ← hfin,
    List.toFinset_card_of_nodup hnd]

theorem exists_pos_fanCnt {fanCntL : List ℕ} {η : ℕ}
    (hlen : fanCntL.length = η) (hpos : 0 < fanCntL.sum) :
    ∃ k < η, 0 < fanCntL.getD k 0 := by
  by_contra hall
  push Not at hall
  have hzero : fanCntL.sum = 0 := by
    rw [list_sum_eq_fin_sum hlen]
    exact Finset.sum_eq_zero fun k _ => Nat.le_zero.mp (hall k.val k.isLt)
  omega

/-- If `kStar` maximizes `edgeCnt` among non-empty subproblems and `edgeCnt.sum ≤ m`, then every
light non-empty subproblem `k ≠ kStar` has at most `m / 2` edges (`2 * edgeCnt[k] ≤ m`). -/
theorem two_mul_light_le {edgeCntL : List ℕ} {η m kStar k : ℕ}
    (hlen : edgeCntL.length = η) (hsum : edgeCntL.sum ≤ m)
    (hkStar : kStar < η) (hk : k < η) (hne : k ≠ kStar)
    (hle : edgeCntL.getD k 0 ≤ edgeCntL.getD kStar 0) :
    2 * edgeCntL.getD k 0 ≤ m := by
  have hfin : edgeCntL.getD k 0 + edgeCntL.getD kStar 0 ≤ ∑ j : Fin η, edgeCntL.getD j.val 0 := by
    let fk : Fin η := ⟨k, hk⟩
    let fs : Fin η := ⟨kStar, hkStar⟩
    have hfne : fk ≠ fs := fun h => hne (congrArg Fin.val h)
    have hsub : ({fk, fs} : Finset (Fin η)) ⊆ Finset.univ := Finset.subset_univ _
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin η => edgeCntL.getD j.val 0)
      hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hfne] at h1
    exact h1
  rw [← list_sum_eq_fin_sum hlen] at hfin
  omega

theorem list_set3_append_replicate {xs : List ℕ} {r a b c : ℕ} :
    (((xs ++ List.replicate (r + 3) 0).set xs.length a).set (xs.length + 1) b).set
      (xs.length + 2) c = (xs ++ [a, b, c]) ++ List.replicate r 0 := by
  refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
  have hlen_l : (xs ++ List.replicate (r + 3) 0).length = xs.length + r + 3 := by simp; omega
  by_cases hj0 : j < xs.length
  · have hne0 : xs.length ≠ j := by omega
    have hne1 : xs.length + 1 ≠ j := by omega
    have hne2 : xs.length + 2 ≠ j := by omega
    simp only [List.getElem_set, hne2, hne1, hne0, ↓reduceIte]
    rw [List.getElem_append_left hj0, List.getElem_append_left (by simp; omega),
      List.getElem_append_left hj0]
  · by_cases hje0 : j = xs.length
    · subst hje0
      have hne1 : xs.length + 1 ≠ xs.length := by omega
      have hne2 : xs.length + 2 ≠ xs.length := by omega
      simp only [List.getElem_set, hne2, hne1, ↓reduceIte]
      rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl _)]
      simp
    · by_cases hje1 : j = xs.length + 1
      · subst hje1
        have hne2 : xs.length + 2 ≠ xs.length + 1 := by omega
        simp only [List.getElem_set, hne2, ↓reduceIte]
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
        simp
      · by_cases hje2 : j = xs.length + 2
        · subst hje2
          simp only [List.getElem_set, ↓reduceIte]
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
          simp
        · have hne0 : xs.length ≠ j := by omega
          have hne1 : xs.length + 1 ≠ j := by omega
          have hne2 : xs.length + 2 ≠ j := by omega
          simp only [List.getElem_set, hne2, hne1, hne0, ↓reduceIte]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega)]
          simp

/-! ### 1. `extFindHeavy`: find heaviest non-empty subproblem `kStar` -/

/-- Return `kStar < eta` maximizing `edgeCnt[k]` over `k` with `0 < fanCnt[k]`, in `O(eta + 1)`
steps. Uses `best1 = edgeCnt[kStar] + 1` (or `0` before the first non-empty subproblem) to avoid a
separate boolean flag. -/
wram_def extFindHeavy (eta, fanCnt, edgeCnt) {
  kStar := 0
  best1 := 0
  for k in 0 .. eta {
    fc := mem[fanCnt + k]
    if 0 < fc {
      ec1 := mem[edgeCnt + k] + 1
      if best1 < ec1 {
        kStar := k
        best1 := ec1
      }
    }
  }
  return kStar
}

/-- Specification of `extFindHeavy`. -/
def extFindHeavySpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (η, fanCntL, edgeCntL) args =>
    ⨆ (fanCnt : ℕ) (edgeCnt : ℕ),
      ⌜args = [η, fanCnt, edgeCnt] ∧
        fanCntL.length = η ∧ edgeCntL.length = η ∧
        (∃ k < η, 0 < fanCntL.getD k 0) ∧
        (∀ k < η, edgeCntL.getD k 0 + 2 < 2 ^ w) ∧
        η + 2 < 2 ^ w ∧
        fanCnt + η ≤ 2 ^ w ∧ edgeCnt + η ≤ 2 ^ w⌝ *
      Assn.list fanCnt fanCntL *
      Assn.list edgeCnt edgeCntL
  post := fun (η, fanCntL, edgeCntL) args kStar =>
    ⨆ (fanCnt : ℕ) (edgeCnt : ℕ),
      ⌜args = [η, fanCnt, edgeCnt] ∧
        kStar < η ∧ 0 < fanCntL.getD kStar 0 ∧
        (∀ k < η, 0 < fanCntL.getD k 0 → edgeCntL.getD k 0 ≤ edgeCntL.getD kStar 0)⌝ *
      Assn.list fanCnt fanCntL *
      Assn.list edgeCnt edgeCntL

theorem extFindHeavy_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 15 < 2 ^ w)
    (hp : p.procs[f]? = some extFindHeavy) :
    MeetsPriv w p f ((extFindHeavySpec w).withCost fun x _ => 75 * x.1 + 35) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨η, fanCntL, edgeCntL⟩ with hfL heL hex heW hηW hfcW hecW
  sep_words
  sep_step; sep_step
  sep_for
    (fun k (s : ℕ × ℕ × ℕ × ℕ) =>
      let (kS, b1, fcv, ec1v) := s
      ⟨[η, fanCnt, edgeCnt, kS, b1, k, fcv, ec1v],
       (),
       k ≤ η ∧
       ((b1 = 0 ∧ ∀ j < k, fanCntL.getD j 0 = 0) ∨
        (kS < k ∧ 0 < fanCntL.getD kS 0 ∧ b1 = edgeCntL.getD kS 0 + 1 ∧
          ∀ j < k, 0 < fanCntL.getD j 0 → edgeCntL.getD j 0 ≤ edgeCntL.getD kS 0)),
       60 * (η - k) + 15,
       [Assn.list fanCnt fanCntL, Assn.list edgeCnt edgeCntL]⟩)
    with ⟨kS, b1, fcv, ec1v⟩
  · have hinvS := hinv_1
    have hfc_eq : fanCntL[k]'(by wr_omega) = fanCntL.getD k 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hec_eq : edgeCntL[k]'(by wr_omega) = edgeCntL.getD k 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hec_w : edgeCntL.getD k 0 + 1 < 2 ^ w := by have := heW k hhi; omega
    sep_step; rw [hfc_eq]
    sep_step
    · sep_step; rw [hec_eq] at hec1; subst hec1
      sep_step
      · sep_run
        right
        refine ⟨by omega, hcond, rfl, fun j hj hjpos => ?_⟩
        by_cases hjk : j = k
        · subst hjk; exact le_refl _
        · rcases hinvS with ⟨hb0, hall0⟩ | ⟨hkS, _, hb1, hmax⟩
          · have := hall0 j (by omega); omega
          · have := hmax j (by omega) hjpos; omega
      · sep_run
        rcases hinvS with ⟨hb0, _⟩ | ⟨hkS, hposS, hb1, hmax⟩
        · omega
        · right
          refine ⟨by omega, hposS, hb1, fun j hj hjpos => ?_⟩
          by_cases hjk : j = k
          · subst hjk; omega
          · exact hmax j (by omega) hjpos
    · sep_run
      rcases hinvS with ⟨hb0, hall0⟩ | ⟨hkS, hposS, hb1, hmax⟩
      · left
        refine ⟨hb0, fun j hj => ?_⟩
        by_cases hjk : j = k
        · subst hjk; omega
        · exact hall0 j (by omega)
      · right
        refine ⟨by omega, hposS, hb1, fun j hj hjpos => ?_⟩
        by_cases hjk : j = k
        · subst hjk; omega
        · exact hmax j (by omega) hjpos
  · have hinvS := hinv_1
    rcases hinvS with ⟨_, hall0⟩ | ⟨hkS, hposS, _, hmax⟩
    · exfalso; obtain ⟨k0, hk0, hpos0⟩ := hex; have := hall0 k0 hk0; omega
    · sep_run

/-! ### 2. `extComputeOffsets`: compute `edgeOff`, `fanOff`, `lightMeta`, and `outBuf[0..3]` -/

/-- Compute `edgeOff[k]`, `fanOff[k]`, packed 3-word metadata `lightMeta[3*t..3*t+2] = [k, |E_k|, |Ũ_k|]`,
and store `[kStar, |E_{kStar}|, |Ũ_{kStar}|, tLight]` in `outBuf[0..3]`, in `O(eta + 1)` steps. -/
wram_def extComputeOffsets (eta, kStar, fanCnt, edgeCnt, edgeOff, fanOff, lightMeta, outBuf) {
  t := 0
  eOff := 0
  fOff := 0
  for k in 0 .. eta {
    fc := mem[fanCnt + k]
    if 0 < fc {
      if k == kStar {
        skip
      } else {
        ec := mem[edgeCnt + k]
        mem[edgeOff + k] := eOff
        mem[fanOff + k] := fOff
        base := 3 * t
        mem[lightMeta + base] := k
        mem[lightMeta + base + 1] := ec
        mem[lightMeta + base + 2] := fc
        t := t + 1
        eOff := eOff + ec
        fOff := fOff + fc
      }
    }
  }
  mem[outBuf] := kStar
  mem[outBuf + 1] := mem[edgeCnt + kStar]
  mem[outBuf + 2] := mem[fanCnt + kStar]
  mem[outBuf + 3] := t
  return 0
}

/-- Postcondition predicate of `extComputeOffsets`. -/
def ExtOffsetsPost (η kStar lmLen : ℕ) (fanCntL edgeCntL : List ℕ)
    (edgeOffL fanOffL lightMetaL : List ℕ) : Prop :=
  edgeOffL.length = η ∧ fanOffL.length = η ∧
  (∀ k < η, edgeOffL.getD k 0 =
    if k ≠ kStar ∧ 0 < fanCntL.getD k 0 then lightEdgeSumPrefix fanCntL edgeCntL kStar k else 0) ∧
  (∀ k < η, fanOffL.getD k 0 =
    if k ≠ kStar ∧ 0 < fanCntL.getD k 0 then lightFanSumPrefix fanCntL kStar k else 0) ∧
  lightMetaL = lightMetaPrefix fanCntL edgeCntL kStar η ++
    List.replicate (lmLen - 3 * (lightKsPrefix fanCntL kStar η).length) 0

/-- Specification of `extComputeOffsets`. -/
def extComputeOffsetsSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (η, kStar, lmLen, fanCntL, edgeCntL) args =>
    ⨆ (fanCnt : ℕ) (edgeCnt : ℕ) (edgeOff : ℕ) (fanOff : ℕ) (lightMeta : ℕ) (outBuf : ℕ),
      ⌜args = [η, kStar, fanCnt, edgeCnt, edgeOff, fanOff, lightMeta, outBuf] ∧
        kStar < η ∧
        fanCntL.length = η ∧ edgeCntL.length = η ∧
        3 * (lightKsPrefix fanCntL kStar η).length ≤ lmLen ∧
        edgeCntL.sum + 2 < 2 ^ w ∧
        fanCntL.sum + 2 < 2 ^ w ∧
        lmLen + 2 < 2 ^ w ∧
        η + 2 < 2 ^ w ∧
        fanCnt + η ≤ 2 ^ w ∧ edgeCnt + η ≤ 2 ^ w ∧
        edgeOff + η ≤ 2 ^ w ∧ fanOff + η ≤ 2 ^ w ∧
        lightMeta + lmLen ≤ 2 ^ w ∧ outBuf + 4 ≤ 2 ^ w⌝ *
      Assn.list fanCnt fanCntL *
      Assn.list edgeCnt edgeCntL *
      Assn.free edgeOff η *
      Assn.free fanOff η *
      Assn.free lightMeta lmLen *
      Assn.free outBuf 4
  post := fun (η, kStar, lmLen, fanCntL, edgeCntL) args r =>
    ⨆ (fanCnt : ℕ) (edgeCnt : ℕ) (edgeOff : ℕ) (fanOff : ℕ) (lightMeta : ℕ) (outBuf : ℕ)
      (edgeOffL : List ℕ) (fanOffL : List ℕ) (lightMetaL : List ℕ),
      ⌜args = [η, kStar, fanCnt, edgeCnt, edgeOff, fanOff, lightMeta, outBuf] ∧ r = 0 ∧
        ExtOffsetsPost η kStar lmLen fanCntL edgeCntL edgeOffL fanOffL lightMetaL⌝ *
      Assn.list fanCnt fanCntL *
      Assn.list edgeCnt edgeCntL *
      Assn.list edgeOff edgeOffL *
      Assn.list fanOff fanOffL *
      Assn.list lightMeta lightMetaL *
      Assn.list outBuf
        [kStar, edgeCntL.getD kStar 0, fanCntL.getD kStar 0,
          (lightKsPrefix fanCntL kStar η).length]

private theorem lightKsPrefix_length_mono (fanCntL : List ℕ) (kStar : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (lightKsPrefix fanCntL kStar a).length ≤ (lightKsPrefix fanCntL kStar b).length := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_refl _
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact le_refl _
    · have ha : a ≤ b := by omega
      have h1 := ih ha
      rw [lightKsPrefix_succ]
      split_ifs <;> simp <;> omega

theorem extComputeOffsets_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 15 < 2 ^ w)
    (hp : p.procs[f]? = some extComputeOffsets) :
    MeetsPriv w p f ((extComputeOffsetsSpec w).withCost fun x _ => 135 * x.1 + 75) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨η, kStar, lmLen, fanCntL, edgeCntL⟩
    with hkStar hfL heL hlmLe heSumW hfSumW hlmW hηW hfcW hecW heoW hfoW hlmAddr houtW
  rw [Assn.free, Assn.free, Assn.free, Assn.free]
  sep_words
  sep_step; sep_step; sep_step
  sep_for
    (fun k (s : ℕ × ℕ × ℕ × List ℕ × List ℕ) =>
      let (fcv, ecv, basev, eOffL, fOffL) := s
      let t := (lightKsPrefix fanCntL kStar k).length
      let eOff := lightEdgeSumPrefix fanCntL edgeCntL kStar k
      let fOff := lightFanSumPrefix fanCntL kStar k
      ⟨[η, kStar, fanCnt, edgeCnt, edgeOff, fanOff, lightMeta, outBuf,
        t, eOff, fOff, k, fcv, ecv, basev],
       (),
       k ≤ η ∧ eOffL.length = η ∧ fOffL.length = η ∧
       (∀ j < k, eOffL.getD j 0 =
         if j ≠ kStar ∧ 0 < fanCntL.getD j 0 then lightEdgeSumPrefix fanCntL edgeCntL kStar j else 0) ∧
       (∀ j < k, fOffL.getD j 0 =
         if j ≠ kStar ∧ 0 < fanCntL.getD j 0 then lightFanSumPrefix fanCntL kStar j else 0) ∧
       (∀ j, k ≤ j → j < η → eOffL.getD j 0 = 0) ∧
       (∀ j, k ≤ j → j < η → fOffL.getD j 0 = 0),
       115 * (η - k) + 55,
       [Assn.list fanCnt fanCntL, Assn.list edgeCnt edgeCntL,
        Assn.list edgeOff eOffL, Assn.list fanOff fOffL,
        Assn.list lightMeta
          (lightMetaPrefix fanCntL edgeCntL kStar k ++ List.replicate (lmLen - 3 * t) 0),
        Assn.list outBuf (List.replicate 4 0)]⟩)
    with ⟨fcv, ecv, basev, eOffL, fOffL⟩
  · have heOffLen := hinv_1; have hfOffLen := hinv_2
    have hinvE := hinv_3; have hinvF := hinv_4
    have hremE := hinv_5; have hremF := hinv_6
    have hfc_eq : fanCntL[k]'(by wr_omega) = fanCntL.getD k 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hec_eq : edgeCntL[k]'(by wr_omega) = edgeCntL.getD k 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step; rw [hfc_eq]
    sep_step
    · sep_step
      · have hnot : ¬ (k ≠ kStar ∧ 0 < fanCntL.getD k 0) := by omega
        sep_run
        · simp only [lightMetaPrefix_succ, lightKsPrefix_succ, hnot, ↓reduceIte]
        · simp only [lightKsPrefix_succ, hnot, ↓reduceIte]
        · simp only [lightEdgeSumPrefix_succ, hnot, ↓reduceIte]
        · simp only [lightFanSumPrefix_succ, hnot, ↓reduceIte]
        · intro j hj
          by_cases hjk : j = k
          · subst hjk; rw [hremE j le_rfl hhi]; simp only [hnot, ↓reduceIte]
          · exact hinvE j (by omega)
        · intro j hj
          by_cases hjk : j = k
          · subst hjk; rw [hremF j le_rfl hhi]; simp only [hnot, ↓reduceIte]
          · exact hinvF j (by omega)
        · exact fun j hj1 hj2 => hremE j (by omega) hj2
        · exact fun j hj1 hj2 => hremF j (by omega) hj2
      · have hlight : k ≠ kStar ∧ 0 < fanCntL.getD k 0 := ⟨by omega, hcond⟩
        have hlen_succ : (lightKsPrefix fanCntL kStar (k + 1)).length =
            (lightKsPrefix fanCntL kStar k).length + 1 := by
          rw [lightKsPrefix_succ]; simp only [eq_true hlight, ↓reduceIte, List.length_append, List.length_singleton]
        have hlen_le_eta : (lightKsPrefix fanCntL kStar (k + 1)).length ≤
            (lightKsPrefix fanCntL kStar η).length :=
          lightKsPrefix_length_mono fanCntL kStar (by omega)
        have h3t_le : 3 * (lightKsPrefix fanCntL kStar k).length + 3 ≤ lmLen := by omega
        have heSum_next : lightEdgeSumPrefix fanCntL edgeCntL kStar k + edgeCntL.getD k 0 ≤
            edgeCntL.sum := by
          have := lightEdgeSumPrefix_le_sum fanCntL edgeCntL kStar (k + 1) (by omega)
          rw [lightEdgeSumPrefix_succ] at this; simp only [eq_true hlight, ↓reduceIte] at this
          exact this
        have hfSum_next : lightFanSumPrefix fanCntL kStar k + fanCntL.getD k 0 ≤
            fanCntL.sum := by
          have := lightFanSumPrefix_le_sum fanCntL kStar (k + 1) (by omega)
          rw [lightFanSumPrefix_succ] at this; simp only [eq_true hlight, ↓reduceIte] at this
          exact this
        have hlm_len : (lightMetaPrefix fanCntL edgeCntL kStar k).length =
            3 * (lightKsPrefix fanCntL kStar k).length :=
          lightMetaPrefix_length fanCntL edgeCntL kStar k
        have hrep_eq : lmLen - 3 * (lightKsPrefix fanCntL kStar k).length =
            (lmLen - 3 * ((lightKsPrefix fanCntL kStar k).length + 1)) + 3 := by omega
        have heOff_succ : lightEdgeSumPrefix fanCntL edgeCntL kStar (k + 1) =
            lightEdgeSumPrefix fanCntL edgeCntL kStar k + edgeCntL.getD k 0 := by
          rw [lightEdgeSumPrefix_succ]; simp only [eq_true hlight, ↓reduceIte]
        have hfOff_succ : lightFanSumPrefix fanCntL kStar (k + 1) =
            lightFanSumPrefix fanCntL kStar k + fanCntL.getD k 0 := by
          rw [lightFanSumPrefix_succ]; simp only [eq_true hlight, ↓reduceIte]
        sep_step; rw [hec_eq]
        sep_step; sep_step
        sep_step; subst hbase
        sep_step; sep_step; sep_step
        sep_run
        · rw [lightMetaPrefix_succ, lightKsPrefix_succ]
          simp only [eq_true hlight, ↓reduceIte, List.length_append, List.length_singleton]
          rw [hrep_eq, ← hlm_len]
          exact list_set3_append_replicate
        · intro j hj
          by_cases hjk : j = k
          · subst hjk; rw [getD_set_eq (by wr_omega)]; simp only [eq_true hlight, ↓reduceIte]
          · rw [getD_set_ne (Ne.symm hjk)]; exact hinvE j (by omega)
        · intro j hj
          by_cases hjk : j = k
          · subst hjk; rw [getD_set_eq (by wr_omega)]; simp only [eq_true hlight, ↓reduceIte]
          · rw [getD_set_ne (Ne.symm hjk)]; exact hinvF j (by omega)
        · exact fun j hj1 hj2 => by rw [getD_set_ne (by omega)]; exact hremE j (by omega) hj2
        · exact fun j hj1 hj2 => by rw [getD_set_ne (by omega)]; exact hremF j (by omega) hj2
    · have hnot : ¬ (k ≠ kStar ∧ 0 < fanCntL.getD k 0) := by omega
      sep_run
      · simp only [lightMetaPrefix_succ, lightKsPrefix_succ, hnot, ↓reduceIte]
      · simp only [lightKsPrefix_succ, hnot, ↓reduceIte]
      · simp only [lightEdgeSumPrefix_succ, hnot, ↓reduceIte]
      · simp only [lightFanSumPrefix_succ, hnot, ↓reduceIte]
      · intro j hj
        by_cases hjk : j = k
        · subst hjk; rw [hremE j le_rfl hhi]; simp only [hnot, ↓reduceIte]
        · exact hinvE j (by omega)
      · intro j hj
        by_cases hjk : j = k
        · subst hjk; rw [hremF j le_rfl hhi]; simp only [hnot, ↓reduceIte]
        · exact hinvF j (by omega)
      · exact fun j hj1 hj2 => hremE j (by omega) hj2
      · exact fun j hj1 hj2 => hremF j (by omega) hj2
  · have heOffLen := hinv_1; have hfOffLen := hinv_2
    have hinvE := hinv_3; have hinvF := hinv_4
    have hec_star : edgeCntL[kStar]'(by wr_omega) = edgeCntL.getD kStar 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hfc_star : fanCntL[kStar]'(by wr_omega) = fanCntL.getD kStar 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_run
    exact ⟨heOffLen, hfOffLen, hinvE, hinvF, rfl⟩

end

end VizingDet.Prog
