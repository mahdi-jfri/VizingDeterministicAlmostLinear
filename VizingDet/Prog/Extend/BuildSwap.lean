module

public import VizingDet.Prog.Extend.PickHeavy

/-!
# Heavy-Child Swap Involution Construction (`Extend-Coloring`)

Given the classification array `edgeSub` (where `edgeSub[e] = kStar + 1 ↔ e ∈ S` for
`S = subEdges G sp kStar` of size `mStar`), these two linear-time procedures build the swap
involution `(swapA, swapB)` (`SwapSpec m mStar S swapA swapB` from `Renumber.lean`) and populate
`edgeNewIdx[e] = swapInv swapA swapB e` for every `e ∈ S`:

1. `extBuildSwapA (mStar, kStar, edgeSub, edgeNewIdx, swapA)`: scans `i ∈ [0, mStar)`, setting
   `edgeNewIdx[i] := i` for `i ∈ S` and recording holes `i ∉ S` in `swapA[0 .. s - 1]`. Returns `s`.
2. `extBuildSwapB (m, mStar, kStar, edgeSub, edgeNewIdx, swapA, swapB)`: scans `j ∈ [mStar, m)`,
   pairing each `j ∈ S` with `a := swapA[sB]`, storing `swapB[sB] := j` and `edgeNewIdx[j] := a`.

Combined cost is `O(m + 1)` and `swapA`, `swapB` each occupy only `r = m - mStar` words in the
caller's pool.
-/

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

@[expose] public section

/-! ### Deterministic swap-list prefixes and `SwapSpec` bridge -/

/-- Ordered list of holes `i < n` not belonging to `kStar` (`edgeSubL[i] ≠ kStar + 1`). -/
def swapAPrefix (edgeSubL : List ℕ) (kStar n : ℕ) : List ℕ :=
  (List.range n).filter (fun i => decide (edgeSubL.getD i 0 ≠ kStar + 1))

/-- Ordered list of overflow elements `mStar + t` (`t < d`) belonging to `kStar`
(`edgeSubL[mStar + t] = kStar + 1`). -/
def swapBPrefix (edgeSubL : List ℕ) (kStar mStar d : ℕ) : List ℕ :=
  ((List.range d).map (mStar + ·)).filter (fun j => decide (edgeSubL.getD j 0 = kStar + 1))

theorem swapAPrefix_zero (edgeSubL : List ℕ) (kStar : ℕ) :
    swapAPrefix edgeSubL kStar 0 = [] := rfl

theorem swapAPrefix_succ (edgeSubL : List ℕ) (kStar n : ℕ) :
    swapAPrefix edgeSubL kStar (n + 1) =
      if edgeSubL.getD n 0 = kStar + 1 then swapAPrefix edgeSubL kStar n
      else swapAPrefix edgeSubL kStar n ++ [n] := by
  unfold swapAPrefix
  rw [List.range_succ, List.filter_append]
  simp only [List.filter_cons, List.filter_nil]
  by_cases h : edgeSubL.getD n 0 = kStar + 1
  · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  · simp only [h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]

theorem swapAPrefix_length_mono (edgeSubL : List ℕ) (kStar : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (swapAPrefix edgeSubL kStar a).length ≤ (swapAPrefix edgeSubL kStar b).length := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_refl _
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact le_refl _
    · have h1 := ih (by omega)
      rw [swapAPrefix_succ]
      split_ifs <;> simp <;> omega

theorem swapBPrefix_zero (edgeSubL : List ℕ) (kStar mStar : ℕ) :
    swapBPrefix edgeSubL kStar mStar 0 = [] := rfl

theorem swapBPrefix_succ (edgeSubL : List ℕ) (kStar mStar d : ℕ) :
    swapBPrefix edgeSubL kStar mStar (d + 1) =
      if edgeSubL.getD (mStar + d) 0 = kStar + 1
      then swapBPrefix edgeSubL kStar mStar d ++ [mStar + d]
      else swapBPrefix edgeSubL kStar mStar d := by
  unfold swapBPrefix
  rw [List.range_succ, List.map_append, List.filter_append]
  simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil]
  by_cases h : edgeSubL.getD (mStar + d) 0 = kStar + 1
  · simp only [h, decide_true, ↓reduceIte]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]

theorem swapBPrefix_length_mono (edgeSubL : List ℕ) (kStar mStar : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (swapBPrefix edgeSubL kStar mStar a).length ≤ (swapBPrefix edgeSubL kStar mStar b).length := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_refl _
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact le_refl _
    · have h1 := ih (by omega)
      rw [swapBPrefix_succ]
      split_ifs <;> simp <;> omega

theorem swapBPrefix_getElem_of_eq {edgeSubL : List ℕ} {kStar mStar d : ℕ}
    (heq : edgeSubL.getD (mStar + d) 0 = kStar + 1) {r : ℕ} (hr : d < r) :
    let idx := (swapBPrefix edgeSubL kStar mStar d).length
    have hlt : idx < (swapBPrefix edgeSubL kStar mStar r).length := by
      have h1 : idx + 1 = (swapBPrefix edgeSubL kStar mStar (d + 1)).length := by
        rw [swapBPrefix_succ]; simp only [heq, ↓reduceIte, List.length_append, List.length_singleton]; rfl
      have h2 := swapBPrefix_length_mono edgeSubL kStar mStar (show d + 1 ≤ r by omega)
      omega
    (swapBPrefix edgeSubL kStar mStar r)[idx]'hlt = mStar + d := by
  intro idx hlt
  have hprefix : swapBPrefix edgeSubL kStar mStar (d + 1) <+:
      swapBPrefix edgeSubL kStar mStar r := by
    have hsplit : List.range r = List.range (d + 1) ++
        (List.range (r - (d + 1))).map ((d + 1) + ·) := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
      rw [List.getElem_range]
      by_cases h1 : i < d + 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_range, List.getElem_map, List.getElem_range]
        omega
    unfold swapBPrefix
    rw [hsplit, List.map_append, List.filter_append]
    exact List.prefix_append _ _
  have hidx_lt_d1 : idx < (swapBPrefix edgeSubL kStar mStar (d + 1)).length := by
    rw [swapBPrefix_succ]; simp only [heq, ↓reduceIte, List.length_append, List.length_singleton]; omega
  rw [← hprefix.getElem hidx_lt_d1]
  simp only [swapBPrefix_succ, heq, ↓reduceIte]
  rw [List.getElem_append_right (le_refl _)]
  simp

/-- The deterministic lists `swapAPrefix ... mStar` and `swapBPrefix ... mStar (m - mStar)`
satisfy `SwapSpec m mStar S`. -/
theorem swapSpec_of_prefixes {m mStar kStar : ℕ} {S : Finset ℕ} {edgeSubL : List ℕ}
    (hsub : S ⊆ Finset.range m) (hcard : S.card = mStar)
    (hiff : ∀ e < m, edgeSubL.getD e 0 = kStar + 1 ↔ e ∈ S) :
    SwapSpec m mStar S
      (swapAPrefix edgeSubL kStar mStar)
      (swapBPrefix edgeSubL kStar mStar (m - mStar)) where
  sub := hsub
  card_eq := hcard
  nodupA := List.Nodup.filter _ List.nodup_range
  nodupB := List.Nodup.filter _ (List.nodup_range.map fun _ _ h => Nat.add_left_cancel h)
  setA := by
    have hmStar : mStar ≤ m := by
      rw [← hcard, ← Finset.card_range m]; exact Finset.card_le_card hsub
    ext x
    simp only [swapAPrefix, List.mem_toFinset, List.mem_filter, List.mem_range,
      decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · rintro ⟨hx, hne⟩; exact ⟨hx, fun hS => hne ((hiff x (by omega)).mpr hS)⟩
    · rintro ⟨hx, hnotS⟩; exact ⟨hx, fun heq => hnotS ((hiff x (by omega)).mp heq)⟩
  setB := by
    have hmStar : mStar ≤ m := by
      rw [← hcard, ← Finset.card_range m]; exact Finset.card_le_card hsub
    ext x
    simp only [swapBPrefix, List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq, Finset.mem_sdiff, Finset.mem_range]
    constructor
    · rintro ⟨⟨d, hd, rfl⟩, heq⟩
      exact ⟨(hiff (mStar + d) (by omega)).mp heq, by omega⟩
    · rintro ⟨hxS, hge⟩
      have hxlt : x < m := Finset.mem_range.mp (hsub hxS)
      exact ⟨⟨x - mStar, by omega, by omega⟩, (hiff x hxlt).mpr hxS⟩

theorem list_set_append_replicate_one {xs : List ℕ} {r a : ℕ} :
    (xs ++ List.replicate (r + 1) 0).set xs.length a = (xs ++ [a]) ++ List.replicate r 0 := by
  refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
  by_cases hlt : j < xs.length
  · have hne : xs.length ≠ j := by omega
    simp only [List.getElem_set, hne, ↓reduceIte]
    rw [List.getElem_append_left hlt, List.getElem_append_left (by simp; omega),
      List.getElem_append_left hlt]
  · by_cases heq : j = xs.length
    · subst heq
      simp only [List.getElem_set, ↓reduceIte]
      rw [List.getElem_append_left (by simp), List.getElem_append_right (le_refl _)]
      simp
    · have hne : xs.length ≠ j := by omega
      simp only [List.getElem_set, hne, ↓reduceIte]
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega)]
      simp

/-! ### 1. `extBuildSwapA`: scan `0 .. mStar`, record holes in `swapA` -/

/-- Scan `i ∈ [0, mStar)`: set `edgeNewIdx[i] := i` if `edgeSub[i] == kStar + 1`, otherwise append
`i` to `swapA`. Returns `s = swapA.length`, in `O(mStar + 1)` steps. -/
wram_def extBuildSwapA (mStar, kStar, edgeSub, edgeNewIdx, swapA) {
  s := 0
  target := kStar + 1
  for i in 0 .. mStar {
    tag := mem[edgeSub + i]
    if tag == target {
      mem[edgeNewIdx + i] := i
    } else {
      mem[swapA + s] := i
      s := s + 1
    }
  }
  return s
}

/-- Specification of `extBuildSwapA`. -/
def extBuildSwapASpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (m, mStar, kStar, edgeSubL) args =>
    ⨆ (edgeSub : ℕ) (edgeNewIdx : ℕ) (swapA : ℕ),
      ⌜args = [mStar, kStar, edgeSub, edgeNewIdx, swapA] ∧
        mStar ≤ m ∧ edgeSubL.length = m ∧
        (swapAPrefix edgeSubL kStar mStar).length ≤ m - mStar ∧
        m + 2 < 2 ^ w ∧ kStar + 2 < 2 ^ w ∧
        edgeSub + m ≤ 2 ^ w ∧ edgeNewIdx + m ≤ 2 ^ w ∧ swapA + (m - mStar) ≤ 2 ^ w⌝ *
      Assn.list edgeSub edgeSubL *
      Assn.free edgeNewIdx m *
      Assn.free swapA (m - mStar)
  post := fun (m, mStar, kStar, edgeSubL) args sRet =>
    ⨆ (edgeSub : ℕ) (edgeNewIdx : ℕ) (swapA : ℕ) (edgeNewIdxL : List ℕ),
      ⌜args = [mStar, kStar, edgeSub, edgeNewIdx, swapA] ∧
        sRet = (swapAPrefix edgeSubL kStar mStar).length ∧
        edgeNewIdxL.length = m ∧
        (∀ i < mStar, edgeSubL.getD i 0 = kStar + 1 → edgeNewIdxL.getD i 0 = i)⌝ *
      Assn.list edgeSub edgeSubL *
      Assn.list edgeNewIdx edgeNewIdxL *
      Assn.list swapA
        (swapAPrefix edgeSubL kStar mStar ++
          List.replicate ((m - mStar) - (swapAPrefix edgeSubL kStar mStar).length) 0)

theorem extBuildSwapA_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 15 < 2 ^ w)
    (hp : p.procs[f]? = some extBuildSwapA) :
    MeetsPriv w p f ((extBuildSwapASpec w).withCost fun x _ => 65 * x.2.1 + 35) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨m, mStar, kStar, edgeSubL⟩ with hmStar heSubL hsLe hmW hkW heSubW heNewW hswAW
  rw [Assn.free, Assn.free]
  sep_words
  sep_step; sep_step
  sep_for
    (fun i (st : ℕ × List ℕ) =>
      let (tagv, eNewL) := st
      let swP := swapAPrefix edgeSubL kStar i
      ⟨[mStar, kStar, edgeSub, edgeNewIdx, swapA, swP.length, kStar + 1, i, tagv],
       (),
       i ≤ mStar ∧ eNewL.length = m ∧
       (∀ j < i, edgeSubL.getD j 0 = kStar + 1 → eNewL.getD j 0 = j),
       50 * (mStar - i) + 15,
       [Assn.list edgeSub edgeSubL, Assn.list edgeNewIdx eNewL,
        Assn.list swapA (swP ++ List.replicate ((m - mStar) - swP.length) 0)]⟩)
    with ⟨tagv, eNewL⟩
  · have heNewLen := hinv_1; have hinvN := hinv_2
    have htag_eq : edgeSubL[i]'(by wr_omega) = edgeSubL.getD i 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step; rw [htag_eq]
    sep_step
    · have hsw_eq : swapAPrefix edgeSubL kStar (i + 1) = swapAPrefix edgeSubL kStar i := by
        rw [swapAPrefix_succ]; simp only [hcond, ↓reduceIte]
      sep_step
      intro j hj hjeq
      by_cases hji : j = i
      · subst hji; exact getD_set_eq (by wr_omega)
      · rw [getD_set_ne (Ne.symm hji)]; exact hinvN j (by omega) hjeq
    · have hne : edgeSubL.getD i 0 ≠ kStar + 1 := hcond
      have hsw_eq : swapAPrefix edgeSubL kStar (i + 1) =
          swapAPrefix edgeSubL kStar i ++ [i] := by
        rw [swapAPrefix_succ]; simp only [hne, ↓reduceIte]
      have hlen_succ : (swapAPrefix edgeSubL kStar (i + 1)).length =
          (swapAPrefix edgeSubL kStar i).length + 1 := by
        rw [hsw_eq, List.length_append, List.length_singleton]
      have hlen_le : (swapAPrefix edgeSubL kStar (i + 1)).length ≤ m - mStar :=
        le_trans (swapAPrefix_length_mono edgeSubL kStar (by omega)) hsLe
      have hrep_eq : (m - mStar) - (swapAPrefix edgeSubL kStar i).length =
          ((m - mStar) - ((swapAPrefix edgeSubL kStar i).length + 1)) + 1 := by omega
      sep_step; sep_step
      · rw [hsw_eq]
        simp only [List.length_append, List.length_singleton]
        rw [hrep_eq]
        exact list_set_append_replicate_one
      · intro j hj hjeq
        by_cases hji : j = i
        · subst hji; exfalso; exact hne hjeq
        · exact hinvN j (by omega) hjeq
  · sep_run

/-! ### 2. `extBuildSwapB`: scan `mStar .. m`, pair overflow elements with `swapA` -/

/-- Scan `d ∈ [0, m - mStar)` (`j = mStar + d`): whenever `edgeSub[j] == kStar + 1`, read
`a := swapA[sB]`, write `swapB[sB] := j` and `edgeNewIdx[j] := a`, and increment `sB`.
Returns `sB = swapB.length`, in `O(m - mStar + 1)` steps. -/
wram_def extBuildSwapB (m, mStar, kStar, edgeSub, edgeNewIdx, swapA, swapB) {
  sB := 0
  target := kStar + 1
  r := m - mStar
  for d in 0 .. r {
    j := mStar + d
    tag := mem[edgeSub + j]
    if tag == target {
      a := mem[swapA + sB]
      mem[swapB + sB] := j
      mem[edgeNewIdx + j] := a
      sB := sB + 1
    }
  }
  return sB
}

/-- Specification of `extBuildSwapB`, yielding `SwapSpec` and `edgeNewIdx[e] = swapInv swapA swapB e`
for every `e ∈ S`. -/
def extBuildSwapBSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × Finset ℕ × List ℕ × List ℕ) where
  pre := fun (m, mStar, kStar, S, edgeSubL, edgeNewIdxIn) args =>
    let swA := swapAPrefix edgeSubL kStar mStar
    ⨆ (edgeSub : ℕ) (edgeNewIdx : ℕ) (swapA : ℕ) (swapB : ℕ),
      ⌜args = [m, mStar, kStar, edgeSub, edgeNewIdx, swapA, swapB] ∧
        S ⊆ Finset.range m ∧ S.card = mStar ∧
        edgeSubL.length = m ∧ edgeNewIdxIn.length = m ∧
        (∀ e < m, edgeSubL.getD e 0 = kStar + 1 ↔ e ∈ S) ∧
        (∀ i < mStar, edgeSubL.getD i 0 = kStar + 1 → edgeNewIdxIn.getD i 0 = i) ∧
        m + 2 < 2 ^ w ∧ kStar + 2 < 2 ^ w ∧
        edgeSub + m ≤ 2 ^ w ∧ edgeNewIdx + m ≤ 2 ^ w ∧
        swapA + (m - mStar) ≤ 2 ^ w ∧ swapB + (m - mStar) ≤ 2 ^ w⌝ *
      Assn.list edgeSub edgeSubL *
      Assn.list edgeNewIdx edgeNewIdxIn *
      Assn.list swapA (swA ++ List.replicate ((m - mStar) - swA.length) 0) *
      Assn.free swapB (m - mStar)
  post := fun (m, mStar, kStar, S, edgeSubL, _) args sRet =>
    let swA := swapAPrefix edgeSubL kStar mStar
    let swB := swapBPrefix edgeSubL kStar mStar (m - mStar)
    ⨆ (edgeSub : ℕ) (edgeNewIdx : ℕ) (swapA : ℕ) (swapB : ℕ) (edgeNewIdxOut : List ℕ),
      ⌜args = [m, mStar, kStar, edgeSub, edgeNewIdx, swapA, swapB] ∧
        sRet = swA.length ∧
        SwapSpec m mStar S swA swB ∧
        edgeNewIdxOut.length = m ∧
        (∀ e ∈ S, edgeNewIdxOut.getD e 0 = swapInv swA swB e)⌝ *
      Assn.list edgeSub edgeSubL *
      Assn.list edgeNewIdx edgeNewIdxOut *
      Assn.list swapA (swA ++ List.replicate ((m - mStar) - swA.length) 0) *
      Assn.list swapB (swB ++ List.replicate ((m - mStar) - swB.length) 0)

theorem extBuildSwapB_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 15 < 2 ^ w)
    (hp : p.procs[f]? = some extBuildSwapB) :
    MeetsPriv w p f ((extBuildSwapBSpec w).withCost fun x _ => 85 * (x.1 - x.2.1) + 45) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨m, mStar, kStar, S, edgeSubL, edgeNewIdxIn⟩
    with hSsub hScard heSubL heNewInL hiff hpreN hmW hkW heSubW heNewW hswAW hswBW
  have hmStar : mStar ≤ m := by
    rw [← hScard, ← Finset.card_range m]; exact Finset.card_le_card hSsub
  have hspec : SwapSpec m mStar S
      (swapAPrefix edgeSubL kStar mStar)
      (swapBPrefix edgeSubL kStar mStar (m - mStar)) :=
    swapSpec_of_prefixes hSsub hScard hiff
  have hlenEq : (swapAPrefix edgeSubL kStar mStar).length =
      (swapBPrefix edgeSubL kStar mStar (m - mStar)).length := hspec.length_eq
  have hlenLe : (swapAPrefix edgeSubL kStar mStar).length ≤ m - mStar := hspec.length_le_sub
  set swA := swapAPrefix edgeSubL kStar mStar with hswA_def
  set swB := swapBPrefix edgeSubL kStar mStar (m - mStar) with hswB_def
  rw [Assn.free]
  sep_words
  sep_step; sep_step; sep_step
  sep_for
    (fun d (st : ℕ × ℕ × ℕ × List ℕ) =>
      let (jv, tagv, av, eNewL) := st
      let swBP := swapBPrefix edgeSubL kStar mStar d
      ⟨[m, mStar, kStar, edgeSub, edgeNewIdx, swapA, swapB,
        swBP.length, kStar + 1, m - mStar, d, jv, tagv, av],
       (),
       d ≤ m - mStar ∧ eNewL.length = m ∧
       (∀ i < mStar, edgeSubL.getD i 0 = kStar + 1 → eNewL.getD i 0 = i) ∧
       (∀ t < d, edgeSubL.getD (mStar + t) 0 = kStar + 1 →
         eNewL.getD (mStar + t) 0 = swapInv swA swB (mStar + t)),
       70 * ((m - mStar) - d) + 20,
       [Assn.list edgeSub edgeSubL, Assn.list edgeNewIdx eNewL,
        Assn.list swapA (swA ++ List.replicate ((m - mStar) - swA.length) 0),
        Assn.list swapB (swBP ++ List.replicate ((m - mStar) - swBP.length) 0)]⟩)
    with ⟨jv, tagv, av, eNewL⟩
  · have heNewLen := hinv_1; have hinvLow := hinv_2; have hinvHigh := hinv_3
    have htag_eq : edgeSubL[mStar + d]'(by wr_omega) = edgeSubL.getD (mStar + d) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step
    sep_step; rw [htag_eq] at htag; subst htag
    sep_step
    · have hswB_eq : swapBPrefix edgeSubL kStar mStar (d + 1) =
          swapBPrefix edgeSubL kStar mStar d ++ [mStar + d] := by
        rw [swapBPrefix_succ]; simp only [hcond, ↓reduceIte]
      have hlen_succ : (swapBPrefix edgeSubL kStar mStar (d + 1)).length =
          (swapBPrefix edgeSubL kStar mStar d).length + 1 := by
        rw [hswB_eq, List.length_append, List.length_singleton]
      have hlen_le_B : (swapBPrefix edgeSubL kStar mStar (d + 1)).length ≤ swB.length :=
        swapBPrefix_length_mono edgeSubL kStar mStar (by omega)
      have hsB_lt_A : (swapBPrefix edgeSubL kStar mStar d).length < swA.length := by omega
      have hsB_lt_B : (swapBPrefix edgeSubL kStar mStar d).length < swB.length := by omega
      have hswB_at : swB[(swapBPrefix edgeSubL kStar mStar d).length]'hsB_lt_B = mStar + d :=
        swapBPrefix_getElem_of_eq hcond hhi
      have ha_eq : (swA ++ List.replicate ((m - mStar) - swA.length) 0)[
            (swapBPrefix edgeSubL kStar mStar d).length]'(by simp; omega) =
          swapInv swA swB (mStar + d) := by
        rw [List.getElem_append_left hsB_lt_A]
        have := hspec.swapInv_at_B hsB_lt_B
        rw [hswB_at] at this
        exact this.symm
      have hrep_eq : (m - mStar) - (swapBPrefix edgeSubL kStar mStar d).length =
          ((m - mStar) - ((swapBPrefix edgeSubL kStar mStar d).length + 1)) + 1 := by omega
      sep_step; rw [ha_eq] at ha; subst ha
      sep_step; sep_step; sep_step
      · rw [hswB_eq]
        simp only [List.length_append, List.length_singleton]
        rw [hrep_eq]
        exact list_set_append_replicate_one
      · intro i hi hieq
        rw [getD_set_ne (by omega)]
        exact hinvLow i hi hieq
      · intro t ht hteq
        by_cases htd : t = d
        · subst htd; exact getD_set_eq (by wr_omega)
        · rw [getD_set_ne (by omega)]; exact hinvHigh t (by omega) hteq
    · have hne : edgeSubL.getD (mStar + d) 0 ≠ kStar + 1 := hcond
      have hswB_eq : swapBPrefix edgeSubL kStar mStar (d + 1) =
          swapBPrefix edgeSubL kStar mStar d := by
        rw [swapBPrefix_succ]; simp only [hne, ↓reduceIte]
      sep_run
      intro t ht hteq
      by_cases htd : t = d
      · subst htd; exfalso; exact hne hteq
      · exact hinvHigh t (by omega) hteq
  · have heNewLen := hinv_1; have hinvLow := hinv_2; have hinvHigh := hinv_3
    have hall : ∀ e ∈ S, eNewL.getD e 0 = swapInv swA swB e := by
      intro e heS
      have helt : e < m := Finset.mem_range.mp (hSsub heS)
      have heq : edgeSubL.getD e 0 = kStar + 1 := (hiff e helt).mpr heS
      by_cases hlt : e < mStar
      · rw [hinvLow e hlt heq]
        have hnotA : e ∉ swA := fun hA => (hspec.mem_A_lt hA).2 heS
        have hnotB : e ∉ swB := fun hB => by have := (hspec.mem_B_ge hB).1; omega
        simp [swapInv, hnotA, hnotB]
      · have hge : mStar ≤ e := by omega
        have he_split : e = mStar + (e - mStar) := by omega
        rw [he_split]
        exact hinvHigh (e - mStar) (by omega) (he_split ▸ heq)
    sep_run
    rw [hlenEq]

end

end VizingDet.Prog
