module

public import VizingDet.Prog.Sparsify.ModifyBatch
public import VizingDet.Amplify.Sparsify

/-!
# One iteration of `Sparsify-Types` (Algorithm 4, lines 3–7)

This file composes one full iteration of Algorithm 4 (`Sparsify-Types`) on
`(subColoringDS, ufan3DS)` using `3 * m + 13` words of zeroed scratch space:

* `choicesWith`: constructs a `SparsifyChoices ℕ ℕ` that selects the implementation's actual
  `(k*, (i*, i'*), ps)` at `(G, μ, η, χ, U)` and delegates to `defaultSparsifyChoices` elsewhere,
  connecting the program's state transition directly to `sparsifyIter` so `sparsifyIter_preserves_inv`
  from `VizingDet/Amplify/Sparsify.lean` applies without re-proving Section 5.3.
* `spIterSetup` (`OMeets`, cost `25000 * m * η²`): runs `u3Count`, `u3CopyActiveIds`, `spPickK`,
  `spFindBad`, `spPickPair`, and `spCollectBatch`, returning `bSz = |𝒱|` with `badFlag` already
  restored to `Assn.free badFlag m`.
* `spIter` (`OMeets`, cost `36000 * m * η²`): calls `spIterSetup`, `spModifyBatch`,
  `spRemoveDamaged`, and `ds9ArrZero` (to restore `Assn.free scratch (3 * m + 13)`), producing a
  valid `sparsifyIter choices` transition and preserving all dictionary keys outside tags `{0, 1}`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Bridging one iteration to `SparsifyChoices` and `sparsifyIter` -/

open scoped Classical in
/-- Build a `SparsifyChoices ℕ ℕ` matching `(kStar, (iStar, iStar2), ps)` at the current state
`(G₀, μ₀, η₀, χ₀, U₀)` and delegating to `defaultSparsifyChoices` elsewhere. -/
noncomputable def choicesWith (G₀ : EdgeGraph ℕ ℕ) (μ₀ η₀ : ℕ) (χ₀ : ℕ → Option ℕ)
    (U₀ : Finset (UFan3 ℕ ℕ)) (kStar iStar iStar2 : ℕ) (ps : List (AltPathSpec ℕ ℕ))
    (hk : kStar ∈ Finset.Icc 1 η₀ ∧
      ∀ k' ∈ Finset.Icc 1 η₀,
        (socialUFansAt μ₀ η₀ kStar U₀).card ≤ (socialUFansAt μ₀ η₀ k' U₀).card)
    (hpair : (iStar, iStar2) ∈ orderedBlockPairs η₀ ∧
      ∀ q ∈ orderedBlockPairs η₀,
        (ufansOfBlockPair μ₀ η₀ q.1 q.2 U₀ \ badUFans G₀ μ₀ η₀ χ₀ U₀ kStar).card ≤
          (ufansOfBlockPair μ₀ η₀ iStar iStar2 U₀ \ badUFans G₀ μ₀ η₀ χ₀ U₀ kStar).card)
    (hps : ps.Nodup ∧ ps.toFinset = batchPaths G₀ μ₀ η₀ χ₀ kStar
      (ufansOfBlockPair μ₀ η₀ iStar iStar2 U₀ \ findBadUFans G₀ μ₀ η₀ χ₀ U₀ kStar)) :
    SparsifyChoices ℕ ℕ where
  pickK μ η U :=
    if μ = μ₀ ∧ η = η₀ ∧ U = U₀ then kStar
    else defaultSparsifyChoices.pickK μ η U
  pickK_spec μ η U hη := by
    by_cases h : μ = μ₀ ∧ η = η₀ ∧ U = U₀
    · rcases h with ⟨rfl, rfl, rfl⟩
      simpa using hk
    · simp only [h, ↓reduceIte]
      exact defaultSparsifyChoices.pickK_spec μ η U hη
  pickPair G μ η χ U k :=
    if G = G₀ ∧ μ = μ₀ ∧ η = η₀ ∧ χ = χ₀ ∧ U = U₀ ∧ k = kStar then (iStar, iStar2)
    else defaultSparsifyChoices.pickPair G μ η χ U k
  pickPair_spec G μ η χ U k hη := by
    by_cases h : G = G₀ ∧ μ = μ₀ ∧ η = η₀ ∧ χ = χ₀ ∧ U = U₀ ∧ k = kStar
    · rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      simpa using hpair
    · simp only [h, ↓reduceIte]
      exact defaultSparsifyChoices.pickPair_spec G μ η χ U k hη
  orderPaths P :=
    if P = batchPaths G₀ μ₀ η₀ χ₀ kStar
        (ufansOfBlockPair μ₀ η₀ iStar iStar2 U₀ \ findBadUFans G₀ μ₀ η₀ χ₀ U₀ kStar) then ps
    else defaultSparsifyChoices.orderPaths P
  orderPaths_spec P := by
    by_cases h : P = batchPaths G₀ μ₀ η₀ χ₀ kStar
        (ufansOfBlockPair μ₀ η₀ iStar iStar2 U₀ \ findBadUFans G₀ μ₀ η₀ χ₀ U₀ kStar)
    · subst h; simpa using hps
    · simp only [h, ↓reduceIte]
      exact defaultSparsifyChoices.orderPaths_spec P

theorem sparsifyIter_choicesWith_eq {G₀ : EdgeGraph ℕ ℕ} {μ₀ η₀ : ℕ} {χ₀ : ℕ → Option ℕ}
    {U₀ : Finset (UFan3 ℕ ℕ)} {kStar iStar iStar2 : ℕ} {ps : List (AltPathSpec ℕ ℕ)}
    (hk : kStar ∈ Finset.Icc 1 η₀ ∧
      ∀ k' ∈ Finset.Icc 1 η₀,
        (socialUFansAt μ₀ η₀ kStar U₀).card ≤ (socialUFansAt μ₀ η₀ k' U₀).card)
    (hpair : (iStar, iStar2) ∈ orderedBlockPairs η₀ ∧
      ∀ q ∈ orderedBlockPairs η₀,
        (ufansOfBlockPair μ₀ η₀ q.1 q.2 U₀ \ badUFans G₀ μ₀ η₀ χ₀ U₀ kStar).card ≤
          (ufansOfBlockPair μ₀ η₀ iStar iStar2 U₀ \ badUFans G₀ μ₀ η₀ χ₀ U₀ kStar).card)
    (hps : ps.Nodup ∧ ps.toFinset = batchPaths G₀ μ₀ η₀ χ₀ kStar
      (ufansOfBlockPair μ₀ η₀ iStar iStar2 U₀ \ findBadUFans G₀ μ₀ η₀ χ₀ U₀ kStar))
    (iters steps : ℕ) :
    let c := choicesWith G₀ μ₀ η₀ χ₀ U₀ kStar iStar iStar2 ps hk hpair hps
    let res := sparsifyIter c G₀ μ₀ η₀ ⟨χ₀, U₀, iters, steps⟩
    res.coloring = (modifyBatch χ₀ U₀ ps).1 ∧
    res.ufans = (modifyBatch χ₀ U₀ ps).2.filter (fun f => IsUFan G₀ μ₀ (modifyBatch χ₀ U₀ ps).1 f) := by
  dsimp only [sparsifyIter, choicesWith]
  simp only [and_self, ↓reduceIte]

/-! ### Helper lemmas for heap splitting, merging, and `IsSeparable` after `modifyBatch` -/

private theorem free_split_iter_setup (scratch m card : ℕ) (hcard : card ≤ m) :
    Assn.free scratch (3 * m + 13) =
      Assn.list scratch (List.replicate card 0) *
      Assn.free (scratch + card) (m - card) *
      Assn.free (scratch + m) m *
      Assn.free (scratch + 2 * m) m *
      Assn.list (scratch + 3 * m) (List.replicate 9 0) *
      ((scratch + 3 * m + 9 ↦ 0) * (scratch + 3 * m + 10 ↦ 0)) *
      ((scratch + 3 * m + 11 ↦ 0) * (scratch + 3 * m + 12 ↦ 0)) := by
  have h1 : 3 * m + 13 = card + (m - card) + m + m + 9 + 2 + 2 := by omega
  have h_p1 : Assn.list (scratch + 3 * m + 9) (List.replicate 2 0) =
      (scratch + 3 * m + 9 ↦ 0) * (scratch + 3 * m + 10 ↦ 0) := by
    simp only [List.replicate_succ, List.replicate_zero, Assn.list, mul_one]
  have h_p2 : Assn.list (scratch + 3 * m + 11) (List.replicate 2 0) =
      (scratch + 3 * m + 11 ↦ 0) * (scratch + 3 * m + 12 ↦ 0) := by
    simp only [List.replicate_succ, List.replicate_zero, Assn.list, mul_one]
  simp only [Assn.free]
  rw [h1]
  simp only [List.replicate_add, Assn.list_append, List.length_append, List.length_replicate]
  rw [show scratch + (card + (m - card)) = scratch + m by omega,
      show scratch + (card + (m - card) + m) = scratch + 2 * m by omega,
      show scratch + (card + (m - card) + m + m) = scratch + 3 * m by omega,
      show scratch + (card + (m - card) + m + m + 9) = scratch + 3 * m + 9 by omega,
      show scratch + (card + (m - card) + m + m + 9 + 2) = scratch + 3 * m + 11 by omega,
      h_p1, h_p2]

private theorem list_append_tail_iter (scratch m : ℕ) (batchL recL : List ℕ)
    (hb : batchL.length = m) (hr : recL.length = 9) (w0 w1 iStar iStar2 : ℕ) :
    Assn.list (scratch + 2 * m) batchL *
      Assn.list (scratch + 3 * m) recL *
      (scratch + 3 * m + 9 ↦ w0) * (scratch + 3 * m + 10 ↦ w1) *
      (scratch + 3 * m + 11 ↦ iStar) * (scratch + 3 * m + 12 ↦ iStar2) =
      Assn.list (scratch + 2 * m) (batchL ++ recL ++ [w0, w1, iStar, iStar2]) := by
  have h1 : scratch + 2 * m + batchL.length = scratch + 3 * m := by omega
  have h2 : scratch + 2 * m + (batchL ++ recL).length = scratch + 3 * m + 9 := by
    rw [List.length_append, hb, hr]; omega
  rw [Assn.list_append, h2, Assn.list_append, h1]
  have htail : Assn.list (scratch + 3 * m + 9) [w0, w1, iStar, iStar2] =
      (scratch + 3 * m + 9 ↦ w0) * (scratch + 3 * m + 10 ↦ w1) *
      (scratch + 3 * m + 11 ↦ iStar) * (scratch + 3 * m + 12 ↦ iStar2) := by
    simp only [Assn.list, mul_one]
    have ha2 : scratch + 3 * m + 9 + 1 + 1 = scratch + 3 * m + 11 := by omega
    have ha3 : scratch + 3 * m + 9 + 1 + 1 + 1 = scratch + 3 * m + 12 := by omega
    rw [show scratch + 3 * m + 9 + 1 = scratch + 3 * m + 10 by omega,
        show scratch + 3 * m + 10 + 1 = scratch + 3 * m + 11 by omega,
        show scratch + 3 * m + 11 + 1 = scratch + 3 * m + 12 by omega]
    ac_rfl
  rw [htail]
  ac_rfl

private theorem free_merge_iter (scratch m card : ℕ) (hcard : card ≤ m) :
    Assn.free scratch card *
      Assn.free (scratch + card) (m - card) *
      Assn.free (scratch + m) m *
      Assn.free (scratch + 2 * m) (m + 13) =
      Assn.free scratch (3 * m + 13) := by
  have h1 : Assn.free scratch m =
      Assn.free scratch card * Assn.free (scratch + card) (m - card) := by
    conv_lhs => rw [show m = card + (m - card) by omega]
    exact Assn.free_add scratch card (m - card)
  have h2 : Assn.free scratch (2 * m) =
      Assn.free scratch m * Assn.free (scratch + m) m := by
    conv_lhs => rw [show 2 * m = m + m by omega]
    exact Assn.free_add scratch m m
  have h3 : Assn.free scratch (3 * m + 13) =
      Assn.free scratch (2 * m) * Assn.free (scratch + 2 * m) (m + 13) := by
    conv_lhs => rw [show 3 * m + 13 = 2 * m + (m + 13) by omega]
    exact Assn.free_add scratch (2 * m) (m + 13)
  rw [h3, h2, h1]

private theorem isSeparable_after_modifyBatch {G : EdgeGraph ℕ ℕ} {μ η iStar iStar2 kStar : ℕ}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ) (hij : (iStar, iStar2) ∈ orderedBlockPairs η)
    (hk : kStar ∈ Finset.Icc 1 η)
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U V' : Finset (UFan3 ℕ ℕ)} (hU : IsSeparableUFans G μ χ U)
    (hV' : V' ⊆ ufansOfBlockPair μ η iStar iStar2 U \ socialUFans μ η U)
    {ps : List (AltPathSpec ℕ ℕ)} (hnd : ps.Nodup)
    (hfin : ps.toFinset = batchPaths G μ η χ kStar V') :
    IsSeparable G μ (modifyBatch χ U ps).1 (modifyBatch χ U ps).2 := by
  have hij' := mem_orderedBlockPairs.mp hij
  dsimp only at hij'
  have hi : iStar ∈ Finset.Icc 1 (2 * η) := Finset.mem_Icc.mpr ⟨hij'.1, by omega⟩
  have hi' : iStar2 ∈ Finset.Icc 1 (2 * η) := Finset.mem_Icc.mpr ⟨by omega, hij'.2.2⟩
  have hpres := modifyBatch_preserves_invariants hχ hU.toIsSeparable hnd
    (fun p hp => by
      have hpB : p ∈ batchPaths G μ η χ kStar V' := hfin ▸ List.mem_toFinset.mpr hp
      obtain ⟨f, hfV', hpf⟩ := Finset.mem_biUnion.mp hpB
      have hf := hV' hfV'
      have hf_mem := (Finset.mem_sdiff.mp hf).1
      have hnsoc := fun hs => (Finset.mem_sdiff.mp hf).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf_mem).1, hs⟩)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hspec, _, _, _⟩ :=
        mem_computePaths_spec hη hμ hi hi' hk hχ
          (hU.mem_ufan f (Finset.mem_filter.mp hf_mem).1) hf_mem hnsoc hpf
      exact hspec)
    (fun p₁ hp₁ p₂ hp₂ _ => by
      obtain ⟨f₁, hf₁, hp₁f⟩ := Finset.mem_biUnion.mp (hfin ▸ List.mem_toFinset.mpr hp₁)
      obtain ⟨f₂, hf₂, hp₂f⟩ := Finset.mem_biUnion.mp (hfin ▸ List.mem_toFinset.mpr hp₂)
      exact (claim_5_1_strong hη hμ hi hi' hk hχ hU (hV' hf₁) (hV' hf₂) hp₁f hp₂f).2)
  exact hpres.2.2

private theorem iterSetup_credit_nat {m η card fbs : ℕ}
    (hm : 1 ≤ m) (hη : 1 ≤ η) (h2U : 2 * card ≤ m) (hfbs : fbs ≤ 23 * η * m) :
    35 + (30 * card + 55) + (220 * η * card + 60 * η + 40) + (1000 * fbs + 60) +
      (450 * η ^ 2 * card + 350 * η ^ 2 + 60) + (250 * card + 60) + 300 ≤
      25000 * m * η ^ 2 := by
  have hη_sq : η ≤ η ^ 2 := by nlinarith
  have h1_sq : 1 ≤ η ^ 2 := by nlinarith
  have h1_m : 1 ≤ m * η ^ 2 := by nlinarith
  have hηm : η * m ≤ m * η ^ 2 := by nlinarith
  have hη_c : η * card ≤ m * η ^ 2 := by nlinarith
  have hη2_c : 2 * (η ^ 2 * card) ≤ m * η ^ 2 := by nlinarith
  have hη2_m : η ^ 2 ≤ m * η ^ 2 := by nlinarith
  have hc_m : card ≤ m * η ^ 2 := by nlinarith
  have hη_le : η ≤ m * η ^ 2 := by nlinarith
  have hfbs_le : fbs ≤ 23 * (m * η ^ 2) := by
    calc fbs ≤ 23 * η * m := hfbs
      _ = 23 * (η * m) := by ring
      _ ≤ 23 * (m * η ^ 2) := Nat.mul_le_mul_left 23 hηm
  have h450 : 450 * η ^ 2 * card ≤ 225 * (m * η ^ 2) := by nlinarith
  have h220 : 220 * η * card ≤ 110 * (m * η ^ 2) := by nlinarith
  have h25000 : 25000 * m * η ^ 2 = 25000 * (m * η ^ 2) := by ring
  omega

private theorem iter_credit_nat {m η card mbs : ℕ}
    (hm : 1 ≤ m) (hη : 1 ≤ η) (h2U : 2 * card ≤ m) (hmbs : mbs ≤ 10 * η * m) :
    25000 * m * η ^ 2 + (1000 * mbs + 120) + (630 * card + 40) +
      (18 * card + 14) + (18 * (m + 13) + 14) + 300 ≤
      36000 * m * η ^ 2 := by
  have h1_sq : 1 ≤ η ^ 2 := by nlinarith
  have hηm : η * m ≤ m * η ^ 2 := by nlinarith
  have hm_le : m ≤ m * η ^ 2 := by nlinarith
  have h1_m : 1 ≤ m * η ^ 2 := by nlinarith
  have hc_le : 2 * card ≤ m * η ^ 2 := by omega
  have hmbs_le : mbs ≤ 10 * (m * η ^ 2) := by
    calc mbs ≤ 10 * η * m := hmbs
      _ = 10 * (η * m) := by ring
      _ ≤ 10 * (m * η ^ 2) := Nat.mul_le_mul_left 10 hηm
  have h25000 : 25000 * m * η ^ 2 = 25000 * (m * η ^ 2) := by ring
  have h36000 : 36000 * m * η ^ 2 = 36000 * (m * η ^ 2) := by ring
  omega

/-! ### Procedure 1: `spIterSetup` (lines 3–5 of Algorithm 4) -/

/-- Run lines 3–5 of Algorithm 4 (`u3Count`, `u3CopyActiveIds`, `spPickK`, `spFindBad`,
`spPickPair`, `spCollectBatch`), storing `(kStar, |U|)` in `outBuf[0..1]`, `(iStar, iStar2)`
in `pairOut[0..1]`, and returning `bSz = |𝒱|`. -/
wram_def spIterSetup (fCount fCopyIds fPickK fFindBad fPickPair fCollectBatch : ℕ)
    (cH, uH, m, r, eta, scratch) {
  ids := scratch
  badFlag := scratch + m
  batchIds := scratch + 2 * m
  recBuf := scratch + 3 * m
  outBuf := recBuf + 9
  pairOut := recBuf + 11
  sz := fCount(uH)
  z := fCopyIds(uH, ids)
  kStar := fPickK(uH, r, eta, ids, sz, recBuf)
  z := fFindBad(cH, uH, r, eta, kStar, ids, sz, badFlag, recBuf, outBuf)
  z := fPickPair(uH, r, eta, ids, sz, badFlag, recBuf, pairOut)
  iStar := mem[pairOut]
  iStar2 := mem[pairOut + 1]
  bSz := fCollectBatch(uH, r, iStar, iStar2, ids, sz, badFlag, batchIds, recBuf)
  mem[outBuf] := kStar
  mem[outBuf + 1] := sz
  return bSz
}

/-- Specification of `spIterSetup`. -/
def spIterSetupSpec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, η) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (scratch : ℕ),
      ⌜args = [cH, uH, uCfg.m, blockSize uCfg.μ η, η, scratch] ∧
        SubColUFan3Compat cCfg uCfg ∧
        1 ≤ uCfg.m ∧ 1 ≤ η ∧ 2 * η ≤ uCfg.μ ∧
        IsSeparableUFans G uCfg.μ χ U ∧ TypesInActive uCfg.μ η U⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.free scratch (3 * uCfg.m + 13)
  post := fun (cCfg, uCfg, G, χ, U, idMap, η) args ds bSz ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (scratch : ℕ) (idsL : List ℕ) (batchL : List ℕ) (recL : List ℕ)
      (kS : ℕ) (iS : ℕ) (iS2 : ℕ),
      let V' := ufansOfBlockPair uCfg.μ η iS iS2 U \ badUFans G uCfg.μ η χ U kS
      ⌜args = [cH, uH, uCfg.m, blockSize uCfg.μ η, η, scratch] ∧
        ds' = ds ∧ bSz = V'.card ∧
        idsL.Nodup ∧ idsL.toFinset = ufan3IdSet uCfg.m idMap ∧
        batchL.length = uCfg.m ∧ recL.length = 9 ∧
        kS ∈ Finset.Icc 1 η ∧
        (∀ k' ∈ Finset.Icc 1 η,
          (socialUFansAt uCfg.μ η kS U).card ≤ (socialUFansAt uCfg.μ η k' U).card) ∧
        (iS, iS2) ∈ orderedBlockPairs η ∧
        (∀ q ∈ orderedBlockPairs η,
          (ufansOfBlockPair uCfg.μ η q.1 q.2 U \ badUFans G uCfg.μ η χ U kS).card ≤
            V'.card) ∧
        (batchL.take V'.card).Nodup ∧
        (batchL.take V'.card).toFinset =
          (ufan3IdSet uCfg.m idMap).filter (fun id =>
            (match idMap id with | some f => decide (f ∈ V') | none => false) = true)⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list scratch idsL * Assn.free (scratch + U.card) (uCfg.m - U.card) *
      Assn.free (scratch + uCfg.m) uCfg.m *
      Assn.list (scratch + 2 * uCfg.m) batchL *
      Assn.list (scratch + 3 * uCfg.m) recL *
      (scratch + 3 * uCfg.m + 9 ↦ kS) * (scratch + 3 * uCfg.m + 10 ↦ U.card) *
      (scratch + 3 * uCfg.m + 11 ↦ iS) * (scratch + 3 * uCfg.m + 12 ↦ iS2)

theorem spIterSetup_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCount fCopyIds fPickK fFindBad fPickPair fCollectBatch : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (spIterSetup fCount fCopyIds fPickK fFindBad fPickPair fCollectBatch))
    (isPriv : ℕ → Bool)
    (hCount : OMeets (rdictOracle w dp isPriv) w p fCount
      (((u3CountSpec w).withCost fun _ _ => 35).toOSpec DictState))
    (hCopyIds : OMeets (rdictOracle w dp isPriv) w p fCopyIds
      (((u3CopyActiveIdsSpec w).withCost fun x _ => 30 * x.2.2.1.card + 55).toOSpec DictState))
    (hPickK : OMeets (rdictOracle w dp isPriv) w p fPickK
      (((spPickKSpec w).withCost fun x _ =>
        let (_, _, _, U, _, _, η, _, _) := x
        220 * η * U.card + 60 * η + 40).toOSpec DictState))
    (hFindBad : OMeets (rdictOracle w dp isPriv) w p fFindBad
      ((spFindBadSpec w).withCost fun x _ =>
        let (_, uCfg, G, χ, U, _, η, kStar, _, _, _, _) := x
        1000 * findBadSteps G uCfg.μ η χ U kStar + 60))
    (hPickPair : OMeets (rdictOracle w dp isPriv) w p fPickPair
      (((spPickPairSpec w).withCost fun x _ =>
        let (_, _, _, U, _, _, η, _, _, _, _, _) := x
        450 * η ^ 2 * U.card + 350 * η ^ 2 + 60).toOSpec DictState))
    (hCollectBatch : OMeets (rdictOracle w dp isPriv) w p fCollectBatch
      (((spCollectBatchSpec w).withCost fun x _ =>
        let (_, _, _, U, _, _, _, _, _, _, _, _) := x
        250 * U.card + 60).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((spIterSetupSpec w).withCost fun x _ =>
        let (_, uCfg, _, _, _, _, η) := x
        25000 * uCfg.m * η ^ 2) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, η⟩ with hcompat hm_pos hη hμ hU hAct
  sep_apply (show Assn.free scratch (3 * uCfg.m + 13) =
      Assn.list scratch (List.replicate (3 * uCfg.m + 13) 0) by rfl)
  sep_words
  have hχ_u : G.IsPartialColoring uCfg.μ χ := hcompat.μ_eq ▸ hwords_1
  have hsc_lt : scratch + (3 * uCfg.m + 13) ≤ 2 ^ w := by
    have hne : List.replicate (3 * uCfg.m + 13) 0 ≠ [] := by simp
    have h1 : scratch + (List.replicate (3 * uCfg.m + 13) 0).length ≤ 2 ^ w :=
      (by assumption : List.replicate (3 * uCfg.m + 13) 0 ≠ [] → _) hne
    simpa [List.length_replicate] using h1
  sep_apply (show Assn.list scratch (List.replicate (3 * uCfg.m + 13) 0) =
      Assn.free scratch (3 * uCfg.m + 13) by rfl)
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hI := h; have hW := h_1
  sep_apply ufan3DS_intro hI hW
  have h2U : 2 * U.card ≤ uCfg.m := by
    have := hU.toIsSeparable.two_mul_card_le_edges
    rw [hI.edges_eq, Finset.card_range] at this; exact this
  have hU_le_m : U.card ≤ uCfg.m := by omega
  sep_apply (free_split_iter_setup scratch uCfg.m U.card hU_le_m)
  -- Address setup
  sep_step
  sep_step; subst hbadFlag
  sep_step; subst hbatchIds
  sep_step; subst hrecBuf
  sep_step; subst houtBuf
  sep_step; subst hpairOut
  -- 1. `u3Count`
  sep_step from (uCfg, G, U, idMap, ds)
  -- 2. `u3CopyActiveIds`
  sep_step from (uCfg, G, U, idMap, ds, List.replicate U.card 0) with hidsNd hidsFin
  -- 3. `spPickK`
  sep_step from (uCfg, G, χ, U, idMap, ds, η, l, List.replicate 9 0) with hk_mem hk_min hrec1
  -- 4. `spFindBad`
  sep_step from (cCfg, uCfg, G, χ, U, idMap, η, kStar, l, recL_1, 0, 0) with
    hbadAct hrec2 hmark_eq
  -- 5. `spPickPair`
  sep_step from (uCfg, G, χ, U, idMap, ds, η, l, badL, recL_2, 0, 0) with
    hrec3 hpair_mem hpair_max
  rw [hmark_eq] at hpair_max
  -- Read `(iStar, iStar2)` from `pairOut`
  sep_step
  sep_step
  -- 6. `spCollectBatch`
  sep_step from (uCfg, G, χ, U, idMap, ds, η, iStar, iStar2, l, badL, recL_3) with
    hbLen hrec4 hbatchNd hbatchFin
  rw [hmark_eq] at hbatchNd hbatchFin
  have hfb_le : findBadSteps G uCfg.μ η χ U kStar ≤ 23 * η * uCfg.m := by
    have h1 := findBadSteps_le hη hμ hχ_u hU hAct hk_mem
    rwa [hI.edges_eq, Finset.card_range] at h1
  have hcred := iterSetup_credit_nat hm_pos hη h2U hfb_le
  have hk_w : kStar < 2 ^ w := by
    have := (Finset.mem_Icc.mp hk_mem).2; have := hW.μ_lt; omega
  have hsz_w : U.card < 2 ^ w := by have := hW.rec_lt; omega
  have hcred_z := Int.ofNat_le.mpr hcred
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcred_z
  sep_run

/-! ### Procedure 2: `spIter` (complete single iteration of Algorithm 4) -/

/-- Execute one complete iteration of Algorithm 4 (`Sparsify-Types`, lines 3–7), restoring
`Assn.free scratch (3 * m + 13)` on exit. -/
wram_def spIter (fSetup fModifyBatch fRemoveDamaged fZero : ℕ)
    (cH, uH, m, r, eta, scratch) {
  ids := scratch
  batchIds := scratch + 2 * m
  recBuf := scratch + 3 * m
  outBuf := recBuf + 9
  pairOut := recBuf + 11
  bSz := fSetup(cH, uH, m, r, eta, scratch)
  kStar := mem[outBuf]
  sz := mem[outBuf + 1]
  iStar := mem[pairOut]
  iStar2 := mem[pairOut + 1]
  z := fModifyBatch(cH, uH, r, iStar, iStar2, kStar, batchIds, bSz, recBuf, outBuf)
  z := fRemoveDamaged(uH, ids, sz, recBuf)
  z := fZero(ids, sz)
  tailLen := m + 13
  z := fZero(batchIds, tailLen)
  return 0
}

/-- Specification of `spIter`: executes one iteration of `sparsifyIter choices` for some
`choices : SparsifyChoices ℕ ℕ`, restores `Assn.free scratch (3 * m + 13)`, and preserves all
dictionary keys outside tags `{0, 1}` (hence preserving `DictTag2Empty`). -/
def spIterSpec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, η) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (scratch : ℕ),
      ⌜args = [cH, uH, uCfg.m, blockSize uCfg.μ η, η, scratch] ∧
        SubColUFan3Compat cCfg uCfg ∧
        1 ≤ uCfg.m ∧ 1 ≤ η ∧ 2 * η ≤ uCfg.μ ∧
        IsSeparableUFans G uCfg.μ χ U ∧ TypesInActive uCfg.μ η U⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.free scratch (3 * uCfg.m + 13)
  post := fun (cCfg, uCfg, G, χ, U, _, η) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (scratch : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UFan3 ℕ ℕ)) (idMap' : ℕ → Option (UFan3 ℕ ℕ)),
      ⌜args = [cH, uH, uCfg.m, blockSize uCfg.μ η, η, scratch] ∧
        r = 0 ∧
        (∃ choices : SparsifyChoices ℕ ℕ, ∀ iters steps,
          χ' = (sparsifyIter choices G uCfg.μ η ⟨χ, U, iters, steps⟩).coloring ∧
          U' = (sparsifyIter choices G uCfg.μ η ⟨χ, U, iters, steps⟩).ufans) ∧
        (∀ k : ℕ × ℕ, k.1 % 4 ≠ 0 → k.1 % 4 ≠ 1 → ds' k = ds k)⌝ *
      subColoringDS w cH cCfg G χ' ds' *
      ufan3DS w uH uCfg G U' idMap' ds' *
      Assn.free scratch (3 * uCfg.m + 13)

theorem spIter_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fSetup fModifyBatch fRemoveDamaged fZero : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (spIter fSetup fModifyBatch fRemoveDamaged fZero))
    (isPriv : ℕ → Bool)
    (hSetup : OMeets (rdictOracle w dp isPriv) w p fSetup
      ((spIterSetupSpec w).withCost fun x _ =>
        let (_, uCfg, _, _, _, _, η) := x
        25000 * uCfg.m * η ^ 2))
    (hModifyBatch : OMeets (rdictOracle w dp isPriv) w p fModifyBatch
      ((spModifyBatchSpec w).withCost fun x _ =>
        let (_, uCfg, G, χ, _, V', _, η, _, _, kStar, _, _, _, _) := x
        1000 * modifyBatchSteps G uCfg.μ η χ kStar V' + 120))
    (hRemoveDamaged : OMeets (rdictOracle w dp isPriv) w p fRemoveDamaged
      ((spRemoveDamagedSpec w).withCost fun x _ => 630 * x.2.2.2.1.card + 40))
    (hZero : OMeets (rdictOracle w dp isPriv) w p fZero
      (((arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14).toOSpec DictState))) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((spIterSpec w).withCost fun x _ =>
        let (_, uCfg, _, _, _, _, η) := x
        36000 * uCfg.m * η ^ 2) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, η⟩ with hcompat hm_pos hη hμ hU hAct
  sep_apply (show Assn.free scratch (3 * uCfg.m + 13) =
      Assn.list scratch (List.replicate (3 * uCfg.m + 13) 0) by rfl)
  sep_words
  have hχ_u : G.IsPartialColoring uCfg.μ χ := hcompat.μ_eq ▸ hwords_1
  have hsc_lt : scratch + (3 * uCfg.m + 13) ≤ 2 ^ w := by
    have hne : List.replicate (3 * uCfg.m + 13) 0 ≠ [] := by simp
    have h1 : scratch + (List.replicate (3 * uCfg.m + 13) 0).length ≤ 2 ^ w :=
      (by assumption : List.replicate (3 * uCfg.m + 13) 0 ≠ [] → _) hne
    simpa [List.length_replicate] using h1
  sep_apply (show Assn.list scratch (List.replicate (3 * uCfg.m + 13) 0) =
      Assn.free scratch (3 * uCfg.m + 13) by rfl)
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hI := h; have hW := h_1
  sep_apply ufan3DS_intro hI hW
  have h2U : 2 * U.card ≤ uCfg.m := by
    have := hU.toIsSeparable.two_mul_card_le_edges
    rw [hI.edges_eq, Finset.card_range] at this; exact this
  have hU_le_m : U.card ≤ uCfg.m := by omega
  -- Address setup
  sep_step
  sep_step; subst hbatchIds
  sep_step; subst hrecBuf
  sep_step; subst houtBuf
  sep_step; subst hpairOut
  -- 1. `spIterSetup`
  sep_step from (cCfg, uCfg, G, χ, U, idMap, η) with
    hidsNd hidsFin hbLen hrec1 hk_mem hk_min hpair_mem hpair_max hbatchNd hbatchFin
  subst hbSz
  -- Load `kStar, sz, iStar, iStar2`
  sep_step
  sep_step
  sep_step
  sep_step
  set V' := ufansOfBlockPair uCfg.μ η iS iS2 U \ badUFans G uCfg.μ η χ U kS
  have hV'_nsoc : V' ⊆ ufansOfBlockPair uCfg.μ η iS iS2 U \ socialUFans uCfg.μ η U := by
    intro g hg
    rw [Finset.mem_sdiff] at hg ⊢
    exact ⟨hg.1, fun hs => hg.2 (socialUFans_subset_badUFans G uCfg.μ η χ U kS hs)⟩
  -- 2. `spModifyBatch`
  sep_step from (cCfg, uCfg, G, χ, U, V', idMap, η, iS, iS2, kS,
      batchL, recL_1, kS, U.card) with hrec2 hpsNd hpsFin hds1
  -- Properties for `spRemoveDamaged`
  have hsep_mod : IsSeparable G uCfg.μ (modifyBatch χ U ps).1 (modifyBatch χ U ps).2 :=
    isSeparable_after_modifyBatch hη hμ hpair_mem hk_mem hχ_u hU hV'_nsoc hpsNd hpsFin
  have hcard_mod : (modifyBatch χ U ps).2.card = U.card := by
    rw [modifyBatch_snd_eq_image, Finset.card_image_of_injective _ (modifyBatchUFan3_injective ps)]
  have hidSet_mod : ufan3IdSet uCfg.m (fun id => (idMap id).map (modifyBatchUFan3 ps)) =
      ufan3IdSet uCfg.m idMap := by
    ext id; simp only [ufan3IdSet, Finset.mem_filter, Finset.mem_range]
    cases idMap id <;> simp
  have hidsFin_mod : idsL.toFinset =
      ufan3IdSet uCfg.m (fun id => (idMap id).map (modifyBatchUFan3 ps)) := by
    rw [hidSet_mod]; exact hidsFin
  -- 3. `spRemoveDamaged`
  sep_step from (uCfg, G, (modifyBatch χ U ps).1, (modifyBatch χ U ps).2,
      fun id => (idMap id).map (modifyBatchUFan3 ps), idsL, recL_2) with _ hds2 hrec3
  -- Lift `subColoringDS` across `ds₁ → ds₂`
  sep_apply (subColoringDS_of_preservesNonPsi hds2)
  -- 4. Zero `ids[0..U.card-1]`
  have hidsLen : idsL.length = U.card := ids_length_eq_card hI.card_idSet_eq hidsNd hidsFin
  sep_step from idsL
  -- 5. Zero contiguous tail `batchL ++ recOut ++ [w0, w1, iS, iS2]` of length `uCfg.m + 13`
  sep_apply (list_append_tail_iter scratch uCfg.m batchL recOut hbLen hrec3 w0 w1 iS iS2)
  have htail_len : (batchL ++ recOut ++ [w0, w1, iS, iS2]).length = uCfg.m + 13 := by
    simp [hbLen, hrec3]
  have htail_w : uCfg.m + 13 < 2 ^ w := by omega
  sep_step; subst htailLen
  sep_step from (batchL ++ recOut ++ [w0, w1, iS, iS2])
  -- Merge zeroed blocks back into `Assn.free scratch (3 * uCfg.m + 13)`
  sep_apply (show Assn.free scratch idsL.length = Assn.free scratch U.card by rw [hidsLen])
  sep_apply (show Assn.free (scratch + 2 * uCfg.m)
      (batchL ++ recOut ++ [w0, w1, iS, iS2]).length =
      Assn.free (scratch + 2 * uCfg.m) (uCfg.m + 13) by rw [htail_len])
  sep_apply (free_merge_iter scratch uCfg.m U.card hU_le_m)
  -- Build `SparsifyChoices` and close!
  have hbad_eq : findBadUFans G uCfg.μ η χ U kS = badUFans G uCfg.μ η χ U kS :=
    findBadUFans_eq_badUFans hη hμ hk_mem hχ_u hU hAct
  have hpsFin_find : ps.toFinset = batchPaths G uCfg.μ η χ kS
      (ufansOfBlockPair uCfg.μ η iS iS2 U \ findBadUFans G uCfg.μ η χ U kS) := by
    rw [hbad_eq]; exact hpsFin
  let choices := choicesWith G uCfg.μ η χ U kS iS iS2 ps
    ⟨hk_mem, hk_min⟩ ⟨hpair_mem, hpair_max⟩ ⟨hpsNd, hpsFin_find⟩
  have hiter_eq : ∃ choices : SparsifyChoices ℕ ℕ, ∀ iters steps,
      (modifyBatch χ U ps).1 = (sparsifyIter choices G uCfg.μ η ⟨χ, U, iters, steps⟩).coloring ∧
      ((modifyBatch χ U ps).2.filter fun f => IsUFan G uCfg.μ (modifyBatch χ U ps).1 f) =
        (sparsifyIter choices G uCfg.μ η ⟨χ, U, iters, steps⟩).ufans := by
    refine ⟨choices, fun iters steps => ?_⟩
    have h := sparsifyIter_choicesWith_eq ⟨hk_mem, hk_min⟩ ⟨hpair_mem, hpair_max⟩
      ⟨hpsNd, hpsFin_find⟩ iters steps
    exact ⟨h.1.symm, h.2.symm⟩
  have hds_all : ∀ k : ℕ × ℕ, k.1 % 4 ≠ 0 → k.1 % 4 ≠ 1 → ds_2 k = ds k := by
    intro k hk0 hk1
    exact (hds2 k hk1).symm.trans (hds1 k hk0 hk1)
  have hij' := mem_orderedBlockPairs.mp hpair_mem
  dsimp only at hij'
  have hmbs_le : modifyBatchSteps G uCfg.μ η χ kS V' ≤ 10 * η * uCfg.m := by
    have h1 := modifyBatchSteps_le hη hμ
      (Finset.mem_Icc.mpr ⟨hij'.1, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, hij'.2.2⟩)
      hk_mem hχ_u hU hV'_nsoc
    rwa [hI.edges_eq, Finset.card_range] at h1
  have hcred := iter_credit_nat hm_pos hη h2U hmbs_le
  have hcred_z := Int.ofNat_le.mpr hcred
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcred_z
  sep_run

end VizingDet.Prog
