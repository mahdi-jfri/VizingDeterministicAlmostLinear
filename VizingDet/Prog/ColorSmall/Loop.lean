module

public import VizingDet.Prog.ColorSmall.StepAndDrain
public import VizingDet.Main.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main loop and top-level `Color-Small` procedures (Item 4b)

Implements the `μ²`-iteration loop of `Color-Small` (Section 6, Lemma 4.2) and proves that it
achieves `ColorSmallPost` (`VizingDet/Main/Specs.lean`) in `O(m μ² + 1)` oracle steps under
`rdictOracle w dp isPriv`, with no `Θ(n)` or `Θ(μ²)` scans, leaving `UFan3DS` empty (`U' = ∅`,
`idMap' = fun _ => none`), all tag-`1` (`ψ`) dictionary keys cleared, and all scratch buffers
zeroed:

* `colorSmallLocalScratch m := 3 * m + 13` and `colorSmallScratchSize n m μ := n + μ * μ + (3 * m + 13)`.
* `colorSmallCore (fCount fIdxInit fIterStep fDrain fIdxClear fZeroSmall) (cH, uH, inPhi, cntBuf, locBuf)`
  (`OMeets`, cost `6000 * (cCfg.m * cCfg.μ ^ 2 + 1)`): runs the `≤ μ²`-iteration loop (with an
  `O(1)` fast path when `U₀ = ∅`), drains any remaining u-fans, clears the temporary `Φ` set,
  and restores all scratch buffers.
* `colorSmallProg (fCore) (cH, uH, scratch)` (`OMeets`, cost `6060 * (cCfg.m * cCfg.μ ^ 2 + 1)`):
  thin wrapper taking a single contiguous `Assn.free scratch (colorSmallScratchSize n m μ)` block.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 Vizing.EdgeGraph Vizing.Sec8Prog VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Scratch layout and constants -/

/-- Local scratch size (words) for `colorSmallCore`, excluding `inPhi[n]` and `cntBuf[μ²]`:
`idBuf[m] + phiH[2m + 2] + recBuf[9] + outBuf[2] = 3m + 13`. -/
def colorSmallLocalScratch (m : ℕ) : ℕ := 3 * m + 13

/-- Total contiguous scratch size (words) for `colorSmallProg`:
`inPhi[n] + cntBuf[μ²] + locBuf[3m + 13]`. -/
def colorSmallScratchSize (n m μ : ℕ) : ℕ := n + μ * μ + colorSmallLocalScratch m

/-- Cost constant for `colorSmallCore` (`O(m μ² + 1)` oracle steps). -/
def colorSmallCoreCost : ℕ := 6000

/-- Cost constant for `colorSmallProg` (`O(m μ² + 1)` oracle steps). -/
def colorSmallProgCost : ℕ := 6060

theorem free_split_colorSmallLocal (locBuf m : ℕ) :
    Assn.free locBuf (colorSmallLocalScratch m) =
      Assn.free locBuf m *
      Assn.free (locBuf + m) (2 * m + 2) *
      Assn.free (locBuf + m + (2 * m + 2)) 9 *
      Assn.free (locBuf + m + (2 * m + 2) + 9) 2 := by
  dsimp only [colorSmallLocalScratch]
  have h1 : 3 * m + 13 = m + ((2 * m + 2) + (9 + 2)) := by omega
  rw [h1, Assn.free_add, Assn.free_add, Assn.free_add]
  simp only [Assn.free, mul_assoc]

theorem free_split_colorSmallScratch (scratch n m μ : ℕ) :
    Assn.free scratch (colorSmallScratchSize n m μ) =
      Assn.free scratch n *
      Assn.free (scratch + n) (μ * μ) *
      Assn.free (scratch + n + μ * μ) (colorSmallLocalScratch m) := by
  dsimp only [colorSmallScratchSize]
  rw [show n + μ * μ + colorSmallLocalScratch m =
      n + (μ * μ + colorSmallLocalScratch m) by omega,
    Assn.free_add, Assn.free_add]
  simp only [Assn.free, mul_assoc]

private theorem free_two_eq (a : ℕ) :
    Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) := by
  simp [Assn.free, Assn.list]

private theorem ufan3_empty_idMap_and_psi' {idMap : ℕ → Option (UFan3 ℕ ℕ)}
    {ds : DictState}
    (hid_mem : ∀ id f, idMap id = some f → f ∈ (∅ : Finset (UFan3 ℕ ℕ)))
    (hpsi : Psi3DictInv idMap ds) :
    idMap = (fun _ => none) ∧ ∀ k : ℕ × ℕ, k.1 % 4 = 1 → ds k = none := by
  have hid : idMap = fun _ => none := by
    funext id
    cases hs : idMap id with
    | none => rfl
    | some f => exact absurd (hid_mem id f hs) (Finset.notMem_empty _)
  refine ⟨hid, fun ⟨k1, k2⟩ hk => ?_⟩
  have hk_eq : (k1, k2) = keyPsi (k1 / 4) k2 := Prod.ext (by dsimp [keyPsi]; omega) rfl
  rw [hk_eq]
  cases hd : ds (keyPsi (k1 / 4) k2) with
  | none => rfl
  | some id =>
    obtain ⟨f, hslot, _⟩ := (hpsi (k1 / 4) k2).1 id hd
    rw [hid] at hslot; cases hslot

/-! ### Pure loop invariant for the `μ²`-iteration loop -/

/-- Loop invariant carried across iterations of `colorSmallCore`, mirroring `colorSmallLoop_spec`
(`VizingDet/ColorSmall/Main.lean`). -/
structure ColorSmallLoopInv (cCfg : SubColCfg) (G : EdgeGraph ℕ ℕ)
    (χ₀ : ℕ → Option ℕ) (U₀ : Finset (UFan3 ℕ ℕ)) (ds₀ : DictState)
    (rem : ℕ) (χ : ℕ → Option ℕ) (U : Finset (UFan3 ℕ ℕ)) (C : Finset ℕ)
    (ds : DictState) (rL : List ℕ) : Prop where
  ext : G.ExtendsTo cCfg.μ χ₀ χ C
  C_sub : C ⊆ G.uncolored χ₀
  sep : IsSeparableUFans G cCfg.μ χ U
  U_sub : U ⊆ U₀
  card_add : U.card + C.card ≤ U₀.card
  card_drop : U₀.card ≤ U.card + 2 * C.card
  decay : (U.card : ℝ) ≤
    (U₀.card : ℝ) * (1 - 1 / (6 * (cCfg.μ : ℝ) ^ 2)) ^ (cCfg.μ ^ 2 - rem)
  out_eq : ∀ e, e ∉ G.edges → χ e = χ₀ e
  pres : DictPreservesTagGe2 ds₀ ds
  rem_le : rem ≤ cCfg.μ ^ 2
  pos_imp_nonempty : 0 < rem → U.Nonempty
  rL_len : rL.length = 9

theorem ColorSmallLoopInv.init {cCfg : SubColCfg} {G : EdgeGraph ℕ ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UFan3 ℕ ℕ)} {ds₀ : DictState}
    (hχ : G.IsPartialColoring cCfg.μ χ₀) (hU : IsSeparableUFans G cCfg.μ χ₀ U₀)
    (hUne : U₀.Nonempty) :
    ColorSmallLoopInv cCfg G χ₀ U₀ ds₀ (cCfg.μ ^ 2) χ₀ U₀ ∅ ds₀ (List.replicate 9 0) where
  ext := ⟨hχ, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => h⟩
  C_sub := Finset.empty_subset _
  sep := hU
  U_sub := Finset.Subset.refl _
  card_add := by simp
  card_drop := by simp
  decay := by simp
  out_eq := fun _ _ => rfl
  pres := DictPreservesTagGe2.refl _
  rem_le := le_rfl
  pos_imp_nonempty := fun _ => hUne
  rL_len := by simp

private theorem decay_base_nonneg {μ : ℕ} (hμ2 : 2 ≤ μ) :
    0 ≤ (1 : ℝ) - 1 / (6 * (μ : ℝ) ^ 2) := by
  have hden_pos : (0 : ℝ) < 6 * (μ : ℝ) ^ 2 := by
    have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : 0 < μ)
    have hsq : (0 : ℝ) < (μ : ℝ) ^ 2 := pow_pos hμ_pos 2
    linarith
  have hden_ge1 : (1 : ℝ) ≤ 6 * (μ : ℝ) ^ 2 := by
    have hμ_ge : (2 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ2
    have hsq : (4 : ℝ) ≤ (μ : ℝ) ^ 2 := by nlinarith
    linarith
  have hinv_le : 1 / (6 * (μ : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one hden_pos]; exact hden_ge1
  linarith

theorem ColorSmallLoopInv.step {cCfg : SubColCfg} {G : EdgeGraph ℕ ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UFan3 ℕ ℕ)} {ds₀ : DictState}
    {rem rem' : ℕ} {χ χ' : ℕ → Option ℕ} {U U' : Finset (UFan3 ℕ ℕ)} {C C1 : Finset ℕ}
    {ds ds' : DictState} {rL rL' : List ℕ}
    (hinv : ColorSmallLoopInv cCfg G χ₀ U₀ ds₀ rem χ U C ds rL)
    (hμ2 : 2 ≤ cCfg.μ)
    (hext1 : G.ExtendsTo cCfg.μ χ χ' C1) (hC1_sub : C1 ⊆ G.uncolored χ)
    (hU1_sep : IsSeparableUFans G cCfg.μ χ' U') (hU1_sub : U' ⊆ U)
    (hU1_add : U'.card + C1.card ≤ U.card) (hU1_drop : U.card ≤ U'.card + 2 * C1.card)
    (hprog1 : U.card ≤ 6 * cCfg.μ ^ 2 * C1.card)
    (hout1 : ∀ e, e ∉ G.edges → χ' e = χ e)
    (hrL' : rL'.length = 9) (hpres1 : DictPreservesTagGe2 ds ds')
    (hrem'_le : rem' ≤ cCfg.μ ^ 2) (hpos' : 0 < rem' → U'.Nonempty)
    (hcase : (rem' = 0 ∧ U' = ∅) ∨ rem' + 1 = rem) :
    ColorSmallLoopInv cCfg G χ₀ U₀ ds₀ rem' χ' U' (C ∪ C1) ds' rL' := by
  have hC_edges : C ⊆ G.edges := fun e he => (EdgeGraph.mem_uncolored.mp (hinv.C_sub he)).1
  have hext_all : G.ExtendsTo cCfg.μ χ₀ χ' (C ∪ C1) := hinv.ext.trans hC_edges hext1
  have hC_uncol_all : C ∪ C1 ⊆ G.uncolored χ₀ := by
    intro e he
    rcases Finset.mem_union.mp he with heC | he1
    · exact hinv.C_sub heC
    · exact (Finset.mem_sdiff.mp (hinv.ext.uncolored_subset (hC1_sub he1))).1
  have hdisj_C : Disjoint C C1 := by
    rw [Finset.disjoint_left]
    intro e heC he1
    exact hinv.ext.2.1 e heC (EdgeGraph.mem_uncolored.mp (hC1_sub he1)).2
  have hcard_C : (C ∪ C1).card = C.card + C1.card := Finset.card_union_of_disjoint hdisj_C
  have hq_nonneg : 0 ≤ (1 : ℝ) - 1 / (6 * (cCfg.μ : ℝ) ^ 2) := decay_base_nonneg hμ2
  have hdecay' : (U'.card : ℝ) ≤
      (U₀.card : ℝ) * (1 - 1 / (6 * (cCfg.μ : ℝ) ^ 2)) ^ (cCfg.μ ^ 2 - rem') := by
    rcases hcase with ⟨_, hU'e⟩ | hsucc
    · simp only [hU'e, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq_nonneg _)
    · let q : ℝ := 1 - 1 / (6 * (cCfg.μ : ℝ) ^ 2)
      have hden_pos : (0 : ℝ) < 6 * (cCfg.μ : ℝ) ^ 2 := by
        have hμ_pos : (0 : ℝ) < (cCfg.μ : ℝ) := by exact_mod_cast (by omega : 0 < cCfg.μ)
        have hsq : (0 : ℝ) < (cCfg.μ : ℝ) ^ 2 := pow_pos hμ_pos 2
        linarith
      have hprog_real : (U.card : ℝ) / (6 * (cCfg.μ : ℝ) ^ 2) ≤ (C1.card : ℝ) := by
        rw [div_le_iff₀ hden_pos]
        have hnat : (U.card : ℝ) ≤ ((6 * cCfg.μ ^ 2 * C1.card : ℕ) : ℝ) := by
          exact_mod_cast hprog1
        push_cast at hnat
        linarith
      have hadd_real : (U'.card : ℝ) + (C1.card : ℝ) ≤ (U.card : ℝ) := by
        exact_mod_cast hU1_add
      have hstep_decay : (U'.card : ℝ) ≤ (U.card : ℝ) * q := by
        have hrewrite : (U.card : ℝ) * q = (U.card : ℝ) - (U.card : ℝ) / (6 * (cCfg.μ : ℝ) ^ 2) := by
          dsimp only [q]; ring
        rw [hrewrite]; linarith
      have hexp : cCfg.μ ^ 2 - rem' = (cCfg.μ ^ 2 - rem) + 1 := by
        have := hinv.rem_le; omega
      rw [hexp]
      calc (U'.card : ℝ)
          ≤ (U.card : ℝ) * q := hstep_decay
        _ ≤ ((U₀.card : ℝ) * q ^ (cCfg.μ ^ 2 - rem)) * q :=
            mul_le_mul_of_nonneg_right hinv.decay hq_nonneg
        _ = (U₀.card : ℝ) * q ^ ((cCfg.μ ^ 2 - rem) + 1) := by rw [mul_assoc, ← pow_succ]
  exact ⟨hext_all, hC_uncol_all, hU1_sep, Finset.Subset.trans hU1_sub hinv.U_sub,
    by have := hinv.card_add; omega,
    by have := hinv.card_drop; omega,
    hdecay', fun e he => (hout1 e he).trans (hinv.out_eq e he),
    hinv.pres.trans hpres1, hrem'_le, hpos', hrL'⟩

theorem ColorSmallLoopInv.finish {cCfg : SubColCfg} {G : EdgeGraph ℕ ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UFan3 ℕ ℕ)} {ds₀ : DictState}
    {χ : ℕ → Option ℕ} {U : Finset (UFan3 ℕ ℕ)} {C : Finset ℕ}
    {ds : DictState} {rL : List ℕ}
    (hinv : ColorSmallLoopInv cCfg G χ₀ U₀ ds₀ 0 χ U C ds rL)
    (hμ2 : 2 ≤ cCfg.μ) :
    U₀.card ≤ 20 * C.card := by
  have hμ2sq : 1 ≤ cCfg.μ ^ 2 := by nlinarith
  have hd1 : (U.card : ℝ) ≤ (U₀.card : ℝ) * (1 - 1 / (6 * (cCfg.μ : ℝ) ^ 2)) ^ (cCfg.μ ^ 2) := by
    simpa only [Nat.sub_zero] using hinv.decay
  have hpow : (1 - 1 / (6 * (cCfg.μ : ℝ) ^ 2)) ^ (cCfg.μ ^ 2) ≤ 9 / 10 := by
    simpa only [Nat.cast_pow] using one_sub_inv_six_pow_le hμ2sq
  have hd2 : (U.card : ℝ) ≤ (U₀.card : ℝ) * (9 / 10) :=
    le_trans hd1 (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg U₀.card))
  have hdrop_real : (U₀.card : ℝ) ≤ (U.card : ℝ) + 2 * (C.card : ℝ) := by
    exact_mod_cast hinv.card_drop
  have h20_real : (U₀.card : ℝ) ≤ ((20 * C.card : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast h20_real

/-! ### `colorSmallCore`: main `μ²`-iteration loop with explicit scratch pointers -/

/-- Main `Color-Small` procedure with explicit pointers for the vertex scratch array `inPhi[n]`,
the type-counter buffer `cntBuf[μ²]`, and the local scratch buffer `locBuf[3m + 13]`. -/
wram_def colorSmallCore (fCount fIdxInit fIterStep fDrain fIdxClear fZeroSmall : ℕ)
    (cH, uH, inPhi, cntBuf, locBuf) {
  sz := fCount(uH)
  if 0 < sz {
    m := mem[cH + 1]
    mu := mem[cH + 2]
    phiH := locBuf + m
    recBuf := phiH + 2 * m + 2
    outBuf := recBuf + 9
    d := fIdxInit(phiH, m)
    rem := mu * mu
    while 0 < rem {
      d := fIterStep(cH, uH, locBuf, cntBuf, phiH, inPhi, recBuf, outBuf)
      sz := fCount(uH)
      if sz == 0 {
        rem := 0
      } else {
        rem := rem - 1
      }
    }
    d := fDrain(uH)
    d := fIdxClear(phiH)
    d := fZeroSmall(recBuf, outBuf)
    return 0
  } else {
    return 0
  }
}

/-- Specification of `colorSmallCore`: extends `χ` to a subset `S ⊆ G.uncolored χ` with
`|U| ≤ 20 * |S|` (hence `ColorSmallPost` with constant `colorSmallCoreCost`), empties `UFan3DS`
(`U' = ∅`, `idMap' = fun _ => none`), clears all tag-`1` (`ψ`) dictionary keys, preserves all
tag-`≥ 2` dictionary keys and colors outside `G.edges`, and returns all three scratch arrays
zeroed. -/
def colorSmallCoreSpec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (inPhi : ℕ) (cntBuf : ℕ) (locBuf : ℕ),
      ⌜args = [cH, uH, inPhi, cntBuf, locBuf] ∧
        uCfg.n = cCfg.n ∧ uCfg.m = cCfg.m ∧ uCfg.μ = cCfg.μ ∧
        uCfg.dictH = cCfg.dictH ∧ uCfg.dictK = cCfg.dictK ∧
        G.IsPartialColoring cCfg.μ χ ∧
        IsSeparableUFans G cCfg.μ χ U ∧
        cCfg.μ * cCfg.μ < 2 ^ w⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.free inPhi cCfg.n *
      Assn.free cntBuf (cCfg.μ * cCfg.μ) *
      Assn.free locBuf (colorSmallLocalScratch cCfg.m)
  post := fun (cCfg, uCfg, G, χ, U, _) args ds v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (inPhi : ℕ) (cntBuf : ℕ) (locBuf : ℕ) (χ' : ℕ → Option ℕ),
      ⌜args = [cH, uH, inPhi, cntBuf, locBuf] ∧ v = 0 ∧
        (∃ S : Finset ℕ, S ⊆ G.uncolored χ ∧ G.ExtendsTo cCfg.μ χ χ' S ∧
          U.card ≤ 20 * S.card) ∧
        ColorSmallPost G cCfg.μ χ U
          ⟨χ', colorSmallCoreCost * (cCfg.m * cCfg.μ ^ 2 + 1)⟩ colorSmallCoreCost ∧
        (∀ e, e ∉ G.edges → χ' e = χ e) ∧
        DictPreservesTagGe2 ds ds' ∧
        (∀ k : ℕ × ℕ, k.1 % 4 = 1 → ds' k = none)⌝ *
      subColoringDS w cH cCfg G χ' ds' *
      ufan3DS w uH uCfg G ∅ (fun _ => none) ds' *
      Assn.free inPhi cCfg.n *
      Assn.free cntBuf (cCfg.μ * cCfg.μ) *
      Assn.free locBuf (colorSmallLocalScratch cCfg.m)

theorem colorSmallCore_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCount fIdxInit fIterStep fDrain fIdxClear fZeroSmall : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (colorSmallCore fCount fIdxInit fIterStep fDrain fIdxClear fZeroSmall))
    (isPriv : ℕ → Bool)
    (hCount : OMeets (rdictOracle w dp isPriv) w p fCount
      (((u3CountSpec w).withCost fun _ _ => 35).toOSpec DictState))
    (hIdxInit : OMeets (rdictOracle w dp isPriv) w p fIdxInit
      (((idxSetInitSpec).withCost fun _ _ => 12).toOSpec DictState))
    (hIterStep : OMeets (rdictOracle w dp isPriv) w p fIterStep
      ((csIterStepSpec w).withCost fun x _ => 5500 * x.1.m))
    (hDrain : OMeets (rdictOracle w dp isPriv) w p fDrain
      ((csDrainUFansSpec w).withCost fun x _ => 520 * x.2.2.1.card + 80))
    (hIdxClear : OMeets (rdictOracle w dp isPriv) w p fIdxClear
      (((idxSetClearSpec).withCost fun x _ => 55 * x.2.card + 45).toOSpec DictState))
    (hZeroSmall : OMeets (rdictOracle w dp isPriv) w p fZeroSmall
      (((csZeroSmallSpec).withCost fun _ _ => 120).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((colorSmallCoreSpec w).withCost fun x _ => colorSmallCoreCost * (x.1.m * x.1.μ ^ 2 + 1)) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ₀, U₀, idMap₀⟩ with hnEq hmEq hμEq hdh hdk hχ₀ hU₀ hμsq_lt
  sep_apply (show Assn.free locBuf (colorSmallLocalScratch cCfg.m) =
      Assn.list locBuf (List.replicate (colorSmallLocalScratch cCfg.m) 0) from rfl)
  sep_words
  have hloc_bound : locBuf + (3 * cCfg.m + 13) ≤ 2 ^ w := by
    have h1 : List.replicate (colorSmallLocalScratch cCfg.m) 0 ≠ [] →
        locBuf + (List.replicate (colorSmallLocalScratch cCfg.m) 0).length ≤ 2 ^ w := by
      assumption
    have h2 := h1 (by simp [colorSmallLocalScratch])
    simpa [colorSmallLocalScratch] using h2
  sep_apply (show Assn.list locBuf (List.replicate (colorSmallLocalScratch cCfg.m) 0) =
      Assn.free locBuf (colorSmallLocalScratch cCfg.m) from rfl)
  have hG_edges_card : G.edges.card = cCfg.m := by
    have hE : G.edges = Finset.range cCfg.m := by assumption
    rw [hE, Finset.card_range]
  sep_step from (uCfg, G, U₀, idMap₀, ds)
  sep_step
  · -- Branch `0 < U₀.card`
    have hUne : U₀.Nonempty := Finset.card_pos.mp (by omega)
    have hμ2 : 2 ≤ cCfg.μ := hU₀.two_le_colors_of_nonempty hUne
    have hU₀_le_m : 2 * U₀.card ≤ cCfg.m := by
      have h1 := hU₀.toIsSeparable.two_mul_card_le_edges
      rwa [hG_edges_card] at h1
    have hm2 : 2 ≤ cCfg.m := by omega
    have hμsq_ge4 : 4 ≤ cCfg.μ ^ 2 := by nlinarith
    have h9_lt : 9 < 2 ^ w := by omega
    have h2m_lt : 2 * cCfg.m < 2 ^ w := by omega
    have hphiH_lt : locBuf + cCfg.m < 2 ^ w := by omega
    have hrecBuf_lt : locBuf + cCfg.m + (2 * cCfg.m + 2) < 2 ^ w := by omega
    have houtBuf_lt : locBuf + cCfg.m + (2 * cCfg.m + 2) + 9 < 2 ^ w := by omega
    -- Read `m` and `mu` from `subColoringDS` header
    sep_apply subColoringDS_eq w cH cCfg G χ₀ ds
    have hGinv : SubColGraphInv cCfg G uL vL := by assumption
    have hSinv : SubColStateInv cCfg G χ₀ phiL ds := by assumption
    have hWc : SubColWordOk w cCfg := by assumption
    sep_step; dsimp [SubColCfg.header] at hm; subst hm
    sep_step; dsimp [SubColCfg.header] at hmu; subst hmu
    sep_apply subColoringDS_intro hGinv hSinv hWc
    -- Compute `phiH`, `recBuf`, `outBuf`
    sep_step
    sep_step
    sep_step
    -- Split `locBuf` into `idBuf[m]`, `phiH[2m+2]`, `recBuf[9]`, `outBuf[2]`
    sep_apply (show Assn.free locBuf (colorSmallLocalScratch cCfg.m) ≤
        Assn.free locBuf cCfg.m *
        Assn.free (locBuf + cCfg.m) (2 * cCfg.m + 2) *
        Assn.free (locBuf + cCfg.m + (2 * cCfg.m + 2)) 9 *
        Assn.free (locBuf + cCfg.m + (2 * cCfg.m + 2) + 9) 2 * Assn.gc from
      (free_split_colorSmallLocal locBuf cCfg.m) ▸ Assn.le_mul_gc _)
    -- Initialize `phiH` as empty `idxSet`
    sep_step from cCfg.m
    -- Form `phi3DS ... ∅` from `idxSet ... ∅ * Assn.free inPhi cCfg.n`
    sep_apply phi3DS_empty_of_free (w := w) (phiH := locBuf + cCfg.m) (inPhi := inPhi)
      (m := cCfg.m) (n := cCfg.n) (idMap := idMap₀) (by omega)
    -- Unpack `Assn.free recBuf 9` and `Assn.free outBuf 2`
    sep_apply (show Assn.free (locBuf + cCfg.m + (2 * cCfg.m + 2)) 9 =
        Assn.list (locBuf + cCfg.m + (2 * cCfg.m + 2)) (List.replicate 9 0) from rfl)
    sep_apply (show Assn.free (locBuf + cCfg.m + (2 * cCfg.m + 2) + 9) 2 ≤
        (locBuf + cCfg.m + (2 * cCfg.m + 2) + 9 ↦ 0) *
        (locBuf + cCfg.m + (2 * cCfg.m + 2) + 9 + 1 ↦ 0) * Assn.gc from
      (free_two_eq _) ▸ Assn.le_mul_gc _)
    -- `rem := mu * mu`
    sep_step
    have hmu_sq : cCfg.μ * cCfg.μ = cCfg.μ ^ 2 := (sq cCfg.μ).symm
    have h260m : 260 * cCfg.m ≤ 65 * (cCfg.m * cCfg.μ ^ 2) := by wr_nlinarith
    have hcr_entry : (5600 * cCfg.m * cCfg.μ ^ 2 + 260 * cCfg.m + 400) + 200 ≤
        colorSmallCoreCost * (cCfg.m * cCfg.μ ^ 2 + 1) := by
      dsimp only [colorSmallCoreCost]; wr_nlinarith
    -- Main `while 0 < rem` loop
    sep_while
      (fun (s : ℕ × (ℕ → Option ℕ) × Finset (UFan3 ℕ ℕ) × Finset ℕ ×
          (ℕ → Option (UFan3 ℕ ℕ)) × DictState × List ℕ × ℕ × ℕ × ℕ × ℕ) =>
        let (rem, χ, U, C, idMap, dsCur, rL, o0, o1, szv, dv) := s
        ⟨[cH, uH, inPhi, cntBuf, locBuf, szv, cCfg.m, cCfg.μ,
          locBuf + cCfg.m, locBuf + cCfg.m + (2 * cCfg.m + 2),
          locBuf + cCfg.m + (2 * cCfg.m + 2) + 9, dv, rem],
         dsCur,
         ColorSmallLoopInv cCfg G χ₀ U₀ ds rem χ U C dsCur rL,
         ((5600 * cCfg.m * rem + 260 * cCfg.m + 400 : ℕ) : ℤ),
         [subColoringDS w cH cCfg G χ dsCur,
          ufan3DS w uH uCfg G U idMap dsCur,
          Assn.free locBuf cCfg.m,
          Assn.free cntBuf (cCfg.μ * cCfg.μ),
          phi3DS w (locBuf + cCfg.m) inPhi cCfg.m cCfg.n idMap ∅,
          Assn.list (locBuf + cCfg.m + (2 * cCfg.m + 2)) rL,
          locBuf + cCfg.m + (2 * cCfg.m + 2) + 9 ↦ o0,
          locBuf + cCfg.m + (2 * cCfg.m + 2) + 9 + 1 ↦ o1]⟩)
      (fun s => s.1)
      from (cCfg.μ ^ 2, χ₀, U₀, ∅, idMap₀, ds, List.replicate 9 0, 0, 0, U₀.card, 0)
      with ⟨rem, χ, U, Ccur, idMap, dsCur, rL, m0, m1, szv, dv⟩
    · -- Loop body (`0 < rem`)
      have hU_ne : U.Nonempty := hinv.pos_imp_nonempty (by wr_omega)
      have hχ_cur : G.IsPartialColoring cCfg.μ χ := hinv.ext.1
      have hU_sep : IsSeparableUFans G cCfg.μ χ U := hinv.sep
      have hrL_len : rL.length = 9 := hinv.rL_len
      have hrem_split : 5600 * cCfg.m * rem = 5600 * cCfg.m * (rem - 1) + 5600 * cCfg.m := by
        have : rem = (rem - 1) + 1 := by wr_omega
        conv_lhs => rw [this]
        ring
      have hrem_ge : 5600 * cCfg.m * 0 + 5600 * cCfg.m ≤ 5600 * cCfg.m * rem := by
        rw [hrem_split]; wr_omega
      have h5500 : 5500 * cCfg.m + 100 ≤ 5600 * cCfg.m := by wr_omega
      sep_step from (cCfg, uCfg, G, χ, U, idMap, rL, m0, m1)
        with hext1 hC1_sub hU1_sep hU1_sub hU1_add hU1_drop hprog1 hout1 hrL' hpres1
      sep_step from (uCfg, G, U', idMap', ds_1)
      sep_step
      · -- `U'.card = 0` → `rem := 0`
        have hU'_emp : U' = ∅ := Finset.card_eq_zero.mp (by wr_omega)
        have hinv' : ColorSmallLoopInv cCfg G χ₀ U₀ ds 0 χ' U' (Ccur ∪ C) ds_1 rL' :=
          hinv.step hμ2 hext1 hC1_sub hU1_sep hU1_sub hU1_add hU1_drop hprog1
            hout1 hrL' hpres1 (Nat.zero_le _) (fun h => by wr_omega) (Or.inl ⟨rfl, hU'_emp⟩)
        sep_step
        sep_exists (0, χ', U', Ccur ∪ C, idMap', ds_1, rL', o0, o1, U'.card, 0)
      · -- `U'.card ≠ 0` → `rem := rem - 1`
        have hU'_ne : U'.Nonempty := Finset.card_pos.mp (by wr_omega)
        have hinv' : ColorSmallLoopInv cCfg G χ₀ U₀ ds (rem - 1) χ' U' (Ccur ∪ C) ds_1 rL' :=
          hinv.step hμ2 hext1 hC1_sub hU1_sep hU1_sub hU1_add hU1_drop hprog1
            hout1 hrL' hpres1 (by have := hinv.rem_le; wr_omega) (fun _ => hU'_ne) (Or.inr (by wr_omega))
        sep_step
        sep_exists (rem - 1, χ', U', Ccur ∪ C, idMap', ds_1, rL', o0, o1, U'.card, 0)
    · -- Loop exit (`rem = 0`)
      have hrem0 : rem = 0 := by wr_omega
      subst hrem0
      have hcount20 : U₀.card ≤ 20 * Ccur.card := hinv.finish hμ2
      have hU_le_m : 2 * U.card ≤ cCfg.m := by
        have h1 : U.card ≤ U₀.card := Finset.card_le_card hinv.U_sub
        wr_omega
      -- Drain remaining u-fans from `UFan3DS`
      sep_step from (uCfg, G, U, idMap) with hpres_drain hpsi_none
      sep_apply subColoringDS_of_preservesNonPsi hpres_drain
      -- Unpack `phi3DS ... ∅` → `idxSet ... ∅ * Assn.free inPhi cCfg.n`
      sep_apply phi3DS_empty_to_free w (locBuf + cCfg.m) inPhi cCfg.m cCfg.n idMap
      -- Clear empty `idxSet` at `phiH`
      sep_step from (cCfg.m, (∅ : Finset ℕ))
      -- Zero `recBuf[0..8]` and `outBuf[0..1]`
      have hrL_len : rL.length = 9 := hinv.rL_len
      sep_step from (rL, m0, m1)
      -- Recombine `Assn.free locBuf (colorSmallLocalScratch cCfg.m)`
      sep_apply (show
          Assn.free locBuf cCfg.m *
          Assn.free (locBuf + cCfg.m) (2 * cCfg.m + 2) *
          Assn.free (locBuf + cCfg.m + (2 * cCfg.m + 2)) 9 *
          Assn.free (locBuf + cCfg.m + (2 * cCfg.m + 2) + 9) 2 ≤
          Assn.free locBuf (colorSmallLocalScratch cCfg.m) * Assn.gc from
        (free_split_colorSmallLocal locBuf cCfg.m).symm ▸ Assn.le_mul_gc _)
      have hpres_all : DictPreservesTagGe2 ds ds_1 :=
        hinv.pres.trans (fun k hk => (hpres_drain k (by wr_omega)).symm)
      have hout_all : ∀ e, e ∉ G.edges → χ e = χ₀ e := hinv.out_eq
      have hpost : ColorSmallPost G cCfg.μ χ₀ U₀
          ⟨χ, colorSmallCoreCost * (cCfg.m * cCfg.μ ^ 2 + 1)⟩ colorSmallCoreCost :=
        ⟨⟨Ccur, hinv.C_sub, hinv.ext, by wr_omega⟩, by rw [hG_edges_card]⟩
      have hex20 : ∃ S : Finset ℕ, S ⊆ G.uncolored χ₀ ∧ G.ExtendsTo cCfg.μ χ₀ χ S ∧
          U₀.card ≤ 20 * S.card :=
        ⟨Ccur, hinv.C_sub, hinv.ext, hcount20⟩
      have hcr_exit : 520 * U.card + 80 + (55 * (∅ : Finset ℕ).card + 45) + 120 + 20 ≤
          5600 * cCfg.m * 0 + 260 * cCfg.m + 400 := by
        simp only [Finset.card_empty]; wr_omega
      sep_step
    · exact ColorSmallLoopInv.init hχ₀ hU₀ hUne
  · -- Branch `U₀.card = 0` (`O(1)` fast path)
    have hU_emp : U₀ = ∅ := Finset.card_eq_zero.mp (by wr_omega)
    rw [hU_emp]
    sep_words
    have hid_mem : ∀ id f, idMap₀ id = some f → f ∈ (∅ : Finset (UFan3 ℕ ℕ)) := by assumption
    have hpsi : Psi3DictInv idMap₀ ds := by assumption
    obtain ⟨hid_none, hpsi_none⟩ := ufan3_empty_idMap_and_psi' hid_mem hpsi
    rw [hid_none]
    have hext0 : G.ExtendsTo cCfg.μ χ₀ χ₀ ∅ :=
      ⟨hχ₀, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => h⟩
    have hex20 : ∃ S : Finset ℕ, S ⊆ G.uncolored χ₀ ∧ G.ExtendsTo cCfg.μ χ₀ χ₀ S ∧
        (∅ : Finset (UFan3 ℕ ℕ)).card ≤ 20 * S.card :=
      ⟨∅, Finset.empty_subset _, hext0, by simp⟩
    have hpost : ColorSmallPost G cCfg.μ χ₀ ∅
        ⟨χ₀, colorSmallCoreCost * (cCfg.m * cCfg.μ ^ 2 + 1)⟩ colorSmallCoreCost :=
      ⟨⟨∅, Finset.empty_subset _, hext0, by simp⟩, by rw [hG_edges_card]⟩
    have hpres0 : DictPreservesTagGe2 ds ds := DictPreservesTagGe2.refl ds
    have hcr_empty : 35 + 20 ≤ colorSmallCoreCost * (cCfg.m * cCfg.μ ^ 2 + 1) := by
      dsimp only [colorSmallCoreCost]; wr_omega
    sep_step

/-! ### `colorSmallProg`: single-scratch wrapper -/

/-- Top-level `Color-Small` procedure taking a single contiguous zeroed scratch block of size
`colorSmallScratchSize n m μ = n + μ² + 3m + 13`. -/
wram_def colorSmallProg (fCore : ℕ) (cH, uH, scratch) {
  n := mem[cH]
  m := mem[cH + 1]
  mu := mem[cH + 2]
  cntBuf := scratch + n
  locBuf := cntBuf + mu * mu
  d := fCore(cH, uH, scratch, cntBuf, locBuf)
  return 0
}

/-- Specification of `colorSmallProg`: takes `subColoringDS`, `ufan3DS`, and a single contiguous
zeroed scratch block `Assn.free scratch (colorSmallScratchSize cCfg.n cCfg.m cCfg.μ)`. Returns
`ColorSmallPost` (and `|U| ≤ 20 * |S|`), empties `UFan3DS` and all tag-`1` dictionary keys,
preserves tag-`≥ 2` dictionary keys and colors outside `G.edges`, and restores the scratch block
to `Assn.free` in `colorSmallProgCost * (cCfg.m * cCfg.μ ^ 2 + 1)` oracle steps. -/
def colorSmallProgSpec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (scratch : ℕ),
      ⌜args = [cH, uH, scratch] ∧
        uCfg.n = cCfg.n ∧ uCfg.m = cCfg.m ∧ uCfg.μ = cCfg.μ ∧
        uCfg.dictH = cCfg.dictH ∧ uCfg.dictK = cCfg.dictK ∧
        G.IsPartialColoring cCfg.μ χ ∧
        IsSeparableUFans G cCfg.μ χ U⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.free scratch (colorSmallScratchSize cCfg.n cCfg.m cCfg.μ)
  post := fun (cCfg, uCfg, G, χ, U, _) args ds v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (scratch : ℕ) (χ' : ℕ → Option ℕ),
      ⌜args = [cH, uH, scratch] ∧ v = 0 ∧
        (∃ S : Finset ℕ, S ⊆ G.uncolored χ ∧ G.ExtendsTo cCfg.μ χ χ' S ∧
          U.card ≤ 20 * S.card) ∧
        ColorSmallPost G cCfg.μ χ U
          ⟨χ', colorSmallProgCost * (cCfg.m * cCfg.μ ^ 2 + 1)⟩ colorSmallProgCost ∧
        (∀ e, e ∉ G.edges → χ' e = χ e) ∧
        DictPreservesTagGe2 ds ds' ∧
        (∀ k : ℕ × ℕ, k.1 % 4 = 1 → ds' k = none)⌝ *
      subColoringDS w cH cCfg G χ' ds' *
      ufan3DS w uH uCfg G ∅ (fun _ => none) ds' *
      Assn.free scratch (colorSmallScratchSize cCfg.n cCfg.m cCfg.μ)

theorem colorSmallProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCore : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (colorSmallProg fCore))
    (isPriv : ℕ → Bool)
    (hCore : OMeets (rdictOracle w dp isPriv) w p fCore
      ((colorSmallCoreSpec w).withCost fun x _ => colorSmallCoreCost * (x.1.m * x.1.μ ^ 2 + 1))) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((colorSmallProgSpec w).withCost fun x _ => colorSmallProgCost * (x.1.m * x.1.μ ^ 2 + 1)) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ₀, U₀, idMap₀⟩ with hnEq hmEq hμEq hdh hdk hχ₀ hU₀
  sep_apply (show Assn.free scratch (colorSmallScratchSize cCfg.n cCfg.m cCfg.μ) =
      Assn.list scratch (List.replicate (colorSmallScratchSize cCfg.n cCfg.m cCfg.μ) 0) from rfl)
  sep_words
  have hscr_bound : scratch + (cCfg.n + cCfg.μ * cCfg.μ + (3 * cCfg.m + 13)) ≤ 2 ^ w := by
    have h1 : List.replicate (colorSmallScratchSize cCfg.n cCfg.m cCfg.μ) 0 ≠ [] →
        scratch + (List.replicate (colorSmallScratchSize cCfg.n cCfg.m cCfg.μ) 0).length ≤ 2 ^ w := by
      assumption
    have h2 := h1 (by simp [colorSmallScratchSize, colorSmallLocalScratch])
    simpa [colorSmallScratchSize, colorSmallLocalScratch] using h2
  sep_apply (show Assn.list scratch (List.replicate (colorSmallScratchSize cCfg.n cCfg.m cCfg.μ) 0) =
      Assn.free scratch (colorSmallScratchSize cCfg.n cCfg.m cCfg.μ) from rfl)
  have hμsq_lt : cCfg.μ * cCfg.μ < 2 ^ w := by omega
  have hcnt_lt : scratch + cCfg.n < 2 ^ w := by omega
  have hloc_lt : scratch + cCfg.n + cCfg.μ * cCfg.μ < 2 ^ w := by omega
  have hG_edges_card : G.edges.card = cCfg.m := by
    have hE : G.edges = Finset.range cCfg.m := by assumption
    rw [hE, Finset.card_range]
  sep_apply subColoringDS_eq w cH cCfg G χ₀ ds
  have hGinv : SubColGraphInv cCfg G uL vL := by assumption
  have hSinv : SubColStateInv cCfg G χ₀ phiL ds := by assumption
  have hWc : SubColWordOk w cCfg := by assumption
  sep_step; dsimp [SubColCfg.header] at hn; subst hn
  sep_step; dsimp [SubColCfg.header] at hm; subst hm
  sep_step; dsimp [SubColCfg.header] at hmu; subst hmu
  sep_apply subColoringDS_intro hGinv hSinv hWc
  sep_step
  sep_step
  sep_apply (show Assn.free scratch (colorSmallScratchSize cCfg.n cCfg.m cCfg.μ) ≤
      Assn.free scratch cCfg.n *
      Assn.free (scratch + cCfg.n) (cCfg.μ * cCfg.μ) *
      Assn.free (scratch + cCfg.n + cCfg.μ * cCfg.μ) (colorSmallLocalScratch cCfg.m) * Assn.gc from
    (free_split_colorSmallScratch scratch cCfg.n cCfg.m cCfg.μ) ▸ Assn.le_mul_gc _)
  sep_step from (cCfg, uCfg, G, χ₀, U₀, idMap₀) with hex20 _ hout hpres hpsi_none
  sep_apply (show
      Assn.free scratch cCfg.n *
      Assn.free (scratch + cCfg.n) (cCfg.μ * cCfg.μ) *
      Assn.free (scratch + cCfg.n + cCfg.μ * cCfg.μ) (colorSmallLocalScratch cCfg.m) ≤
      Assn.free scratch (colorSmallScratchSize cCfg.n cCfg.m cCfg.μ) * Assn.gc from
    (free_split_colorSmallScratch scratch cCfg.n cCfg.m cCfg.μ).symm ▸ Assn.le_mul_gc _)
  have hpost : ColorSmallPost G cCfg.μ χ₀ U₀
      ⟨χ', colorSmallProgCost * (cCfg.m * cCfg.μ ^ 2 + 1)⟩ colorSmallProgCost := by
    obtain ⟨S, hS_sub, hS_ext, hS20⟩ := hex20
    exact ⟨⟨S, hS_sub, hS_ext, by omega⟩, by rw [hG_edges_card]⟩
  have hcr : colorSmallCoreCost * (cCfg.m * cCfg.μ ^ 2 + 1) + 60 ≤
      colorSmallProgCost * (cCfg.m * cCfg.μ ^ 2 + 1) := by
    dsimp only [colorSmallCoreCost, colorSmallProgCost]; nlinarith
  sep_step

end VizingDet.Prog
