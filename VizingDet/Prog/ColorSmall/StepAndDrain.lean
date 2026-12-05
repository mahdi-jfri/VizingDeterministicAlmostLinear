module

public import VizingDet.Prog.ColorSmall.MostCommonType
public import VizingDet.Prog.ColorSmall.GreedyPhi
public import VizingDet.Prog.ColorSmall.Activate3Loop

/-!
# Single iteration (`csIterStep`), collection drain (`csDrainUFans`), and small-buffer zeroing (Item 4a)

Composes Items 1 to 3 into a single iteration of `Color-Small` and verifies it directly against
the model's `colorSmallStep_spec` (`VizingDet/ColorSmall/Model.lean`), together with the two
teardown helpers used after the main loop:

* `csIterStep (fCopyIds fMostCommon fBuildPhi fActUFans) (cH, uH, idBuf, cntBuf, phiH, inPhi,
  recBuf, outBuf)` (`OMeets`, cost `5500 * cCfg.m`): executes one iteration of `Color-Small`
  (`u3CopyActiveIds` → `csMostCommonType` → `csBuildGreedyPhi` → `activate3UFans`), reconstructs
  `(pickType, pickFan)` via `ActivateTrace.to_pickFan` and `greedyFold_eq_greedyVertexDisjoint`,
  and invokes `colorSmallStep_spec` to obtain all single-iteration guarantees.
* `csDrainUFans (fCount fGetId fDelById) (uH)` (`OMeets`, cost `520 * U.card + 80`): empties any
  remaining u-fans from `UFan3DS`, leaving `U' = ∅`, `idMap' = fun _ => none`, and every tag-`1`
  (`ψ`) dictionary key cleared (`∀ k, k.1 % 4 = 1 → ds' k = none`).
* `csZeroSmall (recBuf, outBuf)` (`MeetsPriv`, cost `120`): zeroes `recBuf[0..8]` and
  `outBuf[0..1]` back to `Assn.free recBuf 9 * Assn.free outBuf 2`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 Vizing.EdgeGraph Vizing.Sec8Prog VizingDet.Sec8

namespace VizingDet.Prog

/-! ### `csIterStep`: one full iteration of `Color-Small` via `colorSmallStep_spec` -/

/-- One full iteration of `Color-Small` on a nonempty separable collection `U`:
1. Copy active slot IDs into `idBuf` (`u3CopyActiveIds`).
2. Find a most common type `(a, b)` in `O(|U|)` using `cntBuf` (`csMostCommonType`).
3. Build a greedy maximal vertex-disjoint subset `Φ₀` into `phi3DS` and zero `idBuf`
   (`csBuildGreedyPhi`).
4. Activate `Φ₀` with merge-blocking (`activate3UFans`). -/
wram_def csIterStep (fCopyIds fMostCommon fBuildPhi fActUFans : ℕ)
    (cH, uH, idBuf, cntBuf, phiH, inPhi, recBuf, outBuf) {
  sz := fCopyIds(uH, idBuf)
  mu := mem[cH + 2]
  d := fMostCommon(uH, idBuf, sz, cntBuf, mu, recBuf, outBuf)
  a := mem[outBuf]
  b := mem[outBuf + 1]
  d := fBuildPhi(uH, idBuf, sz, a, b, phiH, inPhi, recBuf)
  d := fActUFans(cH, uH, phiH, inPhi, recBuf, outBuf)
  return 0
}

/-- Specification of `csIterStep`: transitions `(χ, U)` to `(χ', U')` matching `colorSmallStep`
for deterministic pickers `(pickType, pickFan)`, with all consequences of `colorSmallStep_spec`
and all scratch buffers (`idBuf`, `cntBuf`, `phi3DS ... ∅`) restored, in `5500 * cCfg.m` steps. -/
def csIterStepSpec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) × List ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, rL, m0, m1) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (idBuf : ℕ) (cntBuf : ℕ) (phiH : ℕ) (inPhi : ℕ)
      (recBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, idBuf, cntBuf, phiH, inPhi, recBuf, outBuf] ∧
        uCfg.n = cCfg.n ∧ uCfg.m = cCfg.m ∧ uCfg.μ = cCfg.μ ∧
        uCfg.dictH = cCfg.dictH ∧ uCfg.dictK = cCfg.dictK ∧
        G.IsPartialColoring cCfg.μ χ ∧
        IsSeparableUFans G cCfg.μ χ U ∧
        U.Nonempty ∧
        rL.length = 9 ∧ cCfg.μ * cCfg.μ ≤ 2 ^ w ∧ 9 < 2 ^ w⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.free idBuf cCfg.m *
      Assn.free cntBuf (cCfg.μ * cCfg.μ) *
      phi3DS w phiH inPhi cCfg.m cCfg.n idMap ∅ *
      Assn.list recBuf rL *
      (outBuf ↦ m0) * (outBuf + 1 ↦ m1)
  post := fun (cCfg, uCfg, G, χ, U, _, _, _, _) args ds v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (idBuf : ℕ) (cntBuf : ℕ) (phiH : ℕ) (inPhi : ℕ)
      (recBuf : ℕ) (outBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UFan3 ℕ ℕ)) (C : Finset ℕ)
      (idMap' : ℕ → Option (UFan3 ℕ ℕ)) (rL' : List ℕ) (o0 : ℕ) (o1 : ℕ),
      ⌜args = [cH, uH, idBuf, cntBuf, phiH, inPhi, recBuf, outBuf] ∧ v = 0 ∧
        G.ExtendsTo cCfg.μ χ χ' C ∧
        C ⊆ G.uncolored χ ∧
        IsSeparableUFans G cCfg.μ χ' U' ∧
        U' ⊆ U ∧
        U'.card + C.card ≤ U.card ∧
        U.card ≤ U'.card + 2 * C.card ∧
        U.card ≤ 6 * cCfg.μ ^ 2 * C.card ∧
        (∀ e, e ∉ G.edges → χ' e = χ e) ∧
        rL'.length = 9 ∧ DictPreservesTagGe2 ds ds'⌝ *
      subColoringDS w cH cCfg G χ' ds' *
      ufan3DS w uH uCfg G U' idMap' ds' *
      Assn.free idBuf cCfg.m *
      Assn.free cntBuf (cCfg.μ * cCfg.μ) *
      phi3DS w phiH inPhi cCfg.m cCfg.n idMap' ∅ *
      Assn.list recBuf rL' *
      (outBuf ↦ o0) * (outBuf + 1 ↦ o1)

theorem csIterStep_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyIds fMostCommon fBuildPhi fActUFans : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (csIterStep fCopyIds fMostCommon fBuildPhi fActUFans))
    (isPriv : ℕ → Bool)
    (hCopyIds : OMeets (rdictOracle w dp isPriv) w p fCopyIds
      (((u3CopyActiveIdsSpec w).withCost fun x _ => 30 * x.2.2.1.card + 55).toOSpec DictState))
    (hMostCommon : OMeets (rdictOracle w dp isPriv) w p fMostCommon
      (((csMostCommonTypeSpec w).withCost fun x _ => 490 * x.2.2.2.2.2.1.length + 140).toOSpec DictState))
    (hBuildPhi : OMeets (rdictOracle w dp isPriv) w p fBuildPhi
      (((csBuildGreedyPhiSpec w).withCost fun x _ => 440 * x.2.2.2.2.2.1.length + 50).toOSpec DictState))
    (hActUFans : OMeets (rdictOracle w dp isPriv) w p fActUFans
      ((activate3UFansSpec w).withCost fun x _ =>
        let (_, _, G, st₀, _, α, β, _, _, _) := x
        500 * (2 * (G.colorCount st₀.coloring α + G.colorCount st₀.coloring β) +
          15 * st₀.primed.card) + 120)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((csIterStepSpec w).withCost fun x _ => 5500 * x.1.m) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, rL, m0, m1⟩ with
    hnEq hmEq hμEq hDEq hKEq hχ hU hUne hrL hμsq hw9
  sep_words
  have hE : G.edges = Finset.range cCfg.m := by assumption
  have hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cCfg.n := by assumption
  have hWu : UFan3WordOk w uCfg := by assumption
  have h2U_le_m : 2 * U.card ≤ cCfg.m := by
    have h := hU.toIsSeparable.two_mul_card_le_edges
    rwa [hE, Finset.card_range] at h
  have hU_pos : 1 ≤ U.card := Finset.card_pos.mpr hUne
  have hm_ge2 : 2 ≤ cCfg.m := by omega
  have hU_le_m : U.card ≤ cCfg.m := by omega
  -- Split `idBuf` into prefix of length `U.card` and unused tail
  have hidBuf_split : Assn.free idBuf cCfg.m =
      Assn.list idBuf (List.replicate U.card 0) * Assn.free (idBuf + U.card) (cCfg.m - U.card) := by
    conv_lhs => rw [show cCfg.m = U.card + (cCfg.m - U.card) by omega, Assn.free_add]
  sep_apply (show Assn.free idBuf cCfg.m ≤
      Assn.list idBuf (List.replicate U.card 0) * Assn.free (idBuf + U.card) (cCfg.m - U.card) * Assn.gc from
    hidBuf_split ▸ Assn.le_mul_gc _)
  -- Step 1: copy active slot IDs into `idBuf[0 .. U.card - 1]`
  sep_step from (uCfg, G, U, idMap, ds, List.replicate U.card 0) with hnd hfin
  have hl_len : l.length = U.card := by
    rw [← List.toFinset_card_of_nodup hnd, hfin]
    have hcid : (ufan3IdSet uCfg.m idMap).card = U.card := by assumption
    exact hcid
  -- Read `mu := mem[cH + 2]` from `subColoringDS` header
  sep_apply subColoringDS_eq w cH cCfg G χ ds
  have hGinv : SubColGraphInv cCfg G uL vL := by assumption
  have hSinv : SubColStateInv cCfg G χ phiL ds := by assumption
  have hWc : SubColWordOk w cCfg := by assumption
  sep_step; dsimp [SubColCfg.header] at hmu; subst hmu
  sep_apply subColoringDS_intro hGinv hSinv hWc
  -- Step 2: find a most common type `(bestA, bestB)`
  have hvalid6 : ∀ f ∈ U, f.colorCenter ≠ f.colorLeaf₁ ∧ f.colorLeaf₁ = f.colorLeaf₂ ∧
      1 ≤ f.colorCenter ∧ f.colorCenter ≤ uCfg.μ ∧
      1 ≤ f.colorLeaf₁ ∧ f.colorLeaf₁ ≤ uCfg.μ := by
    intro f hfU
    have hf := hU.mem_ufan f hfU
    have h1 := (EdgeGraph.mem_miss.mp hf.colorCenter_miss).1
    have h2 := (EdgeGraph.mem_miss.mp hf.colorLeaf₁_miss).1
    exact ⟨hf.colorCenter_ne_leaf₁, hf.colorLeaf₁_eq_leaf₂, h1.1, hμEq ▸ h1.2, h2.1, hμEq ▸ h2.2⟩
  have hμsq_u : uCfg.μ * uCfg.μ ≤ 2 ^ w := hμEq ▸ hμsq
  rw [← hμEq]
  sep_step from (uCfg, G, U, idMap, ds, l, rL, m0, m1) with
    _ hrL1 hbc_pos hA1 hA2 hB1 hB2 hAB hmc
  -- Load `a := bestA`, `b := bestB`
  sep_step
  sep_step
  -- Step 3: build greedy maximal vertex-disjoint subset `Φ₀` and zero `idBuf[0 .. U.card - 1]`
  have hvalid2 : ∀ f ∈ U, f.colorCenter ≠ f.colorLeaf₁ ∧ f.colorLeaf₁ = f.colorLeaf₂ :=
    fun f hf => let h := hvalid6 f hf; ⟨h.1, h.2.1⟩
  have hends_u : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < uCfg.n := hnEq ▸ hends
  have hA_lt_w : bestA < 2 ^ w := by have := hWu.μ_lt; omega
  have hB_lt_w : bestB < 2 ^ w := by have := hWu.μ_lt; omega
  rw [← hmEq, ← hnEq]
  sep_step from (uCfg, G, U, idMap, ds, l, rL', bestA, bestB) with _ hrL2 hΦ₀_pd hΦ₀_agree
  -- Recombine `Assn.free idBuf l.length * Assn.free (idBuf + U.card) (cCfg.m - U.card)` → `Assn.free idBuf cCfg.m`
  have hidBuf_join : Assn.free idBuf l.length * Assn.free (idBuf + U.card) (cCfg.m - U.card) =
      Assn.free idBuf cCfg.m := by
    rw [hl_len]
    conv_rhs => rw [show cCfg.m = U.card + (cCfg.m - U.card) by omega, Assn.free_add]
    rfl
  sep_apply (show Assn.free idBuf l.length * Assn.free (idBuf + U.card) (cCfg.m - U.card) ≤
      Assn.free idBuf cCfg.m * Assn.gc from hidBuf_join ▸ Assn.le_mul_gc _)
  -- Step 4: activate `Φ₀` with merge-blocking (`activate3UFans`)
  set Φ₀ := greedyPrefix idMap bestA bestB l l.length
  have hU_v_sep : G.IsSeparableUFans cCfg.μ χ (toVizingUFans U) := hU.toVizingUFans_isSeparableUFans
  have hU_eq_of : U = ofVizingUFans (toVizingUFans U) := hU.ofVizingUFans_toVizingUFans.symm
  have hmAB_le : G.colorCount χ bestA + G.colorCount χ bestB ≤ cCfg.m := by
    have h := colorCount_add_le_edges G χ hAB
    rwa [hE, Finset.card_range] at h
  have hΦ₀_le_U : Φ₀.card ≤ U.card := by
    have h1 := Finset.card_le_card hΦ₀_pd.1
    rwa [hU.card_toVizingUFans] at h1
  rw [hmEq, hnEq, hμEq]
  sep_apply (show ufan3DS w uH uCfg G U idMap ds =
      ufan3DS w uH uCfg G (ofVizingUFans (toVizingUFans U)) idMap ds by rw [← hU_eq_of])
  sep_step from (cCfg, uCfg, G, ⟨χ, toVizingUFans U, Φ₀⟩, idMap, bestA, bestB, rL'_1, bestA, bestB)
    with htrace hrL3 hpres
  -- Reconstruct `(pickType, pickFan)` and apply `colorSmallStep_spec`
  classical
  let pickType : (U₀ : Finset (UFan3 ℕ ℕ)) → U₀.Nonempty → ℕ × ℕ :=
    fun U₀ hne₀ => if U₀ = U then (bestA, bestB) else defaultPickType U₀ hne₀
  have hpickType : IsMostCommonTypePicker ℕ ℕ pickType := by
    intro U₀ hne₀ hv₀
    dsimp only [pickType]
    split_ifs with hEq
    · subst hEq; exact hmc
    · exact defaultPickType_isMostCommonTypePicker U₀ hne₀ hv₀
  let basePick := listFirstPick (primedListOfIds idMap bestA bestB l)
  have hbase : ∀ S hS, basePick S hS ∈ S := listFirstPick_mem _
  obtain ⟨pickFan, hpickFan, hpf_agree, hpf_act⟩ := htrace.to_pickFan rfl basePick hbase
  have hΦ₀_eq_greedy :
      greedyVertexDisjoint pickFan hpickFan (toVizingUFans (ufansOfType U {bestA, bestB})) = Φ₀ :=
    hΦ₀_agree pickFan hpickFan hpf_agree
  have hstep_eq : colorSmallStep G cCfg.μ pickType pickFan hpickFan χ U hUne =
      (χ', ofVizingUFans U', C,
        4 * U.card + 1 + 9 * (ufansOfType U {bestA, bestB}).card + actSteps) := by
    unfold colorSmallStep
    have hpt_self : pickType U hUne = (bestA, bestB) := by simp [pickType]
    simp only [hpt_self, hΦ₀_eq_greedy, hpf_act]
  have hΦ₀_le_l : Φ₀.card ≤ l.length := by omega
  have h2l : 2 * l.length ≤ cCfg.m := by omega
  have hspec := colorSmallStep_spec hpickType pickFan hpickFan hχ hU hUne
  rw [hstep_eq] at hspec
  dsimp only at hspec
  obtain ⟨hext, hC_sub, hU'_sep, hU'_sub, hU'_add, hU'_drop, hprog, _, hout⟩ := hspec
  sep_step
  sep_exists cH, uH, idBuf, cntBuf, phiH, inPhi, recBuf, outBuf, χ', ofVizingUFans U', C, idMap', rL'_2, o0, o1

/-! ### `csDrainUFans`: empty any remaining u-fans from `UFan3DS` -/

/-- Empty all remaining live u-fans from `UFan3DS` in `O(|U| + 1)` oracle time, leaving
`U' = ∅`, `idMap' = fun _ => none`, and all tag-`1` (`ψ`) dictionary keys cleared. -/
wram_def csDrainUFans (fCount fGetId fDelById : ℕ) (uH) {
  sz := fCount(uH)
  while 0 < sz {
    id := fGetId(uH, 0)
    d := fDelById(uH, id)
    sz := fCount(uH)
  }
  return 0
}

def csDrainUFansSpec (w : ℕ) :
    OSpec DictState (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ))) where
  pre := fun (uCfg, G, U, idMap) args ds =>
    ⨆ (uH : ℕ), ⌜args = [uH]⌝ * ufan3DS w uH uCfg G U idMap ds
  post := fun (uCfg, G, _, _) args ds v ds' =>
    ⨆ (uH : ℕ),
      ⌜args = [uH] ∧ v = 0 ∧
        DictPreservesNonPsi ds ds' ∧ (∀ k : ℕ × ℕ, k.1 % 4 = 1 → ds' k = none)⌝ *
      ufan3DS w uH uCfg G ∅ (fun _ => none) ds'

private theorem ufan3_empty_idMap_and_psi {idMap : ℕ → Option (UFan3 ℕ ℕ)}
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

theorem csDrainUFans_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCount fGetId fDelById : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (csDrainUFans fCount fGetId fDelById))
    (isPriv : ℕ → Bool)
    (hCount : OMeets (rdictOracle w dp isPriv) w p fCount
      (((u3CountSpec w).withCost fun _ _ => 35).toOSpec DictState))
    (hGetId : OMeets (rdictOracle w dp isPriv) w p fGetId
      (((u3GetActiveIdSpec w).withCost fun _ _ => 40).toOSpec DictState))
    (hDelById : OMeets (rdictOracle w dp isPriv) w p fDelById
      ((u3DeleteByIdSpec w).withCost fun _ _ => 420)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((csDrainUFansSpec w).withCost fun x _ => 520 * x.2.2.1.card + 80) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨uCfg, G, U₀, idMap₀⟩
  sep_words
  sep_step from (uCfg, G, U₀, idMap₀, ds)
  sep_while
    (fun (s : Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) × DictState × ℕ × ℕ) =>
      let (U_cur, idMap, dsCur, idv, dv) := s
      ⟨[uH, U_cur.card, idv, dv], dsCur,
       DictPreservesNonPsi ds dsCur,
       520 * U_cur.card + 25,
       [ufan3DS w uH uCfg G U_cur idMap dsCur]⟩)
    (fun s => s.1.card)
    from (U₀, idMap₀, ds, 0, 0)
    with ⟨U_cur, idMap, dsCur, idv, dv⟩
  · -- Loop body (`0 < U_cur.card`)
    sep_step from (uCfg, G, U_cur, idMap, dsCur) with hid_lt hf_ex
    obtain ⟨f0, hslot0, hf0U⟩ := hf_ex
    sep_step from (uCfg, G, U_cur, idMap, f0) with hpres1
    have hcard_er : (U_cur.erase f0).card + 1 = U_cur.card := by
      rw [Finset.card_erase_of_mem hf0U]; omega
    sep_step from (uCfg, G, U_cur.erase f0, Function.update idMap id none, ds_1)
    exact hinv.trans hpres1
  · -- Loop exit (`U_cur.card = 0`, so `U_cur = ∅`)
    have hU_emp : U_cur = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hU_emp]
    sep_words
    have hid_mem : ∀ id f, idMap id = some f → f ∈ (∅ : Finset (UFan3 ℕ ℕ)) := by assumption
    have hpsi : Psi3DictInv idMap dsCur := by assumption
    obtain ⟨hid_none, hpsi_none⟩ := ufan3_empty_idMap_and_psi hid_mem hpsi
    rw [hid_none]
    sep_run

/-! ### `csZeroSmall`: zero `recBuf[0..8]` and `outBuf[0..1]` back to `Assn.free` -/

/-- Zero `recBuf[0..8]` and `outBuf[0..1]` in `O(1)` time (`MeetsPriv`, cost `120`). -/
wram_def csZeroSmall (recBuf, outBuf) {
  mem[recBuf] := 0
  mem[recBuf + 1] := 0
  mem[recBuf + 2] := 0
  mem[recBuf + 3] := 0
  mem[recBuf + 4] := 0
  mem[recBuf + 5] := 0
  mem[recBuf + 6] := 0
  mem[recBuf + 7] := 0
  mem[recBuf + 8] := 0
  mem[outBuf] := 0
  mem[outBuf + 1] := 0
  return 0
}

def csZeroSmallSpec : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (rL, o0, o1) args =>
    ⨆ (recBuf : ℕ) (outBuf : ℕ),
      ⌜args = [recBuf, outBuf] ∧ rL.length = 9⌝ *
      Assn.list recBuf rL * (outBuf ↦ o0) * (outBuf + 1 ↦ o1)
  post := fun _ args v =>
    ⨆ (recBuf : ℕ) (outBuf : ℕ),
      ⌜args = [recBuf, outBuf] ∧ v = 0⌝ *
      Assn.free recBuf 9 * Assn.free outBuf 2

theorem csZeroSmall_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 8 < 2 ^ w)
    (hp : p.procs[f]? = some csZeroSmall) :
    MeetsPriv w p f (csZeroSmallSpec.withCost fun _ _ => 120) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨rL, o0, o1⟩ with hrL
  sep_words
  rcases rL with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | ⟨r7, _ | ⟨r8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hrL)
  simp only [Assn.list, mul_assoc]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step
  have hfree9 : (recBuf ↦ 0) * ((recBuf + 1 ↦ 0) * ((recBuf + 1 + 1 ↦ 0) *
      ((recBuf + 1 + 1 + 1 ↦ 0) * ((recBuf + 1 + 1 + 1 + 1 ↦ 0) *
      ((recBuf + 1 + 1 + 1 + 1 + 1 ↦ 0) * ((recBuf + 1 + 1 + 1 + 1 + 1 + 1 ↦ 0) *
      ((recBuf + 1 + 1 + 1 + 1 + 1 + 1 + 1 ↦ 0) * (recBuf + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ↦ 0)))))))) =
      Assn.free recBuf 9 := by
    simp [Assn.free, Assn.list]
  have hfree2 : (outBuf ↦ 0) * (outBuf + 1 ↦ 0) = Assn.free outBuf 2 := by
    simp [Assn.free, Assn.list]
  sep_apply (show (recBuf ↦ 0) * ((recBuf + 1 ↦ 0) * ((recBuf + 1 + 1 ↦ 0) *
      ((recBuf + 1 + 1 + 1 ↦ 0) * ((recBuf + 1 + 1 + 1 + 1 ↦ 0) *
      ((recBuf + 1 + 1 + 1 + 1 + 1 ↦ 0) * ((recBuf + 1 + 1 + 1 + 1 + 1 + 1 ↦ 0) *
      ((recBuf + 1 + 1 + 1 + 1 + 1 + 1 + 1 ↦ 0) * (recBuf + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 ↦ 0)))))))) ≤
      Assn.free recBuf 9 * Assn.gc from hfree9 ▸ Assn.le_mul_gc _)
  sep_apply (show (outBuf ↦ 0) * (outBuf + 1 ↦ 0) ≤ Assn.free outBuf 2 * Assn.gc from
    hfree2 ▸ Assn.le_mul_gc _)
  sep_run

end VizingDet.Prog
