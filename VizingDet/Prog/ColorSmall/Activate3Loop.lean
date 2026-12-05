module

public import VizingDet.Prog.ColorSmall.Activate3Step
import Mathlib.Tactic.Linarith

/-!
# Merge-blocking activation loop on `SubColoringDS * UFan3DS * phi3DS` (Item 3b)

Implements and verifies `activate3UFans`, the merge-blocking activation loop on Section 8 data
structures (`SubColoringDS`, `UFan3DS`, `phi3DS`), matching `Vizing.EdgeGraph.activateUFansK`
verbatim via `ActivateTrace`:

* `ActivateTrace`: finite step-by-step trace of `activateUFansStepK` transitions strictly
  shrinking `primed`.
* `ActivateTrace.snoc` and `ActivateTrace.to_pickFan`: turns any completed `ActivateTrace`
  (`st'.primed = ∅`) and fallback picker `basePick` (for sets not contained in `st₀.primed`) into
  a deterministic picker `pickFan` whose `activateUFansK` run equals `(st', C, steps)` verbatim
  while agreeing with `basePick` outside subsets of `st₀.primed`.
* `activate3UFans (fPhiSize fPhiFirst fActStep) (cH, uH, phiH, inPhi, recBuf, outBuf)`:
  repeatedly picks `id := fPhiFirst(phiH)` and runs `activate3Step` until `Φ = ∅`, producing a
  completed `ActivateTrace` in `≤ 500 * (2 * (m_α + m_β) + 15 * |Φ₀|) + 120` oracle steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 Vizing.EdgeGraph Vizing.Sec8Prog VizingDet.Sec8

namespace VizingDet.Prog

/-! ### `ActivateTrace` and exact `pickFan` reconstruction -/

/-- A finite trace of merge-blocking activation steps `activateUFansStepK` from `st₀` to `st'`,
accumulating newly colored edges `C` and model steps `steps`, with strictly shrinking `primed`. -/
inductive ActivateTrace (G : EdgeGraph ℕ ℕ) (μ : ℕ) :
    PrimeState ℕ ℕ → PrimeState ℕ ℕ → Finset ℕ → ℕ → Prop
  | refl (st : PrimeState ℕ ℕ) : ActivateTrace G μ st st ∅ 0
  | cons {st st' : PrimeState ℕ ℕ} {C : Finset ℕ} {steps : ℕ}
      {f : Vizing.UFan ℕ ℕ} (hf : f ∈ st.primed)
      (hsub : (G.activateUFansStepK μ st f).1.primed ⊂ st.primed)
      (h : ActivateTrace G μ (G.activateUFansStepK μ st f).1 st' C steps) :
      ActivateTrace G μ st st' (insert (G.activateUFansStepK μ st f).2.1 C)
        ((G.activateUFansStepK μ st f).2.2 + steps)

theorem ActivateTrace.snoc {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {st₀ st : PrimeState ℕ ℕ} {C : Finset ℕ} {steps : ℕ}
    (h : ActivateTrace G μ st₀ st C steps)
    {f : Vizing.UFan ℕ ℕ} (hf : f ∈ st.primed)
    (hsub : (G.activateUFansStepK μ st f).1.primed ⊂ st.primed) :
    ActivateTrace G μ st₀ (G.activateUFansStepK μ st f).1
      (insert (G.activateUFansStepK μ st f).2.1 C)
      (steps + (G.activateUFansStepK μ st f).2.2) := by
  induction h with
  | refl _ =>
    simpa [Nat.zero_add] using ActivateTrace.cons hf hsub (ActivateTrace.refl _)
  | @cons s₁ s₂ C' st' g hg hgsub _ ih =>
    have h1 := ActivateTrace.cons hg hgsub (ih hf hsub)
    have hC : insert (G.activateUFansStepK μ s₁ g).2.1
        (insert (G.activateUFansStepK μ s₂ f).2.1 C') =
        insert (G.activateUFansStepK μ s₂ f).2.1
          (insert (G.activateUFansStepK μ s₁ g).2.1 C') :=
      Finset.insert_comm _ _ _
    have hS : (G.activateUFansStepK μ s₁ g).2.2 +
        (st' + (G.activateUFansStepK μ s₂ f).2.2) =
        ((G.activateUFansStepK μ s₁ g).2.2 + st') + (G.activateUFansStepK μ s₂ f).2.2 := by
      omega
    rwa [hC, hS] at h1

/-- Congruence of `activateUFansK`: the result depends on `pickFan` only on nonempty subsets of
`st.primed`. -/
theorem activateUFansK_congr {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    (pick₁ pick₂ : (S : Finset (Vizing.UFan ℕ ℕ)) → S.Nonempty → Vizing.UFan ℕ ℕ)
    (h₁ : ∀ S hS, pick₁ S hS ∈ S) (h₂ : ∀ S hS, pick₂ S hS ∈ S) :
    ∀ (n : ℕ) (st : PrimeState ℕ ℕ), st.primed.card ≤ n →
      (∀ S (hS : S.Nonempty), S ⊆ st.primed → pick₁ S hS = pick₂ S hS) →
      G.activateUFansK μ pick₁ h₁ st = G.activateUFansK μ pick₂ h₂ st := by
  intro n
  induction n with
  | zero =>
    intro st hcard _
    have hemp : st.primed = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hne : ¬ st.primed.Nonempty := by simp [hemp]
    unfold EdgeGraph.activateUFansK
    simp only [hne, ↓reduceDIte]
  | succ n ih =>
    intro st hcard hagree
    unfold EdgeGraph.activateUFansK
    by_cases hne : st.primed.Nonempty
    · simp only [hne, ↓reduceDIte]
      have hpeq : pick₁ st.primed hne = pick₂ st.primed hne :=
        hagree st.primed hne (Finset.Subset.refl _)
      let f := pick₁ st.primed hne
      have hf : f ∈ st.primed := h₁ st.primed hne
      have hsub1 : (G.activateUFansStepK μ st f).1.primed ⊆ st.primed.erase f := by
        intro g hg
        simp only [activateUFansStepK, Finset.mem_filter] at hg
        exact Finset.mem_erase.mpr ⟨hg.2.1, hg.1⟩
      have hcard1 : (G.activateUFansStepK μ st f).1.primed.card ≤ n := by
        have hle := Finset.card_le_card hsub1
        rw [Finset.card_erase_of_mem hf] at hle
        have hpos : 0 < st.primed.card := Finset.card_pos.mpr hne
        omega
      have hih := ih (G.activateUFansStepK μ st f).1 hcard1 fun S hS hSsub =>
        hagree S hS (hSsub.trans (hsub1.trans (Finset.erase_subset _ _)))
      rw [← hpeq]
      change (let r1 := G.activateUFansStepK μ st f;
              let r2 := G.activateUFansK μ pick₁ h₁ r1.1;
              (r2.1, insert r1.2.1 r2.2.1, r1.2.2 + r2.2.2)) =
             (let r1 := G.activateUFansStepK μ st f;
              let r2 := G.activateUFansK μ pick₂ h₂ r1.1;
              (r2.1, insert r1.2.1 r2.2.1, r1.2.2 + r2.2.2))
      dsimp only
      rw [hih]
    · simp only [hne, ↓reduceDIte]

/-- Turn any completed `ActivateTrace` (`st'.primed = ∅`) and fallback picker `basePick` into a
deterministic `pickFan` whose `activateUFansK` run produces `(st', C, steps)` verbatim while
agreeing with `basePick` on every nonempty set `S` with `¬ S ⊆ st₀.primed`. -/
theorem ActivateTrace.to_pickFan {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {st₀ st' : PrimeState ℕ ℕ} {C : Finset ℕ} {steps : ℕ}
    (h : ActivateTrace G μ st₀ st' C steps) (hemp : st'.primed = ∅)
    (basePick : (S : Finset (Vizing.UFan ℕ ℕ)) → S.Nonempty → Vizing.UFan ℕ ℕ)
    (hbase : ∀ S hS, basePick S hS ∈ S) :
    ∃ (pickFan : (S : Finset (Vizing.UFan ℕ ℕ)) → S.Nonempty → Vizing.UFan ℕ ℕ)
      (hpick : ∀ S hS, pickFan S hS ∈ S),
      (∀ S hS, ¬ S ⊆ st₀.primed → pickFan S hS = basePick S hS) ∧
      G.activateUFansK μ pickFan hpick st₀ = (st', C, steps) := by
  induction h with
  | refl st =>
    refine ⟨basePick, hbase, fun _ _ _ => rfl, ?_⟩
    unfold EdgeGraph.activateUFansK
    have hne : ¬ st.primed.Nonempty := by simp [hemp]
    simp only [hne, ↓reduceDIte]
  | @cons st st' C' steps' f hf hsub hrest ih =>
    obtain ⟨pick₁, hpick₁, hagree₁, hact₁⟩ := ih hemp
    classical
    let pickFan : (S : Finset (Vizing.UFan ℕ ℕ)) → S.Nonempty → Vizing.UFan ℕ ℕ :=
      fun S hS => if hEq : S = st.primed then f else pick₁ S hS
    have hpick : ∀ S hS, pickFan S hS ∈ S := fun S hS => by
      dsimp only [pickFan]; split_ifs with hEq
      · exact hEq ▸ hf
      · exact hpick₁ S hS
    have hne : st.primed.Nonempty := ⟨f, hf⟩
    have hpick_self : pickFan st.primed hne = f := by simp [pickFan]
    have hsub_le : (G.activateUFansStepK μ st f).1.primed ⊆ st.primed := hsub.subset
    have hcongr : G.activateUFansK μ pickFan hpick (G.activateUFansStepK μ st f).1 =
        G.activateUFansK μ pick₁ hpick₁ (G.activateUFansStepK μ st f).1 := by
      refine activateUFansK_congr pickFan pick₁ hpick hpick₁ _ _ le_rfl fun S hS hSsub => ?_
      have hneS : S ≠ st.primed := fun hEq => hsub.2 (hEq ▸ hSsub)
      simp [pickFan, hneS]
    refine ⟨pickFan, hpick, ?_, ?_⟩
    · intro S hS hnot
      have hneS : S ≠ st.primed := fun hEq => hnot (hEq ▸ Finset.Subset.refl _)
      have hnot1 : ¬ S ⊆ (G.activateUFansStepK μ st f).1.primed := fun h1 => hnot (h1.trans hsub_le)
      simp only [pickFan, hneS, ↓reduceDIte]
      exact hagree₁ S hS hnot1
    · unfold EdgeGraph.activateUFansK
      simp only [hne, ↓reduceDIte, hpick_self]
      rw [hcongr, hact₁]

/-! ### `activate3UFans`: merge-blocking activation loop -/

/-- Run `activate3Step` repeatedly on live primed u-fans in `phi3DS` until `Φ = ∅`. -/
wram_def activate3UFans (fPhiSize fPhiFirst fActStep : ℕ)
    (cH, uH, phiH, inPhi, recBuf, outBuf) {
  sz := fPhiSize(phiH)
  while 0 < sz {
    id := fPhiFirst(phiH)
    d := fActStep(cH, uH, phiH, inPhi, recBuf, outBuf, id)
    sz := fPhiSize(phiH)
  }
  return 0
}

/-- Specification of `activate3UFans`: drains `Φ₀` to `∅` via a completed `ActivateTrace`
from `st₀` to `⟨χ', U', ∅⟩`, in `≤ 500 * (2 * (m_α + m_β) + 15 * |Φ₀|) + 120` oracle steps. -/
def activate3UFansSpec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × PrimeState ℕ ℕ ×
      (ℕ → Option (UFan3 ℕ ℕ)) × ℕ × ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, st₀, idMap₀, α, β, rL, m0, m1) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (phiH : ℕ) (inPhi : ℕ) (recBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, phiH, inPhi, recBuf, outBuf] ∧
        uCfg.n = cCfg.n ∧ uCfg.m = cCfg.m ∧ uCfg.μ = cCfg.μ ∧
        uCfg.dictH = cCfg.dictH ∧ uCfg.dictK = cCfg.dictK ∧
        G.IsPartialColoring cCfg.μ st₀.coloring ∧
        G.IsSeparableUFans cCfg.μ st₀.coloring st₀.ufans ∧
        IsPrimedDisjoint α β st₀.ufans st₀.primed ∧
        rL.length = 9 ∧ 9 < 2 ^ w⌝ *
      subColoringDS w cH cCfg G st₀.coloring ds *
      ufan3DS w uH uCfg G (ofVizingUFans st₀.ufans) idMap₀ ds *
      phi3DS w phiH inPhi cCfg.m cCfg.n idMap₀ st₀.primed *
      Assn.list recBuf rL *
      (outBuf ↦ m0) * (outBuf + 1 ↦ m1)
  post := fun (cCfg, uCfg, G, st₀, _, _, _, _, _, _) args ds v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (phiH : ℕ) (inPhi : ℕ) (recBuf : ℕ) (outBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (Vizing.UFan ℕ ℕ)) (C : Finset ℕ) (actSteps : ℕ)
      (idMap' : ℕ → Option (UFan3 ℕ ℕ)) (rL' : List ℕ) (o0 : ℕ) (o1 : ℕ),
      ⌜args = [cH, uH, phiH, inPhi, recBuf, outBuf] ∧ v = 0 ∧
        ActivateTrace G cCfg.μ st₀ ⟨χ', U', ∅⟩ C actSteps ∧
        rL'.length = 9 ∧ DictPreservesTagGe2 ds ds'⌝ *
      subColoringDS w cH cCfg G χ' ds' *
      ufan3DS w uH uCfg G (ofVizingUFans U') idMap' ds' *
      phi3DS w phiH inPhi cCfg.m cCfg.n idMap' ∅ *
      Assn.list recBuf rL' *
      (outBuf ↦ o0) * (outBuf + 1 ↦ o1)

private theorem deadABEdges_card_le3 {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ} {α β : ℕ}
    {Φ : Finset (Vizing.UFan ℕ ℕ)} {D : Finset ℕ} (hD : G.IsDeadABEdges χ α β Φ D) :
    D.card ≤ G.colorCount χ α + G.colorCount χ β := by
  have hsub : D ⊆ G.colorClass χ α ∪ G.colorClass χ β := by
    intro e he
    have hab := hD.1 e he
    rw [Finset.mem_union, EdgeGraph.mem_colorClass, EdgeGraph.mem_colorClass]
    rcases hab.2 with ha | hb
    · exact Or.inl ⟨hab.1, ha⟩
    · exact Or.inr ⟨hab.1, hb⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private def act3Ghost (_U : Finset (Vizing.UFan ℕ ℕ)) (_C _D : Finset ℕ) (_steps : ℕ) : Assn := 1

private instance {U : Finset (Vizing.UFan ℕ ℕ)} {C D : Finset ℕ} {steps : ℕ} :
    Affine (act3Ghost U C D steps) :=
  ⟨fun _ _ ⟨_, hc⟩ => by omega⟩

private theorem act3Ghost_attach (A : Assn) (U : Finset (Vizing.UFan ℕ ℕ)) (C D : Finset ℕ)
    (steps : ℕ) : A ≤ A * act3Ghost U C D steps * Assn.gc := by
  unfold act3Ghost; rw [mul_one]; exact Assn.le_mul_gc _

private theorem act3Ghost_update (U : Finset (Vizing.UFan ℕ ℕ)) (C D : Finset ℕ) (steps : ℕ)
    (U' : Finset (Vizing.UFan ℕ ℕ)) (C' D' : Finset ℕ) (steps' : ℕ) :
    act3Ghost U C D steps ≤ act3Ghost U' C' D' steps' * Assn.gc := by
  unfold act3Ghost; exact Assn.le_mul_gc _

private structure Act3LoopInv (cCfg : SubColCfg) (G : EdgeGraph ℕ ℕ) (st₀ : PrimeState ℕ ℕ)
    (α β mAB₀ : ℕ) (st : PrimeState ℕ ℕ) (C D : Finset ℕ) (steps : ℕ)
    (rL : List ℕ) (ds₀ dsCur : DictState) : Prop where
  trace : ActivateTrace G cCfg.μ st₀ st C steps
  ext : G.ExtendsTo cCfg.μ st₀.coloring st.coloring C
  C_sub : C ⊆ G.uncolored st₀.coloring
  U_sep : G.IsSeparableUFans cCfg.μ st.coloring st.ufans
  Φ_disj : IsPrimedDisjoint α β st.ufans st.primed
  D_dead : G.IsDeadABEdges st.coloring α β st.primed D
  C_Φ_le : C.card + st.primed.card ≤ st₀.primed.card
  mAB_eq : G.colorCount st.coloring α + G.colorCount st.coloring β = mAB₀ + C.card
  rL_len : rL.length = 9
  pres : DictPreservesTagGe2 ds₀ dsCur

theorem activate3UFans_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fPhiSize fPhiFirst fActStep : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (activate3UFans fPhiSize fPhiFirst fActStep))
    (isPriv : ℕ → Bool)
    (hPhiSize : OMeets (rdictOracle w dp isPriv) w p fPhiSize
      (((phi3SizeSpec w).withCost fun _ _ => 25).toOSpec DictState))
    (hPhiFirst : OMeets (rdictOracle w dp isPriv) w p fPhiFirst
      (((phi3GetFirstSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hActStep : OMeets (rdictOracle w dp isPriv) w p fActStep
      ((activate3StepSpec w).withCost fun x _ =>
        let (cCfg, _, G, st, _, fan, _, _, _) := x
        500 * (G.activateUFansStepK cCfg.μ st fan).2.2)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((activate3UFansSpec w).withCost fun x _ =>
        let (_, _, G, st₀, _, α, β, _, _, _) := x
        500 * (2 * (G.colorCount st₀.coloring α + G.colorCount st₀.coloring β) +
          15 * st₀.primed.card) + 120) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, st₀, idMap₀, α, β, rL, m0, m1⟩ with
    hnEq hmEq hμEq hDEq hKEq hχ₀ hU₀ hΦ₀ hrL hw9
  sep_words
  sep_step from (inPhi, cCfg.m, cCfg.n, idMap₀, st₀.primed) with hsz0
  set mAB₀ := G.colorCount st₀.coloring α + G.colorCount st₀.coloring β
  have hD₀ : G.IsDeadABEdges st₀.coloring α β st₀.primed ∅ :=
    ⟨fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _),
     fun _ h => absurd h (Finset.notMem_empty _)⟩
  sep_apply act3Ghost_attach (subColoringDS w cH cCfg G st₀.coloring ds) st₀.ufans ∅ ∅ 0
  sep_while
    (fun (s : (ℕ → Option ℕ) × Finset (Vizing.UFan ℕ ℕ) × Finset (Vizing.UFan ℕ ℕ) ×
        (ℕ → Option (UFan3 ℕ ℕ)) × Finset ℕ × Finset ℕ × ℕ ×
        List ℕ × ℕ × ℕ × DictState × ℕ × ℕ) =>
      let (χ_cur, U_cur, Φ_cur, idMap, C, D, steps, rL_cur, o0, o1, dsCur, idv, dv) := s
      ⟨[cH, uH, phiH, inPhi, recBuf, outBuf, Φ_cur.card, idv, dv],
       dsCur,
       Act3LoopInv cCfg G st₀ α β mAB₀ ⟨χ_cur, U_cur, Φ_cur⟩ C D steps rL_cur ds dsCur,
       500 * (2 * (mAB₀ + st₀.primed.card - D.card) + 13 * Φ_cur.card) + 30,
       [act3Ghost U_cur C D steps,
        subColoringDS w cH cCfg G χ_cur dsCur,
        ufan3DS w uH uCfg G (ofVizingUFans U_cur) idMap dsCur,
        phi3DS w phiH inPhi cCfg.m cCfg.n idMap Φ_cur,
        Assn.list recBuf rL_cur,
        outBuf ↦ o0, outBuf + 1 ↦ o1]⟩)
    (fun s => s.2.2.1.card)
    from (st₀.coloring, st₀.ufans, st₀.primed, idMap₀, ∅, ∅, 0, rL, m0, m1, ds, 0, 0)
    with ⟨χ_cur, U_cur, Φ_cur, idMap, C, D, steps, rL_w, o0_w, o1_w, dsCur, idv, dv⟩
  · -- Loop body (`0 < Φ_cur.card`)
    let st : PrimeState ℕ ℕ := ⟨χ_cur, U_cur, Φ_cur⟩
    have hinv : Act3LoopInv cCfg G st₀ α β mAB₀ st C D steps rL_w ds dsCur := by assumption
    have hΦ_ne : Φ_cur.Nonempty := Finset.card_pos.mp hcond
    sep_step from (inPhi, cCfg.m, cCfg.n, idMap, Φ_cur) with hid_lt hfan_ex
    obtain ⟨fan, hfanΦ, hmap_f⟩ := hfan_ex
    obtain ⟨r1, hr1_eq⟩ : ∃ r1, G.activateUFansStepK cCfg.μ st fan = r1 := ⟨_, rfl⟩
    have hstep := activateUFansStepK_spec hinv.ext.1 hinv.U_sep hinv.Φ_disj hinv.D_dead hfanΦ
    rw [hr1_eq] at hstep
    obtain ⟨hext1, heuncol1, hU1, hΦ1, _, _, _, hΦlt1, hcnt1, D1, hD1, hDlt1, hst1⟩ := hstep
    have hΦ_ssub : r1.1.primed ⊂ Φ_cur := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, fun hEq => ?_⟩
      · intro g hg
        rw [← hr1_eq] at hg
        simp only [activateUFansStepK, st, Finset.mem_filter] at hg
        exact hg.1
      · have hlt : r1.1.primed.card < Φ_cur.card := hΦlt1
        rw [hEq] at hlt
        exact Nat.lt_irrefl _ hlt
    have htrace1 : ActivateTrace G cCfg.μ st₀ r1.1 (insert r1.2.1 C) (steps + r1.2.2) := by
      have hsn := hinv.trace.snoc hfanΦ (hr1_eq.symm ▸ hΦ_ssub)
      simpa only [hr1_eq] using hsn
    have he_not_C : r1.2.1 ∉ C := by
      intro hmem
      have huncol := EdgeGraph.mem_uncolored.mp heuncol1
      exact hinv.ext.2.1 r1.2.1 hmem huncol.2
    have hC1_card : (insert r1.2.1 C).card = C.card + 1 := Finset.card_insert_of_notMem he_not_C
    have hext_new : G.ExtendsTo cCfg.μ st₀.coloring r1.1.coloring (insert r1.2.1 C) := by
      rw [show insert r1.2.1 C = C ∪ {r1.2.1} by rw [Finset.union_singleton]]
      exact hinv.ext.trans (fun e he => (EdgeGraph.mem_uncolored.mp (hinv.C_sub he)).1) hext1
    have hC1_sub : insert r1.2.1 C ⊆ G.uncolored st₀.coloring := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | heC
      · exact (Finset.mem_sdiff.mp (hinv.ext.uncolored_subset heuncol1)).1
      · exact hinv.C_sub heC
    have hD1_le : D1.card ≤ mAB₀ + st₀.primed.card := by
      have := deadABEdges_card_le3 hD1
      have := hinv.mAB_eq; have := hinv.C_Φ_le
      omega
    have hD_le : D.card ≤ mAB₀ + st₀.primed.card := by omega
    have hcr_step : 500 * r1.2.2 + 95 +
        (500 * (2 * (mAB₀ + st₀.primed.card - D1.card) + 13 * r1.1.primed.card) + 30) ≤
        500 * (2 * (mAB₀ + st₀.primed.card - D.card) + 13 * Φ_cur.card) + 30 := by
      have h1 : 500 * r1.2.2 ≤ 500 * (2 * (D1.card - D.card) + 12) :=
        Nat.mul_le_mul_left 500 hst1
      have h2 : 500 * (2 * (D1.card - D.card) + 12) + 95 ≤
          500 * (2 * (D1.card - D.card) + 13) := by omega
      have h3 : 2 * (D1.card - D.card) + 13 +
          (2 * (mAB₀ + st₀.primed.card - D1.card) + 13 * r1.1.primed.card) ≤
          2 * (mAB₀ + st₀.primed.card - D.card) + 13 * Φ_cur.card := by
        dsimp only [st] at hΦlt1; omega
      have h4 := Nat.mul_le_mul_left 500 h3
      rw [Nat.mul_add] at h4
      omega
    have hχ_c : G.IsPartialColoring cCfg.μ st.coloring := hinv.ext.1
    have hU_c : G.IsSeparableUFans cCfg.μ st.coloring st.ufans := hinv.U_sep
    have hΦU_c : st.primed ⊆ st.ufans := hinv.Φ_disj.1
    have hrL_c : rL_w.length = 9 := hinv.rL_len
    sep_step from (cCfg, uCfg, G, st, idMap, fan, rL_w, o0_w, o1_w) with hrL1 hpres_step
    rw [hr1_eq]
    sep_apply act3Ghost_update U_cur C D steps r1.1.ufans (insert r1.2.1 C) D1 (steps + r1.2.2)
    sep_step from (inPhi, cCfg.m, cCfg.n, idMap', r1.1.primed) with hsz1
    exact ⟨htrace1, hext_new, hC1_sub, hU1, hΦ1, hD1,
      by have := hinv.C_Φ_le; dsimp only [st] at this hΦlt1 ⊢; omega,
      by have := hinv.mAB_eq; dsimp only [st] at this hcnt1 ⊢; omega,
      hrL1, hinv.pres.trans hpres_step⟩
  · -- Loop exit (`Φ_cur.card = 0`, so `Φ_cur = ∅`)
    have hinv : Act3LoopInv cCfg G st₀ α β mAB₀ ⟨χ_cur, U_cur, Φ_cur⟩ C D steps rL_w ds dsCur := by
      assumption
    have hΦ_emp : Φ_cur = ∅ := Finset.card_eq_zero.mp (by omega)
    have htrace_emp : ActivateTrace G cCfg.μ st₀ ⟨χ_cur, U_cur, ∅⟩ C steps := by
      simpa only [hΦ_emp] using hinv.trace
    have hD_le : D.card ≤ mAB₀ + st₀.primed.card := by
      have h0 := deadABEdges_card_le3 hinv.D_dead
      have h1 := hinv.mAB_eq; have h2 := hinv.C_Φ_le
      dsimp only at h0 h1 h2; omega
    rw [hΦ_emp]
    sep_run
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of phiH (Assn.le_iSup_of inPhi
        (Assn.le_iSup_of recBuf (Assn.le_iSup_of outBuf (Assn.le_iSup_of χ_cur
          (Assn.le_iSup_of U_cur (Assn.le_iSup_of C (Assn.le_iSup_of steps
            (Assn.le_iSup_of idMap (Assn.le_iSup_of rL_w (Assn.le_iSup_of o0_w
              (Assn.le_iSup_of o1_w le_rfl)))))))))))))) le_rfl)
    simp only [mul_assoc]
    refine Assn.le_pure_mul ?_ ?_
    · exact ⟨trivial, trivial, htrace_emp, hinv.rL_len, hinv.pres⟩
    · sep_entail
  · -- Initial invariant
    exact ⟨ActivateTrace.refl st₀,
      ⟨hχ₀, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ h => h⟩,
      Finset.empty_subset _, hU₀, hΦ₀, hD₀, by simp, by simp [mAB₀],
      hrL, DictPreservesTagGe2.refl ds⟩

end VizingDet.Prog
