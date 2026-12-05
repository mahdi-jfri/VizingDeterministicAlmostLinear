module

public import VizingDet.Prog.Sparsify.RelabelApply
public import VizingDet.Prog.Sparsify.Iter
public import VizingDet.Prog.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Top-level `Sparsify-Types` Word-RAM program (Algorithm 4, Lemma 4.1)

Implements the full loop and output filtering of Algorithm 4 (`Sparsify-Types`, Section 5) on the
Section 8 data structures (`SubColoringDS` and `UFan3DS`), meeting the shared oracle specification
`sparsifyProgOSpec w sparsifyProgCfg` (`VizingDet/Prog/Specs.lean`) against
`Vizing.DS9.rdictOracle w dp isPriv` uniformly for every `dp : RDictProcs` and `isPriv : ℕ → Bool`.

* `sparsifyProgCost := 60000` and `sparsifyProgCfg : SparsifyProgCfg` (`eSize m = 7 * m + 16`,
  `etaSize η = 0`, `K₁ = 60000`).
* `spCountSocial`: copies active u-fan IDs, counts social u-fans via `spCountSocialOfIds`, and
  zeroes its `m + 9` scratch cells (`MeetsPriv`, cost `300 * |U| + 350`).
* `sparsifyTypesProg`: handles the empty collection (`λ = 0`) in `O(1)` steps; otherwise runs
  Claim 5.2 relabeling (`spRelabel`), iterates `spIter` while `|Û| < ⌈λ / 100⌉` carrying
  `SparsifyLoopInv`, and filters `UFan3DS` to the social u-fans (`spFilterSocial`).
* `sparsifyTypesProg_omeets`: proves `OMeets (rdictOracle w dp isPriv) w p f (sparsifyProgOSpec w sparsifyProgCfg)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Concrete `SparsifyProgCfg` configuration -/

/-- Oracle-step constant `K₁ = 60000` in `sparsifyProgOSpec`: bounds the total oracle steps of
`Sparsify-Types` by `60000 * (m * η ^ 4 + 1)`. -/
def sparsifyProgCost : ℕ := 60000

/-- Concrete `Sparsify-Types` configuration matching `sparsifyTypesProg`:
* `eSize m = 7 * m + 16 = sparsifyScratchSize m` (edge-indexed zeroed scratch, restored to zero);
* `etaSize η = 0` (the nested-loop search uses `O(1)` registers instead of an `η²` table);
* `K₁ = 60000`. -/
def sparsifyProgCfg : SparsifyProgCfg where
  eSlope := 7
  eConst := 16
  etaSlope := 0
  etaConst := 0
  K₁ := sparsifyProgCost

/-! ### Pure helper lemmas for loop termination, `SparsifyPost`, scratch splits, and credit -/

private theorem sparsifyProgCfg_eSize (m : ℕ) :
    sparsifyProgCfg.eSize m = 7 * m + 16 := rfl

private theorem sparsifyProgCfg_etaSize (η : ℕ) :
    sparsifyProgCfg.etaSize η = 0 := by
  simp [SparsifyProgCfg.etaSize, sparsifyProgCfg]

private theorem free_split_relabel (eScr m : ℕ) :
    Assn.free eScr (7 * m + 16) =
      Assn.free eScr (7 * m + 11) * Assn.free (eScr + (7 * m + 11)) 5 := by
  have h : 7 * m + 16 = (7 * m + 11) + 5 := by omega
  conv_lhs => rw [h, Assn.free_add']

private theorem free_split_iter (eScr m : ℕ) :
    Assn.free eScr (7 * m + 16) =
      Assn.free eScr (3 * m + 13) * Assn.free (eScr + (3 * m + 13)) (4 * m + 3) := by
  have h : 7 * m + 16 = (3 * m + 13) + (4 * m + 3) := by omega
  conv_lhs => rw [h, Assn.free_add']

private theorem free_split_scan (eScr m : ℕ) :
    Assn.free eScr (7 * m + 16) =
      Assn.free eScr m * Assn.free (eScr + m) 9 * Assn.free (eScr + m + 9) (6 * m + 7) := by
  have h : 7 * m + 16 = m + (9 + (6 * m + 7)) := by omega
  conv_lhs => rw [h, Assn.free_add', Assn.free_add']
  ac_rfl

private theorem iters_lt_fuel_of_guard {G : EdgeGraph ℕ ℕ} {μ η lam : ℕ}
    {χ_init : ℕ → Option ℕ} {st : SparsifyState ℕ ℕ}
    (hη : 1 ≤ η) (hinv : SparsifyLoopInv G μ η χ_init lam st)
    (hguard : 100 * (socialUFans μ η st.ufans).card < lam) :
    st.iters < sparsifyFuel η := by
  by_contra hge
  push Not at hge
  have h8_pos : 0 < 8 * η ^ 2 := by positivity
  have h100_gt : 8 * η ^ 2 < 100 * st.iters := by
    unfold sparsifyFuel at hge
    have hdm := Nat.div_add_mod (8 * η ^ 2) 100
    have hmod := Nat.mod_lt (8 * η ^ 2) (show 0 < 100 by omega)
    omega
  have hcontra : 100 * st.iters * lam < 8 * η ^ 2 * lam := by
    calc 100 * st.iters * lam
        = 100 * (st.iters * lam) := by ring
      _ ≤ 100 * (8 * η ^ 2 * (socialUFans μ η st.ufans).card) :=
          Nat.mul_le_mul_left 100 hinv.progress_inv
      _ = 8 * η ^ 2 * (100 * (socialUFans μ η st.ufans).card) := by ring
      _ < 8 * η ^ 2 * lam := Nat.mul_lt_mul_of_pos_left hguard h8_pos
  have h100_lt : 100 * st.iters < 8 * η ^ 2 :=
    Nat.lt_of_mul_lt_mul_right hcontra
  omega

private theorem sparsifyPost_of_empty {G : EdgeGraph ℕ ℕ} {μ η m K : ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UFan3 ℕ ℕ)}
    (hχ : G.IsPartialColoring μ χ) (hU : IsSeparableUFans G μ χ U)
    (hU0 : U.card = 0) (hη : 10 ≤ η) (_hμ : 10 * η ≤ μ) (hEm : G.edges.card = m) :
    SparsifyPost G μ χ U η
      ⟨χ, U, fun k => colorPairBlock μ η (k.val + 1), K * (m * η ^ 4 + 1)⟩ K := by
  have hη1 : 1 ≤ η := by omega
  have hUemp : U = ∅ := Finset.card_eq_zero.mp hU0
  refine ⟨hχ, fun _ _ => Iff.rfl, hU, ?_, ?_, ?_, ?_, by omega, by rw [hEm]⟩
  · intro k
    unfold colorPairBlock
    exact Finset.union_subset
      (colorBlock_subset_Icc_mu (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      (colorBlock_subset_Icc_mu (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  · intro k₁ k₂ hne
    refine colorPairBlock_disjoint ?_
    intro heq
    exact hne (Fin.ext (by omega))
  · intro k
    exact card_colorPairBlock_le hη1 (by omega)
  · intro f hf
    rw [hUemp] at hf
    simp at hf

private theorem sparsifyPost_of_loopInv {G : EdgeGraph ℕ ℕ} {μ η m K : ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UFan3 ℕ ℕ)} {st : SparsifyState ℕ ℕ}
    (hη : 10 ≤ η) (_hμ : 10 * η ≤ μ) (hEm : G.edges.card = m)
    (hinv : SparsifyLoopInv G μ η χ U.card st)
    (hcard : U.card ≤ 100 * (socialUFans μ η st.ufans).card) :
    SparsifyPost G μ χ U η
      ⟨st.coloring, socialUFans μ η st.ufans, fun k => colorPairBlock μ η (k.val + 1),
        K * (m * η ^ 4 + 1)⟩ K := by
  have hη1 : 1 ≤ η := by omega
  refine ⟨hinv.isPartial, hinv.same_uncolored,
    hinv.isSeparable.subset (Finset.filter_subset _ _), ?_, ?_, ?_, ?_, hcard, by rw [hEm]⟩
  · intro k
    unfold colorPairBlock
    exact Finset.union_subset
      (colorBlock_subset_Icc_mu (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      (colorBlock_subset_Icc_mu (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  · intro k₁ k₂ hne
    refine colorPairBlock_disjoint ?_
    intro heq
    exact hne (Fin.ext (by omega))
  · intro k
    exact card_colorPairBlock_le hη1 (by omega)
  · intro f hf
    rw [socialUFans, Finset.mem_filter] at hf
    obtain ⟨k, hk, ht⟩ :=
      (isSocial_iff_exists_colorPairBlock (hinv.isSeparable.mem_ufan f hf.1)).mp hf.2
    rw [Finset.mem_Icc] at hk
    refine ⟨⟨k - 1, by omega⟩, ?_⟩
    have hk_eq : (k - 1) + 1 = k := by omega
    simpa only [hk_eq] using ht

private theorem sparsifyFuel_le_sq {η : ℕ} (hη : 10 ≤ η) :
    sparsifyFuel η ≤ η ^ 2 := by
  unfold sparsifyFuel
  have hη2 : 100 ≤ η ^ 2 := by
    calc 100 = 10 * 10 := rfl
      _ ≤ η * η := Nat.mul_le_mul hη hη
      _ = η ^ 2 := by ring
  omega

private theorem sparsify_body_credit_nat {m η card' : ℕ}
    (hm : 1 ≤ m) (hη : 10 ≤ η) (h2U' : 2 * card' ≤ m) :
    36000 * m * η ^ 2 + (300 * card' + 350) + 100 ≤ 36500 * m * η ^ 2 := by
  have hη2 : 100 ≤ η ^ 2 := by
    calc 100 = 10 * 10 := rfl
      _ ≤ η * η := Nat.mul_le_mul hη hη
      _ = η ^ 2 := by ring
  have hmη2 : 100 * m ≤ m * η ^ 2 := by
    calc 100 * m = m * 100 := by ring
      _ ≤ m * η ^ 2 := Nat.mul_le_mul_left m hη2
  have h1 : 100 ≤ m * η ^ 2 := by omega
  have h360 : 36000 * m * η ^ 2 = 36000 * (m * η ^ 2) := by ring
  have h365 : 36500 * m * η ^ 2 = 36500 * (m * η ^ 2) := by ring
  omega

private theorem sparsify_entry_credit_nat {m η relSteps card0 : ℕ}
    (hm : 1 ≤ m) (hη : 10 ≤ η) (hrel : relSteps ≤ 6 * m + 1) (h2U0 : 2 * card0 ≤ m) :
    35 + 3200 * relSteps + (300 * card0 + 350) +
      sparsifyFuel η * (36500 * m * η ^ 2) + (800 * m + 500) + 300 ≤
      sparsifyProgCost * (m * η ^ 4 + 1) := by
  have hfuel : sparsifyFuel η ≤ η ^ 2 := sparsifyFuel_le_sq hη
  have hη2 : 100 ≤ η ^ 2 := by
    calc 100 = 10 * 10 := rfl
      _ ≤ η * η := Nat.mul_le_mul hη hη
      _ = η ^ 2 := by ring
  have hη4 : 10000 ≤ η ^ 4 := by
    calc 10000 = 100 * 100 := rfl
      _ ≤ η ^ 2 * η ^ 2 := Nat.mul_le_mul hη2 hη2
      _ = η ^ 4 := by ring
  have hmη4 : 10000 * m ≤ m * η ^ 4 := by
    calc 10000 * m = m * 10000 := by ring
      _ ≤ m * η ^ 4 := Nat.mul_le_mul_left m hη4
  have hloop : sparsifyFuel η * (36500 * m * η ^ 2) ≤ 36500 * (m * η ^ 4) := by
    calc sparsifyFuel η * (36500 * m * η ^ 2)
        ≤ η ^ 2 * (36500 * m * η ^ 2) := Nat.mul_le_mul_right _ hfuel
      _ = 36500 * (m * η ^ 4) := by ring
  generalize m * η ^ 4 = P at hmη4 hloop ⊢
  generalize sparsifyFuel η * (36500 * m * η ^ 2) = L at hloop ⊢
  have h60 : sparsifyProgCost * (P + 1) = 60000 * P + 60000 := by
    unfold sparsifyProgCost; ring
  have hrel' : 3200 * relSteps ≤ 19200 * m + 3200 := by omega
  have hcard' : 300 * card0 ≤ 150 * m := by omega
  have hm_le_P : 20150 * m ≤ 3 * P := by
    calc 20150 * m ≤ 3 * (10000 * m) := by omega
      _ ≤ 3 * P := Nat.mul_le_mul_left 3 hmη4
  linarith only [hrel', hcard', hm_le_P, hloop, h60]

private theorem sparsify_exit_credit_nat {m card : ℕ} (h2U : 2 * card ≤ m) :
    700 * card + 350 + 100 ≤ 800 * m + 500 := by
  omega

/-! ### Helper procedure: `spCountSocial` (counts social u-fans, restoring `m + 9` scratch) -/

/-- Copy active u-fan IDs into `ids`, count social u-fans via `spCountSocialOfIds`, and zero
`ids[0..sz-1]` and `recBuf[0..8]` back to `Assn.free`. -/
wram_def spCountSocial (fCopyIds fCountOfIds fZero : ℕ) (uH, r, ids, recBuf) {
  sz := fCopyIds(uH, ids)
  soc := fCountOfIds(uH, r, ids, sz, recBuf)
  z := fZero(ids, sz)
  z := fZero(recBuf, 9)
  return soc
}

/-- Specification of `spCountSocial`: returns `(socialUFans uCfg.μ η U).card` and restores the
`m + 9` scratch cells zeroed. -/
def spCountSocialSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × DictState × ℕ) where
  pre := fun (uCfg, G, χ, U, idMap, ds, η) args =>
    ⨆ (uH : ℕ) (ids : ℕ) (recBuf : ℕ),
      ⌜args = [uH, blockSize uCfg.μ η, ids, recBuf] ∧
        1 ≤ η ∧ 2 * η ≤ uCfg.μ ∧
        IsSeparableUFans G uCfg.μ χ U ∧ TypesInActive uCfg.μ η U⌝ *
      ufan3DS w uH uCfg G U idMap ds * Assn.free ids uCfg.m * Assn.free recBuf 9
  post := fun (uCfg, G, _, U, idMap, ds, η) args r =>
    ⨆ (uH : ℕ) (ids : ℕ) (recBuf : ℕ),
      ⌜args = [uH, blockSize uCfg.μ η, ids, recBuf] ∧
        r = (socialUFans uCfg.μ η U).card⌝ *
      ufan3DS w uH uCfg G U idMap ds * Assn.free ids uCfg.m * Assn.free recBuf 9

theorem spCountSocial_meetsPriv {w : ℕ} {p : Program}
    {f fCopyIds fCountOfIds fZero : ℕ} (hw : 15 < 2 ^ w)
    (hp : p.procs[f]? = some (spCountSocial fCopyIds fCountOfIds fZero))
    (hCopy : MeetsPriv w p fCopyIds ((u3CopyActiveIdsSpec w).withCost fun x _ => 30 * x.2.2.1.card + 55))
    (hCnt : MeetsPriv w p fCountOfIds ((spCountSocialOfIdsSpec w).withCost fun x _ => 220 * x.2.2.2.1.card + 40))
    (hZero : MeetsPriv w p fZero (arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14)) :
    MeetsPriv w p f ((spCountSocialSpec w).withCost fun x _ => 300 * x.2.2.2.1.card + 350) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hC := hCopy isPriv
  have hS := hCnt isPriv
  have hZ := hZero isPriv
  sep_enter ⟨uCfg, G, χ, U, idMap, ds, η⟩ with hη hμ hU hact
  sep_words
  have hU_le_m : U.card ≤ uCfg.m := by
    have := hwords_1.two_mul_card_le_edges; rw [hwords, Finset.card_range] at this; omega
  sep_apply (show Assn.free ids uCfg.m =
      Assn.list ids (List.replicate U.card 0) * Assn.free (ids + U.card) (uCfg.m - U.card) by
    have hsplit : uCfg.m = U.card + (uCfg.m - U.card) := by omega
    conv_lhs => rw [hsplit, Assn.free_add])
  sep_apply (show Assn.free recBuf 9 = Assn.list recBuf (List.replicate 9 0) by rfl)
  sep_step from (uCfg, G, U, idMap, ds, List.replicate U.card 0) with hnd hfin
  have hlen : l.length = U.card := ids_length_eq_card hwords_9 hnd hfin
  sep_step from (uCfg, G, χ, U, idMap, ds, η, l, List.replicate 9 0) with hrecOut
  sep_step from l
  sep_step from recOut
  sep_apply (show Assn.free ids l.length * Assn.free (ids + U.card) (uCfg.m - U.card) =
      Assn.free ids uCfg.m by
    rw [hlen]
    have hsplit : uCfg.m = U.card + (uCfg.m - U.card) := by omega
    conv_rhs => rw [hsplit, Assn.free_add'])
  rw [hrecOut]
  sep_run

/-! ### Top-level procedure: `sparsifyTypesProg` (Algorithm 4, Lemma 4.1) -/

/-- Complete Word-RAM implementation of Algorithm 4 (`Sparsify-Types`, Section 5), directly
matching the 5-argument interface `[cH, uH, eta, eScr, etaScr]` of `sparsifyProgOSpec`. -/
wram_def sparsifyTypesProg (fCount fRelabel fCountSoc fIter fFilterSoc : ℕ)
    (cH, uH, eta, eScr, etaScr) {
  lam := fCount(uH)
  if lam == 0 {
    return 0
  } else {
    m := mem[cH + 1]
    mu := mem[cH + 2]
    r := mu / (2 * eta)
    z := fRelabel(cH, uH, eta, eScr)
    thresh := (lam + 99) / 100
    soc := fCountSoc(uH, r, eScr, eScr + m)
    while soc < thresh {
      z := fIter(cH, uH, m, r, eta, eScr)
      soc := fCountSoc(uH, r, eScr, eScr + m)
      z := 0
    }
    z := fFilterSoc(uH, r, eScr, eScr + m)
    return 0
  }
}

/-- `sparsifyTypesProg` meets the shared oracle specification `sparsifyProgOSpec w sparsifyProgCfg`
against `Vizing.DS9.rdictOracle w dp isPriv`, uniformly for every `dp : RDictProcs` and every
`isPriv : ℕ → Bool`. -/
theorem sparsifyTypesProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCount fRelabel fCountSoc fIter fFilterSoc : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (sparsifyTypesProg fCount fRelabel fCountSoc fIter fFilterSoc))
    (isPriv : ℕ → Bool)
    (hCount : OMeets (rdictOracle w dp isPriv) w p fCount
      (((u3CountSpec w).withCost fun _ _ => 35).toOSpec DictState))
    (hRelabel : OMeets (rdictOracle w dp isPriv) w p fRelabel
      ((spRelabelSpec w).withCost fun x _ => 3200 * relabelSteps x.2.2.1 x.2.2.2.2.1))
    (hCountSoc : OMeets (rdictOracle w dp isPriv) w p fCountSoc
      (((spCountSocialSpec w).withCost fun x _ => 300 * x.2.2.2.1.card + 350).toOSpec DictState))
    (hIter : OMeets (rdictOracle w dp isPriv) w p fIter
      ((spIterSpec w).withCost fun x _ =>
        let (_, uCfg, _, _, _, _, η) := x
        36000 * uCfg.m * η ^ 2))
    (hFilterSoc : OMeets (rdictOracle w dp isPriv) w p fFilterSoc
      ((spFilterSocialSpec w).withCost fun x _ => 700 * x.2.2.2.1.card + 350)) :
    OMeets (rdictOracle w dp isPriv) w p f (sparsifyProgOSpec w sparsifyProgCfg) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  dsimp only [sparsifyProgOSpec]
  sep_enter x with hCfg hU hη hμ hTag2 hWok
  sep_words
  have hcompat : SubColUFan3Compat x.cCfg x.uCfg := SubColUFan3Compat.of_cfgMatch hCfg
  have hmEq : x.uCfg.m = x.cCfg.m := hcompat.m_eq
  have hμEq : x.uCfg.μ = x.cCfg.μ := hcompat.μ_eq
  have hχ : x.G.IsPartialColoring x.cCfg.μ x.χ := by assumption
  have hEm : x.G.edges.card = x.cCfg.m := by
    have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
    rw [hE, Finset.card_range]
  have hη1 : 1 ≤ x.η := by omega
  have hμ2 : 2 * x.η ≤ x.cCfg.μ := by omega
  have hμ2_u : 2 * x.η ≤ x.uCfg.μ := by omega
  sep_step from (x.uCfg, x.G, x.U, x.idMap, ds)
  subst hlam
  sep_step
  · -- Branch `x.U.card = 0`: return immediately in `O(1)` steps
    have hpost0 : SparsifyPost x.G x.cCfg.μ x.χ x.U x.η
        ⟨x.χ, x.U, fun k => colorPairBlock x.cCfg.μ x.η (k.val + 1),
          sparsifyProgCfg.K₁ * (x.cCfg.m * x.η ^ 4 + 1)⟩ sparsifyProgCfg.K₁ :=
      sparsifyPost_of_empty hχ hU hcond hη hμ hEm
    have hmeta0 : DictPreservesMeta ds ds := DictPreservesMeta.refl ds
    have hcred0 : 35 + 40 ≤ sparsifyProgCfg.K₁ * (x.cCfg.m * x.η ^ 4 + 1) := by
      dsimp only [sparsifyProgCfg, sparsifyProgCost]; omega
    sep_run
  · -- Branch `1 ≤ x.U.card`
    have hUpos : 1 ≤ x.U.card := by omega
    have h2U : 2 * x.U.card ≤ x.cCfg.m := by
      have := hU.toIsSeparable.two_mul_card_le_edges; omega
    have hm_pos : 1 ≤ x.cCfg.m := by omega
    have hm_pos_u : 1 ≤ x.uCfg.m := by omega
    -- Read `m` and `mu` from `subColoringDS` header
    sep_apply subColoringDS_eq w cH x.cCfg x.G x.χ ds
    have hGC := h; have hSC := h_1; have hWC := h_2
    sep_step; dsimp [SubColCfg.header] at hm; subst hm
    sep_step; dsimp [SubColCfg.header] at hmu; subst hmu
    sep_apply subColoringDS_intro hGC hSC hWC
    -- Compute `r := mu / (2 * eta)`
    have h2η_pos : 0 < 2 * x.η := by omega
    have h2η_w : 2 * x.η < 2 ^ w := by have := hWC.μ_lt; omega
    have hr_w : x.cCfg.μ / (2 * x.η) < 2 ^ w := by
      have : x.cCfg.μ / (2 * x.η) ≤ x.cCfg.μ := Nat.div_le_self _ _
      have := hWC.μ_lt; omega
    sep_step
    have hr_eq : x.cCfg.μ / (2 * x.η) = blockSize x.uCfg.μ x.η := by
      rw [hμEq]; rfl
    -- Call `spRelabel` on `eScr[0 .. 7*m + 10]`
    sep_apply (show Assn.free eScr (sparsifyProgCfg.eSize x.cCfg.m) =
        Assn.free eScr (7 * x.cCfg.m + 11) * Assn.free (eScr + (7 * x.cCfg.m + 11)) 5 from
      free_split_relabel eScr x.cCfg.m)
    sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.η) with
      hχ0 hnone0 hU0 hact0 h35_0 htag2_1 hmeta_1
    sep_apply (show Assn.free eScr (7 * x.cCfg.m + 11) * Assn.free (eScr + (7 * x.cCfg.m + 11)) 5 =
        Assn.free eScr (7 * x.cCfg.m + 16) from (free_split_relabel eScr x.cCfg.m).symm)
    -- Compute `thresh := (lam + 99) / 100`
    have hlam99_w : x.U.card + 99 < 2 ^ w := by have := hWok.m_bound; omega
    have hthresh_w : (x.U.card + 99) / 100 < 2 ^ w := by
      have : (x.U.card + 99) / 100 ≤ x.U.card + 99 := Nat.div_le_self _ _
      omega
    sep_step
    -- Initial social count `soc := fCountSoc(uH, r, eScr, eScr + m)`
    have heScr_m_w : eScr + x.cCfg.m < 2 ^ w := by
      have := hWok.eScr_bound; dsimp only [SparsifyProgCfg.eSize, sparsifyProgCfg] at this; omega
    sep_apply (show Assn.free eScr (7 * x.cCfg.m + 16) =
        Assn.free eScr x.uCfg.m * Assn.free (eScr + x.cCfg.m) 9 *
        Assn.free (eScr + x.cCfg.m + 9) (6 * x.cCfg.m + 7) by
      rw [hmEq]; exact free_split_scan eScr x.cCfg.m)
    have hU0_u : IsSeparableUFans x.G x.uCfg.μ χ' U' := hμEq ▸ hU0
    have hact0_u : TypesInActive x.uCfg.μ x.η U' := hμEq ▸ hact0
    sep_step from (x.uCfg, x.G, χ', U', idMap', ds_1, x.η)
    sep_apply (show Assn.free eScr x.uCfg.m * Assn.free (eScr + x.cCfg.m) 9 *
        Assn.free (eScr + x.cCfg.m + 9) (6 * x.cCfg.m + 7) =
        Assn.free eScr (7 * x.cCfg.m + 16) by
      rw [hmEq]; exact (free_split_scan eScr x.cCfg.m).symm)
    -- Build initial `SparsifyState` and `SparsifyLoopInv`
    let st0 : SparsifyState ℕ ℕ := ⟨χ', U', 0, relabelSteps x.G x.U⟩
    have hinv0 : SparsifyLoopInv x.G x.cCfg.μ x.η x.χ x.U.card st0 := {
      isPartial := hχ0
      same_uncolored := hnone0
      isSeparable := hU0
      typesInActive := hact0
      claim54_inv := by dsimp only [st0]; omega
      progress_inv := by simp [st0]
      steps_inv := by dsimp only [st0]; simpa using relabelSteps_le hU
    }
    have h2U0 : 2 * U'.card ≤ x.cCfg.m := by
      have := hU0.toIsSeparable.two_mul_card_le_edges; omega
    have hrel_le : relabelSteps x.G x.U ≤ 6 * x.cCfg.m + 1 := by
      have := relabelSteps_le hU; omega
    have hentry_cred := sparsify_entry_credit_nat hm_pos hη hrel_le h2U0
    have hentry_z : (35 + 3200 * (relabelSteps x.G x.U : ℤ) + (300 * (U'.card : ℤ) + 350) +
        (sparsifyFuel x.η : ℤ) * (36500 * (x.cCfg.m : ℤ) * ((x.η ^ 2 : ℕ) : ℤ)) +
        (800 * (x.cCfg.m : ℤ) + 500) + 300) ≤
        (sparsifyProgCfg.K₁ : ℤ) * ((x.cCfg.m : ℤ) * ((x.η ^ 4 : ℕ) : ℤ) + 1) := by
      have h1 := Int.ofNat_le.mpr hentry_cred
      change _ ≤ ((sparsifyProgCfg.K₁ * (x.cCfg.m * x.η ^ 4 + 1) : ℕ) : ℤ) at h1
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h1
    -- Main `while soc < thresh` loop
    sep_while
      (fun (s : SparsifyState ℕ ℕ × (ℕ → Option (UFan3 ℕ ℕ)) × DictState) =>
        let (st, idMapCur, dsCur) := s
        ⟨[cH, uH, x.η, eScr, etaScr, x.U.card, x.cCfg.m, x.cCfg.μ, blockSize x.uCfg.μ x.η,
          0, (x.U.card + 99) / 100, (socialUFans x.uCfg.μ x.η st.ufans).card],
         dsCur,
         SparsifyLoopInv x.G x.cCfg.μ x.η x.χ x.U.card st ∧
           st.iters ≤ sparsifyFuel x.η ∧
           DictTag2Empty dsCur ∧
           DictPreservesMeta ds dsCur,
         (((sparsifyFuel x.η - st.iters) * (36500 * x.cCfg.m * x.η ^ 2) +
           (800 * x.cCfg.m + 500) : ℕ) : ℤ),
         [subColoringDS w cH x.cCfg x.G st.coloring dsCur,
          ufan3DS w uH x.uCfg x.G st.ufans idMapCur dsCur,
          Assn.free eScr (7 * x.cCfg.m + 16),
          Assn.free etaScr (sparsifyProgCfg.etaSize x.η)]⟩)
      (fun s => sparsifyFuel x.η - s.1.iters)
      from (st0, idMap', ds_1)
      with ⟨st, idMapCur, dsCur⟩
    · -- Loop body: `(socialUFans uCfg.μ η st.ufans).card < (U.card + 99) / 100`
      have hguard_u : 100 * (socialUFans x.uCfg.μ x.η st.ufans).card < x.U.card := by omega
      have hguard : 100 * (socialUFans x.cCfg.μ x.η st.ufans).card < x.U.card := hμEq ▸ hguard_u
      have hit_lt : st.iters < sparsifyFuel x.η := iters_lt_fuel_of_guard hη1 hinv hguard
      -- Split `eScr` for `spIter` (`3*m + 13` + `4*m + 3`)
      sep_apply (show Assn.free eScr (7 * x.cCfg.m + 16) =
          Assn.free eScr (3 * x.uCfg.m + 13) * Assn.free (eScr + (3 * x.cCfg.m + 13)) (4 * x.cCfg.m + 3) by
        rw [hmEq]; exact free_split_iter eScr x.cCfg.m)
      have hUst_u : IsSeparableUFans x.G x.uCfg.μ st.coloring st.ufans := hμEq ▸ hinv.isSeparable
      have hactst_u : TypesInActive x.uCfg.μ x.η st.ufans := hμEq ▸ hinv.typesInActive
      sep_step from (x.cCfg, x.uCfg, x.G, st.coloring, st.ufans, idMapCur, x.η) with _ hex hds_step
      rcases hex with ⟨choices, hiter_eq⟩
      have hstep_eq := hiter_eq st.iters st.steps
      let st' : SparsifyState ℕ ℕ := sparsifyIter choices x.G x.cCfg.μ x.η st
      have hχ'_eq : χ'_1 = st'.coloring := by
        dsimp only [st']; rw [← hμEq]; exact hstep_eq.1
      have hU'_eq : U'_1 = st'.ufans := by
        dsimp only [st']; rw [← hμEq]; exact hstep_eq.2
      have hinv' : SparsifyLoopInv x.G x.cCfg.μ x.η x.χ x.U.card st' :=
        sparsifyIter_preserves_inv choices hη1 hμ2 hinv hguard
      have hit'_eq : st'.iters = st.iters + 1 := rfl
      have htag2' : DictTag2Empty ds_2 := DictTag2Empty.of_preservesNon01 hds_step hinv_2
      have hmeta' : DictPreservesMeta ds ds_2 := fun k hk =>
        (hds_step k (by omega) (by omega)).trans (hinv_3 k hk)
      -- Restore `eScr` and split for `spCountSocial` (`m + 9 + (6*m + 7)`)
      sep_apply (show Assn.free eScr (3 * x.uCfg.m + 13) *
          Assn.free (eScr + (3 * x.cCfg.m + 13)) (4 * x.cCfg.m + 3) =
          Assn.free eScr x.uCfg.m * Assn.free (eScr + x.cCfg.m) 9 *
          Assn.free (eScr + x.cCfg.m + 9) (6 * x.cCfg.m + 7) by
        rw [hmEq, ← free_split_iter eScr x.cCfg.m, free_split_scan eScr x.cCfg.m])
      have hU'_u : IsSeparableUFans x.G x.uCfg.μ χ'_1 U'_1 := by
        rw [hχ'_eq, hU'_eq, hμEq]; exact hinv'.isSeparable
      have hact'_u : TypesInActive x.uCfg.μ x.η U'_1 := by
        rw [hU'_eq, hμEq]; exact hinv'.typesInActive
      sep_step from (x.uCfg, x.G, χ'_1, U'_1, idMap'_1, ds_2, x.η)
      sep_step
      sep_apply (show Assn.free eScr x.uCfg.m * Assn.free (eScr + x.cCfg.m) 9 *
          Assn.free (eScr + x.cCfg.m + 9) (6 * x.cCfg.m + 7) =
          Assn.free eScr (7 * x.cCfg.m + 16) by
        rw [hmEq]; exact (free_split_scan eScr x.cCfg.m).symm)
      have h2U'_le : 2 * U'_1.card ≤ x.cCfg.m := by
        have := hU'_u.toIsSeparable.two_mul_card_le_edges; omega
      have hbody_cred := sparsify_body_credit_nat hm_pos hη h2U'_le
      have hsub_split : (sparsifyFuel x.η - st.iters) * (36500 * x.cCfg.m * x.η ^ 2) =
          (sparsifyFuel x.η - st'.iters) * (36500 * x.cCfg.m * x.η ^ 2) +
            36500 * x.cCfg.m * x.η ^ 2 := by
        have h1 : sparsifyFuel x.η - st.iters = (sparsifyFuel x.η - st'.iters) + 1 := by omega
        rw [h1, Nat.add_mul, Nat.one_mul]
      have hbody_total :
          36000 * x.uCfg.m * x.η ^ 2 + (300 * U'_1.card + 350) + 100 +
            ((sparsifyFuel x.η - st'.iters) * (36500 * x.cCfg.m * x.η ^ 2) +
              (800 * x.cCfg.m + 500)) ≤
          (sparsifyFuel x.η - st.iters) * (36500 * x.cCfg.m * x.η ^ 2) +
            (800 * x.cCfg.m + 500) := by
        rw [hmEq, hsub_split]
        linarith only [hbody_cred]
      have hbody_z := Int.ofNat_le.mpr hbody_total
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hbody_z
      rw [hχ'_eq, hU'_eq]
      sep_exists (st', idMap'_1, ds_2)
    · -- Loop exit: `¬ ((socialUFans uCfg.μ η st.ufans).card < (U.card + 99) / 100)`
      have hcard_u : x.U.card ≤ 100 * (socialUFans x.uCfg.μ x.η st.ufans).card := by omega
      have hcard : x.U.card ≤ 100 * (socialUFans x.cCfg.μ x.η st.ufans).card := hμEq ▸ hcard_u
      -- Split `eScr` for `spFilterSocial` (`m + 9 + (6*m + 7)`)
      sep_apply (show Assn.free eScr (7 * x.cCfg.m + 16) =
          Assn.free eScr x.uCfg.m * Assn.free (eScr + x.cCfg.m) 9 *
          Assn.free (eScr + x.cCfg.m + 9) (6 * x.cCfg.m + 7) by
        rw [hmEq]; exact free_split_scan eScr x.cCfg.m)
      have hUst_u : IsSeparableUFans x.G x.uCfg.μ st.coloring st.ufans := hμEq ▸ hinv.isSeparable
      have hactst_u : TypesInActive x.uCfg.μ x.η st.ufans := hμEq ▸ hinv.typesInActive
      sep_step from (x.uCfg, x.G, st.coloring, st.ufans, idMapCur, x.η) with hpres_filt
      sep_apply subColoringDS_of_preservesNonPsi hpres_filt
      sep_apply (show Assn.free eScr x.uCfg.m * Assn.free (eScr + x.cCfg.m) 9 *
          Assn.free (eScr + x.cCfg.m + 9) (6 * x.cCfg.m + 7) =
          Assn.free eScr (sparsifyProgCfg.eSize x.cCfg.m) by
        rw [hmEq]; exact (free_split_scan eScr x.cCfg.m).symm)
      have htag2_end : DictTag2Empty ds_2 := DictTag2Empty.of_preservesNonPsi hpres_filt hinv_2
      have hmeta_end : DictPreservesMeta ds ds_2 :=
        hinv_3.trans (DictPreservesMeta.of_preservesNonPsi hpres_filt)
      have hpost_end : SparsifyPost x.G x.cCfg.μ x.χ x.U x.η
          ⟨st.coloring, socialUFans x.uCfg.μ x.η st.ufans,
            fun k => colorPairBlock x.cCfg.μ x.η (k.val + 1),
            sparsifyProgCfg.K₁ * (x.cCfg.m * x.η ^ 4 + 1)⟩ sparsifyProgCfg.K₁ := by
        rw [hμEq]
        exact sparsifyPost_of_loopInv hη hμ hEm hinv hcard
      have h2U_exit : 2 * st.ufans.card ≤ x.cCfg.m := by
        have := hinv.isSeparable.toIsSeparable.two_mul_card_le_edges; omega
      have hexit_cred := sparsify_exit_credit_nat h2U_exit
      sep_run
    · simp only [st0, Nat.sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith only [hentry_z]
    · exact Nat.zero_le _

end VizingDet.Prog
