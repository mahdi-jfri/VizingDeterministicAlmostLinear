module

public import VizingDet.Prog.Main.Cor44Helpers
public import VizingDet.Sec8.Bundle
import Mathlib.Tactic.Linarith

/-!
# Section 8 copy-out and u-fan loader helpers for Phase 2 of Corollary 4.4

Provides the two `O(m')` glue procedures bridging `Cor44CufPhase` and `Extend-Coloring` on Section 8
data structures (`VizingDet/Sec8/`):

* **`subColoringDS_dictOpen`**: one-line separation-logic extraction of `ds (3, 0) = some cfg.dictH`
  from `subColoringDS` without unfolding it inside callers.
* **`subColCopyOut`** / **`subColCopyOutSpec`** / **`subColCopyOut_meetsPriv`**: leaf `O(m')`
  procedure reading `phiArr = mem[cH + 5]` from `subColoringDS` and writing
  `mem[cP + mem[sP + i]] := mem[phiArr + i]` for `i = 0 .. m' - 1` (`writeBackPrefix`).
* **`loadUFans3`** / **`loadUFans3OSpec`** / **`loadUFans3_omeets`**: loops over `cnt` flat
  8-word `UFan3` records in `outBuf` and inserts them into `ufan3DS` via `u3Insert`, producing
  `ufan3DS w uH uCfg G fans.toFinset idMap' ds'` in `≤ 1500 * cnt + 60` oracle steps while
  preserving `DictPreservesNonPsi ds ds'`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.DS9 Vizing.ExtendProg VizingDet VizingDet.Sec8

namespace VizingDet.Prog

/-! ### 1. Pure separation-logic helper for `subColoringDS` and `IsSeparable` -/

/-- Extract `ds (3, 0) = some cfg.dictH` from `subColoringDS` without leaving it unfolded. -/
theorem subColoringDS_dictOpen (w cH : ℕ) (cfg : SubColCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (ds : DictState) :
    subColoringDS w cH cfg G χ ds ≤
      ⌜ds (3, 0) = some cfg.dictH⌝ * subColoringDS w cH cfg G χ ds := by
  rw [subColoringDS_eq]
  refine iSup_le fun uL => iSup_le fun vL => iSup_le fun phiL => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨hG, hS, hW⟩ => ?_
  refine Assn.le_pure_mul hS.dictOpen ?_
  refine Assn.le_iSup_of uL (Assn.le_iSup_of vL (Assn.le_iSup_of phiL ?_))
  exact Assn.le_pure_mul ⟨hG, hS, hW⟩ le_rfl

/-- Any subset of a separable collection is separable. -/
theorem isSeparable_subset {G : EdgeGraph ℕ ℕ} {μ : ℕ} {χ : ℕ → Option ℕ}
    {U₁ U₂ : Finset (UFan3 ℕ ℕ)} (hsub : U₁ ⊆ U₂) (hsep : IsSeparable G μ χ U₂) :
    IsSeparable G μ χ U₁ :=
  ⟨fun f hf => hsep.mem_damaged f (hsub hf),
   fun f₁ hf₁ f₂ hf₂ hne => hsep.edge_disjoint f₁ (hsub hf₁) f₂ (hsub hf₂) hne,
   fun x f₁ hf₁ f₂ hf₂ c hc₁ hc₂ => hsep.color_inj x f₁ (hsub hf₁) f₂ (hsub hf₂) c hc₁ hc₂⟩

/-! ### 2. `subColCopyOut`: write `phiArr` of `subColoringDS` back into global `cP` along `sP` -/

/-- Leaf WordRAM procedure copying `subColoringDS.phiArr[0 .. m' - 1]` back into `cP` along
`sP[0 .. m' - 1]`. -/
wram_def subColCopyOut (cH, sP, m', cP) {
  phiArr := mem[cH + 5]
  i := 0
  while i < m' {
    ge := mem[sP + i]
    c := mem[phiArr + i]
    mem[cP + ge] := c
    i := i + 1
  }
  return 0
}

theorem subColCopyOut_noCalls (g : ℕ) : ¬ subColCopyOut.DirectCalls g := by
  unfold subColCopyOut; simp [Stmt.DirectCalls]

theorem subColCopyOut_noRand : subColCopyOut.NoRand := by
  unfold subColCopyOut; simp [Stmt.NoRand]

/-- Specification of `subColCopyOut`: leaves `subColoringDS` and `sP` unchanged and updates `cP`
to `writeBackPrefix sub χ' col cfg.m`. -/
def subColCopyOutSpec (w : ℕ) :
    Spec (SubColCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState × List ℕ × List ℕ) where
  pre := fun (cfg, G, χ', ds, sub, col) args =>
    ⨆ (cH : ℕ) (sP : ℕ) (cP : ℕ),
      ⌜args = [cH, sP, cfg.m, cP] ∧
        sub.length = cfg.m ∧
        (∀ e ∈ sub, e < col.length) ∧
        cH + 7 ≤ 2 ^ w ∧
        cfg.phiArr + cfg.m ≤ 2 ^ w ∧
        cfg.m + 2 < 2 ^ w ∧
        sP + cfg.m ≤ 2 ^ w ∧
        cP + col.length ≤ 2 ^ w⌝ *
      subColoringDS w cH cfg G χ' ds *
      Assn.list sP sub *
      Assn.list cP col
  post := fun (cfg, G, χ', ds, sub, col) args r =>
    ⨆ (cH : ℕ) (sP : ℕ) (cP : ℕ),
      ⌜args = [cH, sP, cfg.m, cP] ∧ r = 0⌝ *
      subColoringDS w cH cfg G χ' ds *
      Assn.list sP sub *
      Assn.list cP (writeBackPrefix sub χ' col cfg.m)

/-- Explicit step bound for `subColCopyOut`. -/
def subColCopyOutCost (m' : ℕ) : ℕ := 70 * m' + 30

theorem subColCopyOut_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some subColCopyOut) :
    MeetsPriv w p f ((subColCopyOutSpec w).withCost fun x _ => subColCopyOutCost x.1.m) := by
  intro isPriv
  sep_enter ⟨cfg, G, χ', ds, sub, col⟩ with hsub_len hsub_col hcH_fit hphi_fit hm_lt hsP_fit hcP_fit
  sep_apply subColoringDS_eq w cH cfg G χ' ds
  have hG := h; have hS := h_1; have hW := h_2
  have hphi_len : phiL.length = cfg.m := hS.phiL_len
  sep_words
  sep_step
  simp only [SubColCfg.header, List.getElem_cons_succ, List.getElem_cons_zero] at hphiArr
  subst hphiArr
  sep_step
  sep_while (fun q : ℕ × ℕ × ℕ =>
    ⟨[cH, sP, cfg.m, cP, cfg.phiArr, q.1, q.2.1, q.2.2], (),
      q.1 ≤ cfg.m,
      70 * (cfg.m - q.1) + 15,
      [Assn.list cH cfg.header, Assn.list cfg.uArr uL, Assn.list cfg.vArr vL,
       Assn.list cfg.phiArr phiL, Assn.list sP sub,
       Assn.list cP (writeBackPrefix sub χ' col q.1)]⟩)
    (fun q => cfg.m - q.1) from (0, 0, 0) with ⟨i, ge0, c0⟩
  · have hge_lt : sub[i]'(by omega) < (writeBackPrefix sub χ' col i).length := by
      rw [writeBackPrefix_length]
      exact hsub_col _ (List.getElem_mem (by omega))
    have hphi_eq : phiL[i]'(by omega) = (χ' i).getD 0 := by
      have := hS.phiL_eq i (by omega)
      rw [List.getD_eq_getElem _ _ (by omega)] at this
      exact this
    have hsub_get : sub.getD i 0 = sub[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    sep_run
    rw [writeBackPrefix, hsub_get, hphi_eq]
  · have hi_eq : i = cfg.m := by omega
    subst hi_eq
    sep_apply subColoringDS_intro hG hS hW
    sep_run
  · unfold subColCopyOutCost; omega

/-! ### 3. `loadUFans3`: insert `cnt` flat `UFan3` records from `outBuf` into `ufan3DS` -/

/-- WordRAM procedure loading `cnt` flat 8-word `UFan3` records from `outBuf[0 .. 8 * cnt - 1]`
into an initially empty `ufan3DS` via `u3Insert`. -/
wram_def loadUFans3 (fU3Ins : ℕ) (cH, uH, outBuf, cnt) {
  i := 0
  while i < cnt {
    base := 8 * i
    u := mem[outBuf + base]
    v := mem[outBuf + base + 1]
    wv := mem[outBuf + base + 2]
    e1 := mem[outBuf + base + 3]
    e2 := mem[outBuf + base + 4]
    cu := mem[outBuf + base + 5]
    cv := mem[outBuf + base + 6]
    cw := mem[outBuf + base + 7]
    r := fU3Ins(cH, uH, u, v, wv, e1, e2, cu, cv, cw)
    i := i + 1
  }
  return 0
}

theorem loadUFans3_noRand (fU3Ins : ℕ) : (loadUFans3 fU3Ins).NoRand := by
  unfold loadUFans3; simp [Stmt.NoRand]

/-- Specification of `loadUFans3`: inserts all `fans` from `ufan3Buf m' fans` into an initially
empty `ufan3DS`, leaving `outBuf` and `subColoringDS` unchanged and preserving
`DictPreservesNonPsi ds ds'`. -/
def loadUFans3OSpec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      List (UFan3 ℕ ℕ)) where
  pre := fun (cCfg, uCfg, G, χ, fans) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, outBuf, fans.length] ∧
        uCfg.n = cCfg.n ∧ uCfg.m = cCfg.m ∧ uCfg.μ = cCfg.μ ∧
        uCfg.dictH = cCfg.dictH ∧ uCfg.dictK = cCfg.dictK ∧
        fans.length ≤ cCfg.m ∧
        IsSeparable G cCfg.μ χ fans.toFinset ∧
        8 * cCfg.m + 16 < 2 ^ w ∧
        outBuf + 8 * cCfg.m ≤ 2 ^ w⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G ∅ (fun _ => none) ds *
      Assn.list outBuf (ufan3Buf cCfg.m fans)
  post := fun (cCfg, uCfg, G, χ, fans) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (outBuf : ℕ) (idMap' : ℕ → Option (UFan3 ℕ ℕ)),
      ⌜args = [cH, uH, outBuf, fans.length] ∧
        r = 0 ∧
        DictPreservesNonPsi ds ds'⌝ *
      subColoringDS w cH cCfg G χ ds' *
      ufan3DS w uH uCfg G fans.toFinset idMap' ds' *
      Assn.list outBuf (ufan3Buf cCfg.m fans)

/-- Explicit step bound for `loadUFans3`. -/
def loadUFans3Cost (cnt : ℕ) : ℕ := 1500 * cnt + 40

private theorem take_succ_toFinset {α : Type*} [DecidableEq α] (l : List α) {i : ℕ}
    (hi : i < l.length) :
    (l.take (i + 1)).toFinset = insert (l[i]'hi) (l.take i).toFinset := by
  ext x
  simp only [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
    Finset.mem_insert, Finset.notMem_empty, or_false]
  tauto

private theorem take_toFinset_subset {α : Type*} [DecidableEq α] (l : List α) (i : ℕ) :
    (l.take i).toFinset ⊆ l.toFinset := fun _ hx =>
  List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))

theorem loadUFans3_omeets {w : ℕ} {dp : RDictProcs} {p : Program} {f fU3Ins : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (loadUFans3 fU3Ins))
    (isPriv : ℕ → Bool)
    (hU3Ins : OMeets (rdictOracle w dp isPriv) w p fU3Ins
      ((u3InsertSpec w).withCost fun _ _ => 1350)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((loadUFans3OSpec w).withCost fun x _ => loadUFans3Cost x.2.2.2.2.length) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, fans⟩ with
    hun hum huμ hudh hudk hfans_le hsep h8m hout_fit
  have hbuf_len : (ufan3Buf cCfg.m fans).length = 8 * cCfg.m := ufan3Buf_length hfans_le
  sep_words
  sep_step
  sep_while (fun q : ℕ × (ℕ → Option (UFan3 ℕ ℕ)) × DictState ×
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    let i := q.1
    let idMap := q.2.1
    let dsCur := q.2.2.1
    let r := q.2.2.2
    ⟨[cH, uH, outBuf, fans.length, i, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1,
        r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2.1,
        r.2.2.2.2.2.2.2.2.2],
      dsCur,
      i ≤ fans.length ∧ DictPreservesNonPsi ds dsCur,
      1500 * (fans.length - i) + 20,
      [subColoringDS w cH cCfg G χ dsCur,
       ufan3DS w uH uCfg G (fans.take i).toFinset idMap dsCur,
       Assn.list outBuf (ufan3Buf cCfg.m fans)]⟩)
    (fun q => fans.length - q.1)
    from (0, (fun _ => none), ds, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨i, idMap, dsCur, b0, u0, v0, w0, e10, e20, cu0, cv0, cw0, r0⟩
  · have hget : ∀ j (hj : j < 8), (ufan3Buf cCfg.m fans)[8 * i + j]'(by omega) =
        (ufan3FlatRec (fans[i]'(by omega))).getD j 0 := fun j hj => by
      have := ufan3Buf_getD_rec (m' := cCfg.m) (fans := fans) (i := i) (j := j) (by omega) hj
      rw [List.getD_eq_getElem _ _ (by omega)] at this
      exact this
    have hsep_i : IsSeparable G cCfg.μ χ (fans.take i).toFinset :=
      isSeparable_subset (take_toFinset_subset fans i) hsep
    have hsep_next : IsSeparable G cCfg.μ χ (insert (fans[i]'(by omega)) (fans.take i).toFinset) := by
      rw [← take_succ_toFinset fans (by omega)]
      exact isSeparable_subset (take_toFinset_subset fans (i + 1)) hsep
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step from (cCfg, uCfg, G, χ, (fans.take i).toFinset, idMap) with hpres_step hins_res _ _
    have hf_eq : (⟨u, v, wv, e1, e2, cu, cv, cw⟩ : UFan3 ℕ ℕ) = fans[i]'(by omega) := by
      have h0 : u = (fans[i]'(by omega)).center := by simpa [ufan3FlatRec, hu] using hget 0 (by omega)
      have h1 : v = (fans[i]'(by omega)).leaf₁ := by simpa [ufan3FlatRec, hv] using hget 1 (by omega)
      have h2 : wv = (fans[i]'(by omega)).leaf₂ := by simpa [ufan3FlatRec, hwv] using hget 2 (by omega)
      have h3 : e1 = (fans[i]'(by omega)).edge₁ := by simpa [ufan3FlatRec, he1] using hget 3 (by omega)
      have h4 : e2 = (fans[i]'(by omega)).edge₂ := by simpa [ufan3FlatRec, he2] using hget 4 (by omega)
      have h5 : cu = (fans[i]'(by omega)).colorCenter := by simpa [ufan3FlatRec, hcu] using hget 5 (by omega)
      have h6 : cv = (fans[i]'(by omega)).colorLeaf₁ := by simpa [ufan3FlatRec, hcv] using hget 6 (by omega)
      have h7 : cw = (fans[i]'(by omega)).colorLeaf₂ := by simpa [ufan3FlatRec, hcw] using hget 7 (by omega)
      cases hfi : fans[i]'(by omega)
      simp only [hfi] at h0 h1 h2 h3 h4 h5 h6 h7
      simp only [h0, h1, h2, h3, h4, h5, h6, h7]
    have hU'_eq : U' = (fans.take (i + 1)).toFinset := by
      rw [hf_eq] at hins_res
      have hsome := hins_res.1 hsep_next
      split_ifs at hsome with hr0
      exact (Option.some.inj hsome).trans (take_succ_toFinset fans (by omega)).symm
    subst hU'_eq
    have hpres_next : DictPreservesNonPsi ds ds_1 := hinv_1.trans hpres_step
    sep_run
  · have hi_eq : i = fans.length := by omega
    subst hi_eq
    have htake : (fans.take fans.length).toFinset = fans.toFinset := by simp
    rw [htake]
    sep_run
  · unfold loadUFans3Cost; omega

end VizingDet.Prog
