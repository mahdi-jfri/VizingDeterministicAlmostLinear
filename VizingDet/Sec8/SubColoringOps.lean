module

public import VizingDet.Sec8.SubColoringDef
public import WordRAM.Syntax

/-!
# Section 8 `SubColoringDS` query and update operations

Implements and verifies all `O(1)`-oracle-time operations on `SubColoringDS` (`ds.tex`,
"Implementing an Edge Coloring"):

* `subColGet (cH, e)` — reads `φ(e)` (`0` for `none`, `c` for `some c`) in `O(1)` (`MeetsPriv`).
* `subColOtherEnd (cH, e, x)` — returns the other endpoint of edge `e` from `x` in `O(1)`
  (`MeetsPriv`).
* `subColCheckEnds (cH, e, u, v)` — tests whether `G.ends e = s(u, v)` in `O(1)` (`MeetsPriv`).
* `subColEdgeOfColor (fLookup) (cH, u, c)` — queries `φ'_u(c)` via `rdictLookup(D, 4 * u, c)` in
  `O(1)` oracle time (`OMeets`, 1 dictionary lookup).
* `subColUncolorEdge (fDictDel) (cH, e)` — uncolors a colored edge `e` in `O(1)` oracle time
  (`OMeets`, 2 dictionary deletes), preserving all non-`φ'` dictionary keys.
* `subColColorEdge (fDictIns) (cH, e, cNew)` — colors an uncolored edge `e` with
  `cNew ∈ miss_χ(u) ∩ miss_χ(v)` in `O(1)` oracle time (`OMeets`, 2 dictionary inserts).
* `subColSet (fGet fUncolor fColor) (cH, e, cNew)` — general color update `χ(e) ← cNew`
  (`0` = uncolor, `1..μ` = color) in `O(1)` oracle time (`OMeets`, ≤ 4 dictionary calls),
  returning the previous color `(χ e).getD 0`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9

namespace VizingDet.Sec8

/-! ### `subColGet`: read edge color `φ(e)` -/

/-- Read `φ(e)` (`0` if uncolored, `c` if colored `some c`) in `O(1)` time. -/
wram_def subColGet (cH, e) {
  phiArr := mem[cH + 5]
  return mem[phiArr + e]
}

/-- Specification of `subColGet`: returns `(χ e).getD 0` for `e < cfg.m`. -/
def subColGetSpec (w : ℕ) :
    Spec (SubColCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState) where
  pre := fun (cfg, G, χ, ds) args => ⨆ (cH : ℕ) (e : ℕ),
    ⌜args = [cH, e] ∧ e < cfg.m⌝ * subColoringDS w cH cfg G χ ds
  post := fun (cfg, G, χ, ds) args v => ⨆ (cH : ℕ) (e : ℕ),
    ⌜args = [cH, e] ∧ v = (χ e).getD 0 ∧
      (v = 0 ↔ χ e = none) ∧ (∀ c, 1 ≤ c → (v = c ↔ χ e = some c))⌝ *
    subColoringDS w cH cfg G χ ds

theorem subColGet_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 6 < 2 ^ w)
    (hp : p.procs[f]? = some subColGet) :
    MeetsPriv w p f ((subColGetSpec w).withCost fun _ _ => 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, χ, ds⟩ with he
  sep_words
  sep_apply subColoringDS_eq w cH cfg G χ ds
  have hpl := h_1.phiL_len
  have hpe : phiL[e]'(by wr_omega) = (χ e).getD 0 := by
    have := h_1.phiL_eq e he; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hne0 : ∀ c, χ e = some c → 1 ≤ c := fun c hc =>
    (h_1.proper.color_bounds (h.edges_eq ▸ Finset.mem_range.mpr he) hc).1
  sep_step
  dsimp [SubColCfg.header] at hphiArr; subst hphiArr
  sep_run
  sep_apply subColoringDS_intro h h_1 h_2
  sep_entail
  · rw [hpe]
    rcases Option.eq_none_or_eq_some (χ e) with h0 | ⟨c, hc⟩
    · simp [h0]
    · have := hne0 c hc; simp [hc]; omega
  · intro c hc
    rw [hpe]
    rcases Option.eq_none_or_eq_some (χ e) with h0 | ⟨c', hc'⟩
    · simp [h0]; omega
    · simp [hc', eq_comm]

/-! ### `subColOtherEnd`: other endpoint of an edge -/

/-- Given edge `e` incident to vertex `x`, return its other endpoint `y` in `O(1)` time. -/
wram_def subColOtherEnd (cH, e, x) {
  uArr := mem[cH + 3]
  vArr := mem[cH + 4]
  u := mem[uArr + e]
  v := mem[vArr + e]
  if u == x {
    return v
  } else {
    return u
  }
}

/-- Specification of `subColOtherEnd`: given `e < cfg.m` and `x ∈ G.ends e`, returns `y` with
`G.ends e = s(x, y)` (and `y < cfg.n`, `y ≠ x`). -/
def subColOtherEndSpec (w : ℕ) :
    Spec (SubColCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState) where
  pre := fun (cfg, G, χ, ds) args => ⨆ (cH : ℕ) (e : ℕ) (x : ℕ),
    ⌜args = [cH, e, x] ∧ e < cfg.m ∧ x ∈ G.ends e⌝ * subColoringDS w cH cfg G χ ds
  post := fun (cfg, G, χ, ds) args y => ⨆ (cH : ℕ) (e : ℕ) (x : ℕ),
    ⌜args = [cH, e, x] ∧ G.ends e = s(x, y) ∧ y < cfg.n ∧ y ≠ x⌝ *
    subColoringDS w cH cfg G χ ds

theorem subColOtherEnd_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 6 < 2 ^ w)
    (hp : p.procs[f]? = some subColOtherEnd) :
    MeetsPriv w p f ((subColOtherEndSpec w).withCost fun _ _ => 55) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, χ, ds⟩ with he hx
  sep_words
  sep_apply subColoringDS_eq w cH cfg G χ ds
  have hul := h.uL_len; have hvl := h.vL_len
  obtain ⟨hu_lt, hv_lt, hends⟩ := h.ends_eq e he
  have hue : uL[e]'(by wr_omega) = uL.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hve : vL[e]'(by wr_omega) = vL.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have huv_ne : uL.getD e 0 ≠ vL.getD e 0 :=
    G.ne_of_ends_eq (h.edges_eq ▸ Finset.mem_range.mpr he) hends
  have hx_mem : x = uL.getD e 0 ∨ x = vL.getD e 0 := by rwa [hends, Sym2.mem_iff] at hx
  sep_step; dsimp [SubColCfg.header] at huArr; subst huArr
  sep_step; dsimp [SubColCfg.header] at hvArr; subst hvArr
  sep_step; sep_step; sep_step
  · sep_apply subColoringDS_intro h h_1 h_2
    sep_run
    rw [hends, hve, ← hue, hcond]
  · have hxv : x = vL.getD e 0 := hx_mem.resolve_left fun h' => hcond (hue.trans h'.symm)
    sep_apply subColoringDS_intro h h_1 h_2
    sep_run
    rw [hends, hue, hxv, Sym2.eq_swap]

/-! ### `subColCheckEnds`: check whether `G.ends e = s(u, v)` -/

/-- Return `1` iff edge `e < m` has endpoints `{u, v}`, else `0` (`O(1)`). -/
wram_def subColCheckEnds (cH, e, u, v) {
  uArr := mem[cH + 3]
  vArr := mem[cH + 4]
  eu := mem[uArr + e]
  ev := mem[vArr + e]
  if eu == u {
    if ev == v {
      return 1
    } else {
      return 0
    }
  } else {
    if eu == v {
      if ev == u {
        return 1
      } else {
        return 0
      }
    } else {
      return 0
    }
  }
}

/-- Specification of `subColCheckEnds`. -/
def subColCheckEndsSpec (w : ℕ) :
    Spec (SubColCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState) where
  pre := fun (cfg, G, χ, ds) args => ⨆ (cH : ℕ) (e : ℕ) (u : ℕ) (v : ℕ),
    ⌜args = [cH, e, u, v] ∧ e < cfg.m⌝ * subColoringDS w cH cfg G χ ds
  post := fun (cfg, G, χ, ds) args r => ⨆ (cH : ℕ) (e : ℕ) (u : ℕ) (v : ℕ),
    ⌜args = [cH, e, u, v] ∧ (r = 1 ↔ G.ends e = s(u, v)) ∧ (r = 0 ∨ r = 1)⌝ *
    subColoringDS w cH cfg G χ ds

theorem subColCheckEnds_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 6 < 2 ^ w)
    (hp : p.procs[f]? = some subColCheckEnds) :
    MeetsPriv w p f ((subColCheckEndsSpec w).withCost fun _ _ => 65) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, χ, ds⟩ with he
  sep_words
  sep_apply subColoringDS_eq w cH cfg G χ ds
  have hul := h.uL_len; have hvl := h.vL_len
  obtain ⟨_, _, hends⟩ := h.ends_eq e he
  have hue : uL[e]'(by wr_omega) = uL.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hve : vL[e]'(by wr_omega) = vL.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  sep_step; dsimp [SubColCfg.header] at huArr; subst huArr
  sep_step; dsimp [SubColCfg.header] at hvArr; subst hvArr
  sep_step; sep_step; sep_step
  · sep_step
    · sep_apply subColoringDS_intro h h_1 h_2
      sep_run
      rw [hends, ← hue, ← hve, hcond, hcond_1]; simp
    · sep_apply subColoringDS_intro h h_1 h_2
      sep_run
      simp only [Nat.zero_ne_one, false_iff]
      intro hEq
      rw [hends, ← hue, ← hve, hcond, Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, hEq2⟩ | ⟨hEq1, hEq2⟩
      · exact hcond_1 hEq2
      · exact hcond_1 (hEq2.trans hEq1)
  · sep_step
    · sep_step
      · sep_apply subColoringDS_intro h h_1 h_2
        sep_run
        rw [hends, ← hue, ← hve, hcond_1, hcond_2, Sym2.eq_swap]; simp
      · sep_apply subColoringDS_intro h h_1 h_2
        sep_run
        simp only [Nat.zero_ne_one, false_iff]
        intro hEq
        rw [hends, ← hue, ← hve, hcond_1, Sym2.eq_iff] at hEq
        rcases hEq with ⟨hEq1, _⟩ | ⟨_, hEq2⟩
        · exact hcond (hcond_1.trans hEq1)
        · exact hcond_2 hEq2
    · sep_apply subColoringDS_intro h h_1 h_2
      sep_run
      simp only [Nat.zero_ne_one, false_iff]
      intro hEq
      rw [hends, ← hue, ← hve, Sym2.eq_iff] at hEq
      rcases hEq with ⟨hEq1, _⟩ | ⟨hEq1, _⟩
      · exact hcond hEq1
      · exact hcond_1 hEq1

/-! ### `subColEdgeOfColor`: query `φ'_u(c)` via `rdictLookup` -/

/-- Query `φ'_u(c)` in `O(1)` oracle time via `rdictLookup(D, 4 * u, c)`.
Returns `e + 1` if edge `e` incident to `u` has color `c`, or `0` if `c` is missing at `u`. -/
wram_def subColEdgeOfColor (fLookup : ℕ) (cH, u, c) {
  D := mem[cH + 6]
  k1 := 4 * u
  r := fLookup(D, k1, c)
  return r
}

/-- Specification of `subColEdgeOfColor`: returns `e + 1` iff
`e ∈ G.edges ∧ u ∈ G.ends e ∧ χ e = some c`, and `0` iff `c ∈ G.miss cfg.μ χ u`
(for `1 ≤ c ≤ cfg.μ`). -/
def subColEdgeOfColorSpec (w : ℕ) :
    OSpec DictState (SubColCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ)) where
  pre := fun (cfg, G, χ) args ds => ⨆ (cH : ℕ) (u : ℕ) (c : ℕ),
    ⌜args = [cH, u, c] ∧ u < cfg.n ∧ 1 ≤ c ∧ c ≤ cfg.μ⌝ * subColoringDS w cH cfg G χ ds
  post := fun (cfg, G, χ) args ds r ds' => ⨆ (cH : ℕ) (u : ℕ) (c : ℕ),
    ⌜args = [cH, u, c] ∧ ds' = ds ∧
      (r = 0 ↔ c ∈ G.miss cfg.μ χ u) ∧
      (∀ e, r = e + 1 ↔ e ∈ G.edges ∧ u ∈ G.ends e ∧ χ e = some c)⌝ *
    subColoringDS w cH cfg G χ ds

theorem subColEdgeOfColor_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ} (hw : 6 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (subColEdgeOfColor dp.fLookup)) :
    ∀ isPriv, OMeets (rdictOracle w dp isPriv) w p f
      ((subColEdgeOfColorSpec w).withCost fun _ _ => 45) := by
  intro isPriv
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hLookup := rdictLookup_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨cfg, G, χ⟩ with hu hc1 hc2
  sep_words
  sep_apply subColoringDS_eq w cH cfg G χ ds
  have hk1_lt : 4 * u < 2 ^ w := by have := h_2.key_lt; wr_omega
  have hval_lt : ∀ v, ds (keyPhi u c) = some v → v + 1 < 2 ^ w := by
    intro v hv
    have he := (h_1.phiDict u c).1 v hv
    have hlt : v < cfg.m := Finset.mem_range.mp (h.edges_eq ▸ he.1)
    have := h_2.m_lt; wr_omega
  have hdictOpen : ds (3, 0) = some cfg.dictH := h_1.dictOpen
  have htag0 : (4 * u) % 4 < 3 := by omega
  sep_step; dsimp [SubColCfg.header] at hD; subst hD
  sep_step
  sep_step from (cfg.dictH, 4 * u, c) with hr_none hr_some
  sep_apply subColoringDS_intro h h_1 h_2
  sep_run
  · rw [hr_none, EdgeGraph.mem_miss]
    constructor
    · intro hnone
      exact ⟨⟨hc1, hc2⟩, (h_1.phiDict u c).2 hnone⟩
    · rintro ⟨_, hall⟩
      cases hget : ds (keyPhi u c) with
      | none => exact hget
      | some e =>
        obtain ⟨heE, hue, hce⟩ := (h_1.phiDict u c).1 e hget
        exact absurd hce (hall e heE hue)
  · intro e
    rw [hr_some e]
    constructor
    · exact (h_1.phiDict u c).1 e
    · rintro ⟨heE, hue, hce⟩
      cases hget : ds (keyPhi u c) with
      | none => exact absurd hce ((h_1.phiDict u c).2 hget e heE hue)
      | some e' =>
        obtain ⟨he'E, hue', hce'⟩ := (h_1.phiDict u c).1 e' hget
        have heq : e' = e := h_1.proper.eq_of_mem_ends_color he'E heE hue' hue hce' hce
        exact heq ▸ hget

/-! ### `subColUncolorEdge`: uncolor a colored edge in `O(1)` oracle time -/

/-- Uncolor edge `e` (precondition: `χ e ≠ none`) in `O(1)` oracle time (2 dictionary deletes). -/
wram_def subColUncolorEdge (fDictDel : ℕ) (cH, e) {
  phiArr := mem[cH + 5]
  cOld := mem[phiArr + e]
  mem[phiArr + e] := 0
  uArr := mem[cH + 3]
  vArr := mem[cH + 4]
  u := mem[uArr + e]
  v := mem[vArr + e]
  D := mem[cH + 6]
  ku := 4 * u
  kv := 4 * v
  r := fDictDel(D, ku, cOld)
  r := fDictDel(D, kv, cOld)
  return cOld
}

/-- Specification of `subColUncolorEdge`: uncolors a currently colored edge `e`, preserving
`subColoringDS` and all non-`φ'` dictionary keys, and returning the old color `cOld`. -/
def subColUncolorEdgeSpec (w : ℕ) :
    OSpec DictState (SubColCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ)) where
  pre := fun (cfg, G, χ) args ds => ⨆ (cH : ℕ) (e : ℕ),
    ⌜args = [cH, e] ∧ e < cfg.m ∧ χ e ≠ none⌝ * subColoringDS w cH cfg G χ ds
  post := fun (cfg, G, χ) args ds r ds' => ⨆ (cH : ℕ) (e : ℕ),
    ⌜args = [cH, e] ∧ r = (χ e).getD 0 ∧ DictPreservesNonPhi ds ds'⌝ *
    subColoringDS w cH cfg G (Function.update χ e none) ds'

theorem subColUncolorEdge_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ} (hw : 6 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (subColUncolorEdge dp.fDelete)) :
    ∀ isPriv, OMeets (rdictOracle w dp isPriv) w p f
      ((subColUncolorEdgeSpec w).withCost fun _ _ => 160) := by
  intro isPriv
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hDel := rdictDelete_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨cfg, G, χ⟩ with he hne
  sep_words
  sep_apply subColoringDS_eq w cH cfg G χ ds
  have hG : SubColGraphInv cfg G uL vL := h
  have hS : SubColStateInv cfg G χ phiL ds := h_1
  have hW : SubColWordOk w cfg := h_2
  obtain ⟨cOld, hce⟩ := Option.ne_none_iff_exists'.mp hne
  have heE : e ∈ G.edges := hG.edges_eq ▸ Finset.mem_range.mpr he
  have hpl := hS.phiL_len; have hul := hG.uL_len; have hvl := hG.vL_len
  obtain ⟨hu_lt, hv_lt, hends⟩ := hG.ends_eq e he
  have hpe : phiL[e]'(by wr_omega) = cOld := by
    have := hS.phiL_eq e he; rw [List.getD_eq_getElem _ _ (by wr_omega), hce] at this; exact this
  have hue : uL[e]'(by wr_omega) = uL.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hve : vL[e]'(by wr_omega) = vL.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hku_lt : 4 * uL[e]'(by wr_omega) < 2 ^ w := by have := hW.key_lt; rw [hue]; wr_omega
  have hkv_lt : 4 * vL[e]'(by wr_omega) < 2 ^ w := by have := hW.key_lt; rw [hve]; wr_omega
  have hdictOpen : ds (3, 0) = some cfg.dictH := hS.dictOpen
  have htag_u : (4 * uL[e]'(by wr_omega)) % 4 < 3 := by omega
  have htag_v : (4 * vL[e]'(by wr_omega)) % 4 < 3 := by omega
  sep_step; dsimp [SubColCfg.header] at hphiArr; subst hphiArr
  sep_step; sep_step
  sep_step; dsimp [SubColCfg.header] at huArr; subst huArr
  sep_step; dsimp [SubColCfg.header] at hvArr; subst hvArr
  sep_step; sep_step
  sep_step; dsimp [SubColCfg.header] at hD; subst hD
  sep_step; sep_step
  sep_step from (cfg.dictH, 4 * uL[e]'(by wr_omega), phiL[e]'(by wr_omega))
  have hpres1 : DictPreservesNonPhi ds (Function.update ds (4 * uL[e]'(by wr_omega), phiL[e]'(by wr_omega)) none) :=
    DictPreservesNonPhi.update_keyPhi ds (uL[e]'(by wr_omega)) (phiL[e]'(by wr_omega)) none
  have hopen1 : Function.update ds (4 * uL[e]'(by wr_omega), phiL[e]'(by wr_omega)) none (3, 0) = some cfg.dictH :=
    hpres1.eq_dictHandle.trans hdictOpen
  sep_step from (cfg.dictH, 4 * vL[e]'(by wr_omega), phiL[e]'(by wr_omega))
  let ds' := Function.update
    (Function.update ds (4 * uL[e]'(by wr_omega), phiL[e]'(by wr_omega)) none)
    (4 * vL[e]'(by wr_omega), phiL[e]'(by wr_omega)) none
  have hpres2 : DictPreservesNonPhi
      (Function.update ds (4 * uL[e]'(by wr_omega), phiL[e]'(by wr_omega)) none) ds' :=
    DictPreservesNonPhi.update_keyPhi _ (vL[e]'(by wr_omega)) (phiL[e]'(by wr_omega)) none
  have hpres : DictPreservesNonPhi ds ds' := hpres1.trans hpres2
  have hS' : SubColStateInv cfg G (Function.update χ e none) (phiL.set e 0) ds' := by
    refine ⟨hS.proper.update_none e, by simp [hpl], ?_, ?_,
      hpres.eq_dictHandle.trans hS.dictOpen, hpres.eq_dictCap.trans hS.dictCap, hS.dictCap_ge,
      hS.dictColorsFit.of_preservesNonPhi hpres, hS.dictKeysFit.of_preservesNonPhi hpres⟩
    · intro j hj
      rw [List.getD_eq_getElem _ _ (by simp [hpl]; omega), List.getElem_set]
      by_cases hje : e = j
      · subst hje; simp
      · simp only [hje, ↓reduceIte, Function.update_of_ne (Ne.symm hje)]
        have := hS.phiL_eq j hj; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    · have hphi' := hS.phiDict.update_none hS.proper heE hends hce
      simpa only [ds', hue, hve, hpe, keyPhi] using hphi'
  sep_apply subColoringDS_intro hG hS' hW
  sep_run

/-! ### `subColColorEdge`: color an uncolored edge in `O(1)` oracle time -/

/-- Color an uncolored edge `e` with `cNew ∈ miss_χ(u) ∩ miss_χ(v)` in `O(1)` oracle time
(2 dictionary inserts). -/
wram_def subColColorEdge (fDictIns : ℕ) (cH, e, cNew) {
  phiArr := mem[cH + 5]
  mem[phiArr + e] := cNew
  uArr := mem[cH + 3]
  vArr := mem[cH + 4]
  u := mem[uArr + e]
  v := mem[vArr + e]
  D := mem[cH + 6]
  ku := 4 * u
  kv := 4 * v
  r := fDictIns(D, ku, cNew, e)
  r := fDictIns(D, kv, cNew, e)
  return 0
}

/-- Specification of `subColColorEdge`: colors an uncolored edge `e` (`χ e = none`) with
`cNew ∈ [1, cfg.μ]` missing at both endpoints of `e`, preserving `subColoringDS` and all non-`φ'`
dictionary keys. -/
def subColColorEdgeSpec (w : ℕ) :
    OSpec DictState (SubColCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ)) where
  pre := fun (cfg, G, χ) args ds => ⨆ (cH : ℕ) (e : ℕ) (cNew : ℕ),
    ⌜args = [cH, e, cNew] ∧ e < cfg.m ∧ χ e = none ∧
      1 ≤ cNew ∧ cNew ≤ cfg.μ ∧ ∀ z ∈ G.ends e, cNew ∈ G.miss cfg.μ χ z⌝ *
    subColoringDS w cH cfg G χ ds
  post := fun (cfg, G, χ) args ds r ds' => ⨆ (cH : ℕ) (e : ℕ) (cNew : ℕ),
    ⌜args = [cH, e, cNew] ∧ r = 0 ∧ DictPreservesNonPhi ds ds'⌝ *
    subColoringDS w cH cfg G (Function.update χ e (some cNew)) ds'

theorem subColColorEdge_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ} (hw : 6 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (subColColorEdge dp.fInsert)) :
    ∀ isPriv, OMeets (rdictOracle w dp isPriv) w p f
      ((subColColorEdgeSpec w).withCost fun _ _ => 165) := by
  intro isPriv
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hIns := rdictInsert_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨cfg, G, χ⟩ with he hnone hc1 hc2 hmiss
  sep_words
  sep_apply subColoringDS_eq w cH cfg G χ ds
  have hG : SubColGraphInv cfg G uL vL := h
  have hS : SubColStateInv cfg G χ phiL ds := h_1
  have hW : SubColWordOk w cfg := h_2
  have heE : e ∈ G.edges := hG.edges_eq ▸ Finset.mem_range.mpr he
  have hpl := hS.phiL_len; have hul := hG.uL_len; have hvl := hG.vL_len
  obtain ⟨hu_lt, hv_lt, hends⟩ := hG.ends_eq e he
  have hue : uL[e]'(by wr_omega) = uL.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hve : vL[e]'(by wr_omega) = vL.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hku_lt : 4 * uL[e]'(by wr_omega) < 2 ^ w := by have := hW.key_lt; rw [hue]; wr_omega
  have hkv_lt : 4 * vL[e]'(by wr_omega) < 2 ^ w := by have := hW.key_lt; rw [hve]; wr_omega
  have hdictOpen : ds (3, 0) = some cfg.dictH := hS.dictOpen
  have hdictCap : ds (3, 1) = some cfg.dictK := hS.dictCap
  have htag_u : (4 * uL[e]'(by wr_omega)) % 4 < 3 := by omega
  have htag_v : (4 * vL[e]'(by wr_omega)) % 4 < 3 := by omega
  have hcr : ColorInRange ds cNew := hS.dictColorsFit.colorInRange_of_le hc2
  have hkr_u : KeyInRange ds (4 * uL[e]'(by wr_omega)) :=
    hS.dictKeysFit.keyInRange_four_mul (by rw [hue]; exact hu_lt)
  let χ' := Function.update χ e (some cNew)
  have hdom0 : ∀ x c', ds (keyPhi x c') ≠ none → ∃ e' < cfg.m, x ∈ G.ends e' ∧ χ' e' = some c' := by
    intro x c' hne'
    obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.mp hne'
    obtain ⟨he'E, hxe', hce'⟩ := (hS.phiDict x c').1 e' he'
    have hne_ee' : e' ≠ e := fun heq => by subst heq; rw [hnone] at hce'; cases hce'
    exact ⟨e', Finset.mem_range.mp (hG.edges_eq ▸ he'E), hxe', by simp [χ', hne_ee', hce']⟩
  have hlive1 : LiveTagCardLe (Function.update ds (4 * uL[e]'(by wr_omega), cNew) (some e)) 0 (cfg.dictK / 8) :=
    subCol_liveTag0_after_insert hG hS.dictCap_ge he
      (by rw [hends, hue]; exact Sym2.mem_mk_left _ _) (by simp [χ']) hdom0
  have hlive1' : ∃ K, ds (3, 1) = some K ∧
      LiveTagCardLe (Function.update ds (4 * uL[e]'(by wr_omega), cNew) (some e))
        (4 * uL[e]'(by wr_omega) % 4) (K / 8) :=
    ⟨cfg.dictK, hdictCap, by simpa using hlive1⟩
  sep_step; dsimp [SubColCfg.header] at hphiArr; subst hphiArr
  sep_step
  sep_step; dsimp [SubColCfg.header] at huArr; subst huArr
  sep_step; dsimp [SubColCfg.header] at hvArr; subst hvArr
  sep_step; sep_step
  sep_step; dsimp [SubColCfg.header] at hD; subst hD
  sep_step; sep_step
  sep_step from (cfg.dictH, 4 * uL[e]'(by wr_omega), cNew, e)
  let ds1 := Function.update ds (4 * uL[e]'(by wr_omega), cNew) (some e)
  have hpres1 : DictPreservesNonPhi ds ds1 :=
    DictPreservesNonPhi.update_keyPhi ds (uL[e]'(by wr_omega)) cNew (some e)
  have hopen1 : ds1 (3, 0) = some cfg.dictH := hpres1.eq_dictHandle.trans hdictOpen
  have hcap1 : ds1 (3, 1) = some cfg.dictK := hpres1.eq_dictCap.trans hdictCap
  have hcr1 : ColorInRange ds1 cNew :=
    (hS.dictColorsFit.of_preservesNonPhi hpres1).colorInRange_of_le hc2
  have hkr_v : KeyInRange ds1 (4 * vL[e]'(by wr_omega)) :=
    (hS.dictKeysFit.of_preservesNonPhi hpres1).keyInRange_four_mul (by rw [hve]; exact hv_lt)
  have hdom1 : ∀ x c', ds1 (keyPhi x c') ≠ none → ∃ e' < cfg.m, x ∈ G.ends e' ∧ χ' e' = some c' := by
    intro x c' hne'
    by_cases hk : keyPhi x c' = keyPhi (uL[e]'(by wr_omega)) cNew
    · obtain ⟨rfl, rfl⟩ := keyPhi_inj hk
      exact ⟨e, he, by rw [hends, hue]; exact Sym2.mem_mk_left _ _, by simp [χ']⟩
    · have hk' : (4 * x, c') ≠ (4 * uL[e]'(by wr_omega), cNew) := hk
      rw [show ds1 (keyPhi x c') = ds (keyPhi x c') from Function.update_of_ne hk' _ ds] at hne'
      exact hdom0 x c' hne'
  have hlive2 : LiveTagCardLe (Function.update ds1 (4 * vL[e]'(by wr_omega), cNew) (some e)) 0 (cfg.dictK / 8) :=
    subCol_liveTag0_after_insert hG hS.dictCap_ge he
      (by rw [hends, hve]; exact Sym2.mem_mk_right _ _) (by simp [χ']) hdom1
  have hlive2' : ∃ K, ds1 (3, 1) = some K ∧
      LiveTagCardLe (Function.update ds1 (4 * vL[e]'(by wr_omega), cNew) (some e))
        (4 * vL[e]'(by wr_omega) % 4) (K / 8) :=
    ⟨cfg.dictK, hcap1, by simpa using hlive2⟩
  sep_step from (cfg.dictH, 4 * vL[e]'(by wr_omega), cNew, e)
  let ds' := Function.update ds1 (4 * vL[e]'(by wr_omega), cNew) (some e)
  have hpres2 : DictPreservesNonPhi ds1 ds' :=
    DictPreservesNonPhi.update_keyPhi ds1 (vL[e]'(by wr_omega)) cNew (some e)
  have hpres : DictPreservesNonPhi ds ds' := hpres1.trans hpres2
  have hproper' : G.IsPartialColoring cfg.μ χ' :=
    hS.proper.update_some heE hends
      (hmiss _ (hends ▸ Sym2.mem_mk_left _ _)) (hmiss _ (hends ▸ Sym2.mem_mk_right _ _))
  have hS' : SubColStateInv cfg G χ' (phiL.set e cNew) ds' := by
    refine ⟨hproper', by simp [hpl], ?_, ?_,
      hpres.eq_dictHandle.trans hS.dictOpen, hpres.eq_dictCap.trans hS.dictCap, hS.dictCap_ge,
      hS.dictColorsFit.of_preservesNonPhi hpres, hS.dictKeysFit.of_preservesNonPhi hpres⟩
    · intro j hj
      rw [List.getD_eq_getElem _ _ (by simp [hpl]; omega), List.getElem_set]
      by_cases hje : e = j
      · subst hje; simp [χ']
      · simp only [hje, ↓reduceIte, χ', Function.update_of_ne (Ne.symm hje)]
        have := hS.phiL_eq j hj; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    · have hphi' := hS.phiDict.update_some heE hends hnone (cNew := cNew)
      simpa only [ds', ds1, hue, hve, keyPhi, χ'] using hphi'
  sep_apply subColoringDS_intro hG hS' hW
  sep_run

/-! ### `subColSet`: general edge color transition `χ(e) ← cNew` -/

/-- Set the color of edge `e` to `cNew` (`0` = uncolor, `1..μ` = color) in `O(1)` oracle time
(≤ 4 dictionary calls), returning the previous color `(χ e).getD 0`. -/
wram_def subColSet (fGet fUncolor fColor : ℕ) (cH, e, cNew) {
  cOld := fGet(cH, e)
  if cOld == cNew {
    return cOld
  }
  if 0 < cOld {
    r := fUncolor(cH, e)
  }
  if 0 < cNew {
    r := fColor(cH, e, cNew)
  }
  return cOld
}

/-- Specification of `subColSet`: transitions `χ` to
`Function.update χ e (if cNew = 0 then none else some cNew)`, returning `(χ e).getD 0` and
preserving all non-`φ'` dictionary keys. -/
def subColSetSpec (w : ℕ) :
    OSpec DictState (SubColCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ)) where
  pre := fun (cfg, G, χ) args ds => ⨆ (cH : ℕ) (e : ℕ) (cNew : ℕ),
    ⌜args = [cH, e, cNew] ∧ e < cfg.m ∧ cNew ≤ cfg.μ ∧
      (1 ≤ cNew → χ e ≠ some cNew → ∀ z ∈ G.ends e, cNew ∈ G.miss cfg.μ χ z)⌝ *
    subColoringDS w cH cfg G χ ds
  post := fun (cfg, G, χ) args ds r ds' => ⨆ (cH : ℕ) (e : ℕ) (cNew : ℕ),
    ⌜args = [cH, e, cNew] ∧ r = (χ e).getD 0 ∧ DictPreservesNonPhi ds ds'⌝ *
    subColoringDS w cH cfg G (Function.update χ e (if cNew = 0 then none else some cNew)) ds'

theorem subColSet_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fGet fUncolor fColor : ℕ} (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (subColSet fGet fUncolor fColor))
    (isPriv : ℕ → Bool)
    (hGet : OMeets (rdictOracle w dp isPriv) w p fGet
      (((subColGetSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hUncolor : OMeets (rdictOracle w dp isPriv) w p fUncolor
      ((subColUncolorEdgeSpec w).withCost fun _ _ => 160))
    (hColor : OMeets (rdictOracle w dp isPriv) w p fColor
      ((subColColorEdgeSpec w).withCost fun _ _ => 165)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((subColSetSpec w).withCost fun _ _ => 400) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, G, χ⟩ with he hcLe hmiss
  sep_words
  sep_step from (cfg, G, χ, ds) with hcOld_0 hcOld_some
  sep_step
  · -- `cOld == cNew`: no-op
    have hupd : Function.update χ e (if cNew = 0 then none else some cNew) = χ := by
      funext j
      by_cases hj : j = e
      · subst hj
        rw [Function.update_self]
        by_cases h0 : cNew = 0
        · simp only [h0, ↓reduceIte]; exact (hcOld_0.mp (by rw [← hcOld, hcond, h0])).symm
        · simp only [h0, ↓reduceIte]; exact ((hcOld_some cNew (by omega)).mp (by rw [← hcOld, hcond])).symm
      · exact Function.update_of_ne hj _ χ
    sep_apply (show subColoringDS w cH cfg G χ ds =
        subColoringDS w cH cfg G (Function.update χ e (if cNew = 0 then none else some cNew)) ds by
      rw [hupd])
    sep_run
  · -- `cOld ≠ cNew`
    sep_step
    sep_step
    · -- `0 < cOld`: uncolor first
      have hne_old : χ e ≠ none := fun h0 => by have := hcOld_0.mpr h0; omega
      sep_step from (cfg, G, χ) with hpres1
      sep_step
      · -- `0 < cNew`: color with `cNew`
        have hne_cNew : χ e ≠ some cNew := fun h1 => hcond (by rw [hcOld]; exact (hcOld_some cNew (by omega)).mpr h1)
        have hmiss' : ∀ z ∈ G.ends e, cNew ∈ G.miss cfg.μ (Function.update χ e none) z := by
          intro z hz
          have hm := hmiss (by omega) hne_cNew z hz
          rcases Option.eq_none_or_eq_some (χ e) with h0 | ⟨c0, hc0⟩
          · exact absurd h0 hne_old
          · rw [miss_update_none_of_mem hwords_1 (hwords ▸ Finset.mem_range.mpr he) hz hc0]
            exact Finset.mem_insert_of_mem hm
        sep_step from (cfg, G, Function.update χ e none) with hpres2
        have hupd : Function.update (Function.update χ e none) e (some cNew) =
            Function.update χ e (if cNew = 0 then none else some cNew) := by
          simp [show cNew ≠ 0 by omega]
        sep_apply (show subColoringDS w cH cfg G (Function.update (Function.update χ e none) e (some cNew)) ds_2 =
            subColoringDS w cH cfg G (Function.update χ e (if cNew = 0 then none else some cNew)) ds_2 by
          rw [hupd])
        sep_run
        exact hpres1.trans hpres2
      · -- `cNew = 0`: stay uncolored
        have hc0 : cNew = 0 := by omega
        sep_step
        sep_apply (show subColoringDS w cH cfg G (Function.update χ e none) ds_1 =
            subColoringDS w cH cfg G (Function.update χ e (if cNew = 0 then none else some cNew)) ds_1 by
          simp [hc0])
        sep_run
    · -- `cOld = 0`, so `χ e = none` and `cNew > 0`
      have hnone : χ e = none := hcOld_0.mp (by omega)
      have hcNew_pos : 1 ≤ cNew := by omega
      sep_step
      sep_step
      have hne_cNew : χ e ≠ some cNew := by rw [hnone]; simp
      have hmiss' : ∀ z ∈ G.ends e, cNew ∈ G.miss cfg.μ χ z := hmiss hcNew_pos hne_cNew
      sep_step from (cfg, G, χ) with hpres2
      sep_apply (show subColoringDS w cH cfg G (Function.update χ e (some cNew)) ds_1 =
          subColoringDS w cH cfg G (Function.update χ e (if cNew = 0 then none else some cNew)) ds_1 by
        simp [show cNew ≠ 0 by omega])
      sep_run

end VizingDet.Sec8
