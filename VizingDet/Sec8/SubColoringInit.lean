module

public import VizingDet.Sec8.SubColoringOps
public import Vizing.DS9.ColoringClearDict
public import Vizing.DS9.IntrusiveDLL

/-!
# Section 8 `SubColoringDS`: `O(m')` initialization and zeroed teardown

Implements and verifies `O(m' + 1)` initialization and zeroed teardown of `SubColoringDS`
(`ds.tex`, "Implementing an Edge Coloring"), with NO `O(n)` and NO `O(μ)` term (see `README.md`,
"Space"):

* `subColWriteHeader (cH, n, m, mu, uArr, vArr, phiArr, D)` — writes the 7-word header from
  `Assn.free cH 7` in `O(1)` (`MeetsPriv`).
* `subColInit (fDictIns) (cH, uIn, vIn, colIn)` — populates `uArr`, `vArr`, `phiArr`, and tag-`0`
  dictionary entries `φ'_u(c)` from input edge lists in `130 * m' + 60` oracle steps (≤ `2 * m'`
  dictionary inserts). Works for every `dp : RDictProcs` (any `dp.colorBound` and `dp.keyBound`)
  and every `m' ≥ 0`.
* `subColClear (fDictDel fZero) (cH)` — deletes all tag-`0` dictionary keys and returns every
  owned memory region completely zeroed (`Assn.free`) in `150 * m' + 260` oracle steps (≤ `2 * m'`
  dictionary deletes), leaving the dictionary in `subColReadyState cfg.dictH cfg.dictK ds'`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9

namespace VizingDet.Sec8

/-! ### `subColWriteHeader`: write 7-word header from zeroed memory -/

/-- Write the 7-word `SubColCfg` header at `cH .. cH + 6` in `O(1)` time. -/
wram_def subColWriteHeader (cH, n, m, mu, uArr, vArr, phiArr, D) {
  mem[cH] := n
  mem[cH + 1] := m
  mem[cH + 2] := mu
  mem[cH + 3] := uArr
  mem[cH + 4] := vArr
  mem[cH + 5] := phiArr
  mem[cH + 6] := D
  return 0
}

/-- Specification of `subColWriteHeader`: turns `Assn.free cH 7` into `Assn.list cH cfg.header`. -/
def subColWriteHeaderSpec : Spec SubColCfg where
  pre := fun cfg args => ⨆ (cH : ℕ),
    ⌜args = [cH, cfg.n, cfg.m, cfg.μ, cfg.uArr, cfg.vArr, cfg.phiArr, cfg.dictH]⌝ *
    Assn.free cH 7
  post := fun cfg args r => ⨆ (cH : ℕ),
    ⌜args = [cH, cfg.n, cfg.m, cfg.μ, cfg.uArr, cfg.vArr, cfg.phiArr, cfg.dictH] ∧ r = 0⌝ *
    Assn.list cH cfg.header

theorem subColWriteHeader_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 6 < 2 ^ w)
    (hp : p.procs[f]? = some subColWriteHeader) :
    MeetsPriv w p f (subColWriteHeaderSpec.withCost fun _ _ => 65) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter cfg
  rw [Assn.free]
  sep_words
  sep_run

/-! ### Prefix dictionary helper for `subColInit` -/

/-- Partial coloring agreeing with `χ` on edges `< j` and uncolored (`none`) on edges `≥ j`. -/
def chiPrefix (χ : ℕ → Option ℕ) (j : ℕ) : ℕ → Option ℕ :=
  fun e => if e < j then χ e else none

theorem chiPrefix_zero (χ : ℕ → Option ℕ) : chiPrefix χ 0 = fun _ => none := by
  funext e; simp [chiPrefix]

theorem chiPrefix_step (χ : ℕ → Option ℕ) (j : ℕ) :
    Function.update (chiPrefix χ j) j (χ j) = chiPrefix χ (j + 1) := by
  funext e
  by_cases h : e = j
  · subst h; simp [chiPrefix]
  · rw [Function.update_of_ne h]
    simp only [chiPrefix]
    have hiff : e < j ↔ e < j + 1 := by omega
    simp [hiff]

theorem chiPrefix_full {G : EdgeGraph ℕ ℕ} {m : ℕ} {χ : ℕ → Option ℕ}
    (hE : G.edges = Finset.range m) :
    ∀ e ∈ G.edges, chiPrefix χ m e = χ e := by
  intro e he
  have hlt : e < m := Finset.mem_range.mp (hE ▸ he)
  simp [chiPrefix, hlt]

theorem phiDictInv_of_chiPrefix_full {G : EdgeGraph ℕ ℕ} {m : ℕ} {χ : ℕ → Option ℕ} {ds : DictState}
    (hE : G.edges = Finset.range m) (hphi : PhiDictInv G (chiPrefix χ m) ds) :
    PhiDictInv G χ ds := by
  intro u c
  constructor
  · intro e he
    obtain ⟨heE, hue, hce⟩ := (hphi u c).1 e he
    rw [chiPrefix_full hE e heE] at hce
    exact ⟨heE, hue, hce⟩
  · intro hnone e heE hue
    rw [← chiPrefix_full (χ := χ) hE e heE]
    exact (hphi u c).2 hnone e heE hue

/-- Prefix copy of list `src` of length `m` into a zeroed array of length `m`: first `j` entries
from `src`, remaining `m - j` entries `0`. -/
def copyPrefix (src : List ℕ) (j : ℕ) : List ℕ :=
  src.take j ++ List.replicate (src.length - j) 0

@[simp, sep_len] theorem length_copyPrefix {src : List ℕ} {j : ℕ} (hj : j ≤ src.length) :
    (copyPrefix src j).length = src.length := by
  simp only [copyPrefix, List.length_append, List.length_take, List.length_replicate]
  omega

theorem copyPrefix_zero (src : List ℕ) : copyPrefix src 0 = List.replicate src.length 0 := by
  simp [copyPrefix]

theorem copyPrefix_full (src : List ℕ) : copyPrefix src src.length = src := by
  simp [copyPrefix]

theorem set_copyPrefix {src : List ℕ} {j : ℕ} (hj : j < src.length) :
    (copyPrefix src j).set j (src[j]'hj) = copyPrefix src (j + 1) := by
  refine List.ext_getElem (by rw [List.length_set, length_copyPrefix hj.le, length_copyPrefix hj])
    fun k hk1 hk2 => ?_
  rw [List.getElem_set]
  simp only [copyPrefix, List.getElem_append, List.length_take, List.getElem_take,
    List.getElem_replicate]
  by_cases hkj : j = k
  · subst hkj
    have h1 : j < min (j + 1) src.length := by omega
    simp [h1]
  · simp only [hkj, ↓reduceIte]
    by_cases hlt : k < j
    · have h1 : k < min j src.length := by omega
      have h2 : k < min (j + 1) src.length := by omega
      simp [h1, h2]
    · have h1 : ¬ k < min j src.length := by omega
      have h2 : ¬ k < min (j + 1) src.length := by omega
      simp [h1, h2]

/-! ### `subColInit`: `O(m' + 1)` initialization of `SubColoringDS` -/

/-- Initialize `SubColoringDS` from input edge lists `uIn`, `vIn`, `colIn` (of length `m`) and
zeroed arrays `uArr`, `vArr`, `phiArr` (with the 7-word header already written at `cH`), in
`O(m' + 1)` oracle time (≤ `2 * m'` dictionary inserts; no `O(n)` and no `O(μ)` term). -/
wram_def subColInit (fDictIns : ℕ) (cH, uIn, vIn, colIn) {
  m := mem[cH + 1]
  uArr := mem[cH + 3]
  vArr := mem[cH + 4]
  phiArr := mem[cH + 5]
  D := mem[cH + 6]
  for j in 0 .. m {
    u := mem[uIn + j]
    v := mem[vIn + j]
    c := mem[colIn + j]
    mem[uArr + j] := u
    mem[vArr + j] := v
    mem[phiArr + j] := c
    if 0 < c {
      ku := 4 * u
      kv := 4 * v
      r := fDictIns(D, ku, c, j)
      r := fDictIns(D, kv, c, j)
    }
  }
  return 0
}

/-- Specification of `subColInit`: builds `subColoringDS w cH cfg G χ ds'` in `O(m' + 1)` oracle
time, preserving all non-tag-`0` dictionary keys (`DictPreservesNonPhi ds ds'`) and keeping the
input lists `uIn`, `vIn`, `colIn` intact. -/
def subColInitSpec (w : ℕ) :
    OSpec DictState (SubColCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      List ℕ × List ℕ × List ℕ) where
  pre := fun (cfg, G, χ, uInL, vInL, colInL) args ds =>
    ⨆ (cH : ℕ) (uIn : ℕ) (vIn : ℕ) (colIn : ℕ),
      ⌜args = [cH, uIn, vIn, colIn] ∧
        G.edges = Finset.range cfg.m ∧
        G.IsPartialColoring cfg.μ χ ∧
        uInL.length = cfg.m ∧ vInL.length = cfg.m ∧ colInL.length = cfg.m ∧
        (∀ e < cfg.m,
          uInL.getD e 0 < cfg.n ∧ vInL.getD e 0 < cfg.n ∧
          G.ends e = s(uInL.getD e 0, vInL.getD e 0) ∧
          colInL.getD e 0 = (χ e).getD 0) ∧
        SubColWordOk w cfg ∧
        16 * cfg.m ≤ cfg.dictK ∧
        subColReadyState cfg.dictH cfg.dictK ds ∧
        SubDictColorsFit cfg.μ ds ∧
        SubDictKeysFit cfg.n ds⌝ *
      Assn.list cH cfg.header *
      Assn.free cfg.uArr cfg.m * Assn.free cfg.vArr cfg.m * Assn.free cfg.phiArr cfg.m *
      Assn.list uIn uInL * Assn.list vIn vInL * Assn.list colIn colInL
  post := fun (cfg, G, χ, uInL, vInL, colInL) args ds r ds' =>
    ⨆ (cH : ℕ) (uIn : ℕ) (vIn : ℕ) (colIn : ℕ),
      ⌜args = [cH, uIn, vIn, colIn] ∧ r = 0 ∧ DictPreservesNonPhi ds ds'⌝ *
      subColoringDS w cH cfg G χ ds' *
      Assn.list uIn uInL * Assn.list vIn vInL * Assn.list colIn colInL

theorem subColInit_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ} (hw : 6 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (subColInit dp.fInsert)) :
    ∀ isPriv, OMeets (rdictOracle w dp isPriv) w p f
      ((subColInitSpec w).withCost fun x _ => 130 * x.1.m + 65) := by
  intro isPriv
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hIns := rdictInsert_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨cfg, G, χ, uInL, vInL, colInL⟩ with
    hE hproper huLen hvLen hcolLen hends hW hKm hready hfit hkfit
  obtain ⟨hopen, hcap, hempty0⟩ := hready
  rw [Assn.free, Assn.free, Assn.free]
  sep_words
  have hG : SubColGraphInv cfg G uInL vInL :=
    ⟨hE, huLen, hvLen, fun e he => ⟨(hends e he).1, (hends e he).2.1, (hends e he).2.2.1⟩⟩
  sep_step; dsimp [SubColCfg.header] at hm; subst hm
  sep_step; dsimp [SubColCfg.header] at huArr; subst huArr
  sep_step; dsimp [SubColCfg.header] at hvArr; subst hvArr
  sep_step; dsimp [SubColCfg.header] at hphiArr; subst hphiArr
  sep_step; dsimp [SubColCfg.header] at hD; subst hD
  have hzero_phi : PhiDictInv G (chiPrefix χ 0) ds := by
    intro u c
    refine ⟨fun e h => ?_, fun _ e _ _ => by simp [chiPrefix]⟩
    rw [hempty0 (keyPhi u c) (by simp [keyPhi])] at h; cases h
  sep_apply (show Assn.list cfg.uArr (List.replicate cfg.m 0) =
      Assn.list cfg.uArr (copyPrefix uInL 0) by rw [copyPrefix_zero, huLen])
  sep_apply (show Assn.list cfg.vArr (List.replicate cfg.m 0) =
      Assn.list cfg.vArr (copyPrefix vInL 0) by rw [copyPrefix_zero, hvLen])
  sep_apply (show Assn.list cfg.phiArr (List.replicate cfg.m 0) =
      Assn.list cfg.phiArr (copyPrefix colInL 0) by rw [copyPrefix_zero, hcolLen])
  sep_for
    (fun j (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × DictState) =>
      let (uv, vv, cv, kuv, kvv, rv, dsCur) := s
      ⟨[cH, uIn, vIn, colIn, cfg.m, cfg.uArr, cfg.vArr, cfg.phiArr, cfg.dictH,
        j, uv, vv, cv, kuv, kvv, rv],
       dsCur,
       j ≤ cfg.m ∧ PhiDictInv G (chiPrefix χ j) dsCur ∧ DictPreservesNonPhi ds dsCur,
       115 * (cfg.m - j) + 10,
       [Assn.list cH cfg.header,
        Assn.list cfg.uArr (copyPrefix uInL j),
        Assn.list cfg.vArr (copyPrefix vInL j),
        Assn.list cfg.phiArr (copyPrefix colInL j),
        Assn.list uIn uInL, Assn.list vIn vInL, Assn.list colIn colInL]⟩)
    with ⟨uv, vv, cv, kuv, kvv, rv, dsCur⟩
  · -- Loop body: `j < cfg.m`
    have hphi_j : PhiDictInv G (chiPrefix χ j) dsCur := hinv_1
    have hpres_j : DictPreservesNonPhi ds dsCur := hinv_2
    have hje : j ∈ G.edges := hE ▸ Finset.mem_range.mpr hhi
    obtain ⟨hu_lt, hv_lt, hj_ends, hj_col⟩ := hends j hhi
    have huj : uInL[j]'(by wr_omega) = uInL.getD j 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hvj : vInL[j]'(by wr_omega) = vInL.getD j 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hcj : colInL[j]'(by wr_omega) = (χ j).getD 0 := by
      rw [← hj_col, List.getD_eq_getElem _ _ (by wr_omega)]
    have hopen_j : dsCur (3, 0) = some cfg.dictH := hpres_j.eq_dictHandle.trans hopen
    have hcap_j : dsCur (3, 1) = some cfg.dictK := hpres_j.eq_dictCap.trans hcap
    have hfit_j : SubDictColorsFit cfg.μ dsCur := hfit.of_preservesNonPhi hpres_j
    have hkfit_j : SubDictKeysFit cfg.n dsCur := hkfit.of_preservesNonPhi hpres_j
    have hlu : (copyPrefix uInL j).length = cfg.m := by rw [length_copyPrefix (by wr_omega), huLen]
    have hlv : (copyPrefix vInL j).length = cfg.m := by rw [length_copyPrefix (by wr_omega), hvLen]
    have hlc : (copyPrefix colInL j).length = cfg.m := by rw [length_copyPrefix (by wr_omega), hcolLen]
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    rw [set_copyPrefix (by wr_omega : j < uInL.length),
        set_copyPrefix (by wr_omega : j < vInL.length),
        set_copyPrefix (by wr_omega : j < colInL.length)]
    sep_step
    · -- `0 < colInL[j]`: edge `j` is colored `some c`
      have hchi_j : χ j = some (colInL[j]'(by wr_omega)) := by
        rcases Option.eq_none_or_eq_some (χ j) with h0 | ⟨c0, hc0⟩
        · rw [h0] at hcj; simp at hcj; omega
        · rw [hc0] at hcj ⊢; simp at hcj; rw [hcj]
      have hc_le : colInL[j]'(by wr_omega) ≤ cfg.μ := (hproper.color_bounds hje hchi_j).2
      have hku_lt : 4 * uInL[j]'(by wr_omega) < 2 ^ w := by have := hW.key_lt; rw [huj]; wr_omega
      have hkv_lt : 4 * vInL[j]'(by wr_omega) < 2 ^ w := by have := hW.key_lt; rw [hvj]; wr_omega
      have htag_u : (4 * uInL[j]'(by wr_omega)) % 4 < 3 := by omega
      have htag_v : (4 * vInL[j]'(by wr_omega)) % 4 < 3 := by omega
      have hcr_j : ColorInRange dsCur (colInL[j]'(by wr_omega)) := hfit_j.colorInRange_of_le hc_le
      have hkr_u : KeyInRange dsCur (4 * uInL[j]'(by wr_omega)) :=
        hkfit_j.keyInRange_four_mul (by rw [huj]; exact hu_lt)
      have hdom0 : ∀ x c', dsCur (keyPhi x c') ≠ none → ∃ e' < cfg.m, x ∈ G.ends e' ∧ χ e' = some c' := by
        intro x c' hne'
        obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.mp hne'
        obtain ⟨he'E, hxe', hce'⟩ := (hphi_j x c').1 e' he'
        have he'lt : e' < j := by
          by_contra hge; simp [chiPrefix, hge] at hce'
        simp only [chiPrefix, he'lt, ↓reduceIte] at hce'
        exact ⟨e', Finset.mem_range.mp (hE ▸ he'E), hxe', hce'⟩
      have hlive1 : LiveTagCardLe
          (Function.update dsCur (4 * uInL[j]'(by wr_omega), colInL[j]'(by wr_omega)) (some j))
          0 (cfg.dictK / 8) :=
        subCol_liveTag0_after_insert hG hKm hhi
          (by rw [hj_ends, huj]; exact Sym2.mem_mk_left _ _) hchi_j hdom0
      have hlive1' : ∃ K, dsCur (3, 1) = some K ∧
          LiveTagCardLe
            (Function.update dsCur (4 * uInL[j]'(by wr_omega), colInL[j]'(by wr_omega)) (some j))
            (4 * uInL[j]'(by wr_omega) % 4) (K / 8) :=
        ⟨cfg.dictK, hcap_j, by simpa using hlive1⟩
      sep_step; sep_step
      sep_step from (cfg.dictH, 4 * uInL[j]'(by wr_omega), colInL[j]'(by wr_omega), j)
      let ds1 := Function.update dsCur (4 * uInL[j]'(by wr_omega), colInL[j]'(by wr_omega)) (some j)
      have hpres1 : DictPreservesNonPhi dsCur ds1 :=
        DictPreservesNonPhi.update_keyPhi dsCur (uInL[j]'(by wr_omega)) (colInL[j]'(by wr_omega)) (some j)
      have hopen1 : ds1 (3, 0) = some cfg.dictH := hpres1.eq_dictHandle.trans hopen_j
      have hcap1 : ds1 (3, 1) = some cfg.dictK := hpres1.eq_dictCap.trans hcap_j
      have hcr1 : ColorInRange ds1 (colInL[j]'(by wr_omega)) :=
        (hfit_j.of_preservesNonPhi hpres1).colorInRange_of_le hc_le
      have hkr_v : KeyInRange ds1 (4 * vInL[j]'(by wr_omega)) :=
        (hkfit_j.of_preservesNonPhi hpres1).keyInRange_four_mul (by rw [hvj]; exact hv_lt)
      have hdom1 : ∀ x c', ds1 (keyPhi x c') ≠ none → ∃ e' < cfg.m, x ∈ G.ends e' ∧ χ e' = some c' := by
        intro x c' hne'
        by_cases hk : keyPhi x c' = keyPhi (uInL[j]'(by wr_omega)) (colInL[j]'(by wr_omega))
        · obtain ⟨rfl, rfl⟩ := keyPhi_inj hk
          exact ⟨j, hhi, by rw [hj_ends, huj]; exact Sym2.mem_mk_left _ _, hchi_j⟩
        · have hk' : (4 * x, c') ≠ (4 * uInL[j]'(by wr_omega), colInL[j]'(by wr_omega)) := hk
          rw [show ds1 (keyPhi x c') = dsCur (keyPhi x c') from Function.update_of_ne hk' _ dsCur] at hne'
          exact hdom0 x c' hne'
      have hlive2 : LiveTagCardLe
          (Function.update ds1 (4 * vInL[j]'(by wr_omega), colInL[j]'(by wr_omega)) (some j))
          0 (cfg.dictK / 8) :=
        subCol_liveTag0_after_insert hG hKm hhi
          (by rw [hj_ends, hvj]; exact Sym2.mem_mk_right _ _) hchi_j hdom1
      have hlive2' : ∃ K, ds1 (3, 1) = some K ∧
          LiveTagCardLe
            (Function.update ds1 (4 * vInL[j]'(by wr_omega), colInL[j]'(by wr_omega)) (some j))
            (4 * vInL[j]'(by wr_omega) % 4) (K / 8) :=
        ⟨cfg.dictK, hcap1, by simpa using hlive2⟩
      sep_step from (cfg.dictH, 4 * vInL[j]'(by wr_omega), colInL[j]'(by wr_omega), j)
      · rw [h_1]
        have hphi_next := hphi_j.update_some hje hj_ends
          (by simp [chiPrefix] : chiPrefix χ j j = none) (cNew := colInL[j]'(by wr_omega))
        rw [← hchi_j, chiPrefix_step] at hphi_next
        simpa only [huj, hvj, keyPhi] using hphi_next
      · rw [h_1]
        exact (hpres_j.trans hpres1).trans
          (DictPreservesNonPhi.update_keyPhi ds1 (vInL[j]'(by wr_omega)) (colInL[j]'(by wr_omega)) (some j))
    · -- `colInL[j] = 0`: edge `j` is uncolored
      have hchi_none : χ j = none := by
        rcases Option.eq_none_or_eq_some (χ j) with h0 | ⟨c0, hc0⟩
        · exact h0
        · have := (hproper.color_bounds hje hc0).1
          rw [hc0] at hcj; simp at hcj; omega
      have hpref_eq : chiPrefix χ (j + 1) = chiPrefix χ j := by
        rw [← chiPrefix_step, hchi_none]
        funext e; by_cases h : e = j
        · subst h; simp [chiPrefix]
        · simp [Function.update_of_ne h]
      sep_run
      rw [hpref_eq]; exact hphi_j
  · -- After loop (`j = cfg.m`)
    have hphi_m : PhiDictInv G (chiPrefix χ cfg.m) dsCur := hinv_1
    have hpres_m : DictPreservesNonPhi ds dsCur := hinv_2
    sep_apply (show Assn.list cfg.uArr (copyPrefix uInL cfg.m) = Assn.list cfg.uArr uInL by
      rw [← huLen, copyPrefix_full])
    sep_apply (show Assn.list cfg.vArr (copyPrefix vInL cfg.m) = Assn.list cfg.vArr vInL by
      rw [← hvLen, copyPrefix_full])
    sep_apply (show Assn.list cfg.phiArr (copyPrefix colInL cfg.m) = Assn.list cfg.phiArr colInL by
      rw [← hcolLen, copyPrefix_full])
    have hS : SubColStateInv cfg G χ colInL dsCur :=
      ⟨hproper, hcolLen, fun e he => (hends e he).2.2.2,
       phiDictInv_of_chiPrefix_full hE hphi_m,
       hpres_m.eq_dictHandle.trans hopen, hpres_m.eq_dictCap.trans hcap, hKm,
       hfit.of_preservesNonPhi hpres_m, hkfit.of_preservesNonPhi hpres_m⟩
    sep_apply subColoringDS_intro hG hS hW
    sep_run

/-! ### `subColClear`: `O(m' + 1)` teardown returning zeroed memory -/

/-- Tear down `SubColoringDS` in `O(m' + 1)` oracle time (≤ `2 * m'` dictionary deletes):
removes all tag-`0` (`φ'`) keys from the shared dictionary and zeroes all owned memory regions
(`phiArr`, `uArr`, `vArr`, and the 7-word header at `cH`). -/
wram_def subColClear (fDictDel fZero : ℕ) (cH) {
  m := mem[cH + 1]
  uArr := mem[cH + 3]
  vArr := mem[cH + 4]
  phiArr := mem[cH + 5]
  D := mem[cH + 6]
  for j in 0 .. m {
    c := mem[phiArr + j]
    if 0 < c {
      u := mem[uArr + j]
      v := mem[vArr + j]
      ku := 4 * u
      kv := 4 * v
      r := fDictDel(D, ku, c)
      r := fDictDel(D, kv, c)
    }
  }
  r := fZero(phiArr, m)
  r := fZero(uArr, m)
  r := fZero(vArr, m)
  r := fZero(cH, 7)
  return 0
}

/-- Specification of `subColClear`: returns every memory region owned by `subColoringDS`
completely zeroed (`Assn.free`), removes all tag-`0` keys from `ds`, preserves all non-tag-`0`
keys (`DictPreservesNonPhi ds ds'`), and leaves the dictionary in
`subColReadyState cfg.dictH cfg.dictK ds'`, in `O(m' + 1)` oracle time. -/
def subColClearSpec (w : ℕ) :
    OSpec DictState (SubColCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ)) where
  pre := fun (cfg, G, χ) args ds => ⨆ (cH : ℕ),
    ⌜args = [cH]⌝ * subColoringDS w cH cfg G χ ds
  post := fun (cfg, _, _) args ds r ds' => ⨆ (cH : ℕ),
    ⌜args = [cH] ∧ r = 0 ∧
      DictPreservesNonPhi ds ds' ∧ subColReadyState cfg.dictH cfg.dictK ds'⌝ *
    Assn.free cH 7 *
    Assn.free cfg.uArr cfg.m * Assn.free cfg.vArr cfg.m * Assn.free cfg.phiArr cfg.m

private theorem phiDictSuffix_full_sub {G : EdgeGraph ℕ ℕ} {m : ℕ}
    {χ : ℕ → Option ℕ} {ds0 : DictState}
    (hE : G.edges = Finset.range m) (hphi : PhiDictInv G χ ds0) :
    ∀ k, k.1 % 4 = 0 → phiDictSuffix ds0 m k = none := by
  intro k hk
  unfold phiDictSuffix
  simp only [hk, ↓reduceIte]
  cases hds : ds0 k with
  | none => rfl
  | some e =>
    have hk_eq : k = keyPhi (k.1 / 4) k.2 := Prod.ext (by dsimp [keyPhi]; omega) rfl
    rw [hk_eq] at hds
    have heE : e ∈ G.edges := ((hphi (k.1 / 4) k.2).1 e hds).1
    have he_lt : e < m := Finset.mem_range.mp (hE ▸ heE)
    simp [Nat.not_le.mpr he_lt]

theorem subColClear_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f fZero : ℕ} (hw : 7 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (subColClear dp.fDelete fZero))
    (isPriv : ℕ → Bool)
    (hZero : OMeets (rdictOracle w dp isPriv) w p fZero
      ((arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((subColClearSpec w).withCost fun x _ => 150 * x.1.m + 260) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hDel := rdictDelete_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨cfg, G, χ⟩
  sep_words
  sep_apply subColoringDS_eq w cH cfg G χ ds
  have hG : SubColGraphInv cfg G uL vL := h
  have hS : SubColStateInv cfg G χ phiL ds := h_1
  have hW : SubColWordOk w cfg := h_2
  have hul := hG.uL_len; have hvl := hG.vL_len; have hpl := hS.phiL_len
  sep_step; dsimp [SubColCfg.header] at hm; subst hm
  sep_step; dsimp [SubColCfg.header] at huArr; subst huArr
  sep_step; dsimp [SubColCfg.header] at hvArr; subst hvArr
  sep_step; dsimp [SubColCfg.header] at hphiArr; subst hphiArr
  sep_step; dsimp [SubColCfg.header] at hD; subst hD
  have hds0 : ds = phiDictSuffix ds 0 := (phiDictSuffix_zero ds).symm
  sep_for
    (fun j (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let (cv, uv, vv, kuv, kvv, rv) := s
      ⟨[cH, cfg.m, cfg.uArr, cfg.vArr, cfg.phiArr, cfg.dictH, j, cv, uv, vv, kuv, kvv, rv],
       phiDictSuffix ds j,
       j ≤ cfg.m,
       80 * (cfg.m - j) + 54 * cfg.m + 210,
       [Assn.list cH cfg.header, Assn.list cfg.uArr uL,
        Assn.list cfg.vArr vL, Assn.list cfg.phiArr phiL]⟩)
    with ⟨cv, uv, vv, kuv, kvv, rv⟩
  · -- Loop body: `j < cfg.m`
    have hje : j ∈ G.edges := hG.edges_eq ▸ Finset.mem_range.mpr hhi
    obtain ⟨hu_lt, hv_lt, hj_ends⟩ := hG.ends_eq j hhi
    have huj : uL[j]'(by wr_omega) = uL.getD j 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hvj : vL[j]'(by wr_omega) = vL.getD j 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hcj : phiL[j]'(by wr_omega) = (χ j).getD 0 := by
      have := hS.phiL_eq j hhi; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    have hopen_j : phiDictSuffix ds j (3, 0) = some cfg.dictH :=
      (phiDictSuffix_preserves ds j).eq_dictHandle.trans hS.dictOpen
    sep_step; sep_step
    · -- `0 < phiL[j]`
      have hchi_j : χ j = some (phiL[j]'(by wr_omega)) := by
        rcases Option.eq_none_or_eq_some (χ j) with h0 | ⟨c0, hc0⟩
        · rw [h0] at hcj; simp at hcj; omega
        · rw [hc0] at hcj ⊢; simp at hcj; rw [hcj]
      have hku_lt : 4 * uL[j]'(by wr_omega) < 2 ^ w := by have := hW.key_lt; rw [huj]; wr_omega
      have hkv_lt : 4 * vL[j]'(by wr_omega) < 2 ^ w := by have := hW.key_lt; rw [hvj]; wr_omega
      have htag_u : (4 * uL[j]'(by wr_omega)) % 4 < 3 := by omega
      have htag_v : (4 * vL[j]'(by wr_omega)) % 4 < 3 := by omega
      sep_step; sep_step; sep_step; sep_step
      sep_step from (cfg.dictH, 4 * uL[j]'(by wr_omega), phiL[j]'(by wr_omega))
      have hopen1 : Function.update (phiDictSuffix ds j)
          (4 * uL[j]'(by wr_omega), phiL[j]'(by wr_omega)) none (3, 0) = some cfg.dictH :=
        (DictPreservesNonPhi.update_keyPhi _ _ _ none).eq_dictHandle.trans hopen_j
      sep_step from (cfg.dictH, 4 * vL[j]'(by wr_omega), phiL[j]'(by wr_omega))
      have hstep_eq :
          Function.update
            (Function.update (phiDictSuffix ds j) (4 * uL[j]'(by wr_omega), phiL[j]'(by wr_omega)) none)
            (4 * vL[j]'(by wr_omega), phiL[j]'(by wr_omega)) none =
          phiDictSuffix ds (j + 1) := by
        have h := phiDictSuffix_step_some hS.proper hS.phiDict hje hj_ends hchi_j
        simpa only [huj, hvj, keyPhi] using h
      exact h_4.trans hstep_eq
    · -- `phiL[j] = 0`
      have hchi_none : χ j = none := by
        rcases Option.eq_none_or_eq_some (χ j) with h0 | ⟨c0, hc0⟩
        · exact h0
        · have := (hS.proper.color_bounds hje hc0).1
          rw [hc0] at hcj; simp at hcj; omega
      have hstep_eq := phiDictSuffix_step_none hS.phiDict hchi_none (j := j)
      rw [hstep_eq]
      sep_step
  · -- After dict-clear loop: zero the 4 arrays
    have hpres_m : DictPreservesNonPhi ds (phiDictSuffix ds cfg.m) :=
      phiDictSuffix_preserves ds cfg.m
    have hready_m : subColReadyState cfg.dictH cfg.dictK (phiDictSuffix ds cfg.m) :=
      ⟨hpres_m.eq_dictHandle.trans hS.dictOpen, hpres_m.eq_dictCap.trans hS.dictCap,
       phiDictSuffix_full_sub hG.edges_eq hS.phiDict⟩
    sep_step from phiL
    sep_step from uL
    sep_step from vL
    sep_step from cfg.header
    rw [hul, hvl, hpl, SubColCfg.header_length]
    sep_run

end VizingDet.Sec8
