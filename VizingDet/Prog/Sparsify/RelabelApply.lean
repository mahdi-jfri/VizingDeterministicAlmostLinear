module

public import VizingDet.Prog.Sparsify.RelabelPerm

/-!
# Claim 5.2 preprocessing, part 3: applying the relabeling to `SubColoringDS` and `UFan3DS`

Completes the deterministic Claim 5.2 preprocessing (`amplify.tex:174-186`) in `O(m + 1)` oracle
steps and `7 * m + 11` words of zeroed scratch (`≤ sparsifyScratchSize m`):

* `spRelabelColoring`: copies `(uArr, vArr, phiArr)`, remaps every edge color via `spLookupPerm`,
  tears down and rebuilds `SubColoringDS` for `relabelColoring π χ` (`DictPreservesNonPhi`).
* `spCollectRelabeledUFans`: scans active u-fans, remaps colors via `spLookupPerm`, and stores the
  active subset `activeFilter μ η (relabelUFans π U)` in an 8-word-per-record buffer (`≤ 4 * m`).
* `spRebuildUFans`: clears `UFan3DS`, rewrites its header, initializes it empty, and re-inserts the
  collected active relabeled u-fans (`DictPreservesNonPsi`).
* `spBuildPerm`: runs frequency counting, bucket sort, rank replacement, and unused-color filling,
  zeroing the `5 * m` working region before returning `(s, t)`.
* `spRelabel`: full Claim 5.2 step returning `subColoringDS` for `relabelColoring π χ`, `ufan3DS`
  for `activeFilter μ η (relabelUFans π U)`, `DictTag2Empty ds'`, and zeroed scratch, proving all
  Claim 5.2 guarantees in `O(relabelSteps G U)` oracle steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Helper lemmas for relabeling lists and u-fan buffers -/

/-- Packed 8-word encoding of a 3-color u-fan in `ufBuf`. -/
def ufan3BufEntry (f : UFan3 ℕ ℕ) : List ℕ :=
  [f.center, f.leaf₁, f.leaf₂, f.edge₁, f.edge₂, f.colorCenter, f.colorLeaf₁, f.colorLeaf₂]

/-- Buffer invariant: the first `kept` 8-word chunks of `bufL` encode `fans[0..kept-1]`. -/
def UFan3BufInv (m : ℕ) (fans : List (UFan3 ℕ ℕ)) (bufL : List ℕ) : Prop :=
  bufL.length = 4 * m ∧ 8 * fans.length ≤ 4 * m ∧
  ∀ j (hj : j < fans.length) k (_hk : k < 8),
    bufL.getD (8 * j + k) 0 = (ufan3BufEntry (fans[j]'hj)).getD k 0

private lemma ufan3BufInv_push {m : ℕ} {fans : List (UFan3 ℕ ℕ)} {bufL : List ℕ}
    (h : UFan3BufInv m fans bufL) (f : UFan3 ℕ ℕ) (hfit : 8 * (fans.length + 1) ≤ 4 * m) :
    let b := 8 * fans.length
    let bufL' := (((((((bufL.set b f.center).set (b + 1) f.leaf₁).set (b + 2) f.leaf₂).set
      (b + 3) f.edge₁).set (b + 4) f.edge₂).set (b + 5) f.colorCenter).set
      (b + 6) f.colorLeaf₁).set (b + 7) f.colorLeaf₂
    UFan3BufInv m (fans ++ [f]) bufL' := by
  rcases h with ⟨hlen, hbound, hget⟩
  refine ⟨by simp [hlen], by simpa using hfit, fun j hj k hk => ?_⟩
  have hj' : j < fans.length + 1 := by simpa using hj
  by_cases hj_eq : j = fans.length
  · subst hj_eq
    have hidx : (fans ++ [f])[fans.length]'hj = f := by simp
    rw [hidx]
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ufan3BufEntry, List.getD_eq_getElem?_getD, hlen,
        (by omega : 8 * fans.length + 7 < 4 * m),
        (by omega : 8 * fans.length + 6 < 4 * m), (by omega : 8 * fans.length + 5 < 4 * m),
        (by omega : 8 * fans.length + 4 < 4 * m), (by omega : 8 * fans.length + 3 < 4 * m),
        (by omega : 8 * fans.length + 2 < 4 * m), (by omega : 8 * fans.length + 1 < 4 * m),
        (by omega : 8 * fans.length < 4 * m)]
  · have hj_lt : j < fans.length := by omega
    have hidx : (fans ++ [f])[j]'hj = fans[j]'hj_lt := List.getElem_append_left hj_lt
    rw [hidx, ← hget j hj_lt k hk]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
      List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]

private lemma relabelUFan3_mem_activeFilter_iff {G : EdgeGraph ℕ ℕ} {μ η : ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UFan3 ℕ ℕ)} {π : ℕ → ℕ} {f : UFan3 ℕ ℕ}
    (hU : IsSeparableUFans G μ χ U) (hf : f ∈ U)
    (hmap : ∀ c ∈ Finset.Icc 1 μ, π c ∈ Finset.Icc 1 μ) :
    relabelUFan3 π f ∈ activeFilter μ η (relabelUFans π U) ↔
      π f.colorCenter ≤ activeColors μ η ∧ π f.colorLeaf₁ ≤ activeColors μ η := by
  have hmem_rel : relabelUFan3 π f ∈ relabelUFans π U := Finset.mem_image_of_mem _ hf
  have huf : IsUFan G μ χ f := hU.mem_ufan f hf
  have hcu_Icc : f.colorCenter ∈ Finset.Icc 1 μ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp huf.colorCenter_miss).1
  have hcv_Icc : f.colorLeaf₁ ∈ Finset.Icc 1 μ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp huf.colorLeaf₁_miss).1
  have hπu_Icc := Finset.mem_Icc.mp (hmap _ hcu_Icc)
  have hπv_Icc := Finset.mem_Icc.mp (hmap _ hcv_Icc)
  simp only [activeFilter, Finset.mem_filter, hmem_rel, true_and, mem_colorTypes, Finset.mem_Icc]
  constructor
  · rintro ⟨α, ⟨hα1, hαq⟩, β, ⟨hβ1, hβq⟩, htype⟩
    have hcu_mem : π f.colorCenter ∈ ({α, β} : Finset ℕ) := by
      rw [← htype]; simp [UFan3.type, relabelUFan3]
    have hcv_mem : π f.colorLeaf₁ ∈ ({α, β} : Finset ℕ) := by
      rw [← htype]; simp [UFan3.type, relabelUFan3]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcu_mem hcv_mem
    constructor <;> rcases hcu_mem with h1 | h1 <;> rcases hcv_mem with h2 | h2 <;> omega
  · rintro ⟨h1, h2⟩
    exact ⟨π f.colorCenter, ⟨hπu_Icc.1, h1⟩, π f.colorLeaf₁, ⟨hπv_Icc.1, h2⟩,
      by simp [UFan3.type, relabelUFan3, huf.colorLeaf₁_eq_leaf₂]⟩

private lemma relabelColoring_getD_of_partial {G : EdgeGraph ℕ ℕ} {μ : ℕ} {π : ℕ → ℕ}
    {χ : ℕ → Option ℕ} (hχ : G.IsPartialColoring μ χ) {e : ℕ} (he : e ∈ G.edges) :
    (relabelColoring π χ e).getD 0 =
      if (χ e).getD 0 = 0 then 0 else π ((χ e).getD 0) := by
  cases h : χ e with
  | none => simp [relabelColoring, h]
  | some c =>
    have hc1 : 1 ≤ c := (hχ.color_bounds he h).1
    simp [relabelColoring, h, show c ≠ 0 by omega]

private lemma colorFreq_le_card (U : Finset (UFan3 ℕ ℕ)) (c : ℕ) :
    colorFreq U c ≤ U.card := by
  unfold colorFreq
  exact Finset.card_filter_le U _

/-! ### Procedure 1: `spRelabelColoring` -/

/-- Relabel `SubColoringDS` in place via tag-`2` permutation `π` (`DictPreservesNonPhi`), using
three `m`-word scratch arrays `(uCopy, vCopy, phiCopy)` returned completely zeroed. -/
wram_def spRelabelColoring (fCopyArr fLookupPerm fColClear fColWriteHdr fColInit fZero : ℕ)
    (cH, D, uCopy, vCopy, phiCopy) {
  r := fCopyArr(cH, uCopy, vCopy, phiCopy)
  n := mem[cH]
  m := mem[cH + 1]
  mu := mem[cH + 2]
  uArr := mem[cH + 3]
  vArr := mem[cH + 4]
  phiArr := mem[cH + 5]
  for e in 0 .. m {
    c := mem[phiCopy + e]
    c2 := fLookupPerm(D, c)
    mem[phiCopy + e] := c2
  }
  r := fColClear(cH)
  r := fColWriteHdr(cH, n, m, mu, uArr, vArr, phiArr, D)
  r := fColInit(cH, uCopy, vCopy, phiCopy)
  r := fZero(uCopy, m)
  r := fZero(vCopy, m)
  r := fZero(phiCopy, m)
  return 0
}

/-- Specification of `spRelabelColoring`. -/
def spRelabelColoringSpec (w : ℕ) :
    OSpec DictState (SubColCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      ℕ × ℕ × List ℕ × List ℕ × (ℕ → ℕ)) where
  pre := fun (cCfg, G, χ, s, t, sortedL, lowL, π) args ds =>
    ⨆ (cH : ℕ) (uCopy : ℕ) (vCopy : ℕ) (phiCopy : ℕ),
      ⌜args = [cH, cCfg.dictH, uCopy, vCopy, phiCopy] ∧
        (∀ c ∈ Finset.Icc 1 cCfg.μ, π c ∈ Finset.Icc 1 cCfg.μ) ∧
        Set.InjOn π (Finset.Icc 1 cCfg.μ : Set ℕ) ∧
        PermDictInv sortedL lowL s t π ds⌝ *
      subColoringDS w cH cCfg G χ ds *
      Assn.free uCopy cCfg.m * Assn.free vCopy cCfg.m * Assn.free phiCopy cCfg.m
  post := fun (cCfg, G, χ, _, _, _, _, π) args ds r ds' =>
    ⨆ (cH : ℕ) (uCopy : ℕ) (vCopy : ℕ) (phiCopy : ℕ),
      ⌜args = [cH, cCfg.dictH, uCopy, vCopy, phiCopy] ∧ r = 0 ∧
        DictPreservesNonPhi ds ds'⌝ *
      subColoringDS w cH cCfg G (relabelColoring π χ) ds' *
      Assn.free uCopy cCfg.m * Assn.free vCopy cCfg.m * Assn.free phiCopy cCfg.m

theorem spRelabelColoring_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyArr fLookupPerm fColClear fColWriteHdr fColInit fZero : ℕ}
    (hw : 6 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (spRelabelColoring fCopyArr fLookupPerm fColClear fColWriteHdr fColInit fZero))
    (isPriv : ℕ → Bool)
    (hCopyArr : OMeets (rdictOracle w dp isPriv) w p fCopyArr
      (((subColCopyArraysSpec w).withCost fun x _ => 50 * x.1.m + 60).toOSpec DictState))
    (hLookupPerm : OMeets (rdictOracle w dp isPriv) w p fLookupPerm
      ((spLookupPermSpec w).withCost fun _ _ => 50))
    (hColClear : OMeets (rdictOracle w dp isPriv) w p fColClear
      ((subColClearSpec w).withCost fun x _ => 150 * x.1.m + 260))
    (hColWriteHdr : OMeets (rdictOracle w dp isPriv) w p fColWriteHdr
      ((subColWriteHeaderSpec.withCost fun _ _ => 65).toOSpec DictState))
    (hColInit : OMeets (rdictOracle w dp isPriv) w p fColInit
      ((subColInitSpec w).withCost fun x _ => 130 * x.1.m + 65))
    (hZero : OMeets (rdictOracle w dp isPriv) w p fZero
      ((arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((spRelabelColoringSpec w).withCost fun x _ => 560 * x.1.m + 640) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, G, χ, s, t, sortedL, lowL, π⟩ with hmap hinj hPD
  sep_words
  sep_step from (cCfg, G, χ, ds) with huL hvL hcolL hends
  -- Unfold `subColoringDS` briefly to read the header and extract `SubColWordOk`, `SubColStateInv`
  sep_apply subColoringDS_eq w cH cCfg G χ ds
  have hG := h; have hS := h_1; have hW := h_2
  have hE := hG.edges_eq
  have hproper := hS.proper
  have hopen := hS.dictOpen
  have hKm := hS.dictCap_ge
  have hfit := hS.dictColorsFit
  have hμw := hW.μ_lt
  sep_step; dsimp [SubColCfg.header] at hn; subst hn
  sep_step; dsimp [SubColCfg.header] at hm; subst hm
  sep_step; dsimp [SubColCfg.header] at hmu; subst hmu
  sep_step; dsimp [SubColCfg.header] at huArr; subst huArr
  sep_step; dsimp [SubColCfg.header] at hvArr; subst hvArr
  sep_step; dsimp [SubColCfg.header] at hphiArr; subst hphiArr
  -- Re-fold `subColoringDS` before the loop
  sep_apply subColoringDS_intro hG hS hW
  have hπμ : ∀ d, 1 ≤ d → d ≤ cCfg.μ → π d ≤ cCfg.μ := fun d h1 h2 =>
    (Finset.mem_Icc.mp (hmap d (Finset.mem_Icc.mpr ⟨h1, h2⟩))).2
  -- Loop: map `phiCopy[e] := π(phiCopy[e])` (with `0 ↦ 0`)
  sep_for
    (fun e (st : ℕ × ℕ × List ℕ) =>
      let (cv, c2v, pL) := st
      ⟨[cH, cCfg.dictH, uCopy, vCopy, phiCopy, 0, cCfg.n, cCfg.m, cCfg.μ,
        cCfg.uArr, cCfg.vArr, cCfg.phiArr, e, cv, c2v],
       ds,
       e ≤ cCfg.m ∧ pL.length = cCfg.m ∧
         (∀ j < e, pL.getD j 0 = (relabelColoring π χ j).getD 0) ∧
         (∀ j, e ≤ j → j < cCfg.m → pL.getD j 0 = (χ j).getD 0),
       75 * (cCfg.m - e) + 410 * cCfg.m + 490,
       [subColoringDS w cH cCfg G χ ds,
        Assn.list uCopy uOut, Assn.list vCopy vOut, Assn.list phiCopy pL]⟩)
    with ⟨cv, c2v, pL⟩
  · have he_p : e < pL.length := by omega
    have hpe : pL[e]'he_p = (χ e).getD 0 := by
      rw [← List.getD_eq_getElem _ 0 he_p]; exact hinv_3 e le_rfl hhi
    have he_G : e ∈ G.edges := hE ▸ Finset.mem_range.mpr hhi
    have hc_le : pL[e]'he_p ≤ cCfg.μ := by
      rw [hpe]
      cases hxe : χ e with
      | none => simp
      | some c0 => simp only [Option.getD_some]; exact (hproper.color_bounds he_G hxe).2
    sep_step
    sep_step from (cCfg.dictH, cCfg.μ, s, t, sortedL, lowL, π) with hc2
    sep_run
    · intro j hj
      by_cases hje : j = e
      · subst hje
        rw [List.getD_eq_getElem _ 0 (by simp [he_p]), List.getElem_set_self, hc2, hpe]
        exact (relabelColoring_getD_of_partial hproper he_G).symm
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hje),
          ← List.getD_eq_getElem?_getD]
        exact hinv_2 j (by omega)
    · intro j hj1 hj2
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
        ← List.getD_eq_getElem?_getD]
      exact hinv_3 j (by omega) hj2
  · -- Loop exit: clear `cH`, rewrite header, re-init with `relabelColoring π χ`, zero copies
    have hχ' : G.IsPartialColoring cCfg.μ (relabelColoring π χ) :=
      isPartialColoring_relabel hproper hmap hinj
    sep_step from (cCfg, G, χ) with hpres1 hready1
    sep_step from cCfg
    have hfit1 : SubDictColorsFit cCfg.μ ds_1 := hfit.of_preservesNonPhi hpres1
    have hkfit1 : SubDictKeysFit cCfg.n ds_1 := hS.dictKeysFit.of_preservesNonPhi hpres1
    have hends' : ∀ e < cCfg.m, uOut.getD e 0 < cCfg.n ∧ vOut.getD e 0 < cCfg.n ∧
        G.ends e = s(uOut.getD e 0, vOut.getD e 0) ∧ pL.getD e 0 = (relabelColoring π χ e).getD 0 :=
      fun e he => let ⟨h1, h2, h3, _⟩ := hends e he; ⟨h1, h2, h3, hinv_2 e he⟩
    sep_step from (cCfg, G, relabelColoring π χ, uOut, vOut, pL) with hpres2
    sep_step from uOut
    sep_step from vOut
    sep_step from pL
    have hpres_all : DictPreservesNonPhi ds ds_2 := hpres1.trans hpres2
    sep_run
  · intro j _ hj; exact (hends j hj).2.2.2

/-! ### Procedure 2: `spCollectRelabeledUFans` -/

/-- Scan active u-fans `ids[0..sz-1]`, map `(cu, cv) ↦ (π cu, π cv)` via `fLookupPerm`, and store
the active subset (`π cu ≤ q ∧ π cv ≤ q`) as packed 8-word tuples in `ufBuf[0..8*kept-1]`.
Returns `kept`. -/
wram_def spCollectRelabeledUFans (fReadRec fLookupPerm : ℕ)
    (uH, D, q, ids, sz, ufBuf, recBuf) {
  kept := 0
  for t in 0 .. sz {
    id := mem[ids + t]
    lv := fReadRec(uH, id, recBuf)
    cu := mem[recBuf + 6]
    cv := mem[recBuf + 7]
    cu2 := fLookupPerm(D, cu)
    cv2 := fLookupPerm(D, cv)
    if q < cu2 {
      skip
    } else {
      if q < cv2 {
        skip
      } else {
        u := mem[recBuf + 1]
        v := mem[recBuf + 2]
        wv := mem[recBuf + 3]
        e1 := mem[recBuf + 4]
        e2 := mem[recBuf + 5]
        base := 8 * kept
        mem[ufBuf + base] := u
        mem[ufBuf + base + 1] := v
        mem[ufBuf + base + 2] := wv
        mem[ufBuf + base + 3] := e1
        mem[ufBuf + base + 4] := e2
        mem[ufBuf + base + 5] := cu2
        mem[ufBuf + base + 6] := cv2
        mem[ufBuf + base + 7] := cv2
        kept := kept + 1
      }
    }
  }
  return kept
}

/-- Specification of `spCollectRelabeledUFans`. -/
def spCollectRelabeledUFansSpec (w : ℕ) :
    OSpec DictState (UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × (ℕ → ℕ)) where
  pre := fun (uCfg, G, χ, U, idMap, η, s, t, idsL, sortedL, lowL, recL0, π) args ds =>
    ⨆ (uH : ℕ) (ids : ℕ) (ufBuf : ℕ) (recBuf : ℕ),
      ⌜args = [uH, uCfg.dictH, activeColors uCfg.μ η, ids, U.card, ufBuf, recBuf] ∧
        IsSeparableUFans G uCfg.μ χ U ∧
        idsL.Nodup ∧ idsL.toFinset = ufan3IdSet uCfg.m idMap ∧
        recL0.length = 9 ∧
        (∀ c ∈ Finset.Icc 1 uCfg.μ, π c ∈ Finset.Icc 1 uCfg.μ) ∧
        Set.InjOn π (Finset.Icc 1 uCfg.μ : Set ℕ) ∧
        PermDictInv sortedL lowL s t π ds⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list ids idsL * Assn.free ufBuf (4 * uCfg.m) * Assn.list recBuf recL0
  post := fun (uCfg, G, _, U, idMap, η, _, _, idsL, _, _, _, π) args ds kept ds' =>
    ⨆ (uH : ℕ) (ids : ℕ) (ufBuf : ℕ) (recBuf : ℕ)
      (bufL : List ℕ) (recL : List ℕ) (keptFans : List (UFan3 ℕ ℕ)),
      ⌜args = [uH, uCfg.dictH, activeColors uCfg.μ η, ids, U.card, ufBuf, recBuf] ∧
        ds' = ds ∧ kept = keptFans.length ∧ kept ≤ U.card ∧
        keptFans.Nodup ∧
        keptFans.toFinset = activeFilter uCfg.μ η (relabelUFans π U) ∧
        UFan3BufInv uCfg.m keptFans bufL ∧ recL.length = 9⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list ids idsL * Assn.list ufBuf bufL * Assn.list recBuf recL

private structure CollectRelabInv (uCfg : UFan3Cfg) (η : ℕ) (U : Finset (UFan3 ℕ ℕ))
    (idMap : ℕ → Option (UFan3 ℕ ℕ)) (idsL : List ℕ) (π : ℕ → ℕ)
    (t kept : ℕ) (bufL recL : List ℕ) (keptFans : List (UFan3 ℕ ℕ)) : Prop where
  t_le : t ≤ U.card
  kept_eq : kept = keptFans.length
  kept_le : kept ≤ t
  nodup : keptFans.Nodup
  mem_iff : ∀ g, g ∈ keptFans ↔
    ∃ j < t, ∃ f ∈ U, idMap (idsL.getD j 0) = some f ∧ g = relabelUFan3 π f ∧
      π f.colorCenter ≤ activeColors uCfg.μ η ∧ π f.colorLeaf₁ ≤ activeColors uCfg.μ η
  buf : UFan3BufInv uCfg.m keptFans bufL
  rec_len : recL.length = 9

theorem spCollectRelabeledUFans_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadRec fLookupPerm : ℕ} (hw : 8 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (spCollectRelabeledUFans fReadRec fLookupPerm))
    (isPriv : ℕ → Bool)
    (hReadRec : OMeets (rdictOracle w dp isPriv) w p fReadRec
      (((u3ReadRecSpec w).withCost fun _ _ => 135).toOSpec DictState))
    (hLookupPerm : OMeets (rdictOracle w dp isPriv) w p fLookupPerm
      ((spLookupPermSpec w).withCost fun _ _ => 50)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((spCollectRelabeledUFansSpec w).withCost fun x _ => 410 * x.2.2.2.1.card + 55) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨uCfg, G, χ, U, idMap, η, s, tP, idsL, sortedL, lowL, recL0, π⟩ with
    hU hidsNd hidsFin hrecL0 hmap hinj hPD
  rw [Assn.free]
  sep_words
  -- Extract `UFan3Inv` and `UFan3WordOk` briefly, then re-fold `ufan3DS`
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hI := h; have hW := h_1
  sep_apply ufan3DS_intro hI hW
  have hE := hI.edges_eq
  have hopen := hI.dictOpen
  have hμw := hW.μ_lt
  have hidsLen : idsL.length = U.card := ids_length_eq_card hI.card_idSet_eq hidsNd hidsFin
  have h2U : 2 * U.card ≤ uCfg.m := by
    have := hU.toIsSeparable.two_mul_card_le_edges
    rw [hE, Finset.card_range] at this; exact this
  have hπμ : ∀ d, 1 ≤ d → d ≤ uCfg.μ → π d ≤ uCfg.μ := fun d h1 h2 =>
    (Finset.mem_Icc.mp (hmap d (Finset.mem_Icc.mpr ⟨h1, h2⟩))).2
  let q := activeColors uCfg.μ η
  sep_step
  sep_for
    (fun t (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ ×
        List ℕ × List ℕ) =>
      let (kv, idv, lvv, cuv, cvv, cu2v, cv2v, uv, vv, wvv, e1v, e2v, bv, bL, rL) := st
      ⟨[uH, uCfg.dictH, q, ids, U.card, ufBuf, recBuf,
        kv, t, idv, lvv, cuv, cvv, cu2v, cv2v, uv, vv, wvv, e1v, e2v, bv],
       ds,
       ∃ kFans, CollectRelabInv uCfg η U idMap idsL π t kv bL rL kFans,
       390 * (U.card - t) + 15,
       [ufan3DS w uH uCfg G U idMap ds, Assn.list ids idsL,
        Assn.list ufBuf bL, Assn.list recBuf rL]⟩)
    with ⟨kv, idv, lvv, cuv, cvv, cu2v, cv2v, uv, vv, wvv, e1v, e2v, bv, bL, rL⟩
  · rcases hinv with ⟨kFans, hinv⟩
    have hidx_ids : t < idsL.length := by omega
    obtain ⟨hid_lt_m, f0, hslot'⟩ := ids_mem_spec hidsFin (List.getElem_mem hidx_ids)
    have hf0U : f0 ∈ U := hI.id_mem_U _ _ hslot'
    have hid_eq : idsL[t]'hidx_ids = idsL.getD t 0 :=
      (List.getD_eq_getElem _ 0 hidx_ids).symm
    have hslot : idMap (idsL.getD t 0) = some f0 := hid_eq ▸ hslot'
    have huf0 : IsUFan G uCfg.μ χ f0 := hU.mem_ufan f0 hf0U
    have hcu_Icc := Finset.mem_Icc.mp (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp huf0.colorCenter_miss).1)
    have hcv_Icc := Finset.mem_Icc.mp (Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp huf0.colorLeaf₁_miss).1)
    have hcw_eq : f0.colorLeaf₂ = f0.colorLeaf₁ := huf0.colorLeaf₁_eq_leaf₂.symm
    have hcu_ne0 : f0.colorCenter ≠ 0 := by omega
    have hcv_ne0 : f0.colorLeaf₁ ≠ 0 := by omega
    have hr_len : rL.length = 9 := hinv.rec_len
    sep_step
    sep_step from (uCfg, G, U, idMap, ds, rL)
    -- Read `cu`, `cv` from `recBuf` (`ufan3Record (some f0)`)
    rw [hslot']
    have hrec_eq : ufan3Record (some f0) =
        [1, f0.center, f0.leaf₁, f0.leaf₂, f0.edge₁, f0.edge₂,
         f0.colorCenter, f0.colorLeaf₁, f0.colorLeaf₂] := rfl
    sep_step; simp only [hrec_eq] at hcu; subst hcu
    sep_step; simp only [hrec_eq] at hcv; subst hcv
    sep_step from (uCfg.dictH, uCfg.μ, s, tP, sortedL, lowL, π) with hcu2
    sep_step from (uCfg.dictH, uCfg.μ, s, tP, sortedL, lowL, π) with hcv2
    simp only [hcu_ne0, ↓reduceIte] at hcu2; subst hcu2
    simp only [hcv_ne0, ↓reduceIte] at hcv2; subst hcv2
    sep_step
    · -- `q < π f0.colorCenter`: skip
      sep_run
      exact ⟨kFans, {
        t_le := by omega
        kept_eq := hinv.kept_eq
        kept_le := by have := hinv.kept_le; omega
        nodup := hinv.nodup
        mem_iff := fun g => by
          rw [hinv.mem_iff g]
          constructor
          · rintro ⟨j, hj, f', hf'U, hjs, rfl, h1, h2⟩
            exact ⟨j, by omega, f', hf'U, hjs, rfl, h1, h2⟩
          · rintro ⟨j, hj, f', hf'U, hjs, rfl, h1, h2⟩
            by_cases hj_eq : j = t
            · subst hj_eq; rw [hslot] at hjs; cases hjs; omega
            · exact ⟨j, by omega, f', hf'U, hjs, rfl, h1, h2⟩
        buf := hinv.buf
        rec_len := by simp [ufan3Record]
      }⟩
    · sep_step
      · -- `q < π f0.colorLeaf₁`: skip
        sep_run
        exact ⟨kFans, {
          t_le := by omega
          kept_eq := hinv.kept_eq
          kept_le := by have := hinv.kept_le; omega
          nodup := hinv.nodup
          mem_iff := fun g => by
            rw [hinv.mem_iff g]
            constructor
            · rintro ⟨j, hj, f', hf'U, hjs, rfl, h1, h2⟩
              exact ⟨j, by omega, f', hf'U, hjs, rfl, h1, h2⟩
            · rintro ⟨j, hj, f', hf'U, hjs, rfl, h1, h2⟩
              by_cases hj_eq : j = t
              · subst hj_eq; rw [hslot] at hjs; cases hjs; omega
              · exact ⟨j, by omega, f', hf'U, hjs, rfl, h1, h2⟩
          buf := hinv.buf
          rec_len := by simp [ufan3Record]
        }⟩
      · -- Both colors `≤ q`: store `relabelUFan3 π f0` in `ufBuf + 8 * kv`
        have hkv_lt : kv < U.card := by have := hinv.kept_le; omega
        have h8kv_lt : 8 * kv + 8 ≤ 4 * uCfg.m := by omega
        have h8kv_w : 8 * kv < 2 ^ w := by have := hW.rec_lt; omega
        have hkv1_w : kv + 1 < 2 ^ w := by have := hW.rec_lt; omega
        have hbL_len : bL.length = 4 * uCfg.m := hinv.buf.1
        sep_step; simp only [hrec_eq] at hu; subst hu
        sep_step; simp only [hrec_eq] at hv; subst hv
        sep_step; simp only [hrec_eq] at hwv; subst hwv
        sep_step; simp only [hrec_eq] at he1; subst he1
        sep_step; simp only [hrec_eq] at he2; subst he2
        sep_run
        have hnot_mem : relabelUFan3 π f0 ∉ kFans := by
          intro hm
          obtain ⟨j, hj, f', hf'U, hjs, heq, _, _⟩ := (hinv.mem_iff _).mp hm
          have huf' : IsUFan G uCfg.μ χ f' := hU.mem_ufan f' hf'U
          have hcu'_Icc : f'.colorCenter ∈ Finset.Icc 1 uCfg.μ :=
            Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp huf'.colorCenter_miss).1
          have hcv'_Icc : f'.colorLeaf₁ ∈ Finset.Icc 1 uCfg.μ :=
            Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp huf'.colorLeaf₁_miss).1
          have hcw'_Icc : f'.colorLeaf₂ ∈ Finset.Icc 1 uCfg.μ :=
            Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp huf'.colorLeaf₂_miss).1
          have hcw_Icc : f0.colorLeaf₂ ∈ Finset.Icc 1 uCfg.μ :=
            Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp huf0.colorLeaf₂_miss).1
          have hf_eq : f0 = f' := by
            cases f0; cases f'; simp only [relabelUFan3, UFan3.mk.injEq] at heq ⊢
            rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, h1, h2, h3⟩
            exact ⟨rfl, rfl, rfl, rfl, rfl,
              hinj (Finset.mem_Icc.mpr hcu_Icc) hcu'_Icc h1,
              hinj (Finset.mem_Icc.mpr hcv_Icc) hcv'_Icc h2,
              hinj hcw_Icc hcw'_Icc h3⟩
          subst hf_eq
          have hidx_ne : idsL.getD j 0 ≠ idsL.getD t 0 := by
            have h1 : idsL.getD j 0 = idsL[j]'(by omega) := List.getD_eq_getElem _ 0 (by omega)
            have h2 : idsL.getD t 0 = idsL[t]'hidx_ids := List.getD_eq_getElem _ 0 hidx_ids
            intro heq_id
            rw [h1, h2] at heq_id
            have hfin : (⟨j, by omega⟩ : Fin idsL.length) = ⟨t, hidx_ids⟩ :=
              List.nodup_iff_injective_getElem.mp hidsNd heq_id
            cases hfin; omega
          exact hidx_ne (hI.id_inj _ _ f0 hjs hslot)
        have hbuf' := ufan3BufInv_push hinv.buf (relabelUFan3 π f0) (by rw [← hinv.kept_eq]; omega)
        refine Exists.intro (kFans ++ [relabelUFan3 π f0]) ?_
        exact {
          t_le := by omega
          kept_eq := by simp [hinv.kept_eq]
          kept_le := by have := hinv.kept_le; omega
          nodup := List.nodup_append.mpr ⟨hinv.nodup, List.nodup_singleton _,
            fun a ha b hb => by simp at hb; subst hb; exact fun h => hnot_mem (h ▸ ha)⟩
          mem_iff := fun g => by
            rw [List.mem_append, List.mem_singleton, hinv.mem_iff g]
            constructor
            · rintro (⟨j, hj, f', hf'U, hjs, rfl, h1, h2⟩ | rfl)
              · exact ⟨j, by omega, f', hf'U, hjs, rfl, h1, h2⟩
              · exact ⟨t, by omega, f0, hf0U, hslot, rfl, by omega, by omega⟩
            · rintro ⟨j, hj, f', hf'U, hjs, rfl, h1, h2⟩
              by_cases hj_eq : j = t
              · subst hj_eq; rw [hslot] at hjs; cases hjs; exact Or.inr rfl
              · exact Or.inl ⟨j, by omega, f', hf'U, hjs, rfl, h1, h2⟩
          buf := by
            rw [← hinv.kept_eq] at hbuf'
            simpa only [relabelUFan3, hcw_eq] using hbuf'
          rec_len := by simp [ufan3Record]
        }
  · -- Loop exit: `t = U.card`
    rcases hinv with ⟨kFans, hinv⟩
    have hfin : kFans.toFinset = activeFilter uCfg.μ η (relabelUFans π U) := by
      ext g
      rw [List.mem_toFinset, hinv.mem_iff g]
      constructor
      · rintro ⟨j, _, f0, hf0U, _, rfl, h1, h2⟩
        exact (relabelUFan3_mem_activeFilter_iff hU hf0U hmap).mpr ⟨h1, h2⟩
      · intro hg
        have hg_rel : g ∈ relabelUFans π U := (Finset.mem_filter.mp hg).1
        obtain ⟨f0, hf0U, rfl⟩ := Finset.mem_image.mp hg_rel
        obtain ⟨h1, h2⟩ := (relabelUFan3_mem_activeFilter_iff hU hf0U hmap).mp hg
        obtain ⟨id0, hid0_lt, hid0_slot⟩ := hI.U_mem_id f0 hf0U
        have hid0_mem : id0 ∈ idsL := by
          rw [← List.mem_toFinset, hidsFin, ufan3IdSet, Finset.mem_filter, Finset.mem_range]
          exact ⟨by have := hI.fresh_le; omega, by rw [hid0_slot]; simp⟩
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hid0_mem
        refine ⟨j, by omega, f0, hf0U, ?_, rfl, h1, h2⟩
        rw [List.getD_eq_getElem _ 0 hj, hget]; exact hid0_slot
    have hkeq := hinv.kept_eq
    have hkle := hinv.kept_le
    have hnd := hinv.nodup
    have hbuf := hinv.buf
    have hrl := hinv.rec_len
    sep_step
    sep_exists uH, ids, ufBuf, recBuf, bL, rL, kFans
  · -- Loop entry
    exact ⟨[], {
      t_le := Nat.zero_le _
      kept_eq := rfl
      kept_le := le_rfl
      nodup := List.nodup_nil
      mem_iff := fun g => by simp
      buf := ⟨List.length_replicate, by simp, fun j hj => by simp at hj⟩
      rec_len := hrecL0
    }⟩

/-! ### Procedure 3: `spRebuildUFans` -/

/-- Clear `UFan3DS`, rewrite its header, initialize it empty, and insert the `kept` packed
u-fans from `ufBuf[0..8*kept-1]`. Preserves `SubColoringDS` and all non-tag-`1` dictionary keys. -/
wram_def spRebuildUFans (fU3Clear fU3WriteHdr fU3Init fU3Insert : ℕ) (cH, uH, ufBuf, kept) {
  recBase := mem[uH + 2]
  freeIdBase := mem[uH + 3]
  ownerBase := mem[uH + 4]
  activeBase := mem[uH + 5]
  m := mem[uH + 6]
  mu := mem[uH + 7]
  D := mem[uH + 8]
  r := fU3Clear(uH)
  r := fU3WriteHdr(uH, recBase, freeIdBase, ownerBase, activeBase, m, mu, D)
  r := fU3Init(uH)
  for j in 0 .. kept {
    base := 8 * j
    u := mem[ufBuf + base]
    v := mem[ufBuf + base + 1]
    wv := mem[ufBuf + base + 2]
    e1 := mem[ufBuf + base + 3]
    e2 := mem[ufBuf + base + 4]
    cu := mem[ufBuf + base + 5]
    cv := mem[ufBuf + base + 6]
    cw := mem[ufBuf + base + 7]
    res := fU3Insert(cH, uH, u, v, wv, e1, e2, cu, cv, cw)
    res := 0
  }
  return 0
}

/-- Specification of `spRebuildUFans`. -/
def spRebuildUFansSpec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) × List (UFan3 ℕ ℕ) × List ℕ) where
  pre := fun (cCfg, uCfg, G, χ', U_old, idMap_old, keptFans, bufL) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (ufBuf : ℕ),
      ⌜args = [cH, uH, ufBuf, keptFans.length] ∧
        SubColUFan3Compat cCfg uCfg ∧
        IsSeparable G cCfg.μ χ' keptFans.toFinset ∧
        UFan3BufInv uCfg.m keptFans bufL⌝ *
      subColoringDS w cH cCfg G χ' ds *
      ufan3DS w uH uCfg G U_old idMap_old ds *
      Assn.list ufBuf bufL
  post := fun (cCfg, uCfg, G, χ', _, _, keptFans, bufL) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (ufBuf : ℕ) (idMap' : ℕ → Option (UFan3 ℕ ℕ)),
      ⌜args = [cH, uH, ufBuf, keptFans.length] ∧ r = 0 ∧
        DictPreservesNonPsi ds ds'⌝ *
      subColoringDS w cH cCfg G χ' ds' *
      ufan3DS w uH uCfg G keptFans.toFinset idMap' ds' *
      Assn.list ufBuf bufL

theorem spRebuildUFans_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fU3Clear fU3WriteHdr fU3Init fU3Insert : ℕ}
    (hw : 8 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (spRebuildUFans fU3Clear fU3WriteHdr fU3Init fU3Insert))
    (isPriv : ℕ → Bool)
    (hU3Clear : OMeets (rdictOracle w dp isPriv) w p fU3Clear
      ((u3ClearSpec w).withCost fun x _ => 480 * x.1.m + 450))
    (hU3WriteHdr : OMeets (rdictOracle w dp isPriv) w p fU3WriteHdr
      ((u3WriteHeaderSpec.withCost fun _ _ => 80).toOSpec DictState))
    (hU3Init : OMeets (rdictOracle w dp isPriv) w p fU3Init
      (((u3InitSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hU3Insert : OMeets (rdictOracle w dp isPriv) w p fU3Insert
      ((u3InsertSpec w).withCost fun _ _ => 1350)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((spRebuildUFansSpec w).withCost fun x _ => 480 * x.2.1.m + 1460 * x.2.2.2.2.2.2.1.length + 720) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ', U_old, idMap_old, keptFans, bufL⟩ with hcompat hsep' hbuf
  sep_words
  -- Unfold `ufan3DS` briefly to read the 7 static header fields and extract metadata
  sep_apply ufan3DS_eq w uH uCfg G U_old idMap_old ds
  have hI := h; have hW := h_1
  have hE := hI.edges_eq
  have hends := hI.ends_lt
  have hKm := hI.dictCap_ge
  have hfit := hI.dictColorsFit
  sep_step; dsimp [UFan3Cfg.header] at hrecBase; subst hrecBase
  sep_step; dsimp [UFan3Cfg.header] at hfreeIdBase; subst hfreeIdBase
  sep_step; dsimp [UFan3Cfg.header] at hownerBase; subst hownerBase
  sep_step; dsimp [UFan3Cfg.header] at hactiveBase; subst hactiveBase
  sep_step; dsimp [UFan3Cfg.header] at hm; subst hm
  sep_step; dsimp [UFan3Cfg.header] at hmu; subst hmu
  sep_step; dsimp [UFan3Cfg.header] at hD; subst hD
  sep_apply ufan3DS_intro hI hW
  -- Clear, rewrite header, and initialize empty `ufan3DS`
  sep_step from (uCfg, G, U_old, idMap_old) with hpres0 hready0
  sep_apply subColoringDS_of_preservesNonPsi hpres0
  sep_step from uCfg
  have hfit0 : SubDictColorsFit uCfg.μ ds_1 := hfit.of_eq_colors (hpres0 keyDictColors (by decide)).symm
  have hkfit0 : SubDictKeysFit uCfg.n ds_1 := hI.dictKeysFit.of_preservesNonPsi hpres0
  sep_step from (uCfg, G, ds_1) with _
  -- Loop: insert `keptFans[j]` for `j in 0 .. keptFans.length`
  sep_for
    (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ ×
        (ℕ → Option (UFan3 ℕ ℕ)) × DictState) =>
      let (bv, uv, vv, wvv, e1v, e2v, cuv, cvv, cwv, resv, idMapCur, dsCur) := st
      ⟨[cH, uH, ufBuf, keptFans.length, uCfg.recBase, uCfg.freeIdBase, uCfg.edgeOwnerBase,
        uCfg.activeFansBase, uCfg.m, uCfg.μ, uCfg.dictH, 0,
        j, bv, uv, vv, wvv, e1v, e2v, cuv, cvv, cwv, resv],
       dsCur,
       j ≤ keptFans.length ∧ DictPreservesNonPsi ds_1 dsCur,
       1445 * (keptFans.length - j) + 15,
       [subColoringDS w cH cCfg G χ' dsCur,
        ufan3DS w uH uCfg G (keptFans.take j).toFinset idMapCur dsCur,
        Assn.list ufBuf bufL]⟩)
    with ⟨bv, uv, vv, wvv, e1v, e2v, cuv, cvv, cwv, resv, idMapCur, dsCur⟩
  · have h8j_w : 8 * j < 2 ^ w := by have := hbuf.2.1; have := hW.rec_lt; omega
    have hb_len : bufL.length = 4 * uCfg.m := hbuf.1
    have h8j_bound : 8 * j + 7 < bufL.length := by have := hbuf.2.1; omega
    have hget_f : ∀ k (hk : k < 8), bufL[8 * j + k]'(by omega) =
        (ufan3BufEntry (keptFans[j]'hhi)).getD k 0 := fun k hk => by
      rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hbuf.2.2 j hhi k hk
    have hget0 : bufL[8 * j]'(by omega) = (keptFans[j]'hhi).center := by
      have h0 := hget_f 0 (by omega); simpa [ufan3BufEntry] using h0
    have hget1 : bufL[8 * j + 1]'(by omega) = (keptFans[j]'hhi).leaf₁ := by
      have h1 := hget_f 1 (by omega); simpa [ufan3BufEntry] using h1
    have hget2 : bufL[8 * j + 2]'(by omega) = (keptFans[j]'hhi).leaf₂ := by
      have h2 := hget_f 2 (by omega); simpa [ufan3BufEntry] using h2
    have hget3 : bufL[8 * j + 3]'(by omega) = (keptFans[j]'hhi).edge₁ := by
      have h3 := hget_f 3 (by omega); simpa [ufan3BufEntry] using h3
    have hget4 : bufL[8 * j + 4]'(by omega) = (keptFans[j]'hhi).edge₂ := by
      have h4 := hget_f 4 (by omega); simpa [ufan3BufEntry] using h4
    have hget5 : bufL[8 * j + 5]'(by omega) = (keptFans[j]'hhi).colorCenter := by
      have h5 := hget_f 5 (by omega); simpa [ufan3BufEntry] using h5
    have hget6 : bufL[8 * j + 6]'(by omega) = (keptFans[j]'hhi).colorLeaf₁ := by
      have h6 := hget_f 6 (by omega); simpa [ufan3BufEntry] using h6
    have hget7 : bufL[8 * j + 7]'(by omega) = (keptFans[j]'hhi).colorLeaf₂ := by
      have h7 := hget_f 7 (by omega); simpa [ufan3BufEntry] using h7
    sep_step
    sep_step; rw [hget0] at hu; subst hu
    sep_step; rw [hget1] at hv; subst hv
    sep_step; rw [hget2] at hwv; subst hwv
    sep_step; rw [hget3] at he1; subst he1
    sep_step; rw [hget4] at he2; subst he2
    sep_step; rw [hget5] at hcu; subst hcu
    sep_step; rw [hget6] at hcv; subst hcv
    sep_step; rw [hget7] at hcw; subst hcw
    have hsub_j : (keptFans.take j).toFinset ⊆ keptFans.toFinset := fun x hx =>
      List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
    have hsep_j : IsSeparable G cCfg.μ χ' (keptFans.take j).toFinset := hsep'.subset hsub_j
    have hsub_j1 : insert (keptFans[j]'hhi) (keptFans.take j).toFinset ⊆ keptFans.toFinset := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact List.mem_toFinset.mpr (List.getElem_mem hhi)
      · exact hsub_j hx'
    have hsep_j1 : IsSeparable G cCfg.μ χ' (insert (keptFans[j]'hhi) (keptFans.take j).toFinset) :=
      hsep'.subset hsub_j1
    have hn_eq := hcompat.n_eq
    have hm_eq := hcompat.m_eq
    have hμ_eq := hcompat.μ_eq
    have hD_eq := hcompat.dictH_eq
    have hK_eq := hcompat.dictK_eq
    sep_step from (cCfg, uCfg, G, χ', (keptFans.take j).toFinset, idMapCur) with hpres_step hres
    have h1 := hres.1 hsep_j1
    have hres_pos : res ≠ 0 := by
      intro h0; rw [h0] at h1; simp at h1
    have hU_next_eq : U' = (keptFans.take (j + 1)).toFinset := by
      simp only [hres_pos, ↓reduceIte, Option.some.injEq] at h1
      rw [h1, List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some,
        List.toFinset_append]
      ext x; simp [or_comm]
    subst hU_next_eq
    sep_run
    exact hinv_1.trans hpres_step
  · -- Loop exit: `j = keptFans.length`
    have htake_all : keptFans.take keptFans.length = keptFans := List.take_length
    rw [htake_all]
    have hpres_all : DictPreservesNonPsi ds dsCur := hpres0.trans hinv_1
    sep_run

/-! ### Procedure 4: `spBuildPerm` (Claim 5.2 permutation construction) -/

/-- Run frequency counting, counting sort, rank replacement, and unused-color filling on a
`5 * m`-word working buffer `work5m` (which is zeroed back to `Assn.free work5m (5 * m)` before
returning). Stores `s` at `outPair[0]` and `t` at `outPair[1]`. -/
wram_def spBuildPerm
    (fCopyIds fCountFreq fBucketPre fBucketScat fReplaceRank fFillLow fZero : ℕ)
    (uH, sorted, lowUnused, work5m, recBuf, outPair) {
  m := mem[uH + 6]
  D := mem[uH + 8]
  ids := work5m
  usedCol := work5m + m
  freq := work5m + 2 * m
  bucket := work5m + 3 * m
  highUsed := work5m + 4 * m
  sz := fCopyIds(uH, ids)
  s := fCountFreq(uH, D, ids, sz, usedCol, freq, recBuf)
  r := fBucketPre(freq, bucket, sz, s)
  r := fBucketScat(usedCol, freq, bucket, sorted, sz, s)
  t := fReplaceRank(D, usedCol, sorted, highUsed, s)
  t2 := fFillLow(D, highUsed, lowUnused, s, t)
  mem[outPair] := s
  mem[outPair + 1] := t
  r := fZero(ids, sz)
  r := fZero(usedCol, m)
  r := fZero(freq, m)
  r := fZero(highUsed, m)
  return 0
}

/-- Specification of `spBuildPerm` (requires `1 ≤ U.card` so `sz = U.card < m`). -/
def spBuildPermSpec (w : ℕ) :
    OSpec DictState (UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ))) where
  pre := fun (uCfg, G, χ, U, idMap) args ds =>
    ⨆ (uH : ℕ) (sorted : ℕ) (lowUnused : ℕ) (work5m : ℕ) (recBuf : ℕ) (outPair : ℕ),
      ⌜args = [uH, sorted, lowUnused, work5m, recBuf, outPair] ∧
        1 ≤ U.card ∧ IsSeparableUFans G uCfg.μ χ U ∧ DictTag2Empty ds⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.free sorted uCfg.m * Assn.free lowUnused uCfg.m *
      Assn.free work5m (5 * uCfg.m) * Assn.free recBuf 9 * Assn.free outPair 2
  post := fun (uCfg, G, _, U, idMap) args ds r ds' =>
    ⨆ (uH : ℕ) (sorted : ℕ) (lowUnused : ℕ) (work5m : ℕ) (recBuf : ℕ) (outPair : ℕ)
      (s : ℕ) (t : ℕ) (sortedL : List ℕ) (lowL : List ℕ) (highL : List ℕ) (recL : List ℕ),
      ⌜args = [uH, sorted, lowUnused, work5m, recBuf, outPair] ∧ r = 0 ∧
        s ≤ uCfg.m ∧ t ≤ s ∧ sortedL.length = uCfg.m ∧ lowL.length = uCfg.m ∧
        highL.length = uCfg.m ∧ recL.length = 9 ∧
        DictPreservesNonTag2 ds ds' ∧
        SortedPermLists uCfg.μ s t (usedColors U) sortedL lowL highL ∧
        PermDictInv sortedL lowL s t (permOfSorted sortedL lowL highL s t) ds' ∧
        (∀ p₁ p₂, p₁ ≤ p₂ → p₂ < s →
          colorFreq U (sortedL.getD p₂ 0) ≤ colorFreq U (sortedL.getD p₁ 0))⌝ *
      ufan3DS w uH uCfg G U idMap ds' *
      Assn.list sorted sortedL * Assn.list lowUnused lowL *
      Assn.free work5m (5 * uCfg.m) * Assn.list recBuf recL * Assn.list outPair [s, t]

theorem spBuildPerm_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyIds fCountFreq fBucketPre fBucketScat fReplaceRank fFillLow fZero : ℕ}
    (hw : 8 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (spBuildPerm fCopyIds fCountFreq fBucketPre fBucketScat fReplaceRank fFillLow fZero))
    (isPriv : ℕ → Bool)
    (hCopyIds : OMeets (rdictOracle w dp isPriv) w p fCopyIds
      (((u3CopyActiveIdsSpec w).withCost fun x _ => 30 * x.2.2.1.card + 55).toOSpec DictState))
    (hCountFreq : OMeets (rdictOracle w dp isPriv) w p fCountFreq
      ((spCountColorFreqSpec w).withCost fun x _ => 430 * x.2.2.2.1.card + 40))
    (hBucketPre : OMeets (rdictOracle w dp isPriv) w p fBucketPre
      ((spBucketCountAndPrefixSpec.withCost fun x _ => 35 * x.2.2.1 + 35 * x.2.1 + 40).toOSpec DictState))
    (hBucketScat : OMeets (rdictOracle w dp isPriv) w p fBucketScat
      (((spBucketScatterAndZeroSpec w).withCost fun x _ => 45 * x.2.2.1 + 35 * x.2.1 + 80).toOSpec DictState))
    (hReplaceRank : OMeets (rdictOracle w dp isPriv) w p fReplaceRank
      ((spReplaceTag2WithRankSpec w).withCost fun x _ => 125 * x.2.2.2.2.1 + 60))
    (hFillLow : OMeets (rdictOracle w dp isPriv) w p fFillLow
      ((spFillLowUnusedSpec w).withCost fun x _ => 110 * x.2.2.2.2.1 + 50))
    (hZero : OMeets (rdictOracle w dp isPriv) w p fZero
      ((arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((spBuildPermSpec w).withCost fun x _ => 800 * x.1.m + 560) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨uCfg, G, χ, U, idMap⟩ with hUpos hU hempty2
  sep_apply (show Assn.free work5m (5 * uCfg.m) = Assn.list work5m (List.replicate (5 * uCfg.m) 0) by rfl)
  sep_words
  -- Extract metadata and read `m, D` from `uH`
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hI := h; have hW := h_1
  have hE := hI.edges_eq
  have hopen := hI.dictOpen
  have hcap := hI.dictCap
  have hKm := hI.dictCap_ge
  have hfit := hI.dictColorsFit
  have hkey2 : KeyInRange ds 2 := by
    obtain ⟨f0, hf0⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    have huf0 := hU.mem_ufan f0 hf0
    have hn_pos : 0 < uCfg.n := by
      have := hI.ends_lt f0.edge₁ huf0.edge₁_mem f0.center (by rw [huf0.ends_edge₁]; simp)
      omega
    exact hI.dictKeysFit.keyInRange_of_lt (u := 0) (t := 2) hn_pos (by omega)
  have h2U : 2 * U.card ≤ uCfg.m := by
    have := hU.toIsSeparable.two_mul_card_le_edges
    rw [hE, Finset.card_range] at this; exact this
  have hU_lt_m : U.card < uCfg.m := by omega
  have hw5_end : work5m + 5 * uCfg.m ≤ 2 ^ w := by
    have h5 : (List.replicate (5 * uCfg.m) 0) ≠ [] →
        work5m + (List.replicate (5 * uCfg.m) 0).length ≤ 2 ^ w := by assumption
    have h5' := h5 (by simp; omega)
    simp at h5'; exact h5'
  -- Split `work5m` (`5 * m`) into `ids_used (U.card) * ids_rest (m - U.card) * usedCol * freq * bucket * highUsed`
  sep_apply (show Assn.list work5m (List.replicate (5 * uCfg.m) 0) =
      Assn.list work5m (List.replicate U.card 0) *
      Assn.free (work5m + U.card) (uCfg.m - U.card) *
      Assn.free (work5m + uCfg.m) uCfg.m *
      Assn.free (work5m + 2 * uCfg.m) uCfg.m *
      Assn.free (work5m + 3 * uCfg.m) uCfg.m *
      Assn.free (work5m + 4 * uCfg.m) uCfg.m by
    change Assn.free work5m (5 * uCfg.m) = _
    have h5 : 5 * uCfg.m = U.card + ((uCfg.m - U.card) + (uCfg.m + (uCfg.m + (uCfg.m + uCfg.m)))) := by omega
    rw [h5, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
    have ha1 : work5m + U.card + (uCfg.m - U.card) = work5m + uCfg.m := by omega
    have ha2 : work5m + uCfg.m + uCfg.m = work5m + 2 * uCfg.m := by omega
    have ha3 : work5m + 2 * uCfg.m + uCfg.m = work5m + 3 * uCfg.m := by omega
    have ha4 : work5m + 3 * uCfg.m + uCfg.m = work5m + 4 * uCfg.m := by omega
    rw [ha1, ha2, ha3, ha4]
    simp only [Assn.free]; ac_rfl)
  sep_apply (show Assn.free outPair 2 = Assn.list outPair [0, 0] by rfl)
  sep_step; dsimp [UFan3Cfg.header] at hm; subst hm
  sep_step; dsimp [UFan3Cfg.header] at hD; subst hD
  sep_apply ufan3DS_intro hI hW
  have hwm1 : work5m + uCfg.m < 2 ^ w := by omega
  have hwm2 : work5m + 2 * uCfg.m < 2 ^ w := by omega
  have hwm3 : work5m + 3 * uCfg.m < 2 ^ w := by omega
  have hwm4 : work5m + 4 * uCfg.m < 2 ^ w := by omega
  have h2m_w : 2 * uCfg.m < 2 ^ w := by have := hW.rec_lt; omega
  have h3m_w : 3 * uCfg.m < 2 ^ w := by have := hW.rec_lt; omega
  have h4m_w : 4 * uCfg.m < 2 ^ w := by have := hW.rec_lt; omega
  sep_step; sep_step; sep_step; sep_step; sep_step
  -- 1. Copy active IDs into `ids = work5m`
  sep_step from (uCfg, G, U, idMap, ds, List.replicate U.card 0) with hidsNd hidsFin
  have hidsLen : l.length = U.card := ids_length_eq_card hI.card_idSet_eq hidsNd hidsFin
  -- 2. Count color frequencies in tag-2
  sep_step from (uCfg, G, χ, U, idMap, l) with hpres1 hrecLen htable
  subst hs
  have hs_le_m : (usedColors U).card ≤ uCfg.m := by have := htable.s_le; have := htable.cap_le; omega
  have hused_len : usedL.length = uCfg.m := htable.usedL_len
  have hfreq_len : freqL.length = uCfg.m := htable.freqL_len
  have hfb : ∀ i < (usedColors U).card, 1 ≤ freqL.getD i 0 ∧ freqL.getD i 0 ≤ U.card := fun i hi => by
    have hmb := htable.mem_bounds i (by omega)
    rw [List.getD_eq_getElem _ 0 (by omega)]
    refine ⟨hmb.2.2.1, ?_⟩
    rw [hmb.2.2.2]; exact colorFreq_le_card U _
  -- 3. Bucket count & prefix sums
  sep_step from (uCfg.m, U.card, (usedColors U).card, freqL) with hblen hb_eq hb_hi hb_zero
  -- 4. Bucket scatter & zero `bucket`
  have hmw : uCfg.m + 1 < 2 ^ w := by have := hW.rec_lt; omega
  have hfb2 : ∀ i < (usedColors U).card, 1 ≤ freqL.getD i 0 ∧ freqL.getD i 0 ≤ U.card ∧
      freqL.getD i 0 = colorFreq U (usedL.getD i 0) := fun i hi => by
    have hmb := htable.mem_bounds i (by omega)
    refine ⟨(hfb i hi).1, (hfb i hi).2, ?_⟩
    rw [List.getD_eq_getElem _ 0 (by omega), List.getD_eq_getElem _ 0 (by omega)]
    exact hmb.2.2.2
  have hused_nd : (usedL.take (usedColors U).card).Nodup := htable.nodup
  sep_step from (uCfg.m, U.card, (usedColors U).card, usedL, freqL, bL, colorFreq U) with
    hslen hsnd hsfin hanti
  -- 5. Replace tag-2 counting entries with ranks and collect `highUsed`
  have hopen1 : ds_1 (3, 0) = some uCfg.dictH := (hpres1 (3, 0) (by decide)).trans hopen
  have hcap1 : ds_1 (3, 1) = some uCfg.dictK := (hpres1 (3, 1) (by decide)).trans hcap
  have hfit1 : SubDictColorsFit uCfg.μ ds_1 := hfit.of_eq_colors (hpres1 keyDictColors (by decide))
  have hkey2_1 : KeyInRange ds_1 2 := fun B hB =>
    hkey2 B ((hpres1 keyDictKeys (by decide)).symm.trans hB)
  have hused_sub : usedColors U ⊆ Finset.Icc 1 uCfg.μ := usedColors_subset_Icc hU.toIsSeparable
  have hused_fin : (usedL.take (usedColors U).card).toFinset = usedColors U := by
    ext c
    rw [List.mem_toFinset, ← colorFreq_pos_iff_mem_usedColors]
    exact (htable.cnt_pos_iff c).symm
  have hsorted_fin : (sortedL.take (usedColors U).card).toFinset = usedColors U := by
    rw [hsfin, hused_fin]
  have htag1 : ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds_1 k ≠ none → k.1 = 2 ∧ k.2 ∈ usedL.take (usedColors U).card := by
    intro k hk hne
    obtain ⟨hk1, idx, hi_idx, heq_k2⟩ := htable.tag2_only k hk hne
    refine ⟨hk1, ?_⟩
    have hlt_take : idx < (usedL.take (usedColors U).card).length := by rw [List.length_take, hused_len]; omega
    have hmem : (usedL.take (usedColors U).card)[idx]'hlt_take ∈ usedL.take (usedColors U).card := List.getElem_mem hlt_take
    simpa [heq_k2] using hmem
  have hμw := hW.μ_lt
  sep_step from (uCfg.dictH, uCfg.dictK, uCfg.m, uCfg.μ, (usedColors U).card, usedColors U, usedL, sortedL) with
    hts hhlen hpres2 hhnd hhfin hdict2 htag2
  -- 6. Fill low unused colors into tag-2
  have hopen2 : ds_2 (3, 0) = some uCfg.dictH :=
    ((hpres1.trans hpres2) (3, 0) (by decide)).trans hopen
  have hcap2 : ds_2 (3, 1) = some uCfg.dictK :=
    ((hpres1.trans hpres2) (3, 1) (by decide)).trans hcap
  have hfit2 : SubDictColorsFit uCfg.μ ds_2 :=
    hfit.of_eq_colors ((hpres1.trans hpres2) keyDictColors (by decide))
  have hkey2_2 : KeyInRange ds_2 2 := fun B hB =>
    hkey2 B (((hpres1.trans hpres2) keyDictKeys (by decide)).symm.trans hB)
  sep_step from (uCfg.dictH, uCfg.dictK, uCfg.m, uCfg.μ, (usedColors U).card, t, usedColors U, sortedL, highL) with
    hllen hpres3 hSPL hPD
  -- Write `s` and `t` to `outPair`
  sep_step; sep_step
  -- Zero `ids[0..U.card-1], usedCol, freq, highUsed` (`bucket` is already `Assn.free`)
  sep_step from l
  sep_step from usedL
  sep_step from freqL
  sep_step from highL
  -- Re-merge `work5m` back into `Assn.free work5m (5 * uCfg.m)`
  sep_apply (show Assn.free work5m l.length * Assn.free (work5m + U.card) (uCfg.m - U.card) *
      Assn.free (work5m + uCfg.m) uCfg.m *
      Assn.free (work5m + 2 * uCfg.m) uCfg.m * Assn.free (work5m + 3 * uCfg.m) uCfg.m *
      Assn.free (work5m + 4 * uCfg.m) uCfg.m = Assn.free work5m (5 * uCfg.m) by
    rw [hidsLen]
    have h5 : 5 * uCfg.m = U.card + ((uCfg.m - U.card) + (uCfg.m + (uCfg.m + (uCfg.m + uCfg.m)))) := by omega
    rw [h5, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
    have ha1 : work5m + U.card + (uCfg.m - U.card) = work5m + uCfg.m := by omega
    have ha2 : work5m + uCfg.m + uCfg.m = work5m + 2 * uCfg.m := by omega
    have ha3 : work5m + 2 * uCfg.m + uCfg.m = work5m + 3 * uCfg.m := by omega
    have ha4 : work5m + 3 * uCfg.m + uCfg.m = work5m + 4 * uCfg.m := by omega
    rw [ha1, ha2, ha3, ha4]; ac_rfl)
  have hpres_all : DictPreservesNonTag2 ds ds_3 := (hpres1.trans hpres2).trans hpres3
  sep_apply ufan3DS_of_preservesNonTag2 (hpres2.trans hpres3)
  sep_step
  sep_exists uH, sorted, lowUnused, work5m, recBuf, outPair, (usedColors U).card, t, sortedL, lowL, highL, recOut

/-! ### Procedure 5: `spRelabel` (full Claim 5.2 preprocessing) -/

/-- Full Claim 5.2 preprocessing (`amplify.tex:174-186`): counts color frequencies, sorts colors by
frequency, relabels `χ` and `U` via the tag-`2` permutation, filters to `[q] × [q]`, cleans tag-`2`,
and returns all `7 * m + 11` words of scratch zeroed. -/
wram_def spRelabel
    (fBuildPerm fRelabCol fCopyIds fCollectUF fRebuildUF fCleanPerm fZero : ℕ)
    (cH, uH, eta, scratch) {
  m := mem[cH + 1]
  mu := mem[cH + 2]
  D := mem[cH + 6]
  sorted := scratch
  lowUnused := scratch + m
  work5m := scratch + 2 * m
  recBuf := scratch + 7 * m
  outPair := scratch + 7 * m + 9
  r := fBuildPerm(uH, sorted, lowUnused, work5m, recBuf, outPair)
  s := mem[outPair]
  t := mem[outPair + 1]
  r := fRelabCol(cH, D, work5m, work5m + m, work5m + 2 * m)
  sz := fCopyIds(uH, work5m)
  bSize := mu / (2 * eta)
  q := 2 * eta * bSize
  kept := fCollectUF(uH, D, q, work5m, sz, work5m + m, recBuf)
  r := fRebuildUF(cH, uH, work5m + m, kept)
  r := fCleanPerm(D, sorted, lowUnused, s, t)
  r := fZero(sorted, m)
  r := fZero(lowUnused, m)
  r := fZero(work5m, sz)
  r := fZero(work5m + m, 4 * m)
  r := fZero(recBuf, 9)
  r := fZero(outPair, 2)
  return 0
}

/-- Specification of `spRelabel`: produces `(χ', U')` satisfying all Claim 5.2 guarantees,
restores `DictTag2Empty ds'` and zeroed scratch `Assn.free scratch (7 * cCfg.m + 11)`, in
`O(relabelSteps G U)` oracle steps. -/
def spRelabelSpec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, η) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (scratch : ℕ),
      ⌜args = [cH, uH, η, scratch] ∧
        1 ≤ U.card ∧
        SubColUFan3Compat cCfg uCfg ∧
        IsSeparableUFans G cCfg.μ χ U ∧
        1 ≤ η ∧ 10 * η ≤ cCfg.μ ∧
        DictTag2Empty ds⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.free scratch (7 * cCfg.m + 11)
  post := fun (cCfg, uCfg, G, χ, U, _, η) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (scratch : ℕ) (χ' : ℕ → Option ℕ)
      (U' : Finset (UFan3 ℕ ℕ)) (idMap' : ℕ → Option (UFan3 ℕ ℕ)),
      ⌜args = [cH, uH, η, scratch] ∧ r = 0 ∧
        G.IsPartialColoring cCfg.μ χ' ∧
        (∀ e ∈ G.edges, χ' e = none ↔ χ e = none) ∧
        IsSeparableUFans G cCfg.μ χ' U' ∧
        TypesInActive cCfg.μ η U' ∧
        3 * U.card ≤ 5 * U'.card ∧
        DictTag2Empty ds' ∧
        DictPreservesMeta ds ds'⌝ *
      subColoringDS w cH cCfg G χ' ds' *
      ufan3DS w uH uCfg G U' idMap' ds' *
      Assn.free scratch (7 * cCfg.m + 11)

theorem spRelabel_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fBuildPerm fRelabCol fCopyIds fCollectUF fRebuildUF fCleanPerm fZero : ℕ}
    (hw : 8 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (spRelabel fBuildPerm fRelabCol fCopyIds fCollectUF fRebuildUF fCleanPerm fZero))
    (isPriv : ℕ → Bool)
    (hBuildPerm : OMeets (rdictOracle w dp isPriv) w p fBuildPerm
      ((spBuildPermSpec w).withCost fun x _ => 800 * x.1.m + 560))
    (hRelabCol : OMeets (rdictOracle w dp isPriv) w p fRelabCol
      ((spRelabelColoringSpec w).withCost fun x _ => 560 * x.1.m + 640))
    (hCopyIds : OMeets (rdictOracle w dp isPriv) w p fCopyIds
      (((u3CopyActiveIdsSpec w).withCost fun x _ => 30 * x.2.2.1.card + 55).toOSpec DictState))
    (hCollectUF : OMeets (rdictOracle w dp isPriv) w p fCollectUF
      ((spCollectRelabeledUFansSpec w).withCost fun x _ => 410 * x.2.2.2.1.card + 55))
    (hRebuildUF : OMeets (rdictOracle w dp isPriv) w p fRebuildUF
      ((spRebuildUFansSpec w).withCost fun x _ => 480 * x.2.1.m + 1460 * x.2.2.2.2.2.2.1.length + 720))
    (hCleanPerm : OMeets (rdictOracle w dp isPriv) w p fCleanPerm
      (spCleanPermDictSpec.withCost fun x _ => 45 * x.2.2.1 + 45 * x.2.2.2.1 + 50))
    (hZero : OMeets (rdictOracle w dp isPriv) w p fZero
      ((arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((spRelabelSpec w).withCost fun x _ => 3200 * relabelSteps x.2.2.1 x.2.2.2.2.1) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, η⟩ with hUpos hcompat hU hη hμ hempty2
  have hm_eq := hcompat.m_eq
  have hμ_eq := hcompat.μ_eq
  have hD_eq := hcompat.dictH_eq
  sep_apply (show Assn.free scratch (7 * cCfg.m + 11) =
      Assn.list scratch (List.replicate (7 * cCfg.m + 11) 0) by rfl)
  sep_words
  have hsc_end : scratch + (7 * cCfg.m + 11) ≤ 2 ^ w := by
    have hsc : (List.replicate (7 * cCfg.m + 11) 0) ≠ [] →
        scratch + (List.replicate (7 * cCfg.m + 11) 0).length ≤ 2 ^ w := by assumption
    have hsc' := hsc (by simp)
    simp at hsc'; exact hsc'
  -- Split `scratch` (`7 * m + 11`) into `sorted (m) * lowUnused (m) * work5m (5 * m) * recBuf (9) * outPair (2)`
  sep_apply (show Assn.list scratch (List.replicate (7 * cCfg.m + 11) 0) =
      Assn.free scratch cCfg.m * Assn.free (scratch + cCfg.m) cCfg.m *
      Assn.free (scratch + 2 * cCfg.m) (5 * cCfg.m) *
      Assn.free (scratch + 7 * cCfg.m) 9 * Assn.free (scratch + 7 * cCfg.m + 9) 2 by
    change Assn.free scratch (7 * cCfg.m + 11) = _
    have hsplit : 7 * cCfg.m + 11 = cCfg.m + (cCfg.m + (5 * cCfg.m + (9 + 2))) := by omega
    rw [hsplit, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add']
    have ha1 : scratch + cCfg.m + cCfg.m = scratch + 2 * cCfg.m := by omega
    have ha2 : scratch + 2 * cCfg.m + 5 * cCfg.m = scratch + 7 * cCfg.m := by omega
    rw [ha1, ha2]
    ac_rfl)
  -- Read `m, mu, D` from `cH` and extract `hE, hproper, hWC`
  sep_apply subColoringDS_eq w cH cCfg G χ ds
  have hGC := h; have hSC := h_1; have hWC := h_2
  have hE := hGC.edges_eq
  have hproper := hSC.proper
  have hopen := hSC.dictOpen
  sep_step; dsimp [SubColCfg.header] at hm; subst hm
  sep_step; dsimp [SubColCfg.header] at hmu; subst hmu
  sep_step; dsimp [SubColCfg.header] at hD; subst hD
  sep_apply subColoringDS_intro hGC hSC hWC
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hIU := h_3; have hWU := h_4
  sep_apply ufan3DS_intro hIU hWU
  have h2U : 2 * U.card ≤ cCfg.m := by
    have := hU.toIsSeparable.two_mul_card_le_edges
    rw [hE, Finset.card_range] at this; exact this
  have hrel_ge : cCfg.m + 1 ≤ relabelSteps G U := by
    unfold relabelSteps; rw [hE, Finset.card_range]; omega
  -- Word bounds for scratch offsets
  have h2m_w : 2 * cCfg.m < 2 ^ w := by have := hWU.rec_lt; omega
  have h7m_w : 7 * cCfg.m < 2 ^ w := by have := hWU.rec_lt; omega
  sep_step; sep_step; sep_step; sep_step; sep_step
  -- 1. Build permutation in tag-2
  rw [← hm_eq]
  have hU_u : IsSeparableUFans G uCfg.μ χ U := hμ_eq ▸ hU
  sep_step from (uCfg, G, χ, U, idMap) with
    hsm hts hslen hllen hhlen hrecLen hpres1 hSPL hPD1 hanti
  sep_apply subColoringDS_of_preservesNonTag2 hpres1
  sep_step; sep_step
  -- 2. Relabel coloring using first `3 * m` of `work5m`
  sep_apply (show Assn.free (scratch + 2 * uCfg.m) (5 * uCfg.m) =
      Assn.free (scratch + 2 * uCfg.m) cCfg.m *
      Assn.free (scratch + 2 * uCfg.m + cCfg.m) cCfg.m *
      Assn.free (scratch + 2 * uCfg.m + 2 * cCfg.m) cCfg.m *
      Assn.free (scratch + 2 * uCfg.m + 3 * cCfg.m) (2 * cCfg.m) by
    have h5 : 5 * uCfg.m = cCfg.m + (cCfg.m + (cCfg.m + 2 * cCfg.m)) := by omega
    rw [h5, Assn.free_add', Assn.free_add', Assn.free_add']
    have ha1 : scratch + 2 * uCfg.m + cCfg.m + cCfg.m = scratch + 2 * uCfg.m + 2 * cCfg.m := by omega
    have ha2 : scratch + 2 * uCfg.m + 2 * cCfg.m + cCfg.m = scratch + 2 * uCfg.m + 3 * cCfg.m := by omega
    rw [ha1, ha2]; ac_rfl)
  let π := permOfSorted sortedL lowL highL s t
  have hmap : ∀ c ∈ Finset.Icc 1 cCfg.μ, π c ∈ Finset.Icc 1 cCfg.μ := fun _ hc => by
    rw [← hμ_eq]; exact hSPL.perm_mem_Icc (hμ_eq ▸ hc)
  have hinj : Set.InjOn π (Finset.Icc 1 cCfg.μ : Set ℕ) := hSPL.perm_injective.injOn
  have hsc3 : scratch + 2 * uCfg.m + cCfg.m < 2 ^ w := by omega
  have hsc4 : scratch + 2 * uCfg.m + 2 * cCfg.m < 2 ^ w := by omega
  sep_step from (cCfg, G, χ, s, t, sortedL, lowL, π) with hpres2
  have hPD2 : PermDictInv sortedL lowL s t π ds_2 := hPD1.of_preservesNonPhi hpres2
  sep_apply ufan3DS_of_preservesNonPhi hpres2
  -- Re-split `work5m` into `ids_used (U.card)`, `ids_rest (m - U.card)`, and `ufBuf (4 * m)`
  sep_apply (show Assn.free (scratch + 2 * uCfg.m) cCfg.m *
      Assn.free (scratch + 2 * uCfg.m + cCfg.m) cCfg.m *
      Assn.free (scratch + 2 * uCfg.m + 2 * cCfg.m) cCfg.m *
      Assn.free (scratch + 2 * uCfg.m + 3 * cCfg.m) (2 * cCfg.m) =
      Assn.list (scratch + 2 * uCfg.m) (List.replicate U.card 0) *
      Assn.free (scratch + 2 * uCfg.m + U.card) (uCfg.m - U.card) *
      Assn.free (scratch + 2 * uCfg.m + uCfg.m) (4 * uCfg.m) by
    have hsplit1 : Assn.free (scratch + 2 * uCfg.m) cCfg.m =
        Assn.list (scratch + 2 * uCfg.m) (List.replicate U.card 0) *
        Assn.free (scratch + 2 * uCfg.m + U.card) (uCfg.m - U.card) := by
      rw [show cCfg.m = U.card + (uCfg.m - U.card) by omega, Assn.free_add']; rfl
    have hsplit2 : Assn.free (scratch + 2 * uCfg.m + uCfg.m) (4 * uCfg.m) =
        Assn.free (scratch + 2 * uCfg.m + cCfg.m) cCfg.m *
        Assn.free (scratch + 2 * uCfg.m + 2 * cCfg.m) cCfg.m *
        Assn.free (scratch + 2 * uCfg.m + 3 * cCfg.m) (2 * cCfg.m) := by
      rw [show 4 * uCfg.m = cCfg.m + (cCfg.m + 2 * cCfg.m) by omega, Assn.free_add', Assn.free_add']
      have ha1 : scratch + 2 * uCfg.m + uCfg.m = scratch + 2 * uCfg.m + cCfg.m := by omega
      have ha2 : scratch + 2 * uCfg.m + cCfg.m + cCfg.m = scratch + 2 * uCfg.m + 2 * cCfg.m := by omega
      have ha3 : scratch + 2 * uCfg.m + 2 * cCfg.m + cCfg.m = scratch + 2 * uCfg.m + 3 * cCfg.m := by omega
      rw [ha1, ha2, ha3]; ac_rfl
    rw [hsplit1, hsplit2]; ac_rfl)
  -- 3. Copy active IDs into `work5m`
  sep_step from (uCfg, G, U, idMap, ds_2, List.replicate U.card 0) with hidsNd hidsFin
  have hidsLen : l.length = U.card := ids_length_eq_card hIU.card_idSet_eq hidsNd hidsFin
  -- Compute `bSize = mu / (2 * eta)` and `q = 2 * eta * bSize`
  have h2η_w : 2 * η < 2 ^ w := by have := hWC.μ_lt; omega
  have h2η_pos : 0 < 2 * η := by omega
  have hq_eq : 2 * η * (cCfg.μ / (2 * η)) = activeColors uCfg.μ η := by
    rw [hμ_eq]; rfl
  have hq_w : 2 * η * (cCfg.μ / (2 * η)) < 2 ^ w := by
    have hle : 2 * η * (cCfg.μ / (2 * η)) ≤ cCfg.μ := Nat.mul_div_le cCfg.μ (2 * η)
    have := hWC.μ_lt; omega
  sep_step; sep_step
  -- 4. Collect active relabeled u-fans into `ufBuf = work5m + m`
  have hmap_u : ∀ c ∈ Finset.Icc 1 uCfg.μ, π c ∈ Finset.Icc 1 uCfg.μ := hμ_eq ▸ hmap
  have hinj_u : Set.InjOn π (Finset.Icc 1 uCfg.μ : Set ℕ) := hμ_eq ▸ hinj
  sep_step from (uCfg, G, χ, U, idMap, η, s, t, l, sortedL, lowL, recL_1, π) with
    hkept_eq hkept_le hkeptNd hkeptFin hbufInv hrecLen2
  -- 5. Rebuild `UFan3DS` with `keptFans.toFinset = activeFilter μ η (relabelUFans π U)`
  have h52 := claim_5_2_of_permOfSorted (hμ_eq ▸ hproper) hU_u hη (hμ_eq ▸ hμ) hSPL hanti
  rcases h52 with ⟨hχ'_u, hnone'_u, hU'_u, hact'_u, h35_u⟩
  have hsep_kept : IsSeparable G cCfg.μ (relabelColoring π χ) keptFans.toFinset := by
    rw [hkeptFin, ← hμ_eq]; exact hU'_u.toIsSeparable
  sep_step from (cCfg, uCfg, G, relabelColoring π χ, U, idMap, keptFans, bufL) with hpres3
  have hPD3 : PermDictInv sortedL lowL s t π ds_3 := hPD2.of_preservesNonPsi hpres3
  -- 6. Clean tag-2 permutation entries
  have hopen3 : ds_3 (3, 0) = some cCfg.dictH := by
    have h1 := (hpres1 (3, 0) (by decide)).trans hopen
    have h2 := hpres2.eq_dictHandle.trans h1
    exact (hpres3 (3, 0) (by decide)).symm.trans h2
  have htag3 := hPD3.tag2_only
  sep_step from (cCfg.dictH, uCfg.m, s, t, sortedL, lowL) with _ _ hpres4 hempty4
  sep_apply subColoringDS_of_preservesNonTag2 hpres4
  sep_apply ufan3DS_of_preservesNonTag2 hpres4
  -- 7. Zero all scratch arrays back to `Assn.free scratch (7 * cCfg.m + 11)`
  sep_step from sortedL
  sep_step from lowL
  sep_step from l
  have h4m_w : 4 * uCfg.m < 2 ^ w := by have := hWU.rec_lt; omega
  have hbuf_len : bufL.length = 4 * uCfg.m := hbufInv.1
  sep_step from bufL
  sep_step from recL_2
  sep_step from [s, t]
  sep_apply (show Assn.free scratch uCfg.m * Assn.free (scratch + uCfg.m) uCfg.m *
      Assn.free (scratch + 2 * uCfg.m) l.length *
      Assn.free (scratch + 2 * uCfg.m + U.card) (uCfg.m - U.card) *
      Assn.free (scratch + 2 * uCfg.m + uCfg.m) (4 * uCfg.m) *
      Assn.free (scratch + 7 * uCfg.m) 9 * Assn.free (scratch + 7 * uCfg.m + 9) 2 =
      Assn.free scratch (7 * cCfg.m + 11) by
    rw [hidsLen]
    have hsplit : 7 * cCfg.m + 11 =
        uCfg.m + (uCfg.m + (U.card + ((uCfg.m - U.card) + (4 * uCfg.m + (9 + 2))))) := by omega
    rw [hsplit, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add',
      Assn.free_add', Assn.free_add']
    have ha1 : scratch + uCfg.m + uCfg.m = scratch + 2 * uCfg.m := by omega
    have ha2 : scratch + 2 * uCfg.m + U.card + (uCfg.m - U.card) = scratch + 2 * uCfg.m + uCfg.m := by omega
    have ha3 : scratch + 2 * uCfg.m + uCfg.m + 4 * uCfg.m = scratch + 7 * uCfg.m := by omega
    rw [ha1, ha2, ha3]; ac_rfl)
  rw [hkeptFin]
  have hχ' : G.IsPartialColoring cCfg.μ (relabelColoring π χ) := hμ_eq ▸ hχ'_u
  have hU' : IsSeparableUFans G cCfg.μ (relabelColoring π χ) (activeFilter uCfg.μ η (relabelUFans π U)) :=
    hμ_eq ▸ hU'_u
  have hact' : TypesInActive cCfg.μ η (activeFilter uCfg.μ η (relabelUFans π U)) :=
    hμ_eq ▸ hact'_u
  have hmeta_all : DictPreservesMeta ds ds_4 := fun k hk => by
    rw [hpres4 k (by omega), (hpres3 k (by omega)).symm, hpres2 k (by omega), hpres1 k (by omega)]
  sep_run

end VizingDet.Prog
