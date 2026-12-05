module

public import VizingDet.Sec8.UFan3InsertCore
public import Vizing.DS9.UCompClearDict

/-!
# Section 8 `Delete_𝒰`, `u3DeleteById`, and `u3Clear` for 3-color u-fans

Implements and verifies deletion and teardown for `UFan3DS` (`prelim.tex`, Section 3.5;
`ds.tex`, Section 8.1):

* `u3PushFreeId (uH, id)`: push a freed slot onto the free-ID stack (`MeetsPriv`, cost `55`).
* `u3DeleteById (fWriteRec fPushFree fIdxDel fDictDel) (uH, id)`: delete live slot `id` from
  `UFan3DS` in `420` oracle steps (`3` dictionary deletes), preserving `DictPreservesNonPsi`.
* `u3Delete (fReadOwner fSlotMatch fDeleteById) (uH, u, v, wv, e1, e2, cu, cv, cw)`: `Delete_𝒰(f)`
  proving `IsDeleteResult U f` (`VizingDet/Coloring/Queries.lean`) in `720` oracle steps
  (`≤ 3` dictionary deletes).
* `u3ClearDict (fDictDel) (uH)`: delete all tag-`1` (`ψ`) keys in `180 * m' + 80` oracle steps
  (`3 * |𝒰|` dictionary deletes), preserving `DictPreservesNonPsi`.
* `u3Clear (fClearDict fIdxClear fZero) (uH)`: clear `UFan3DS` in `460 * m' + 450` oracle steps
  (`3 * |𝒰|` dictionary deletes), returning all five backing regions as `Assn.free` and restoring
  `ufan3ReadyState`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9

namespace VizingDet.Sec8

/-! ### `u3PushFreeId`: push a freed slot ID onto the free-ID stack -/

/-- Push slot `id` onto `freeIdBase[freeTop]` and increment `freeTop` in the header. -/
wram_def u3PushFreeId (uH, id) {
  freeTop := mem[uH + 1]
  freeIdBase := mem[uH + 3]
  mem[freeIdBase + freeTop] := id
  mem[uH + 1] := freeTop + 1
  return 0
}

/-- Word-parameterized specification of `u3PushFreeId`. -/
def u3PushFreeIdSpec (w : ℕ) : Spec (UFan3Cfg × ℕ × ℕ × List ℕ) where
  pre := fun (uCfg, freshId, freeTop, freeL) args =>
    ⨆ (uH : ℕ) (id : ℕ),
    ⌜args = [uH, id] ∧ freeTop < freeL.length ∧ freeTop + 1 < 2 ^ w⌝ *
    Assn.list uH (uCfg.header freshId freeTop) *
    Assn.list uCfg.freeIdBase freeL
  post := fun (uCfg, freshId, freeTop, freeL) args r =>
    ⨆ (uH : ℕ) (id : ℕ),
    ⌜args = [uH, id] ∧ r = 0⌝ *
    Assn.list uH (uCfg.header freshId (freeTop + 1)) *
    Assn.list uCfg.freeIdBase (freeL.set freeTop id)

theorem u3PushFreeId_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some u3PushFreeId) :
    MeetsPriv w p f ((u3PushFreeIdSpec w).withCost fun _ _ => 55) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨uCfg, freshId0, freeTop0, freeL⟩ with hft_lt hft_w
  sep_words
  sep_step; dsimp [UFan3Cfg.header] at hfreeTop; subst hfreeTop
  sep_step; dsimp [UFan3Cfg.header] at hfreeIdBase; subst hfreeIdBase
  sep_run

/-! ### Pure helper lemmas for `u3DeleteById` -/

private theorem freeTop_lt_of_some {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds : DictState}
    {freshId freeTop id : ℕ} {recL freeL ownerL : List ℕ} {f0 : UFan3 ℕ ℕ}
    (hI : UFan3Inv uCfg G U idMap ds freshId freeTop recL freeL ownerL)
    (hslot : idMap id = some f0) :
    freeTop < freshId := by
  have hid_lt : id < freshId := by
    by_contra hge
    rw [hI.id_ge_fresh id (by omega)] at hslot; cases hslot
  have hlen : (freeL.take freeTop).length = freeTop := by
    rw [List.length_take]; have := hI.freeL_len; have := hI.fresh_le; have := hI.freeTop_le; omega
  have hsub : (freeL.take freeTop).toFinset ⊆ (Finset.range freshId).erase id := by
    intro j hj
    rw [List.mem_toFinset] at hj
    obtain ⟨hj_lt, hj_none⟩ := (hI.free_mem_iff j).mp hj
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr hj_lt⟩
    rintro rfl; rw [hslot] at hj_none; cases hj_none
  have hcard1 : (freeL.take freeTop).toFinset.card = freeTop := by
    rw [List.toFinset_card_of_nodup hI.free_nodup, hlen]
  have hcard2 : ((Finset.range freshId).erase id).card = freshId - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hid_lt), Finset.card_range]
  have hle := Finset.card_le_card hsub
  omega

private theorem take_set_push {freeL : List ℕ} {freeTop id : ℕ}
    (hft : freeTop < freeL.length) :
    (freeL.set freeTop id).take (freeTop + 1) = freeL.take freeTop ++ [id] := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_set, List.length_append, List.length_singleton]
    omega
  · intro i hi1 hi2
    simp only [List.getElem_take, List.getElem_set]
    by_cases hlt : i < freeTop
    · rw [List.getElem_append_left (by rw [List.length_take]; omega), List.getElem_take]
      simp [show freeTop ≠ i by omega]
    · have hi_eq : i = freeTop := by
        simp only [List.length_take, List.length_set] at hi1; omega
      subst hi_eq
      rw [List.getElem_append_right (by rw [List.length_take]; omega)]
      simp [List.length_take, Nat.le_of_lt hft]

private theorem u3Delete_psiDict {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds : DictState}
    {id : ℕ} {f0 : UFan3 ℕ ℕ}
    (hpsi : Psi3DictInv idMap ds)
    (hslot : idMap id = some f0)
    (hU_inj : ∀ x id1 id2 g1 g2 c,
      idMap id1 = some g1 → idMap id2 = some g2 →
      g1.colorAt x = some c → g2.colorAt x = some c → id1 = id2)
    (huv : f0.center ≠ f0.leaf₁) (huw : f0.center ≠ f0.leaf₂) (hvw : f0.leaf₁ ≠ f0.leaf₂) :
    let ds' := Function.update
      (Function.update
        (Function.update ds (keyPsi f0.center f0.colorCenter) none)
        (keyPsi f0.leaf₁ f0.colorLeaf₁) none)
      (keyPsi f0.leaf₂ f0.colorLeaf₂) none
    Psi3DictInv (Function.update idMap id none) ds' := by
  intro ds' x c
  have hne1 : keyPsi f0.leaf₁ f0.colorLeaf₁ ≠ keyPsi f0.center f0.colorCenter := by
    intro h; have := congrArg Prod.fst h; simp only [keyPsi] at this; omega
  have hne2 : keyPsi f0.leaf₂ f0.colorLeaf₂ ≠ keyPsi f0.center f0.colorCenter := by
    intro h; have := congrArg Prod.fst h; simp only [keyPsi] at this; omega
  have hne3 : keyPsi f0.leaf₂ f0.colorLeaf₂ ≠ keyPsi f0.leaf₁ f0.colorLeaf₁ := by
    intro h; have := congrArg Prod.fst h; simp only [keyPsi] at this; omega
  constructor
  · intro j hj
    have hneq_u : keyPsi x c ≠ keyPsi f0.center f0.colorCenter := by
      rintro heq; simp [ds', heq, hne1.symm, hne2.symm] at hj
    have hneq_v : keyPsi x c ≠ keyPsi f0.leaf₁ f0.colorLeaf₁ := by
      rintro heq; simp [ds', heq, hne3.symm] at hj
    have hneq_w : keyPsi x c ≠ keyPsi f0.leaf₂ f0.colorLeaf₂ := by
      rintro heq; simp [ds', heq] at hj
    have hds_j : ds (keyPsi x c) = some j := by
      simpa [ds', Function.update_of_ne hneq_w, Function.update_of_ne hneq_v,
        Function.update_of_ne hneq_u] using hj
    obtain ⟨g, hg_slot, hgc⟩ := (hpsi x c).1 j hds_j
    have hji : j ≠ id := by
      rintro rfl
      rw [hslot] at hg_slot; cases hg_slot
      unfold UFan3.colorAt at hgc
      split_ifs at hgc with h1 h2 h3
      · cases hgc; subst h1; exact hneq_u rfl
      · cases hgc; subst h2; exact hneq_v rfl
      · cases hgc; subst h3; exact hneq_w rfl
    exact ⟨g, by rw [Function.update_of_ne hji]; exact hg_slot, hgc⟩
  · intro hnone j g hj_slot hgc
    have hji : j ≠ id := by rintro rfl; simp at hj_slot
    rw [Function.update_of_ne hji] at hj_slot
    by_cases hku : keyPsi x c = keyPsi f0.center f0.colorCenter
    · have hx : x = f0.center := by have := congrArg Prod.fst hku; simp only [keyPsi] at this; omega
      have hc : c = f0.colorCenter := congrArg Prod.snd hku
      subst hx; subst hc
      exact hji (hU_inj f0.center j id g f0 f0.colorCenter hj_slot hslot hgc (UFan3.colorAt_center f0))
    · by_cases hkv : keyPsi x c = keyPsi f0.leaf₁ f0.colorLeaf₁
      · have hx : x = f0.leaf₁ := by have := congrArg Prod.fst hkv; simp only [keyPsi] at this; omega
        have hc : c = f0.colorLeaf₁ := congrArg Prod.snd hkv
        subst hx; subst hc
        exact hji (hU_inj f0.leaf₁ j id g f0 f0.colorLeaf₁ hj_slot hslot hgc (UFan3.colorAt_leaf₁ huv))
      · by_cases hkw : keyPsi x c = keyPsi f0.leaf₂ f0.colorLeaf₂
        · have hx : x = f0.leaf₂ := by have := congrArg Prod.fst hkw; simp only [keyPsi] at this; omega
          have hc : c = f0.colorLeaf₂ := congrArg Prod.snd hkw
          subst hx; subst hc
          exact hji (hU_inj f0.leaf₂ j id g f0 f0.colorLeaf₂ hj_slot hslot hgc (UFan3.colorAt_leaf₂ huw hvw))
        · have hds_none : ds (keyPsi x c) = none := by
            simpa [ds', Function.update_of_ne hkw, Function.update_of_ne hkv,
              Function.update_of_ne hku] using hnone
          exact (hpsi x c).2 hds_none j g hj_slot hgc

private theorem ufan3IdSet_erase_id {m id : ℕ} {idMap : ℕ → Option (UFan3 ℕ ℕ)} :
    ufan3IdSet m (Function.update idMap id none) = (ufan3IdSet m idMap).erase id := by
  ext j
  simp only [mem_ufan3IdSet, Finset.mem_erase]
  by_cases hji : j = id
  · subst hji; simp
  · simp [hji]

/-! ### `u3DeleteById`: delete live slot `id` in `O(1)` oracle time -/

/-- Delete live slot `id` from `UFan3DS` in `O(1)` oracle time (`3` dictionary deletes). -/
wram_def u3DeleteById (fWriteRec fPushFree fIdxDel fDictDel : ℕ) (uH, id) {
  recBase := mem[uH + 2]
  ownerBase := mem[uH + 4]
  activeBase := mem[uH + 5]
  D := mem[uH + 8]
  base := recBase + 9 * id
  u := mem[base + 1]
  v := mem[base + 2]
  wv := mem[base + 3]
  e1 := mem[base + 4]
  e2 := mem[base + 5]
  cu := mem[base + 6]
  cv := mem[base + 7]
  cw := mem[base + 8]
  mem[ownerBase + e1] := 0
  mem[ownerBase + e2] := 0
  r := fWriteRec(recBase, id, 0, 0, 0, 0, 0, 0, 0, 0, 0)
  r := fPushFree(uH, id)
  r := fIdxDel(activeBase, id)
  r := fDictDel(D, 4 * u + 1, cu)
  r := fDictDel(D, 4 * v + 1, cv)
  r := fDictDel(D, 4 * wv + 1, cw)
  return 0
}

/-- Specification of `u3DeleteById`. -/
def u3DeleteByIdSpec (w : ℕ) :
    OSpec DictState (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × UFan3 ℕ ℕ) where
  pre := fun (uCfg, G, U, idMap, f0) args ds =>
    ⨆ (uH : ℕ) (id : ℕ),
    ⌜args = [uH, id] ∧ idMap id = some f0⌝ *
    ufan3DS w uH uCfg G U idMap ds
  post := fun (uCfg, G, U, idMap, f0) args ds res ds' =>
    ⨆ (uH : ℕ) (id : ℕ),
    ⌜args = [uH, id] ∧ res = 0 ∧ DictPreservesNonPsi ds ds'⌝ *
    ufan3DS w uH uCfg G (U.erase f0) (Function.update idMap id none) ds'

theorem u3DeleteById_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f fWriteRec fPushFree fIdxDel : ℕ}
    (hw : 9 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (u3DeleteById fWriteRec fPushFree fIdxDel dp.fDelete))
    (isPriv : ℕ → Bool)
    (hWriteRec : OMeets (rdictOracle w dp isPriv) w p fWriteRec
      ((u3WriteRecSpec.withCost fun _ _ => 85).toOSpec DictState))
    (hPushFree : OMeets (rdictOracle w dp isPriv) w p fPushFree
      (((u3PushFreeIdSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hIdxDel : OMeets (rdictOracle w dp isPriv) w p fIdxDel
      ((idxSetDeleteSpec.withCost fun _ _ => 100).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((u3DeleteByIdSpec w).withCost fun _ _ => 420) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hDel := rdictDelete_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨uCfg, G, U, idMap, f0⟩ with hslot
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hI := h; have hW := h_1
  have hid_lt_fresh : id < freshId := by
    by_contra hge; rw [hI.id_ge_fresh id (by omega)] at hslot; cases hslot
  have hid_lt : id < uCfg.m := lt_of_lt_of_le hid_lt_fresh hI.fresh_le
  have hfU : f0 ∈ U := hI.id_mem_U id f0 hslot
  have hvf : IsStructurallyValid3 G uCfg.μ f0 := hI.struct_sep.mem_valid f0 hfU
  have he1_lt : f0.edge₁ < uCfg.m := Finset.mem_range.mp (hI.edges_eq ▸ hvf.edge₁_mem)
  have he2_lt : f0.edge₂ < uCfg.m := Finset.mem_range.mp (hI.edges_eq ▸ hvf.edge₂_mem)
  have hu_lt : f0.center < uCfg.n :=
    hI.ends_lt f0.edge₁ hvf.edge₁_mem f0.center (hvf.ends_edge₁ ▸ Sym2.mem_mk_left _ _)
  have hv_lt : f0.leaf₁ < uCfg.n :=
    hI.ends_lt f0.edge₁ hvf.edge₁_mem f0.leaf₁ (hvf.ends_edge₁ ▸ Sym2.mem_mk_right _ _)
  have hw_lt : f0.leaf₂ < uCfg.n :=
    hI.ends_lt f0.edge₂ hvf.edge₂_mem f0.leaf₂ (hvf.ends_edge₂ ▸ Sym2.mem_mk_right _ _)
  have hft_lt_fresh : freeTop < freshId := freeTop_lt_of_some hI hslot
  have hft_lt_m : freeTop < uCfg.m := lt_of_lt_of_le hft_lt_fresh hI.fresh_le
  have hrec_len : recL.length = 9 * uCfg.m := hI.recL_len
  have hfree_len : freeL.length = uCfg.m := hI.freeL_len
  have hown_len : ownerL.length = uCfg.m := hI.ownerL_len
  have h9m_w : 9 * uCfg.m + 9 < 2 ^ w := hW.rec_lt
  have hkey_w : 4 * uCfg.n + 1 < 2 ^ w := hW.key_lt
  have hμ_w : uCfg.μ + 1 < 2 ^ w := hW.μ_lt
  have hrec_w : uCfg.recBase + 9 * uCfg.m ≤ 2 ^ w := hW.rec_bound
  have hown_w : uCfg.edgeOwnerBase + uCfg.m ≤ 2 ^ w := hW.owner_bound
  have hslot_get : ∀ j (hj : j < 9), recL[9 * id + j]'(by omega) = (ufan3Record (some f0)).getD j 0 := by
    intro j hj
    have h1 := hI.recL_eq id hid_lt j hj
    rw [hslot] at h1
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 9 * id + j < recL.length by omega)] using h1
  sep_step; dsimp [UFan3Cfg.header] at hrecBase; subst hrecBase
  sep_step; dsimp [UFan3Cfg.header] at hownerBase; subst hownerBase
  sep_step; dsimp [UFan3Cfg.header] at hactiveBase; subst hactiveBase
  sep_step; dsimp [UFan3Cfg.header] at hD; subst hD
  sep_step; subst hbase
  sep_step; rw [hslot_get 1 (by omega)] at hu; simp [ufan3Record] at hu; subst hu
  sep_step; rw [hslot_get 2 (by omega)] at hv; simp [ufan3Record] at hv; subst hv
  sep_step; rw [hslot_get 3 (by omega)] at hwv; simp [ufan3Record] at hwv; subst hwv
  sep_step; rw [hslot_get 4 (by omega)] at he1; simp [ufan3Record] at he1; subst he1
  sep_step; rw [hslot_get 5 (by omega)] at he2; simp [ufan3Record] at he2; subst he2
  sep_step; rw [hslot_get 6 (by omega)] at hcu; simp [ufan3Record] at hcu; subst hcu
  sep_step; rw [hslot_get 7 (by omega)] at hcv; simp [ufan3Record] at hcv; subst hcv
  sep_step; rw [hslot_get 8 (by omega)] at hcw; simp [ufan3Record] at hcw; subst hcw
  sep_step
  sep_step
  -- Call `fWriteRec`, `fPushFree`, `fIdxDel`
  sep_step from recL with hrecL'_len hrecL'_get
  sep_step from (uCfg, freshId, freeTop, freeL)
  sep_step from (uCfg.m, ufan3IdSet uCfg.m idMap)
  -- 3 dictionary deletes: `(4 * u + 1, cu)`, `(4 * v + 1, cv)`, `(4 * wv + 1, cw)`
  have hD_open : ds (3, 0) = some uCfg.dictH := hI.dictOpen
  have h1u : (4 * f0.center + 1) % 4 ≠ 3 := by omega
  have h1v : (4 * f0.leaf₁ + 1) % 4 ≠ 3 := by omega
  have h1w : (4 * f0.leaf₂ + 1) % 4 ≠ 3 := by omega
  sep_step from (uCfg.dictH, 4 * f0.center + 1, f0.colorCenter)
  have hD_open1 : Function.update ds (4 * f0.center + 1, f0.colorCenter) none (3, 0) = some uCfg.dictH := by
    rw [Function.update_of_ne (by intro h; have := congrArg Prod.fst h; dsimp at this; omega)]; exact hD_open
  sep_step from (uCfg.dictH, 4 * f0.leaf₁ + 1, f0.colorLeaf₁)
  have hD_open2 : Function.update (Function.update ds (4 * f0.center + 1, f0.colorCenter) none)
      (4 * f0.leaf₁ + 1, f0.colorLeaf₁) none (3, 0) = some uCfg.dictH := by
    rw [Function.update_of_ne (by intro h; have := congrArg Prod.fst h; dsimp at this; omega)]; exact hD_open1
  sep_step from (uCfg.dictH, 4 * f0.leaf₂ + 1, f0.colorLeaf₂)
  -- Assemble the updated `UFan3Inv`
  let ds' := Function.update
    (Function.update
      (Function.update ds (keyPsi f0.center f0.colorCenter) none)
      (keyPsi f0.leaf₁ f0.colorLeaf₁) none)
    (keyPsi f0.leaf₂ f0.colorLeaf₂) none
  have hpres : DictPreservesNonPsi ds ds' := by
    intro k hk
    have h1 : k ≠ keyPsi f0.center f0.colorCenter := by intro h; rw [h, keyPsi_fst_mod] at hk; exact hk rfl
    have h2 : k ≠ keyPsi f0.leaf₁ f0.colorLeaf₁ := by intro h; rw [h, keyPsi_fst_mod] at hk; exact hk rfl
    have h3 : k ≠ keyPsi f0.leaf₂ f0.colorLeaf₂ := by intro h; rw [h, keyPsi_fst_mod] at hk; exact hk rfl
    simp [ds', Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
  have hI' : UFan3Inv uCfg G (U.erase f0) (Function.update idMap id none) ds' freshId (freeTop + 1)
      recL' (freeL.set freeTop id) ((ownerL.set f0.edge₁ 0).set f0.edge₂ 0) := by
    refine ⟨hI.edges_eq, hI.ends_lt, hI.struct_sep.erase f0, hI.fresh_le, by omega, ?_, ?_, ?_, ?_,
      by simp [hfree_len], ?_, ?_, ?_, by omega, ?_, by simp [hown_len], ?_, ?_, ?_,
      ?_, ?_, hI.dictCap_ge, ?_, ?_⟩
    · intro j hj; rw [Function.update_of_ne (by omega)]; exact hI.id_ge_fresh j hj
    · intro j g hjg
      have hji : j ≠ id := by rintro rfl; simp at hjg
      rw [Function.update_of_ne hji] at hjg
      have hne : g ≠ f0 := fun h => hji (hI.id_inj j id f0 (h ▸ hjg) hslot)
      exact Finset.mem_erase.mpr ⟨hne, hI.id_mem_U j g hjg⟩
    · intro g hg
      have hne : g ≠ f0 := Finset.ne_of_mem_erase hg
      obtain ⟨j, hj_lt, hj_slot⟩ := hI.U_mem_id g (Finset.mem_of_mem_erase hg)
      have hji : j ≠ id := by rintro rfl; rw [hslot] at hj_slot; exact hne (Option.some.inj hj_slot).symm
      exact ⟨j, hj_lt, by rw [Function.update_of_ne hji]; exact hj_slot⟩
    · intro j1 j2 g h1 h2
      have hj1 : j1 ≠ id := by rintro rfl; simp at h1
      have hj2 : j2 ≠ id := by rintro rfl; simp at h2
      rw [Function.update_of_ne hj1] at h1; rw [Function.update_of_ne hj2] at h2
      exact hI.id_inj j1 j2 g h1 h2
    · rw [take_set_push (by omega)]
      refine List.nodup_append.mpr ⟨hI.free_nodup, List.nodup_singleton _, fun x hx y hy => ?_⟩
      simp only [List.mem_singleton] at hy; subst hy
      intro heq; subst heq
      have hnone := ((hI.free_mem_iff x).mp hx).2
      rw [hslot] at hnone; cases hnone
    · intro j
      rw [take_set_push (by omega), List.mem_append, List.mem_singleton, hI.free_mem_iff]
      by_cases hji : j = id
      · subst hji; simp [hid_lt_fresh]
      · simp [hji]
    · intro k hk1 hk2
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
      exact hI.free_zero k (by omega) hk2
    · intro j hj k hk
      rw [hrecL'_get j k (by omega) hk]
      by_cases hji : j = id
      · subst hji; simp [ufan3Record]
      · simp only [hji, ↓reduceIte, Function.update_of_ne hji]
        exact hI.recL_eq j hj k hk
    · intro e he j
      by_cases he2 : e = f0.edge₂
      · subst he2
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp [hown_len]; omega)]
        simp only [Option.getD_some, Nat.zero_ne_add_one, false_iff, not_exists, not_and]
        intro g hg he2g
        have hji : j ≠ id := by rintro rfl; simp at hg
        rw [Function.update_of_ne hji] at hg
        have hne : g ≠ f0 := fun h => hji (hI.id_inj j id f0 (h ▸ hg) hslot)
        exact Finset.disjoint_left.mp
          (hI.struct_sep.edge_disjoint g (hI.id_mem_U j g hg) f0 hfU hne) he2g
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · by_cases he1 : e = f0.edge₁
        · subst he1
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm he2),
              List.getElem?_set_self (by omega)]
          simp only [Option.getD_some, Nat.zero_ne_add_one, false_iff, not_exists, not_and]
          intro g hg he1g
          have hji : j ≠ id := by rintro rfl; simp at hg
          rw [Function.update_of_ne hji] at hg
          have hne : g ≠ f0 := fun h => hji (hI.id_inj j id f0 (h ▸ hg) hslot)
          exact Finset.disjoint_left.mp
            (hI.struct_sep.edge_disjoint g (hI.id_mem_U j g hg) f0 hfU hne) he1g
            (Finset.mem_insert_self _ _)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm he2),
              List.getElem?_set_ne (Ne.symm he1), ← List.getD_eq_getElem?_getD, hI.ownerL_pos e he j]
          constructor
          · rintro ⟨g, hg, heg⟩
            have hji : j ≠ id := by
              rintro rfl; rw [hslot] at hg; cases hg
              simp only [UFan3.edges, Finset.mem_insert, Finset.mem_singleton] at heg
              rcases heg with rfl | rfl <;> contradiction
            exact ⟨g, by rw [Function.update_of_ne hji]; exact hg, heg⟩
          · rintro ⟨g, hg, heg⟩
            have hji : j ≠ id := by rintro rfl; simp at hg
            rw [Function.update_of_ne hji] at hg
            exact ⟨g, hg, heg⟩
    · intro e he
      by_cases he2 : e = f0.edge₂
      · subst he2
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp [hown_len]; omega)]
        simp only [Option.getD_some, true_iff]
        intro j g hg he2g
        have hji : j ≠ id := by rintro rfl; simp at hg
        rw [Function.update_of_ne hji] at hg
        have hne : g ≠ f0 := fun h => hji (hI.id_inj j id f0 (h ▸ hg) hslot)
        exact Finset.disjoint_left.mp
          (hI.struct_sep.edge_disjoint g (hI.id_mem_U j g hg) f0 hfU hne) he2g
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · by_cases he1 : e = f0.edge₁
        · subst he1
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm he2),
              List.getElem?_set_self (by omega)]
          simp only [Option.getD_some, true_iff]
          intro j g hg he1g
          have hji : j ≠ id := by rintro rfl; simp at hg
          rw [Function.update_of_ne hji] at hg
          have hne : g ≠ f0 := fun h => hji (hI.id_inj j id f0 (h ▸ hg) hslot)
          exact Finset.disjoint_left.mp
            (hI.struct_sep.edge_disjoint g (hI.id_mem_U j g hg) f0 hfU hne) he1g
            (Finset.mem_insert_self _ _)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm he2),
              List.getElem?_set_ne (Ne.symm he1), ← List.getD_eq_getElem?_getD, hI.ownerL_zero e he]
          constructor
          · intro h0 j g hg
            have hji : j ≠ id := by rintro rfl; simp at hg
            rw [Function.update_of_ne hji] at hg
            exact h0 j g hg
          · intro h0 j g hg
            by_cases hji : j = id
            · subst hji; rw [hslot] at hg; cases hg
              simp only [UFan3.edges, Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨he1, he2⟩
            · exact h0 j g (by rw [Function.update_of_ne hji]; exact hg)
    · exact u3Delete_psiDict hI.psiDict hslot
        (fun x j1 j2 g1 g2 c h1 h2 hc1 hc2 =>
          hI.id_inj j1 j2 g1 h1
            ((hI.struct_sep.color_inj x g1 (hI.id_mem_U j1 g1 h1) g2 (hI.id_mem_U j2 g2 h2) c hc1 hc2) ▸ h2))
        hvf.center_ne_leaf₁ hvf.center_ne_leaf₂ hvf.leaf₁_ne_leaf₂
    · rw [← hpres (3, 0) (by decide)]; exact hI.dictOpen
    · rw [← hpres (3, 1) (by decide)]; exact hI.dictCap
    · intro κB hκ; rw [← hpres keyDictColors (by decide)] at hκ; exact hI.dictColorsFit κB hκ
    · exact hI.dictKeysFit.of_preservesNonPsi hpres
  rw [← ufan3IdSet_erase_id]
  sep_apply ufan3DS_intro hI' hW
  sep_run

/-! ### `u3Delete`: `Delete_𝒰(f)` (Section 3.5 / Section 8.1) -/

/-- Delete a 3-color u-fan `f = ⟨u, v, wv, e1, e2, cu, cv, cw⟩` from `𝒰` if `f ∈ 𝒰` (returning `1`),
and return `0` (`fail`) otherwise, in `O(1)` oracle time (`≤ 3` dictionary deletes). -/
wram_def u3Delete (fReadOwner fSlotMatch fDeleteById : ℕ)
    (uH, u, v, wv, e1, e2, cu, cv, cw) {
  m := mem[uH + 6]
  if e1 < m { skip } else { return 0 }
  o := fReadOwner(uH, e1)
  if o == 0 { return 0 }
  ok := fSlotMatch(uH, o - 1, u, v, wv, e1, e2, cu, cv, cw)
  if ok == 0 { return 0 }
  r := fDeleteById(uH, o - 1)
  return 1
}

/-- Specification of `u3Delete`: proves `IsDeleteResult U f (if res = 0 then none else some U')`
(`VizingDet/Coloring/Queries.lean`) and preserves `DictPreservesNonPsi`. -/
def u3DeleteSpec (w : ℕ) :
    OSpec DictState (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ))) where
  pre := fun (uCfg, G, U, idMap) args ds =>
    ⨆ (uH : ℕ) (u : ℕ) (v : ℕ) (wv : ℕ) (e1 : ℕ) (e2 : ℕ)
      (cu : ℕ) (cv : ℕ) (cw : ℕ),
    ⌜args = [uH, u, v, wv, e1, e2, cu, cv, cw]⌝ *
    ufan3DS w uH uCfg G U idMap ds
  post := fun (uCfg, G, U, _) args ds res ds' =>
    ⨆ (uH : ℕ) (u : ℕ) (v : ℕ) (wv : ℕ) (e1 : ℕ) (e2 : ℕ)
      (cu : ℕ) (cv : ℕ) (cw : ℕ) (U' : Finset (UFan3 ℕ ℕ)) (idMap' : ℕ → Option (UFan3 ℕ ℕ)),
    let f : UFan3 ℕ ℕ := ⟨u, v, wv, e1, e2, cu, cv, cw⟩
    ⌜args = [uH, u, v, wv, e1, e2, cu, cv, cw] ∧
      DictPreservesNonPsi ds ds' ∧
      (res = 0 ∨ res = 1) ∧
      IsDeleteResult U f (if res = 0 then none else some U') ∧
      (res = 0 → U' = U)⌝ *
    ufan3DS w uH uCfg G U' idMap' ds'

theorem u3Delete_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fReadOwner fSlotMatch fDeleteById : ℕ}
    (hw : 7 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (u3Delete fReadOwner fSlotMatch fDeleteById))
    (isPriv : ℕ → Bool)
    (hReadOwner : OMeets (rdictOracle w dp isPriv) w p fReadOwner
      (((u3ReadOwnerSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hSlotMatch : OMeets (rdictOracle w dp isPriv) w p fSlotMatch
      (((u3SlotMatchSpec w).withCost fun _ _ => 185).toOSpec DictState))
    (hDeleteById : OMeets (rdictOracle w dp isPriv) w p fDeleteById
      ((u3DeleteByIdSpec w).withCost fun _ _ => 420)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((u3DeleteSpec w).withCost fun _ _ => 720) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨uCfg, G, U, idMap⟩
  sep_words
  let f0 : UFan3 ℕ ℕ := ⟨u, v, wv, e1, e2, cu, cv, cw⟩
  have hE : G.edges = Finset.range uCfg.m := by assumption
  have hstruct : IsStructurallySeparable3 G uCfg.μ U := by assumption
  have hid_mem : ∀ id f, idMap id = some f → f ∈ U := by assumption
  have hid_surj : ∀ f ∈ U, ∃ id < uCfg.m, idMap id = some f := by assumption
  have hid_inj : ∀ id₁ id₂ f, idMap id₁ = some f → idMap id₂ = some f → id₁ = id₂ := by assumption
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  sep_step; dsimp [UFan3Cfg.header] at hm; subst hm
  sep_apply ufan3DS_intro h h_1
  sep_step
  · sep_step
    sep_step from (uCfg, G, U, idMap, ds) with ho_0 ho_pos
    sep_step
    · -- `o == 0`: no member owns `e1`, so `f0 ∉ U`
      have hnot : f0 ∉ U := fun hfU => by
        obtain ⟨id', _, hslot'⟩ := hid_surj f0 hfU
        exact (ho_0.mp hcond_1) id' f0 hslot' (Finset.mem_insert_self _ _)
      sep_run
      exact ⟨fun hfU => absurd hfU hnot, fun _ => rfl⟩
    sep_step
    obtain ⟨g, hg_slot, he1_g⟩ := (ho_pos (o - 1)).mp (by omega)
    have hgU : g ∈ U := hid_mem (o - 1) g hg_slot
    have ho_lt : o - 1 < uCfg.m := by
      obtain ⟨id', hid', hslot'⟩ := hid_surj g hgU
      have := hid_inj (o - 1) id' g hg_slot hslot'
      omega
    sep_step from (uCfg, G, U, idMap, ds) with hm_iff hm_01
    sep_step
    · -- `ok == 0`: slot `o - 1` holds `g ≠ f0` sharing `e1`, so `f0 ∉ U`
      have hne : f0 ≠ g := fun heq => by
        rw [← heq] at hg_slot
        have := hm_iff.mpr hg_slot; omega
      have hnot : f0 ∉ U := fun hfU =>
        Finset.disjoint_left.mp (hstruct.edge_disjoint f0 hfU g hgU hne)
          (Finset.mem_insert_self _ _) he1_g
      sep_run
      exact ⟨fun hfU => absurd hfU hnot, fun _ => rfl⟩
    sep_step
    have hf_slot : idMap (o - 1) = some f0 := hm_iff.mp (by omega)
    have hfU : f0 ∈ U := hid_mem (o - 1) f0 hf_slot
    sep_step from (uCfg, G, U, idMap, f0) with hpres
    sep_run
    rw [IsDeleteResult]; simp only [Nat.one_ne_zero, ↓reduceIte]
    exact ⟨fun _ => rfl, fun hnot => absurd hfU hnot⟩
  · -- `¬ e1 < uCfg.m`: `f0 ∉ U`
    have hnot : f0 ∉ U := fun hfU => by
      have := Finset.mem_range.mp (hE ▸ (hstruct.mem_valid f0 hfU).edge₁_mem)
      dsimp [f0] at this; omega
    sep_run
    exact ⟨fun hfU => absurd hfU hnot, fun _ => rfl⟩

/-! ### `u3ClearDict` and `u3Clear`: clear `UFan3DS` in `O(m' + 1)` time -/

private theorem psi3Dict_eq_of_colorAt {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds0 : DictState}
    {freshId freeTop id x c : ℕ} {recL freeL ownerL : List ℕ} {g : UFan3 ℕ ℕ}
    (hI : UFan3Inv uCfg G U idMap ds0 freshId freeTop recL freeL ownerL)
    (hslot : idMap id = some g) (hgc : g.colorAt x = some c) :
    ds0 (keyPsi x c) = some id := by
  cases hds : ds0 (keyPsi x c) with
  | none => exact absurd hgc ((hI.psiDict x c).2 hds id g hslot)
  | some id' =>
    obtain ⟨g', hslot', hg'c⟩ := (hI.psiDict x c).1 id' hds
    have hgeq : g' = g :=
      hI.struct_sep.color_inj x g' (hI.id_mem_U id' g' hslot') g (hI.id_mem_U id g hslot) c hg'c hgc
    rw [hI.id_inj id' id g (hgeq ▸ hslot') hslot]

private theorem psiDictSuffix_full_u3 {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds0 : DictState}
    {freshId freeTop : ℕ} {recL freeL ownerL : List ℕ}
    (hI : UFan3Inv uCfg G U idMap ds0 freshId freeTop recL freeL ownerL) :
    ∀ k, k.1 % 4 = 1 → psiDictSuffix ds0 freshId k = none := by
  intro k hk
  unfold psiDictSuffix
  simp only [hk, ↓reduceIte]
  cases hds : ds0 k with
  | none => rfl
  | some id =>
    have hk_eq : k = keyPsi (k.1 / 4) k.2 := Prod.ext (by dsimp [keyPsi]; omega) rfl
    rw [hk_eq] at hds
    obtain ⟨g, hslot, _⟩ := (hI.psiDict (k.1 / 4) k.2).1 id hds
    have hid_lt : id < freshId := by
      by_contra hge; rw [hI.id_ge_fresh id (by omega)] at hslot; cases hslot
    simp [Nat.not_le.mpr hid_lt]

private theorem psiDictSuffix_step_none_u3 {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds0 : DictState}
    {freshId freeTop id : ℕ} {recL freeL ownerL : List ℕ}
    (hI : UFan3Inv uCfg G U idMap ds0 freshId freeTop recL freeL ownerL)
    (hslot : idMap id = none) :
    psiDictSuffix ds0 id = psiDictSuffix ds0 (id + 1) := by
  funext k; unfold psiDictSuffix
  by_cases hk : k.1 % 4 = 1
  · simp only [hk, ↓reduceIte]
    cases hds : ds0 k with
    | none => rfl
    | some j =>
      have hji : j ≠ id := by
        rintro rfl
        have hk_eq : k = keyPsi (k.1 / 4) k.2 := Prod.ext (by dsimp [keyPsi]; omega) rfl
        rw [hk_eq] at hds
        obtain ⟨g, hsm, _⟩ := (hI.psiDict (k.1 / 4) k.2).1 j hds
        rw [hslot] at hsm; cases hsm
      have hiff : id ≤ j ↔ id + 1 ≤ j := by omega
      simp [hiff]
  · simp [hk]

private theorem psiDictSuffix_step_some_u3 {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds0 : DictState}
    {freshId freeTop id : ℕ} {recL freeL ownerL : List ℕ} {g : UFan3 ℕ ℕ}
    (hI : UFan3Inv uCfg G U idMap ds0 freshId freeTop recL freeL ownerL)
    (hslot : idMap id = some g) :
    Function.update
      (Function.update
        (Function.update (psiDictSuffix ds0 id) (keyPsi g.center g.colorCenter) none)
        (keyPsi g.leaf₁ g.colorLeaf₁) none)
      (keyPsi g.leaf₂ g.colorLeaf₂) none = psiDictSuffix ds0 (id + 1) := by
  have hvg : IsStructurallyValid3 G uCfg.μ g := hI.struct_sep.mem_valid g (hI.id_mem_U id g hslot)
  have hdu := psi3Dict_eq_of_colorAt hI hslot (UFan3.colorAt_center g)
  have hdv := psi3Dict_eq_of_colorAt hI hslot (UFan3.colorAt_leaf₁ hvg.center_ne_leaf₁)
  have hdw := psi3Dict_eq_of_colorAt hI hslot (UFan3.colorAt_leaf₂ hvg.center_ne_leaf₂ hvg.leaf₁_ne_leaf₂)
  have hne1 : keyPsi g.leaf₁ g.colorLeaf₁ ≠ keyPsi g.center g.colorCenter := by
    intro h; have := congrArg Prod.fst h; simp only [keyPsi] at this; have := hvg.center_ne_leaf₁; omega
  have hne2 : keyPsi g.leaf₂ g.colorLeaf₂ ≠ keyPsi g.center g.colorCenter := by
    intro h; have := congrArg Prod.fst h; simp only [keyPsi] at this; have := hvg.center_ne_leaf₂; omega
  have hne3 : keyPsi g.leaf₂ g.colorLeaf₂ ≠ keyPsi g.leaf₁ g.colorLeaf₁ := by
    intro h; have := congrArg Prod.fst h; simp only [keyPsi] at this; have := hvg.leaf₁_ne_leaf₂; omega
  funext k
  by_cases hku : k = keyPsi g.center g.colorCenter
  · subst hku; simp [Function.update_of_ne hne2.symm, Function.update_of_ne hne1.symm,
      psiDictSuffix, keyPsi_fst_mod, hdu]
  · by_cases hkv : k = keyPsi g.leaf₁ g.colorLeaf₁
    · subst hkv; simp [Function.update_of_ne hne3.symm, psiDictSuffix, keyPsi_fst_mod, hdv]
    · by_cases hkw : k = keyPsi g.leaf₂ g.colorLeaf₂
      · subst hkw; simp [psiDictSuffix, keyPsi_fst_mod, hdw]
      · rw [Function.update_of_ne hkw, Function.update_of_ne hkv, Function.update_of_ne hku]
        unfold psiDictSuffix
        by_cases hk : k.1 % 4 = 1
        · simp only [hk, ↓reduceIte]
          cases hds : ds0 k with
          | none => rfl
          | some j =>
            have hji : j ≠ id := by
              intro heq; subst heq
              have hk_eq : k = keyPsi (k.1 / 4) k.2 := Prod.ext (by dsimp [keyPsi]; omega) rfl
              rw [hk_eq] at hds
              obtain ⟨g', hsm, hg'c⟩ := (hI.psiDict (k.1 / 4) k.2).1 j hds
              rw [hslot] at hsm; cases hsm
              unfold UFan3.colorAt at hg'c
              split_ifs at hg'c with h1 h2 h3
              · have hc := Option.some.inj hg'c; exact hku (hk_eq.trans (by rw [h1, hc]))
              · have hc := Option.some.inj hg'c; exact hkv (hk_eq.trans (by rw [h2, hc]))
              · have hc := Option.some.inj hg'c; exact hkw (hk_eq.trans (by rw [h3, hc]))
            have hiff : id ≤ j ↔ id + 1 ≤ j := by omega
            simp [hiff]
        · simp [hk]

/-- Delete all tag-`1` (`ψ`) keys of `UFan3DS` from the shared dictionary in `O(m' + 1)` oracle
time (`3 * |𝒰|` dictionary deletes), preserving `DictPreservesNonPsi`. -/
wram_def u3ClearDict (fDictDel : ℕ) (uH) {
  freshId := mem[uH]
  recBase := mem[uH + 2]
  D := mem[uH + 8]
  for id in 0 .. freshId {
    base := recBase + 9 * id
    live := mem[base]
    if live == 1 {
      u := mem[base + 1]
      v := mem[base + 2]
      wv := mem[base + 3]
      cu := mem[base + 6]
      cv := mem[base + 7]
      cw := mem[base + 8]
      r := fDictDel(D, 4 * u + 1, cu)
      r := fDictDel(D, 4 * v + 1, cv)
      r := fDictDel(D, 4 * wv + 1, cw)
    }
  }
  return 0
}

/-- Specification of `u3ClearDict`. -/
def u3ClearDictSpec (w : ℕ) :
    OSpec DictState (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (uCfg, G, U, idMap, freshId, freeTop, recL, freeL, ownerL) args ds =>
    ⨆ (uH : ℕ),
    ⌜args = [uH] ∧
      UFan3Inv uCfg G U idMap ds freshId freeTop recL freeL ownerL ∧
      UFan3WordOk w uCfg⌝ *
    Assn.list uH (uCfg.header freshId freeTop) *
    Assn.list uCfg.recBase recL
  post := fun (uCfg, _, _, _, freshId, freeTop, recL, _, _) args ds r ds' =>
    ⨆ (uH : ℕ),
    ⌜args = [uH] ∧ r = 0 ∧
      DictPreservesNonPsi ds ds' ∧ (∀ k, k.1 % 4 = 1 → ds' k = none)⌝ *
    Assn.list uH (uCfg.header freshId freeTop) *
    Assn.list uCfg.recBase recL

theorem u3ClearDict_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ} (hw : 9 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (u3ClearDict dp.fDelete))
    (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((u3ClearDictSpec w).withCost fun x _ => 200 * x.1.m + 80) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hDel := rdictDelete_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨uCfg, G, U, idMap, freshId0, freeTop, recL, freeL, ownerL⟩ with hI hW
  sep_words
  have hfresh_le : freshId0 ≤ uCfg.m := hI.fresh_le
  have hrec_len : recL.length = 9 * uCfg.m := hI.recL_len
  have h9m_w : 9 * uCfg.m + 9 < 2 ^ w := hW.rec_lt
  have hkey_w : 4 * uCfg.n + 1 < 2 ^ w := hW.key_lt
  have hμ_w : uCfg.μ + 1 < 2 ^ w := hW.μ_lt
  have hrec_w : uCfg.recBase + 9 * uCfg.m ≤ 2 ^ w := hW.rec_bound
  sep_step; dsimp [UFan3Cfg.header] at hfreshId; rcases hfreshId.symm with rfl
  sep_step; dsimp [UFan3Cfg.header] at hrecBase; rcases hrecBase.symm with rfl
  sep_step; dsimp [UFan3Cfg.header] at hD; rcases hD.symm with rfl
  have hds0 : ds = psiDictSuffix ds 0 := (psiDictSuffix_zero ds).symm
  sep_for (fun id (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[uH, freshId0, uCfg.recBase, uCfg.dictH, id,
        s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2],
      psiDictSuffix ds id,
      id ≤ freshId0,
      180 * (freshId0 - id) + 30,
      [Assn.list uH (uCfg.header freshId0 freeTop), Assn.list uCfg.recBase recL]⟩)
    with ⟨base0, live0, u0, v0, wv0, cu0, cv0, cw0, r0⟩
  · -- Loop body at `id < freshId0`
    have hid_lt : id < uCfg.m := lt_of_lt_of_le hhi hfresh_le
    have hget0 : recL[9 * id]'(by omega) = (ufan3Record (idMap id)).getD 0 0 := by
      have h1 := hI.recL_eq id hid_lt 0 (by omega)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 9 * id < recL.length by omega)] using h1
    sep_step; subst hbase
    sep_step; subst hlive
    sep_step
    · -- `live == 1`: `idMap id = some g`
      cases hslot : idMap id with
      | none =>
        rw [hslot] at hget0; simp [ufan3Record] at hget0; omega
      | some g =>
        have hgU : g ∈ U := hI.id_mem_U id g hslot
        have hvg : IsStructurallyValid3 G uCfg.μ g := hI.struct_sep.mem_valid g hgU
        have hu_lt : g.center < uCfg.n :=
          hI.ends_lt g.edge₁ hvg.edge₁_mem g.center (hvg.ends_edge₁ ▸ Sym2.mem_mk_left _ _)
        have hv_lt : g.leaf₁ < uCfg.n :=
          hI.ends_lt g.edge₁ hvg.edge₁_mem g.leaf₁ (hvg.ends_edge₁ ▸ Sym2.mem_mk_right _ _)
        have hw_lt : g.leaf₂ < uCfg.n :=
          hI.ends_lt g.edge₂ hvg.edge₂_mem g.leaf₂ (hvg.ends_edge₂ ▸ Sym2.mem_mk_right _ _)
        have hslot_get : ∀ j (hj : j < 9), recL[9 * id + j]'(by omega) = (ufan3Record (some g)).getD j 0 := by
          intro j hj
          have h1 := hI.recL_eq id hid_lt j hj
          rw [hslot] at h1
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 9 * id + j < recL.length by omega)] using h1
        sep_step; rw [hslot_get 1 (by omega)] at hu; simp [ufan3Record] at hu; rcases hu.symm with rfl
        sep_step; rw [hslot_get 2 (by omega)] at hv; simp [ufan3Record] at hv; rcases hv.symm with rfl
        sep_step; rw [hslot_get 3 (by omega)] at hwv; simp [ufan3Record] at hwv; rcases hwv.symm with rfl
        sep_step; rw [hslot_get 6 (by omega)] at hcu; simp [ufan3Record] at hcu; rcases hcu.symm with rfl
        sep_step; rw [hslot_get 7 (by omega)] at hcv; simp [ufan3Record] at hcv; rcases hcv.symm with rfl
        sep_step; rw [hslot_get 8 (by omega)] at hcw; simp [ufan3Record] at hcw; rcases hcw.symm with rfl
        have hD_cur : psiDictSuffix ds id (3, 0) = some uCfg.dictH := by
          rw [← psiDictSuffix_preserves ds id (3, 0) (by decide)]; exact hI.dictOpen
        have h1u : (4 * g.center + 1) % 4 ≠ 3 := by omega
        have h1v : (4 * g.leaf₁ + 1) % 4 ≠ 3 := by omega
        have h1w : (4 * g.leaf₂ + 1) % 4 ≠ 3 := by omega
        sep_step from (uCfg.dictH, 4 * g.center + 1, g.colorCenter)
        have hD_cur1 : Function.update (psiDictSuffix ds id) (4 * g.center + 1, g.colorCenter) none (3, 0) =
            some uCfg.dictH := by
          rw [Function.update_of_ne (by intro h; have := congrArg Prod.fst h; dsimp at this; omega)]
          exact hD_cur
        sep_step from (uCfg.dictH, 4 * g.leaf₁ + 1, g.colorLeaf₁)
        have hD_cur2 : Function.update
            (Function.update (psiDictSuffix ds id) (4 * g.center + 1, g.colorCenter) none)
            (4 * g.leaf₁ + 1, g.colorLeaf₁) none (3, 0) = some uCfg.dictH := by
          rw [Function.update_of_ne (by intro h; have := congrArg Prod.fst h; dsimp at this; omega)]
          exact hD_cur1
        sep_step from (uCfg.dictH, 4 * g.leaf₂ + 1, g.colorLeaf₂)
        have hstep := psiDictSuffix_step_some_u3 hI hslot
        change Function.update (Function.update (Function.update (psiDictSuffix ds id)
            (4 * g.center + 1, g.colorCenter) none) (4 * g.leaf₁ + 1, g.colorLeaf₁) none)
            (4 * g.leaf₂ + 1, g.colorLeaf₂) none = psiDictSuffix ds (id + 1) at hstep
        exact h_1.trans hstep
    · -- `live ≠ 1`: `idMap id = none`
      cases hslot : idMap id with
      | some g =>
        rw [hslot] at hget0; simp [ufan3Record] at hget0; omega
      | none =>
        have hstep := psiDictSuffix_step_none_u3 hI hslot
        sep_run
  · -- Loop exit
    sep_run
    · exact psiDictSuffix_preserves ds freshId0
    · exact psiDictSuffix_full_u3 hI

/-- Clear `UFan3DS` in `O(m' + 1)` oracle time (`3 * |𝒰|` dictionary deletes), deleting all tag-`1`
dictionary keys and zeroing all five backing memory regions back to `Assn.free`. -/
wram_def u3Clear (fClearDict fIdxClear fZero : ℕ) (uH) {
  recBase := mem[uH + 2]
  freeIdBase := mem[uH + 3]
  ownerBase := mem[uH + 4]
  activeBase := mem[uH + 5]
  m := mem[uH + 6]
  r := fClearDict(uH)
  r := fIdxClear(activeBase)
  r := fZero(recBase, 9 * m)
  r := fZero(freeIdBase, m)
  r := fZero(ownerBase, m)
  r := fZero(uH, 9)
  return 0
}

/-- Specification of `u3Clear`: returns all five backing regions as `Assn.free`, restores
`ufan3ReadyState uCfg.dictH uCfg.dictK ds'`, and preserves `DictPreservesNonPsi ds ds'`. -/
def u3ClearSpec (w : ℕ) :
    OSpec DictState (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ))) where
  pre := fun (uCfg, G, U, idMap) args ds =>
    ⨆ (uH : ℕ),
    ⌜args = [uH]⌝ *
    ufan3DS w uH uCfg G U idMap ds
  post := fun (uCfg, _, _, _) args ds r ds' =>
    ⨆ (uH : ℕ),
    ⌜args = [uH] ∧ r = 0 ∧
      DictPreservesNonPsi ds ds' ∧
      ufan3ReadyState uCfg.dictH uCfg.dictK ds'⌝ *
    Assn.free uH 9 *
    Assn.free uCfg.recBase (9 * uCfg.m) *
    Assn.free uCfg.freeIdBase uCfg.m *
    Assn.free uCfg.edgeOwnerBase uCfg.m *
    Assn.free uCfg.activeFansBase (2 * uCfg.m + 2)

theorem u3Clear_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fClearDict fIdxClear fZero : ℕ}
    (hw : 9 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (u3Clear fClearDict fIdxClear fZero))
    (isPriv : ℕ → Bool)
    (hClearDict : OMeets (rdictOracle w dp isPriv) w p fClearDict
      ((u3ClearDictSpec w).withCost fun x _ => 200 * x.1.m + 80))
    (hIdxClear : OMeets (rdictOracle w dp isPriv) w p fIdxClear
      ((idxSetClearSpec.withCost fun x _ => 55 * x.2.card + 45).toOSpec DictState))
    (hZero : OMeets (rdictOracle w dp isPriv) w p fZero
      ((arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((u3ClearSpec w).withCost fun x _ => 480 * x.1.m + 450) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨uCfg, G, U, idMap⟩
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hI := h; have hW := h_1
  have hcard_le : (ufan3IdSet uCfg.m idMap).card ≤ uCfg.m := by
    calc (ufan3IdSet uCfg.m idMap).card
        ≤ (Finset.range uCfg.m).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = uCfg.m := Finset.card_range _
  have hrec_len : recL.length = 9 * uCfg.m := hI.recL_len
  have hfree_len : freeL.length = uCfg.m := hI.freeL_len
  have hown_len : ownerL.length = uCfg.m := hI.ownerL_len
  have h9m_w : 9 * uCfg.m + 9 < 2 ^ w := hW.rec_lt
  sep_step; dsimp [UFan3Cfg.header] at hrecBase; subst hrecBase
  sep_step; dsimp [UFan3Cfg.header] at hfreeIdBase; subst hfreeIdBase
  sep_step; dsimp [UFan3Cfg.header] at hownerBase; subst hownerBase
  sep_step; dsimp [UFan3Cfg.header] at hactiveBase; subst hactiveBase
  sep_step; dsimp [UFan3Cfg.header] at hm; subst hm
  sep_step from (uCfg, G, U, idMap, freshId, freeTop, recL, freeL, ownerL) with hpres htag1_none
  sep_step from (uCfg.m, ufan3IdSet uCfg.m idMap)
  sep_step from recL
  sep_step from freeL
  sep_step from ownerL
  sep_step from (uCfg.header freshId freeTop)
  have hready : ufan3ReadyState uCfg.dictH uCfg.dictK ds_1 :=
    ⟨by rw [← hpres (3, 0) (by decide)]; exact hI.dictOpen,
     by rw [← hpres (3, 1) (by decide)]; exact hI.dictCap,
     htag1_none⟩
  rw [hrec_len, hfree_len, hown_len, UFan3Cfg.header_length]
  sep_run

end VizingDet.Sec8
