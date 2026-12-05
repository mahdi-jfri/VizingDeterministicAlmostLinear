module

public import VizingDet.Sec8.UFan3Ops

/-!
# Section 8 `UFan3DS`: slot write, slot allocation, and commit helpers for `Insert_𝒰`

Low-level `O(1)` building blocks for inserting a 3-color u-fan into `UFan3DS` (`ds.tex`, Section 8):

* `u3WriteRec (recBase, id, w0, …, w8)`: overwrites the 9-word record at `recBase + 9 * id`
  (`MeetsPriv`, cost `85`). Also reused by `u3DeleteById`.
* `u3AllocIdRaw (uH)`: pops a freed slot from `freeIdBase` or increments `freshId` (`MeetsPriv`,
  cost `75`).
* `u3InsertCommit (fAlloc fWriteRec fIdxIns fDictIns) (uH, u, v, wv, e1, e2, cu, cv, cw)`: commits
  a structurally valid, edge-disjoint, color-disjoint u-fan `f` into `UFan3DS` in `O(1)` oracle
  time (`OMeets`, cost `390`, 3 dictionary inserts), returning `id + 1` and preserving all
  non-tag-`1` dictionary keys (`DictPreservesNonPsi ds ds'`).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9

namespace VizingDet.Sec8

/-! ### `u3WriteRec`: overwrite 9 words at `recBase + 9 * id` -/

/-- Write 9 words `[w0, …, w8]` to `recBase[9 * id .. 9 * id + 8]` in `O(1)` time. -/
wram_def u3WriteRec (recBase, id, w0, w1, w2, w3, w4, w5, w6, w7, w8) {
  base := recBase + 9 * id
  mem[base] := w0
  mem[base + 1] := w1
  mem[base + 2] := w2
  mem[base + 3] := w3
  mem[base + 4] := w4
  mem[base + 5] := w5
  mem[base + 6] := w6
  mem[base + 7] := w7
  mem[base + 8] := w8
  return 0
}

/-- Specification of `u3WriteRec`. -/
def u3WriteRecSpec : Spec (List ℕ) where
  pre := fun recL args =>
    ⨆ (recBase : ℕ) (id : ℕ) (w0 : ℕ) (w1 : ℕ) (w2 : ℕ) (w3 : ℕ)
      (w4 : ℕ) (w5 : ℕ) (w6 : ℕ) (w7 : ℕ) (w8 : ℕ),
    ⌜args = [recBase, id, w0, w1, w2, w3, w4, w5, w6, w7, w8] ∧ 9 * id + 9 ≤ recL.length⌝ *
    Assn.list recBase recL
  post := fun recL args r =>
    ⨆ (recBase : ℕ) (id : ℕ) (w0 : ℕ) (w1 : ℕ) (w2 : ℕ) (w3 : ℕ)
      (w4 : ℕ) (w5 : ℕ) (w6 : ℕ) (w7 : ℕ) (w8 : ℕ) (recL' : List ℕ),
    ⌜args = [recBase, id, w0, w1, w2, w3, w4, w5, w6, w7, w8] ∧ r = 0 ∧
      recL'.length = recL.length ∧
      (∀ j k, 9 * j + k < recL.length → k < 9 →
        recL'.getD (9 * j + k) 0 =
          if j = id then [w0, w1, w2, w3, w4, w5, w6, w7, w8].getD k 0
          else recL.getD (9 * j + k) 0)⌝ *
    Assn.list recBase recL'

theorem u3WriteRec_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 9 < 2 ^ w)
    (hp : p.procs[f]? = some u3WriteRec) :
    MeetsPriv w p f (u3WriteRecSpec.withCost fun _ _ => 85) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter recL with hbound
  sep_words
  sep_step; subst hbase
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hlen :
      (((((((((recL.set (9 * id) w0).set (9 * id + 1) w1).set (9 * id + 2) w2).set
        (9 * id + 3) w3).set (9 * id + 4) w4).set (9 * id + 5) w5).set
        (9 * id + 6) w6).set (9 * id + 7) w7).set (9 * id + 8) w8).length = recL.length := by simp
  have heq : ∀ j k, 9 * j + k < recL.length → k < 9 →
      (((((((((recL.set (9 * id) w0).set (9 * id + 1) w1).set (9 * id + 2) w2).set
        (9 * id + 3) w3).set (9 * id + 4) w4).set (9 * id + 5) w5).set
        (9 * id + 6) w6).set (9 * id + 7) w7).set (9 * id + 8) w8).getD (9 * j + k) 0 =
        if j = id then [w0, w1, w2, w3, w4, w5, w6, w7, w8].getD k 0
        else recL.getD (9 * j + k) 0 := by
    intro j k hjk hk
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    by_cases hj : j = id
    · subst hj
      simp only [↓reduceIte]
      interval_cases k <;>
        simp [List.getElem_set_self, List.getElem_set_ne, show (9 * j + 0) = 9 * j by omega]
    · simp only [hj, ↓reduceIte, List.getD_eq_getElem _ _ hjk]
      have h0 : 9 * id ≠ 9 * j + k := by omega
      have h1 : 9 * id + 1 ≠ 9 * j + k := by omega
      have h2 : 9 * id + 2 ≠ 9 * j + k := by omega
      have h3 : 9 * id + 3 ≠ 9 * j + k := by omega
      have h4 : 9 * id + 4 ≠ 9 * j + k := by omega
      have h5 : 9 * id + 5 ≠ 9 * j + k := by omega
      have h6 : 9 * id + 6 ≠ 9 * j + k := by omega
      have h7 : 9 * id + 7 ≠ 9 * j + k := by omega
      have h8 : 9 * id + 8 ≠ 9 * j + k := by omega
      simp [List.getElem_set_ne, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  sep_step

/-! ### `u3AllocIdRaw`: allocate a free slot ID -/

/-- Allocate a free slot ID from the `freeIdBase` stack (if nonempty) or by incrementing `freshId`. -/
wram_def u3AllocIdRaw (uH) {
  ft := mem[uH + 1]
  if 0 < ft {
    ft := ft - 1
    mem[uH + 1] := ft
    freeId := mem[uH + 3]
    id := mem[freeId + ft]
    mem[freeId + ft] := 0
    return id
  }
  fr := mem[uH]
  mem[uH] := fr + 1
  return fr
}

/-- Specification of `u3AllocIdRaw`. -/
def u3AllocIdRawSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × DictState × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (uCfg, G, U, idMap, ds, freshId, freeTop, recL, freeL, ownerL) args =>
    ⨆ (uH : ℕ),
    ⌜args = [uH] ∧ U.card < uCfg.m ∧ UFan3WordOk w uCfg ∧
      UFan3Inv uCfg G U idMap ds freshId freeTop recL freeL ownerL⌝ *
    Assn.list uH (uCfg.header freshId freeTop) * Assn.list uCfg.freeIdBase freeL
  post := fun (uCfg, _, _, idMap, _, _, _, _, _, _) args id =>
    ⨆ (uH : ℕ) (freshId' : ℕ) (freeTop' : ℕ) (freeL' : List ℕ),
    ⌜args = [uH] ∧ id < freshId' ∧ freshId' ≤ uCfg.m ∧ freeTop' ≤ freshId' ∧
      idMap id = none ∧
      (∀ j ≥ freshId', j ≠ id → idMap j = none) ∧
      freeL'.length = uCfg.m ∧
      (freeL'.take freeTop').Nodup ∧
      (∀ j, j ∈ freeL'.take freeTop' ↔ j < freshId' ∧ j ≠ id ∧ idMap j = none) ∧
      (∀ k, freeTop' ≤ k → k < uCfg.m → freeL'.getD k 0 = 0)⌝ *
    Assn.list uH (uCfg.header freshId' freeTop') * Assn.list uCfg.freeIdBase freeL'

private theorem freshId_lt_of_freeTop_zero {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds : DictState}
    {freshId : ℕ} {recL freeL ownerL : List ℕ}
    (hI : UFan3Inv uCfg G U idMap ds freshId 0 recL freeL ownerL)
    (hcard : U.card < uCfg.m) : freshId < uCfg.m := by
  have hsub : Finset.range freshId ⊆ ufan3IdSet uCfg.m idMap := by
    intro id hid
    have hid_lt : id < freshId := Finset.mem_range.mp hid
    have hnot_none : idMap id ≠ none := by
      intro hnone
      have hm := (hI.free_mem_iff id).mpr ⟨hid_lt, hnone⟩
      simp at hm
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hnot_none
    exact mem_ufan3IdSet.mpr ⟨lt_of_lt_of_le hid_lt hI.fresh_le, f, hf⟩
  have hle : freshId ≤ U.card := by
    rw [← hI.card_idSet_eq, ← Finset.card_range freshId]
    exact Finset.card_le_card hsub
  omega

theorem u3AllocIdRaw_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 8 < 2 ^ w)
    (hp : p.procs[f]? = some u3AllocIdRaw) :
    MeetsPriv w p f ((u3AllocIdRawSpec w).withCost fun _ _ => 75) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨uCfg, G, U, idMap, ds, freshId, freeTop, recL, freeL, ownerL⟩ with hcard hW hI
  sep_words
  have hflen := hI.freeL_len
  have hft_le := hI.freeTop_le
  have hfr_le := hI.fresh_le
  sep_step; dsimp [UFan3Cfg.header] at hft; rcases hft.symm with rfl
  sep_step
  · -- `0 < freeTop`: pop from `freeIdBase[freeTop - 1]`
    have hft_lt : freeTop - 1 < freeL.length := by omega
    have hmem_top : freeL[freeTop - 1]'hft_lt ∈ freeL.take freeTop := by
      rw [List.mem_iff_getElem]
      refine ⟨freeTop - 1, by simp [hflen]; omega, ?_⟩
      simp [List.getElem_take]
    obtain ⟨hid_lt, hid_none⟩ := (hI.free_mem_iff _).mp hmem_top
    have htake_split : freeL.take freeTop = freeL.take (freeTop - 1) ++ [freeL[freeTop - 1]'hft_lt] := by
      have h1 : freeTop = (freeTop - 1) + 1 := by omega
      conv_lhs => rw [h1, List.take_add_one]
      rw [List.getElem?_eq_getElem hft_lt]; rfl
    have hnd_all := hI.free_nodup
    rw [htake_split, List.nodup_append] at hnd_all
    have hnd' : (freeL.take (freeTop - 1)).Nodup := hnd_all.1
    have hnot_in_pref : freeL[freeTop - 1]'hft_lt ∉ freeL.take (freeTop - 1) := fun hm =>
      hnd_all.2.2 _ hm _ (List.mem_singleton_self _) rfl
    have htake_set : (freeL.set (freeTop - 1) 0).take (freeTop - 1) = freeL.take (freeTop - 1) :=
      List.take_set_of_le (le_refl _)
    have hhdr_eq : (uCfg.header freshId freeTop).set 1 (freeTop - 1) =
        uCfg.header freshId (freeTop - 1) := by simp [UFan3Cfg.header]
    sep_step; sep_step; sep_step; sep_step
    rw [hhdr_eq]
    sep_step; sep_step; dsimp [UFan3Cfg.header] at hfreeId; rcases hfreeId.symm with rfl
    sep_step; sep_step; sep_step; sep_step
    sep_run
    · intro j hj _; exact hI.id_ge_fresh j hj
    · rw [htake_set]; exact hnd'
    · intro j
      rw [htake_set, hid]
      constructor
      · intro hj
        have hmem := hI.free_mem_iff j |>.mp (by rw [htake_split]; exact List.mem_append_left _ hj)
        exact ⟨hmem.1, fun heq => hnot_in_pref (heq ▸ hj), hmem.2⟩
      · rintro ⟨hj_lt, hj_ne, hj_none⟩
        have hmem := (hI.free_mem_iff j).mpr ⟨hj_lt, hj_none⟩
        rw [htake_split, List.mem_append, List.mem_singleton] at hmem
        exact hmem.resolve_right hj_ne
    · intro k hk1 hk2
      rw [List.getD_eq_getElem _ _ (by simp [hflen]; omega), List.getElem_set]
      by_cases hk : freeTop - 1 = k
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        have := hI.free_zero k (by omega) hk2
        rwa [List.getD_eq_getElem _ _ (by omega)] at this
  · -- `freeTop = 0`: bump `freshId`
    have hft0 : freeTop = 0 := by omega
    subst hft0
    have hfr_lt : freshId < uCfg.m := freshId_lt_of_freeTop_zero hI hcard
    have hfr1_w : freshId + 1 < 2 ^ w := by have := hW.rec_lt; omega
    sep_step
    sep_step; dsimp [UFan3Cfg.header] at hfr; rcases hfr.symm with rfl
    sep_step
    sep_apply (show Assn.list uH ((uCfg.header freshId 0).set 0 (freshId + 1)) =
        Assn.list uH (uCfg.header (freshId + 1) 0) by rfl)
    sep_run
    · exact hI.id_ge_fresh freshId le_rfl
    · intro j hj _; exact hI.id_ge_fresh j (by omega)
    · intro j
      simp only [List.take_zero, List.not_mem_nil, false_iff, not_and]
      intro hj_lt hj_ne hj_none
      have hm := (hI.free_mem_iff j).mpr ⟨by omega, hj_none⟩
      simp at hm
    · exact hI.free_zero

/-! ### `u3InsertCommit`: commit a validated, separable u-fan into `UFan3DS` -/

/-- Commit a pre-validated u-fan `f = ⟨u, v, wv, e1, e2, cu, cv, cw⟩` into `UFan3DS` in `O(1)`
oracle time (3 dictionary inserts), returning `id + 1`. -/
wram_def u3InsertCommit (fAlloc fWriteRec fIdxIns fDictIns : ℕ)
    (uH, u, v, wv, e1, e2, cu, cv, cw) {
  id := fAlloc(uH)
  recBase := mem[uH + 2]
  r := fWriteRec(recBase, id, 1, u, v, wv, e1, e2, cu, cv, cw)
  ownerBase := mem[uH + 4]
  mem[ownerBase + e1] := id + 1
  mem[ownerBase + e2] := id + 1
  af := mem[uH + 5]
  r := fIdxIns(af, id)
  D := mem[uH + 8]
  ku := 4 * u + 1
  kv := 4 * v + 1
  kw := 4 * wv + 1
  r := fDictIns(D, ku, cu, id)
  r := fDictIns(D, kv, cv, id)
  r := fDictIns(D, kw, cw, id)
  return id + 1
}

/-- Specification of `u3InsertCommit`: given `f` structurally valid, edge-disjoint from `U`, and
color-disjoint from `U` at `u, v, wv`, inserts `f` into `UFan3DS` at a fresh slot `id < uCfg.m`,
returning `id + 1` and preserving all non-tag-`1` dictionary keys. -/
def u3InsertCommitSpec (w : ℕ) :
    OSpec DictState (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ))) where
  pre := fun (uCfg, G, U, idMap) args ds =>
    ⨆ (uH : ℕ) (u : ℕ) (v : ℕ) (wv : ℕ) (e1 : ℕ) (e2 : ℕ)
      (cu : ℕ) (cv : ℕ) (cw : ℕ),
    let f : UFan3 ℕ ℕ := ⟨u, v, wv, e1, e2, cu, cv, cw⟩
    ⌜args = [uH, u, v, wv, e1, e2, cu, cv, cw] ∧
      IsStructurallyValid3 G uCfg.μ f ∧
      (∀ g ∈ U, Disjoint f.edges g.edges) ∧
      (∀ g ∈ U, g.colorAt u ≠ some cu ∧ g.colorAt v ≠ some cv ∧ g.colorAt wv ≠ some cw)⌝ *
    ufan3DS w uH uCfg G U idMap ds
  post := fun (uCfg, G, U, idMap) args ds res ds' =>
    ⨆ (uH : ℕ) (u : ℕ) (v : ℕ) (wv : ℕ) (e1 : ℕ) (e2 : ℕ)
      (cu : ℕ) (cv : ℕ) (cw : ℕ) (id : ℕ),
    let f : UFan3 ℕ ℕ := ⟨u, v, wv, e1, e2, cu, cv, cw⟩
    ⌜args = [uH, u, v, wv, e1, e2, cu, cv, cw] ∧
      res = id + 1 ∧ id < uCfg.m ∧ idMap id = none ∧
      DictPreservesNonPsi ds ds'⌝ *
    ufan3DS w uH uCfg G (insert f U) (Function.update idMap id (some f)) ds'

theorem u3Insert_structSep {G : EdgeGraph ℕ ℕ} {μ : ℕ} {U : Finset (UFan3 ℕ ℕ)}
    {f : UFan3 ℕ ℕ} (hS : IsStructurallySeparable3 G μ U)
    (hf : IsStructurallyValid3 G μ f)
    (hed : ∀ g ∈ U, Disjoint f.edges g.edges)
    (hcol : ∀ g ∈ U, g.colorAt f.center ≠ some f.colorCenter ∧
      g.colorAt f.leaf₁ ≠ some f.colorLeaf₁ ∧ g.colorAt f.leaf₂ ≠ some f.colorLeaf₂) :
    IsStructurallySeparable3 G μ (insert f U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hgU
    · exact hf
    · exact hS.mem_valid g hgU
  · intro g₁ hg₁ g₂ hg₂ hne
    rcases Finset.mem_insert.mp hg₁ with rfl | hg₁U <;>
      rcases Finset.mem_insert.mp hg₂ with rfl | hg₂U
    · exact absurd rfl hne
    · exact hed g₂ hg₂U
    · exact (hed g₁ hg₁U).symm
    · exact hS.edge_disjoint g₁ hg₁U g₂ hg₂U hne
  · intro x g₁ hg₁ g₂ hg₂ c hc₁ hc₂
    rcases Finset.mem_insert.mp hg₁ with rfl | hg₁U <;>
      rcases Finset.mem_insert.mp hg₂ with rfl | hg₂U
    · rfl
    · exfalso
      simp only [UFan3.colorAt] at hc₁
      split_ifs at hc₁ with h1 h2 h3
      · subst h1; cases hc₁; exact (hcol g₂ hg₂U).1 hc₂
      · subst h2; cases hc₁; exact (hcol g₂ hg₂U).2.1 hc₂
      · subst h3; cases hc₁; exact (hcol g₂ hg₂U).2.2 hc₂
    · exfalso
      simp only [UFan3.colorAt] at hc₂
      split_ifs at hc₂ with h1 h2 h3
      · subst h1; cases hc₂; exact (hcol g₁ hg₁U).1 hc₁
      · subst h2; cases hc₂; exact (hcol g₁ hg₁U).2.1 hc₁
      · subst h3; cases hc₂; exact (hcol g₁ hg₁U).2.2 hc₁
    · exact hS.color_inj x g₁ hg₁U g₂ hg₂U c hc₁ hc₂

private theorem u3Insert_psiDict {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds : DictState}
    {id : ℕ} {f : UFan3 ℕ ℕ} (hpsi : Psi3DictInv idMap ds)
    (huv : f.center ≠ f.leaf₁) (huw : f.center ≠ f.leaf₂) (hvw : f.leaf₁ ≠ f.leaf₂)
    (hnone_id : idMap id = none) :
    Psi3DictInv (Function.update idMap id (some f))
      (Function.update
        (Function.update
          (Function.update ds (keyPsi f.center f.colorCenter) (some id))
          (keyPsi f.leaf₁ f.colorLeaf₁) (some id))
        (keyPsi f.leaf₂ f.colorLeaf₂) (some id)) := by
  intro x c
  constructor
  · intro id' hget
    by_cases h3 : keyPsi x c = keyPsi f.leaf₂ f.colorLeaf₂
    · rw [h3, Function.update_self, Option.some.injEq] at hget; subst hget
      obtain ⟨rfl, rfl⟩ := keyPsi_inj h3
      exact ⟨f, by simp, UFan3.colorAt_leaf₂ huw hvw⟩
    · rw [Function.update_of_ne h3] at hget
      by_cases h2 : keyPsi x c = keyPsi f.leaf₁ f.colorLeaf₁
      · rw [h2, Function.update_self, Option.some.injEq] at hget; subst hget
        obtain ⟨rfl, rfl⟩ := keyPsi_inj h2
        exact ⟨f, by simp, UFan3.colorAt_leaf₁ huv⟩
      · rw [Function.update_of_ne h2] at hget
        by_cases h1 : keyPsi x c = keyPsi f.center f.colorCenter
        · rw [h1, Function.update_self, Option.some.injEq] at hget; subst hget
          obtain ⟨rfl, rfl⟩ := keyPsi_inj h1
          exact ⟨f, by simp, UFan3.colorAt_center f⟩
        · rw [Function.update_of_ne h1] at hget
          obtain ⟨g, hg, hgc⟩ := (hpsi x c).1 id' hget
          have hne : id' ≠ id := fun heq => by subst heq; rw [hnone_id] at hg; cases hg
          exact ⟨g, by rw [Function.update_of_ne hne]; exact hg, hgc⟩
  · intro hnone id' g hslot hgc
    by_cases h3 : keyPsi x c = keyPsi f.leaf₂ f.colorLeaf₂
    · rw [h3, Function.update_self] at hnone; cases hnone
    · rw [Function.update_of_ne h3] at hnone
      by_cases h2 : keyPsi x c = keyPsi f.leaf₁ f.colorLeaf₁
      · rw [h2, Function.update_self] at hnone; cases hnone
      · rw [Function.update_of_ne h2] at hnone
        by_cases h1 : keyPsi x c = keyPsi f.center f.colorCenter
        · rw [h1, Function.update_self] at hnone; cases hnone
        · rw [Function.update_of_ne h1] at hnone
          by_cases hid' : id' = id
          · subst hid'
            simp only [Function.update_self, Option.some.injEq] at hslot; subst hslot
            simp only [UFan3.colorAt] at hgc
            split_ifs at hgc with hx1 hx2 hx3
            · subst hx1; cases hgc; exact h1 rfl
            · subst hx2; cases hgc; exact h2 rfl
            · subst hx3; cases hgc; exact h3 rfl
          · rw [Function.update_of_ne hid'] at hslot
            exact (hpsi x c).2 hnone id' g hslot hgc

theorem u3InsertCommit_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f fAlloc fWriteRec fIdxIns : ℕ}
    (hw : 9 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (u3InsertCommit fAlloc fWriteRec fIdxIns dp.fInsert))
    (isPriv : ℕ → Bool)
    (hAlloc : OMeets (rdictOracle w dp isPriv) w p fAlloc
      (((u3AllocIdRawSpec w).withCost fun _ _ => 75).toOSpec DictState))
    (hWriteRec : OMeets (rdictOracle w dp isPriv) w p fWriteRec
      ((u3WriteRecSpec.withCost fun _ _ => 85).toOSpec DictState))
    (hIdxIns : OMeets (rdictOracle w dp isPriv) w p fIdxIns
      ((idxSetInsertSpec.withCost fun _ _ => 55).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((u3InsertCommitSpec w).withCost fun _ _ => 390) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hIns := rdictInsert_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨uCfg, G, U, idMap⟩ with hvf hed hcol
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hI : UFan3Inv uCfg G U idMap ds freshId freeTop recL freeL ownerL := h
  have hW : UFan3WordOk w uCfg := h_1
  let f0 : UFan3 ℕ ℕ := ⟨u, v, wv, e1, e2, cu, cv, cw⟩
  have hf_not_mem : f0 ∉ U := fun hm => by
    have hd := hed f0 hm
    exact Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  have hS' : IsStructurallySeparable3 G uCfg.μ (insert f0 U) :=
    u3Insert_structSep hI.struct_sep hvf hed hcol
  have hcard_lt : U.card < uCfg.m := by
    have h2 := hS'.two_mul_card_le_edges
    rw [Finset.card_insert_of_notMem hf_not_mem, hI.edges_eq, Finset.card_range] at h2
    omega
  have he1_lt : e1 < uCfg.m := Finset.mem_range.mp (hI.edges_eq ▸ hvf.edge₁_mem)
  have he2_lt : e2 < uCfg.m := Finset.mem_range.mp (hI.edges_eq ▸ hvf.edge₂_mem)
  have he1_ne_e2 : e1 ≠ e2 := hvf.edge₁_ne_edge₂
  have hu_lt : u < uCfg.n := hI.ends_lt e1 hvf.edge₁_mem u (hvf.ends_edge₁ ▸ Sym2.mem_mk_left _ _)
  have hv_lt : v < uCfg.n := hI.ends_lt e1 hvf.edge₁_mem v (hvf.ends_edge₁ ▸ Sym2.mem_mk_right _ _)
  have hw_lt : wv < uCfg.n := hI.ends_lt e2 hvf.edge₂_mem wv (hvf.ends_edge₂ ▸ Sym2.mem_mk_right _ _)
  sep_step from (uCfg, G, U, idMap, ds, freshId, freeTop, recL, freeL, ownerL) with
    hid_fr hfr'_le hft'_le hid_none hge_fr' hfl'_len hfl'_nd hfl'_mem hfl'_zero
  have hid_lt : id < uCfg.m := by omega
  have hid1_w : id + 1 < 2 ^ w := by have := hW.rec_lt; omega
  have hrlen := hI.recL_len
  have holen := hI.ownerL_len
  have h9id : 9 * id + 9 ≤ recL.length := by omega
  sep_step; dsimp [UFan3Cfg.header] at hrecBase; subst hrecBase
  sep_step from recL with hr'len hr'eq
  sep_step; dsimp [UFan3Cfg.header] at hownerBase; subst hownerBase
  sep_step; sep_step
  sep_step; dsimp [UFan3Cfg.header] at haf; subst haf
  sep_step from (uCfg.m, ufan3IdSet uCfg.m idMap)
  sep_step; dsimp [UFan3Cfg.header] at hD; subst hD
  have hku_lt : 4 * u + 1 < 2 ^ w := by have := hW.key_lt; wr_omega
  have hkv_lt : 4 * v + 1 < 2 ^ w := by have := hW.key_lt; wr_omega
  have hkw_lt : 4 * wv + 1 < 2 ^ w := by have := hW.key_lt; wr_omega
  have htag_u : (4 * u + 1) % 4 < 3 := by omega
  have htag_v : (4 * v + 1) % 4 < 3 := by omega
  have htag_w : (4 * wv + 1) % 4 < 3 := by omega
  have hopen0 := hI.dictOpen; have hcap0 := hI.dictCap
  have hcr_u : ColorInRange ds cu := hI.dictColorsFit.colorInRange_of_le hvf.colorCenter_le
  have hkr_u : KeyInRange ds (4 * u + 1) := hI.dictKeysFit.keyInRange_psi hu_lt
  have hdom0 : ∀ x c, ds (keyPsi x c) ≠ none → ∃ g ∈ insert f0 U, g.colorAt x = some c := by
    intro x c hne
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨g, hg, hgc⟩ := (hI.psiDict x c).1 j hj
    exact ⟨g, Finset.mem_insert_of_mem (hI.id_mem_U j g hg), hgc⟩
  have h2m_le : 2 * uCfg.m ≤ uCfg.dictK / 8 := by have := hI.dictCap_ge; omega
  have hlive1' : ∃ K, ds (3, 1) = some K ∧
      LiveTagCardLe (Function.update ds (4 * u + 1, cu) (some id)) ((4 * u + 1) % 4) (K / 8) := by
    refine ⟨uCfg.dictK, hcap0, ?_⟩
    rw [show (4 * u + 1) % 4 = 1 by omega]
    refine liveTagCardLe_mono h2m_le (liveTagCardLe_tag1_of_ufan3 hI.edges_eq hS' fun x c hne => ?_)
    by_cases hk : keyPsi x c = keyPsi u cu
    · obtain ⟨rfl, rfl⟩ := keyPsi_inj hk
      exact ⟨f0, Finset.mem_insert_self _ _, UFan3.colorAt_center f0⟩
    · have hk' : keyPsi x c ≠ (4 * u + 1, cu) := hk
      rw [Function.update_of_ne hk'] at hne; exact hdom0 x c hne
  sep_step; sep_step; sep_step
  sep_step from (uCfg.dictH, 4 * u + 1, cu, id)
  let ds1 := Function.update ds (4 * u + 1, cu) (some id)
  have hpres1 : DictPreservesNonPsi ds ds1 := DictPreservesNonPsi.update_keyPsi ds u cu (some id)
  have hopen1 : ds1 (3, 0) = some uCfg.dictH := (hpres1 (3, 0) (by decide)).symm.trans hopen0
  have hcap1 : ds1 (3, 1) = some uCfg.dictK := (hpres1 (3, 1) (by decide)).symm.trans hcap0
  have hcr_v : ColorInRange ds1 cv :=
    (hI.dictColorsFit.of_preservesNonPsi hpres1).colorInRange_of_le hvf.colorLeaf₁_le
  have hkr_v : KeyInRange ds1 (4 * v + 1) :=
    (hI.dictKeysFit.of_preservesNonPsi hpres1).keyInRange_psi hv_lt
  have hdom1 : ∀ x c, ds1 (keyPsi x c) ≠ none → ∃ g ∈ insert f0 U, g.colorAt x = some c := by
    intro x c hne
    by_cases hk : keyPsi x c = keyPsi u cu
    · obtain ⟨rfl, rfl⟩ := keyPsi_inj hk
      exact ⟨f0, Finset.mem_insert_self _ _, UFan3.colorAt_center f0⟩
    · have hk' : (4 * x + 1, c) ≠ (4 * u + 1, cu) := hk
      rw [show ds1 (keyPsi x c) = ds (keyPsi x c) from Function.update_of_ne hk' _ ds] at hne
      exact hdom0 x c hne
  have hlive2' : ∃ K, ds1 (3, 1) = some K ∧
      LiveTagCardLe (Function.update ds1 (4 * v + 1, cv) (some id)) ((4 * v + 1) % 4) (K / 8) := by
    refine ⟨uCfg.dictK, hcap1, ?_⟩
    rw [show (4 * v + 1) % 4 = 1 by omega]
    refine liveTagCardLe_mono h2m_le (liveTagCardLe_tag1_of_ufan3 hI.edges_eq hS' fun x c hne => ?_)
    by_cases hk : keyPsi x c = keyPsi v cv
    · obtain ⟨rfl, rfl⟩ := keyPsi_inj hk
      exact ⟨f0, Finset.mem_insert_self _ _, UFan3.colorAt_leaf₁ hvf.center_ne_leaf₁⟩
    · have hk' : keyPsi x c ≠ (4 * v + 1, cv) := hk
      rw [Function.update_of_ne hk'] at hne; exact hdom1 x c hne
  sep_step from (uCfg.dictH, 4 * v + 1, cv, id)
  let ds2 := Function.update ds1 (4 * v + 1, cv) (some id)
  have hpres2 : DictPreservesNonPsi ds1 ds2 := DictPreservesNonPsi.update_keyPsi ds1 v cv (some id)
  have hopen2 : ds2 (3, 0) = some uCfg.dictH := (hpres2 (3, 0) (by decide)).symm.trans hopen1
  have hcap2 : ds2 (3, 1) = some uCfg.dictK := (hpres2 (3, 1) (by decide)).symm.trans hcap1
  have hcr_w : ColorInRange ds2 cw :=
    (hI.dictColorsFit.of_preservesNonPsi (hpres1.trans hpres2)).colorInRange_of_le hvf.colorLeaf₂_le
  have hkr_w : KeyInRange ds2 (4 * wv + 1) :=
    (hI.dictKeysFit.of_preservesNonPsi (hpres1.trans hpres2)).keyInRange_psi hw_lt
  have hdom2 : ∀ x c, ds2 (keyPsi x c) ≠ none → ∃ g ∈ insert f0 U, g.colorAt x = some c := by
    intro x c hne
    by_cases hk : keyPsi x c = keyPsi v cv
    · obtain ⟨rfl, rfl⟩ := keyPsi_inj hk
      exact ⟨f0, Finset.mem_insert_self _ _, UFan3.colorAt_leaf₁ hvf.center_ne_leaf₁⟩
    · have hk' : (4 * x + 1, c) ≠ (4 * v + 1, cv) := hk
      rw [show ds2 (keyPsi x c) = ds1 (keyPsi x c) from Function.update_of_ne hk' _ ds1] at hne
      exact hdom1 x c hne
  have hlive3' : ∃ K, ds2 (3, 1) = some K ∧
      LiveTagCardLe (Function.update ds2 (4 * wv + 1, cw) (some id)) ((4 * wv + 1) % 4) (K / 8) := by
    refine ⟨uCfg.dictK, hcap2, ?_⟩
    rw [show (4 * wv + 1) % 4 = 1 by omega]
    refine liveTagCardLe_mono h2m_le (liveTagCardLe_tag1_of_ufan3 hI.edges_eq hS' fun x c hne => ?_)
    by_cases hk : keyPsi x c = keyPsi wv cw
    · obtain ⟨rfl, rfl⟩ := keyPsi_inj hk
      exact ⟨f0, Finset.mem_insert_self _ _, UFan3.colorAt_leaf₂ hvf.center_ne_leaf₂ hvf.leaf₁_ne_leaf₂⟩
    · have hk' : keyPsi x c ≠ (4 * wv + 1, cw) := hk
      rw [Function.update_of_ne hk'] at hne; exact hdom2 x c hne
  sep_step from (uCfg.dictH, 4 * wv + 1, cw, id)
  let ds' := Function.update ds2 (4 * wv + 1, cw) (some id)
  have hpres3 : DictPreservesNonPsi ds2 ds' := DictPreservesNonPsi.update_keyPsi ds2 wv cw (some id)
  have hpres : DictPreservesNonPsi ds ds' := (hpres1.trans hpres2).trans hpres3
  let idMap' := Function.update idMap id (some f0)
  have hidSet_eq : insert id (ufan3IdSet uCfg.m idMap) = ufan3IdSet uCfg.m idMap' := by
    ext j
    simp only [Finset.mem_insert, mem_ufan3IdSet, idMap']
    by_cases hj : j = id
    · subst hj; simp [hid_lt]
    · simp [hj]
  have hI' : UFan3Inv uCfg G (insert f0 U) idMap' ds' freshId' freeTop' recL' freeL'
      ((ownerL.set e1 (id + 1)).set e2 (id + 1)) := by
    refine ⟨hI.edges_eq, hI.ends_lt, hS', hfr'_le, hft'_le, ?_, ?_, ?_, ?_,
      hfl'_len, hfl'_nd, ?_, hfl'_zero, by omega, ?_, by simp [holen], ?_, ?_, ?_,
      (hpres (3, 0) (by decide)).symm.trans hopen0,
      (hpres (3, 1) (by decide)).symm.trans hcap0, hI.dictCap_ge,
      hI.dictColorsFit.of_preservesNonPsi hpres,
      hI.dictKeysFit.of_preservesNonPsi hpres⟩
    · intro j hj; dsimp [idMap']; rw [Function.update_of_ne (by omega)]; exact hge_fr' j hj (by omega)
    · intro j g hg
      by_cases hj : j = id
      · subst hj; simp only [idMap', Function.update_self, Option.some.injEq] at hg
        subst hg; exact Finset.mem_insert_self _ _
      · rw [show idMap' j = idMap j from Function.update_of_ne hj _ _] at hg
        exact Finset.mem_insert_of_mem (hI.id_mem_U j g hg)
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hgU
      · exact ⟨id, hid_fr, by simp [idMap']⟩
      · obtain ⟨j, hj, hslot⟩ := hI.U_mem_id g hgU
        have hj_ne : j ≠ id := fun heq => by subst heq; rw [hid_none] at hslot; cases hslot
        have hj_fr' : j < freshId' := by
          by_contra hge; rw [hge_fr' j (by omega) hj_ne] at hslot; cases hslot
        exact ⟨j, hj_fr', by rw [show idMap' j = idMap j from Function.update_of_ne hj_ne _ _]; exact hslot⟩
    · intro j₁ j₂ g hg₁ hg₂
      by_cases h1 : j₁ = id <;> by_cases h2 : j₂ = id
      · omega
      · subst h1
        simp only [idMap', Function.update_self, Option.some.injEq] at hg₁; subst hg₁
        rw [show idMap' j₂ = idMap j₂ from Function.update_of_ne h2 _ _] at hg₂
        exact absurd (hI.id_mem_U j₂ f0 hg₂) hf_not_mem
      · subst h2
        simp only [idMap', Function.update_self, Option.some.injEq] at hg₂; subst hg₂
        rw [show idMap' j₁ = idMap j₁ from Function.update_of_ne h1 _ _] at hg₁
        exact absurd (hI.id_mem_U j₁ f0 hg₁) hf_not_mem
      · rw [show idMap' j₁ = idMap j₁ from Function.update_of_ne h1 _ _] at hg₁
        rw [show idMap' j₂ = idMap j₂ from Function.update_of_ne h2 _ _] at hg₂
        exact hI.id_inj j₁ j₂ g hg₁ hg₂
    · intro j; rw [hfl'_mem j]
      by_cases hj : j = id
      · subst hj; simp [idMap']
      · simp [idMap', hj]
    · intro j hj k hk
      rw [hr'eq j k (by omega) hk]
      by_cases hji : j = id
      · subst hji; simp [idMap', ufan3Record, f0]
      · simp only [hji, ↓reduceIte, idMap', Function.update_of_ne hji]
        exact hI.recL_eq j hj k hk
    · intro e he j
      rw [List.getD_eq_getElem _ _ (by simp [holen]; omega), List.getElem_set]
      by_cases h2 : e2 = e
      · subst h2
        simp only [↓reduceIte]
        constructor
        · intro heq; have hji : j = id := by omega
          subst hji; exact ⟨f0, by simp [idMap'], by simp [f0, UFan3.edges]⟩
        · rintro ⟨g, hg, heg⟩
          by_cases hji : j = id
          · omega
          · exfalso
            rw [show idMap' j = idMap j from Function.update_of_ne hji _ _] at hg
            exact Finset.disjoint_left.mp (hed g (hI.id_mem_U j g hg))
              (by simp [UFan3.edges]) heg
      · simp only [h2, ↓reduceIte, List.getElem_set]
        by_cases h1 : e1 = e
        · subst h1
          simp only [↓reduceIte]
          constructor
          · intro heq; have hji : j = id := by omega
            subst hji; exact ⟨f0, by simp [idMap'], by simp [f0, UFan3.edges]⟩
          · rintro ⟨g, hg, heg⟩
            by_cases hji : j = id
            · omega
            · exfalso
              rw [show idMap' j = idMap j from Function.update_of_ne hji _ _] at hg
              exact Finset.disjoint_left.mp (hed g (hI.id_mem_U j g hg))
                (by simp [UFan3.edges]) heg
        · simp only [h1, ↓reduceIte]
          rw [← List.getD_eq_getElem _ _ (by omega), hI.ownerL_pos e he j]
          constructor
          · rintro ⟨g, hg, heg⟩
            have hji : j ≠ id := fun heq => by subst heq; rw [hid_none] at hg; cases hg
            exact ⟨g, by rw [show idMap' j = idMap j from Function.update_of_ne hji _ _]; exact hg, heg⟩
          · rintro ⟨g, hg, heg⟩
            by_cases hji : j = id
            · subst hji
              simp only [idMap', Function.update_self, Option.some.injEq] at hg; subst hg
              simp only [f0, UFan3.edges, Finset.mem_insert, Finset.mem_singleton] at heg
              exact absurd heg (by push Not; exact ⟨Ne.symm h1, Ne.symm h2⟩)
            · rw [show idMap' j = idMap j from Function.update_of_ne hji _ _] at hg
              exact ⟨g, hg, heg⟩
    · intro e he
      rw [List.getD_eq_getElem _ _ (by simp [holen]; omega), List.getElem_set]
      by_cases h2 : e2 = e
      · subst h2
        simp only [↓reduceIte, Nat.succ_ne_zero, false_iff, not_forall, not_not]
        exact ⟨id, f0, by simp [idMap'], by simp [f0, UFan3.edges]⟩
      · simp only [h2, ↓reduceIte, List.getElem_set]
        by_cases h1 : e1 = e
        · subst h1
          simp only [↓reduceIte, Nat.succ_ne_zero, false_iff, not_forall, not_not]
          exact ⟨id, f0, by simp [idMap'], by simp [f0, UFan3.edges]⟩
        · simp only [h1, ↓reduceIte]
          rw [← List.getD_eq_getElem _ _ (by omega), hI.ownerL_zero e he]
          constructor
          · intro hall j g hg
            by_cases hji : j = id
            · subst hji
              simp only [idMap', Function.update_self, Option.some.injEq] at hg; subst hg
              simp only [f0, UFan3.edges, Finset.mem_insert, Finset.mem_singleton]
              push Not; exact ⟨Ne.symm h1, Ne.symm h2⟩
            · rw [show idMap' j = idMap j from Function.update_of_ne hji _ _] at hg
              exact hall j g hg
          · intro hall j g hg
            have hji : j ≠ id := fun heq => by subst heq; rw [hid_none] at hg; cases hg
            exact hall j g (by rw [show idMap' j = idMap j from Function.update_of_ne hji _ _]; exact hg)
    · have hpsi' := u3Insert_psiDict hI.psiDict hvf.center_ne_leaf₁ hvf.center_ne_leaf₂
        hvf.leaf₁_ne_leaf₂ hid_none
      simpa only [ds', ds2, ds1, keyPsi, f0, idMap'] using hpsi'
  sep_apply (show idxSet uCfg.activeFansBase uCfg.m (insert id (ufan3IdSet uCfg.m idMap)) =
      idxSet uCfg.activeFansBase uCfg.m (ufan3IdSet uCfg.m idMap') by rw [hidSet_eq])
  sep_apply ufan3DS_intro hI' hW
  sep_run

end VizingDet.Sec8
