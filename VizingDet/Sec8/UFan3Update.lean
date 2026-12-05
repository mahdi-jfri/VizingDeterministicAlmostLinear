module

public import VizingDet.Sec8.UFan3Ops

/-!
# Section 8 in-place color updates for `UFan3DS` (`u3SetColorAt`, `u3SwapColorsAt`)

Implements and verifies the `O(1)` color-update operations on `UFan3DS` (`ds.tex`, Section 8.1;
`prelim.tex`, Algorithm 1):

* `u3UpdateSlotColor (uH, id, z, cNew)`: raw in-place update of the color word of vertex `z` in
  record slot `id`, returning the previous color `cOld` (`MeetsPriv`, cost `105`).
* `u3SetColorAt (fUpdateSlotColor fDictDel fDictIns) (uH, id, z, cNew)`: updates `c_f(z) ← cNew`
  for live slot `id` in both the record array and `ψ`, updating `U` to
  `insert (f.setColorAt z cNew) (U.erase f)` in `220` oracle steps (`≤ 2` dictionary calls),
  preserving `DictPreservesNonPsi`.
* `u3SwapColorsAt (fLookup fUpdateSlotColor fDictDel fDictIns) (uH, z, a, b)`: swaps `a ↔ b` at
  vertex `z` across all u-fans in `U` (handling `0`, `1`, or `2` distinct u-fans at `z`
  simultaneously without collision), updating `U` to `U.image (·.swapColorAt z a b)` in `480`
  oracle steps (`≤ 4` dictionary calls), preserving `DictPreservesNonPsi`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9

namespace VizingDet.Sec8

/-! ### `u3UpdateSlotColor`: in-place record color update returning the previous color -/

/-- Update the color word of vertex `z ∈ f.vertices` in slot `id` to `cNew` and return the
previous color `cOld`, in `O(1)` time. -/
wram_def u3UpdateSlotColor (uH, id, z, cNew) {
  recBase := mem[uH + 2]
  base := recBase + 9 * id
  u := mem[base + 1]
  if z == u {
    cOld := mem[base + 6]
    mem[base + 6] := cNew
    return cOld
  }
  v := mem[base + 2]
  if z == v {
    cOld := mem[base + 7]
    mem[base + 7] := cNew
    return cOld
  }
  cOld := mem[base + 8]
  mem[base + 8] := cNew
  return cOld
}

/-- Specification of `u3UpdateSlotColor`. -/
def u3UpdateSlotColorSpec (w : ℕ) :
    Spec (UFan3Cfg × ℕ × ℕ × List ℕ × UFan3 ℕ ℕ) where
  pre := fun (uCfg, freshId, freeTop, recL, f0) args =>
    ⨆ (uH : ℕ) (id : ℕ) (z : ℕ) (cNew : ℕ),
    ⌜args = [uH, id, z, cNew] ∧
      id < uCfg.m ∧ recL.length = 9 * uCfg.m ∧
      9 * uCfg.m + 9 < 2 ^ w ∧
      f0.center ≠ f0.leaf₁ ∧ f0.center ≠ f0.leaf₂ ∧ f0.leaf₁ ≠ f0.leaf₂ ∧
      z ∈ f0.vertices ∧
      (∀ j < 9, recL.getD (9 * id + j) 0 = (ufan3Record (some f0)).getD j 0)⌝ *
    Assn.list uH (uCfg.header freshId freeTop) *
    Assn.list uCfg.recBase recL
  post := fun (uCfg, freshId, freeTop, recL, f0) args cOld =>
    ⨆ (uH : ℕ) (id : ℕ) (z : ℕ) (cNew : ℕ) (recL' : List ℕ),
    ⌜args = [uH, id, z, cNew] ∧
      f0.colorAt z = some cOld ∧
      recL'.length = recL.length ∧
      (∀ j < uCfg.m, ∀ k < 9,
        recL'.getD (9 * j + k) 0 =
          if j = id then (ufan3Record (some (f0.setColorAt z cNew))).getD k 0
          else recL.getD (9 * j + k) 0)⌝ *
    Assn.list uH (uCfg.header freshId freeTop) *
    Assn.list uCfg.recBase recL'

private theorem u3UpdateSlotColor_recL_set {uCfg : UFan3Cfg} {recL : List ℕ} {id z cNew off : ℕ}
    {f0 : UFan3 ℕ ℕ}
    (hlen : recL.length = 9 * uCfg.m) (hid : id < uCfg.m) (hoff : off < 9)
    (hslot : ∀ j < 9, recL.getD (9 * id + j) 0 = (ufan3Record (some f0)).getD j 0)
    (hspec : ∀ k < 9,
      (if k = off then cNew else (ufan3Record (some f0)).getD k 0) =
        (ufan3Record (some (f0.setColorAt z cNew))).getD k 0) :
    ∀ j < uCfg.m, ∀ k < 9,
      (recL.set (9 * id + off) cNew).getD (9 * j + k) 0 =
        if j = id then (ufan3Record (some (f0.setColorAt z cNew))).getD k 0
        else recL.getD (9 * j + k) 0 := by
  intro j hj k hk
  by_cases hji : j = id
  · subst hji
    simp only [↓reduceIte]
    rw [← hspec k hk]
    by_cases hko : k = off
    · subst hko
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
      simp
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
          ← List.getD_eq_getElem?_getD, hslot k hk]
      simp [hko]
  · simp only [hji, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]

theorem u3UpdateSlotColor_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 9 < 2 ^ w)
    (hp : p.procs[f]? = some u3UpdateSlotColor) :
    MeetsPriv w p f ((u3UpdateSlotColorSpec w).withCost fun _ _ => 105) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨uCfg, freshId, freeTop, recL, f0⟩ with hid hlen h9m huv huw hvw hz hslot
  sep_words
  have hslot_get : ∀ j (hj : j < 9), recL[9 * id + j]'(by omega) = (ufan3Record (some f0)).getD j 0 := by
    intro j hj
    have h1 := hslot j hj
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 9 * id + j < recL.length by omega)] using h1
  sep_step; dsimp [UFan3Cfg.header] at hrecBase; subst hrecBase
  sep_step; subst hbase
  sep_step; rw [hslot_get 1 (by omega)] at hu; simp [ufan3Record] at hu; subst hu
  sep_step
  · -- `z = f0.center`
    subst hcond
    sep_step; sep_step; rw [hslot_get 6 (by omega)] at hcOld; simp [ufan3Record] at hcOld; subst hcOld
    sep_run
    exact u3UpdateSlotColor_recL_set hlen hid (by omega) hslot (fun k hk => by
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [ufan3Record, UFan3.setColorAt, huv, huw])
  sep_step
  sep_step; rw [hslot_get 2 (by omega)] at hv; simp [ufan3Record] at hv; subst hv
  sep_step
  · -- `z = f0.leaf₁`
    subst hcond_1
    sep_step; sep_step; rw [hslot_get 7 (by omega)] at hcOld; simp [ufan3Record] at hcOld; subst hcOld
    sep_run
    · exact UFan3.colorAt_leaf₁ huv
    · exact u3UpdateSlotColor_recL_set hlen hid (by omega) hslot (fun k hk => by
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [ufan3Record, UFan3.setColorAt, huv.symm, hvw])
  sep_step
  have hzw : z = f0.leaf₂ := by
    simp only [UFan3.vertices, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact absurd rfl hcond
    · exact absurd rfl hcond_1
    · rfl
  subst hzw
  sep_step; rw [hslot_get 8 (by omega)] at hcOld; simp [ufan3Record] at hcOld; subst hcOld
  sep_run
  · exact UFan3.colorAt_leaf₂ huw hvw
  · exact u3UpdateSlotColor_recL_set hlen hid (by omega) hslot (fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [ufan3Record, UFan3.setColorAt, huw.symm, hvw.symm])

/-! ### Pure helper lemmas for `u3SetColorAt` and `u3SwapColorsAt` -/

private theorem setColorAt_eq_self_of_colorAt {f : UFan3 ℕ ℕ} {z c : ℕ}
    (huv : f.center ≠ f.leaf₁) (huw : f.center ≠ f.leaf₂) (hvw : f.leaf₁ ≠ f.leaf₂)
    (hc : f.colorAt z = some c) :
    f.setColorAt z c = f := by
  cases f
  unfold UFan3.colorAt at hc
  simp only [UFan3.setColorAt, UFan3.mk.injEq, true_and] at huv huw hvw ⊢
  split_ifs at hc with h1 h2 h3
  · cases hc; subst h1; simp [huv, huw]
  · cases hc; subst h2; simp [huv.symm, hvw]
  · cases hc; subst h3; simp [huw.symm, hvw.symm]

private theorem ufan3IdSet_update_some {m id : ℕ} {idMap : ℕ → Option (UFan3 ℕ ℕ)}
    {f0 f1 : UFan3 ℕ ℕ} (hslot : idMap id = some f0) :
    ufan3IdSet m (Function.update idMap id (some f1)) = ufan3IdSet m idMap := by
  ext j
  simp only [mem_ufan3IdSet]
  by_cases hji : j = id
  · subst hji; simp [hslot]
  · simp [Function.update_of_ne hji]

private theorem u3SetColorAt_psiDict {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds : DictState}
    {id z cOld cNew : ℕ} {f0 : UFan3 ℕ ℕ}
    (hpsi : Psi3DictInv idMap ds)
    (hslot : idMap id = some f0)
    (hz : z ∈ f0.vertices)
    (hOld : f0.colorAt z = some cOld)
    (hne_c : cOld ≠ cNew)
    (hfree : ∀ j g, idMap j = some g → j ≠ id → g.colorAt z ≠ some cNew)
    (hU_inj : ∀ x id1 id2 g1 g2 c,
      idMap id1 = some g1 → idMap id2 = some g2 →
      g1.colorAt x = some c → g2.colorAt x = some c → id1 = id2) :
    let f' := f0.setColorAt z cNew
    let idMap' := Function.update idMap id (some f')
    let ds' := Function.update (Function.update ds (keyPsi z cOld) none) (keyPsi z cNew) (some id)
    Psi3DictInv idMap' ds' := by
  intro f' idMap' ds' x c
  have hne_k : keyPsi z cNew ≠ keyPsi z cOld := fun h => hne_c (congrArg Prod.snd h).symm
  constructor
  · intro j hj
    by_cases hkn : keyPsi x c = keyPsi z cNew
    · have hx : x = z := by have := congrArg Prod.fst hkn; simp only [keyPsi] at this; omega
      have hc : c = cNew := congrArg Prod.snd hkn
      rcases hx.symm with rfl; rcases hc.symm with rfl
      simp only [ds', Function.update_self, Option.some.injEq] at hj
      rcases hj.symm with rfl
      exact ⟨f', by simp [idMap'], UFan3.colorAt_setColorAt_self hz cNew⟩
    · have hko : keyPsi x c ≠ keyPsi z cOld := by
        intro h; simp [ds', h, hne_k.symm] at hj
      have hds_j : ds (keyPsi x c) = some j := by
        simpa [ds', Function.update_of_ne hkn, Function.update_of_ne hko] using hj
      obtain ⟨g, hg_slot, hgc⟩ := (hpsi x c).1 j hds_j
      by_cases hji : j = id
      · subst hji
        rw [hslot] at hg_slot; cases hg_slot
        have hxz : x ≠ z := by
          intro h; subst h; rw [hOld, Option.some.injEq] at hgc; subst hgc; exact hko rfl
        exact ⟨f', by simp [idMap'], by rw [UFan3.colorAt_setColorAt_of_ne f0 hxz cNew]; exact hgc⟩
      · exact ⟨g, by rw [show idMap' j = idMap j from Function.update_of_ne hji _ _]; exact hg_slot, hgc⟩
  · intro hnone j g hj_slot hgc
    have hkn : keyPsi x c ≠ keyPsi z cNew := by
      intro h; simp [ds', h] at hnone
    by_cases hji : j = id
    · subst hji
      simp only [idMap', Function.update_self, Option.some.injEq] at hj_slot
      subst hj_slot
      by_cases hxz : x = z
      · subst hxz
        rw [UFan3.colorAt_setColorAt_self hz cNew, Option.some.injEq] at hgc
        subst hgc; exact hkn rfl
      · rw [UFan3.colorAt_setColorAt_of_ne f0 hxz cNew] at hgc
        have hko : keyPsi x c ≠ keyPsi z cOld := fun h => by
          have := congrArg Prod.fst h; simp only [keyPsi] at this; omega
        have hds_none : ds (keyPsi x c) = none := by
          simpa [ds', Function.update_of_ne hkn, Function.update_of_ne hko] using hnone
        exact (hpsi x c).2 hds_none j f0 hslot hgc
    · rw [show idMap' j = idMap j from Function.update_of_ne hji _ _] at hj_slot
      by_cases hko : keyPsi x c = keyPsi z cOld
      · have hx : x = z := by have := congrArg Prod.fst hko; simp only [keyPsi] at this; omega
        have hc : c = cOld := congrArg Prod.snd hko
        rcases hx.symm with rfl; rcases hc.symm with rfl
        exact hji (hU_inj z j id g f0 cOld hj_slot hslot hgc hOld)
      · have hds_none : ds (keyPsi x c) = none := by
          simpa [ds', Function.update_of_ne hkn, Function.update_of_ne hko] using hnone
        exact (hpsi x c).2 hds_none j g hj_slot hgc

/-- Build `UFan3Inv` after replacing the color at `z` in live slot `id` from `cOld` to `cNew`
(`cOld ≠ cNew`), using `recL'` from `u3UpdateSlotColor`. -/
private theorem ufan3Inv_setColorAt {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds : DictState}
    {freshId freeTop id z cOld cNew : ℕ} {recL recL' freeL ownerL : List ℕ} {f0 : UFan3 ℕ ℕ}
    (hI : UFan3Inv uCfg G U idMap ds freshId freeTop recL freeL ownerL)
    (hslot : idMap id = some f0)
    (hz : z ∈ f0.vertices) (hOld : f0.colorAt z = some cOld) (hne_c : cOld ≠ cNew)
    (hc1 : 1 ≤ cNew) (hc2 : cNew ≤ uCfg.μ)
    (hfree : ∀ g ∈ U, g ≠ f0 → g.colorAt z ≠ some cNew)
    (hrecL'_len : recL'.length = recL.length)
    (hrecL'_get : ∀ j < uCfg.m, ∀ k < 9,
      recL'.getD (9 * j + k) 0 =
        if j = id then (ufan3Record (some (f0.setColorAt z cNew))).getD k 0
        else recL.getD (9 * j + k) 0) :
    let f' := f0.setColorAt z cNew
    let U' := insert f' (U.erase f0)
    let idMap' := Function.update idMap id (some f')
    let ds' := Function.update (Function.update ds (keyPsi z cOld) none) (keyPsi z cNew) (some id)
    UFan3Inv uCfg G U' idMap' ds' freshId freeTop recL' freeL ownerL := by
  intro f' U' idMap' ds'
  have hid_lt_fresh : id < freshId := by
    by_contra hge; rw [hI.id_ge_fresh id (by omega)] at hslot; cases hslot
  have hfU : f0 ∈ U := hI.id_mem_U id f0 hslot
  have hf'_not_erase : f' ∉ U.erase f0 := by
    intro hmem
    have hne : f' ≠ f0 := Finset.ne_of_mem_erase hmem
    have hf'U : f' ∈ U := Finset.mem_of_mem_erase hmem
    exact hfree f' hf'U hne (UFan3.colorAt_setColorAt_self hz cNew)
  have hpres : DictPreservesNonPsi ds ds' := by
    intro k hk
    have h1 : k ≠ keyPsi z cNew := by intro h; rw [h, keyPsi_fst_mod] at hk; exact hk rfl
    have h2 : k ≠ keyPsi z cOld := by intro h; rw [h, keyPsi_fst_mod] at hk; exact hk rfl
    simp [ds', Function.update_of_ne h1, Function.update_of_ne h2]
  have hS' : IsStructurallySeparable3 G uCfg.μ U' :=
    hI.struct_sep.setColorAt hfU hc1 hc2 hfree
  refine ⟨hI.edges_eq, hI.ends_lt, hS', hI.fresh_le, hI.freeTop_le, ?_, ?_, ?_, ?_,
    hI.freeL_len, hI.free_nodup, ?_, hI.free_zero, hrecL'_len.trans hI.recL_len, ?_,
    hI.ownerL_len, ?_, ?_, ?_, ?_, ?_, hI.dictCap_ge, ?_, ?_⟩
  · intro j hj; rw [show idMap' j = idMap j from Function.update_of_ne (by omega) _ _]; exact hI.id_ge_fresh j hj
  · intro j g hjg
    by_cases hji : j = id
    · subst hji; simp only [idMap', Function.update_self, Option.some.injEq] at hjg; subst hjg
      exact Finset.mem_insert_self _ _
    · rw [show idMap' j = idMap j from Function.update_of_ne hji _ _] at hjg
      have hne : g ≠ f0 := fun h => hji (hI.id_inj j id f0 (h ▸ hjg) hslot)
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hI.id_mem_U j g hjg⟩)
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hge
    · exact ⟨id, hid_lt_fresh, by simp [idMap']⟩
    · have hne : g ≠ f0 := Finset.ne_of_mem_erase hge
      obtain ⟨j, hj_lt, hj_slot⟩ := hI.U_mem_id g (Finset.mem_of_mem_erase hge)
      have hji : j ≠ id := by rintro rfl; rw [hslot] at hj_slot; exact hne (Option.some.inj hj_slot).symm
      exact ⟨j, hj_lt, by rw [show idMap' j = idMap j from Function.update_of_ne hji _ _]; exact hj_slot⟩
  · intro j1 j2 g h1 h2
    by_cases hj1 : j1 = id <;> by_cases hj2 : j2 = id
    · omega
    · rcases hj1.symm with rfl; simp only [idMap', Function.update_self, Option.some.injEq] at h1; subst h1
      rw [show idMap' j2 = idMap j2 from Function.update_of_ne hj2 _ _] at h2
      have hne : f' ≠ f0 := fun h => hj2 (hI.id_inj j2 id f0 (h ▸ h2) hslot)
      exact absurd (Finset.mem_erase.mpr ⟨hne, hI.id_mem_U j2 f' h2⟩) hf'_not_erase
    · rcases hj2.symm with rfl; simp only [idMap', Function.update_self, Option.some.injEq] at h2; subst h2
      rw [show idMap' j1 = idMap j1 from Function.update_of_ne hj1 _ _] at h1
      have hne : f' ≠ f0 := fun h => hj1 (hI.id_inj j1 id f0 (h ▸ h1) hslot)
      exact absurd (Finset.mem_erase.mpr ⟨hne, hI.id_mem_U j1 f' h1⟩) hf'_not_erase
    · rw [show idMap' j1 = idMap j1 from Function.update_of_ne hj1 _ _] at h1
      rw [show idMap' j2 = idMap j2 from Function.update_of_ne hj2 _ _] at h2
      exact hI.id_inj j1 j2 g h1 h2
  · intro j
    rw [hI.free_mem_iff]
    by_cases hji : j = id
    · subst hji; simp [idMap', hslot]
    · simp [idMap', Function.update_of_ne hji]
  · intro j hj k hk
    rw [hrecL'_get j hj k hk]
    by_cases hji : j = id
    · rcases hji with rfl; simp [idMap', f']
    · simp only [hji, ↓reduceIte, idMap', Function.update_of_ne hji]
      exact hI.recL_eq j hj k hk
  · intro e he j
    rw [hI.ownerL_pos e he j]
    by_cases hji : j = id
    · subst hji
      simp only [hslot, Option.some.injEq, exists_eq_left', idMap', Function.update_self, f',
        UFan3.setColorAt_edges]
    · simp only [idMap', Function.update_of_ne hji]
  · intro e he
    rw [hI.ownerL_zero e he]
    constructor
    · intro h0 j g hjg
      by_cases hji : j = id
      · subst hji; simp only [idMap', Function.update_self, Option.some.injEq] at hjg; subst hjg
        simpa [f', UFan3.setColorAt_edges] using h0 j f0 hslot
      · rw [show idMap' j = idMap j from Function.update_of_ne hji _ _] at hjg
        exact h0 j g hjg
    · intro h0 j g hjg
      by_cases hji : j = id
      · subst hji; rw [hslot] at hjg; cases hjg
        simpa [f', UFan3.setColorAt_edges] using h0 j f' (by simp [idMap'])
      · exact h0 j g (by rw [show idMap' j = idMap j from Function.update_of_ne hji _ _]; exact hjg)
  · exact u3SetColorAt_psiDict hI.psiDict hslot hz hOld hne_c
      (fun j g hjg hji => hfree g (hI.id_mem_U j g hjg) (fun h => hji (hI.id_inj j id f0 (h ▸ hjg) hslot)))
      (fun x j1 j2 g1 g2 c h1 h2 hc1 hc2 =>
        hI.id_inj j1 j2 g1 h1
          ((hI.struct_sep.color_inj x g1 (hI.id_mem_U j1 g1 h1) g2 (hI.id_mem_U j2 g2 h2) c hc1 hc2) ▸ h2))
  · rw [← hpres (3, 0) (by decide)]; exact hI.dictOpen
  · rw [← hpres (3, 1) (by decide)]; exact hI.dictCap
  · intro κB hκ; rw [← hpres keyDictColors (by decide)] at hκ; exact hI.dictColorsFit κB hκ
  · exact hI.dictKeysFit.of_preservesNonPsi hpres

private theorem liveTagCardLe_overwrite {ds : DictState} {k : ℕ × ℕ} {v0 v tag M : ℕ}
    (h : LiveTagCardLe ds tag M) (hmem : ds k = some v0) :
    LiveTagCardLe (Function.update ds k (some v)) tag M := by
  obtain ⟨keys, hnd, hlen, hsub⟩ := h
  refine ⟨keys, hnd, hlen, fun k' htag hne => hsub k' htag ?_⟩
  by_cases hk : k' = k
  · subst hk; rw [hmem]; simp
  · rwa [Function.update_of_ne hk] at hne

private theorem liveTagCardLe_of_ufan3Inv {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds : DictState}
    {freshId freeTop : ℕ} {recL freeL ownerL : List ℕ}
    (hI : UFan3Inv uCfg G U idMap ds freshId freeTop recL freeL ownerL) :
    LiveTagCardLe ds 1 (uCfg.dictK / 8) := by
  refine liveTagCardLe_mono (by have := hI.dictCap_ge; omega)
    (liveTagCardLe_tag1_of_ufan3 hI.edges_eq hI.struct_sep fun x c hne => ?_)
  cases hds : ds (keyPsi x c) with
  | none => exact absurd hds hne
  | some id =>
    obtain ⟨f, hslot, hfc⟩ := (hI.psiDict x c).1 id hds
    exact ⟨f, hI.id_mem_U id f hslot, hfc⟩

/-! ### `u3SetColorAt`: in-place `c_f(z) ← cNew` in `O(1)` oracle time -/

/-- Update `c_f(z) ← cNew` for the live u-fan `f` at slot `id`, updating both the record slot
and the `ψ` dictionary in `O(1)` oracle time (`≤ 2` dictionary calls). -/
wram_def u3SetColorAt (fUpdateSlotColor fDictDel fDictIns : ℕ) (uH, id, z, cNew) {
  D := mem[uH + 8]
  cOld := fUpdateSlotColor(uH, id, z, cNew)
  if cOld == cNew {
    return 0
  }
  r := fDictDel(D, 4 * z + 1, cOld)
  r := fDictIns(D, 4 * z + 1, cNew, id)
  return 0
}

/-- Specification of `u3SetColorAt`. -/
def u3SetColorAtSpec (w : ℕ) :
    OSpec DictState (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × UFan3 ℕ ℕ) where
  pre := fun (uCfg, G, U, idMap, f0) args ds =>
    ⨆ (uH : ℕ) (id : ℕ) (z : ℕ) (cNew : ℕ),
    ⌜args = [uH, id, z, cNew] ∧
      idMap id = some f0 ∧ z ∈ f0.vertices ∧
      1 ≤ cNew ∧ cNew ≤ uCfg.μ ∧
      (∀ g ∈ U, g ≠ f0 → g.colorAt z ≠ some cNew)⌝ *
    ufan3DS w uH uCfg G U idMap ds
  post := fun (uCfg, G, U, idMap, f0) args ds res ds' =>
    ⨆ (uH : ℕ) (id : ℕ) (z : ℕ) (cNew : ℕ),
    ⌜args = [uH, id, z, cNew] ∧ res = 0 ∧ DictPreservesNonPsi ds ds'⌝ *
    ufan3DS w uH uCfg G
      (insert (f0.setColorAt z cNew) (U.erase f0))
      (Function.update idMap id (some (f0.setColorAt z cNew))) ds'

theorem u3SetColorAt_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f fUpdateSlotColor : ℕ}
    (hw : 9 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (u3SetColorAt fUpdateSlotColor dp.fDelete dp.fInsert))
    (isPriv : ℕ → Bool)
    (hUpd : OMeets (rdictOracle w dp isPriv) w p fUpdateSlotColor
      (((u3UpdateSlotColorSpec w).withCost fun _ _ => 105).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((u3SetColorAtSpec w).withCost fun _ _ => 240) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hDel := rdictDelete_omeets (w := w) hdp (p := p) isPriv
  have hIns := rdictInsert_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨uCfg, G, U, idMap, f0⟩ with hslot hz hc1 hc2 hfree
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hI := h; have hW := h_1
  have hid_lt_fresh : id < freshId := by
    by_contra hge; rw [hI.id_ge_fresh id (by omega)] at hslot; cases hslot
  have hid_lt : id < uCfg.m := lt_of_lt_of_le hid_lt_fresh hI.fresh_le
  have hfU : f0 ∈ U := hI.id_mem_U id f0 hslot
  have hvf : IsStructurallyValid3 G uCfg.μ f0 := hI.struct_sep.mem_valid f0 hfU
  have huv := hvf.center_ne_leaf₁
  have huw := hvf.center_ne_leaf₂
  have hvw := hvf.leaf₁_ne_leaf₂
  have hz_lt : z < uCfg.n := by
    simp only [UFan3.vertices, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hI.ends_lt f0.edge₁ hvf.edge₁_mem f0.center (hvf.ends_edge₁ ▸ Sym2.mem_mk_left _ _)
    · exact hI.ends_lt f0.edge₁ hvf.edge₁_mem f0.leaf₁ (hvf.ends_edge₁ ▸ Sym2.mem_mk_right _ _)
    · exact hI.ends_lt f0.edge₂ hvf.edge₂_mem f0.leaf₂ (hvf.ends_edge₂ ▸ Sym2.mem_mk_right _ _)
  have hrec_len : recL.length = 9 * uCfg.m := hI.recL_len
  have h9m_w : 9 * uCfg.m + 9 < 2 ^ w := hW.rec_lt
  have hkey_w : 4 * uCfg.n + 1 < 2 ^ w := hW.key_lt
  have hslot_rec : ∀ j < 9, recL.getD (9 * id + j) 0 = (ufan3Record (some f0)).getD j 0 := by
    intro j hj; have := hI.recL_eq id hid_lt j hj; rwa [hslot] at this
  sep_step; dsimp [UFan3Cfg.header] at hD; subst hD
  sep_step from (uCfg, freshId, freeTop, recL, f0) with hOld hrecL'_len hrecL'_get
  sep_step
  · -- `cOld == cNew`: `f0.setColorAt z cNew = f0`, no dictionary change!
    subst hcond
    have hf_eq : f0.setColorAt z cOld = f0 :=
      setColorAt_eq_self_of_colorAt hvf.center_ne_leaf₁ hvf.center_ne_leaf₂ hvf.leaf₁_ne_leaf₂ hOld
    have hU_eq : insert (f0.setColorAt z cOld) (U.erase f0) = U := by
      rw [hf_eq, Finset.insert_erase hfU]
    have hid_eq : Function.update idMap id (some (f0.setColorAt z cOld)) = idMap := by
      rw [hf_eq]; ext j; by_cases hji : j = id
      · subst hji; simp [hslot]
      · simp [Function.update_of_ne hji]
    have hI' : UFan3Inv uCfg G U idMap ds freshId freeTop recL' freeL ownerL :=
      ⟨hI.edges_eq, hI.ends_lt, hI.struct_sep, hI.fresh_le, hI.freeTop_le,
       hI.id_ge_fresh, hI.id_mem_U, hI.U_mem_id, hI.id_inj,
       hI.freeL_len, hI.free_nodup, hI.free_mem_iff, hI.free_zero,
       hrecL'_len.trans hI.recL_len,
       fun j hj k hk => by
         rw [hrecL'_get j hj k hk, hf_eq]
         by_cases hji : j = id
         · subst hji; simp [hslot]
         · simp only [hji, ↓reduceIte]; exact hI.recL_eq j hj k hk,
       hI.ownerL_len, hI.ownerL_pos, hI.ownerL_zero,
       hI.psiDict, hI.dictOpen, hI.dictCap, hI.dictCap_ge, hI.dictColorsFit, hI.dictKeysFit⟩
    rw [← hU_eq, ← hid_eq] at hI'
    rw [← ufan3IdSet_update_some (f1 := f0.setColorAt z cOld) hslot]
    sep_apply ufan3DS_intro hI' hW
    sep_run
  -- `cOld ≠ cNew`
  sep_step
  have hD_open : ds (3, 0) = some uCfg.dictH := hI.dictOpen
  have h1z : (4 * z + 1) % 4 < 3 := by omega
  sep_step from (uCfg.dictH, 4 * z + 1, cOld)
  let ds1 := Function.update ds (4 * z + 1, cOld) none
  let ds2 := Function.update ds1 (4 * z + 1, cNew) (some id)
  have hI' : UFan3Inv uCfg G (insert (f0.setColorAt z cNew) (U.erase f0))
      (Function.update idMap id (some (f0.setColorAt z cNew))) ds2 freshId freeTop recL' freeL ownerL :=
    ufan3Inv_setColorAt hI hslot hz hOld hcond hc1 hc2 hfree hrecL'_len hrecL'_get
  have hD_open1 : ds1 (3, 0) = some uCfg.dictH := by
    rw [show ds1 (3, 0) = ds (3, 0) from
      Function.update_of_ne (by intro h; have := congrArg Prod.fst h; dsimp at this; omega) _ _]
    exact hD_open
  have hD_cap1 : ds1 (3, 1) = some uCfg.dictK := by
    rw [show ds1 (3, 1) = ds (3, 1) from
      Function.update_of_ne (by intro h; have := congrArg Prod.fst h; dsimp at this; omega) _ _]
    exact hI.dictCap
  have hcol1 : ColorInRange ds1 cNew := by
    intro κB hκ
    rw [show ds1 keyDictColors = ds keyDictColors from
      Function.update_of_ne (by intro h; have := congrArg Prod.fst h; simp [keyDictColors] at this; omega) _ _] at hκ
    exact le_trans hc2 (hI.dictColorsFit κB hκ)
  have hkey1 : KeyInRange ds1 (4 * z + 1) :=
    (hI.dictKeysFit.update_of_tag_lt_three h1z none).keyInRange_psi hz_lt
  have hlive' : ∃ K, ds1 (3, 1) = some K ∧ LiveTagCardLe ds2 ((4 * z + 1) % 4) (K / 8) :=
    ⟨uCfg.dictK, hD_cap1, by
      rw [show (4 * z + 1) % 4 = 1 by omega]
      exact liveTagCardLe_of_ufan3Inv hI'⟩
  sep_step from (uCfg.dictH, 4 * z + 1, cNew, id)
  have hpres : DictPreservesNonPsi ds ds2 := by
    intro k hk
    have h1 : k ≠ (4 * z + 1, cNew) := by intro h; rw [h] at hk; dsimp at hk; omega
    have h2 : k ≠ (4 * z + 1, cOld) := by intro h; rw [h] at hk; dsimp at hk; omega
    simp [ds2, ds1, Function.update_of_ne h1, Function.update_of_ne h2]
  rw [← ufan3IdSet_update_some (f1 := f0.setColorAt z cNew) hslot]
  sep_apply ufan3DS_intro hI' hW
  sep_run

/-! ### `u3SwapColorsAt`: swap `a ↔ b` at vertex `z` across all of `𝒰` in `O(1)` oracle time -/

private theorem swapColorAt_eq_setColorAt {f : UFan3 ℕ ℕ} {z a b : ℕ}
    (huv : f.center ≠ f.leaf₁) (huw : f.center ≠ f.leaf₂) (hvw : f.leaf₁ ≠ f.leaf₂)
    (hfa : f.colorAt z = some a) :
    f.swapColorAt z a b = f.setColorAt z b := by
  cases f
  unfold UFan3.colorAt at hfa
  simp only [UFan3.swapColorAt, UFan3.setColorAt, UFan3.mk.injEq, true_and] at huv huw hvw ⊢
  split_ifs at hfa with h1 h2 h3
  · cases hfa; subst h1; simp [huv, huw, swapNat_left]
  · cases hfa; subst h2; simp [huv.symm, hvw, swapNat_left]
  · cases hfa; subst h3; simp [huw.symm, hvw.symm, swapNat_left]

private theorem swapColorAt_image_none {U : Finset (UFan3 ℕ ℕ)} {G : EdgeGraph ℕ ℕ} {μ z a b : ℕ}
    (hS : IsStructurallySeparable3 G μ U)
    (ha : ∀ f ∈ U, f.colorAt z ≠ some a) (hb : ∀ f ∈ U, f.colorAt z ≠ some b) :
    (U.image fun f => f.swapColorAt z a b) = U := by
  ext g
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨f, hfU, rfl⟩
    have hv := hS.mem_valid f hfU
    rwa [UFan3.swapColorAt_eq_self_of_colorAt_ne hv.center_ne_leaf₁ hv.center_ne_leaf₂ hv.leaf₁_ne_leaf₂
      (ha f hfU) (hb f hfU)]
  · intro hgU
    have hv := hS.mem_valid g hgU
    exact ⟨g, hgU, UFan3.swapColorAt_eq_self_of_colorAt_ne hv.center_ne_leaf₁ hv.center_ne_leaf₂ hv.leaf₁_ne_leaf₂
      (ha g hgU) (hb g hgU)⟩

private theorem swapColorAt_image_one {U : Finset (UFan3 ℕ ℕ)} {G : EdgeGraph ℕ ℕ} {μ z a b : ℕ}
    {f0 : UFan3 ℕ ℕ} (hS : IsStructurallySeparable3 G μ U) (hf0U : f0 ∈ U)
    (hfa : f0.colorAt z = some a) (hb : ∀ f ∈ U, f.colorAt z ≠ some b) :
    (U.image fun f => f.swapColorAt z a b) = insert (f0.setColorAt z b) (U.erase f0) := by
  have hv0 := hS.mem_valid f0 hf0U
  have hswap0 : f0.swapColorAt z a b = f0.setColorAt z b :=
    swapColorAt_eq_setColorAt hv0.center_ne_leaf₁ hv0.center_ne_leaf₂ hv0.leaf₁_ne_leaf₂ hfa
  ext g
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨f, hfU, rfl⟩
    by_cases hff : f = f0
    · subst hff; exact Or.inl hswap0
    · have hv := hS.mem_valid f hfU
      have hne_a : f.colorAt z ≠ some a := fun hc => hff (hS.color_inj z f hfU f0 hf0U a hc hfa)
      rw [UFan3.swapColorAt_eq_self_of_colorAt_ne hv.center_ne_leaf₁ hv.center_ne_leaf₂ hv.leaf₁_ne_leaf₂
        hne_a (hb f hfU)]
      exact Or.inr ⟨hff, hfU⟩
  · rintro (rfl | ⟨hne, hgU⟩)
    · exact ⟨f0, hf0U, hswap0⟩
    · have hv := hS.mem_valid g hgU
      have hne_a : g.colorAt z ≠ some a := fun hc => hne (hS.color_inj z g hgU f0 hf0U a hc hfa)
      exact ⟨g, hgU, UFan3.swapColorAt_eq_self_of_colorAt_ne hv.center_ne_leaf₁ hv.center_ne_leaf₂ hv.leaf₁_ne_leaf₂
        hne_a (hb g hgU)⟩

private theorem swapColorAt_idMap_none {idMap : ℕ → Option (UFan3 ℕ ℕ)} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {μ z a b : ℕ}
    (hS : IsStructurallySeparable3 G μ U) (hmem : ∀ id f, idMap id = some f → f ∈ U)
    (ha : ∀ f ∈ U, f.colorAt z ≠ some a) (hb : ∀ f ∈ U, f.colorAt z ≠ some b) :
    (fun id => (idMap id).map (·.swapColorAt z a b)) = idMap := by
  funext id
  cases h : idMap id with
  | none => rfl
  | some f =>
    have hfU := hmem id f h
    have hv := hS.mem_valid f hfU
    simp [UFan3.swapColorAt_eq_self_of_colorAt_ne hv.center_ne_leaf₁ hv.center_ne_leaf₂ hv.leaf₁_ne_leaf₂
      (ha f hfU) (hb f hfU)]

private theorem swapColorAt_idMap_one {idMap : ℕ → Option (UFan3 ℕ ℕ)} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {μ z a b id0 : ℕ} {f0 : UFan3 ℕ ℕ}
    (hS : IsStructurallySeparable3 G μ U) (hmem : ∀ id f, idMap id = some f → f ∈ U)
    (hinj : ∀ id1 id2 f, idMap id1 = some f → idMap id2 = some f → id1 = id2)
    (hslot : idMap id0 = some f0) (hfa : f0.colorAt z = some a)
    (hb : ∀ f ∈ U, f.colorAt z ≠ some b) :
    (fun id => (idMap id).map (·.swapColorAt z a b)) =
      Function.update idMap id0 (some (f0.setColorAt z b)) := by
  have hf0U := hmem id0 f0 hslot
  have hv0 := hS.mem_valid f0 hf0U
  have hswap0 : f0.swapColorAt z a b = f0.setColorAt z b :=
    swapColorAt_eq_setColorAt hv0.center_ne_leaf₁ hv0.center_ne_leaf₂ hv0.leaf₁_ne_leaf₂ hfa
  funext j
  by_cases hji : j = id0
  · subst hji; simp [hslot, hswap0]
  · rw [Function.update_of_ne hji]
    cases h : idMap j with
    | none => rfl
    | some f =>
      have hfU := hmem j f h
      have hv := hS.mem_valid f hfU
      have hne_a : f.colorAt z ≠ some a := fun hc =>
        hji (hinj j id0 f h ((hS.color_inj z f hfU f0 hf0U a hc hfa) ▸ hslot))
      simp [UFan3.swapColorAt_eq_self_of_colorAt_ne hv.center_ne_leaf₁ hv.center_ne_leaf₂ hv.leaf₁_ne_leaf₂
        hne_a (hb f hfU)]

/-- Full `UFan3Inv` rebuild for the 2-u-fan simultaneous swap case (`id1 ≠ id2`, `f1.colorAt z = a`,
`f2.colorAt z = b`, `a ≠ b`). -/
private theorem ufan3Inv_swapTwo {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds : DictState}
    {freshId freeTop id1 id2 z a b : ℕ} {recL recL2 freeL ownerL : List ℕ} {f1 f2 : UFan3 ℕ ℕ}
    (hI : UFan3Inv uCfg G U idMap ds freshId freeTop recL freeL ownerL)
    (hslot1 : idMap id1 = some f1) (hslot2 : idMap id2 = some f2)
    (hf1a : f1.colorAt z = some a) (hf2b : f2.colorAt z = some b)
    (hab : a ≠ b) (ha1 : 1 ≤ a) (ha2 : a ≤ uCfg.μ) (hb1 : 1 ≤ b) (hb2 : b ≤ uCfg.μ)
    (hrecL2_len : recL2.length = recL.length)
    (hrecL2_get : ∀ j < uCfg.m, ∀ k < 9,
      recL2.getD (9 * j + k) 0 =
        if j = id2 then (ufan3Record (some (f2.setColorAt z a))).getD k 0
        else if j = id1 then (ufan3Record (some (f1.setColorAt z b))).getD k 0
        else recL.getD (9 * j + k) 0) :
    let U' := U.image (·.swapColorAt z a b)
    let idMap' := fun id => (idMap id).map (·.swapColorAt z a b)
    let ds' := Function.update (Function.update ds (keyPsi z b) (some id1)) (keyPsi z a) (some id2)
    UFan3Inv uCfg G U' idMap' ds' freshId freeTop recL2 freeL ownerL := by
  intro U' idMap' ds'
  have hne_id : id1 ≠ id2 := by
    rintro rfl; rw [hslot1] at hslot2; cases hslot2; rw [hf1a] at hf2b; exact hab (Option.some.inj hf2b)
  have hf1U : f1 ∈ U := hI.id_mem_U id1 f1 hslot1
  have hf2U : f2 ∈ U := hI.id_mem_U id2 f2 hslot2
  have hv1 : IsStructurallyValid3 G uCfg.μ f1 := hI.struct_sep.mem_valid f1 hf1U
  have hv2 : IsStructurallyValid3 G uCfg.μ f2 := hI.struct_sep.mem_valid f2 hf2U
  have hsw1 : f1.swapColorAt z a b = f1.setColorAt z b :=
    swapColorAt_eq_setColorAt hv1.center_ne_leaf₁ hv1.center_ne_leaf₂ hv1.leaf₁_ne_leaf₂ hf1a
  have hsw2 : f2.swapColorAt z a b = f2.setColorAt z a := by
    rw [UFan3.swapColorAt_symm]
    exact swapColorAt_eq_setColorAt hv2.center_ne_leaf₁ hv2.center_ne_leaf₂ hv2.leaf₁_ne_leaf₂ hf2b
  have hpres : DictPreservesNonPsi ds ds' := by
    intro k hk
    have h1 : k ≠ keyPsi z a := by intro h; rw [h, keyPsi_fst_mod] at hk; exact hk rfl
    have h2 : k ≠ keyPsi z b := by intro h; rw [h, keyPsi_fst_mod] at hk; exact hk rfl
    simp [ds', Function.update_of_ne h1, Function.update_of_ne h2]
  have hS' : IsStructurallySeparable3 G uCfg.μ U' :=
    hI.struct_sep.swapColorAt z a b ha1 ha2 hb1 hb2
  have hsw_inj : Function.Injective (fun f : UFan3 ℕ ℕ => f.swapColorAt z a b) :=
    Function.LeftInverse.injective (g := fun f : UFan3 ℕ ℕ => f.swapColorAt z a b)
      (fun f => f.swapColorAt_invol z a b)
  refine ⟨hI.edges_eq, hI.ends_lt, hS', hI.fresh_le, hI.freeTop_le, ?_, ?_, ?_, ?_,
    hI.freeL_len, hI.free_nodup, ?_, hI.free_zero, hrecL2_len.trans hI.recL_len, ?_,
    hI.ownerL_len, ?_, ?_, ?_, ?_, ?_, hI.dictCap_ge, ?_, ?_⟩
  · intro j hj; simp [idMap', hI.id_ge_fresh j hj]
  · intro j g hjg
    simp only [idMap', Option.map_eq_some_iff] at hjg
    obtain ⟨f, hfj, rfl⟩ := hjg
    exact Finset.mem_image_of_mem _ (hI.id_mem_U j f hfj)
  · intro g hg
    obtain ⟨f, hfU, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨j, hj_lt, hfj⟩ := hI.U_mem_id f hfU
    exact ⟨j, hj_lt, by simp [idMap', hfj]⟩
  · intro j1 j2 g h1 h2
    simp only [idMap', Option.map_eq_some_iff] at h1 h2
    obtain ⟨g1, hg1, rfl⟩ := h1
    obtain ⟨g2, hg2, hEq⟩ := h2
    have hgeq : g2 = g1 := hsw_inj hEq
    exact hI.id_inj j1 j2 g1 hg1 (hgeq ▸ hg2)
  · intro j; rw [hI.free_mem_iff]; simp [idMap']
  · intro j hj k hk
    rw [hrecL2_get j hj k hk]
    by_cases hj2 : j = id2
    · subst hj2; simp [idMap', hslot2, hsw2]
    · by_cases hj1 : j = id1
      · subst hj1; simp [idMap', hslot1, hsw1, hj2]
      · simp only [hj2, hj1, ↓reduceIte]
        rw [hI.recL_eq j hj k hk]
        cases hm : idMap j with
        | none => simp [idMap', hm]
        | some f =>
          have hfU := hI.id_mem_U j f hm
          have hv := hI.struct_sep.mem_valid f hfU
          have hnea : f.colorAt z ≠ some a := fun hc =>
            hj1 (hI.id_inj j id1 f hm ((hI.struct_sep.color_inj z f hfU f1 hf1U a hc hf1a) ▸ hslot1))
          have hneb : f.colorAt z ≠ some b := fun hc =>
            hj2 (hI.id_inj j id2 f hm ((hI.struct_sep.color_inj z f hfU f2 hf2U b hc hf2b) ▸ hslot2))
          simp [idMap', hm, UFan3.swapColorAt_eq_self_of_colorAt_ne hv.center_ne_leaf₁ hv.center_ne_leaf₂
            hv.leaf₁_ne_leaf₂ hnea hneb]
  · intro e he j
    rw [hI.ownerL_pos e he j]
    constructor
    · rintro ⟨f, hfj, hef⟩
      exact ⟨f.swapColorAt z a b, by simp [idMap', hfj], by simpa [UFan3.swapColorAt_edges] using hef⟩
    · rintro ⟨g, hgj, heg⟩
      simp only [idMap', Option.map_eq_some_iff] at hgj
      obtain ⟨f, hfj, rfl⟩ := hgj
      exact ⟨f, hfj, by simpa [UFan3.swapColorAt_edges] using heg⟩
  · intro e he
    rw [hI.ownerL_zero e he]
    constructor
    · intro h0 j g hgj
      simp only [idMap', Option.map_eq_some_iff] at hgj
      obtain ⟨f, hfj, rfl⟩ := hgj
      simpa [UFan3.swapColorAt_edges] using h0 j f hfj
    · intro h0 j f hfj
      simpa [UFan3.swapColorAt_edges] using h0 j (f.swapColorAt z a b) (by simp [idMap', hfj])
  · intro x c
    have hka_ne_kb : keyPsi z a ≠ keyPsi z b := fun h => hab (congrArg Prod.snd h)
    constructor
    · intro j hj
      by_cases hka : keyPsi x c = keyPsi z a
      · have hx : x = z := by have := congrArg Prod.fst hka; simp only [keyPsi] at this; omega
        have hc : c = a := congrArg Prod.snd hka
        rcases hx.symm with rfl; rcases hc.symm with rfl
        simp only [ds', Function.update_self, Option.some.injEq] at hj; rcases hj.symm with rfl
        exact ⟨f2.swapColorAt z a b, by simp [idMap', hslot2],
          by rw [UFan3.colorAt_swapColorAt_self, hf2b, swapColor_some_eq_some_swapNat, swapNat_right]⟩
      · by_cases hkb : keyPsi x c = keyPsi z b
        · have hx : x = z := by have := congrArg Prod.fst hkb; simp only [keyPsi] at this; omega
          have hc : c = b := congrArg Prod.snd hkb
          rcases hx.symm with rfl; rcases hc.symm with rfl
          simp only [ds', Function.update_of_ne hka_ne_kb.symm, Function.update_self, Option.some.injEq] at hj
          rcases hj.symm with rfl
          exact ⟨f1.swapColorAt z a b, by simp [idMap', hslot1],
            by rw [UFan3.colorAt_swapColorAt_self, hf1a, swapColor_some_eq_some_swapNat, swapNat_left]⟩
        · have hds_j : ds (keyPsi x c) = some j := by
            simpa [ds', Function.update_of_ne hka, Function.update_of_ne hkb] using hj
          obtain ⟨f, hfj, hfc⟩ := (hI.psiDict x c).1 j hds_j
          refine ⟨f.swapColorAt z a b, by simp [idMap', hfj], ?_⟩
          by_cases hxz : x = z
          · subst hxz
            have hca : c ≠ a := fun h => hka (by rw [h])
            have hcb : c ≠ b := fun h => hkb (by rw [h])
            rw [UFan3.colorAt_swapColorAt_self, hfc, swapColor_some_eq_some_swapNat, swapNat_of_ne hca hcb]
          · rw [UFan3.colorAt_swapColorAt_of_ne f hxz a b]; exact hfc
    · intro hnone j g hgj hgc
      have hka : keyPsi x c ≠ keyPsi z a := by intro h; simp [ds', h] at hnone
      have hkb : keyPsi x c ≠ keyPsi z b := by intro h; simp [ds', h, hka_ne_kb.symm] at hnone
      have hds_none : ds (keyPsi x c) = none := by
        simpa [ds', Function.update_of_ne hka, Function.update_of_ne hkb] using hnone
      simp only [idMap', Option.map_eq_some_iff] at hgj
      obtain ⟨f, hfj, rfl⟩ := hgj
      by_cases hxz : x = z
      · subst hxz
        have hca : c ≠ a := fun h => hka (by rw [h])
        have hcb : c ≠ b := fun h => hkb (by rw [h])
        rw [UFan3.colorAt_swapColorAt_self] at hgc
        cases hfcz : f.colorAt x with
        | none => rw [hfcz] at hgc; simp [swapColor] at hgc
        | some c0 =>
          rw [hfcz, swapColor_some_eq_some_swapNat, Option.some.injEq] at hgc
          have hc0_eq : c0 = c := by
            have := congrArg (swapNat a b) hgc
            rw [swapNat_invol, swapNat_of_ne hca hcb] at this
            exact this
          subst hc0_eq
          exact (hI.psiDict x c0).2 hds_none j f hfj hfcz
      · rw [UFan3.colorAt_swapColorAt_of_ne f hxz a b] at hgc
        exact (hI.psiDict x c).2 hds_none j f hfj hgc
  · rw [← hpres (3, 0) (by decide)]; exact hI.dictOpen
  · rw [← hpres (3, 1) (by decide)]; exact hI.dictCap
  · intro κB hκ; rw [← hpres keyDictColors (by decide)] at hκ; exact hI.dictColorsFit κB hκ
  · exact hI.dictKeysFit.of_preservesNonPsi hpres

/-- Swap colors `a ↔ b` at vertex `z` across all u-fans in `𝒰`, handling `0`, `1`, or `2`
distinct u-fans at `z` in `O(1)` oracle time (`≤ 4` dictionary calls). -/
wram_def u3SwapColorsAt (fLookup fUpdateSlotColor fDictDel fDictIns : ℕ) (uH, z, a, b) {
  if a == b { return 0 }
  D := mem[uH + 8]
  r1 := fLookup(D, 4 * z + 1, a)
  r2 := fLookup(D, 4 * z + 1, b)
  if r1 == 0 {
    if r2 == 0 {
      return 0
    } else {
      id2 := r2 - 1
      old := fUpdateSlotColor(uH, id2, z, a)
      r := fDictDel(D, 4 * z + 1, b)
      r := fDictIns(D, 4 * z + 1, a, id2)
      return 0
    }
  } else {
    id1 := r1 - 1
    if r2 == 0 {
      old := fUpdateSlotColor(uH, id1, z, b)
      r := fDictDel(D, 4 * z + 1, a)
      r := fDictIns(D, 4 * z + 1, b, id1)
      return 0
    } else {
      id2 := r2 - 1
      old := fUpdateSlotColor(uH, id1, z, b)
      old := fUpdateSlotColor(uH, id2, z, a)
      r := fDictIns(D, 4 * z + 1, b, id1)
      r := fDictIns(D, 4 * z + 1, a, id2)
      return 0
    }
  }
}

/-- Specification of `u3SwapColorsAt`: maps `U` to `U.image (·.swapColorAt z a b)` and `idMap` to
`fun id => (idMap id).map (·.swapColorAt z a b)`, preserving `DictPreservesNonPsi`. -/
def u3SwapColorsAtSpec (w : ℕ) :
    OSpec DictState (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ))) where
  pre := fun (uCfg, G, U, idMap) args ds =>
    ⨆ (uH : ℕ) (z : ℕ) (a : ℕ) (b : ℕ),
    ⌜args = [uH, z, a, b] ∧
      z < uCfg.n ∧ 1 ≤ a ∧ a ≤ uCfg.μ ∧ 1 ≤ b ∧ b ≤ uCfg.μ⌝ *
    ufan3DS w uH uCfg G U idMap ds
  post := fun (uCfg, G, U, idMap) args ds res ds' =>
    ⨆ (uH : ℕ) (z : ℕ) (a : ℕ) (b : ℕ),
    ⌜args = [uH, z, a, b] ∧ res = 0 ∧ DictPreservesNonPsi ds ds'⌝ *
    ufan3DS w uH uCfg G
      (U.image fun f => f.swapColorAt z a b)
      (fun id => (idMap id).map fun f => f.swapColorAt z a b) ds'

theorem u3SwapColorsAt_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f fUpdateSlotColor : ℕ}
    (hw : 9 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (u3SwapColorsAt dp.fLookup fUpdateSlotColor dp.fDelete dp.fInsert))
    (isPriv : ℕ → Bool)
    (hUpd : OMeets (rdictOracle w dp isPriv) w p fUpdateSlotColor
      (((u3UpdateSlotColorSpec w).withCost fun _ _ => 105).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((u3SwapColorsAtSpec w).withCost fun _ _ => 480) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hLook := rdictLookup_omeets (w := w) hdp (p := p) isPriv
  have hDel := rdictDelete_omeets (w := w) hdp (p := p) isPriv
  have hIns := rdictInsert_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨uCfg, G, U, idMap⟩ with hz ha1 ha2 hb1 hb2
  sep_words
  sep_step
  · -- `a == b`: `swapColorAt z a a = id`
    subst hcond
    have hsw_id : (fun f : UFan3 ℕ ℕ => f.swapColorAt z a a) = id := by
      funext f; cases f; simp [UFan3.swapColorAt, swapNat_self]
    have hU_id : (U.image fun f => f.swapColorAt z a a) = U := by rw [hsw_id]; simp
    have hid_id : (fun id => (idMap id).map fun f => f.swapColorAt z a a) = idMap := by
      funext j; simp [hsw_id]
    sep_run
  sep_step
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hI := h; have hW := h_1
  have hidSet_eq : ufan3IdSet uCfg.m (fun id => (idMap id).map fun f => f.swapColorAt z a b) =
      ufan3IdSet uCfg.m idMap := by
    ext j; simp [ufan3IdSet]
  have hrec_len : recL.length = 9 * uCfg.m := hI.recL_len
  have h9m_w : 9 * uCfg.m + 9 < 2 ^ w := hW.rec_lt
  have hkey_w : 4 * uCfg.n + 1 < 2 ^ w := hW.key_lt
  have hD_open : ds (3, 0) = some uCfg.dictH := hI.dictOpen
  have h1z : (4 * z + 1) % 4 < 3 := by omega
  have hval_lt : ∀ c v, ds (4 * z + 1, c) = some v → v + 1 < 2 ^ w := by
    intro c v hv
    obtain ⟨g, hslot, _⟩ := (hI.psiDict z c).1 v hv
    have hv_lt : v < freshId := by
      by_contra hge; rw [hI.id_ge_fresh v (by omega)] at hslot; cases hslot
    have := hI.fresh_le; omega
  have hval_lt_a : ∀ v, ds (4 * z + 1, a) = some v → v + 1 < 2 ^ w := hval_lt a
  have hval_lt_b : ∀ v, ds (4 * z + 1, b) = some v → v + 1 < 2 ^ w := hval_lt b
  sep_step; dsimp [UFan3Cfg.header] at hD; subst hD
  sep_step from (uCfg.dictH, 4 * z + 1, a) with hr1_0 hr1_pos
  sep_step from (uCfg.dictH, 4 * z + 1, b) with hr2_0 hr2_pos
  sep_step
  · -- `r1 == 0`: no u-fan assigns `a` to `z`
    have hds_a : ds (keyPsi z a) = none := hr1_0.mp hcond_1
    have hno_a : ∀ g ∈ U, g.colorAt z ≠ some a := by
      intro g hgU
      obtain ⟨j, _, hj⟩ := hI.U_mem_id g hgU
      exact (hI.psiDict z a).2 hds_a j g hj
    sep_step
    · -- `r2 == 0`: neither `a` nor `b` assigned at `z`
      have hds_b : ds (keyPsi z b) = none := hr2_0.mp hcond_2
      have hno_b : ∀ g ∈ U, g.colorAt z ≠ some b := by
        intro g hgU
        obtain ⟨j, _, hj⟩ := hI.U_mem_id g hgU
        exact (hI.psiDict z b).2 hds_b j g hj
      have hU_eq := swapColorAt_image_none hI.struct_sep hno_a hno_b
      have hid_eq := swapColorAt_idMap_none hI.struct_sep hI.id_mem_U hno_a hno_b
      rw [← hU_eq, ← hid_eq] at hI
      rw [← hidSet_eq]
      sep_apply ufan3DS_intro hI hW
      sep_run
    · -- `r2 > 0`: unique u-fan `f2` at `id2 = r2 - 1` has `f2.colorAt z = some b`
      have hds_b : ds (keyPsi z b) = some (r2 - 1) := (hr2_pos (r2 - 1)).mp (by omega)
      obtain ⟨f2, hslot2, hf2b⟩ := (hI.psiDict z b).1 (r2 - 1) hds_b
      have hid2_lt_fresh : r2 - 1 < freshId := by
        by_contra hge; rw [hI.id_ge_fresh (r2 - 1) (by omega)] at hslot2; cases hslot2
      have hid2_lt : r2 - 1 < uCfg.m := lt_of_lt_of_le hid2_lt_fresh hI.fresh_le
      have hf2U : f2 ∈ U := hI.id_mem_U (r2 - 1) f2 hslot2
      have hv2 : IsStructurallyValid3 G uCfg.μ f2 := hI.struct_sep.mem_valid f2 hf2U
      have huv2 := hv2.center_ne_leaf₁
      have huw2 := hv2.center_ne_leaf₂
      have hvw2 := hv2.leaf₁_ne_leaf₂
      have hz2 : z ∈ f2.vertices := by
        by_contra hnot; rw [UFan3.colorAt_eq_none_of_not_mem hnot] at hf2b; cases hf2b
      have hslot2_rec : ∀ j < 9, recL.getD (9 * (r2 - 1) + j) 0 = (ufan3Record (some f2)).getD j 0 := by
        intro j hj; have := hI.recL_eq (r2 - 1) hid2_lt j hj; rwa [hslot2] at this
      sep_step
      sep_step from (uCfg, freshId, freeTop, recL, f2) with hOld2 hrecL'_len hrecL'_get
      sep_step from (uCfg.dictH, 4 * z + 1, b)
      let ds1 := Function.update ds (4 * z + 1, b) none
      let ds2 := Function.update ds1 (4 * z + 1, a) (some (r2 - 1))
      have hI' : UFan3Inv uCfg G (insert (f2.setColorAt z a) (U.erase f2))
          (Function.update idMap (r2 - 1) (some (f2.setColorAt z a))) ds2 freshId freeTop recL' freeL ownerL :=
        ufan3Inv_setColorAt hI hslot2 hz2 hf2b (Ne.symm hcond) ha1 ha2
          (fun g hgU _ => hno_a g hgU) hrecL'_len hrecL'_get
      have hD_open1 : ds1 (3, 0) = some uCfg.dictH := by
        rw [show ds1 (3, 0) = ds (3, 0) from
          Function.update_of_ne (by intro h; have := congrArg Prod.fst h; dsimp at this; omega) _ _]
        exact hD_open
      have hD_cap1 : ds1 (3, 1) = some uCfg.dictK := by
        rw [show ds1 (3, 1) = ds (3, 1) from
          Function.update_of_ne (by intro h; have := congrArg Prod.fst h; dsimp at this; omega) _ _]
        exact hI.dictCap
      have hcol1 : ColorInRange ds1 a := by
        intro κB hκ
        rw [show ds1 keyDictColors = ds keyDictColors from
          Function.update_of_ne (by intro h; have := congrArg Prod.fst h; simp [keyDictColors] at this; omega) _ _] at hκ
        exact le_trans ha2 (hI.dictColorsFit κB hκ)
      have hkey1 : KeyInRange ds1 (4 * z + 1) :=
        (hI.dictKeysFit.update_of_tag_lt_three h1z none).keyInRange_psi hz
      have hlive' : ∃ K, ds1 (3, 1) = some K ∧ LiveTagCardLe ds2 ((4 * z + 1) % 4) (K / 8) :=
        ⟨uCfg.dictK, hD_cap1, by
          rw [show (4 * z + 1) % 4 = 1 by omega]
          exact liveTagCardLe_of_ufan3Inv hI'⟩
      sep_step from (uCfg.dictH, 4 * z + 1, a, r2 - 1)
      have hpres : DictPreservesNonPsi ds ds2 := by
        intro k hk
        have h1 : k ≠ (4 * z + 1, a) := by intro h; rw [h] at hk; dsimp at hk; omega
        have h2 : k ≠ (4 * z + 1, b) := by intro h; rw [h] at hk; dsimp at hk; omega
        simp [ds2, ds1, Function.update_of_ne h1, Function.update_of_ne h2]
      have hU_eq : (U.image fun f => f.swapColorAt z a b) = insert (f2.setColorAt z a) (U.erase f2) := by
        have hsym : (fun f : UFan3 ℕ ℕ => f.swapColorAt z a b) = (fun f => f.swapColorAt z b a) := by
          funext f; exact f.swapColorAt_symm z a b
        rw [hsym]
        exact swapColorAt_image_one hI.struct_sep hf2U hf2b hno_a
      have hid_eq : (fun id => (idMap id).map fun f => f.swapColorAt z a b) =
          Function.update idMap (r2 - 1) (some (f2.setColorAt z a)) := by
        have hsym : (fun f : UFan3 ℕ ℕ => f.swapColorAt z a b) = (fun f => f.swapColorAt z b a) := by
          funext f; exact f.swapColorAt_symm z a b
        simp_rw [hsym]
        exact swapColorAt_idMap_one hI.struct_sep hI.id_mem_U hI.id_inj hslot2 hf2b hno_a
      rw [← hU_eq, ← hid_eq] at hI'
      rw [← hidSet_eq]
      sep_apply ufan3DS_intro hI' hW
      sep_run
  · -- `r1 > 0`: unique u-fan `f1` at `id1 = r1 - 1` has `f1.colorAt z = some a`
    have hds_a : ds (keyPsi z a) = some (r1 - 1) := (hr1_pos (r1 - 1)).mp (by omega)
    obtain ⟨f1, hslot1, hf1a⟩ := (hI.psiDict z a).1 (r1 - 1) hds_a
    have hid1_lt_fresh : r1 - 1 < freshId := by
      by_contra hge; rw [hI.id_ge_fresh (r1 - 1) (by omega)] at hslot1; cases hslot1
    have hid1_lt : r1 - 1 < uCfg.m := lt_of_lt_of_le hid1_lt_fresh hI.fresh_le
    have hf1U : f1 ∈ U := hI.id_mem_U (r1 - 1) f1 hslot1
    have hv1 : IsStructurallyValid3 G uCfg.μ f1 := hI.struct_sep.mem_valid f1 hf1U
    have huv1 := hv1.center_ne_leaf₁
    have huw1 := hv1.center_ne_leaf₂
    have hvw1 := hv1.leaf₁_ne_leaf₂
    have hz1 : z ∈ f1.vertices := by
      by_contra hnot; rw [UFan3.colorAt_eq_none_of_not_mem hnot] at hf1a; cases hf1a
    have hslot1_rec : ∀ j < 9, recL.getD (9 * (r1 - 1) + j) 0 = (ufan3Record (some f1)).getD j 0 := by
      intro j hj; have := hI.recL_eq (r1 - 1) hid1_lt j hj; rwa [hslot1] at this
    sep_step
    sep_step
    · -- `r2 == 0`: only `f1` at `z`
      have hds_b : ds (keyPsi z b) = none := hr2_0.mp hcond_2
      have hno_b : ∀ g ∈ U, g.colorAt z ≠ some b := by
        intro g hgU
        obtain ⟨j, _, hj⟩ := hI.U_mem_id g hgU
        exact (hI.psiDict z b).2 hds_b j g hj
      sep_step from (uCfg, freshId, freeTop, recL, f1) with hOld1 hrecL'_len hrecL'_get
      sep_step from (uCfg.dictH, 4 * z + 1, a)
      let ds1 := Function.update ds (4 * z + 1, a) none
      let ds2 := Function.update ds1 (4 * z + 1, b) (some (r1 - 1))
      have hI' : UFan3Inv uCfg G (insert (f1.setColorAt z b) (U.erase f1))
          (Function.update idMap (r1 - 1) (some (f1.setColorAt z b))) ds2 freshId freeTop recL' freeL ownerL :=
        ufan3Inv_setColorAt hI hslot1 hz1 hf1a hcond hb1 hb2
          (fun g hgU _ => hno_b g hgU) hrecL'_len hrecL'_get
      have hD_open1 : ds1 (3, 0) = some uCfg.dictH := by
        rw [show ds1 (3, 0) = ds (3, 0) from
          Function.update_of_ne (by intro h; have := congrArg Prod.fst h; dsimp at this; omega) _ _]
        exact hD_open
      have hD_cap1 : ds1 (3, 1) = some uCfg.dictK := by
        rw [show ds1 (3, 1) = ds (3, 1) from
          Function.update_of_ne (by intro h; have := congrArg Prod.fst h; dsimp at this; omega) _ _]
        exact hI.dictCap
      have hcol1 : ColorInRange ds1 b := by
        intro κB hκ
        rw [show ds1 keyDictColors = ds keyDictColors from
          Function.update_of_ne (by intro h; have := congrArg Prod.fst h; simp [keyDictColors] at this; omega) _ _] at hκ
        exact le_trans hb2 (hI.dictColorsFit κB hκ)
      have hkey1 : KeyInRange ds1 (4 * z + 1) :=
        (hI.dictKeysFit.update_of_tag_lt_three h1z none).keyInRange_psi hz
      have hlive' : ∃ K, ds1 (3, 1) = some K ∧ LiveTagCardLe ds2 ((4 * z + 1) % 4) (K / 8) :=
        ⟨uCfg.dictK, hD_cap1, by
          rw [show (4 * z + 1) % 4 = 1 by omega]
          exact liveTagCardLe_of_ufan3Inv hI'⟩
      sep_step from (uCfg.dictH, 4 * z + 1, b, r1 - 1)
      have hpres : DictPreservesNonPsi ds ds2 := by
        intro k hk
        have h1 : k ≠ (4 * z + 1, b) := by intro h; rw [h] at hk; dsimp at hk; omega
        have h2 : k ≠ (4 * z + 1, a) := by intro h; rw [h] at hk; dsimp at hk; omega
        simp [ds2, ds1, Function.update_of_ne h1, Function.update_of_ne h2]
      have hU_eq := swapColorAt_image_one hI.struct_sep hf1U hf1a hno_b
      have hid_eq := swapColorAt_idMap_one hI.struct_sep hI.id_mem_U hI.id_inj hslot1 hf1a hno_b
      rw [← hU_eq, ← hid_eq] at hI'
      rw [← hidSet_eq]
      sep_apply ufan3DS_intro hI' hW
      sep_run
    · -- `r2 > 0`: two distinct u-fans `f1, f2` at `id1 = r1 - 1`, `id2 = r2 - 1` swap simultaneously!
      have hds_b : ds (keyPsi z b) = some (r2 - 1) := (hr2_pos (r2 - 1)).mp (by omega)
      obtain ⟨f2, hslot2, hf2b⟩ := (hI.psiDict z b).1 (r2 - 1) hds_b
      have hne_id : r1 - 1 ≠ r2 - 1 := by
        intro heq; rw [heq, hslot2] at hslot1; cases hslot1; rw [hf1a] at hf2b
        exact hcond (Option.some.inj hf2b)
      have hid2_lt_fresh : r2 - 1 < freshId := by
        by_contra hge; rw [hI.id_ge_fresh (r2 - 1) (by omega)] at hslot2; cases hslot2
      have hid2_lt : r2 - 1 < uCfg.m := lt_of_lt_of_le hid2_lt_fresh hI.fresh_le
      have hf2U : f2 ∈ U := hI.id_mem_U (r2 - 1) f2 hslot2
      have hv2 : IsStructurallyValid3 G uCfg.μ f2 := hI.struct_sep.mem_valid f2 hf2U
      have huv2 := hv2.center_ne_leaf₁
      have huw2 := hv2.center_ne_leaf₂
      have hvw2 := hv2.leaf₁_ne_leaf₂
      have hz2 : z ∈ f2.vertices := by
        by_contra hnot; rw [UFan3.colorAt_eq_none_of_not_mem hnot] at hf2b; cases hf2b
      sep_step
      sep_step from (uCfg, freshId, freeTop, recL, f1) with hOld1 hrecL1_len hrecL1_get
      have hslot2_rec1 : ∀ j < 9, recL'.getD (9 * (r2 - 1) + j) 0 = (ufan3Record (some f2)).getD j 0 := by
        intro j hj
        rw [hrecL1_get (r2 - 1) hid2_lt j hj]
        simp only [hne_id.symm, ↓reduceIte]
        have := hI.recL_eq (r2 - 1) hid2_lt j hj; rwa [hslot2] at this
      sep_step from (uCfg, freshId, freeTop, recL', f2) with hOld2 hrecL2_len hrecL2_get
      have hrecL2_comb : ∀ j < uCfg.m, ∀ k < 9,
          recL'_1.getD (9 * j + k) 0 =
            if j = r2 - 1 then (ufan3Record (some (f2.setColorAt z a))).getD k 0
            else if j = r1 - 1 then (ufan3Record (some (f1.setColorAt z b))).getD k 0
            else recL.getD (9 * j + k) 0 := by
        intro j hj k hk
        rw [hrecL2_get j hj k hk]
        by_cases hj2 : j = r2 - 1
        · simp [hj2]
        · simp only [hj2, ↓reduceIte, hrecL1_get j hj k hk]
      let ds1 := Function.update ds (4 * z + 1, b) (some (r1 - 1))
      let ds2 := Function.update ds1 (4 * z + 1, a) (some (r2 - 1))
      have hcol_b : ColorInRange ds b := fun κB hκ => le_trans hb2 (hI.dictColorsFit κB hκ)
      have hkey_b : KeyInRange ds (4 * z + 1) := hI.dictKeysFit.keyInRange_psi hz
      have hlive1 : ∃ K, ds (3, 1) = some K ∧ LiveTagCardLe ds1 ((4 * z + 1) % 4) (K / 8) :=
        ⟨uCfg.dictK, hI.dictCap, by
          rw [show (4 * z + 1) % 4 = 1 by omega]
          exact liveTagCardLe_overwrite (liveTagCardLe_of_ufan3Inv hI) hds_b⟩
      sep_step from (uCfg.dictH, 4 * z + 1, b, r1 - 1)
      have hD_open1 : ds1 (3, 0) = some uCfg.dictH := by
        rw [show ds1 (3, 0) = ds (3, 0) from
          Function.update_of_ne (by intro h; have := congrArg Prod.fst h; dsimp at this; omega) _ _]
        exact hD_open
      have hD_cap1 : ds1 (3, 1) = some uCfg.dictK := by
        rw [show ds1 (3, 1) = ds (3, 1) from
          Function.update_of_ne (by intro h; have := congrArg Prod.fst h; dsimp at this; omega) _ _]
        exact hI.dictCap
      have hcol_a1 : ColorInRange ds1 a := by
        intro κB hκ
        rw [show ds1 keyDictColors = ds keyDictColors from
          Function.update_of_ne (by intro h; have := congrArg Prod.fst h; simp [keyDictColors] at this; omega) _ _] at hκ
        exact le_trans ha2 (hI.dictColorsFit κB hκ)
      have hkey_a1 : KeyInRange ds1 (4 * z + 1) :=
        (hI.dictKeysFit.update_of_tag_lt_three h1z (some (r1 - 1))).keyInRange_psi hz
      have hI' : UFan3Inv uCfg G (U.image (·.swapColorAt z a b))
          (fun id => (idMap id).map (·.swapColorAt z a b)) ds2 freshId freeTop recL'_1 freeL ownerL :=
        ufan3Inv_swapTwo hI hslot1 hslot2 hf1a hf2b hcond ha1 ha2 hb1 hb2
          (hrecL2_len.trans hrecL1_len) hrecL2_comb
      have hlive2 : ∃ K, ds1 (3, 1) = some K ∧ LiveTagCardLe ds2 ((4 * z + 1) % 4) (K / 8) :=
        ⟨uCfg.dictK, hD_cap1, by
          rw [show (4 * z + 1) % 4 = 1 by omega]
          exact liveTagCardLe_of_ufan3Inv hI'⟩
      sep_step from (uCfg.dictH, 4 * z + 1, a, r2 - 1)
      have hpres : DictPreservesNonPsi ds ds2 := by
        intro k hk
        have h1 : k ≠ (4 * z + 1, a) := by intro h; rw [h] at hk; dsimp at hk; omega
        have h2 : k ≠ (4 * z + 1, b) := by intro h; rw [h] at hk; dsimp at hk; omega
        simp [ds2, ds1, Function.update_of_ne h1, Function.update_of_ne h2]
      rw [← hidSet_eq]
      sep_apply ufan3DS_intro hI' hW
      sep_run

end VizingDet.Sec8
