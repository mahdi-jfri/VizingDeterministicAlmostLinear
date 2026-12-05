module

public import VizingDet.ColorSmall.Model
public import VizingDet.Prog.ColorSmall.Phi3DS
public import VizingDet.Sec8.SubAltPathFlip
public import VizingDet.Sec8.UFan3Delete
public import Vizing.Sec8Prog.ModelBridge
import Mathlib.Tactic.Ring

/-!
# Single merge-blocking activation step on `SubColoringDS * UFan3DS * phi3DS` (Item 3a)

Adapts the single-step procedures of `Vizing/Sec8Prog/ActivateProg.lean` to the Section 8
structures (`SubColoringDS`, `UFan3DS`) and `phi3DS`:

* `activate3DeleteDamaged (fFind fPhiLookup fReadRec fPhiRem fDel) (uH, phiH, inPhi, recBuf, y, cDmg)`:
  queries `u3FindUFan(uH, y, cDmg)`; if present at `idD`, removes it from `phi3DS` when
  `inPhi[y] == idD + 1`, and deletes it from `UFan3DS` via `u3DeleteById` (`OMeets`, cost `950`).
* `activate3RemoveZ (fPhiLookup fReadRec fPhiRem) (uH, phiH, inPhi, recBuf, z)`:
  queries `phi3LookupVert(inPhi, z)`; if present, removes that u-fan from `phi3DS` only, leaving
  `UFan3DS` untouched (`MeetsPriv`, cost `400`).
* `activate3Step (fReadRec fPhiRem fDel fAltWalk fAltFlip fColSet fDelDmg fRemZ)
  (cH, uH, phiH, inPhi, recBuf, outBuf, id)`:
  executes one iteration of `Vizing.EdgeGraph.activateUFansStepK` on a live primed u-fan `f ∈ Φ`
  at slot `id`, matching the model step verbatim in `≤ 500 * (G.activateUFansStepK cCfg.μ st f).2.2`
  oracle steps (`OMeets`).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 Vizing.EdgeGraph Vizing.Sec8Prog VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Helper lemmas bridging `ofVizingUFans` / `UFan3.ofUFan` to `activateUFansStepK` -/

private theorem erase_ofUFan_image_filter_colorAt {G : EdgeGraph ℕ ℕ} {μ y c : ℕ}
    {U : Finset (Vizing.UFan ℕ ℕ)} (hS : IsStructurallySeparable3 G μ (ofVizingUFans U))
    {gf : Vizing.UFan ℕ ℕ} (hgU : gf ∈ U) (hgc : gf.colorAt y = some c) :
    (ofVizingUFans U).erase (UFan3.ofUFan gf) =
      ofVizingUFans (U.filter (fun g' => g'.colorAt y ≠ some c)) := by
  ext f
  simp only [ofVizingUFans, Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨hne, g', hg'U, rfl⟩
    refine ⟨g', ⟨hg'U, fun h => hne ?_⟩, rfl⟩
    exact hS.color_inj y (UFan3.ofUFan g') (Finset.mem_image_of_mem _ hg'U)
      (UFan3.ofUFan gf) (Finset.mem_image_of_mem _ hgU) c
      (by simpa [UFan3.colorAt_ofUFan] using h)
      (by simpa [UFan3.colorAt_ofUFan] using hgc)
  · rintro ⟨g', ⟨hg'U, hnc⟩, rfl⟩
    refine ⟨fun h => hnc (UFan3.ofUFan_injective h ▸ hgc), g', hg'U, rfl⟩

private theorem erase_fan_filter_colorAt3 {G : EdgeGraph ℕ ℕ} {μ y c : ℕ}
    {U Φ : Finset (Vizing.UFan ℕ ℕ)} (hS : IsStructurallySeparable3 G μ (ofVizingUFans U))
    (hΦU : Φ ⊆ U) {gf : Vizing.UFan ℕ ℕ} (hgU : gf ∈ U) (hgc : gf.colorAt y = some c) :
    Φ.erase gf = Φ.filter (fun g' => g'.colorAt y ≠ some c) := by
  ext g'
  simp only [Finset.mem_erase, Finset.mem_filter]
  constructor
  · rintro ⟨hne, hg'Φ⟩
    refine ⟨hg'Φ, fun h => hne ?_⟩
    exact UFan3.ofUFan_injective (hS.color_inj y
      (UFan3.ofUFan g') (Finset.mem_image_of_mem _ (hΦU hg'Φ))
      (UFan3.ofUFan gf) (Finset.mem_image_of_mem _ hgU) c
      (by simpa [UFan3.colorAt_ofUFan] using h)
      (by simpa [UFan3.colorAt_ofUFan] using hgc))
  · rintro ⟨hg'Φ, hnc⟩
    exact ⟨fun h => hnc (h ▸ hgc), hg'Φ⟩

private theorem filter_colorAt3_eq_self_of_not_mem {G : EdgeGraph ℕ ℕ} {μ y c : ℕ}
    {U Φ : Finset (Vizing.UFan ℕ ℕ)} (hS : IsStructurallySeparable3 G μ (ofVizingUFans U))
    (hΦU : Φ ⊆ U) {gf : Vizing.UFan ℕ ℕ} (hgU : gf ∈ U) (hgc : gf.colorAt y = some c)
    (hgnot : gf ∉ Φ) :
    Φ.filter (fun g' => g'.colorAt y ≠ some c) = Φ := by
  refine Finset.filter_true_of_mem fun g' hg'Φ h => ?_
  have heq : g' = gf := UFan3.ofUFan_injective (hS.color_inj y
    (UFan3.ofUFan g') (Finset.mem_image_of_mem _ (hΦU hg'Φ))
    (UFan3.ofUFan gf) (Finset.mem_image_of_mem _ hgU) c
    (by simpa [UFan3.colorAt_ofUFan] using h)
    (by simpa [UFan3.colorAt_ofUFan] using hgc))
  exact hgnot (heq ▸ hg'Φ)

private theorem erase_eq_filter_not_mem_vertices3 {Φ : Finset (Vizing.UFan ℕ ℕ)}
    (hdisj : ∀ g₁ ∈ Φ, ∀ g₂ ∈ Φ, g₁ ≠ g₂ → Disjoint g₁.vertices g₂.vertices)
    {z : ℕ} {gz : Vizing.UFan ℕ ℕ} (hgz : gz ∈ Φ) (hz : z ∈ gz.vertices) :
    Φ.erase gz = Φ.filter (fun g => z ∉ g.vertices) := by
  ext g
  simp only [Finset.mem_erase, Finset.mem_filter]
  constructor
  · rintro ⟨hne, hgΦ⟩
    exact ⟨hgΦ, fun hzg => Finset.disjoint_left.mp (hdisj g hgΦ gz hgz hne) hzg hz⟩
  · rintro ⟨hgΦ, hnz⟩
    exact ⟨fun h => hnz (h ▸ hz), hgΦ⟩

private theorem fan_verts_lt_of_struct_sep3 {G : EdgeGraph ℕ ℕ} {μ n : ℕ}
    {U : Finset (Vizing.UFan ℕ ℕ)}
    (hS : IsStructurallySeparable3 G μ (ofVizingUFans U))
    (hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < n)
    {g : Vizing.UFan ℕ ℕ} (hg : g ∈ U) :
    g.center < n ∧ g.leaf₁ < n ∧ g.leaf₂ < n := by
  have hst := hS.mem_valid (UFan3.ofUFan g) (Finset.mem_image_of_mem _ hg)
  have he1 : G.ends g.edge₁ = s(g.center, g.leaf₁) := hst.ends_edge₁
  have he2 : G.ends g.edge₂ = s(g.center, g.leaf₂) := hst.ends_edge₂
  exact ⟨hends g.edge₁ hst.edge₁_mem g.center (by rw [he1]; exact Sym2.mem_mk_left _ _),
    hends g.edge₁ hst.edge₁_mem g.leaf₁ (by rw [he1]; exact Sym2.mem_mk_right _ _),
    hends g.edge₂ hst.edge₂_mem g.leaf₂ (by rw [he2]; exact Sym2.mem_mk_right _ _)⟩

private theorem maxAltPathEnd_lt_n3 {G : EdgeGraph ℕ ℕ} {μ n a b x0 : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring μ χ) (ha : a ∈ Finset.Icc 1 μ) (hb : b ∈ Finset.Icc 1 μ)
    (hmiss : a ∈ G.miss μ χ x0 ∨ b ∈ G.miss μ χ x0)
    (hx0 : x0 < n) (hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < n) :
    G.maxAltPathEnd μ χ a b x0 < n := by
  have hP := G.maxAltPath_spec hχ ha hb hmiss
  by_cases hnil : G.maxAltPath μ χ a b x0 = []
  · have hEq := (hnil ▸ hP.1.1).eq_of_nil
    exact hEq ▸ hx0
  · obtain ⟨vs, hw, _, hlast, _⟩ := hP.1.1
    have hpos : 0 < (G.maxAltPath μ χ a b x0).length := List.length_pos_iff.mpr hnil
    have he := hw.2 ((G.maxAltPath μ χ a b x0).length - 1) (by omega)
    have hlast_eq : vs[(G.maxAltPath μ χ a b x0).length]'(by rw [hw.1]; omega) =
        G.maxAltPathEnd μ χ a b x0 := by
      have hne : vs ≠ [] := by intro h; rw [h] at hlast; simp at hlast
      have hgl := List.getLast?_eq_some_getLast hne
      rw [hlast] at hgl
      have hge := Option.some.inj hgl
      rw [hge, List.getLast_eq_getElem]
      congr 1; rw [hw.1]; omega
    have hidx : vs[(G.maxAltPath μ χ a b x0).length - 1 + 1]'(by rw [hw.1]; omega) =
        G.maxAltPathEnd μ χ a b x0 := by
      convert hlast_eq using 2; omega
    have hy_in : G.maxAltPathEnd μ χ a b x0 ∈
        G.ends ((G.maxAltPath μ χ a b x0)[(G.maxAltPath μ χ a b x0).length - 1]'(by omega)) := by
      rw [he.2, hidx]
      exact Sym2.mem_mk_right _ _
    exact hends _ he.1 _ hy_in

private theorem activate_alpha_miss_after_flip3 {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {χ : ℕ → Option ℕ} {f : Vizing.UFan ℕ ℕ}
    (hχ : G.IsPartialColoring μ χ) (hf : G.IsUFan μ χ f) :
    let z := G.maxAltPathEnd μ χ f.alpha f.beta f.center
    let useLeaf1 := z ≠ f.leaf₁
    let chosen := if useLeaf1 then f.leaf₁ else f.leaf₂
    let eChosen := if useLeaf1 then f.edge₁ else f.edge₂
    let Pchosen := G.maxAltPath μ χ f.alpha f.beta chosen
    let χ₁ := flipPath χ f.alpha f.beta Pchosen
    ∀ x ∈ G.ends eChosen, f.alpha ∈ G.miss μ χ₁ x := by
  intro z useLeaf1 chosen eChosen Pchosen χ₁ x hx
  have hα_Icc : f.alpha ∈ Finset.Icc 1 μ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.1).1
  have hβ_Icc : f.beta ∈ Finset.Icc 1 μ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.2.1).1
  have hact_eq : Function.update χ₁ eChosen (some f.alpha) = G.activateUFan μ χ f := by
    have h1 := activateUFansStepK_coloring_eq_activateUFan (st := ⟨χ, ∅, ∅⟩) hχ hf
    simpa [activateUFansStepK, z, useLeaf1, chosen, eChosen, Pchosen, χ₁] using h1
  have hext : G.ExtendsToEdge μ χ (Function.update χ₁ eChosen (some f.alpha)) eChosen := by
    rw [hact_eq]
    have hiff : z ≠ f.leaf₁ ↔ G.maxAltPathEnd μ χ f.alpha f.beta f.leaf₁ ≠ f.center :=
      not_congr (maxAltPathEnd_eq_iff hχ hα_Icc hβ_Icc
        (Or.inl hf.2.2.2.2.2.2.2.2.2.2.1) (Or.inr hf.2.2.2.2.2.2.2.2.2.2.2.1))
    rcases activateUFan_extends hχ hf with ⟨h1, hE⟩ | ⟨h1, hE⟩
    · have hz1 : z ≠ f.leaf₁ := hiff.mpr h1
      dsimp only [eChosen, useLeaf1]
      rw [ite_eq_left_iff.mpr fun h => absurd hz1 h]; exact hE
    · have hz1 : ¬ (z ≠ f.leaf₁) := fun h => hiff.mp h h1
      dsimp only [eChosen, useLeaf1]
      rw [ite_eq_right_iff.mpr fun h => absurd h hz1]; exact hE
  have heG : eChosen ∈ G.edges := by
    dsimp only [eChosen, useLeaf1]; split_ifs
    · exact hf.2.2.2.2.1
    · exact hf.2.2.2.2.2.2.2.1
  refine EdgeGraph.mem_miss.mpr ⟨Finset.mem_Icc.mp hα_Icc, fun e he hxe hc => ?_⟩
  by_cases hee : e = eChosen
  · subst hee
    have hnone : χ eChosen = none := by
      dsimp only [eChosen, useLeaf1]; split_ifs
      · exact hf.2.2.2.2.2.2.1
      · exact hf.2.2.2.2.2.2.2.2.2.1
    have : χ₁ eChosen = none := (flipPath_eq_none_iff _ _ _ _ _).mpr hnone
    rw [this] at hc; cases hc
  · have hχ' := hext.1
    have hc1 : Function.update χ₁ eChosen (some f.alpha) e = some f.alpha := by
      rw [Function.update_of_ne hee]; exact hc
    have hc2 : Function.update χ₁ eChosen (some f.alpha) eChosen = some f.alpha :=
      Function.update_self _ _ _
    exact hee (hχ'.eq_of_mem_ends_color he heG hxe hx hc1 hc2)

/-! ### `activate3DeleteDamaged`: delete unique damaged u-fan at `(y, cDmg)` from `U` and `Φ` -/

/-- Query `u3FindUFan(uH, y, cDmg)`. If a live u-fan is found at slot `idD`, remove it from
`phi3DS` when `inPhi[y] == idD + 1`, and delete it from `UFan3DS` via `u3DeleteById`. -/
wram_def activate3DeleteDamaged (fFind fPhiLookup fReadRec fPhiRem fDel : ℕ)
    (uH, phiH, inPhi, recBuf, y, cDmg) {
  r := fFind(uH, y, cDmg)
  if 0 < r {
    idD := r - 1
    inP := fPhiLookup(inPhi, y)
    if inP == r {
      d := fReadRec(uH, idD, recBuf)
      uD := mem[recBuf + 1]
      vD := mem[recBuf + 2]
      wD := mem[recBuf + 3]
      d := fPhiRem(phiH, inPhi, idD, uD, vD, wD)
    }
    d := fDel(uH, idD)
  }
  return 0
}

def activate3DeleteDamagedSpec (w : ℕ) :
    OSpec DictState (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (Vizing.UFan ℕ ℕ) ×
      Finset (Vizing.UFan ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) × List ℕ) where
  pre := fun (uCfg, G, U, Φ, idMap, rL) args ds =>
    ⨆ (uH : ℕ) (phiH : ℕ) (inPhi : ℕ) (recBuf : ℕ) (y : ℕ) (cDmg : ℕ),
      ⌜args = [uH, phiH, inPhi, recBuf, y, cDmg] ∧
        y < uCfg.n ∧ 1 ≤ cDmg ∧ cDmg ≤ uCfg.μ ∧ Φ ⊆ U ∧ rL.length = 9 ∧
        (∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < uCfg.n)⌝ *
      ufan3DS w uH uCfg G (ofVizingUFans U) idMap ds *
      phi3DS w phiH inPhi uCfg.m uCfg.n idMap Φ *
      Assn.list recBuf rL
  post := fun (uCfg, G, U, Φ, _, _) args ds v ds' =>
    ⨆ (uH : ℕ) (phiH : ℕ) (inPhi : ℕ) (recBuf : ℕ) (y : ℕ) (cDmg : ℕ)
      (idMap' : ℕ → Option (UFan3 ℕ ℕ)) (rL' : List ℕ),
      let U' := U.filter (fun g => g.colorAt y ≠ some cDmg)
      let Φ' := Φ.filter (fun g => g.colorAt y ≠ some cDmg)
      ⌜args = [uH, phiH, inPhi, recBuf, y, cDmg] ∧ v = 0 ∧
        rL'.length = 9 ∧ DictPreservesNonPsi ds ds'⌝ *
      ufan3DS w uH uCfg G (ofVizingUFans U') idMap' ds' *
      phi3DS w phiH inPhi uCfg.m uCfg.n idMap' Φ' *
      Assn.list recBuf rL'

theorem activate3DeleteDamaged_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fFind fPhiLookup fReadRec fPhiRem fDel : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (activate3DeleteDamaged fFind fPhiLookup fReadRec fPhiRem fDel))
    (isPriv : ℕ → Bool)
    (hFind : OMeets (rdictOracle w dp isPriv) w p fFind
      ((u3FindUFanSpec w).withCost fun _ _ => 55))
    (hPhiLookup : OMeets (rdictOracle w dp isPriv) w p fPhiLookup
      (((phi3LookupVertSpec w).withCost fun _ _ => 20).toOSpec DictState))
    (hReadRec : OMeets (rdictOracle w dp isPriv) w p fReadRec
      (((u3ReadRecSpec w).withCost fun _ _ => 135).toOSpec DictState))
    (hPhiRem : OMeets (rdictOracle w dp isPriv) w p fPhiRem
      (((phi3RemoveSpec w).withCost fun _ _ => 150).toOSpec DictState))
    (hDel : OMeets (rdictOracle w dp isPriv) w p fDel
      ((u3DeleteByIdSpec w).withCost fun _ _ => 420)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((activate3DeleteDamagedSpec w).withCost fun _ _ => 950) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨uCfg, G, U, Φ, idMap, rL⟩ with hy hc1 hc2 hΦU hrL hends
  sep_words
  have hWu : UFan3WordOk w uCfg := by assumption
  have hsep : IsStructurallySeparable3 G uCfg.μ (ofVizingUFans U) := by assumption
  have hid_mem : ∀ id f, idMap id = some f → f ∈ ofVizingUFans U := by assumption
  have hinj : ∀ id₁ id₂ g, idMap id₁ = some g → idMap id₂ = some g → id₁ = id₂ := by assumption
  have hΦ_disj : ∀ f₁ ∈ Φ, ∀ f₂ ∈ Φ, f₁ ≠ f₂ → Disjoint f₁.vertices f₂.vertices := by assumption
  have hc_lt : cDmg < 2 ^ w := by have := hWu.μ_lt; omega
  sep_step from (uCfg, G, ofVizingUFans U, idMap) with _ hr_zero hr_some
  sep_step
  · -- `0 < r`: unique damaged u-fan `gf ∈ U` at slot `idD = r - 1`
    have hr_eq : r = (r - 1) + 1 := by omega
    obtain ⟨hid_lt, g, hmap_g, hgc⟩ := (hr_some (r - 1)).mp hr_eq
    have hgU := hid_mem (r - 1) g hmap_g
    obtain ⟨gf, hgfU, rfl⟩ := Finset.mem_image.mp hgU
    have hgf_col : gf.colorAt y = some cDmg := by simpa [UFan3.colorAt_ofUFan] using hgc
    have hy_in_gf : y ∈ gf.vertices := EdgeGraph.IsUFan.mem_vertices_of_colorAt hgf_col
    have hverts_lt := fan_verts_lt_of_struct_sep3 hsep hends hgfU
    iterate 3 sep_step
    sep_step from (phiH, uCfg.m, uCfg.n, idMap, Φ) with hinP0 hinP_pos
    sep_step
    sep_step
    · -- `inP = r`: `gf ∈ Φ`, remove from `Φ` then delete from `U`
      have hinP_gt : 0 < inP := by omega
      obtain ⟨_, fanP, hfanPΦ, hmapP, _⟩ := hinP_pos hinP_gt
      have hgf_eq : fanP = gf := by
        have h1 : idMap (inP - 1) = some (UFan3.ofUFan gf) := by rw [hcond_1]; exact hmap_g
        rw [hmapP] at h1; exact UFan3.ofUFan_injective (Option.some.inj h1)
      subst hgf_eq
      sep_step
      sep_step from (uCfg, G, ofVizingUFans U, idMap, ds, rL) with _ _
      have hrec1 : ∀ hb, (ufan3Record (idMap (r - 1)))[1]'hb = fanP.center := fun _ => by
        simp only [hmap_g]; rfl
      have hrec2 : ∀ hb, (ufan3Record (idMap (r - 1)))[2]'hb = fanP.leaf₁ := fun _ => by
        simp only [hmap_g]; rfl
      have hrec3 : ∀ hb, (ufan3Record (idMap (r - 1)))[3]'hb = fanP.leaf₂ := fun _ => by
        simp only [hmap_g]; rfl
      sep_step; sep_step; simp only [hrec1] at huD ⊢; subst huD
      sep_step; sep_step; simp only [hrec2] at hvD ⊢; subst hvD
      sep_step; sep_step; simp only [hrec3] at hwD ⊢; subst hwD
      sep_step from (uCfg.m, uCfg.n, idMap, Φ, fanP)
      sep_step from (uCfg, G, ofVizingUFans U, idMap, UFan3.ofUFan fanP) with hpres
      rw [erase_ofUFan_image_filter_colorAt hsep hgfU hgf_col]
      rw [erase_fan_filter_colorAt3 hsep hΦU hgfU hgf_col]
      have hagree : ∀ j g', g' ∈ Φ.filter (fun g' => g'.colorAt y ≠ some cDmg) →
          idMap j = some (UFan3.ofUFan g') →
          Function.update idMap (r - 1) none j = some (UFan3.ofUFan g') := by
        intro j g' hg' hj
        rw [Function.update_apply]
        split_ifs with hjeq
        · subst hjeq; rw [hmap_g, Option.some.injEq] at hj
          have := UFan3.ofUFan_injective hj
          exact absurd (this ▸ hgf_col) (Finset.mem_filter.mp hg').2
        · exact hj
      sep_apply phi3DS_of_idMap_agree
        (idMap' := Function.update idMap (r - 1) none) (hagree := hagree)
      sep_run
    · -- `inP ≠ r`: `gf ∉ Φ`, delete from `U` only
      have hgf_not_Φ : gf ∉ Φ := by
        intro hgfΦ
        have hy_u : y ∈ ufanVertices Φ := EdgeGraph.mem_ufanVertices.mpr ⟨gf, hgfΦ, hy_in_gf⟩
        have hinP_ne0 : inP ≠ 0 := fun h0 => (hinP0.mp h0) hy_u
        obtain ⟨_, fanP, hfanPΦ, hmapP, hy_fanP⟩ := hinP_pos (by omega)
        have hfanP_eq : fanP = gf := by
          by_contra hne
          exact Finset.disjoint_left.mp (hΦ_disj fanP hfanPΦ gf hgfΦ hne) hy_fanP hy_in_gf
        subst hfanP_eq
        have hid_eq : inP - 1 = r - 1 := hinj (inP - 1) (r - 1) (UFan3.ofUFan fanP) hmapP hmap_g
        omega
      sep_step
      sep_step from (uCfg, G, ofVizingUFans U, idMap, UFan3.ofUFan gf) with hpres
      rw [erase_ofUFan_image_filter_colorAt hsep hgfU hgf_col]
      have hΦ_eq : Φ.filter (fun g' => g'.colorAt y ≠ some cDmg) = Φ :=
        filter_colorAt3_eq_self_of_not_mem hsep hΦU hgfU hgf_col hgf_not_Φ
      have hagree : ∀ j g', g' ∈ Φ →
          idMap j = some (UFan3.ofUFan g') →
          Function.update idMap (r - 1) none j = some (UFan3.ofUFan g') := by
        intro j g' hg' hj
        rw [Function.update_apply]
        split_ifs with hjeq
        · subst hjeq; rw [hmap_g, Option.some.injEq] at hj
          exact absurd (UFan3.ofUFan_injective hj ▸ hg') hgf_not_Φ
        · exact hj
      sep_apply phi3DS_of_idMap_agree
        (idMap' := Function.update idMap (r - 1) none) (hagree := hagree)
      sep_apply (show phi3DS w phiH inPhi uCfg.m uCfg.n (Function.update idMap (r - 1) none) Φ =
          phi3DS w phiH inPhi uCfg.m uCfg.n (Function.update idMap (r - 1) none)
            (Φ.filter (fun g => g.colorAt y ≠ some cDmg)) by rw [hΦ_eq])
      sep_run
  · -- `r = 0`: no u-fan in `U` assigns `cDmg` at `y`
    have hr0 : r = 0 := by omega
    have hnone := hr_zero.mp hr0
    have hU_eq : U.filter (fun g => g.colorAt y ≠ some cDmg) = U :=
      Finset.filter_true_of_mem fun g hg => by
        simpa [UFan3.colorAt_ofUFan] using hnone (UFan3.ofUFan g) (Finset.mem_image_of_mem _ hg)
    have hΦ_eq : Φ.filter (fun g => g.colorAt y ≠ some cDmg) = Φ :=
      Finset.filter_true_of_mem fun g hg => by
        simpa [UFan3.colorAt_ofUFan] using hnone (UFan3.ofUFan g) (Finset.mem_image_of_mem _ (hΦU hg))
    rw [← hU_eq, ← hΦ_eq]
    sep_run

/-! ### `activate3RemoveZ`: remove the unique `z`-fan (if any) from `Φ` ONLY -/

/-- Query `inPhi[z]`. If a u-fan in `Φ` contains `z`, remove it from `phi3DS` only, leaving
`UFan3DS` untouched (`MeetsPriv`, cost `400`). -/
wram_def activate3RemoveZ (fPhiLookup fReadRec fPhiRem : ℕ)
    (uH, phiH, inPhi, recBuf, z) {
  rZ := fPhiLookup(inPhi, z)
  if 0 < rZ {
    idZ := rZ - 1
    d := fReadRec(uH, idZ, recBuf)
    uZ := mem[recBuf + 1]
    vZ := mem[recBuf + 2]
    wZ := mem[recBuf + 3]
    d := fPhiRem(phiH, inPhi, idZ, uZ, vZ, wZ)
  }
  return 0
}

def activate3RemoveZSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (Vizing.UFan ℕ ℕ) ×
      Finset (Vizing.UFan ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) × DictState × List ℕ) where
  pre := fun (uCfg, G, U, Φ, idMap, ds, rL) args =>
    ⨆ (uH : ℕ) (phiH : ℕ) (inPhi : ℕ) (recBuf : ℕ) (z : ℕ),
      ⌜args = [uH, phiH, inPhi, recBuf, z] ∧ z < uCfg.n ∧ rL.length = 9 ∧ 1 < 2 ^ w ∧
        (∀ g ∈ Φ, g.center < uCfg.n ∧ g.leaf₁ < uCfg.n ∧ g.leaf₂ < uCfg.n)⌝ *
      ufan3DS w uH uCfg G (ofVizingUFans U) idMap ds *
      phi3DS w phiH inPhi uCfg.m uCfg.n idMap Φ *
      Assn.list recBuf rL
  post := fun (uCfg, G, U, Φ, idMap, ds, _) args v =>
    ⨆ (uH : ℕ) (phiH : ℕ) (inPhi : ℕ) (recBuf : ℕ) (z : ℕ) (rL' : List ℕ),
      let Φ' := Φ.filter (fun g => z ∉ g.vertices)
      ⌜args = [uH, phiH, inPhi, recBuf, z] ∧ v = 0 ∧ rL'.length = 9⌝ *
      ufan3DS w uH uCfg G (ofVizingUFans U) idMap ds *
      phi3DS w phiH inPhi uCfg.m uCfg.n idMap Φ' *
      Assn.list recBuf rL'

theorem activate3RemoveZ_meetsPriv {w : ℕ} {p : Program}
    {f fPhiLookup fReadRec fPhiRem : ℕ}
    (hp : p.procs[f]? = some (activate3RemoveZ fPhiLookup fReadRec fPhiRem))
    (hPhiLookup : MeetsPriv w p fPhiLookup ((phi3LookupVertSpec w).withCost fun _ _ => 20))
    (hReadRec : MeetsPriv w p fReadRec ((u3ReadRecSpec w).withCost fun _ _ => 135))
    (hPhiRem : MeetsPriv w p fPhiRem ((phi3RemoveSpec w).withCost fun _ _ => 150)) :
    MeetsPriv w p f ((activate3RemoveZSpec w).withCost fun _ _ => 400) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hPhiLookup' := hPhiLookup isPriv
  have hReadRec' := hReadRec isPriv
  have hPhiRem' := hPhiRem isPriv
  sep_enter ⟨uCfg, G, U, Φ, idMap, ds, rL⟩ with hz hrL hw1 hverts
  sep_words
  have hinj : ∀ id₁ id₂ g, idMap id₁ = some g → idMap id₂ = some g → id₁ = id₂ := by assumption
  have hΦ_disj : ∀ f₁ ∈ Φ, ∀ f₂ ∈ Φ, f₁ ≠ f₂ → Disjoint f₁.vertices f₂.vertices := by assumption
  sep_step from (phiH, uCfg.m, uCfg.n, idMap, Φ) with hr0 hr_pos
  sep_step
  · -- `0 < rZ`: unique `fanZ ∈ Φ` containing `z`
    obtain ⟨hid_lt, fanZ, hfanZΦ, hmapZ, hz_in⟩ := hr_pos hcond
    have hfv := hverts fanZ hfanZΦ
    iterate 3 sep_step
    sep_step from (uCfg, G, ofVizingUFans U, idMap, ds, rL) with _ _
    have hrec1 : ∀ hb, (ufan3Record (idMap (rZ - 1)))[1]'hb = fanZ.center := fun _ => by
      simp only [hmapZ]; rfl
    have hrec2 : ∀ hb, (ufan3Record (idMap (rZ - 1)))[2]'hb = fanZ.leaf₁ := fun _ => by
      simp only [hmapZ]; rfl
    have hrec3 : ∀ hb, (ufan3Record (idMap (rZ - 1)))[3]'hb = fanZ.leaf₂ := fun _ => by
      simp only [hmapZ]; rfl
    sep_step; sep_step; simp only [hrec1] at huZ ⊢; subst huZ
    sep_step; sep_step; simp only [hrec2] at hvZ ⊢; subst hvZ
    sep_step; sep_step; simp only [hrec3] at hwZ ⊢; subst hwZ
    sep_step from (uCfg.m, uCfg.n, idMap, Φ, fanZ)
    rw [erase_eq_filter_not_mem_vertices3 hΦ_disj hfanZΦ hz_in]
    sep_run
  · -- `rZ = 0`: `z ∉ ufanVertices Φ`
    have hz_not : z ∉ ufanVertices Φ := hr0.mp (by omega)
    have hΦ_eq : Φ.filter (fun g => z ∉ g.vertices) = Φ :=
      Finset.filter_true_of_mem fun g hg hzg => hz_not (EdgeGraph.mem_ufanVertices.mpr ⟨g, hg, hzg⟩)
    rw [← hΦ_eq]
    sep_run

/-! ### `activate3Step`: one iteration of `activateUFansStepK` on Section 8 structures -/

/-- One merge-blocking activation step (`activateUFansStepK`) on live primed u-fan `f ∈ Φ`
at slot `id`. -/
wram_def activate3Step
    (fReadRec fPhiRem fDel fAltWalk fAltFlip fColSet fDelDmg fRemZ : ℕ)
    (cH, uH, phiH, inPhi, recBuf, outBuf, id) {
  d := fReadRec(uH, id, recBuf)
  u := mem[recBuf + 1]
  v := mem[recBuf + 2]
  wv := mem[recBuf + 3]
  e1 := mem[recBuf + 4]
  e2 := mem[recBuf + 5]
  a := mem[recBuf + 6]
  b := mem[recBuf + 7]
  d := fPhiRem(phiH, inPhi, id, u, v, wv)
  d := fDel(uH, id)
  z := fAltWalk(cH, u, a, b, outBuf)
  chosen := v
  eChosen := e1
  if z == v {
    chosen := wv
    eChosen := e2
  }
  y := fAltFlip(cH, chosen, a, b, outBuf)
  d := fColSet(cH, eChosen, a)
  lenC := mem[outBuf + 1]
  cDmg := a
  if lenC % 2 == 1 {
    cDmg := b
  }
  d := fDelDmg(uH, phiH, inPhi, recBuf, y, cDmg)
  d := fRemZ(uH, phiH, inPhi, recBuf, z)
  return 0
}

def activate3StepSpec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × PrimeState ℕ ℕ ×
      (ℕ → Option (UFan3 ℕ ℕ)) × Vizing.UFan ℕ ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, st, idMap, f, rL, m0, m1) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (phiH : ℕ) (inPhi : ℕ) (recBuf : ℕ) (outBuf : ℕ) (id : ℕ),
      ⌜args = [cH, uH, phiH, inPhi, recBuf, outBuf, id] ∧
        uCfg.n = cCfg.n ∧ uCfg.m = cCfg.m ∧ uCfg.μ = cCfg.μ ∧
        uCfg.dictH = cCfg.dictH ∧ uCfg.dictK = cCfg.dictK ∧
        G.IsPartialColoring cCfg.μ st.coloring ∧
        G.IsSeparableUFans cCfg.μ st.coloring st.ufans ∧
        st.primed ⊆ st.ufans ∧ f ∈ st.primed ∧
        id < cCfg.m ∧ idMap id = some (UFan3.ofUFan f) ∧
        rL.length = 9 ∧ 9 < 2 ^ w⌝ *
      subColoringDS w cH cCfg G st.coloring ds *
      ufan3DS w uH uCfg G (ofVizingUFans st.ufans) idMap ds *
      phi3DS w phiH inPhi cCfg.m cCfg.n idMap st.primed *
      Assn.list recBuf rL *
      (outBuf ↦ m0) * (outBuf + 1 ↦ m1)
  post := fun (cCfg, uCfg, G, st, _, f, _, _, _) args ds v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (phiH : ℕ) (inPhi : ℕ) (recBuf : ℕ) (outBuf : ℕ) (id : ℕ)
      (idMap' : ℕ → Option (UFan3 ℕ ℕ)) (rL' : List ℕ) (o0 : ℕ) (o1 : ℕ),
      let r := G.activateUFansStepK cCfg.μ st f
      ⌜args = [cH, uH, phiH, inPhi, recBuf, outBuf, id] ∧ v = 0 ∧
        rL'.length = 9 ∧ DictPreservesTagGe2 ds ds'⌝ *
      subColoringDS w cH cCfg G r.1.coloring ds' *
      ufan3DS w uH uCfg G (ofVizingUFans r.1.ufans) idMap' ds' *
      phi3DS w phiH inPhi cCfg.m cCfg.n idMap' r.1.primed *
      Assn.list recBuf rL' *
      (outBuf ↦ o0) * (outBuf + 1 ↦ o1)

private def activate3StepFinishStmt (fDelDmg fRemZ : ℕ) : Stmt :=
  .seq (.call 7 fDelDmg [.reg 1, .reg 2, .reg 3, .reg 4, .reg 18, .reg 20])
    (.seq (.call 7 fRemZ [.reg 1, .reg 2, .reg 3, .reg 4, .reg 15])
      (.ret (.const 0)))

private def activate3StepTailStmt (fAltFlip fColSet fDelDmg fRemZ : ℕ) : Stmt :=
  .seq (.call 18 fAltFlip [.reg 0, .reg 16, .reg 13, .reg 14, .reg 5])
    (.seq (.call 7 fColSet [.reg 0, .reg 17, .reg 13])
      (.seq (.assign 19 (.load (.bin .add (.reg 5) (.const 1))))
        (.seq (.assign 20 (.reg 13))
          (.seq (.cond (.bin .eq (.bin .mod (.reg 19) (.const 2)) (.const 1))
              (.assign 20 (.reg 14)) .nop)
            (activate3StepFinishStmt fDelDmg fRemZ)))))

private theorem activate3Step_finish_ose {w : ℕ} {dp : RDictProcs} {p : Program}
    {fDelDmg fRemZ : ℕ} {names : List String} (isPriv : ℕ → Bool)
    (hDelDmg : OMeets (rdictOracle w dp isPriv) w p fDelDmg
      ((activate3DeleteDamagedSpec w).withCost fun _ _ => 950))
    (hRemZ : OMeets (rdictOracle w dp isPriv) w p fRemZ
      (((activate3RemoveZSpec w).withCost fun _ _ => 400).toOSpec DictState))
    {cCfg : SubColCfg} {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ} {st : PrimeState ℕ ℕ}
    {idMap : ℕ → Option (UFan3 ℕ ℕ)} {fan : Vizing.UFan ℕ ℕ} {rL : List ℕ}
    {cH uH phiH inPhi recBuf outBuf id d0 d1 d2 d3 d4 d5 d6 d7 m0 m1 z chosen eChosen y lenP cDmg : ℕ}
    {ds ds_cur : DictState} {cr : ℤ}
    (hnEq : uCfg.n = cCfg.n) (hmEq : uCfg.m = cCfg.m) (hμEq : uCfg.μ = cCfg.μ)
    (hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cCfg.n)
    (hU_sub : st.primed.erase fan ⊆ st.ufans.erase fan)
    (hU_eq : (st.ufans.erase fan).filter (fun g => g.colorAt y ≠ some cDmg) =
      (G.activateUFansStepK cCfg.μ st fan).1.ufans)
    (hΦ_eq : ((st.primed.erase fan).filter (fun g => g.colorAt y ≠ some cDmg)).filter
      (fun g => z ∉ g.vertices) = (G.activateUFansStepK cCfg.μ st fan).1.primed)
    (hvc : ∀ g ∈ (st.primed.erase fan).filter (fun g => g.colorAt y ≠ some cDmg),
      g.center < cCfg.n ∧ g.leaf₁ < cCfg.n ∧ g.leaf₂ < cCfg.n)
    (hy_lt : y < cCfg.n) (hz_lt : z < cCfg.n) (hcDmg1 : 1 ≤ cDmg) (hcDmg2 : cDmg ≤ cCfg.μ)
    (_hw9 : 9 < 2 ^ w)
    (hpres : DictPreservesTagGe2 ds ds_cur)
    (hcr : (1450 : ℤ) ≤ cr) :
    OSE (rdictOracle w dp isPriv) w p names
      [cH, uH, phiH, inPhi, recBuf, outBuf, id, d0, d1, d2, d3, d4, d5, d6, d7, z, chosen, eChosen,
        y, lenP, cDmg]
      ds_cur cr
      [Assn.list recBuf (ufan3Record (some (UFan3.ofUFan fan))),
       phi3DS w phiH inPhi cCfg.m cCfg.n (Function.update idMap id none) (st.primed.erase fan),
       ufan3DS w uH uCfg G (ofVizingUFans (st.ufans.erase fan))
         (Function.update idMap id none) ds_cur,
       outBuf ↦ y, outBuf + 1 ↦ lenP,
       subColoringDS w cH cCfg G (G.activateUFansStepK cCfg.μ st fan).1.coloring ds_cur]
      (activate3StepFinishStmt fDelDmg fRemZ)
      (fun o _ ds' => (activate3StepSpec w).post
        (cCfg, uCfg, G, st, idMap, fan, rL, m0, m1)
        [cH, uH, phiH, inPhi, recBuf, outBuf, id] ds o.value ds') := by
  unfold activate3StepFinishStmt
  have hrec_len : (ufan3Record (some (UFan3.ofUFan fan))).length = 9 := rfl
  have hy_u : y < uCfg.n := hnEq ▸ hy_lt
  have hz_u : z < uCfg.n := hnEq ▸ hz_lt
  have hcDmg2_u : cDmg ≤ uCfg.μ := hμEq ▸ hcDmg2
  have hends_u : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < uCfg.n := hnEq ▸ hends
  have hvc_u : ∀ g ∈ (st.primed.erase fan).filter (fun g => g.colorAt y ≠ some cDmg),
      g.center < uCfg.n ∧ g.leaf₁ < uCfg.n ∧ g.leaf₂ < uCfg.n := hnEq ▸ hvc
  rw [← hmEq, ← hnEq]
  sep_step from (uCfg, G, st.ufans.erase fan, st.primed.erase fan, Function.update idMap id none,
    ufan3Record (some (UFan3.ofUFan fan))) with _ hpres_del
  sep_apply subColoringDS_of_preservesNonPsi hpres_del
  sep_step from (uCfg, G,
    (st.ufans.erase fan).filter (fun g => g.colorAt y ≠ some cDmg),
    (st.primed.erase fan).filter (fun g => g.colorAt y ≠ some cDmg), idMap', ds_1, rL') with _
  rw [hU_eq, hΦ_eq, hmEq, hnEq]
  sep_run
  exact hpres.trans (DictPreservesTagGe2.of_nonPsi hpres_del)

private theorem activate3Step_tail_ose {w : ℕ} {dp : RDictProcs} {p : Program}
    {fAltFlip fColSet fDelDmg fRemZ : ℕ} {names : List String} (isPriv : ℕ → Bool)
    (hAltFlip : OMeets (rdictOracle w dp isPriv) w p fAltFlip
      ((subAltPathFlipSpec w).withCost fun x _ =>
        let (cfg, G, χ, x0, a, b, _, _) := x
        950 * (G.maxAltPath cfg.μ χ a b x0).length + 650))
    (hColSet : OMeets (rdictOracle w dp isPriv) w p fColSet
      ((subColSetSpec w).withCost fun _ _ => 400))
    (hDelDmg : OMeets (rdictOracle w dp isPriv) w p fDelDmg
      ((activate3DeleteDamagedSpec w).withCost fun _ _ => 950))
    (hRemZ : OMeets (rdictOracle w dp isPriv) w p fRemZ
      (((activate3RemoveZSpec w).withCost fun _ _ => 400).toOSpec DictState))
    {cCfg : SubColCfg} {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ} {st : PrimeState ℕ ℕ}
    {idMap : ℕ → Option (UFan3 ℕ ℕ)} {fan : Vizing.UFan ℕ ℕ} {rL : List ℕ}
    {cH uH phiH inPhi recBuf outBuf id d0 d1 d2 d3 d4 d5 m0 m1 o0 o1 : ℕ}
    {ds ds_cur : DictState} {cr : ℤ}
    (hnEq : uCfg.n = cCfg.n) (hmEq : uCfg.m = cCfg.m) (hμEq : uCfg.μ = cCfg.μ)
    (hE : G.edges = Finset.range cCfg.m)
    (hχ : G.IsPartialColoring cCfg.μ st.coloring)
    (hU : G.IsSeparableUFans cCfg.μ st.coloring st.ufans)
    (hΦU : st.primed ⊆ st.ufans) (hfanU : fan ∈ st.ufans)
    (hα1 : 1 ≤ fan.alpha) (hα2 : fan.alpha ≤ cCfg.μ)
    (hβ1 : 1 ≤ fan.beta) (hβ2 : fan.beta ≤ cCfg.μ) (hαβ : fan.alpha ≠ fan.beta)
    (hsep : IsStructurallySeparable3 G cCfg.μ (ofVizingUFans st.ufans))
    (hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cCfg.n)
    (hz_lt : G.maxAltPathEnd cCfg.μ st.coloring fan.alpha fan.beta fan.center < cCfg.n)
    (hch_lt : (if G.maxAltPathEnd cCfg.μ st.coloring fan.alpha fan.beta fan.center ≠ fan.leaf₁
        then fan.leaf₁ else fan.leaf₂) < cCfg.n)
    (hmiss_ch : fan.alpha ∈ G.miss cCfg.μ st.coloring
        (if G.maxAltPathEnd cCfg.μ st.coloring fan.alpha fan.beta fan.center ≠ fan.leaf₁
          then fan.leaf₁ else fan.leaf₂) ∨
      fan.beta ∈ G.miss cCfg.μ st.coloring
        (if G.maxAltPathEnd cCfg.μ st.coloring fan.alpha fan.beta fan.center ≠ fan.leaf₁
          then fan.leaf₁ else fan.leaf₂))
    (hech_G : (if G.maxAltPathEnd cCfg.μ st.coloring fan.alpha fan.beta fan.center ≠ fan.leaf₁
        then fan.edge₁ else fan.edge₂) ∈ G.edges)
    (hy_lt : G.maxAltPathEnd cCfg.μ st.coloring fan.alpha fan.beta
        (if G.maxAltPathEnd cCfg.μ st.coloring fan.alpha fan.beta fan.center ≠ fan.leaf₁
          then fan.leaf₁ else fan.leaf₂) < cCfg.n)
    (hα_miss_ch : ∀ x ∈ G.ends
        (if G.maxAltPathEnd cCfg.μ st.coloring fan.alpha fan.beta fan.center ≠ fan.leaf₁
          then fan.edge₁ else fan.edge₂),
      fan.alpha ∈ G.miss cCfg.μ
        (flipPath st.coloring fan.alpha fan.beta
          (G.maxAltPath cCfg.μ st.coloring fan.alpha fan.beta
            (if G.maxAltPathEnd cCfg.μ st.coloring fan.alpha fan.beta fan.center ≠ fan.leaf₁
              then fan.leaf₁ else fan.leaf₂))) x)
    (hw9 : 9 < 2 ^ w)
    (hpres : DictPreservesTagGe2 ds ds_cur)
    (hcr : (950 * (G.maxAltPath cCfg.μ st.coloring fan.alpha fan.beta
        (if G.maxAltPathEnd cCfg.μ st.coloring fan.alpha fan.beta fan.center ≠ fan.leaf₁
          then fan.leaf₁ else fan.leaf₂)).length + 2650 : ℤ) ≤ cr) :
    let z := G.maxAltPathEnd cCfg.μ st.coloring fan.alpha fan.beta fan.center
    let chosen := if z ≠ fan.leaf₁ then fan.leaf₁ else fan.leaf₂
    let eChosen := if z ≠ fan.leaf₁ then fan.edge₁ else fan.edge₂
    OSE (rdictOracle w dp isPriv) w p names
      [cH, uH, phiH, inPhi, recBuf, outBuf, id, d0, d1, d2, d3, d4, d5, fan.alpha, fan.beta,
        z, chosen, eChosen, 0, 0, 0]
      ds_cur cr
      [Assn.list recBuf (ufan3Record (some (UFan3.ofUFan fan))),
       phi3DS w phiH inPhi cCfg.m cCfg.n (Function.update idMap id none) (st.primed.erase fan),
       ufan3DS w uH uCfg G (ofVizingUFans (st.ufans.erase fan))
         (Function.update idMap id none) ds_cur,
       subColoringDS w cH cCfg G st.coloring ds_cur,
       outBuf ↦ o0, outBuf + 1 ↦ o1]
      (activate3StepTailStmt fAltFlip fColSet fDelDmg fRemZ)
      (fun o _ ds' => (activate3StepSpec w).post
        (cCfg, uCfg, G, st, idMap, fan, rL, m0, m1)
        [cH, uH, phiH, inPhi, recBuf, outBuf, id] ds o.value ds') := by
  intro z chosen eChosen
  unfold activate3StepTailStmt
  set Pchosen := G.maxAltPath cCfg.μ st.coloring fan.alpha fan.beta chosen
  set y := G.maxAltPathEnd cCfg.μ st.coloring fan.alpha fan.beta chosen
  set χ₁ := flipPath st.coloring fan.alpha fan.beta Pchosen
  set χ' := Function.update χ₁ eChosen (some fan.alpha)
  have hech_lt : eChosen < cCfg.m := Finset.mem_range.mp (hE ▸ hech_G)
  have hα_miss_ch' : 1 ≤ fan.alpha → χ₁ eChosen ≠ some fan.alpha →
      ∀ x ∈ G.ends eChosen, fan.alpha ∈ G.miss cCfg.μ χ₁ x := fun _ _ => hα_miss_ch
  have hU'_eq : (st.ufans.erase fan).filter
      (fun g => g.colorAt y ≠ some (removedColorAtEnd fan.alpha fan.beta Pchosen.length)) =
      (G.activateUFansStepK cCfg.μ st fan).1.ufans := by
    ext g
    simp only [activateUFansStepK, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hgne, hgU⟩, hcol⟩
      exact ⟨hgU, (activateUFansStepK_clean_iff hχ hU hfanU hgU).mpr ⟨hgne, hcol⟩⟩
    · rintro ⟨hgU, hne, hval⟩
      have h := (activateUFansStepK_clean_iff hχ hU hfanU hgU).mp ⟨hne, hval⟩
      exact ⟨⟨h.1, hgU⟩, h.2⟩
  have hΦ'_eq : ((st.primed.erase fan).filter
      (fun g => g.colorAt y ≠ some (removedColorAtEnd fan.alpha fan.beta Pchosen.length))).filter
      (fun g => z ∉ g.vertices) =
      (G.activateUFansStepK cCfg.μ st fan).1.primed := by
    ext g
    simp only [activateUFansStepK, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨⟨hgne, hgΦ⟩, hcol⟩, hnz⟩
      have h := (activateUFansStepK_clean_iff hχ hU hfanU (hΦU hgΦ)).mpr ⟨hgne, hcol⟩
      exact ⟨hgΦ, h.1, h.2, hnz⟩
    · rintro ⟨hgΦ, hne, hval, hnz⟩
      have h := (activateUFansStepK_clean_iff hχ hU hfanU (hΦU hgΦ)).mp ⟨hne, hval⟩
      exact ⟨⟨⟨h.1, hgΦ⟩, h.2⟩, hnz⟩
  have hverts_clean : ∀ g ∈ (st.primed.erase fan).filter
      (fun g => g.colorAt y ≠ some (removedColorAtEnd fan.alpha fan.beta Pchosen.length)),
      g.center < cCfg.n ∧ g.leaf₁ < cCfg.n ∧ g.leaf₂ < cCfg.n := by
    intro g hg
    exact fan_verts_lt_of_struct_sep3 hsep hends
      (hΦU (Finset.mem_of_mem_erase (Finset.mem_filter.mp hg).1))
  sep_step from (cCfg, G, st.coloring, chosen, fan.alpha, fan.beta, o0, o1) with hpres_flip
  subst x
  sep_step from (cCfg, G, χ₁) with hpres_col
  have hpres_phi : DictPreservesNonPhi ds_cur ds_2 := hpres_flip.trans hpres_col
  sep_apply ufan3DS_of_preservesNonPhi hpres_phi
  have hpres_cur : DictPreservesTagGe2 ds ds_2 :=
    hpres.trans (DictPreservesTagGe2.of_nonPhi hpres_phi)
  have hupd_eq : Function.update χ₁ eChosen (if fan.alpha = 0 then none else some fan.alpha) = χ' := by
    rw [ite_eq_right_iff.mpr fun h => by omega]
  rw [hupd_eq]
  sep_step
  subst x_1
  sep_step
  sep_step
  · -- `Pchosen.length % 2 = 1`: `cDmg = fan.beta`
    sep_step
    have hrem_eq : fan.beta = removedColorAtEnd fan.alpha fan.beta Pchosen.length := by
      dsimp only [Pchosen, removedColorAtEnd] at *; split_ifs at * <;> omega
    have hU_b : (st.ufans.erase fan).filter (fun g => g.colorAt y ≠ some fan.beta) =
        (G.activateUFansStepK cCfg.μ st fan).1.ufans := by rw [hrem_eq]; exact hU'_eq
    have hΦ_b : ((st.primed.erase fan).filter (fun g => g.colorAt y ≠ some fan.beta)).filter
        (fun g => z ∉ g.vertices) = (G.activateUFansStepK cCfg.μ st fan).1.primed := by
      rw [← hrem_eq] at hΦ'_eq; exact hΦ'_eq
    have hvc_b : ∀ g ∈ (st.primed.erase fan).filter (fun g => g.colorAt y ≠ some fan.beta),
        g.center < cCfg.n ∧ g.leaf₁ < cCfg.n ∧ g.leaf₂ < cCfg.n := by
      rw [hrem_eq]; exact hverts_clean
    refine activate3Step_finish_ose isPriv hDelDmg hRemZ (m0 := m0) (m1 := m1) (ds := ds)
      hnEq hmEq hμEq hends (Finset.erase_subset_erase fan hΦU) hU_b hΦ_b hvc_b
      hy_lt hz_lt hβ1 hβ2 hw9 hpres_cur ?_
    dsimp only [Pchosen] at hcr; omega
  · -- `Pchosen.length % 2 ≠ 1`: `cDmg = fan.alpha`
    sep_step
    have hrem_eq : fan.alpha = removedColorAtEnd fan.alpha fan.beta Pchosen.length := by
      dsimp only [Pchosen, removedColorAtEnd] at *; split_ifs at * <;> omega
    have hU_a : (st.ufans.erase fan).filter (fun g => g.colorAt y ≠ some fan.alpha) =
        (G.activateUFansStepK cCfg.μ st fan).1.ufans := by rw [hrem_eq]; exact hU'_eq
    have hΦ_a : ((st.primed.erase fan).filter (fun g => g.colorAt y ≠ some fan.alpha)).filter
        (fun g => z ∉ g.vertices) = (G.activateUFansStepK cCfg.μ st fan).1.primed := by
      rw [← hrem_eq] at hΦ'_eq; exact hΦ'_eq
    have hvc_a : ∀ g ∈ (st.primed.erase fan).filter (fun g => g.colorAt y ≠ some fan.alpha),
        g.center < cCfg.n ∧ g.leaf₁ < cCfg.n ∧ g.leaf₂ < cCfg.n := by
      rw [hrem_eq]; exact hverts_clean
    refine activate3Step_finish_ose isPriv hDelDmg hRemZ (m0 := m0) (m1 := m1) (ds := ds)
      hnEq hmEq hμEq hends (Finset.erase_subset_erase fan hΦU) hU_a hΦ_a hvc_a
      hy_lt hz_lt hα1 hα2 hw9 hpres_cur ?_
    dsimp only [Pchosen] at hcr; omega

private theorem activate3_cost_arith (a b : ℕ) :
    (150 * a + 180) + (950 * b + 2650) + 1200 ≤ 500 * (a + 2 * b + 14) := by
  omega

theorem activate3Step_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadRec fPhiRem fDel fAltWalk fAltFlip fColSet fDelDmg fRemZ : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (activate3Step fReadRec fPhiRem fDel fAltWalk fAltFlip fColSet fDelDmg fRemZ))
    (isPriv : ℕ → Bool)
    (hReadRec : OMeets (rdictOracle w dp isPriv) w p fReadRec
      (((u3ReadRecSpec w).withCost fun _ _ => 135).toOSpec DictState))
    (hPhiRem : OMeets (rdictOracle w dp isPriv) w p fPhiRem
      (((phi3RemoveSpec w).withCost fun _ _ => 150).toOSpec DictState))
    (hDel : OMeets (rdictOracle w dp isPriv) w p fDel
      ((u3DeleteByIdSpec w).withCost fun _ _ => 420))
    (hAltWalk : OMeets (rdictOracle w dp isPriv) w p fAltWalk
      ((subAltPathWalkSpec w).withCost fun x _ =>
        let (cfg, G, χ, x0, a, b, _, _) := x
        150 * (G.maxAltPath cfg.μ χ a b x0).length + 180))
    (hAltFlip : OMeets (rdictOracle w dp isPriv) w p fAltFlip
      ((subAltPathFlipSpec w).withCost fun x _ =>
        let (cfg, G, χ, x0, a, b, _, _) := x
        950 * (G.maxAltPath cfg.μ χ a b x0).length + 650))
    (hColSet : OMeets (rdictOracle w dp isPriv) w p fColSet
      ((subColSetSpec w).withCost fun _ _ => 400))
    (hDelDmg : OMeets (rdictOracle w dp isPriv) w p fDelDmg
      ((activate3DeleteDamagedSpec w).withCost fun _ _ => 950))
    (hRemZ : OMeets (rdictOracle w dp isPriv) w p fRemZ
      (((activate3RemoveZSpec w).withCost fun _ _ => 400).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((activate3StepSpec w).withCost fun x _ =>
        let (cCfg, _, G, st, _, fan, _, _, _) := x
        500 * (G.activateUFansStepK cCfg.μ st fan).2.2) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, st, idMap, fan, rL, m0, m1⟩ with
    hnEq hmEq hμEq hDEq hKEq hχ hU hΦU hfanΦ hid hmap hrL hw9
  sep_words
  have hE : G.edges = Finset.range cCfg.m := by assumption
  have hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cCfg.n := by assumption
  have hsep_u : IsStructurallySeparable3 G uCfg.μ (ofVizingUFans st.ufans) := by assumption
  have hsep : IsStructurallySeparable3 G cCfg.μ (ofVizingUFans st.ufans) := hμEq ▸ hsep_u
  have hinj : ∀ id₁ id₂ g, idMap id₁ = some g → idMap id₂ = some g → id₁ = id₂ := by assumption
  have hfanU : fan ∈ st.ufans := hΦU hfanΦ
  have hfan_valid : G.IsUFan cCfg.μ st.coloring fan := hU.isUFan hfanU
  have hα_Icc : fan.alpha ∈ Finset.Icc 1 cCfg.μ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hfan_valid.2.2.2.2.2.2.2.2.2.2.1).1
  have hβ_Icc : fan.beta ∈ Finset.Icc 1 cCfg.μ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hfan_valid.2.2.2.2.2.2.2.2.2.2.2.1).1
  have hα1 : 1 ≤ fan.alpha := (Finset.mem_Icc.mp hα_Icc).1
  have hα2 : fan.alpha ≤ cCfg.μ := (Finset.mem_Icc.mp hα_Icc).2
  have hβ1 : 1 ≤ fan.beta := (Finset.mem_Icc.mp hβ_Icc).1
  have hβ2 : fan.beta ≤ cCfg.μ := (Finset.mem_Icc.mp hβ_Icc).2
  have hαβ : fan.alpha ≠ fan.beta := hfan_valid.2.2.2.1
  have hfv := fan_verts_lt_of_struct_sep3 hsep hends hfanU
  have hmiss_u : fan.alpha ∈ G.miss cCfg.μ st.coloring fan.center ∨
      fan.beta ∈ G.miss cCfg.μ st.coloring fan.center :=
    Or.inl hfan_valid.2.2.2.2.2.2.2.2.2.2.1
  have hid_u : id < uCfg.m := hmEq ▸ hid
  -- Read `fan` record into `recBuf` and unpack fields
  sep_step from (uCfg, G, ofVizingUFans st.ufans, idMap, ds, rL) with _ _
  have hrec1 : ∀ hb, (ufan3Record (idMap id))[1]'hb = fan.center := fun _ => by simp only [hmap]; rfl
  have hrec2 : ∀ hb, (ufan3Record (idMap id))[2]'hb = fan.leaf₁ := fun _ => by simp only [hmap]; rfl
  have hrec3 : ∀ hb, (ufan3Record (idMap id))[3]'hb = fan.leaf₂ := fun _ => by simp only [hmap]; rfl
  have hrec4 : ∀ hb, (ufan3Record (idMap id))[4]'hb = fan.edge₁ := fun _ => by simp only [hmap]; rfl
  have hrec5 : ∀ hb, (ufan3Record (idMap id))[5]'hb = fan.edge₂ := fun _ => by simp only [hmap]; rfl
  have hrec6 : ∀ hb, (ufan3Record (idMap id))[6]'hb = fan.alpha := fun _ => by simp only [hmap]; rfl
  have hrec7 : ∀ hb, (ufan3Record (idMap id))[7]'hb = fan.beta := fun _ => by simp only [hmap]; rfl
  sep_step; simp only [hrec1] at hu ⊢; subst hu
  sep_step; simp only [hrec2] at hv ⊢; subst hv
  sep_step; simp only [hrec3] at hwv ⊢; subst hwv
  sep_step; simp only [hrec4] at he1 ⊢; subst he1
  sep_step; simp only [hrec5] at he2 ⊢; subst he2
  sep_step; simp only [hrec6] at ha ⊢; subst ha
  sep_step; simp only [hrec7] at hb ⊢; subst hb
  -- Remove `fan` from `Φ` and delete `fan` from `U`
  sep_step from (cCfg.m, cCfg.n, idMap, st.primed, fan)
  sep_step from (uCfg, G, ofVizingUFans st.ufans, idMap, UFan3.ofUFan fan) with hpres1
  sep_apply subColoringDS_of_preservesNonPsi hpres1
  have hU_erase : (ofVizingUFans st.ufans).erase (UFan3.ofUFan fan) =
      ofVizingUFans (st.ufans.erase fan) := by
    unfold ofVizingUFans
    rw [Finset.image_erase (fun _ _ h => UFan3.ofUFan_injective h)]
  rw [hU_erase]
  have hagree1 : ∀ j g, g ∈ st.primed.erase fan →
      idMap j = some (UFan3.ofUFan g) →
      Function.update idMap id none j = some (UFan3.ofUFan g) := by
    intro j g hg hj
    rw [Function.update_apply]
    split_ifs with hjeq
    · subst hjeq; rw [hmap, Option.some.injEq] at hj
      exact absurd (UFan3.ofUFan_injective hj).symm (Finset.mem_erase.mp hg).1
    · exact hj
  sep_apply phi3DS_of_idMap_agree (idMap' := Function.update idMap id none) (hagree := hagree1)
  -- Walk `P_u` via `subAltPathWalk`
  sep_step from (cCfg, G, st.coloring, fan.center, fan.alpha, fan.beta, m0, m1) with hz_lt' hz_eq
  subst hz_eq
  set z := G.maxAltPathEnd cCfg.μ st.coloring fan.alpha fan.beta fan.center
  have hz_lt : z < cCfg.n := maxAltPathEnd_lt_n3 hχ hα_Icc hβ_Icc hmiss_u hfv.1 hends
  set chosen := if z ≠ fan.leaf₁ then fan.leaf₁ else fan.leaf₂
  set eChosen := if z ≠ fan.leaf₁ then fan.edge₁ else fan.edge₂
  set Pchosen := G.maxAltPath cCfg.μ st.coloring fan.alpha fan.beta chosen
  set y := G.maxAltPathEnd cCfg.μ st.coloring fan.alpha fan.beta chosen
  have hch_lt : chosen < cCfg.n := by
    dsimp only [chosen]; split_ifs
    · exact hfv.2.1
    · exact hfv.2.2
  have hβ_ch : fan.beta ∈ G.miss cCfg.μ st.coloring chosen := by
    dsimp only [chosen]; split_ifs
    · exact hfan_valid.2.2.2.2.2.2.2.2.2.2.2.1
    · exact hfan_valid.2.2.2.2.2.2.2.2.2.2.2.2
  have hmiss_ch : fan.alpha ∈ G.miss cCfg.μ st.coloring chosen ∨
      fan.beta ∈ G.miss cCfg.μ st.coloring chosen := Or.inr hβ_ch
  have hech_G : eChosen ∈ G.edges := by
    dsimp only [eChosen]; split_ifs
    · exact hfan_valid.2.2.2.2.1
    · exact hfan_valid.2.2.2.2.2.2.2.1
  have hy_lt : y < cCfg.n := maxAltPathEnd_lt_n3 hχ hα_Icc hβ_Icc hmiss_ch hch_lt hends
  have hα_miss_ch : ∀ x ∈ G.ends eChosen, fan.alpha ∈ G.miss cCfg.μ
      (flipPath st.coloring fan.alpha fan.beta Pchosen) x :=
    activate_alpha_miss_after_flip3 hχ hfan_valid
  have hstep_cost_le :
      (150 * (G.maxAltPath cCfg.μ st.coloring fan.alpha fan.beta fan.center).length + 180) +
      (950 * Pchosen.length + 2650) + 1200 ≤
      500 * (G.activateUFansStepK cCfg.μ st fan).2.2 := by
    have hdef : (G.activateUFansStepK cCfg.μ st fan).2.2 =
        (G.maxAltPath cCfg.μ st.coloring fan.alpha fan.beta fan.center).length +
        2 * Pchosen.length + 14 := rfl
    rw [hdef]
    exact activate3_cost_arith _ _
  -- Execute `chosen := v; eChosen := e1; if z == v { chosen := wv; eChosen := e2 }`
  sep_step
  sep_step
  sep_step
  · -- Branch `z = fan.leaf₁`: `chosen = fan.leaf₂`, `eChosen = fan.edge₂`
    have hch_eq : fan.leaf₂ = chosen := by
      dsimp only [chosen]; rw [ite_eq_right_iff.mpr fun h => absurd (by omega) h]
    have hech_eq : fan.edge₂ = eChosen := by
      dsimp only [eChosen]; rw [ite_eq_right_iff.mpr fun h => absurd (by omega) h]
    sep_step; sep_step; sep_step
    rw [hch_eq, hech_eq, hmap]
    refine activate3Step_tail_ose isPriv hAltFlip hColSet hDelDmg hRemZ
      (rL := rL) (m0 := m0) (m1 := m1) (ds := ds)
      hnEq hmEq hμEq hE hχ hU hΦU hfanU hα1 hα2 hβ1 hβ2 hαβ hsep hends hz_lt hch_lt hmiss_ch
      hech_G hy_lt hα_miss_ch hw9 (DictPreservesTagGe2.of_nonPsi hpres1) ?_
    dsimp only [Pchosen, chosen, z] at hstep_cost_le; omega
  · -- Branch `z ≠ fan.leaf₁`: `chosen = fan.leaf₁`, `eChosen = fan.edge₁`
    have hch_eq : fan.leaf₁ = chosen := by
      dsimp only [chosen]; rw [ite_eq_left_iff.mpr fun h => absurd (by omega) h]
    have hech_eq : fan.edge₁ = eChosen := by
      dsimp only [eChosen]; rw [ite_eq_left_iff.mpr fun h => absurd (by omega) h]
    sep_step
    rw [hch_eq, hech_eq, hmap]
    refine activate3Step_tail_ose isPriv hAltFlip hColSet hDelDmg hRemZ
      (rL := rL) (m0 := m0) (m1 := m1) (ds := ds)
      hnEq hmEq hμEq hE hχ hU hΦU hfanU hα1 hα2 hβ1 hβ2 hαβ hsep hends hz_lt hch_lt hmiss_ch
      hech_G hy_lt hα_miss_ch hw9 (DictPreservesTagGe2.of_nonPsi hpres1) ?_
    dsimp only [Pchosen, chosen, z] at hstep_cost_le; omega

end VizingDet.Prog
