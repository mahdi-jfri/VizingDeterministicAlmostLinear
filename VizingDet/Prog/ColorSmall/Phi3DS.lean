module

public import VizingDet.Coloring.UFan
public import Vizing.ColorUFans.PrimeStep
public import Vizing.DS.IdxSet
public import WordRAM.Syntax

/-!
# Primed vertex-disjoint u-fan subset data structure (`phi3DS`) for `Color-Small`

Adapts `Vizing.Sec8Prog.phiDS` to the 3-color u-fan collection `UFan3DS` of `VizingDet/Sec8/`:
tracks a pairwise vertex-disjoint subset `Φ : Finset (Vizing.UFan ℕ ℕ)` of live non-damaged u-fans
under `idMap : ℕ → Option (UFan3 ℕ ℕ)` (matching `idMap id = some (UFan3.ofUFan f)`) using an
`idxSet` of capacity `m` (`2 * m + 2` words) and a vertex-indexed array `inPhi[0 .. n - 1]`
(`n` words, initialized zero and returned zero when `Φ = ∅`, with zero `O(n)` scans):

* `Phi3Inv`, `Phi3Raw`, and single-`iSup` `phi3DS`: representation predicate with `Affine`,
  `WordFact`, `AtomWords`, `phi3DS_of_idMap_agree`, `phi3DS_empty_of_free`, and `phi3DS_empty_to_free`.
* `phi3Size (fIdxSize) (phiH)` (`MeetsPriv`, cost `25`): returns `Φ.card`.
* `phi3GetFirst (fIdxGet) (phiH)` (`MeetsPriv`, cost `30`): returns an active ID in `Φ`.
* `phi3Insert (fIdxIns) (phiH, inPhi, id, u, v, wv)` (`MeetsPriv`, cost `110`): inserts a
  vertex-disjoint u-fan into `phi3DS`.
* `phi3Remove (fIdxDel) (phiH, inPhi, id, u, v, wv)` (`MeetsPriv`, cost `150`): removes a u-fan
  from `phi3DS` and zeroes its 3 `inPhi` entries.
* `phi3LookupVert (inPhi, z)` (`MeetsPriv`, cost `20`): queries `inPhi[z]`.
* `phi3CheckDisj3 (inPhi, u, v, wv)` (`MeetsPriv`, cost `50`): tests whether `{u, v, wv}` is
  disjoint from `ufanVertices Φ`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.EdgeGraph

namespace VizingDet.Prog

/-! ### Invariant `Phi3Inv` and bundled assertion `phi3DS` -/

/-- Pure invariant relating the `idxSet` `phiIds` and the `n`-word vertex-owner array `inPhiL`
to a pairwise vertex-disjoint subset `Φ : Finset (Vizing.UFan ℕ ℕ)` of live u-fans under
`idMap : ℕ → Option (UFan3 ℕ ℕ)`. -/
structure Phi3Inv (m n : ℕ) (idMap : ℕ → Option (UFan3 ℕ ℕ))
    (Φ : Finset (Vizing.UFan ℕ ℕ)) (phiIds : Finset ℕ) (inPhiL : List ℕ) : Prop where
  ids_sub : phiIds ⊆ Finset.range m
  id_mem : ∀ id ∈ phiIds, ∃ f ∈ Φ, idMap id = some (UFan3.ofUFan f)
  fan_mem : ∀ f ∈ Φ, ∃ id ∈ phiIds, idMap id = some (UFan3.ofUFan f)
  id_inj : ∀ id₁ ∈ phiIds, ∀ id₂ ∈ phiIds, ∀ f,
    idMap id₁ = some (UFan3.ofUFan f) → idMap id₂ = some (UFan3.ofUFan f) → id₁ = id₂
  disj : ∀ f₁ ∈ Φ, ∀ f₂ ∈ Φ, f₁ ≠ f₂ → Disjoint f₁.vertices f₂.vertices
  inPhi_len : inPhiL.length = n
  inPhi_zero : ∀ x < n, inPhiL.getD x 0 = 0 ↔ x ∉ ufanVertices Φ
  inPhi_pos : ∀ x < n, ∀ id,
    inPhiL.getD x 0 = id + 1 ↔
      id ∈ phiIds ∧ ∃ f ∈ Φ, idMap id = some (UFan3.ofUFan f) ∧ x ∈ f.vertices

theorem Phi3Inv.card_eq {m n : ℕ} {idMap : ℕ → Option (UFan3 ℕ ℕ)}
    {Φ : Finset (Vizing.UFan ℕ ℕ)} {phiIds : Finset ℕ} {inPhiL : List ℕ}
    (hI : Phi3Inv m n idMap Φ phiIds inPhiL) : phiIds.card = Φ.card := by
  classical
  refine Finset.card_bij (fun id hid => (hI.id_mem id hid).choose) ?_ ?_ ?_
  · intro id hid; exact (hI.id_mem id hid).choose_spec.1
  · intro id₁ hid₁ id₂ hid₂ heq
    have h1 := (hI.id_mem id₁ hid₁).choose_spec.2
    have h2 := (hI.id_mem id₂ hid₂).choose_spec.2
    rw [← heq] at h2
    exact hI.id_inj id₁ hid₁ id₂ hid₂ _ h1 h2
  · intro f hf
    obtain ⟨id, hid, hmap⟩ := hI.fan_mem f hf
    refine ⟨id, hid, ?_⟩
    have h1 := (hI.id_mem id hid).choose_spec.2
    exact UFan3.ofUFan_injective (Option.some.inj (h1.symm.trans hmap))

theorem Phi3Inv.empty (m n : ℕ) (idMap : ℕ → Option (UFan3 ℕ ℕ)) :
    Phi3Inv m n idMap ∅ ∅ (List.replicate n 0) where
  ids_sub := Finset.empty_subset _
  id_mem _ h := absurd h (Finset.notMem_empty _)
  fan_mem _ h := absurd h (Finset.notMem_empty _)
  id_inj _ h := absurd h (Finset.notMem_empty _)
  disj _ h := absurd h (Finset.notMem_empty _)
  inPhi_len := List.length_replicate
  inPhi_zero x hx := by
    rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_replicate]
    simp [ufanVertices]
  inPhi_pos x hx id := by
    rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_replicate]
    simp

theorem Phi3Inv.inPhi_eq_zero_of_empty {m n : ℕ} {idMap : ℕ → Option (UFan3 ℕ ℕ)}
    {phiIds : Finset ℕ} {inPhiL : List ℕ} (hI : Phi3Inv m n idMap ∅ phiIds inPhiL) :
    phiIds = ∅ ∧ inPhiL = List.replicate n 0 := by
  have hids : phiIds = ∅ := by
    ext id; simp only [Finset.notMem_empty, iff_false]
    intro hid; obtain ⟨f, hf, _⟩ := hI.id_mem id hid; exact Finset.notMem_empty f hf
  refine ⟨hids, List.ext_getElem (by simp [hI.inPhi_len]) fun i hi _ => ?_⟩
  have hin : i < n := by rw [hI.inPhi_len] at hi; exact hi
  have h0 := (hI.inPhi_zero i hin).mpr (by simp [ufanVertices])
  rw [List.getD_eq_getElem _ _ hi] at h0
  simpa using h0

/-- Transport `Phi3Inv` across any `idMap'` that agrees with `idMap` on `phiIds`. -/
theorem Phi3Inv.of_idMap_agree {m n : ℕ} {idMap idMap' : ℕ → Option (UFan3 ℕ ℕ)}
    {Φ : Finset (Vizing.UFan ℕ ℕ)} {phiIds : Finset ℕ} {inPhiL : List ℕ}
    (hI : Phi3Inv m n idMap Φ phiIds inPhiL)
    (hagree : ∀ id ∈ phiIds, idMap' id = idMap id) :
    Phi3Inv m n idMap' Φ phiIds inPhiL where
  ids_sub := hI.ids_sub
  id_mem id hid := by rw [hagree id hid]; exact hI.id_mem id hid
  fan_mem f hf := by
    obtain ⟨id, hid, hm⟩ := hI.fan_mem f hf
    exact ⟨id, hid, by rw [hagree id hid]; exact hm⟩
  id_inj id₁ h₁ id₂ h₂ f hm₁ hm₂ := by
    rw [hagree id₁ h₁] at hm₁; rw [hagree id₂ h₂] at hm₂
    exact hI.id_inj id₁ h₁ id₂ h₂ f hm₁ hm₂
  disj := hI.disj
  inPhi_len := hI.inPhi_len
  inPhi_zero := hI.inPhi_zero
  inPhi_pos x hx id := by
    rw [hI.inPhi_pos x hx id]
    exact and_congr_right fun hid => by simp only [hagree id hid]

/-- Inserting a fresh vertex-disjoint u-fan `f` with live ID `id < m` into `Phi3Inv`. -/
theorem Phi3Inv.insert_fan {m n : ℕ} {idMap : ℕ → Option (UFan3 ℕ ℕ)}
    {Φ : Finset (Vizing.UFan ℕ ℕ)} {phiIds : Finset ℕ} {inPhiL : List ℕ}
    (hI : Phi3Inv m n idMap Φ phiIds inPhiL) {id : ℕ} {f : Vizing.UFan ℕ ℕ}
    (hid_lt : id < m) (hmap : idMap id = some (UFan3.ofUFan f))
    (hu : f.center < n) (hv : f.leaf₁ < n) (hw : f.leaf₂ < n)
    (hdisj : ∀ g ∈ Φ, Disjoint f.vertices g.vertices) :
    Phi3Inv m n idMap (insert f Φ) (insert id phiIds)
      (((inPhiL.set f.center (id + 1)).set f.leaf₁ (id + 1)).set f.leaf₂ (id + 1)) := by
  have hf_not : f ∉ Φ := fun hfΦ => by
    have := hdisj f hfΦ
    exact Finset.disjoint_left.mp this (by simp [Vizing.UFan.vertices] : f.center ∈ f.vertices)
      (by simp [Vizing.UFan.vertices])
  have hid_not : id ∉ phiIds := fun hid => by
    obtain ⟨g, hgΦ, hgmap⟩ := hI.id_mem id hid
    rw [hmap, Option.some.injEq] at hgmap
    have := UFan3.ofUFan_injective hgmap
    exact hf_not (this ▸ hgΦ)
  have hlen := hI.inPhi_len
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp [hlen], ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_range.mpr hid_lt
    · exact hI.ids_sub hx'
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨f, Finset.mem_insert_self _ _, hmap⟩
    · obtain ⟨g, hgΦ, hgm⟩ := hI.id_mem x hx'
      exact ⟨g, Finset.mem_insert_of_mem hgΦ, hgm⟩
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · exact ⟨id, Finset.mem_insert_self _ _, hmap⟩
    · obtain ⟨j, hj, hjm⟩ := hI.fan_mem g hg'
      exact ⟨j, Finset.mem_insert_of_mem hj, hjm⟩
  · intro i₁ h₁ i₂ h₂ g hm₁ hm₂
    rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
    rcases Finset.mem_insert.mp h₂ with rfl | h₂'
    · rfl
    · rw [hmap, Option.some.injEq] at hm₁
      have hg_eq := UFan3.ofUFan_injective hm₁
      obtain ⟨g', hg'Φ, hgm'⟩ := hI.id_mem i₂ h₂'
      rw [hm₂, Option.some.injEq] at hgm'
      exact absurd (hg_eq ▸ UFan3.ofUFan_injective hgm' ▸ hg'Φ) hf_not
    · rw [hmap, Option.some.injEq] at hm₂
      have hg_eq := UFan3.ofUFan_injective hm₂
      obtain ⟨g', hg'Φ, hgm'⟩ := hI.id_mem i₁ h₁'
      rw [hm₁, Option.some.injEq] at hgm'
      exact absurd (hg_eq ▸ UFan3.ofUFan_injective hgm' ▸ hg'Φ) hf_not
    · exact hI.id_inj i₁ h₁' i₂ h₂' g hm₁ hm₂
  · intro g₁ hg₁ g₂ hg₂ hne
    rcases Finset.mem_insert.mp hg₁ with rfl | hg₁' <;>
    rcases Finset.mem_insert.mp hg₂ with rfl | hg₂'
    · exact absurd rfl hne
    · exact hdisj g₂ hg₂'
    · exact (hdisj g₁ hg₁').symm
    · exact hI.disj g₁ hg₁' g₂ hg₂' hne
  · intro x hx
    rw [list_getD_set, list_getD_set, list_getD_set]
    simp only [List.length_set, hlen, hu, hv, hw, and_true]
    by_cases hxw : x = f.leaf₂
    · subst hxw; simp [ufanVertices, Vizing.UFan.vertices]
    · by_cases hxv : x = f.leaf₁
      · subst hxv; simp [hxw, ufanVertices, Vizing.UFan.vertices]
      · by_cases hxu : x = f.center
        · subst hxu; simp [hxw, hxv, ufanVertices, Vizing.UFan.vertices]
        · simp only [hxw, hxv, hxu, ↓reduceIte, hI.inPhi_zero x hx, ufanVertices,
            Finset.biUnion_insert, Finset.mem_union, not_or]
          have hxf : x ∉ f.vertices := by simp [Vizing.UFan.vertices, hxu, hxv, hxw]
          simp [hxf]
  · intro x hx j
    rw [list_getD_set, list_getD_set, list_getD_set]
    simp only [List.length_set, hlen, hu, hv, hw, and_true]
    by_cases hxf : x ∈ f.vertices
    · have hcase : x = f.leaf₂ ∨ x = f.leaf₁ ∨ x = f.center := by
        simp only [Vizing.UFan.vertices, Finset.mem_insert, Finset.mem_singleton] at hxf
        rcases hxf with h1 | h2 | h3
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inl h3
      have hval : (if x = f.leaf₂ then id + 1 else if x = f.leaf₁ then id + 1
          else if x = f.center then id + 1 else inPhiL.getD x 0) = id + 1 := by
        rcases hcase with rfl | rfl | rfl <;> simp
      rw [hval]
      constructor
      · intro heq
        have hjid : j = id := by omega
        subst hjid
        exact ⟨Finset.mem_insert_self _ _, f, Finset.mem_insert_self _ _, hmap, hxf⟩
      · rintro ⟨hj, g, hg, hgm, hxg⟩
        rcases Finset.mem_insert.mp hg with rfl | hgΦ
        · rcases Finset.mem_insert.mp hj with rfl | hj'
          · rfl
          · obtain ⟨g', hg'Φ, hgm'⟩ := hI.id_mem j hj'
            rw [hgm, Option.some.injEq] at hgm'
            exact absurd (UFan3.ofUFan_injective hgm' ▸ hg'Φ) hf_not
        · exact absurd hxg (Finset.disjoint_left.mp (hdisj g hgΦ) hxf)
    · have hxu : x ≠ f.center := fun h => hxf (by simp [Vizing.UFan.vertices, h])
      have hxv : x ≠ f.leaf₁ := fun h => hxf (by simp [Vizing.UFan.vertices, h])
      have hxw : x ≠ f.leaf₂ := fun h => hxf (by simp [Vizing.UFan.vertices, h])
      simp only [hxw, hxv, hxu, ↓reduceIte, hI.inPhi_pos x hx j]
      constructor
      · rintro ⟨hj, g, hg, hgm, hxg⟩
        exact ⟨Finset.mem_insert_of_mem hj, g, Finset.mem_insert_of_mem hg, hgm, hxg⟩
      · rintro ⟨hj, g, hg, hgm, hxg⟩
        rcases Finset.mem_insert.mp hg with rfl | hgΦ
        · exact absurd hxg hxf
        · rcases Finset.mem_insert.mp hj with rfl | hj'
          · rw [hmap, Option.some.injEq] at hgm
            exact absurd (UFan3.ofUFan_injective hgm ▸ hgΦ) hf_not
          · exact ⟨hj', g, hgΦ, hgm, hxg⟩

/-- Removing a u-fan `f ∈ Φ` with ID `id ∈ phiIds` from `Phi3Inv`. -/
theorem Phi3Inv.erase_fan {m n : ℕ} {idMap : ℕ → Option (UFan3 ℕ ℕ)}
    {Φ : Finset (Vizing.UFan ℕ ℕ)} {phiIds : Finset ℕ} {inPhiL : List ℕ}
    (hI : Phi3Inv m n idMap Φ phiIds inPhiL) {id : ℕ} {f : Vizing.UFan ℕ ℕ}
    (hid : id ∈ phiIds) (hfΦ : f ∈ Φ) (hmap : idMap id = some (UFan3.ofUFan f))
    (hu : f.center < n) (hv : f.leaf₁ < n) (hw : f.leaf₂ < n) :
    Phi3Inv m n idMap (Φ.erase f) (phiIds.erase id)
      (((inPhiL.set f.center 0).set f.leaf₁ 0).set f.leaf₂ 0) := by
  have hlen := hI.inPhi_len
  refine ⟨Finset.Subset.trans (Finset.erase_subset _ _) hI.ids_sub, ?_, ?_, ?_, ?_, by simp [hlen],
    ?_, ?_⟩
  · intro x hx
    obtain ⟨hne, hx'⟩ := Finset.mem_erase.mp hx
    obtain ⟨g, hgΦ, hgm⟩ := hI.id_mem x hx'
    refine ⟨g, Finset.mem_erase.mpr
      ⟨fun hgf => hne (hI.id_inj x hx' id hid f (hgf ▸ hgm) hmap), hgΦ⟩, hgm⟩
  · intro g hg
    obtain ⟨hne, hgΦ⟩ := Finset.mem_erase.mp hg
    obtain ⟨j, hj, hjm⟩ := hI.fan_mem g hgΦ
    refine ⟨j, Finset.mem_erase.mpr ⟨fun hji => ?_, hj⟩, hjm⟩
    rw [hji, hmap, Option.some.injEq] at hjm
    exact hne (UFan3.ofUFan_injective hjm).symm
  · intro i₁ h₁ i₂ h₂ g hm₁ hm₂
    exact hI.id_inj i₁ (Finset.mem_of_mem_erase h₁) i₂ (Finset.mem_of_mem_erase h₂) g hm₁ hm₂
  · intro g₁ h₁ g₂ h₂ hne
    exact hI.disj g₁ (Finset.mem_of_mem_erase h₁) g₂ (Finset.mem_of_mem_erase h₂) hne
  · intro x hx
    rw [list_getD_set, list_getD_set, list_getD_set]
    simp only [List.length_set, hlen, hu, hv, hw, and_true]
    by_cases hxf : x ∈ f.vertices
    · have hcase : x = f.leaf₂ ∨ x = f.leaf₁ ∨ x = f.center := by
        simp only [Vizing.UFan.vertices, Finset.mem_insert, Finset.mem_singleton] at hxf
        rcases hxf with h1 | h2 | h3
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inl h3
      have hval : (if x = f.leaf₂ then 0 else if x = f.leaf₁ then 0
          else if x = f.center then 0 else inPhiL.getD x 0) = 0 := by
        rcases hcase with rfl | rfl | rfl <;> simp
      rw [hval]
      simp only [true_iff, EdgeGraph.mem_ufanVertices, not_exists, not_and]
      intro g hg hgx
      obtain ⟨hne, hgΦ⟩ := Finset.mem_erase.mp hg
      exact Finset.disjoint_left.mp (hI.disj f hfΦ g hgΦ hne.symm) hxf hgx
    · have hxu : x ≠ f.center := fun h => hxf (by simp [Vizing.UFan.vertices, h])
      have hxv : x ≠ f.leaf₁ := fun h => hxf (by simp [Vizing.UFan.vertices, h])
      have hxw : x ≠ f.leaf₂ := fun h => hxf (by simp [Vizing.UFan.vertices, h])
      simp only [hxw, hxv, hxu, ↓reduceIte, hI.inPhi_zero x hx, EdgeGraph.mem_ufanVertices,
        Finset.mem_erase]
      constructor
      · intro hnot ⟨g, ⟨_, hgΦ⟩, hgx⟩; exact hnot ⟨g, hgΦ, hgx⟩
      · intro hnot ⟨g, hgΦ, hgx⟩
        by_cases hgf : g = f
        · subst hgf; exact hxf hgx
        · exact hnot ⟨g, ⟨hgf, hgΦ⟩, hgx⟩
  · intro x hx j
    rw [list_getD_set, list_getD_set, list_getD_set]
    simp only [List.length_set, hlen, hu, hv, hw, and_true]
    by_cases hxf : x ∈ f.vertices
    · have hcase : x = f.leaf₂ ∨ x = f.leaf₁ ∨ x = f.center := by
        simp only [Vizing.UFan.vertices, Finset.mem_insert, Finset.mem_singleton] at hxf
        rcases hxf with h1 | h2 | h3
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inl h3
      have hval : (if x = f.leaf₂ then 0 else if x = f.leaf₁ then 0
          else if x = f.center then 0 else inPhiL.getD x 0) = 0 := by
        rcases hcase with rfl | rfl | rfl <;> simp
      rw [hval]
      simp only [Nat.zero_ne_add_one, false_iff, not_and, not_exists]
      intro _ g hg _ hgx
      obtain ⟨hne, hgΦ⟩ := Finset.mem_erase.mp hg
      exact Finset.disjoint_left.mp (hI.disj f hfΦ g hgΦ hne.symm) hxf hgx
    · have hxu : x ≠ f.center := fun h => hxf (by simp [Vizing.UFan.vertices, h])
      have hxv : x ≠ f.leaf₁ := fun h => hxf (by simp [Vizing.UFan.vertices, h])
      have hxw : x ≠ f.leaf₂ := fun h => hxf (by simp [Vizing.UFan.vertices, h])
      simp only [hxw, hxv, hxu, ↓reduceIte, hI.inPhi_pos x hx j, Finset.mem_erase]
      constructor
      · rintro ⟨hj, g, hgΦ, hgm, hxg⟩
        have hgf : g ≠ f := fun h => hxf (h ▸ hxg)
        have hji : j ≠ id := fun h => by
          rw [h, hmap, Option.some.injEq] at hgm
          exact hgf (UFan3.ofUFan_injective hgm).symm
        exact ⟨⟨hji, hj⟩, g, ⟨hgf, hgΦ⟩, hgm, hxg⟩
      · rintro ⟨⟨_, hj⟩, g, ⟨_, hgΦ⟩, hgm, hxg⟩
        exact ⟨hj, g, hgΦ, hgm, hxg⟩

/-- Bundled existential fields for `phi3DS`, avoiding nested `iSup` blowups in `sep` tactics. -/
structure Phi3Raw where
  phiIds : Finset ℕ
  inPhiL : List ℕ

/-- Separation-logic assertion for the vertex-disjoint subset `Φ` (`idxSet` + `inPhi`). -/
def phi3DS (w phiH inPhi m n : ℕ) (idMap : ℕ → Option (UFan3 ℕ ℕ))
    (Φ : Finset (Vizing.UFan ℕ ℕ)) : Assn :=
  ⨆ (raw : Phi3Raw),
    ⌜Phi3Inv m n idMap Φ raw.phiIds raw.inPhiL ∧ m < 2 ^ w⌝ *
    idxSet phiH m raw.phiIds * Assn.list inPhi raw.inPhiL

theorem phi3DS_eq (w phiH inPhi m n : ℕ) (idMap : ℕ → Option (UFan3 ℕ ℕ))
    (Φ : Finset (Vizing.UFan ℕ ℕ)) :
    phi3DS w phiH inPhi m n idMap Φ =
      ⨆ (phiIds : Finset ℕ) (inPhiL : List ℕ),
        ⌜Phi3Inv m n idMap Φ phiIds inPhiL ∧ m < 2 ^ w⌝ *
        idxSet phiH m phiIds * Assn.list inPhi inPhiL := by
  apply le_antisymm
  · unfold phi3DS
    refine Assn.iSup_le_iff'.mpr fun raw => ?_
    exact Assn.le_iSup_of raw.phiIds (Assn.le_iSup_of raw.inPhiL le_rfl)
  · refine Assn.iSup_le_iff'.mpr fun phiIds => Assn.iSup_le_iff'.mpr fun inPhiL => ?_
    exact Assn.le_iSup_of ⟨phiIds, inPhiL⟩ le_rfl

theorem phi3DS_intro {w phiH inPhi m n : ℕ} {idMap : ℕ → Option (UFan3 ℕ ℕ)}
    {Φ : Finset (Vizing.UFan ℕ ℕ)} {phiIds : Finset ℕ} {inPhiL : List ℕ}
    (hI : Phi3Inv m n idMap Φ phiIds inPhiL) (hm : m < 2 ^ w) :
    idxSet phiH m phiIds * Assn.list inPhi inPhiL ≤
      phi3DS w phiH inPhi m n idMap Φ * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of ⟨phiIds, inPhiL⟩ le_rfl)
  rw [Assn.pure_of_holds ⟨hI, hm⟩, one_mul]

theorem noDebt_phi3DS (w phiH inPhi m n : ℕ) (idMap : ℕ → Option (UFan3 ℕ ℕ))
    (Φ : Finset (Vizing.UFan ℕ ℕ)) : Assn.NoDebt (phi3DS w phiH inPhi m n idMap Φ) :=
  Assn.noDebt_iSup fun _ =>
    ((Assn.noDebt_pure _).mul (noDebt_idxSet _ _ _)).mul (Assn.noDebt_list _ _)

instance Affine.phi3DS {w phiH inPhi m n : ℕ} {idMap : ℕ → Option (UFan3 ℕ ℕ)}
    {Φ : Finset (Vizing.UFan ℕ ℕ)} : Affine (phi3DS w phiH inPhi m n idMap Φ) :=
  ⟨noDebt_phi3DS w phiH inPhi m n idMap Φ⟩

theorem WordFact.phi3DS {w phiH inPhi m n : ℕ} {idMap : ℕ → Option (UFan3 ℕ ℕ)}
    {Φ : Finset (Vizing.UFan ℕ ℕ)} :
    WordFact w (phi3DS w phiH inPhi m n idMap Φ)
      (m < 2 ^ w ∧ Φ.card ≤ m ∧ 1 < 2 ^ w ∧
       (∀ f₁ ∈ Φ, ∀ f₂ ∈ Φ, f₁ ≠ f₂ → Disjoint f₁.vertices f₂.vertices)) := by
  refine WordFact.iSup fun raw => ?_
  refine (((WordFact.pure _).mul (WordFact.idxSet phiH m raw.phiIds)).mul
    (WordFact.list inPhi raw.inPhiL)).mono ?_
  rintro ⟨⟨⟨hI, hm⟩, _, hle, _, _, h1⟩, _⟩
  exact ⟨hm, hI.card_eq ▸ hle, h1, hI.disj⟩

instance AtomWords.phi3DS {w phiH inPhi m n : ℕ} {idMap : ℕ → Option (UFan3 ℕ ℕ)}
    {Φ : Finset (Vizing.UFan ℕ ℕ)} :
    AtomWords w (phi3DS w phiH inPhi m n idMap Φ)
      (m < 2 ^ w ∧ Φ.card ≤ m ∧ 1 < 2 ^ w ∧
       (∀ f₁ ∈ Φ, ∀ f₂ ∈ Φ, f₁ ≠ f₂ → Disjoint f₁.vertices f₂.vertices)) :=
  ⟨WordFact.phi3DS⟩

/-- Transport `phi3DS` across any `idMap'` that agrees with `idMap` on all IDs mapped to `Φ`. -/
theorem phi3DS_of_idMap_agree {w phiH inPhi m n : ℕ}
    {idMap idMap' : ℕ → Option (UFan3 ℕ ℕ)} {Φ : Finset (Vizing.UFan ℕ ℕ)}
    (hagree : ∀ id f, f ∈ Φ → idMap id = some (UFan3.ofUFan f) →
      idMap' id = some (UFan3.ofUFan f)) :
    phi3DS w phiH inPhi m n idMap Φ ≤ phi3DS w phiH inPhi m n idMap' Φ * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  unfold phi3DS
  refine Assn.iSup_le_iff'.mpr fun raw => ?_
  refine le_trans ?_ (Assn.le_iSup_of raw le_rfl)
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨hI, hm⟩ => ?_
  have hI' : Phi3Inv m n idMap' Φ raw.phiIds raw.inPhiL := hI.of_idMap_agree fun id hid => by
    obtain ⟨f, hfΦ, hfm⟩ := hI.id_mem id hid
    rw [hfm]; exact hagree id f hfΦ hfm
  rw [Assn.pure_of_holds ⟨hI', hm⟩, one_mul]

/-- Empty `phi3DS` from an empty `idxSet` and zeroed `inPhi` (`Assn.free inPhi n`). -/
theorem phi3DS_empty_of_free {w phiH inPhi m n : ℕ} {idMap : ℕ → Option (UFan3 ℕ ℕ)}
    (hm : m < 2 ^ w) :
    idxSet phiH m ∅ * Assn.free inPhi n ≤ phi3DS w phiH inPhi m n idMap ∅ * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of ⟨∅, List.replicate n 0⟩ le_rfl)
  rw [Assn.pure_of_holds ⟨Phi3Inv.empty m n idMap, hm⟩, one_mul]; rfl

/-- Empty `phi3DS` unpacks directly to `idxSet phiH m ∅ * Assn.free inPhi n` (zero scan needed). -/
theorem phi3DS_empty_to_free (w phiH inPhi m n : ℕ) (idMap : ℕ → Option (UFan3 ℕ ℕ)) :
    phi3DS w phiH inPhi m n idMap ∅ ≤ idxSet phiH m ∅ * Assn.free inPhi n * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  unfold phi3DS
  refine Assn.iSup_le_iff'.mpr fun raw => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨hI, _⟩ => ?_
  obtain ⟨hids, hin⟩ := hI.inPhi_eq_zero_of_empty
  rw [hids, hin, Assn.free]

/-! ### `phi3Size`, `phi3GetFirst`, `phi3Insert`, `phi3Remove`, `phi3LookupVert`, `phi3CheckDisj3` -/

/-- Return `|Φ|` from `phi3DS` in `O(1)` time. -/
wram_def phi3Size (fIdxSize : ℕ) (phiH) {
  sz := fIdxSize(phiH)
  return sz
}

def phi3SizeSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × (ℕ → Option (UFan3 ℕ ℕ)) × Finset (Vizing.UFan ℕ ℕ)) where
  pre := fun (inPhi, m, n, idMap, Φ) args => ⨆ (phiH : ℕ),
    ⌜args = [phiH]⌝ * phi3DS w phiH inPhi m n idMap Φ
  post := fun (inPhi, m, n, idMap, Φ) args r => ⨆ (phiH : ℕ),
    ⌜args = [phiH] ∧ r = Φ.card⌝ * phi3DS w phiH inPhi m n idMap Φ

theorem phi3Size_meetsPriv {w : ℕ} {p : Program} {f fIdxSize : ℕ}
    (hp : p.procs[f]? = some (phi3Size fIdxSize))
    (hIdxSize : MeetsPriv w p fIdxSize (idxSetSizeSpec.withCost fun _ _ => 10)) :
    MeetsPriv w p f ((phi3SizeSpec w).withCost fun _ _ => 25) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxSize' := hIdxSize isPriv
  sep_enter ⟨inPhi, m, n, idMap, Φ⟩
  sep_apply phi3DS_eq w phiH inPhi m n idMap Φ
  have hI : Phi3Inv m n idMap Φ phiIds inPhiL := h
  have hm : m < 2 ^ w := h_1
  have hcard := hI.card_eq
  sep_step from (m, phiIds)
  sep_apply phi3DS_intro hI hm
  sep_run

/-- Return the ID of an active u-fan in non-empty `Φ` (index `0` of `phiSet`) in `O(1)` time. -/
wram_def phi3GetFirst (fIdxGet : ℕ) (phiH) {
  id := fIdxGet(phiH, 0)
  return id
}

def phi3GetFirstSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × (ℕ → Option (UFan3 ℕ ℕ)) × Finset (Vizing.UFan ℕ ℕ)) where
  pre := fun (inPhi, m, n, idMap, Φ) args => ⨆ (phiH : ℕ),
    ⌜args = [phiH] ∧ Φ.Nonempty⌝ * phi3DS w phiH inPhi m n idMap Φ
  post := fun (inPhi, m, n, idMap, Φ) args id => ⨆ (phiH : ℕ),
    ⌜args = [phiH] ∧ id < m ∧ ∃ fan ∈ Φ, idMap id = some (UFan3.ofUFan fan)⌝ *
    phi3DS w phiH inPhi m n idMap Φ

theorem phi3GetFirst_meetsPriv {w : ℕ} {p : Program} {f fIdxGet : ℕ}
    (hp : p.procs[f]? = some (phi3GetFirst fIdxGet))
    (hIdxGet : MeetsPriv w p fIdxGet (idxSetGetSpec.withCost fun _ _ => 14)) :
    MeetsPriv w p f ((phi3GetFirstSpec w).withCost fun _ _ => 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxGet' := hIdxGet isPriv
  sep_enter ⟨inPhi, m, n, idMap, Φ⟩ with hne
  sep_apply phi3DS_eq w phiH inPhi m n idMap Φ
  have hI : Phi3Inv m n idMap Φ phiIds inPhiL := h
  have hm : m < 2 ^ w := h_1
  have hpos : 0 < phiIds.card := by rw [hI.card_eq]; exact Finset.card_pos.mpr hne
  sep_step from (m, phiIds) with hid_mem
  have hid_lt : id < m := Finset.mem_range.mp (hI.ids_sub hid_mem)
  obtain ⟨fan, hfanΦ, hfanMap⟩ := hI.id_mem id hid_mem
  sep_apply phi3DS_intro hI hm
  sep_run
  exact ⟨fan, hfanΦ, hfanMap⟩

/-- Insert u-fan `(u, v, wv)` with live ID `id` into `phi3DS` in `O(1)` time. -/
wram_def phi3Insert (fIdxIns : ℕ) (phiH, inPhi, id, u, v, wv) {
  r := fIdxIns(phiH, id)
  val := id + 1
  mem[inPhi + u] := val
  mem[inPhi + v] := val
  mem[inPhi + wv] := val
  return 0
}

def phi3InsertSpec (w : ℕ) :
    Spec (ℕ × ℕ × (ℕ → Option (UFan3 ℕ ℕ)) × Finset (Vizing.UFan ℕ ℕ) × Vizing.UFan ℕ ℕ) where
  pre := fun (m, n, idMap, Φ, fan) args => ⨆ (phiH : ℕ) (inPhi : ℕ) (id : ℕ),
    ⌜args = [phiH, inPhi, id, fan.center, fan.leaf₁, fan.leaf₂] ∧
      id < m ∧ idMap id = some (UFan3.ofUFan fan) ∧
      fan.center < n ∧ fan.leaf₁ < n ∧ fan.leaf₂ < n ∧
      (∀ g ∈ Φ, Disjoint fan.vertices g.vertices)⌝ *
    phi3DS w phiH inPhi m n idMap Φ
  post := fun (m, n, idMap, Φ, fan) args r => ⨆ (phiH : ℕ) (inPhi : ℕ) (id : ℕ),
    ⌜args = [phiH, inPhi, id, fan.center, fan.leaf₁, fan.leaf₂] ∧ r = 0⌝ *
    phi3DS w phiH inPhi m n idMap (insert fan Φ)

theorem phi3Insert_meetsPriv {w : ℕ} {p : Program} {f fIdxIns : ℕ}
    (hp : p.procs[f]? = some (phi3Insert fIdxIns))
    (hIdxIns : MeetsPriv w p fIdxIns (idxSetInsertSpec.withCost fun _ _ => 55)) :
    MeetsPriv w p f ((phi3InsertSpec w).withCost fun _ _ => 110) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxIns' := hIdxIns isPriv
  sep_enter ⟨m, n, idMap, Φ, fan⟩ with hid hmap hu hv hwv hdisj
  sep_words
  sep_apply phi3DS_eq w phiH inPhi m n idMap Φ
  have hI : Phi3Inv m n idMap Φ phiIds inPhiL := h
  have hm : m < 2 ^ w := h_1
  have hlen := hI.inPhi_len
  have hI' := hI.insert_fan hid hmap hu hv hwv hdisj
  sep_step from (m, phiIds)
  sep_step
  sep_step; sep_step; sep_step
  sep_apply phi3DS_intro hI' hm
  sep_run

/-- Remove u-fan `(u, v, wv)` with ID `id` from `phi3DS` in `O(1)` time. -/
wram_def phi3Remove (fIdxDel : ℕ) (phiH, inPhi, id, u, v, wv) {
  r := fIdxDel(phiH, id)
  mem[inPhi + u] := 0
  mem[inPhi + v] := 0
  mem[inPhi + wv] := 0
  return 0
}

def phi3RemoveSpec (w : ℕ) :
    Spec (ℕ × ℕ × (ℕ → Option (UFan3 ℕ ℕ)) × Finset (Vizing.UFan ℕ ℕ) × Vizing.UFan ℕ ℕ) where
  pre := fun (m, n, idMap, Φ, fan) args => ⨆ (phiH : ℕ) (inPhi : ℕ) (id : ℕ),
    ⌜args = [phiH, inPhi, id, fan.center, fan.leaf₁, fan.leaf₂] ∧
      fan ∈ Φ ∧ idMap id = some (UFan3.ofUFan fan) ∧
      fan.center < n ∧ fan.leaf₁ < n ∧ fan.leaf₂ < n ∧
      (∀ id₁ id₂ g, idMap id₁ = some g → idMap id₂ = some g → id₁ = id₂)⌝ *
    phi3DS w phiH inPhi m n idMap Φ
  post := fun (m, n, idMap, Φ, fan) args r => ⨆ (phiH : ℕ) (inPhi : ℕ) (id : ℕ),
    ⌜args = [phiH, inPhi, id, fan.center, fan.leaf₁, fan.leaf₂] ∧ r = 0⌝ *
    phi3DS w phiH inPhi m n idMap (Φ.erase fan)

theorem phi3Remove_meetsPriv {w : ℕ} {p : Program} {f fIdxDel : ℕ}
    (hp : p.procs[f]? = some (phi3Remove fIdxDel))
    (hIdxDel : MeetsPriv w p fIdxDel (idxSetDeleteSpec.withCost fun _ _ => 100)) :
    MeetsPriv w p f ((phi3RemoveSpec w).withCost fun _ _ => 150) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxDel' := hIdxDel isPriv
  sep_enter ⟨m, n, idMap, Φ, fan⟩ with hfanΦ hmap hu hv hwv hinj
  sep_words
  sep_apply phi3DS_eq w phiH inPhi m n idMap Φ
  have hI : Phi3Inv m n idMap Φ phiIds inPhiL := h
  have hm : m < 2 ^ w := h_1
  have hlen := hI.inPhi_len
  obtain ⟨id', hid', hmap'⟩ := hI.fan_mem fan hfanΦ
  have hid_eq : id = id' := hinj id id' (UFan3.ofUFan fan) hmap hmap'
  have hid_mem : id ∈ phiIds := hid_eq ▸ hid'
  have hI' := hI.erase_fan hid_mem hfanΦ hmap hu hv hwv
  sep_step from (m, phiIds)
  sep_step; sep_step; sep_step
  sep_apply phi3DS_intro hI' hm
  sep_run

/-- Query `inPhi[z]` in `O(1)` time: returns `0` iff `z ∉ ufanVertices Φ`, and `id + 1` iff
`id` is the unique live ID of the u-fan in `Φ` containing `z`. -/
wram_def phi3LookupVert (inPhi, z) {
  r := mem[inPhi + z]
  return r
}

def phi3LookupVertSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × (ℕ → Option (UFan3 ℕ ℕ)) × Finset (Vizing.UFan ℕ ℕ)) where
  pre := fun (phiH, m, n, idMap, Φ) args => ⨆ (inPhi : ℕ) (z : ℕ),
    ⌜args = [inPhi, z] ∧ z < n⌝ * phi3DS w phiH inPhi m n idMap Φ
  post := fun (phiH, m, n, idMap, Φ) args r => ⨆ (inPhi : ℕ) (z : ℕ),
    ⌜args = [inPhi, z] ∧
      (r = 0 ↔ z ∉ ufanVertices Φ) ∧
      (0 < r → r - 1 < m ∧ ∃ fan ∈ Φ, idMap (r - 1) = some (UFan3.ofUFan fan) ∧ z ∈ fan.vertices)⌝ *
    phi3DS w phiH inPhi m n idMap Φ

theorem phi3LookupVert_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some phi3LookupVert) :
    MeetsPriv w p f ((phi3LookupVertSpec w).withCost fun _ _ => 20) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨phiH, m, n, idMap, Φ⟩ with hz
  sep_words
  sep_apply phi3DS_eq w phiH inPhi m n idMap Φ
  have hI : Phi3Inv m n idMap Φ phiIds inPhiL := h
  have hm : m < 2 ^ w := h_1
  have hlen := hI.inPhi_len
  have h0 : inPhiL[z]'(by omega) = 0 ↔ z ∉ ufanVertices Φ := by
    have := hI.inPhi_zero z hz; rwa [List.getD_eq_getElem _ _ (by omega)] at this
  have hpos : 0 < inPhiL[z]'(by omega) →
      inPhiL[z]'(by omega) - 1 < m ∧
      ∃ fan ∈ Φ, idMap (inPhiL[z]'(by omega) - 1) = some (UFan3.ofUFan fan) ∧ z ∈ fan.vertices := by
    intro hp_z
    have heq : inPhiL.getD z 0 = (inPhiL[z]'(by omega) - 1) + 1 := by
      rw [List.getD_eq_getElem _ _ (by omega)]; omega
    obtain ⟨hid, fan, hfanΦ, hmap, hzf⟩ := (hI.inPhi_pos z hz _).mp heq
    exact ⟨Finset.mem_range.mp (hI.ids_sub hid), fan, hfanΦ, hmap, hzf⟩
  sep_step
  sep_apply phi3DS_intro hI hm
  sep_run

/-- Test whether `{u, v, wv}` is disjoint from `ufanVertices Φ` in `O(1)` time.
Returns `1` iff all three entries of `inPhi` are `0`, else `0`. -/
wram_def phi3CheckDisj3 (inPhi, u, v, wv) {
  if 0 < mem[inPhi + u] { return 0 }
  if 0 < mem[inPhi + v] { return 0 }
  if 0 < mem[inPhi + wv] { return 0 }
  return 1
}

def phi3CheckDisj3Spec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × (ℕ → Option (UFan3 ℕ ℕ)) × Finset (Vizing.UFan ℕ ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (phiH, m, n, idMap, Φ, u, v, wv) args => ⨆ (inPhi : ℕ),
    ⌜args = [inPhi, u, v, wv] ∧ u < n ∧ v < n ∧ wv < n ∧ 1 < 2 ^ w⌝ *
    phi3DS w phiH inPhi m n idMap Φ
  post := fun (phiH, m, n, idMap, Φ, u, v, wv) args r => ⨆ (inPhi : ℕ),
    ⌜args = [inPhi, u, v, wv] ∧
      (r = 1 ↔ Disjoint ({u, v, wv} : Finset ℕ) (ufanVertices Φ)) ∧
      (r = 0 ∨ r = 1)⌝ *
    phi3DS w phiH inPhi m n idMap Φ

theorem phi3CheckDisj3_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some phi3CheckDisj3) :
    MeetsPriv w p f ((phi3CheckDisj3Spec w).withCost fun _ _ => 50) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨phiH, m, n, idMap, Φ, u, v, wv⟩ with hu hv hwv hw1
  sep_words
  sep_apply phi3DS_eq w phiH inPhi m n idMap Φ
  have hI : Phi3Inv m n idMap Φ phiIds inPhiL := h
  have hm : m < 2 ^ w := h_1
  have hlen := hI.inPhi_len
  have hmem_iff : ∀ x (hx : x < n), inPhiL[x]'(by omega) = 0 ↔ x ∉ ufanVertices Φ := fun x hx => by
    have := hI.inPhi_zero x hx
    rwa [List.getD_eq_getElem _ _ (by omega)] at this
  have hdisj_iff : Disjoint ({u, v, wv} : Finset ℕ) (ufanVertices Φ) ↔
      u ∉ ufanVertices Φ ∧ v ∉ ufanVertices Φ ∧ wv ∉ ufanVertices Φ := by
    simp [Finset.disjoint_left]
  sep_step
  · sep_apply phi3DS_intro hI hm; sep_run
    rw [hdisj_iff]; exact ⟨by omega, fun hall => absurd ((hmem_iff u hu).mpr hall.1) (by omega)⟩
  sep_step; sep_step
  · sep_apply phi3DS_intro hI hm; sep_run
    rw [hdisj_iff]; exact ⟨by omega, fun hall => absurd ((hmem_iff v hv).mpr hall.2.1) (by omega)⟩
  sep_step; sep_step
  · sep_apply phi3DS_intro hI hm; sep_run
    rw [hdisj_iff]; exact ⟨by omega, fun hall => absurd ((hmem_iff wv hwv).mpr hall.2.2) (by omega)⟩
  sep_step
  sep_apply phi3DS_intro hI hm
  sep_run
  rw [hdisj_iff]
  exact ⟨fun _ => ⟨(hmem_iff u hu).mp (by omega), (hmem_iff v hv).mp (by omega),
    (hmem_iff wv hwv).mp (by omega)⟩, fun _ => rfl⟩

end VizingDet.Prog
