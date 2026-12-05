module

public import VizingDet.ColorSmall.Model
public import VizingDet.Prog.ColorSmall.Phi3DS
public import VizingDet.Sec8.UFan3Ops

/-!
# Greedy maximal vertex-disjoint subset `Φ₀` of type `{α, β}` (Item 2 of `Color-Small`)

Implements and verifies Item 2 of `Color-Small`: scanning the copied live slot IDs
`idBuf[0 .. |U| - 1]`, filtering to u-fans of type `{α, β}`, greedily extracting a maximal
pairwise vertex-disjoint subset `Φ₀` directly into `phi3DS` (`phiH, inPhi`), and zeroing
`idBuf[0 .. |U| - 1]` back to `Assn.free` in `O(|U| + 1)` time (`MeetsPriv`, zero dictionary
calls):

* `primedListOfIds`, `greedyFold`, `greedyPrefix`, `listFirstPick`: pure model of the list-order
  greedy extraction and its agreement with `VizingDet.greedyVertexDisjoint` for any `pickFan`
  matching `listFirstPick` outside subsets of `Φ₀` (`greedyFold_eq_greedyVertexDisjoint`,
  `greedyPrefix_eq_greedyVertexDisjoint`).
* `csTypeMatches (cu, cv, alpha, beta)` (`MeetsPriv`, cost `35`): tests
  `(cu = alpha ∧ cv = beta) ∨ (cu = beta ∧ cv = alpha)`.
* `csBuildGreedyPhi (fReadRec fTypeMatch fCheckDisj fPhiIns) (uH, idBuf, sz, alpha, beta, phiH,
  inPhi, recBuf)` (`MeetsPriv`, cost `440 * |U| + 50`): builds `phi3DS ... Φ₀` from empty
  `phi3DS ... ∅` and zeroes `idBuf` back to `Assn.free idBuf |U|`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 Vizing.EdgeGraph VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Pure model of list-order greedy vertex-disjoint extraction -/

/-- The list of `{α, β}`-primed `Vizing.UFan`s appearing in slot-ID order `l`. -/
def primedListOfIds (idMap : ℕ → Option (UFan3 ℕ ℕ)) (α β : ℕ) (l : List ℕ) :
    List (Vizing.UFan ℕ ℕ) :=
  l.filterMap fun id =>
    match idMap id with
    | some f =>
        if (f.colorCenter = α ∧ f.colorLeaf₁ = β) ∨ (f.colorCenter = β ∧ f.colorLeaf₁ = α)
        then some f.toUFan else none
    | none => none

/-- Greedy vertex-disjoint accumulation over a list of u-fans. -/
def greedyFold (acc : Finset (Vizing.UFan ℕ ℕ)) :
    List (Vizing.UFan ℕ ℕ) → Finset (Vizing.UFan ℕ ℕ)
  | [] => acc
  | f :: rest =>
      if Disjoint f.vertices (ufanVertices acc) then
        greedyFold (insert f acc) rest
      else
        greedyFold acc rest

/-- Greedy vertex-disjoint subset after scanning the first `i` entries of `l`. -/
def greedyPrefix (idMap : ℕ → Option (UFan3 ℕ ℕ)) (α β : ℕ) (l : List ℕ) (i : ℕ) :
    Finset (Vizing.UFan ℕ ℕ) :=
  greedyFold ∅ (primedListOfIds idMap α β (l.take i))

theorem greedyFold_append (acc : Finset (Vizing.UFan ℕ ℕ))
    (xs ys : List (Vizing.UFan ℕ ℕ)) :
    greedyFold acc (xs ++ ys) = greedyFold (greedyFold acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.cons_append, greedyFold]
    split_ifs <;> exact ih _

theorem greedyFold_subset_acc_union (acc : Finset (Vizing.UFan ℕ ℕ))
    (xs : List (Vizing.UFan ℕ ℕ)) :
    greedyFold acc xs ⊆ acc ∪ xs.toFinset := by
  induction xs generalizing acc with
  | nil => simp [greedyFold]
  | cons f rest ih =>
    simp only [greedyFold, List.toFinset_cons]
    split_ifs
    · refine (ih (insert f acc)).trans ?_
      intro g hg
      simp only [Finset.mem_union, Finset.mem_insert] at hg ⊢
      rcases hg with (rfl | hg) | hg
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hg
      · exact Or.inr (Or.inr hg)
    · refine (ih acc).trans ?_
      intro g hg
      simp only [Finset.mem_union, Finset.mem_insert] at hg ⊢
      rcases hg with hg | hg
      · exact Or.inl hg
      · exact Or.inr (Or.inr hg)

theorem subset_greedyFold (acc : Finset (Vizing.UFan ℕ ℕ)) (xs : List (Vizing.UFan ℕ ℕ)) :
    acc ⊆ greedyFold acc xs := by
  induction xs generalizing acc with
  | nil => exact Finset.Subset.refl _
  | cons f rest ih =>
    simp only [greedyFold]
    split_ifs
    · exact (Finset.subset_insert f acc).trans (ih (insert f acc))
    · exact ih acc

theorem greedyFold_pairwise_disjoint {acc : Finset (Vizing.UFan ℕ ℕ)}
    (hacc : ∀ f₁ ∈ acc, ∀ f₂ ∈ acc, f₁ ≠ f₂ → Disjoint f₁.vertices f₂.vertices)
    (xs : List (Vizing.UFan ℕ ℕ)) :
    ∀ f₁ ∈ greedyFold acc xs, ∀ f₂ ∈ greedyFold acc xs, f₁ ≠ f₂ →
      Disjoint f₁.vertices f₂.vertices := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons f rest ih =>
    simp only [greedyFold]
    split_ifs with hd
    · refine ih (fun f₁ hf₁ f₂ hf₂ hne => ?_)
      rcases Finset.mem_insert.mp hf₁ with rfl | hf₁' <;>
      rcases Finset.mem_insert.mp hf₂ with rfl | hf₂'
      · exact absurd rfl hne
      · exact Finset.disjoint_left.mpr fun x hxf hxf₂ =>
          Finset.disjoint_left.mp hd hxf (mem_ufanVertices.mpr ⟨f₂, hf₂', hxf₂⟩)
      · exact Finset.disjoint_left.mpr fun x hxf₁ hxf =>
          Finset.disjoint_left.mp hd hxf (mem_ufanVertices.mpr ⟨f₁, hf₁', hxf₁⟩)
      · exact hacc f₁ hf₁' f₂ hf₂' hne
    · exact ih hacc

theorem greedyFold_mem_drop_disjoint {acc : Finset (Vizing.UFan ℕ ℕ)}
    {xs : List (Vizing.UFan ℕ ℕ)} {g : Vizing.UFan ℕ ℕ}
    (hg : g ∈ greedyFold acc xs) (hg_not : g ∉ acc) :
    g ∈ xs ∧ Disjoint g.vertices (ufanVertices acc) := by
  induction xs generalizing acc with
  | nil => exact absurd hg hg_not
  | cons f rest ih =>
    simp only [greedyFold] at hg
    split_ifs at hg with hd
    · by_cases hgf : g = f
      · subst hgf; exact ⟨List.mem_cons_self .., hd⟩
      · have hg_not' : g ∉ insert f acc := by simp [hgf, hg_not]
        obtain ⟨hmem, hdisj⟩ := ih hg hg_not'
        refine ⟨List.mem_cons_of_mem f hmem, ?_⟩
        exact Finset.disjoint_left.mpr fun x hxg hxacc =>
          Finset.disjoint_left.mp hdisj hxg (by
            obtain ⟨h, hh, hxh⟩ := mem_ufanVertices.mp hxacc
            exact mem_ufanVertices.mpr ⟨h, Finset.mem_insert_of_mem hh, hxh⟩)
    · obtain ⟨hmem, hdisj⟩ := ih hg hg_not
      exact ⟨List.mem_cons_of_mem f hmem, hdisj⟩

theorem greedyPrefix_zero (idMap : ℕ → Option (UFan3 ℕ ℕ)) (α β : ℕ) (l : List ℕ) :
    greedyPrefix idMap α β l 0 = ∅ := rfl

theorem greedyPrefix_succ {idMap : ℕ → Option (UFan3 ℕ ℕ)} {α β : ℕ} {l : List ℕ}
    {i : ℕ} (hi : i < l.length) {fan : UFan3 ℕ ℕ} (hslot : idMap l[i] = some fan) :
    greedyPrefix idMap α β l (i + 1) =
      if (fan.colorCenter = α ∧ fan.colorLeaf₁ = β) ∨ (fan.colorCenter = β ∧ fan.colorLeaf₁ = α)
      then
        if Disjoint fan.toUFan.vertices (ufanVertices (greedyPrefix idMap α β l i)) then
          insert fan.toUFan (greedyPrefix idMap α β l i)
        else
          greedyPrefix idMap α β l i
      else
        greedyPrefix idMap α β l i := by
  unfold greedyPrefix primedListOfIds
  rw [List.take_succ_eq_append_getElem hi, List.filterMap_append, greedyFold_append]
  simp only [List.filterMap_cons, List.filterMap_nil, hslot]
  by_cases h1 : (fan.colorCenter = α ∧ fan.colorLeaf₁ = β) ∨ (fan.colorCenter = β ∧ fan.colorLeaf₁ = α)
  · simp only [h1, ↓reduceIte, greedyFold]
  · simp only [h1, ↓reduceIte, greedyFold]

/-! ### Agreement with `VizingDet.greedyVertexDisjoint` -/

/-- Deterministic picker returning the first element of `xs` belonging to `S` (or `defaultPickElem`
if `S` contains no element of `xs`). -/
noncomputable def listFirstPick (xs : List (Vizing.UFan ℕ ℕ))
    (S : Finset (Vizing.UFan ℕ ℕ)) (hne : S.Nonempty) : Vizing.UFan ℕ ℕ :=
  match xs.find? (fun f => decide (f ∈ S)) with
  | some f => f
  | none => defaultPickElem S hne

theorem listFirstPick_mem (xs : List (Vizing.UFan ℕ ℕ))
    (S : Finset (Vizing.UFan ℕ ℕ)) (hne : S.Nonempty) :
    listFirstPick xs S hne ∈ S := by
  unfold listFirstPick
  cases h : xs.find? (fun f => decide (f ∈ S)) with
  | none => exact defaultPickElem_mem S hne
  | some f =>
    have hf := List.find?_some h
    simpa using hf

/-- Any `pickFan` returns `rem` unchanged when `rem` is already pairwise vertex-disjoint. -/
theorem greedyVertexDisjoint_of_pairwise_disjoint
    (pickFan : (S : Finset (Vizing.UFan ℕ ℕ)) → S.Nonempty → Vizing.UFan ℕ ℕ)
    (hpick : ∀ S hS, pickFan S hS ∈ S)
    {rem : Finset (Vizing.UFan ℕ ℕ)}
    (hdisj : ∀ f₁ ∈ rem, ∀ f₂ ∈ rem, f₁ ≠ f₂ → Disjoint f₁.vertices f₂.vertices) :
    greedyVertexDisjoint pickFan hpick rem = rem := by
  unfold greedyVertexDisjoint
  split_ifs with hne
  · let f := pickFan rem hne
    have hf : f ∈ rem := hpick rem hne
    have hfilt : rem.filter (fun g => Disjoint g.vertices f.vertices) = rem.erase f := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hg, hd⟩
        refine ⟨fun hgf => ?_, hg⟩
        subst hgf
        exact Finset.disjoint_left.mp hd
          (by simp [Vizing.UFan.vertices] : f.center ∈ f.vertices) (by simp [Vizing.UFan.vertices])
      · rintro ⟨hne', hg⟩
        exact ⟨hg, hdisj g hg f hf hne'⟩
    have _hlt : (rem.filter fun g => Disjoint g.vertices f.vertices).card < rem.card :=
      card_filter_disjoint_vertices_lt hf
    have hdisj' : ∀ f₁ ∈ rem.filter (fun g => Disjoint g.vertices f.vertices),
        ∀ f₂ ∈ rem.filter (fun g => Disjoint g.vertices f.vertices),
          f₁ ≠ f₂ → Disjoint f₁.vertices f₂.vertices :=
      fun f₁ h₁ f₂ h₂ hne' => hdisj f₁ (Finset.mem_filter.mp h₁).1 f₂ (Finset.mem_filter.mp h₂).1 hne'
    dsimp only
    rw [greedyVertexDisjoint_of_pairwise_disjoint pickFan hpick hdisj', hfilt,
      Finset.insert_erase hf]
  · exact (Finset.not_nonempty_iff_eq_empty.mp hne).symm
termination_by rem.card

/-- Helper: if `xs.find? p = some f`, then `f = xs[j]` for some `j < xs.length` with `p xs[j] = true`
and `p xs[i] = false` for all `i < j`. -/
private theorem list_find?_eq_some_idx {α : Type*} {xs : List α} {p : α → Bool} {f : α}
    (h : xs.find? p = some f) :
    ∃ (j : ℕ) (hj : j < xs.length), xs[j] = f ∧ p xs[j] = true ∧ ∀ i (hi : i < j), p xs[i] = false := by
  induction xs with
  | nil => simp at h
  | cons a tl ih =>
    simp only [List.find?_cons] at h
    cases hpa : p a with
    | true =>
      rw [hpa] at h; cases h
      exact ⟨0, Nat.zero_lt_succ _, rfl, hpa, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | false =>
      rw [hpa] at h
      obtain ⟨j, hj, hget, hpj, hprev⟩ := ih h
      refine ⟨j + 1, Nat.succ_lt_succ hj, hget, hpj, fun i hi => ?_⟩
      cases i with
      | zero => exact hpa
      | succ i' => exact hprev i' (Nat.lt_of_succ_lt_succ hi)

/-- Core suffix induction connecting `greedyFold ∅ xs` to `greedyVertexDisjoint pickFan hpick xs.toFinset`
for ANY `pickFan` that agrees with `listFirstPick xs` on sets not contained in `greedyFold ∅ xs`. -/
private theorem greedyFold_suffix_eq
    {xs : List (Vizing.UFan ℕ ℕ)} (hnd : xs.Nodup)
    (pickFan : (S : Finset (Vizing.UFan ℕ ℕ)) → S.Nonempty → Vizing.UFan ℕ ℕ)
    (hpick : ∀ S hS, pickFan S hS ∈ S)
    (hagree : ∀ S hS, ¬ S ⊆ greedyFold ∅ xs → pickFan S hS = listFirstPick xs S hS) :
    ∀ (n k : ℕ), k ≤ xs.length →
      let acc := greedyFold ∅ (xs.take k)
      let rem := (xs.drop k).toFinset.filter (fun g => Disjoint g.vertices (ufanVertices acc))
      rem.card ≤ n →
      greedyFold ∅ xs = acc ∪ greedyVertexDisjoint pickFan hpick rem := by
  intro n
  induction n with
  | zero =>
    intro k hk acc rem hcard
    have hrem_empty : rem = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hsub_Φ : rem ⊆ greedyFold ∅ xs := by rw [hrem_empty]; exact Finset.empty_subset _
    rw [hrem_empty, show greedyVertexDisjoint pickFan hpick ∅ = ∅ by unfold greedyVertexDisjoint; simp,
      Finset.union_empty]
    have hacc_sub : acc ⊆ greedyFold ∅ xs := by
      rw [← List.take_append_drop k xs, greedyFold_append]
      exact subset_greedyFold _ _
    refine Finset.Subset.antisymm ?_ hacc_sub
    intro g hg
    by_contra hg_not
    rw [← List.take_append_drop k xs, greedyFold_append] at hg
    obtain ⟨hg_drop, hg_disj⟩ := greedyFold_mem_drop_disjoint hg hg_not
    have hg_rem : g ∈ rem := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg_drop, hg_disj⟩
    rw [hrem_empty] at hg_rem
    exact Finset.notMem_empty g hg_rem
  | succ n ih =>
    intro k hk acc rem hcard
    have hΦ_disj : ∀ f₁ ∈ greedyFold ∅ xs, ∀ f₂ ∈ greedyFold ∅ xs, f₁ ≠ f₂ →
        Disjoint f₁.vertices f₂.vertices :=
      greedyFold_pairwise_disjoint (fun _ h => absurd h (Finset.notMem_empty _)) xs
    have hΦ_split : greedyFold ∅ xs = greedyFold acc (xs.drop k) := by
      calc greedyFold ∅ xs
          = greedyFold ∅ (xs.take k ++ xs.drop k) := by rw [List.take_append_drop]
        _ = greedyFold acc (xs.drop k) := greedyFold_append ∅ (xs.take k) (xs.drop k)
    by_cases hsub : rem ⊆ greedyFold ∅ xs
    · -- `rem ⊆ Φ₀`: `rem` is already pairwise vertex-disjoint, so `greedyVertexDisjoint = rem`
      have hrem_disj : ∀ f₁ ∈ rem, ∀ f₂ ∈ rem, f₁ ≠ f₂ → Disjoint f₁.vertices f₂.vertices :=
        fun f₁ h₁ f₂ h₂ hne => hΦ_disj f₁ (hsub h₁) f₂ (hsub h₂) hne
      rw [greedyVertexDisjoint_of_pairwise_disjoint pickFan hpick hrem_disj]
      refine Finset.Subset.antisymm ?_ (Finset.union_subset (hΦ_split ▸ subset_greedyFold _ _) hsub)
      intro g hg
      by_cases hga : g ∈ acc
      · exact Finset.mem_union_left _ hga
      · rw [hΦ_split] at hg
        obtain ⟨hg_drop, hg_disj⟩ := greedyFold_mem_drop_disjoint hg hga
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg_drop, hg_disj⟩)
    · -- `¬ rem ⊆ Φ₀`: `pickFan rem` equals `listFirstPick xs rem`, which picks `xs[j]` for minimal `j ≥ k`
      have hne : rem.Nonempty := by
        by_contra hemp
        exact hsub (by rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; exact Finset.empty_subset _)
      have hrem_sub_xs : rem ⊆ xs.toFinset := fun g hg =>
        List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp (Finset.mem_filter.mp hg).1))
      have hfind_isSome : (xs.find? (fun f => decide (f ∈ rem))).isSome := by
        obtain ⟨g, hg⟩ := hne
        rw [List.find?_isSome]
        exact ⟨g, List.mem_toFinset.mp (hrem_sub_xs hg), by simp [hg]⟩
      obtain ⟨f, hfind⟩ := Option.isSome_iff_exists.mp hfind_isSome
      obtain ⟨j, hj_lt, hxs_j, hf_rem_b, hprev_false⟩ := list_find?_eq_some_idx hfind
      have hf_rem : f ∈ rem := by simpa [hxs_j] using hf_rem_b
      have hpick_eq : pickFan rem hne = f := by
        rw [hagree rem hne hsub, listFirstPick, hfind]
      -- `k ≤ j` because `f ∈ xs.drop k` and `xs.Nodup`
      have hkj : k ≤ j := by
        by_contra hlt
        have hjk : j < k := by omega
        have hf_drop : f ∈ xs.drop k := List.mem_toFinset.mp (Finset.mem_filter.mp hf_rem).1
        obtain ⟨r, hr, hget_r⟩ := List.getElem_of_mem hf_drop
        rw [List.getElem_drop] at hget_r
        have heq_idx : k + r = j := (List.Nodup.getElem_inj_iff hnd).mp (hget_r.trans hxs_j.symm)
        omega
      -- Every element at index `k ≤ i < j` is NOT in `rem`, so `greedyFold ∅ (xs.take j) = acc`
      have htake_j : greedyFold ∅ (xs.take j) = acc := by
        have hsplit : xs.take j = xs.take k ++ (xs.drop k).take (j - k) := by
          refine List.ext_getElem (by simp; omega) fun idx h1 h2 => ?_
          by_cases hlt_k : idx < k
          · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
          · rw [List.getElem_take, List.getElem_append_right (by simp; omega),
              List.getElem_take, List.getElem_drop]
            congr 1; simp [Nat.min_eq_left hk]; omega
        rw [hsplit, greedyFold_append]
        have hskip : ∀ (ys : List (Vizing.UFan ℕ ℕ)),
            (∀ y ∈ ys, ¬ Disjoint y.vertices (ufanVertices acc)) → greedyFold acc ys = acc := by
          intro ys hys
          induction ys with
          | nil => rfl
          | cons y tl ihy =>
            simp only [greedyFold, hys y (List.mem_cons_self ..), ↓reduceIte]
            exact ihy fun z hz => hys z (List.mem_cons_of_mem y hz)
        refine hskip _ fun y hy => ?_
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hy
        have hr_lt : r < j - k := by simp at hr; omega
        have hkr_lt : k + r < j := by omega
        have hget_eq : ((xs.drop k).take (j - k))[r] = xs[k + r]'(by omega) := by
          rw [List.getElem_take, List.getElem_drop]
        rw [hget_eq]
        intro hdisj_y
        have hy_drop : xs[k + r]'(by omega) ∈ xs.drop k := by
          rw [List.mem_iff_getElem]
          exact ⟨r, by simp; omega, by rw [List.getElem_drop]⟩
        have hy_rem : xs[k + r]'(by omega) ∈ rem :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hy_drop, hdisj_y⟩
        have hf_false := hprev_false (k + r) hkr_lt
        simp [hy_rem] at hf_false
      -- At index `j`, `f = xs[j]` is disjoint from `ufanVertices acc`, so `greedyFold ∅ (xs.take (j + 1)) = insert f acc`
      have htake_j1 : greedyFold ∅ (xs.take (j + 1)) = insert f acc := by
        rw [List.take_succ_eq_append_getElem hj_lt, greedyFold_append, htake_j, hxs_j]
        simp only [greedyFold, (Finset.mem_filter.mp hf_rem).2, ↓reduceIte]
      -- The filtered remainder matches the suffix invariant at `j + 1`
      have hrem'_eq : rem.filter (fun g => Disjoint g.vertices f.vertices) =
          (xs.drop (j + 1)).toFinset.filter
            (fun g => Disjoint g.vertices (ufanVertices (greedyFold ∅ (xs.take (j + 1))))) := by
        rw [htake_j1]
        ext g
        simp only [Finset.mem_filter, List.mem_toFinset, rem]
        have hdisj_ins : Disjoint g.vertices (ufanVertices (insert f acc)) ↔
            Disjoint g.vertices (ufanVertices acc) ∧ Disjoint g.vertices f.vertices := by
          simp only [ufanVertices, Finset.biUnion_insert, Finset.disjoint_union_right, and_comm]
        rw [hdisj_ins]
        constructor
        · rintro ⟨⟨hg_drop, hg_acc⟩, hg_f⟩
          refine ⟨?_, hg_acc, hg_f⟩
          obtain ⟨r, hr, hget_r⟩ := List.getElem_of_mem hg_drop
          rw [List.getElem_drop] at hget_r
          have hkr_gt : j < k + r := by
            by_contra hle
            rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | heq
            · have hf_false := hprev_false (k + r) hlt
              have hmem_rem : xs[k + r]'(by omega) ∈ rem :=
                hget_r.symm ▸ Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hg_drop, hg_acc⟩
              simp [hmem_rem] at hf_false
            · have hgf : g = f := by rw [← hget_r, ← hxs_j]; congr 1
              subst hgf
              exact Finset.disjoint_left.mp hg_f
                (by simp [Vizing.UFan.vertices] : g.center ∈ g.vertices) (by simp [Vizing.UFan.vertices])
          rw [List.length_drop] at hr
          rw [List.mem_iff_getElem]
          exact ⟨k + r - (j + 1), by simp; omega, by
            rw [List.getElem_drop]; rw [← hget_r]; congr 1; omega⟩
        · rintro ⟨hg_drop1, hg_acc, hg_f⟩
          obtain ⟨r, hr, hget_r⟩ := List.getElem_of_mem hg_drop1
          rw [List.getElem_drop] at hget_r
          rw [List.length_drop] at hr
          refine ⟨⟨?_, hg_acc⟩, hg_f⟩
          rw [List.mem_iff_getElem]
          exact ⟨j + 1 + r - k, by simp; omega, by
            rw [List.getElem_drop]; rw [← hget_r]; congr 1; omega⟩
      have hcard' : (rem.filter (fun g => Disjoint g.vertices f.vertices)).card ≤ n := by
        have hlt := card_filter_disjoint_vertices_lt hf_rem
        omega
      have hih := ih (j + 1) (by omega) (by rw [← hrem'_eq]; exact hcard')
      rw [← hrem'_eq, htake_j1] at hih
      unfold greedyVertexDisjoint
      simp only [hne, ↓reduceDIte, hpick_eq]
      rw [hih]
      ext g
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto

/-- Main greedy bridge: for any duplicate-free list `xs` and any `pickFan` that agrees with
`listFirstPick xs` on sets not contained in `greedyFold ∅ xs`, `greedyVertexDisjoint` produces
EXACTLY `greedyFold ∅ xs`. -/
theorem greedyFold_eq_greedyVertexDisjoint
    {xs : List (Vizing.UFan ℕ ℕ)} (hnd : xs.Nodup)
    (pickFan : (S : Finset (Vizing.UFan ℕ ℕ)) → S.Nonempty → Vizing.UFan ℕ ℕ)
    (hpick : ∀ S hS, pickFan S hS ∈ S)
    (hagree : ∀ S hS, ¬ S ⊆ greedyFold ∅ xs → pickFan S hS = listFirstPick xs S hS) :
    greedyVertexDisjoint pickFan hpick xs.toFinset = greedyFold ∅ xs := by
  have h := greedyFold_suffix_eq hnd pickFan hpick hagree xs.toFinset.card 0 (Nat.zero_le _) (by
    simp [greedyFold, ufanVertices])
  simpa [greedyFold, ufanVertices] using h.symm

/-- `primedListOfIds` is duplicate-free and its finset equals `toVizingUFans (ufansOfType U {α, β})`. -/
theorem primedListOfIds_spec {uCfg : UFan3Cfg}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {l : List ℕ}
    (hvalid : ∀ f ∈ U, f.colorCenter ≠ f.colorLeaf₁ ∧ f.colorLeaf₁ = f.colorLeaf₂)
    (hid_mem : ∀ id f, idMap id = some f → f ∈ U)
    (hU_mem : ∀ f ∈ U, ∃ id < uCfg.m, idMap id = some f)
    (hid_inj : ∀ id₁ id₂ f, idMap id₁ = some f → idMap id₂ = some f → id₁ = id₂)
    (hnd : l.Nodup) (hfin : l.toFinset = ufan3IdSet uCfg.m idMap) {α β : ℕ} :
    (primedListOfIds idMap α β l).Nodup ∧
    (primedListOfIds idMap α β l).toFinset = toVizingUFans (ufansOfType U {α, β}) := by
  have hpair_iff : ∀ f ∈ U,
      ((f.colorCenter = α ∧ f.colorLeaf₁ = β) ∨ (f.colorCenter = β ∧ f.colorLeaf₁ = α)) ↔
        f.type = {α, β} := by
    intro f hfU
    have hv := hvalid f hfU
    rw [UFan3.type_eq_pair hv.2]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact Finset.pair_comm _ _
    · intro hEq
      have h1 : f.colorCenter ∈ ({α, β} : Finset ℕ) := by rw [← hEq]; simp
      have h2 : f.colorLeaf₁ ∈ ({α, β} : Finset ℕ) := by rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hv.1
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hv.1
  constructor
  · unfold primedListOfIds
    refine List.Nodup.filterMap (fun id₁ id₂ g h1 h2 => ?_) hnd
    cases hs1 : idMap id₁ with
    | none => simp [hs1] at h1
    | some f₁ =>
      cases hs2 : idMap id₂ with
      | none => simp [hs2] at h2
      | some f₂ =>
        simp only [hs1, hs2, Option.mem_def] at h1 h2
        split_ifs at h1
        cases h1
        split_ifs at h2
        have hfeq_v : f₁.toUFan = f₂.toUFan := (Option.some.inj h2).symm
        have hv1 := hvalid f₁ (hid_mem id₁ f₁ hs1)
        have hv2 := hvalid f₂ (hid_mem id₂ f₂ hs2)
        have hfeq : f₁ = f₂ := by
          rw [← UFan3.ofUFan_toUFan hv1.2, ← UFan3.ofUFan_toUFan hv2.2, hfeq_v]
        exact hid_inj id₁ id₂ f₁ hs1 (hfeq ▸ hs2)
  · ext g
    simp only [List.mem_toFinset, primedListOfIds, List.mem_filterMap, toVizingUFans,
      ufansOfType, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨id, hid_l, hopt⟩
      cases hs : idMap id with
      | none => simp [hs] at hopt
      | some f =>
        simp only [hs] at hopt
        split_ifs at hopt with hcond
        cases hopt
        have hfU := hid_mem id f hs
        exact ⟨f, ⟨hfU, (hpair_iff f hfU).mp hcond⟩, rfl⟩
    · rintro ⟨f, ⟨hfU, hft⟩, rfl⟩
      obtain ⟨id, hid_lt, hslot⟩ := hU_mem f hfU
      have hid_l : id ∈ l := by
        rw [← List.mem_toFinset, hfin, mem_ufan3IdSet]
        exact ⟨hid_lt, f, hslot⟩
      refine ⟨id, hid_l, ?_⟩
      simp [hslot, (hpair_iff f hfU).mpr hft]

/-! ### `csTypeMatches`: test whether `{cu, cv} = {alpha, beta}` in `O(1)` time -/

/-- Return `1` iff `(cu = alpha ∧ cv = beta) ∨ (cu = beta ∧ cv = alpha)`, else `0`. -/
wram_def csTypeMatches (cu, cv, alpha, beta) {
  if cu == alpha {
    if cv == beta {
      return 1
    }
  }
  if cu == beta {
    if cv == alpha {
      return 1
    }
  }
  return 0
}

def csTypeMatchesSpec : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cu, cv, alpha, beta) args =>
    ⌜args = [cu, cv, alpha, beta]⌝
  post := fun (cu, cv, alpha, beta) args r =>
    ⌜args = [cu, cv, alpha, beta] ∧
      (r = 1 ↔ (cu = alpha ∧ cv = beta) ∨ (cu = beta ∧ cv = alpha)) ∧
      (r = 0 ∨ r = 1)⌝

theorem csTypeMatches_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some csTypeMatches) :
    MeetsPriv w p f (csTypeMatchesSpec.withCost fun _ _ => 35) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cu, cv, alpha, beta⟩
  sep_words
  sep_run

/-! ### `csBuildGreedyPhi`: build `phi3DS ... Φ₀` and zero `idBuf` in `O(|U| + 1)` time -/

/-- Scan `idBuf[0 .. sz - 1]`, zeroing each entry of `idBuf`, and greedily inserting every
`{alpha, beta}`-typed u-fan whose 3 vertices are unmarked in `inPhi` into `phi3DS`. -/
wram_def csBuildGreedyPhi (fReadRec fTypeMatch fCheckDisj fPhiIns : ℕ)
    (uH, idBuf, sz, alpha, beta, phiH, inPhi, recBuf) {
  for i in 0 .. sz {
    id := mem[idBuf + i]
    mem[idBuf + i] := 0
    d := fReadRec(uH, id, recBuf)
    cu := mem[recBuf + 6]
    cv := mem[recBuf + 7]
    mt := fTypeMatch(cu, cv, alpha, beta)
    if mt == 1 {
      u := mem[recBuf + 1]
      v := mem[recBuf + 2]
      wv := mem[recBuf + 3]
      disj := fCheckDisj(inPhi, u, v, wv)
      if disj == 1 {
        d := fPhiIns(phiH, inPhi, id, u, v, wv)
      }
    }
    d := 0
  }
  return 0
}

private theorem set_zero_prefix_idBuf {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    (List.replicate i 0 ++ l.drop i).set i 0 = List.replicate (i + 1) 0 ++ l.drop (i + 1) := by
  refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ => ?_
  rw [List.getElem_set]
  by_cases hji : i = j
  · subst hji
    simp only [↓reduceIte]
    rw [List.getElem_append_left (by simp), List.getElem_replicate]
  · simp only [hji, ↓reduceIte]
    by_cases hlt : j < i
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate, List.getElem_replicate]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getElem_drop]
      congr 1; omega

/-- Specification of `csBuildGreedyPhi`: builds `phi3DS` holding `Φ₀ = greedyPrefix idMap α β l l.length`
(satisfying `IsPrimedDisjoint α β (toVizingUFans U) Φ₀` and agreeing with `greedyVertexDisjoint`
for any `pickFan` matching `listFirstPick` outside subsets of `Φ₀`) and zeroes `idBuf` back to
`Assn.free idBuf l.length`, in `440 * |U| + 50` steps. -/
def csBuildGreedyPhiSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) ×
      DictState × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (uCfg, G, U, idMap, ds, l, rL, alpha, beta) args =>
    ⨆ (uH : ℕ) (idBuf : ℕ) (phiH : ℕ) (inPhi : ℕ) (recBuf : ℕ),
      ⌜args = [uH, idBuf, l.length, alpha, beta, phiH, inPhi, recBuf] ∧
        (∀ f ∈ U, f.colorCenter ≠ f.colorLeaf₁ ∧ f.colorLeaf₁ = f.colorLeaf₂) ∧
        (∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < uCfg.n) ∧
        l.Nodup ∧ l.toFinset = ufan3IdSet uCfg.m idMap ∧
        rL.length = 9 ∧ alpha < 2 ^ w ∧ beta < 2 ^ w ∧ 9 < 2 ^ w⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list idBuf l *
      phi3DS w phiH inPhi uCfg.m uCfg.n idMap ∅ *
      Assn.list recBuf rL
  post := fun (uCfg, G, U, idMap, ds, l, _, alpha, beta) args r =>
    ⨆ (uH : ℕ) (idBuf : ℕ) (phiH : ℕ) (inPhi : ℕ) (recBuf : ℕ) (rL' : List ℕ),
      let Φ₀ := greedyPrefix idMap alpha beta l l.length
      ⌜args = [uH, idBuf, l.length, alpha, beta, phiH, inPhi, recBuf] ∧
        r = 0 ∧ rL'.length = 9 ∧
        IsPrimedDisjoint alpha beta (toVizingUFans U) Φ₀ ∧
        (∀ (pickFan : (S : Finset (Vizing.UFan ℕ ℕ)) → S.Nonempty → Vizing.UFan ℕ ℕ)
          (hpick : ∀ S hS, pickFan S hS ∈ S),
          (∀ S hS, ¬ S ⊆ Φ₀ → pickFan S hS = listFirstPick (primedListOfIds idMap alpha beta l) S hS) →
          greedyVertexDisjoint pickFan hpick (toVizingUFans (ufansOfType U {alpha, beta})) = Φ₀)⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.free idBuf l.length *
      phi3DS w phiH inPhi uCfg.m uCfg.n idMap Φ₀ *
      Assn.list recBuf rL'

theorem csBuildGreedyPhi_meetsPriv {w : ℕ} {p : Program}
    {f fReadRec fTypeMatch fCheckDisj fPhiIns : ℕ}
    (hp : p.procs[f]? = some (csBuildGreedyPhi fReadRec fTypeMatch fCheckDisj fPhiIns))
    (hReadRec : MeetsPriv w p fReadRec ((u3ReadRecSpec w).withCost fun _ _ => 135))
    (hTypeMatch : MeetsPriv w p fTypeMatch (csTypeMatchesSpec.withCost fun _ _ => 35))
    (hCheckDisj : MeetsPriv w p fCheckDisj ((phi3CheckDisj3Spec w).withCost fun _ _ => 50))
    (hPhiIns : MeetsPriv w p fPhiIns ((phi3InsertSpec w).withCost fun _ _ => 110)) :
    MeetsPriv w p f
      ((csBuildGreedyPhiSpec w).withCost fun x _ => 440 * x.2.2.2.2.2.1.length + 50) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hReadRec' := hReadRec isPriv
  have hTypeMatch' := hTypeMatch isPriv
  have hCheckDisj' := hCheckDisj isPriv
  have hPhiIns' := hPhiIns isPriv
  sep_enter ⟨uCfg, G, U, idMap, ds, l, rL0, alpha, beta⟩ with
    hvalid hends hnd hfin hrL0 hαw hβw hw9
  sep_words
  have hS : IsStructurallySeparable3 G uCfg.μ U := by assumption
  have hid_mem : ∀ id f, idMap id = some f → f ∈ U := by assumption
  have hU_mem : ∀ f ∈ U, ∃ id < uCfg.m, idMap id = some f := by assumption
  have hid_inj : ∀ id₁ id₂ f, idMap id₁ = some f → idMap id₂ = some f → id₁ = id₂ := by assumption
  sep_for (fun i (s : List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let (rLw, idv, dv, cuv, cvv, mtv, uv, vv, wvv, disjv) := s
    ⟨[uH, idBuf, l.length, alpha, beta, phiH, inPhi, recBuf, i,
      idv, dv, cuv, cvv, mtv, uv, vv, wvv, disjv],
     (),
     i ≤ l.length ∧ rLw.length = 9,
     430 * (l.length - i) + 20,
     [ufan3DS w uH uCfg G U idMap ds,
      Assn.list idBuf (List.replicate i 0 ++ l.drop i),
      phi3DS w phiH inPhi uCfg.m uCfg.n idMap (greedyPrefix idMap alpha beta l i),
      Assn.list recBuf rLw]⟩)
    with ⟨rLw, idv, dv, cuv, cvv, mtv, uv, vv, wvv, disjv⟩
  · -- Loop body at `i < l.length`
    have hid_in : l[i] ∈ ufan3IdSet uCfg.m idMap := by
      rw [← hfin, List.mem_toFinset]; exact List.getElem_mem hhi
    obtain ⟨hid_lt, fan, hslot⟩ := mem_ufan3IdSet.mp hid_in
    have hfanU : fan ∈ U := hid_mem l[i] fan hslot
    have hfv := hvalid fan hfanU
    have hvf : IsStructurallyValid3 G uCfg.μ fan := hS.mem_valid fan hfanU
    have hfan_of : UFan3.ofUFan fan.toUFan = fan := UFan3.ofUFan_toUFan hfv.2
    have hslot_of : idMap l[i] = some (UFan3.ofUFan fan.toUFan) := hfan_of.symm ▸ hslot
    have hu_lt : fan.center < uCfg.n :=
      hends fan.edge₁ hvf.edge₁_mem fan.center (hvf.ends_edge₁ ▸ Sym2.mem_mk_left _ _)
    have hv_lt : fan.leaf₁ < uCfg.n :=
      hends fan.edge₁ hvf.edge₁_mem fan.leaf₁ (hvf.ends_edge₁ ▸ Sym2.mem_mk_right _ _)
    have hw_lt : fan.leaf₂ < uCfg.n :=
      hends fan.edge₂ hvf.edge₂_mem fan.leaf₂ (hvf.ends_edge₂ ▸ Sym2.mem_mk_right _ _)
    have hu_lt' : fan.toUFan.center < uCfg.n := hu_lt
    have hv_lt' : fan.toUFan.leaf₁ < uCfg.n := hv_lt
    have hw_lt' : fan.toUFan.leaf₂ < uCfg.n := hw_lt
    have hget_id : (List.replicate i 0 ++ l.drop i)[i]'(by simp; omega) = l[i] := by
      rw [List.getElem_append_right (by simp)]; simp
    sep_step; simp only [hget_id] at hid ⊢; subst hid
    sep_step
    rw [set_zero_prefix_idBuf hhi]
    sep_step from (uCfg, G, U, idMap, ds, rLw) with _ _
    have hrec1 : ∀ hb, (ufan3Record (idMap (l[i]'hhi)))[1]'hb = fan.center := fun _ => by simp only [hslot]; rfl
    have hrec2 : ∀ hb, (ufan3Record (idMap (l[i]'hhi)))[2]'hb = fan.leaf₁ := fun _ => by simp only [hslot]; rfl
    have hrec3 : ∀ hb, (ufan3Record (idMap (l[i]'hhi)))[3]'hb = fan.leaf₂ := fun _ => by simp only [hslot]; rfl
    have hrec6 : ∀ hb, (ufan3Record (idMap (l[i]'hhi)))[6]'hb = fan.colorCenter := fun _ => by simp only [hslot]; rfl
    have hrec7 : ∀ hb, (ufan3Record (idMap (l[i]'hhi)))[7]'hb = fan.colorLeaf₁ := fun _ => by simp only [hslot]; rfl
    sep_step; simp only [hrec6] at hcu ⊢; subst hcu
    sep_step; simp only [hrec7] at hcv ⊢; subst hcv
    sep_step from (fan.colorCenter, fan.colorLeaf₁, alpha, beta) with hmt_iff hmt_bin
    have hrec_len' : (ufan3Record (idMap l[i])).length = 9 := ufan3Record_length _
    sep_step
    · -- `mt = 1`: `fan` has type `{alpha, beta}`
      have hpair : (fan.colorCenter = alpha ∧ fan.colorLeaf₁ = beta) ∨
          (fan.colorCenter = beta ∧ fan.colorLeaf₁ = alpha) := hmt_iff.mp hcond
      sep_step; sep_step; simp only [hrec1] at hu ⊢; subst hu
      sep_step; sep_step; simp only [hrec2] at hv ⊢; subst hv
      sep_step; sep_step; simp only [hrec3] at hwv ⊢; subst hwv
      sep_step
      sep_step from (phiH, uCfg.m, uCfg.n, idMap, greedyPrefix idMap alpha beta l i,
        fan.center, fan.leaf₁, fan.leaf₂) with hdisj_iff hdisj_bin
      sep_step
      · -- `disj = 1`: disjoint from `Φ_acc`, insert `fan.toUFan`
        have hdisj_verts : Disjoint fan.toUFan.vertices (ufanVertices (greedyPrefix idMap alpha beta l i)) :=
          hdisj_iff.mp hcond_1
        have hdisj_all : ∀ g ∈ greedyPrefix idMap alpha beta l i, Disjoint fan.toUFan.vertices g.vertices := by
          intro g hg
          exact Finset.disjoint_left.mpr fun x hxf hxg =>
            Finset.disjoint_left.mp hdisj_verts hxf (mem_ufanVertices.mpr ⟨g, hg, hxg⟩)
        sep_step from (uCfg.m, uCfg.n, idMap, greedyPrefix idMap alpha beta l i, fan.toUFan)
        have hnext : insert fan.toUFan (greedyPrefix idMap alpha beta l i) =
            greedyPrefix idMap alpha beta l (i + 1) := by
          rw [greedyPrefix_succ hhi hslot, ite_eq_left_iff.mpr fun h => absurd hpair h,
            ite_eq_left_iff.mpr fun h => absurd hdisj_verts h]
        rw [hnext]
        sep_run
      · -- `disj = 0`: shares a vertex with `Φ_acc`, skip
        have hndisj : ¬ Disjoint fan.toUFan.vertices (ufanVertices (greedyPrefix idMap alpha beta l i)) :=
          fun hd => hcond_1 (hdisj_iff.mpr hd)
        have hnext : greedyPrefix idMap alpha beta l i = greedyPrefix idMap alpha beta l (i + 1) := by
          rw [greedyPrefix_succ hhi hslot, ite_eq_left_iff.mpr fun h => absurd hpair h,
            ite_eq_right_iff.mpr fun h => absurd h hndisj]
        rw [hnext]
        sep_run
    · -- `mt ≠ 1`: `fan` does not have type `{alpha, beta}`, skip
      have hnpair : ¬ ((fan.colorCenter = alpha ∧ fan.colorLeaf₁ = beta) ∨
          (fan.colorCenter = beta ∧ fan.colorLeaf₁ = alpha)) :=
        fun hp => hcond (hmt_iff.mpr hp)
      have hnext : greedyPrefix idMap alpha beta l i = greedyPrefix idMap alpha beta l (i + 1) := by
        rw [greedyPrefix_succ hhi hslot, ite_eq_right_iff.mpr fun h => absurd h hnpair]
      rw [hnext]
      sep_run
  · -- After loop (`i = l.length`)
    obtain ⟨hxs_nd, hxs_fin⟩ := primedListOfIds_spec hvalid hid_mem hU_mem hid_inj hnd hfin (α := alpha) (β := beta)
    set xs := primedListOfIds idMap alpha beta l
    have hΦ₀_eq : greedyPrefix idMap alpha beta l l.length = greedyFold ∅ xs := by
      simp [greedyPrefix, xs]
    have hΦ₀_sub_xs : greedyPrefix idMap alpha beta l l.length ⊆ xs.toFinset := by
      rw [hΦ₀_eq]
      exact (greedyFold_subset_acc_union ∅ xs).trans (by simp)
    have hΦ₀_pd : IsPrimedDisjoint alpha beta (toVizingUFans U) (greedyPrefix idMap alpha beta l l.length) := by
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        have hg' : g ∈ toVizingUFans (ufansOfType U {alpha, beta}) := hxs_fin ▸ hΦ₀_sub_xs hg
        exact Finset.image_subset_image (Finset.filter_subset _ _) hg'
      · intro g hg
        have hg' : g ∈ xs := List.mem_toFinset.mp (hΦ₀_sub_xs hg)
        simp only [xs, primedListOfIds, List.mem_filterMap] at hg'
        obtain ⟨id, _, hopt⟩ := hg'
        cases hs : idMap id with
        | none => simp [hs] at hopt
        | some fan =>
          simp only [hs] at hopt
          split_ifs at hopt with hp
          cases hopt
          exact hp
      · rw [hΦ₀_eq]
        exact greedyFold_pairwise_disjoint (fun _ h => absurd h (Finset.notMem_empty _)) xs
    have hagree_thm :
        ∀ (pickFan : (S : Finset (Vizing.UFan ℕ ℕ)) → S.Nonempty → Vizing.UFan ℕ ℕ)
          (hpick : ∀ S hS, pickFan S hS ∈ S),
          (∀ S hS, ¬ S ⊆ greedyPrefix idMap alpha beta l l.length →
            pickFan S hS = listFirstPick xs S hS) →
          greedyVertexDisjoint pickFan hpick (toVizingUFans (ufansOfType U {alpha, beta})) =
            greedyPrefix idMap alpha beta l l.length := by
      intro pickFan hpick hagree
      rw [← hxs_fin, hΦ₀_eq]
      exact greedyFold_eq_greedyVertexDisjoint hxs_nd pickFan hpick (by simpa [hΦ₀_eq] using hagree)
    rw [List.drop_of_length_le (le_refl _), List.append_nil]
    change OSE _ _ _ _ _ _ _
      [ufan3DS w uH uCfg G U idMap ds, Assn.free idBuf l.length,
       phi3DS w phiH inPhi uCfg.m uCfg.n idMap (greedyPrefix idMap alpha beta l l.length),
       Assn.list recBuf rLw] _ _
    sep_run

end VizingDet.Prog
