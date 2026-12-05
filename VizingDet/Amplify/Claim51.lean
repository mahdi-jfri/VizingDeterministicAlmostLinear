module

public import VizingDet.Amplify.Defs
import Vizing.ColorUFans.PathLemmas

/-!
# Claim 5.1 and order-independence of `Modify-Types` (Section 5.1)

This file formalizes Claim 5.1 and the simultaneous-flipping footnote (`amplify.tex`, lines 80–120)
of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2):

* `IsMaxAltPathSpec`: predicate that an `AltPathSpec` represents a genuine maximal alternating path
  in `χ`, together with its disjointness and flip-preservation lemmas (`Vizing.ColorUFans.PathLemmas`).
* `AltPathCompat`: pairwise compatibility of alternating paths (equal, or edge-disjoint with either
  disjoint color pairs or vertex-disjoint endpoints). Compatible flips commute and preserve
  `IsMaxAltPathSpec`.
* **Claim 5.1 (`claim_5_1`, `claim_5_1_strong`)**: for any `f, f' ∈ 𝒰_{i,i'} \ Û`, `p ∈ 𝒫_k(f)`,
  `p' ∈ 𝒫_k(f')`, `p` and `p'` are either edge-disjoint or equal (and satisfy `AltPathCompat`).
  Departure from the paper: proved for repaired Algorithm 2 (`targetBlocks` / `computePaths` in
  `VizingDet/Amplify/Defs.lean`). See `corrections/paper.md`, "Algorithm 2 and Claim 5.1, u-fans of
  both orientations".
* **Simultaneous flipping (`modifyBatch_perm`, `modifyBatch_eq_of_toFinset_eq`)**: the coloring
  and collection after `Modify-Types(𝒱, k)` do not depend on the order of the duplicate-free list
  of paths in `𝒫_k(𝒱)`.
-/

@[expose] public section

namespace VizingDet

open Vizing

variable {V E : Type*}

/-! ### Vertex-field preservation for `flipUFan3AltPath` and `modifyBatchUFan3` -/

@[simp]
theorem flipUFan3AltPath_center [DecidableEq V] (p : AltPathSpec V E) (f : UFan3 V E) :
    (flipUFan3AltPath p f).center = f.center := by
  rcases p with ⟨a, b, e, s⟩
  induction e using Sym2.ind with
  | _ x y => unfold flipUFan3AltPath flipUFan3; simp only [Sym2.lift_mk]; split_ifs <;> rfl

@[simp]
theorem flipUFan3AltPath_leaf₁ [DecidableEq V] (p : AltPathSpec V E) (f : UFan3 V E) :
    (flipUFan3AltPath p f).leaf₁ = f.leaf₁ := by
  rcases p with ⟨a, b, e, s⟩
  induction e using Sym2.ind with
  | _ x y => unfold flipUFan3AltPath flipUFan3; simp only [Sym2.lift_mk]; split_ifs <;> rfl

@[simp]
theorem flipUFan3AltPath_leaf₂ [DecidableEq V] (p : AltPathSpec V E) (f : UFan3 V E) :
    (flipUFan3AltPath p f).leaf₂ = f.leaf₂ := by
  rcases p with ⟨a, b, e, s⟩
  induction e using Sym2.ind with
  | _ x y => unfold flipUFan3AltPath flipUFan3; simp only [Sym2.lift_mk]; split_ifs <;> rfl

@[simp]
theorem modifyBatchUFan3_center [DecidableEq V] (ps : List (AltPathSpec V E)) (f : UFan3 V E) :
    (modifyBatchUFan3 ps f).center = f.center := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih => simp only [modifyBatchUFan3, List.foldl_cons] at ih ⊢; rw [ih, flipUFan3AltPath_center]

@[simp]
theorem modifyBatchUFan3_leaf₁ [DecidableEq V] (ps : List (AltPathSpec V E)) (f : UFan3 V E) :
    (modifyBatchUFan3 ps f).leaf₁ = f.leaf₁ := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih => simp only [modifyBatchUFan3, List.foldl_cons] at ih ⊢; rw [ih, flipUFan3AltPath_leaf₁]

@[simp]
theorem modifyBatchUFan3_leaf₂ [DecidableEq V] (ps : List (AltPathSpec V E)) (f : UFan3 V E) :
    (modifyBatchUFan3 ps f).leaf₂ = f.leaf₂ := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih => simp only [modifyBatchUFan3, List.foldl_cons] at ih ⊢; rw [ih, flipUFan3AltPath_leaf₂]

/-! ### Realizations and compatibility of `AltPathSpec` -/

/-- `p : AltPathSpec V E` represents a genuine maximal `{p.c₁, p.c₂}`-alternating path in `(G, χ)`
with `p.c₁ ≤ p.c₂`. -/
def IsMaxAltPathSpec [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (μ : ℕ)
    (χ : E → Option ℕ) (p : AltPathSpec V E) : Prop :=
  p.c₁ ≤ p.c₂ ∧
  ∃ x y P, G.IsMaxAltPathFrom μ χ p.c₁ p.c₂ x y P ∧ p.ends = s(x, y) ∧ p.edges = P.toFinset

/-- Two `AltPathSpec`s are compatible if they are equal, or edge-disjoint with either disjoint
color pairs or disjoint endpoint sets. -/
def AltPathCompat [DecidableEq V] [DecidableEq E] (p₁ p₂ : AltPathSpec V E) : Prop :=
  p₁ = p₂ ∨
  (Disjoint p₁.edges p₂.edges ∧
    ((p₁.c₁ ≠ p₂.c₁ ∧ p₁.c₁ ≠ p₂.c₂ ∧ p₁.c₂ ≠ p₂.c₁ ∧ p₁.c₂ ≠ p₂.c₂) ∨
     (∀ z : V, z ∈ p₁.ends → z ∉ p₂.ends)))

theorem AltPathCompat.symm [DecidableEq V] [DecidableEq E] {p₁ p₂ : AltPathSpec V E}
    (h : AltPathCompat p₁ p₂) : AltPathCompat p₂ p₁ := by
  rcases h with rfl | ⟨hdisj, hcol | hends⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hdisj.symm, Or.inl ⟨hcol.1.symm, hcol.2.2.1.symm, hcol.2.1.symm, hcol.2.2.2.symm⟩⟩
  · exact Or.inr ⟨hdisj.symm, Or.inr fun z hz₂ hz₁ => hends z hz₁ hz₂⟩

theorem maxAltPathSpec_isMaxAltPathSpec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 μ) (hβ : β ∈ Finset.Icc 1 μ)
    {x : V} (hx : α ∈ G.miss μ χ x ∨ β ∈ G.miss μ χ x) :
    IsMaxAltPathSpec G μ χ (maxAltPathSpec G μ χ α β x) := by
  have hP := EdgeGraph.maxAltPath_spec hχ hα hβ hx
  refine ⟨min_le_max, x, G.maxAltPathEnd μ χ α β x, G.maxAltPath μ χ α β x, ?_, rfl, rfl⟩
  dsimp only [maxAltPathSpec, mkAltPathSpec]
  by_cases h : α ≤ β
  · simpa [min_eq_left h, max_eq_right h] using hP
  · simpa [min_eq_right (le_of_not_ge h), max_eq_left (le_of_not_ge h)] using hP.symm

theorem IsMaxAltPathSpec.flipAltPath_eq [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {p : AltPathSpec V E}
    (hp : IsMaxAltPathSpec G μ χ p) (U : Finset (UFan3 V E)) :
    ∃ x y P, G.IsMaxAltPathFrom μ χ p.c₁ p.c₂ x y P ∧
      p = mkAltPathSpec p.c₁ p.c₂ x y P ∧
      flipAltPath χ U p = flip χ U p.c₁ p.c₂ x y P := by
  rcases hp with ⟨hle, x, y, P, hP, hends, hedges⟩
  have hmk : p = mkAltPathSpec p.c₁ p.c₂ x y P := by
    cases p
    simp only [mkAltPathSpec, AltPathSpec.mk.injEq] at hle hends hedges ⊢
    exact ⟨(min_eq_left hle).symm, (max_eq_right hle).symm, hends, hedges⟩
  refine ⟨x, y, P, hP, hmk, ?_⟩
  conv_lhs => rw [hmk]
  exact flipAltPath_mk_eq_flip χ U p.c₁ p.c₂ x y P

theorem IsMaxAltPathSpec.eq_or_compat_of_same_colors [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {p₁ p₂ : AltPathSpec V E}
    (hp₁ : IsMaxAltPathSpec G μ χ p₁) (hp₂ : IsMaxAltPathSpec G μ χ p₂)
    (hc₁ : p₁.c₁ = p₂.c₁) (hc₂ : p₁.c₂ = p₂.c₂) :
    AltPathCompat p₁ p₂ ∧
    (p₁ ≠ p₂ → ∀ U : Finset (UFan3 V E), IsMaxAltPathSpec G μ (flipAltPath χ U p₁).1 p₂) := by
  rcases hp₁ with ⟨hle₁, x₁, y₁, P₁, hP₁, he₁, hed₁⟩
  rcases hp₂ with ⟨hle₂, x₂, y₂, P₂, hP₂, he₂, hed₂⟩
  have hP₂' : G.IsMaxAltPathFrom μ χ p₁.c₁ p₁.c₂ x₂ y₂ P₂ := hc₁ ▸ hc₂ ▸ hP₂
  by_cases hx1 : x₂ = x₁
  · subst hx1
    obtain ⟨hPeq, hyeq⟩ := EdgeGraph.IsMaxAltPathFrom.unique hχ hP₂' hP₁
    have hpeq : p₁ = p₂ := by
      cases p₁; cases p₂
      simp only [AltPathSpec.mk.injEq] at hc₁ hc₂ he₁ he₂ hed₁ hed₂ ⊢
      exact ⟨hc₁, hc₂, he₁.trans (by rw [← hyeq]; exact he₂.symm),
             hed₁.trans (by rw [← hPeq]; exact hed₂.symm)⟩
    exact ⟨Or.inl hpeq, fun hne => absurd hpeq hne⟩
  · by_cases hx2 : x₂ = y₁
    · subst hx2
      obtain ⟨hPeq, hyeq⟩ := EdgeGraph.IsMaxAltPathFrom.unique hχ hP₂' hP₁.reverse
      have hpeq : p₁ = p₂ := by
        cases p₁; cases p₂
        simp only [AltPathSpec.mk.injEq] at hc₁ hc₂ he₁ he₂ hed₁ hed₂ ⊢
        refine ⟨hc₁, hc₂, ?_, ?_⟩
        · rw [he₁, he₂, hyeq, Sym2.eq_swap]
        · rw [hed₁, hed₂, hPeq, List.toFinset_reverse]
      exact ⟨Or.inl hpeq, fun hne => absurd hpeq hne⟩
    · obtain ⟨_, hdisjE, hy₂x₁, hy₂y₁⟩ := hP₁.disjoint_of_ne_endpoints hχ hP₂' hx1 hx2
      have hdisj : Disjoint p₁.edges p₂.edges := by
        rw [hed₁, hed₂, Finset.disjoint_left]
        intro e he₁' he₂'
        exact hdisjE e (List.mem_toFinset.mp he₁') (List.mem_toFinset.mp he₂')
      have hends : ∀ z, z ∈ p₁.ends → z ∉ p₂.ends := by
        intro z hz₁ hz₂
        rw [he₁, Sym2.mem_iff] at hz₁
        rw [he₂, Sym2.mem_iff] at hz₂
        rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
        · exact hx1 h.symm
        · exact hy₂x₁ h.symm
        · exact hx2 h.symm
        · exact hy₂y₁ h.symm
      refine ⟨Or.inr ⟨hdisj, Or.inr hends⟩, fun _ U => ?_⟩
      have hfl : (flipAltPath χ U p₁).1 = flipPath χ p₁.c₁ p₁.c₂ P₁ := by
        funext e
        simp only [flipAltPath, hed₁, List.mem_toFinset, flipPath]
      rw [hfl]
      refine ⟨hle₂, x₂, y₂, P₂, ?_, he₂, hed₂⟩
      rw [← hc₁, ← hc₂]
      exact hP₁.flipPath_of_disjoint_path hχ hP₂' hx1 hx2

theorem IsMaxAltPathSpec.compat_of_disjoint_colors [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ}
    {p₁ p₂ : AltPathSpec V E}
    (hp₁ : IsMaxAltPathSpec G μ χ p₁) (hp₂ : IsMaxAltPathSpec G μ χ p₂)
    (h11 : p₁.c₁ ≠ p₂.c₁) (h12 : p₁.c₁ ≠ p₂.c₂)
    (h21 : p₁.c₂ ≠ p₂.c₁) (h22 : p₁.c₂ ≠ p₂.c₂) :
    AltPathCompat p₁ p₂ ∧
    ∀ U : Finset (UFan3 V E), IsMaxAltPathSpec G μ (flipAltPath χ U p₁).1 p₂ := by
  rcases hp₁ with ⟨hle₁, x₁, y₁, P₁, hP₁, he₁, hed₁⟩
  rcases hp₂ with ⟨hle₂, x₂, y₂, P₂, hP₂, he₂, hed₂⟩
  have hcolOf : ∀ {a b : ℕ} {x y : V} {P : List E},
      G.IsMaxAltPathFrom μ χ a b x y P → ∀ e ∈ P, χ e = some a ∨ χ e = some b := by
    intro a b x y P hP e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    rcases hP.1.2 with ha | hb
    · have h := ha i hi; split_ifs at h <;> [exact Or.inl h; exact Or.inr h]
    · have h := hb i hi; split_ifs at h <;> [exact Or.inr h; exact Or.inl h]
  have hdisj : Disjoint p₁.edges p₂.edges := by
    rw [hed₁, hed₂, Finset.disjoint_left]
    intro e hm₁ hm₂
    rcases hcolOf hP₁ e (List.mem_toFinset.mp hm₁) with ha | ha <;>
    rcases hcolOf hP₂ e (List.mem_toFinset.mp hm₂) with hb | hb
    · exact h11 (Option.some.inj (ha.symm.trans hb))
    · exact h12 (Option.some.inj (ha.symm.trans hb))
    · exact h21 (Option.some.inj (ha.symm.trans hb))
    · exact h22 (Option.some.inj (ha.symm.trans hb))
  refine ⟨Or.inr ⟨hdisj, Or.inl ⟨h11, h12, h21, h22⟩⟩, fun U => ?_⟩
  have hfl : (flipAltPath χ U p₁).1 = flipPath χ p₁.c₁ p₁.c₂ P₁ := by
    funext e
    simp only [flipAltPath, hed₁, List.mem_toFinset, flipPath]
  rw [hfl]
  exact ⟨hle₂, x₂, y₂, P₂,
    hP₂.flipPath_of_disjoint_colors h11.symm h21.symm h12.symm h22.symm P₁, he₂, hed₂⟩

/-! ### Commutativity and order-independence of compatible flips -/

theorem swapNat_comm_of_disjoint {a₁ b₁ a₂ b₂ c : ℕ}
    (h11 : a₁ ≠ a₂) (h12 : a₁ ≠ b₂) (h21 : b₁ ≠ a₂) (h22 : b₁ ≠ b₂) :
    swapNat a₂ b₂ (swapNat a₁ b₁ c) = swapNat a₁ b₁ (swapNat a₂ b₂ c) := by
  unfold swapNat; split_ifs <;> omega

theorem swapColorAt_comm_of_disjoint_colors [DecidableEq V] (f : UFan3 V E) (z₁ z₂ : V)
    {a₁ b₁ a₂ b₂ : ℕ} (h11 : a₁ ≠ a₂) (h12 : a₁ ≠ b₂) (h21 : b₁ ≠ a₂) (h22 : b₁ ≠ b₂) :
    (f.swapColorAt z₁ a₁ b₁).swapColorAt z₂ a₂ b₂ =
      (f.swapColorAt z₂ a₂ b₂).swapColorAt z₁ a₁ b₁ := by
  cases f
  simp only [UFan3.swapColorAt, UFan3.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;>
    first | exact swapNat_comm_of_disjoint h11 h12 h21 h22 | rfl

theorem swapColorAt_comm_of_ne_vertex [DecidableEq V] (f : UFan3 V E) {z₁ z₂ : V} (hne : z₁ ≠ z₂)
    (a₁ b₁ a₂ b₂ : ℕ) :
    (f.swapColorAt z₁ a₁ b₁).swapColorAt z₂ a₂ b₂ =
      (f.swapColorAt z₂ a₂ b₂).swapColorAt z₁ a₁ b₁ := by
  have haux : ∀ (v : V) (c : ℕ),
      (if z₂ = v then swapNat a₂ b₂ (if z₁ = v then swapNat a₁ b₁ c else c)
       else if z₁ = v then swapNat a₁ b₁ c else c) =
      (if z₁ = v then swapNat a₁ b₁ (if z₂ = v then swapNat a₂ b₂ c else c)
       else if z₂ = v then swapNat a₂ b₂ c else c) := by
    intro v c
    by_cases h1 : z₁ = v
    · have h2 : z₂ ≠ v := fun h => hne (h1.trans h.symm)
      simp [h1, h2]
    · by_cases h2 : z₂ = v <;> simp [h1, h2]
  cases f
  simp only [UFan3.swapColorAt, UFan3.mk.injEq, true_and]
  exact ⟨haux _ _, haux _ _, haux _ _⟩

theorem flipUFan3_comm_of_disjoint_colors [DecidableEq V] (f : UFan3 V E) (x₁ y₁ x₂ y₂ : V)
    {a₁ b₁ a₂ b₂ : ℕ} (h11 : a₁ ≠ a₂) (h12 : a₁ ≠ b₂) (h21 : b₁ ≠ a₂) (h22 : b₁ ≠ b₂) :
    flipUFan3 a₂ b₂ x₂ y₂ (flipUFan3 a₁ b₁ x₁ y₁ f) =
      flipUFan3 a₁ b₁ x₁ y₁ (flipUFan3 a₂ b₂ x₂ y₂ f) := by
  unfold flipUFan3
  by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₂ = y₂
  · subst h1; subst h2; simp only [↓reduceIte]
    exact swapColorAt_comm_of_disjoint_colors f x₁ x₂ h11 h12 h21 h22
  · subst h1; simp only [h2, ↓reduceIte]
    rw [swapColorAt_comm_of_disjoint_colors _ x₁ x₂ h11 h12 h21 h22,
        swapColorAt_comm_of_disjoint_colors _ x₁ y₂ h11 h12 h21 h22]
  · subst h2; simp only [h1, ↓reduceIte]
    rw [swapColorAt_comm_of_disjoint_colors _ y₁ x₂ h11 h12 h21 h22,
        swapColorAt_comm_of_disjoint_colors _ x₁ x₂ h11 h12 h21 h22]
  · simp only [h1, h2, ↓reduceIte]
    rw [swapColorAt_comm_of_disjoint_colors _ y₁ x₂ h11 h12 h21 h22,
        swapColorAt_comm_of_disjoint_colors _ x₁ x₂ h11 h12 h21 h22,
        swapColorAt_comm_of_disjoint_colors _ y₁ y₂ h11 h12 h21 h22,
        swapColorAt_comm_of_disjoint_colors _ x₁ y₂ h11 h12 h21 h22]

theorem flipUFan3_comm_of_disjoint_ends [DecidableEq V] (f : UFan3 V E)
    {x₁ y₁ x₂ y₂ : V} (hx1 : x₁ ≠ x₂) (hx2 : x₁ ≠ y₂) (hy1 : y₁ ≠ x₂) (hy2 : y₁ ≠ y₂)
    (a₁ b₁ a₂ b₂ : ℕ) :
    flipUFan3 a₂ b₂ x₂ y₂ (flipUFan3 a₁ b₁ x₁ y₁ f) =
      flipUFan3 a₁ b₁ x₁ y₁ (flipUFan3 a₂ b₂ x₂ y₂ f) := by
  unfold flipUFan3
  by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₂ = y₂
  · subst h1; subst h2; simp only [↓reduceIte]
    exact swapColorAt_comm_of_ne_vertex f hx1 a₁ b₁ a₂ b₂
  · subst h1; simp only [h2, ↓reduceIte]
    rw [swapColorAt_comm_of_ne_vertex _ hx1, swapColorAt_comm_of_ne_vertex _ hx2]
  · subst h2; simp only [h1, ↓reduceIte]
    rw [swapColorAt_comm_of_ne_vertex _ hy1, swapColorAt_comm_of_ne_vertex _ hx1]
  · simp only [h1, h2, ↓reduceIte]
    rw [swapColorAt_comm_of_ne_vertex _ hy1, swapColorAt_comm_of_ne_vertex _ hx1,
        swapColorAt_comm_of_ne_vertex _ hy2, swapColorAt_comm_of_ne_vertex _ hx2]

theorem flipUFan3AltPath_comm [DecidableEq V] [DecidableEq E] {p₁ p₂ : AltPathSpec V E}
    (h : AltPathCompat p₁ p₂) (f : UFan3 V E) :
    flipUFan3AltPath p₂ (flipUFan3AltPath p₁ f) =
      flipUFan3AltPath p₁ (flipUFan3AltPath p₂ f) := by
  rcases h with rfl | ⟨_, hcol | hends⟩
  · rfl
  · rcases p₁ with ⟨a₁, b₁, e₁, s₁⟩
    rcases p₂ with ⟨a₂, b₂, e₂, s₂⟩
    dsimp only at hcol
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        exact flipUFan3_comm_of_disjoint_colors f x₁ y₁ x₂ y₂
          hcol.1 hcol.2.1 hcol.2.2.1 hcol.2.2.2
  · rcases p₁ with ⟨a₁, b₁, e₁, s₁⟩
    rcases p₂ with ⟨a₂, b₂, e₂, s₂⟩
    dsimp only at hends
    induction e₁ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
        have hx1 : x₁ ≠ x₂ := fun h => hends x₁ (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_left _ _)
        have hx2 : x₁ ≠ y₂ := fun h => hends x₁ (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_right _ _)
        have hy1 : y₁ ≠ x₂ := fun h => hends y₁ (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_left _ _)
        have hy2 : y₁ ≠ y₂ := fun h => hends y₁ (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_right _ _)
        exact flipUFan3_comm_of_disjoint_ends f hx1 hx2 hy1 hy2 a₁ b₁ a₂ b₂

theorem flipAltPath_comm [DecidableEq V] [DecidableEq E] {p₁ p₂ : AltPathSpec V E}
    (h : AltPathCompat p₁ p₂) (χ : E → Option ℕ) (U : Finset (UFan3 V E)) :
    let st₁ := flipAltPath χ U p₁
    let st₂ := flipAltPath χ U p₂
    flipAltPath st₁.1 st₁.2 p₂ = flipAltPath st₂.1 st₂.2 p₁ := by
  rcases h with rfl | h'
  · rfl
  · refine Prod.ext ?_ ?_
    · funext e
      simp only [flipAltPath]
      by_cases h1 : e ∈ p₁.edges
      · have h2 : e ∉ p₂.edges := Finset.disjoint_left.mp h'.1 h1
        simp [h1, h2]
      · by_cases h2 : e ∈ p₂.edges <;> simp [h1, h2]
    · simp only [flipAltPath, Finset.image_image]
      exact Finset.image_congr fun f _ => flipUFan3AltPath_comm (Or.inr h') f

/-- Order independence of `modifyBatchUFan3` for any permutation of a pairwise-compatible list. -/
theorem modifyBatchUFan3_perm [DecidableEq V] [DecidableEq E]
    {ps₁ ps₂ : List (AltPathSpec V E)} (hperm : ps₁.Perm ps₂)
    (hcompat : ∀ p₁ ∈ ps₁, ∀ p₂ ∈ ps₁, AltPathCompat p₁ p₂) (f : UFan3 V E) :
    modifyBatchUFan3 ps₁ f = modifyBatchUFan3 ps₂ f := by
  induction hperm generalizing f with
  | nil => rfl
  | cons p _ ih =>
    simp only [modifyBatchUFan3, List.foldl_cons]
    exact ih (fun a ha b hb => hcompat a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) _
  | swap p₁ p₂ l =>
    simp only [modifyBatchUFan3, List.foldl_cons]
    rw [flipUFan3AltPath_comm
      (hcompat p₂ (List.mem_cons_self ..) p₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) f]
  | trans hp₁₂ hp₂₃ ih₁ ih₂ =>
    have hcompat₂ : ∀ a ∈ _, ∀ b ∈ _, AltPathCompat a b := fun a ha b hb =>
      hcompat a (hp₁₂.mem_iff.mpr ha) b (hp₁₂.mem_iff.mpr hb)
    exact (ih₁ hcompat f).trans (ih₂ hcompat₂ f)

/-- Order independence of `Modify-Types` (`modifyBatch`) for any permutation of a
pairwise-compatible list of paths (Footnote 4 of Section 5.1, "flipping simultaneously"). -/
theorem modifyBatch_perm [DecidableEq V] [DecidableEq E]
    {ps₁ ps₂ : List (AltPathSpec V E)} (hperm : ps₁.Perm ps₂)
    (hcompat : ∀ p₁ ∈ ps₁, ∀ p₂ ∈ ps₁, AltPathCompat p₁ p₂)
    (χ : E → Option ℕ) (U : Finset (UFan3 V E)) :
    modifyBatch χ U ps₁ = modifyBatch χ U ps₂ := by
  induction hperm generalizing χ U with
  | nil => rfl
  | cons p _ ih =>
    simp only [modifyBatch_cons]
    exact ih (fun a ha b hb => hcompat a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      _ _
  | swap p₁ p₂ l =>
    simp only [modifyBatch_cons]
    have hcomm := flipAltPath_comm
      (hcompat p₂ (List.mem_cons_self ..) p₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) χ U
    dsimp only at hcomm
    rw [hcomm]
  | trans hp₁₂ hp₂₃ ih₁ ih₂ =>
    have hcompat₂ : ∀ a ∈ _, ∀ b ∈ _, AltPathCompat a b := fun a ha b hb =>
      hcompat a (hp₁₂.mem_iff.mpr ha) b (hp₁₂.mem_iff.mpr hb)
    exact (ih₁ hcompat χ U).trans (ih₂ hcompat₂ χ U)

/-! ### Effect of `modifyBatchUFan3` on a single vertex's color -/

theorem colorAt_flipUFan3AltPath_of_mem [DecidableEq V] (p : AltPathSpec V E) (f : UFan3 V E)
    {z : V} (hz : z ∈ p.ends) :
    (flipUFan3AltPath p f).colorAt z = swapColor p.c₁ p.c₂ (f.colorAt z) := by
  rcases p with ⟨a, b, e, s⟩
  induction e using Sym2.ind with
  | _ x y =>
    rw [Sym2.mem_iff] at hz
    exact colorAt_flipUFan3_of_mem a b x y f hz

theorem colorAt_flipUFan3AltPath_of_not_mem [DecidableEq V] (p : AltPathSpec V E) (f : UFan3 V E)
    {z : V} (hz : z ∉ p.ends) :
    (flipUFan3AltPath p f).colorAt z = f.colorAt z := by
  rcases p with ⟨a, b, e, s⟩
  induction e using Sym2.ind with
  | _ x y =>
    rw [Sym2.mem_iff, not_or] at hz
    exact colorAt_flipUFan3_of_ne a b x y f hz.1 hz.2

theorem colorAt_flipUFan3AltPath_of_ne_colors [DecidableEq V] (p : AltPathSpec V E)
    {f : UFan3 V E} {z : V} {c : ℕ} (hfc : f.colorAt z = some c)
    (hc₁ : c ≠ p.c₁) (hc₂ : c ≠ p.c₂) :
    (flipUFan3AltPath p f).colorAt z = some c := by
  by_cases hz : z ∈ p.ends
  · rw [colorAt_flipUFan3AltPath_of_mem p f hz, hfc, swapColor_some_of_ne hc₁ hc₂]
  · rw [colorAt_flipUFan3AltPath_of_not_mem p f hz, hfc]

/-- If no path in `ps` has `z` as an endpoint and `c` among its two colors, then
`modifyBatchUFan3 ps` preserves `f.colorAt z = some c`. -/
theorem colorAt_modifyBatchUFan3_of_none_hit [DecidableEq V] {ps : List (AltPathSpec V E)}
    {f : UFan3 V E} {z : V} {c : ℕ} (hfc : f.colorAt z = some c)
    (hno : ∀ p ∈ ps, z ∈ p.ends → c ≠ p.c₁ ∧ c ≠ p.c₂) :
    (modifyBatchUFan3 ps f).colorAt z = some c := by
  induction ps generalizing f with
  | nil => exact hfc
  | cons p ps ih =>
    simp only [modifyBatchUFan3, List.foldl_cons]
    have hstep : (flipUFan3AltPath p f).colorAt z = some c := by
      by_cases hz : z ∈ p.ends
      · have hne := hno p (List.mem_cons_self ..) hz
        exact colorAt_flipUFan3AltPath_of_ne_colors p hfc hne.1 hne.2
      · rw [colorAt_flipUFan3AltPath_of_not_mem p f hz, hfc]
    exact ih hstep fun q hq => hno q (List.mem_cons_of_mem _ hq)

/-- If `ps` is duplicate-free and pairwise compatible, and `p ∈ ps` hits `(z, c)` (meaning
`z ∈ p.ends` and `c ∈ {p.c₁, p.c₂}`), then no other path in `ps` affects `(z, c)` or its swapped
color, so `(modifyBatchUFan3 ps f).colorAt z = some (swapNat p.c₁ p.c₂ c)`. -/
theorem colorAt_modifyBatchUFan3_of_hit [DecidableEq V] [DecidableEq E]
    {ps : List (AltPathSpec V E)} (hnodup : ps.Nodup)
    (hcompat : ∀ p₁ ∈ ps, ∀ p₂ ∈ ps, AltPathCompat p₁ p₂)
    {f : UFan3 V E} {z : V} {c : ℕ} (hfc : f.colorAt z = some c)
    {p : AltPathSpec V E} (hp : p ∈ ps) (hz : z ∈ p.ends) (hc : c = p.c₁ ∨ c = p.c₂) :
    (modifyBatchUFan3 ps f).colorAt z = some (swapNat p.c₁ p.c₂ c) := by
  obtain ⟨ps', hperm⟩ : ∃ ps', ps.Perm (p :: ps') := ⟨ps.erase p, List.perm_cons_erase hp⟩
  rw [modifyBatchUFan3_perm hperm hcompat f]
  simp only [modifyBatchUFan3, List.foldl_cons]
  have hnodup' : (p :: ps').Nodup := hperm.nodup_iff.mp hnodup
  have hp_not_mem : p ∉ ps' := (List.nodup_cons.mp hnodup').1
  have hstep : (flipUFan3AltPath p f).colorAt z = some (swapNat p.c₁ p.c₂ c) := by
    rw [colorAt_flipUFan3AltPath_of_mem p f hz, hfc, swapColor_some_eq_some_swapNat]
  apply colorAt_modifyBatchUFan3_of_none_hit hstep
  intro q hq hzq
  have hq_ps : q ∈ ps := hperm.mem_iff.mpr (List.mem_cons_of_mem _ hq)
  have hp_ne_q : p ≠ q := fun heq => hp_not_mem (heq ▸ hq)
  rcases hcompat p hp q hq_ps with heq | ⟨_, hcol | hends⟩
  · exact absurd heq hp_ne_q
  · rcases hc with rfl | rfl
    · rw [swapNat_left]; exact ⟨hcol.2.2.1, hcol.2.2.2⟩
    · rw [swapNat_right]; exact ⟨hcol.1, hcol.2.1⟩
  · exact absurd hzq (hends z hz)

/-! ### Preservation of `IsPartialColoring`, `uncolored`, and `IsSeparable` along a compatible list -/

theorem modifyBatch_preserves_invariants [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U : Finset (UFan3 V E)} (hU : IsSeparable G μ χ U)
    {ps : List (AltPathSpec V E)} (hnodup : ps.Nodup)
    (hspec : ∀ p ∈ ps, IsMaxAltPathSpec G μ χ p)
    (hcompat : ∀ p₁ ∈ ps, ∀ p₂ ∈ ps, p₁ ≠ p₂ →
      (p₁.c₁ = p₂.c₁ ∧ p₁.c₂ = p₂.c₂) ∨
      (p₁.c₁ ≠ p₂.c₁ ∧ p₁.c₁ ≠ p₂.c₂ ∧ p₁.c₂ ≠ p₂.c₁ ∧ p₁.c₂ ≠ p₂.c₂)) :
    let res := modifyBatch χ U ps
    G.IsPartialColoring μ res.1 ∧
    G.uncolored res.1 = G.uncolored χ ∧
    IsSeparable G μ res.1 res.2 := by
  induction ps generalizing χ U with
  | nil => exact ⟨hχ, rfl, hU⟩
  | cons p ps ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hp_not_mem, hnodup_tl⟩ := hnodup
    have hp := hspec p (List.mem_cons_self ..)
    obtain ⟨x, y, P, hP, _, hfl⟩ := hp.flipAltPath_eq U
    have h34 := lemma_3_4 hχ hU hP
    rw [← hfl] at h34
    have huncol : G.uncolored (flipAltPath χ U p).1 = G.uncolored χ := by
      have h1 : (flipAltPath χ U p).1 = flipPath χ p.c₁ p.c₂ P := by rw [hfl]; rfl
      rw [h1, EdgeGraph.uncolored_flipPath]
    have hspec_tl : ∀ q ∈ ps, IsMaxAltPathSpec G μ (flipAltPath χ U p).1 q := by
      intro q hq
      have hpq : p ≠ q := fun heq => hp_not_mem (heq ▸ hq)
      have hq_spec := hspec q (List.mem_cons_of_mem _ hq)
      rcases hcompat p (List.mem_cons_self ..) q (List.mem_cons_of_mem _ hq) hpq with
        ⟨hc₁, hc₂⟩ | ⟨h11, h12, h21, h22⟩
      · exact (hp.eq_or_compat_of_same_colors hχ hq_spec hc₁ hc₂).2 hpq U
      · exact (hp.compat_of_disjoint_colors hq_spec h11 h12 h21 h22).2 U
    have hcompat_tl : ∀ p₁ ∈ ps, ∀ p₂ ∈ ps, p₁ ≠ p₂ →
        (p₁.c₁ = p₂.c₁ ∧ p₁.c₂ = p₂.c₂) ∨
        (p₁.c₁ ≠ p₂.c₁ ∧ p₁.c₁ ≠ p₂.c₂ ∧ p₁.c₂ ≠ p₂.c₁ ∧ p₁.c₂ ≠ p₂.c₂) :=
      fun p₁ h1 p₂ h2 => hcompat p₁ (List.mem_cons_of_mem _ h1) p₂ (List.mem_cons_of_mem _ h2)
    have hres := ih h34.1 h34.2.1 hnodup_tl hspec_tl hcompat_tl
    simp only [modifyBatch_cons]
    exact ⟨hres.1, hres.2.1.trans huncol, hres.2.2⟩

/-! ### Structure of `computePaths` and Claim 5.1 -/

/-- Helper: target block in `{2k - 1, 2k}` assigned by repaired Algorithm 2 to block `a ∈ {i, i'}`
within a batch `𝒰_{i, i'}`. -/
def targetBlockOfPair (k i i' a : ℕ) : ℕ :=
  let ℓ := targetBlocksOrdered k (min i i') (max i i')
  if a = min i i' then ℓ.1 else ℓ.2

theorem blockIdx_pair_of_mem_ufansOfBlockPair [DecidableEq V] {G : EdgeGraph V E} {μ η i i' : ℕ}
    (hr : 0 < blockSize μ η) (hi : 1 ≤ i) (hi' : 1 ≤ i')
    {χ : E → Option ℕ} {U : Finset (UFan3 V E)} {f : UFan3 V E}
    (hf : IsUFan G μ χ f) (hfmem : f ∈ ufansOfBlockPair μ η i i' U) :
    (colorBlockIdx μ η f.colorCenter = i ∧ colorBlockIdx μ η f.colorLeaf₁ = i') ∨
    (colorBlockIdx μ η f.colorCenter = i' ∧ colorBlockIdx μ η f.colorLeaf₁ = i) := by
  have ht := (Finset.mem_filter.mp hfmem).2
  have hc1 : 1 ≤ f.colorCenter :=
    (Finset.mem_Icc.mp (hf.toIsDamagedUFan.colorAt_mem_Icc (UFan3.colorAt_center f))).1
  have hc2 : 1 ≤ f.colorLeaf₁ :=
    (Finset.mem_Icc.mp
      (hf.toIsDamagedUFan.colorAt_mem_Icc (UFan3.colorAt_leaf₁ hf.center_ne_leaf₁))).1
  rcases hf.type_mem_colorTypes_iff.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨(mem_colorBlock_iff_idx_eq hr hi hc1).mp h1,
                  (mem_colorBlock_iff_idx_eq hr hi' hc2).mp h2⟩
  · exact Or.inr ⟨(mem_colorBlock_iff_idx_eq hr hi' hc1).mp h1,
                  (mem_colorBlock_iff_idx_eq hr hi hc2).mp h2⟩

theorem blockPair_nonSocial_cond {μ η i i' k : ℕ}
    (hi : i ∈ Finset.Icc 1 (2 * η)) (hi' : i' ∈ Finset.Icc 1 (2 * η))
    (hk : k ∈ Finset.Icc 1 η)
    {U : Finset (UFan3 V E)} {f : UFan3 V E}
    (hfmem : f ∈ ufansOfBlockPair μ η i i' U) (hnsoc : ¬ IsSocial μ η f) :
    i ≠ i' ∧ ¬ ((i = 2 * k - 1 ∧ i' = 2 * k) ∨ (i = 2 * k ∧ i' = 2 * k - 1)) := by
  have ht := (Finset.mem_filter.mp hfmem).2
  refine ⟨?_, ?_⟩
  · intro heq; subst heq
    exact hnsoc (Or.inl ⟨i, hi, ht⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hnsoc (Or.inr ⟨k, hk, ht⟩)
    · rw [colorTypes_comm] at ht
      exact hnsoc (Or.inr ⟨k, hk, ht⟩)

/-- Structural characterization of every path `p ∈ computePaths G μ η χ k f` for a non-social u-fan
`f ∈ 𝒰_{i, i'} \ Û`. -/
theorem mem_computePaths_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η i i' k : ℕ}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hi : i ∈ Finset.Icc 1 (2 * η)) (hi' : i' ∈ Finset.Icc 1 (2 * η))
    (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U : Finset (UFan3 V E)} {f : UFan3 V E}
    (hf : IsUFan G μ χ f) (hfmem : f ∈ ufansOfBlockPair μ η i i' U) (hnsoc : ¬ IsSocial μ η f)
    {p : AltPathSpec V E} (hp : p ∈ computePaths G μ η χ k f) :
    ∃ (a j : ℕ) (x : V),
      (a = i ∨ a = i') ∧
      a ≠ 2 * k - 1 ∧ a ≠ 2 * k ∧
      j ∈ Finset.Icc 1 (blockSize μ η) ∧
      x ∈ f.vertices ∧
      f.colorAt x = some (blockColor μ η a j) ∧
      let ℓ := targetBlockOfPair k i i' a
      (ℓ = 2 * k - 1 ∨ ℓ = 2 * k) ∧
      ℓ ≠ a ∧
      p = maxAltPathSpec G μ χ (blockColor μ η ℓ j) (blockColor μ η a j) x ∧
      IsMaxAltPathSpec G μ χ p ∧
      p.c₁ = min (blockColor μ η ℓ j) (blockColor μ η a j) ∧
      p.c₂ = max (blockColor μ η ℓ j) (blockColor μ η a j) ∧
      p.c₁ < p.c₂ := by
  have hr : 0 < blockSize μ η := blockSize_pos hη hμ
  have hi_b := Finset.mem_Icc.mp hi
  have hi'_b := Finset.mem_Icc.mp hi'
  have hk_b := Finset.mem_Icc.mp hk
  have hcond := blockPair_nonSocial_cond hi hi' hk hfmem hnsoc
  have hidx := blockIdx_pair_of_mem_ufansOfBlockPair hr hi_b.1 hi'_b.1 hf hfmem
  have hc_u_pos : 1 ≤ f.colorCenter :=
    (Finset.mem_Icc.mp (hf.toIsDamagedUFan.colorAt_mem_Icc (UFan3.colorAt_center f))).1
  have hc_v_pos : 1 ≤ f.colorLeaf₁ :=
    (Finset.mem_Icc.mp
      (hf.toIsDamagedUFan.colorAt_mem_Icc (UFan3.colorAt_leaf₁ hf.center_ne_leaf₁))).1
  set i_u := colorBlockIdx μ η f.colorCenter
  set j_u := colorBlockOffset μ η f.colorCenter
  set i_v := colorBlockIdx μ η f.colorLeaf₁
  set j_v := colorBlockOffset μ η f.colorLeaf₁
  have hminmax : min i_u i_v = min i i' ∧ max i_u i_v = max i i' := by
    rcases hidx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨rfl, rfl⟩
    · rw [h1, h2, min_comm, max_comm]; exact ⟨rfl, rfl⟩
  have hℓu_eq : (targetBlocks k i_u i_v).1 = targetBlockOfPair k i i' i_u := by
    unfold targetBlocks targetBlockOfPair
    rw [hminmax.1, hminmax.2]
    rcases hidx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hle : i ≤ i'
      · simp [h1, h2, hle]
      · simp [h1, h2, hle, min_eq_right (le_of_not_ge hle), hcond.1]
    · by_cases hle : i' ≤ i
      · simp [h1, h2, hle]
      · simp [h1, h2, hle, min_eq_left (le_of_not_ge hle), hcond.1.symm]
  have hℓv_eq : (targetBlocks k i_u i_v).2 = targetBlockOfPair k i i' i_v := by
    unfold targetBlocks targetBlockOfPair
    rw [hminmax.1, hminmax.2]
    rcases hidx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hle : i ≤ i'
      · simp [h1, h2, hle, hcond.1.symm]
      · simp [h1, h2, hle, min_eq_right (le_of_not_ge hle)]
    · by_cases hle : i' ≤ i
      · simp [h1, h2, hle, hcond.1]
      · simp [h1, h2, hle, min_eq_left (le_of_not_ge hle)]
  have hne_uv : i_u ≠ i_v := by
    rcases hidx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact h1.symm ▸ h2.symm ▸ hcond.1;
      exact h1.symm ▸ h2.symm ▸ hcond.1.symm]
  have hna_uv : ¬ ((i_u = 2 * k - 1 ∧ i_v = 2 * k) ∨ (i_u = 2 * k ∧ i_v = 2 * k - 1)) := by
    rcases hidx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hcond.2
    · rw [h1, h2]; rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · exact hcond.2 (Or.inr ⟨h4, h3⟩)
      · exact hcond.2 (Or.inl ⟨h4, h3⟩)
  have hts := targetBlocks_spec hk_b.1 hne_uv hna_uv
  unfold computePaths at hp
  dsimp only at hp
  rw [Finset.mem_union] at hp
  rcases hp with hpu | hpvw
  · split_ifs at hpu with h1
    · simp at hpu
    · rw [Finset.mem_singleton] at hpu
      have hiu_out : i_u ≠ 2 * k - 1 ∧ i_u ≠ 2 * k :=
        ⟨fun h => h1 (hts.2.2.1.mpr (Or.inl h)), fun h => h1 (hts.2.2.1.mpr (Or.inr h))⟩
      have hℓu_in : (targetBlocks k i_u i_v).1 = 2 * k - 1 ∨
          (targetBlocks k i_u i_v).1 = 2 * k := by
        rcases hts.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
      have hju : j_u ∈ Finset.Icc 1 (blockSize μ η) := colorBlockOffset_mem hr
      have hcol_u : blockColor μ η i_u j_u = f.colorCenter := blockColor_idx_offset hc_u_pos
      have hℓu_Icc : (targetBlocks k i_u i_v).1 ∈ Finset.Icc 1 (2 * η) :=
        Finset.mem_Icc.mpr (by rcases hℓu_in with h | h <;> omega)
      have hiu_Icc : i_u ∈ Finset.Icc 1 (2 * η) := by
        rcases hidx with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact h.symm ▸ hi; exact h.symm ▸ hi']
      have hα := blockColor_mem_Icc_mu hℓu_Icc hju
      have hβ := blockColor_mem_Icc_mu hiu_Icc hju
      have hne_col : blockColor μ η (targetBlocks k i_u i_v).1 j_u ≠ blockColor μ η i_u j_u :=
        fun heq => h1 (blockColor_inj (Finset.mem_Icc.mp hℓu_Icc).1 (Finset.mem_Icc.mp hiu_Icc).1
          hju hju heq).1
      have hp_eq : p = maxAltPathSpec G μ χ
          (blockColor μ η (targetBlockOfPair k i i' i_u) j_u) (blockColor μ η i_u j_u) f.center := by
        rw [hpu, ← hℓu_eq, hcol_u]
      refine ⟨i_u, j_u, f.center,
        by rcases hidx with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h],
        hiu_out.1, hiu_out.2, hju, by simp [UFan3.vertices],
        by rw [UFan3.colorAt_center, hcol_u], ?_, ?_, hp_eq, ?_, ?_, ?_, ?_⟩
      · rw [← hℓu_eq]; exact hℓu_in
      · rw [← hℓu_eq]; exact h1
      · rw [hp_eq, ← hℓu_eq]
        exact maxAltPathSpec_isMaxAltPathSpec hχ hα hβ (Or.inr (hcol_u ▸ hf.colorCenter_miss))
      · rw [hp_eq]; rfl
      · rw [hp_eq]; rfl
      · rw [hp_eq, ← hℓu_eq]
        dsimp only [maxAltPathSpec, mkAltPathSpec]
        omega
  · split_ifs at hpvw with h2
    · simp at hpvw
    · have hiv_out : i_v ≠ 2 * k - 1 ∧ i_v ≠ 2 * k :=
        ⟨fun h => h2 (hts.2.2.2.1.mpr (Or.inl h)), fun h => h2 (hts.2.2.2.1.mpr (Or.inr h))⟩
      have hℓv_in : (targetBlocks k i_u i_v).2 = 2 * k - 1 ∨
          (targetBlocks k i_u i_v).2 = 2 * k := by
        rcases hts.1 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h]
      have hjv : j_v ∈ Finset.Icc 1 (blockSize μ η) := colorBlockOffset_mem hr
      have hcol_v : blockColor μ η i_v j_v = f.colorLeaf₁ := blockColor_idx_offset hc_v_pos
      have hℓv_Icc : (targetBlocks k i_u i_v).2 ∈ Finset.Icc 1 (2 * η) :=
        Finset.mem_Icc.mpr (by rcases hℓv_in with h | h <;> omega)
      have hiv_Icc : i_v ∈ Finset.Icc 1 (2 * η) := by
        rcases hidx with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h.symm ▸ hi'; exact h.symm ▸ hi]
      have hα := blockColor_mem_Icc_mu hℓv_Icc hjv
      have hβ := blockColor_mem_Icc_mu hiv_Icc hjv
      have hne_col : blockColor μ η (targetBlocks k i_u i_v).2 j_v ≠ blockColor μ η i_v j_v :=
        fun heq => h2 (blockColor_inj (Finset.mem_Icc.mp hℓv_Icc).1 (Finset.mem_Icc.mp hiv_Icc).1
          hjv hjv heq).1
      rw [Finset.mem_insert, Finset.mem_singleton] at hpvw
      rcases hpvw with hpv | hpw
      · have hp_eq : p = maxAltPathSpec G μ χ
            (blockColor μ η (targetBlockOfPair k i i' i_v) j_v) (blockColor μ η i_v j_v) f.leaf₁ := by
          rw [hpv, ← hℓv_eq, hcol_v]
        refine ⟨i_v, j_v, f.leaf₁,
          by rcases hidx with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h],
          hiv_out.1, hiv_out.2, hjv, by simp [UFan3.vertices],
          by rw [UFan3.colorAt_leaf₁ hf.center_ne_leaf₁, hcol_v], ?_, ?_, hp_eq, ?_, ?_, ?_, ?_⟩
        · rw [← hℓv_eq]; exact hℓv_in
        · rw [← hℓv_eq]; exact h2
        · rw [hp_eq, ← hℓv_eq]
          exact maxAltPathSpec_isMaxAltPathSpec hχ hα hβ (Or.inr (hcol_v ▸ hf.colorLeaf₁_miss))
        · rw [hp_eq]; rfl
        · rw [hp_eq]; rfl
        · rw [hp_eq, ← hℓv_eq]
          dsimp only [maxAltPathSpec, mkAltPathSpec]
          omega
      · have hcol_w : blockColor μ η i_v j_v = f.colorLeaf₂ :=
          hcol_v.trans hf.colorLeaf₁_eq_leaf₂
        have hp_eq : p = maxAltPathSpec G μ χ
            (blockColor μ η (targetBlockOfPair k i i' i_v) j_v) (blockColor μ η i_v j_v) f.leaf₂ := by
          rw [hpw, ← hℓv_eq, hcol_w]
        refine ⟨i_v, j_v, f.leaf₂,
          by rcases hidx with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h],
          hiv_out.1, hiv_out.2, hjv, by simp [UFan3.vertices],
          by rw [UFan3.colorAt_leaf₂ hf.center_ne_leaf₂ hf.leaf₁_ne_leaf₂, hcol_w],
          ?_, ?_, hp_eq, ?_, ?_, ?_, ?_⟩
        · rw [← hℓv_eq]; exact hℓv_in
        · rw [← hℓv_eq]; exact h2
        · rw [hp_eq, ← hℓv_eq]
          exact maxAltPathSpec_isMaxAltPathSpec hχ hα hβ (Or.inr (hcol_w ▸ hf.colorLeaf₂_miss))
        · rw [hp_eq]; rfl
        · rw [hp_eq]; rfl
        · rw [hp_eq, ← hℓv_eq]
          dsimp only [maxAltPathSpec, mkAltPathSpec]
          omega

/-- Stronger form of **Claim 5.1** (Section 5.1, `cl:disjoint paths`):
for any two u-fans `f, f' ∈ 𝒰_{i,i'} \ Û` and paths `p ∈ 𝒫_k(f)`, `p' ∈ 𝒫_k(f')`, either
`(p.c₁, p.c₂) = (p'.c₁, p'.c₂)` or `{p.c₁, p.c₂}` and `{p'.c₁, p'.c₂}` are disjoint; in either
case `AltPathCompat p p'` holds.

Departure from the paper: proved for repaired Algorithm 2 (`targetBlocks` / `computePaths`). See
`corrections/paper.md`, "Algorithm 2 and Claim 5.1, u-fans of both orientations". -/
theorem claim_5_1_strong [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η i i' k : ℕ}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hi : i ∈ Finset.Icc 1 (2 * η)) (hi' : i' ∈ Finset.Icc 1 (2 * η))
    (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U)
    {f f' : UFan3 V E}
    (hf : f ∈ ufansOfBlockPair μ η i i' U \ socialUFans μ η U)
    (hf' : f' ∈ ufansOfBlockPair μ η i i' U \ socialUFans μ η U)
    {p p' : AltPathSpec V E}
    (hp : p ∈ computePaths G μ η χ k f) (hp' : p' ∈ computePaths G μ η χ k f') :
    AltPathCompat p p' ∧
    ((p.c₁ = p'.c₁ ∧ p.c₂ = p'.c₂) ∨
     (p.c₁ ≠ p'.c₁ ∧ p.c₁ ≠ p'.c₂ ∧ p.c₂ ≠ p'.c₁ ∧ p.c₂ ≠ p'.c₂)) := by
  have hf_mem := (Finset.mem_sdiff.mp hf).1
  have hf_U := (Finset.mem_filter.mp hf_mem).1
  have hnsoc : ¬ IsSocial μ η f := fun h =>
    (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr ⟨hf_U, h⟩)
  have hf'_mem := (Finset.mem_sdiff.mp hf').1
  have hf'_U := (Finset.mem_filter.mp hf'_mem).1
  have hnsoc' : ¬ IsSocial μ η f' := fun h =>
    (Finset.mem_sdiff.mp hf').2 (Finset.mem_filter.mpr ⟨hf'_U, h⟩)
  obtain ⟨a, j, x, ha, ha1, ha2, hj, _, _, hℓ, _, _, hspec, hc₁, hc₂, _⟩ :=
    mem_computePaths_spec hη hμ hi hi' hk hχ (hU.mem_ufan f hf_U) hf_mem hnsoc hp
  obtain ⟨a', j', x', ha', ha'1, ha'2, hj', _, _, hℓ', _, _, hspec', hc₁', hc₂', _⟩ :=
    mem_computePaths_spec hη hμ hi hi' hk hχ (hU.mem_ufan f' hf'_U) hf'_mem hnsoc' hp'
  have hk_b := Finset.mem_Icc.mp hk
  have hi_b := Finset.mem_Icc.mp hi
  have hi'_b := Finset.mem_Icc.mp hi'
  by_cases heq : a = a' ∧ j = j'
  · rcases heq with ⟨rfl, rfl⟩
    have h1 : p.c₁ = p'.c₁ := hc₁.trans hc₁'.symm
    have h2 : p.c₂ = p'.c₂ := hc₂.trans hc₂'.symm
    exact ⟨(hspec.eq_or_compat_of_same_colors hχ hspec' h1 h2).1, Or.inl ⟨h1, h2⟩⟩
  · have hℓ_pos : 1 ≤ targetBlockOfPair k i i' a := by rcases hℓ with h | h <;> omega
    have hℓ'_pos : 1 ≤ targetBlockOfPair k i i' a' := by rcases hℓ' with h | h <;> omega
    have ha_pos : 1 ≤ a := by rcases ha with rfl | rfl <;> omega
    have ha'_pos : 1 ≤ a' := by rcases ha' with rfl | rfl <;> omega
    have hℓ_ne_a' : blockColor μ η (targetBlockOfPair k i i' a) j ≠ blockColor μ η a' j' := by
      intro h
      have hblk := (blockColor_inj hℓ_pos ha'_pos hj hj' h).1
      rcases hℓ with h1 | h1 <;> [exact ha'1 (hblk.symm.trans h1); exact ha'2 (hblk.symm.trans h1)]
    have ha_ne_ℓ' : blockColor μ η a j ≠ blockColor μ η (targetBlockOfPair k i i' a') j' := by
      intro h
      have hblk := (blockColor_inj ha_pos hℓ'_pos hj hj' h).1
      rcases hℓ' with h1 | h1 <;> [exact ha1 (hblk.trans h1); exact ha2 (hblk.trans h1)]
    have hℓ_ne_ℓ' : blockColor μ η (targetBlockOfPair k i i' a) j ≠
        blockColor μ η (targetBlockOfPair k i i' a') j' := by
      intro h
      obtain ⟨hblk, hj_eq⟩ := blockColor_inj hℓ_pos hℓ'_pos hj hj' h
      have hne_a : a ≠ a' := fun haeq => heq ⟨haeq, hj_eq⟩
      unfold targetBlockOfPair targetBlocksOrdered at hblk
      have hne_ii' : i ≠ i' := (blockPair_nonSocial_cond hi hi' hk hf_mem hnsoc).1
      rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
      · exact hne_a rfl
      · split_ifs at hblk <;> dsimp only at hblk <;> omega
      · split_ifs at hblk <;> dsimp only at hblk <;> omega
      · exact hne_a rfl
    have ha_ne_a' : blockColor μ η a j ≠ blockColor μ η a' j' :=
      fun h => heq (blockColor_inj ha_pos ha'_pos hj hj' h)
    have hdisj_col : p.c₁ ≠ p'.c₁ ∧ p.c₁ ≠ p'.c₂ ∧ p.c₂ ≠ p'.c₁ ∧ p.c₂ ≠ p'.c₂ := by
      rw [hc₁, hc₂, hc₁', hc₂']
      rcases min_choice (blockColor μ η (targetBlockOfPair k i i' a) j) (blockColor μ η a j)
        with h1 | h1 <;>
      rcases max_choice (blockColor μ η (targetBlockOfPair k i i' a) j) (blockColor μ η a j)
        with h2 | h2 <;>
      rcases min_choice (blockColor μ η (targetBlockOfPair k i i' a') j') (blockColor μ η a' j')
        with h3 | h3 <;>
      rcases max_choice (blockColor μ η (targetBlockOfPair k i i' a') j') (blockColor μ η a' j')
        with h4 | h4 <;>
      rw [h1, h2, h3, h4] <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩
    exact ⟨(hspec.compat_of_disjoint_colors hspec' hdisj_col.1 hdisj_col.2.1 hdisj_col.2.2.1
      hdisj_col.2.2.2).1, Or.inr hdisj_col⟩

/-- **Claim 5.1** (Section 5.1, `cl:disjoint paths`):
For any u-fans `f, f' ∈ 𝒰_{i,i'} \ Û`, `p ∈ 𝒫_k(f)` and `p' ∈ 𝒫_k(f')`, the alternating paths
`p` and `p'` are either edge-disjoint or the same.

Departure from the paper: proved for repaired Algorithm 2 (`targetBlocks` / `computePaths`). See
`corrections/paper.md`, "Algorithm 2 and Claim 5.1, u-fans of both orientations". -/
theorem claim_5_1 [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η i i' k : ℕ}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hi : i ∈ Finset.Icc 1 (2 * η)) (hi' : i' ∈ Finset.Icc 1 (2 * η))
    (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U)
    {f f' : UFan3 V E}
    (hf : f ∈ ufansOfBlockPair μ η i i' U \ socialUFans μ η U)
    (hf' : f' ∈ ufansOfBlockPair μ η i i' U \ socialUFans μ η U)
    {p p' : AltPathSpec V E}
    (hp : p ∈ computePaths G μ η χ k f) (hp' : p' ∈ computePaths G μ η χ k f') :
    Disjoint p.edges p'.edges ∨ p = p' := by
  rcases (claim_5_1_strong hη hμ hi hi' hk hχ hU hf hf' hp hp').1 with heq | ⟨hdisj, _⟩
  · exact Or.inr heq
  · exact Or.inl hdisj

/-- **Simultaneous flipping of a batch** (Footnote 4 of Section 5.1, `amplify.tex:89`):
For any batch `V' ⊆ 𝒰_{i,i'} \ Û`, the coloring and collection returned by `Modify-Types(V', k)`
do not depend on the order of the duplicate-free listing `ps` of `𝒫_k(V')`. -/
theorem modifyBatch_eq_of_toFinset_eq [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ η i i' k : ℕ}
    (hη : 1 ≤ η) (hμ : 2 * η ≤ μ)
    (hi : i ∈ Finset.Icc 1 (2 * η)) (hi' : i' ∈ Finset.Icc 1 (2 * η))
    (hk : k ∈ Finset.Icc 1 η)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ)
    {U V' : Finset (UFan3 V E)} (hU : IsSeparableUFans G μ χ U)
    (hV' : V' ⊆ ufansOfBlockPair μ η i i' U \ socialUFans μ η U)
    {ps₁ ps₂ : List (AltPathSpec V E)}
    (hnd₁ : ps₁.Nodup) (hnd₂ : ps₂.Nodup)
    (heq₁ : ps₁.toFinset = batchPaths G μ η χ k V')
    (heq₂ : ps₂.toFinset = batchPaths G μ η χ k V') :
    modifyBatch χ U ps₁ = modifyBatch χ U ps₂ := by
  have hperm : ps₁.Perm ps₂ := (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun p => by
    rw [← List.mem_toFinset, ← List.mem_toFinset, heq₁, heq₂]
  refine modifyBatch_perm hperm ?_ χ U
  intro p₁ hp₁ p₂ hp₂
  obtain ⟨f₁, hf₁V, hp₁f⟩ := Finset.mem_biUnion.mp (heq₁ ▸ List.mem_toFinset.mpr hp₁)
  obtain ⟨f₂, hf₂V, hp₂f⟩ := Finset.mem_biUnion.mp (heq₁ ▸ List.mem_toFinset.mpr hp₂)
  exact (claim_5_1_strong hη hμ hi hi' hk hχ hU (hV' hf₁V) (hV' hf₂V) hp₁f hp₂f).1

end VizingDet
