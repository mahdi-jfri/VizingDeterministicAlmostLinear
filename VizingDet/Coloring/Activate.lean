module

public import VizingDet.Coloring.UFan

/-!
# Basic facts on u-fans, activation, and separable collections (Section 3.2)

This file proves the basic properties of u-fans (`UFan3`), activation (`activateUFan3`), and
separable collections (`IsSeparable`, `IsSeparableUFans`) from Section 3.2 (`prelim.tex`) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2):

* **Key property of u-fans** (`IsUFan.at_most_one_path_ends_at_center`): for a u-fan
  `f = (u, v, w, α, β, β)`, at most one of the maximal `{α, β}`-alternating paths starting at `v`
  or `w` ends at `u`, derived from `Vizing.EdgeGraph.IsUFan.at_most_one_path_ends_at_center`
  through `UFan3.toUFan`.
* **Activation correctness** (`activateUFan3_extends`, `activateUFan3_extends_chosen`,
  `card_uncolored_activateUFan3`): activating a u-fan `f` extends `χ` to the chosen uncolored edge
  of `f`, keeping a proper partial `μ`-edge coloring and reducing the number of uncolored edges
  by `1`, derived from `Vizing.EdgeGraph.activateUFan_extends`.
* **Cardinality and incidence bounds** on separable collections (`IsSeparable.two_mul_card_le_uncolored`,
  `IsSeparable.two_mul_card_le_edges`, `IsSeparable.card_assignedColors3_le_uncoloredIncident`).
* **Palette range of maximal alternating paths** (`isMaxAltPathFrom_colors_mem_Icc`): both colors
  of any maximal `{α, β}`-alternating path lie in `[1, μ]`.
-/

@[expose] public section

namespace VizingDet

open Vizing

variable {V E : Type*}

/-! ### Key property of u-fans and activation (Section 3.2, "Activating U-Fans") -/

/-- **Key property of u-fans** (Section 3.2, "Activating U-Fans"):
for a u-fan `f = (u, v, w, α, β, β)` (`IsUFan`), at most one of the maximal `{α, β}`-alternating
paths starting at `v` or `w` ends at the center `u`. Derived from
`Vizing.EdgeGraph.IsUFan.at_most_one_path_ends_at_center` via `UFan3.toUFan`. -/
theorem IsUFan.at_most_one_path_ends_at_center [DecidableEq V] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ) {f : UFan3 V E} (hf : IsUFan G μ χ f) :
    G.maxAltPathEnd μ χ f.colorCenter f.colorLeaf₁ f.leaf₁ ≠ f.center ∨
    G.maxAltPathEnd μ χ f.colorCenter f.colorLeaf₂ f.leaf₂ ≠ f.center := by
  rw [← hf.colorLeaf₁_eq_leaf₂]
  exact hf.toUFan_isUFan.at_most_one_path_ends_at_center hχ

/-- The edge colored when activating `f` (`f.edge₁` if the maximal alternating path from `f.leaf₁`
does not end at `f.center`, and `f.edge₂` otherwise). -/
noncomputable def activateUFan3Edge [DecidableEq V] (G : EdgeGraph V E) (μ : ℕ)
    (χ : E → Option ℕ) (f : UFan3 V E) : E :=
  if G.maxAltPathEnd μ χ f.colorCenter f.colorLeaf₁ f.leaf₁ ≠ f.center then f.edge₁ else f.edge₂

theorem activateUFan3Edge_mem_edges [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (μ : ℕ)
    (χ : E → Option ℕ) (f : UFan3 V E) :
    activateUFan3Edge G μ χ f ∈ f.edges := by
  unfold activateUFan3Edge UFan3.edges
  split_ifs <;> simp

theorem IsDamagedUFan.activateUFan3Edge_mem_uncolored [DecidableEq V] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {f : UFan3 V E} (hf : IsDamagedUFan G μ χ f) :
    activateUFan3Edge G μ χ f ∈ G.uncolored χ := by
  unfold activateUFan3Edge
  split_ifs
  · exact EdgeGraph.mem_uncolored.mpr ⟨hf.edge₁_mem, hf.uncolored_edge₁⟩
  · exact EdgeGraph.mem_uncolored.mpr ⟨hf.edge₂_mem, hf.uncolored_edge₂⟩

/-- **Activating a u-fan extends `χ`** (Section 3.2, "Activating U-Fans"):
activating `f` extends `χ` to `f.edge₁` (when the path from `f.leaf₁` does not end at `f.center`)
or to `f.edge₂` (otherwise), keeping a proper partial `μ`-edge coloring. Derived from
`Vizing.EdgeGraph.activateUFan_extends` via `UFan3.toUFan`. -/
theorem activateUFan3_extends [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ) {f : UFan3 V E} (hf : IsUFan G μ χ f) :
    (G.maxAltPathEnd μ χ f.colorCenter f.colorLeaf₁ f.leaf₁ ≠ f.center ∧
      G.ExtendsToEdge μ χ (activateUFan3 G μ χ f) f.edge₁) ∨
    (G.maxAltPathEnd μ χ f.colorCenter f.colorLeaf₁ f.leaf₁ = f.center ∧
      G.ExtendsToEdge μ χ (activateUFan3 G μ χ f) f.edge₂) := by
  rw [activateUFan3_eq_activateUFan hf.colorLeaf₁_eq_leaf₂]
  exact EdgeGraph.activateUFan_extends hχ hf.toUFan_isUFan

/-- Activating a u-fan `f` extends `χ` to `activateUFan3Edge G μ χ f`. -/
theorem activateUFan3_extends_chosen [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ) {f : UFan3 V E} (hf : IsUFan G μ χ f) :
    G.ExtendsToEdge μ χ (activateUFan3 G μ χ f) (activateUFan3Edge G μ χ f) := by
  rcases activateUFan3_extends hχ hf with ⟨h1, hext⟩ | ⟨h1, hext⟩
  · simpa [activateUFan3Edge, h1] using hext
  · simpa [activateUFan3Edge, h1] using hext

/-- Uncolored edges after activating `f`: exactly the previously uncolored edges except the newly
colored edge `activateUFan3Edge G μ χ f`. -/
theorem uncolored_activateUFan3 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {f : UFan3 V E} :
    G.uncolored (activateUFan3 G μ χ f) =
      (G.uncolored χ).erase (activateUFan3Edge G μ χ f) := by
  ext e
  simp only [EdgeGraph.mem_uncolored, Finset.mem_erase, activateUFan3, activateUFan3Edge]
  split_ifs with h1
  · by_cases he : e = f.edge₁
    · subst he; simp
    · simp [he, Function.update_of_ne, flipPath_eq_none_iff]
  · by_cases he : e = f.edge₂
    · subst he; simp
    · simp [he, Function.update_of_ne, flipPath_eq_none_iff]

/-- Activating a u-fan decreases the number of uncolored edges by `1`. -/
theorem card_uncolored_activateUFan3 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {f : UFan3 V E} (hf : IsDamagedUFan G μ χ f) :
    (G.uncolored (activateUFan3 G μ χ f)).card + 1 = (G.uncolored χ).card := by
  rw [uncolored_activateUFan3, Finset.card_erase_add_one hf.activateUFan3Edge_mem_uncolored]

/-! ### Cardinality and incidence bounds on separable collections -/

/-- Every (possibly damaged) u-fan has `2` distinct edges. -/
theorem IsDamagedUFan.card_edges [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} {f : UFan3 V E} (hf : IsDamagedUFan G μ χ f) :
    f.edges.card = 2 :=
  Finset.card_pair hf.edge₁_ne_edge₂

/-- Every edge of a (possibly damaged) u-fan is uncolored in `G`. -/
theorem IsDamagedUFan.edges_subset_uncolored [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {μ : ℕ} {χ : E → Option ℕ} {f : UFan3 V E} (hf : IsDamagedUFan G μ χ f) :
    f.edges ⊆ G.uncolored χ := by
  intro e he
  simp only [UFan3.edges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact EdgeGraph.mem_uncolored.mpr ⟨hf.edge₁_mem, hf.uncolored_edge₁⟩
  · exact EdgeGraph.mem_uncolored.mpr ⟨hf.edge₂_mem, hf.uncolored_edge₂⟩

/-- In a separable collection `U`, the `2 * |U|` edges of the u-fans are distinct uncolored edges
of `G`, so `2 * |U| ≤ |uncolored(χ)|`. -/
theorem IsSeparable.two_mul_card_le_uncolored [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)} (hU : IsSeparable G μ χ U) :
    2 * U.card ≤ (G.uncolored χ).card := by
  have hdisj : Set.PairwiseDisjoint (U : Set (UFan3 V E)) UFan3.edges :=
    fun f₁ hf₁ f₂ hf₂ hne => hU.edge_disjoint f₁ hf₁ f₂ hf₂ hne
  have hsub : U.biUnion UFan3.edges ⊆ G.uncolored χ := by
    intro e he
    obtain ⟨f, hfU, hef⟩ := Finset.mem_biUnion.mp he
    exact (hU.mem_damaged f hfU).edges_subset_uncolored hef
  calc 2 * U.card
      = ∑ _f ∈ U, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ = ∑ f ∈ U, f.edges.card := Finset.sum_congr rfl fun f hf => (hU.mem_damaged f hf).card_edges.symm
    _ = (U.biUnion UFan3.edges).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (G.uncolored χ).card := Finset.card_le_card hsub

/-- In a separable collection `U`, `2 * |U| ≤ |E(G)|`. -/
theorem IsSeparable.two_mul_card_le_edges [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)} (hU : IsSeparable G μ χ U) :
    2 * U.card ≤ G.edges.card :=
  le_trans hU.two_mul_card_le_uncolored (Finset.card_le_card (Finset.filter_subset _ _))

/-- For a separable collection `U` (whose members may be damaged), the number of colors `|C_U(x)|`
assigned at vertex `x` is at most the number `d` of uncolored edges incident to `x` (used in the
proof of Claim 3.5). -/
theorem IsSeparable.card_assignedColors3_le_uncoloredIncident [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)}
    (hU : IsSeparable G μ χ U) (x : V) :
    (assignedColors3 U x).card ≤ (G.uncoloredIncident χ x).card := by
  classical
  rcases (assignedColors3 U x).eq_empty_or_nonempty with hemp | ⟨c₀, hc₀⟩
  · simp [hemp]
  have hex : ∀ c ∈ assignedColors3 U x,
      ∃ e ∈ G.uncoloredIncident χ x, ∃ f ∈ U, f.colorAt x = some c ∧ e ∈ f.edges := by
    intro c hc
    obtain ⟨f, hfU, hfc⟩ := mem_assignedColors3.mp hc
    obtain ⟨e, hef, hex'⟩ := (hU.mem_damaged f hfU).exists_uncolored_incident_of_colorAt hfc
    exact ⟨e, hex', f, hfU, hfc, hef⟩
  let e₀ : E := (hex c₀ hc₀).choose
  let φ : ℕ → E := fun c => if hc : c ∈ assignedColors3 U x then (hex c hc).choose else e₀
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro c hc
    simp only [Finset.mem_coe] at hc ⊢
    simp only [φ, hc, ↓reduceDIte]
    exact (hex c hc).choose_spec.1
  · intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_coe] at hc₁ hc₂
    simp only [φ, hc₁, hc₂, ↓reduceDIte] at heq
    obtain ⟨_, f₁, hf₁U, hf₁c, he₁f⟩ := (hex c₁ hc₁).choose_spec
    obtain ⟨_, f₂, hf₂U, hf₂c, he₂f⟩ := (hex c₂ hc₂).choose_spec
    have hf_eq : f₁ = f₂ := by
      by_contra hne
      have hdisj := hU.edge_disjoint f₁ hf₁U f₂ hf₂U hne
      exact Finset.disjoint_left.mp hdisj he₁f (heq ▸ he₂f)
    subst hf_eq
    rw [hf₁c] at hf₂c
    exact Option.some.inj hf₂c

/-! ### Palette range of maximal alternating paths -/

/-- Both colors `α` and `β` of any maximal `{α, β}`-alternating path in a partial `μ`-edge
coloring lie in `[1, μ]`. -/
theorem isMaxAltPathFrom_colors_mem_Icc [DecidableEq V] {G : EdgeGraph V E} {μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring μ χ) {α β : ℕ} {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom μ χ α β x y P) :
    α ∈ Finset.Icc 1 μ ∧ β ∈ Finset.Icc 1 μ := by
  by_cases hnil : P = []
  · have hm := hP.2.1 hnil
    exact ⟨Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hm.1).1,
           Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hm.2).1⟩
  · have hpos : 0 < P.length := List.length_pos_iff.mpr hnil
    have he0 : P[0] ∈ G.edges := hP.1.1.edges_mem (List.getElem_mem hpos)
    rcases (hP.2.2 hnil).1 with hαx | hβx
    · obtain ⟨halt, _⟩ := hP.first_altColors_of_miss hαx hnil
      have hcol : χ P[0] = some β := by simpa using halt 0 hpos
      exact ⟨Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hαx).1, hχ.color_mem_Icc he0 hcol⟩
    · obtain ⟨halt, _⟩ := hP.symm.first_altColors_of_miss hβx hnil
      have hcol : χ P[0] = some α := by simpa using halt 0 hpos
      exact ⟨hχ.color_mem_Icc he0 hcol, Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβx).1⟩

end VizingDet
