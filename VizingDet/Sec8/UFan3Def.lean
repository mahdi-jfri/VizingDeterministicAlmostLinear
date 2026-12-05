module

public import VizingDet.Coloring.Flip
public import VizingDet.Coloring.Queries
public import VizingDet.Sec8.SubColoringDef
public import Vizing.DS.IdxSetDef

/-!
# Section 8 3-color u-fan collection data structure (`UFan3DS`): representation and invariants

Defines the memory layout, separation-logic assertion `ufan3DS`, and pure invariant lemmas for
the 3-color u-fan collection data structure used by Sections 5 to 7 (`ds.tex`, "Implementing a
Separable Collection"), without the sets `\overline{C}_U(u)` that `Sparsify-Types`, `Color-Small`,
and `Extend-Coloring` never read:

* `IsStructurallyValid3` / `IsStructurallySeparable3`: structural separability of a `Finset
  (UFan3 ℕ ℕ)` (valid distinct vertices and graph edges, colors in `1, …, μ`, pairwise
  edge-disjointness, distinct assigned colors at every vertex), decoupled from `χ`-validity so
  `ufan3DS` remains well-formed during transient states (e.g. between flipping `P` and updating
  endpoints in `Flip-Path`, or during activation in `Color-Small`), and directly supporting
  3-color damaged u-fans.
* `UFan3Cfg`: fixed-size `13 * m + 11`-word layout (9-word header, 9-word record slots `recBase`,
  free-ID stack `freeIdBase`, edge-owner array `edgeOwnerBase`, active-ID `idxSet`
  `activeFansBase`, and shared dictionary handle `dictH` with ghost capacity `dictK ≥ 16 * m`).
  Zero `O(n)` and zero `O(μ)` arrays.
* `Psi3DictInv`: invariant relating `ψ_x(c)` to tag-`1` dictionary keys `(4 * x + 1, c) ↦ id`.
* `ufan3DS w uH uCfg G U idMap ds`: single-`iSup` separation-logic assertion with `Affine`,
  `AtomWords`, `ufan3DS_eq`, `ufan3DS_intro`, and `ufan3DS_of_preservesNonPhi`.
* `liveTagCardLe_tag1_of_ufan3`: every structurally separable collection of 3-color u-fans has at
  most `3 * |U| ≤ 2 * m ≤ dictK / 8` live tag-`1` keys.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9

namespace VizingDet.Sec8

/-! ### Structural validity and separability for 3-color (possibly damaged) u-fans -/

/-- Structural validity of a 3-color u-fan tuple `f : UFan3 ℕ ℕ` independent of the current
coloring `χ`: distinct vertices, valid graph edges with matching endpoints, and all three colors
in `1, …, μ`. Allows damaged u-fans (does not require `c_f(u) ≠ c_f(v)` or `c_f(v) = c_f(w)`). -/
structure IsStructurallyValid3 (G : EdgeGraph ℕ ℕ) (μ : ℕ) (f : UFan3 ℕ ℕ) : Prop where
  center_ne_leaf₁ : f.center ≠ f.leaf₁
  center_ne_leaf₂ : f.center ≠ f.leaf₂
  leaf₁_ne_leaf₂ : f.leaf₁ ≠ f.leaf₂
  edge₁_mem : f.edge₁ ∈ G.edges
  ends_edge₁ : G.ends f.edge₁ = s(f.center, f.leaf₁)
  edge₂_mem : f.edge₂ ∈ G.edges
  ends_edge₂ : G.ends f.edge₂ = s(f.center, f.leaf₂)
  colorCenter_pos : 1 ≤ f.colorCenter
  colorCenter_le : f.colorCenter ≤ μ
  colorLeaf₁_pos : 1 ≤ f.colorLeaf₁
  colorLeaf₁_le : f.colorLeaf₁ ≤ μ
  colorLeaf₂_pos : 1 ≤ f.colorLeaf₂
  colorLeaf₂_le : f.colorLeaf₂ ≤ μ

theorem IsStructurallyValid3.of_isDamagedUFan {G : EdgeGraph ℕ ℕ} {μ : ℕ} {χ : ℕ → Option ℕ}
    {f : UFan3 ℕ ℕ} (hf : IsDamagedUFan G μ χ f) : IsStructurallyValid3 G μ f where
  center_ne_leaf₁ := hf.center_ne_leaf₁
  center_ne_leaf₂ := hf.center_ne_leaf₂
  leaf₁_ne_leaf₂ := hf.leaf₁_ne_leaf₂
  edge₁_mem := hf.edge₁_mem
  ends_edge₁ := hf.ends_edge₁
  edge₂_mem := hf.edge₂_mem
  ends_edge₂ := hf.ends_edge₂
  colorCenter_pos := (EdgeGraph.mem_miss.mp hf.colorCenter_miss).1.1
  colorCenter_le := (EdgeGraph.mem_miss.mp hf.colorCenter_miss).1.2
  colorLeaf₁_pos := (EdgeGraph.mem_miss.mp hf.colorLeaf₁_miss).1.1
  colorLeaf₁_le := (EdgeGraph.mem_miss.mp hf.colorLeaf₁_miss).1.2
  colorLeaf₂_pos := (EdgeGraph.mem_miss.mp hf.colorLeaf₂_miss).1.1
  colorLeaf₂_le := (EdgeGraph.mem_miss.mp hf.colorLeaf₂_miss).1.2

theorem IsStructurallyValid3.edge₁_ne_edge₂ {G : EdgeGraph ℕ ℕ} {μ : ℕ} {f : UFan3 ℕ ℕ}
    (hf : IsStructurallyValid3 G μ f) : f.edge₁ ≠ f.edge₂ := by
  intro heq
  have h := hf.ends_edge₁.symm.trans (heq ▸ hf.ends_edge₂)
  exact hf.leaf₁_ne_leaf₂ (Sym2.congr_right.mp h)

theorem IsStructurallyValid3.card_edges {G : EdgeGraph ℕ ℕ} {μ : ℕ} {f : UFan3 ℕ ℕ}
    (hf : IsStructurallyValid3 G μ f) : f.edges.card = 2 :=
  Finset.card_pair hf.edge₁_ne_edge₂

theorem IsStructurallyValid3.edges_subset {G : EdgeGraph ℕ ℕ} {μ : ℕ} {f : UFan3 ℕ ℕ}
    (hf : IsStructurallyValid3 G μ f) : f.edges ⊆ G.edges := by
  intro e he
  simp only [UFan3.edges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact hf.edge₁_mem
  · exact hf.edge₂_mem

theorem IsStructurallyValid3.colorAt_bounds {G : EdgeGraph ℕ ℕ} {μ : ℕ} {f : UFan3 ℕ ℕ}
    (hf : IsStructurallyValid3 G μ f) {x c : ℕ} (hc : f.colorAt x = some c) :
    1 ≤ c ∧ c ≤ μ := by
  simp only [UFan3.colorAt] at hc
  split_ifs at hc
  · cases hc; exact ⟨hf.colorCenter_pos, hf.colorCenter_le⟩
  · cases hc; exact ⟨hf.colorLeaf₁_pos, hf.colorLeaf₁_le⟩
  · cases hc; exact ⟨hf.colorLeaf₂_pos, hf.colorLeaf₂_le⟩

theorem IsStructurallyValid3.setColorAt {G : EdgeGraph ℕ ℕ} {μ : ℕ} {f : UFan3 ℕ ℕ}
    (hf : IsStructurallyValid3 G μ f) (z c : ℕ) (hc1 : 1 ≤ c) (hc2 : c ≤ μ) :
    IsStructurallyValid3 G μ (f.setColorAt z c) where
  center_ne_leaf₁ := hf.center_ne_leaf₁
  center_ne_leaf₂ := hf.center_ne_leaf₂
  leaf₁_ne_leaf₂ := hf.leaf₁_ne_leaf₂
  edge₁_mem := hf.edge₁_mem
  ends_edge₁ := hf.ends_edge₁
  edge₂_mem := hf.edge₂_mem
  ends_edge₂ := hf.ends_edge₂
  colorCenter_pos := by dsimp [UFan3.setColorAt]; split_ifs <;> [exact hc1; exact hf.colorCenter_pos]
  colorCenter_le := by dsimp [UFan3.setColorAt]; split_ifs <;> [exact hc2; exact hf.colorCenter_le]
  colorLeaf₁_pos := by dsimp [UFan3.setColorAt]; split_ifs <;> [exact hc1; exact hf.colorLeaf₁_pos]
  colorLeaf₁_le := by dsimp [UFan3.setColorAt]; split_ifs <;> [exact hc2; exact hf.colorLeaf₁_le]
  colorLeaf₂_pos := by dsimp [UFan3.setColorAt]; split_ifs <;> [exact hc1; exact hf.colorLeaf₂_pos]
  colorLeaf₂_le := by dsimp [UFan3.setColorAt]; split_ifs <;> [exact hc2; exact hf.colorLeaf₂_le]

theorem IsStructurallyValid3.swapColorAt {G : EdgeGraph ℕ ℕ} {μ : ℕ} {f : UFan3 ℕ ℕ}
    (hf : IsStructurallyValid3 G μ f) (z a b : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ μ) (hb1 : 1 ≤ b) (hb2 : b ≤ μ) :
    IsStructurallyValid3 G μ (f.swapColorAt z a b) := by
  have hsw : ∀ c, 1 ≤ c → c ≤ μ → 1 ≤ swapNat a b c ∧ swapNat a b c ≤ μ := by
    intro c hc1 hc2; dsimp [swapNat]; split_ifs <;> omega
  exact {
    center_ne_leaf₁ := hf.center_ne_leaf₁
    center_ne_leaf₂ := hf.center_ne_leaf₂
    leaf₁_ne_leaf₂ := hf.leaf₁_ne_leaf₂
    edge₁_mem := hf.edge₁_mem
    ends_edge₁ := hf.ends_edge₁
    edge₂_mem := hf.edge₂_mem
    ends_edge₂ := hf.ends_edge₂
    colorCenter_pos := by
      dsimp [UFan3.swapColorAt]; split_ifs
      · exact (hsw _ hf.colorCenter_pos hf.colorCenter_le).1
      · exact hf.colorCenter_pos
    colorCenter_le := by
      dsimp [UFan3.swapColorAt]; split_ifs
      · exact (hsw _ hf.colorCenter_pos hf.colorCenter_le).2
      · exact hf.colorCenter_le
    colorLeaf₁_pos := by
      dsimp [UFan3.swapColorAt]; split_ifs
      · exact (hsw _ hf.colorLeaf₁_pos hf.colorLeaf₁_le).1
      · exact hf.colorLeaf₁_pos
    colorLeaf₁_le := by
      dsimp [UFan3.swapColorAt]; split_ifs
      · exact (hsw _ hf.colorLeaf₁_pos hf.colorLeaf₁_le).2
      · exact hf.colorLeaf₁_le
    colorLeaf₂_pos := by
      dsimp [UFan3.swapColorAt]; split_ifs
      · exact (hsw _ hf.colorLeaf₂_pos hf.colorLeaf₂_le).1
      · exact hf.colorLeaf₂_pos
    colorLeaf₂_le := by
      dsimp [UFan3.swapColorAt]; split_ifs
      · exact (hsw _ hf.colorLeaf₂_pos hf.colorLeaf₂_le).2
      · exact hf.colorLeaf₂_le
  }

/-- Structural separability of a collection `U : Finset (UFan3 ℕ ℕ)`: every member is structurally
valid (`IsStructurallyValid3`), members are pairwise edge-disjoint, and distinct members assign
distinct colors at each vertex. -/
structure IsStructurallySeparable3 (G : EdgeGraph ℕ ℕ) (μ : ℕ) (U : Finset (UFan3 ℕ ℕ)) : Prop where
  mem_valid : ∀ f ∈ U, IsStructurallyValid3 G μ f
  edge_disjoint : ∀ f₁ ∈ U, ∀ f₂ ∈ U, f₁ ≠ f₂ → Disjoint f₁.edges f₂.edges
  color_inj : ∀ x : ℕ, ∀ f₁ ∈ U, ∀ f₂ ∈ U, ∀ c : ℕ,
    f₁.colorAt x = some c → f₂.colorAt x = some c → f₁ = f₂

theorem isSeparable_iff_structurally3 {G : EdgeGraph ℕ ℕ} {μ : ℕ} {χ : ℕ → Option ℕ}
    {U : Finset (UFan3 ℕ ℕ)} :
    IsSeparable G μ χ U ↔ IsStructurallySeparable3 G μ U ∧ ∀ f ∈ U, IsDamagedUFan G μ χ f := by
  constructor
  · intro hU
    exact ⟨⟨fun f hf => IsStructurallyValid3.of_isDamagedUFan (hU.mem_damaged f hf),
      hU.edge_disjoint, hU.color_inj⟩, hU.mem_damaged⟩
  · rintro ⟨hS, hV⟩
    exact ⟨hV, hS.edge_disjoint, hS.color_inj⟩

theorem IsStructurallySeparable3.empty (G : EdgeGraph ℕ ℕ) (μ : ℕ) :
    IsStructurallySeparable3 G μ ∅ :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _),
   fun _ h => absurd h (Finset.notMem_empty _),
   fun _ _ h => absurd h (Finset.notMem_empty _)⟩

theorem IsStructurallySeparable3.erase {G : EdgeGraph ℕ ℕ} {μ : ℕ} {U : Finset (UFan3 ℕ ℕ)}
    (hS : IsStructurallySeparable3 G μ U) (f : UFan3 ℕ ℕ) :
    IsStructurallySeparable3 G μ (U.erase f) :=
  ⟨fun g hg => hS.mem_valid g (Finset.mem_of_mem_erase hg),
   fun g₁ hg₁ g₂ hg₂ hne =>
     hS.edge_disjoint g₁ (Finset.mem_of_mem_erase hg₁) g₂ (Finset.mem_of_mem_erase hg₂) hne,
   fun x g₁ hg₁ g₂ hg₂ c hc₁ hc₂ =>
     hS.color_inj x g₁ (Finset.mem_of_mem_erase hg₁) g₂ (Finset.mem_of_mem_erase hg₂) c hc₁ hc₂⟩

/-- Every structurally separable collection of 3-color u-fans uses `2 * |U|` disjoint edges of `G`,
so `2 * U.card ≤ G.edges.card`. -/
theorem IsStructurallySeparable3.two_mul_card_le_edges {G : EdgeGraph ℕ ℕ} {μ : ℕ}
    {U : Finset (UFan3 ℕ ℕ)} (hS : IsStructurallySeparable3 G μ U) :
    2 * U.card ≤ G.edges.card := by
  have h1 : 2 * U.card = (U.biUnion UFan3.edges).card := by
    rw [Finset.card_biUnion (fun f₁ hf₁ f₂ hf₂ hne => hS.edge_disjoint f₁ hf₁ f₂ hf₂ hne)]
    rw [Finset.sum_congr rfl fun f hf => (hS.mem_valid f hf).card_edges]
    simp [Nat.mul_comm]
  have hsub : U.biUnion UFan3.edges ⊆ G.edges := by
    intro e he
    obtain ⟨f, hfU, hef⟩ := Finset.mem_biUnion.mp he
    exact (hS.mem_valid f hfU).edges_subset hef
  rw [h1]
  exact Finset.card_le_card hsub

/-- Replacing the color at `z` in one member `f ∈ U` by `cNew ∈ [1, μ]` preserves structural
separability whenever no other member of `U` assigns `cNew` to `z`. -/
theorem IsStructurallySeparable3.setColorAt {G : EdgeGraph ℕ ℕ} {μ : ℕ} {U : Finset (UFan3 ℕ ℕ)}
    (hS : IsStructurallySeparable3 G μ U) {f : UFan3 ℕ ℕ} (hfU : f ∈ U)
    {z cNew : ℕ} (hc1 : 1 ≤ cNew) (hc2 : cNew ≤ μ)
    (hfree : ∀ g ∈ U, g ≠ f → g.colorAt z ≠ some cNew) :
    IsStructurallySeparable3 G μ (insert (f.setColorAt z cNew) (U.erase f)) := by
  let f' := f.setColorAt z cNew
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hge
    · exact (hS.mem_valid f hfU).setColorAt z cNew hc1 hc2
    · exact hS.mem_valid g (Finset.mem_of_mem_erase hge)
  · intro g₁ hg₁ g₂ hg₂ hne
    rcases Finset.mem_insert.mp hg₁ with rfl | hg₁e <;>
      rcases Finset.mem_insert.mp hg₂ with rfl | hg₂e
    · exact absurd rfl hne
    · simp only [UFan3.setColorAt_edges]
      exact hS.edge_disjoint f hfU g₂ (Finset.mem_of_mem_erase hg₂e) (Finset.ne_of_mem_erase hg₂e).symm
    · simp only [UFan3.setColorAt_edges]
      exact hS.edge_disjoint g₁ (Finset.mem_of_mem_erase hg₁e) f hfU (Finset.ne_of_mem_erase hg₁e)
    · exact hS.edge_disjoint g₁ (Finset.mem_of_mem_erase hg₁e) g₂ (Finset.mem_of_mem_erase hg₂e) hne
  · intro x g₁ hg₁ g₂ hg₂ c hc₁ hc₂
    rcases Finset.mem_insert.mp hg₁ with rfl | hg₁e <;>
      rcases Finset.mem_insert.mp hg₂ with rfl | hg₂e
    · rfl
    · exfalso
      have hne2 : g₂ ≠ f := Finset.ne_of_mem_erase hg₂e
      have hg2U : g₂ ∈ U := Finset.mem_of_mem_erase hg₂e
      by_cases hxz : x = z
      · subst hxz
        by_cases hzf : x ∈ f.vertices
        · rw [UFan3.colorAt_setColorAt_self hzf cNew, Option.some.injEq] at hc₁
          subst hc₁; exact hfree g₂ hg2U hne2 hc₂
        · rw [UFan3.colorAt_eq_none_of_not_mem (by simpa [f'] using hzf)] at hc₁; cases hc₁
      · rw [UFan3.colorAt_setColorAt_of_ne f hxz cNew] at hc₁
        exact hne2 (hS.color_inj x g₂ hg2U f hfU c hc₂ hc₁)
    · exfalso
      have hne1 : g₁ ≠ f := Finset.ne_of_mem_erase hg₁e
      have hg1U : g₁ ∈ U := Finset.mem_of_mem_erase hg₁e
      by_cases hxz : x = z
      · subst hxz
        by_cases hzf : x ∈ f.vertices
        · rw [UFan3.colorAt_setColorAt_self hzf cNew, Option.some.injEq] at hc₂
          subst hc₂; exact hfree g₁ hg1U hne1 hc₁
        · rw [UFan3.colorAt_eq_none_of_not_mem (by simpa [f'] using hzf)] at hc₂; cases hc₂
      · rw [UFan3.colorAt_setColorAt_of_ne f hxz cNew] at hc₂
        exact hne1 (hS.color_inj x g₁ hg1U f hfU c hc₁ hc₂)
    · exact hS.color_inj x g₁ (Finset.mem_of_mem_erase hg₁e) g₂ (Finset.mem_of_mem_erase hg₂e) c hc₁ hc₂

/-- Swapping `a ↔ b` at vertex `z` across the entire collection `U` preserves structural
separability. -/
theorem IsStructurallySeparable3.swapColorAt {G : EdgeGraph ℕ ℕ} {μ : ℕ} {U : Finset (UFan3 ℕ ℕ)}
    (hS : IsStructurallySeparable3 G μ U) (z a b : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a ≤ μ) (hb1 : 1 ≤ b) (hb2 : b ≤ μ) :
    IsStructurallySeparable3 G μ (U.image fun f => f.swapColorAt z a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f' hf'
    obtain ⟨f, hfU, rfl⟩ := Finset.mem_image.mp hf'
    exact (hS.mem_valid f hfU).swapColorAt z a b ha1 ha2 hb1 hb2
  · intro f₁' hf₁' f₂' hf₂' hne
    obtain ⟨f₁, hf₁U, rfl⟩ := Finset.mem_image.mp hf₁'
    obtain ⟨f₂, hf₂U, rfl⟩ := Finset.mem_image.mp hf₂'
    have hne' : f₁ ≠ f₂ := fun h => hne (by rw [h])
    simpa only [UFan3.swapColorAt_edges] using hS.edge_disjoint f₁ hf₁U f₂ hf₂U hne'
  · intro x f₁' hf₁' f₂' hf₂' c hc₁ hc₂
    obtain ⟨f₁, hf₁U, rfl⟩ := Finset.mem_image.mp hf₁'
    obtain ⟨f₂, hf₂U, rfl⟩ := Finset.mem_image.mp hf₂'
    by_cases hxz : x = z
    · subst hxz
      rw [UFan3.colorAt_swapColorAt_self] at hc₁ hc₂
      have h1 : f₁.colorAt x = some (swapNat a b c) := by
        rw [← swapColor_invol a b (f₁.colorAt x), hc₁, swapColor_some_eq_some_swapNat]
      have h2 : f₂.colorAt x = some (swapNat a b c) := by
        rw [← swapColor_invol a b (f₂.colorAt x), hc₂, swapColor_some_eq_some_swapNat]
      rw [hS.color_inj x f₁ hf₁U f₂ hf₂U (swapNat a b c) h1 h2]
    · rw [UFan3.colorAt_swapColorAt_of_ne f₁ hxz] at hc₁
      rw [UFan3.colorAt_swapColorAt_of_ne f₂ hxz] at hc₂
      rw [hS.color_inj x f₁ hf₁U f₂ hf₂U c hc₁ hc₂]

/-! ### `UFan3Cfg`, record encoding, and dictionary/memory invariants -/

/-- Memory layout configuration of `UFan3DS` (all base addresses fixed at initialization; zero
`O(n)` and zero `O(μ)` arrays). -/
structure UFan3Cfg where
  n : ℕ
  m : ℕ
  μ : ℕ
  recBase : ℕ         -- `9 * m` words
  freeIdBase : ℕ      -- `m` words
  edgeOwnerBase : ℕ   -- `m` words
  activeFansBase : ℕ  -- `2 * m + 2` words (`idxSet`)
  dictH : ℕ           -- shared dictionary handle `D`
  /-- Capacity `K` of the shared dynamic dictionary (`ds (3, 1) = some dictK`, ghost field not
  stored in the 9-word RAM header). -/
  dictK : ℕ

/-- The 9-word header stored at `uH .. uH + 8`. -/
def UFan3Cfg.header (uCfg : UFan3Cfg) (freshId freeTop : ℕ) : List ℕ :=
  [freshId, freeTop, uCfg.recBase, uCfg.freeIdBase, uCfg.edgeOwnerBase,
   uCfg.activeFansBase, uCfg.m, uCfg.μ, uCfg.dictH]

@[simp, sep_len] theorem UFan3Cfg.header_length (uCfg : UFan3Cfg) (freshId freeTop : ℕ) :
    (uCfg.header freshId freeTop).length = 9 := rfl

/-- Contiguous `13 * m + 11`-word layout starting at `base` (`uH = base`). -/
def UFan3Cfg.ofScratch (n m μ dictH dictK base : ℕ) : UFan3Cfg where
  n := n
  m := m
  μ := μ
  recBase := base + 9
  freeIdBase := base + 9 + 9 * m
  edgeOwnerBase := base + 9 + 10 * m
  activeFansBase := base + 9 + 11 * m
  dictH := dictH
  dictK := dictK

/-- Split a contiguous `13 * m + 11`-word zeroed block at `base` into the 9-word header and the
four backing regions of `UFan3Cfg.ofScratch`. -/
theorem free_split_ufan3 (n m μ dictH dictK base : ℕ) :
    let uCfg := UFan3Cfg.ofScratch n m μ dictH dictK base
    Assn.free base (13 * m + 11) =
      Assn.free base 9 * Assn.free uCfg.recBase (9 * m) *
      Assn.free uCfg.freeIdBase m * Assn.free uCfg.edgeOwnerBase m *
      Assn.free uCfg.activeFansBase (2 * m + 2) := by
  dsimp only [UFan3Cfg.ofScratch]
  have h1 : 13 * m + 11 = 9 + (9 * m + (m + (m + (2 * m + 2)))) := by omega
  rw [h1, Assn.free_add, Assn.free_add, Assn.free_add, Assn.free_add]
  have ha1 : base + 9 + 9 * m + m = base + 9 + 10 * m := by omega
  have ha2 : base + 9 + 10 * m + m = base + 9 + 11 * m := by omega
  rw [ha1, ha2]
  simp only [Assn.free, mul_assoc]

/-- 9-word memory encoding of a 3-color u-fan slot (`live = 0` empty, `live = 1` live). -/
def ufan3Record : Option (UFan3 ℕ ℕ) → List ℕ
  | none => [0, 0, 0, 0, 0, 0, 0, 0, 0]
  | some f => [1, f.center, f.leaf₁, f.leaf₂, f.edge₁, f.edge₂,
      f.colorCenter, f.colorLeaf₁, f.colorLeaf₂]

@[simp, sep_len] theorem ufan3Record_length (x : Option (UFan3 ℕ ℕ)) :
    (ufan3Record x).length = 9 := by
  cases x <;> rfl

/-- Set of live u-fan slot IDs in `{0, …, m - 1}` stored in `activeFans`. -/
def ufan3IdSet (m : ℕ) (idMap : ℕ → Option (UFan3 ℕ ℕ)) : Finset ℕ :=
  (Finset.range m).filter fun id => (idMap id).isSome

@[simp] theorem mem_ufan3IdSet {m : ℕ} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {id : ℕ} :
    id ∈ ufan3IdSet m idMap ↔ id < m ∧ ∃ f, idMap id = some f := by
  simp only [ufan3IdSet, Finset.mem_filter, Finset.mem_range, Option.isSome_iff_exists]

/-- Dictionary invariant for `ψ` (`tag = 1` keys `(4 * x + 1, c)`): stores `some id` iff live
slot `id` holds a u-fan `f` with `f.colorAt x = some c`. -/
def Psi3DictInv (idMap : ℕ → Option (UFan3 ℕ ℕ)) (ds : DictState) : Prop :=
  ∀ x c,
    (∀ id, ds (keyPsi x c) = some id → ∃ f, idMap id = some f ∧ f.colorAt x = some c) ∧
    (ds (keyPsi x c) = none → ∀ id f, idMap id = some f → f.colorAt x ≠ some c)

/-- Dictionary precondition/postcondition for `u3Init` / `u3Clear`: open at `(D, K)` with no live
tag-`1` (`ψ`) keys. -/
def ufan3ReadyState (D K : ℕ) (ds : DictState) : Prop :=
  ds (3, 0) = some D ∧ ds (3, 1) = some K ∧ ∀ k : ℕ × ℕ, k.1 % 4 = 1 → ds k = none

/-- Full state invariant of `UFan3DS`. -/
structure UFan3Inv (uCfg : UFan3Cfg) (G : EdgeGraph ℕ ℕ) (U : Finset (UFan3 ℕ ℕ))
    (idMap : ℕ → Option (UFan3 ℕ ℕ)) (ds : DictState)
    (freshId freeTop : ℕ) (recL freeL ownerL : List ℕ) : Prop where
  edges_eq : G.edges = Finset.range uCfg.m
  ends_lt : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < uCfg.n
  struct_sep : IsStructurallySeparable3 G uCfg.μ U
  fresh_le : freshId ≤ uCfg.m
  freeTop_le : freeTop ≤ freshId
  id_ge_fresh : ∀ id ≥ freshId, idMap id = none
  id_mem_U : ∀ id f, idMap id = some f → f ∈ U
  U_mem_id : ∀ f ∈ U, ∃ id < freshId, idMap id = some f
  id_inj : ∀ id₁ id₂ f, idMap id₁ = some f → idMap id₂ = some f → id₁ = id₂
  freeL_len : freeL.length = uCfg.m
  free_nodup : (freeL.take freeTop).Nodup
  free_mem_iff : ∀ id, id ∈ freeL.take freeTop ↔ id < freshId ∧ idMap id = none
  free_zero : ∀ k, freeTop ≤ k → k < uCfg.m → freeL.getD k 0 = 0
  recL_len : recL.length = 9 * uCfg.m
  recL_eq : ∀ id < uCfg.m, ∀ j < 9, recL.getD (9 * id + j) 0 = (ufan3Record (idMap id)).getD j 0
  ownerL_len : ownerL.length = uCfg.m
  ownerL_pos : ∀ e < uCfg.m, ∀ id,
    ownerL.getD e 0 = id + 1 ↔ ∃ f, idMap id = some f ∧ e ∈ f.edges
  ownerL_zero : ∀ e < uCfg.m,
    ownerL.getD e 0 = 0 ↔ ∀ id f, idMap id = some f → e ∉ f.edges
  psiDict : Psi3DictInv idMap ds
  dictOpen : ds (3, 0) = some uCfg.dictH
  dictCap : ds (3, 1) = some uCfg.dictK
  dictCap_ge : 16 * uCfg.m ≤ uCfg.dictK
  dictColorsFit : SubDictColorsFit uCfg.μ ds
  dictKeysFit : SubDictKeysFit uCfg.n ds

/-- Word-size bounds for `UFan3DS`. -/
structure UFan3WordOk (w : ℕ) (uCfg : UFan3Cfg) : Prop where
  key_lt : 4 * uCfg.n + 1 < 2 ^ w
  rec_lt : 9 * uCfg.m + 9 < 2 ^ w
  μ_lt : uCfg.μ + 1 < 2 ^ w
  dictH_lt : uCfg.dictH < 2 ^ w
  rec_bound : uCfg.recBase + 9 * uCfg.m ≤ 2 ^ w
  free_bound : uCfg.freeIdBase + uCfg.m ≤ 2 ^ w
  owner_bound : uCfg.edgeOwnerBase + uCfg.m ≤ 2 ^ w
  active_bound : uCfg.activeFansBase + 2 * uCfg.m + 2 ≤ 2 ^ w

/-! ### Separation-logic assertion `ufan3DS` -/

/-- Bundled existential fields for `ufan3DS`, avoiding nested `iSup` blowups in `sep` tactics. -/
structure UFan3Raw where
  freshId : ℕ
  freeTop : ℕ
  recL : List ℕ
  freeL : List ℕ
  ownerL : List ℕ

/-- Separation-logic assertion owning the header, record slots, free-ID stack, edge-owner array,
and active-ID `idxSet` of `UFan3DS` at `uH`. -/
def ufan3DS (w uH : ℕ) (uCfg : UFan3Cfg) (G : EdgeGraph ℕ ℕ) (U : Finset (UFan3 ℕ ℕ))
    (idMap : ℕ → Option (UFan3 ℕ ℕ)) (ds : DictState) : Assn :=
  ⨆ (raw : UFan3Raw),
    ⌜UFan3Inv uCfg G U idMap ds raw.freshId raw.freeTop raw.recL raw.freeL raw.ownerL ∧
      UFan3WordOk w uCfg⌝ *
    Assn.list uH (uCfg.header raw.freshId raw.freeTop) *
    Assn.list uCfg.recBase raw.recL *
    Assn.list uCfg.freeIdBase raw.freeL *
    Assn.list uCfg.edgeOwnerBase raw.ownerL *
    idxSet uCfg.activeFansBase uCfg.m (ufan3IdSet uCfg.m idMap)

/-- Expanded form of `ufan3DS` exposing `freshId`, `freeTop`, `recL`, `freeL`, `ownerL`. -/
theorem ufan3DS_eq (w uH : ℕ) (uCfg : UFan3Cfg) (G : EdgeGraph ℕ ℕ) (U : Finset (UFan3 ℕ ℕ))
    (idMap : ℕ → Option (UFan3 ℕ ℕ)) (ds : DictState) :
    ufan3DS w uH uCfg G U idMap ds =
      ⨆ (freshId : ℕ) (freeTop : ℕ) (recL : List ℕ) (freeL : List ℕ) (ownerL : List ℕ),
        ⌜UFan3Inv uCfg G U idMap ds freshId freeTop recL freeL ownerL ∧
          UFan3WordOk w uCfg⌝ *
        Assn.list uH (uCfg.header freshId freeTop) *
        Assn.list uCfg.recBase recL *
        Assn.list uCfg.freeIdBase freeL *
        Assn.list uCfg.edgeOwnerBase ownerL *
        idxSet uCfg.activeFansBase uCfg.m (ufan3IdSet uCfg.m idMap) := by
  apply le_antisymm
  · unfold ufan3DS
    refine Assn.iSup_le_iff'.mpr fun raw => ?_
    exact Assn.le_iSup_of raw.freshId (Assn.le_iSup_of raw.freeTop (Assn.le_iSup_of raw.recL
      (Assn.le_iSup_of raw.freeL (Assn.le_iSup_of raw.ownerL le_rfl))))
  · refine Assn.iSup_le_iff'.mpr fun freshId => Assn.iSup_le_iff'.mpr fun freeTop =>
      Assn.iSup_le_iff'.mpr fun recL => Assn.iSup_le_iff'.mpr fun freeL =>
      Assn.iSup_le_iff'.mpr fun ownerL => ?_
    exact Assn.le_iSup_of ⟨freshId, freeTop, recL, freeL, ownerL⟩ le_rfl

/-- Introduce `ufan3DS` from its header, backing arrays, `idxSet`, and invariants. -/
theorem ufan3DS_intro {w uH : ℕ} {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds : DictState}
    {freshId freeTop : ℕ} {recL freeL ownerL : List ℕ}
    (hI : UFan3Inv uCfg G U idMap ds freshId freeTop recL freeL ownerL)
    (hW : UFan3WordOk w uCfg) :
    Assn.list uH (uCfg.header freshId freeTop) *
      Assn.list uCfg.recBase recL *
      Assn.list uCfg.freeIdBase freeL *
      Assn.list uCfg.edgeOwnerBase ownerL *
      idxSet uCfg.activeFansBase uCfg.m (ufan3IdSet uCfg.m idMap) ≤
    ufan3DS w uH uCfg G U idMap ds * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of ⟨freshId, freeTop, recL, freeL, ownerL⟩ le_rfl)
  rw [Assn.pure_of_holds ⟨hI, hW⟩, one_mul]

theorem noDebt_ufan3DS (w uH : ℕ) (uCfg : UFan3Cfg) (G : EdgeGraph ℕ ℕ)
    (U : Finset (UFan3 ℕ ℕ)) (idMap : ℕ → Option (UFan3 ℕ ℕ)) (ds : DictState) :
    Assn.NoDebt (ufan3DS w uH uCfg G U idMap ds) :=
  Assn.noDebt_iSup fun _ =>
    (((((Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (noDebt_idxSet _ _ _)

instance Affine.ufan3DS {w uH : ℕ} {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds : DictState} :
    Affine (ufan3DS w uH uCfg G U idMap ds) :=
  ⟨noDebt_ufan3DS w uH uCfg G U idMap ds⟩

theorem UFan3Inv.card_idSet_eq {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ} {U : Finset (UFan3 ℕ ℕ)}
    {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds : DictState}
    {freshId freeTop : ℕ} {recL freeL ownerL : List ℕ}
    (hI : UFan3Inv uCfg G U idMap ds freshId freeTop recL freeL ownerL) :
    (ufan3IdSet uCfg.m idMap).card = U.card := by
  symm
  refine Finset.card_bij (fun f hf => (hI.U_mem_id f hf).choose) ?_ ?_ ?_
  · intro f hf
    have hspec := (hI.U_mem_id f hf).choose_spec
    exact mem_ufan3IdSet.mpr ⟨lt_of_lt_of_le hspec.1 hI.fresh_le, f, hspec.2⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    have h1 := (hI.U_mem_id f₁ hf₁).choose_spec.2
    have h2 := (hI.U_mem_id f₂ hf₂).choose_spec.2
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  · intro id hid
    obtain ⟨_, f, hf⟩ := mem_ufan3IdSet.mp hid
    have hfU := hI.id_mem_U id f hf
    exact ⟨f, hfU, hI.id_inj _ id f (hI.U_mem_id f hfU).choose_spec.2 hf⟩

theorem WordFact.ufan3DS {w uH : ℕ} {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds : DictState} :
    WordFact w (ufan3DS w uH uCfg G U idMap ds)
      (G.edges = Finset.range uCfg.m ∧
       IsStructurallySeparable3 G uCfg.μ U ∧
       UFan3WordOk w uCfg ∧
       Psi3DictInv idMap ds ∧
       ds (3, 0) = some uCfg.dictH ∧
       ds (3, 1) = some uCfg.dictK ∧
       16 * uCfg.m ≤ uCfg.dictK ∧
       SubDictColorsFit uCfg.μ ds ∧
       SubDictKeysFit uCfg.n ds ∧
       (ufan3IdSet uCfg.m idMap).card = U.card ∧
       (∀ id f, idMap id = some f → f ∈ U) ∧
       (∀ f ∈ U, ∃ id < uCfg.m, idMap id = some f) ∧
       (∀ id₁ id₂ f, idMap id₁ = some f → idMap id₂ = some f → id₁ = id₂) ∧
       uH + 9 ≤ 2 ^ w) := by
  refine WordFact.iSup fun raw => ?_
  have hwf :=
    (((((WordFact.pure (w := w)
        (UFan3Inv uCfg G U idMap ds raw.freshId raw.freeTop raw.recL raw.freeL raw.ownerL ∧
         UFan3WordOk w uCfg)).mul
      (WordFact.list uH (uCfg.header raw.freshId raw.freeTop))).mul
      (WordFact.list uCfg.recBase raw.recL)).mul
      (WordFact.list uCfg.freeIdBase raw.freeL)).mul
      (WordFact.list uCfg.edgeOwnerBase raw.ownerL)).mul
      (WordFact.idxSet uCfg.activeFansBase uCfg.m (ufan3IdSet uCfg.m idMap))
  refine hwf.mono ?_
  rintro ⟨⟨⟨⟨⟨⟨hI, hW⟩, hHdrEnd, _⟩, -⟩, -⟩, -⟩, -⟩
  have h9 : uH + 9 ≤ 2 ^ w := hHdrEnd (by simp [UFan3Cfg.header])
  exact ⟨hI.edges_eq, hI.struct_sep, hW, hI.psiDict, hI.dictOpen, hI.dictCap, hI.dictCap_ge,
    hI.dictColorsFit, hI.dictKeysFit, hI.card_idSet_eq, hI.id_mem_U,
    fun f hf => let ⟨id, hid, hslot⟩ := hI.U_mem_id f hf; ⟨id, lt_of_lt_of_le hid hI.fresh_le, hslot⟩,
    hI.id_inj, h9⟩

instance AtomWords.ufan3DS {w uH : ℕ} {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds : DictState} :
    AtomWords w (ufan3DS w uH uCfg G U idMap ds)
      (G.edges = Finset.range uCfg.m ∧
       IsStructurallySeparable3 G uCfg.μ U ∧
       UFan3WordOk w uCfg ∧
       Psi3DictInv idMap ds ∧
       ds (3, 0) = some uCfg.dictH ∧
       ds (3, 1) = some uCfg.dictK ∧
       16 * uCfg.m ≤ uCfg.dictK ∧
       SubDictColorsFit uCfg.μ ds ∧
       SubDictKeysFit uCfg.n ds ∧
       (ufan3IdSet uCfg.m idMap).card = U.card ∧
       (∀ id f, idMap id = some f → f ∈ U) ∧
       (∀ f ∈ U, ∃ id < uCfg.m, idMap id = some f) ∧
       (∀ id₁ id₂ f, idMap id₁ = some f → idMap id₂ = some f → id₁ = id₂) ∧
       uH + 9 ≤ 2 ^ w) :=
  ⟨WordFact.ufan3DS⟩

/-- Updating dictionary keys outside `tag = 1` (`ψ`) (in particular, `SubColoringDS` tag-`0`
updates) preserves `ufan3DS`. -/
theorem ufan3DS_of_preservesNonPhi {w uH : ℕ} {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {ds ds' : DictState}
    (hpres : DictPreservesNonPhi ds ds') :
    ufan3DS w uH uCfg G U idMap ds ≤ ufan3DS w uH uCfg G U idMap ds' * Assn.gc := by
  rw [ufan3DS_eq]
  refine Assn.iSup_le_iff'.mpr fun freshId => Assn.iSup_le_iff'.mpr fun freeTop =>
    Assn.iSup_le_iff'.mpr fun recL => Assn.iSup_le_iff'.mpr fun freeL =>
    Assn.iSup_le_iff'.mpr fun ownerL => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨hI, hW⟩ => ?_
  have hI' : UFan3Inv uCfg G U idMap ds' freshId freeTop recL freeL ownerL :=
    { hI with
      psiDict := fun x c => by rw [hpres.eq_keyPsi x c]; exact hI.psiDict x c
      dictOpen := hpres.eq_dictHandle.trans hI.dictOpen
      dictCap := hpres.eq_dictCap.trans hI.dictCap
      dictColorsFit := hI.dictColorsFit.of_preservesNonPhi hpres
      dictKeysFit := hI.dictKeysFit.of_preservesNonPhi hpres }
  simpa only [mul_assoc] using ufan3DS_intro (w := w) (uH := uH) hI' hW

/-! ### Live tag-1 bound for `UFan3DS` -/

/-- Any dictionary state whose live tag-`1` (`ψ`) keys all belong to `{ (4*x+1, c) | f ∈ S,
f.colorAt x = some c }` for a structurally separable `S` has at most `2 * m` live tag-`1` keys
(since `2 * |S| ≤ m` and each u-fan contributes at most 3 keys, `3 * |S| ≤ 2 * m`). -/
theorem liveTagCardLe_tag1_of_ufan3 {G : EdgeGraph ℕ ℕ} {m μ : ℕ}
    {S : Finset (UFan3 ℕ ℕ)} {ds : DictState}
    (hE : G.edges = Finset.range m) (hS : IsStructurallySeparable3 G μ S)
    (hdom : ∀ x c, ds (keyPsi x c) ≠ none → ∃ f ∈ S, f.colorAt x = some c) :
    LiveTagCardLe ds 1 (2 * m) := by
  let keysOf : UFan3 ℕ ℕ → Finset (ℕ × ℕ) := fun f =>
    {keyPsi f.center f.colorCenter, keyPsi f.leaf₁ f.colorLeaf₁, keyPsi f.leaf₂ f.colorLeaf₂}
  let K : Finset (ℕ × ℕ) := S.biUnion keysOf
  have h2card : 2 * S.card ≤ m := by
    have h := hS.two_mul_card_le_edges
    rwa [hE, Finset.card_range] at h
  have hcard : K.card ≤ 2 * m := by
    calc K.card ≤ ∑ f ∈ S, (keysOf f).card := Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ S, 3 := Finset.sum_le_sum fun f _ => by
            dsimp only [keysOf]
            exact (Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
      _ = 3 * S.card := by simp [Nat.mul_comm]
      _ ≤ 2 * m := by omega
  refine liveTagCardLe_of_finset K hcard fun ⟨k1, k2⟩ hmod hne => ?_
  have hk1 : k1 = 4 * (k1 / 4) + 1 := by omega
  have hpsi_ne : ds (keyPsi (k1 / 4) k2) ≠ none := by
    simpa [keyPsi, ← hk1] using hne
  obtain ⟨f, hfS, hfc⟩ := hdom (k1 / 4) k2 hpsi_ne
  refine Finset.mem_biUnion.mpr ⟨f, hfS, ?_⟩
  simp only [UFan3.colorAt] at hfc
  simp only [keysOf, Finset.mem_insert, Finset.mem_singleton]
  split_ifs at hfc with h1 h2 h3
  · cases hfc
    left; exact Prod.ext (by dsimp [keyPsi]; rw [← h1]; exact hk1) rfl
  · cases hfc
    right; left; exact Prod.ext (by dsimp [keyPsi]; rw [← h2]; exact hk1) rfl
  · cases hfc
    right; right; exact Prod.ext (by dsimp [keyPsi]; rw [← h3]; exact hk1) rfl

/-- Empty `UFan3Inv` for `U = ∅` from zeroed arrays and a tag-`1`-empty open dictionary. -/
theorem UFan3Inv.empty {uCfg : UFan3Cfg} {G : EdgeGraph ℕ ℕ} {ds : DictState}
    (hE : G.edges = Finset.range uCfg.m)
    (hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < uCfg.n)
    (hready : ufan3ReadyState uCfg.dictH uCfg.dictK ds)
    (hcap_ge : 16 * uCfg.m ≤ uCfg.dictK)
    (hfit : SubDictColorsFit uCfg.μ ds)
    (hkfit : SubDictKeysFit uCfg.n ds) :
    UFan3Inv uCfg G ∅ (fun _ => none) ds 0 0
      (List.replicate (9 * uCfg.m) 0) (List.replicate uCfg.m 0) (List.replicate uCfg.m 0) where
  edges_eq := hE
  ends_lt := hends
  struct_sep := IsStructurallySeparable3.empty G uCfg.μ
  fresh_le := Nat.zero_le _
  freeTop_le := le_rfl
  id_ge_fresh _ _ := rfl
  id_mem_U _ _ h := nomatch h
  U_mem_id _ h := absurd h (Finset.notMem_empty _)
  id_inj _ _ _ h := nomatch h
  freeL_len := List.length_replicate
  free_nodup := by simp
  free_mem_iff _ := by simp
  free_zero k _ hk := by rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_replicate]
  recL_len := List.length_replicate
  recL_eq id hid j hj := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    simp only [ufan3Record]
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
  ownerL_len := List.length_replicate
  ownerL_pos e he _ := by
    rw [List.getD_eq_getElem _ _ (by simp [he]), List.getElem_replicate]; simp
  ownerL_zero e he := by
    rw [List.getD_eq_getElem _ _ (by simp [he]), List.getElem_replicate]; simp
  psiDict x c :=
    ⟨fun _ h => (by rw [hready.2.2 (keyPsi x c) (by simp [keyPsi])] at h; cases h),
     fun _ _ _ h => nomatch h⟩
  dictOpen := hready.1
  dictCap := hready.2.1
  dictCap_ge := hcap_ge
  dictColorsFit := hfit
  dictKeysFit := hkfit

theorem ufan3IdSet_none (m : ℕ) : ufan3IdSet m (fun _ => none) = ∅ := by
  ext id; simp [mem_ufan3IdSet]

end VizingDet.Sec8
