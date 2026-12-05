module

public import VizingDet.Prog.Specs
import Mathlib.Tactic.Ring

/-!
# Subproblem color arithmetic, edge renumbering, swap involution, and memory-region splitting

Pure mathematical bridge between the WordRAM subproblem representation in `Extend-Coloring`
(edges renumbered `0, …, m_k - 1`, colors in `colorPairBlock μ η (k + 1)` encoded by arithmetic)
and the model's `subGraph`, `subColoring`, `subUFans`, and `ExtendDepthPost`
(`VizingDet/Main/Subproblem.lean`, `Extend.lean`):

* **Color-block arithmetic**: `colorPairBlock_eq_Icc`, `encodeColor_colorPairBlock`,
  `decodeColor_colorPairBlock`, `div_twoR_of_mem_colorPairBlock`, `mem_colorPairBlock_of_active`,
  `ufan_subIdx_iff`, `edge_subIdx_iff`.
* **Edge renumbering (`EdgeBij`)**: `renumGraph`, `renumColoring`, `UFan3.mapEdges`, `renumUFans`,
  `pullbackColoring`, together with transport lemmas `renum_isPartialColoring`,
  `renum_isSeparableUFans`, `renum_ufans_card`, and `pullback_extendDepthPost`.
* **Heavy-child swap involution (`SwapSpec`, `swapInv`)**: maps `Finset.range mStar` bijectively
  onto `E_{kStar}` using only `s ≤ m - mStar` swapped pairs `(a_t, b_t)` (`a_t < mStar ≤ b_t < m`),
  enabling `O(m)` total pool space independent of recursion depth.
* **Config shrinking & `Assn.free` split lemmas**: allow every child subproblem of size `m' ≤ m`
  to reuse the parent's cleared `SubColoringDS` and `UFan3DS` backing arrays via the frame rule.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Color-block arithmetic on `colorPairBlock μ η (k + 1)` -/

/-- `colorPairBlock μ η k` (for `1 ≤ k`) is the contiguous interval
`[(k - 1) * (2 * r) + 1, k * (2 * r)]`, where `r = blockSize μ η = μ / (2 * η)`. -/
theorem colorPairBlock_eq_Icc {μ η k : ℕ} (hk : 1 ≤ k) :
    colorPairBlock μ η k =
      Finset.Icc ((k - 1) * (2 * blockSize μ η) + 1) (k * (2 * blockSize μ η)) := by
  ext c
  simp only [colorPairBlock, Finset.mem_union, mem_colorBlock, Finset.mem_Icc]
  have h1 : (2 * k - 1 - 1) * blockSize μ η = (k - 1) * (2 * blockSize μ η) := by
    have : 2 * k - 1 - 1 = 2 * (k - 1) := by omega
    rw [this]; ring
  have h2 : (2 * k - 1) * blockSize μ η = (k - 1) * (2 * blockSize μ η) + blockSize μ η := by
    have : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    rw [this]; ring
  have h2' : (2 * k - 1) * blockSize μ η + blockSize μ η = k * (2 * blockSize μ η) := by
    have : 2 * k - 1 + 1 = 2 * k := by omega
    calc (2 * k - 1) * blockSize μ η + blockSize μ η
        = (2 * k - 1 + 1) * blockSize μ η := by ring
      _ = 2 * k * blockSize μ η := by rw [this]
      _ = k * (2 * blockSize μ η) := by ring
  have h3 : 2 * k * blockSize μ η = k * (2 * blockSize μ η) := by ring
  rw [h1, h3]
  omega

theorem mem_colorPairBlock_iff {μ η k c : ℕ} (hk : 1 ≤ k) :
    c ∈ colorPairBlock μ η k ↔
      (k - 1) * (2 * blockSize μ η) + 1 ≤ c ∧ c ≤ k * (2 * blockSize μ η) := by
  rw [colorPairBlock_eq_Icc hk, Finset.mem_Icc]

/-- Order-preserving bijection `encodeColor` on the contiguous block `colorPairBlock μ η (k + 1)`
is plain subtraction by `k * (2 * blockSize μ η)`. -/
theorem encodeColor_colorPairBlock {μ η : ℕ} {k : ℕ} {c : ℕ}
    (hc : c ∈ colorPairBlock μ η (k + 1)) :
    encodeColor (colorPairBlock μ η (k + 1)) c = c - k * (2 * blockSize μ η) := by
  set C := colorPairBlock μ η (k + 1)
  set twoR := 2 * blockSize μ η
  have hC : C = Finset.Icc (k * twoR + 1) ((k + 1) * twoR) := by
    simpa [C, twoR] using colorPairBlock_eq_Icc (μ := μ) (η := η) (k := k + 1) (by omega)
  have hcard : C.card = twoR := by
    simpa [C, twoR] using card_colorPairBlock (μ := μ) (η := η) (k := k + 1) (by omega)
  have hbounds : k * twoR + 1 ≤ c ∧ c ≤ (k + 1) * twoR := by
    rw [hC, Finset.mem_Icc] at hc; exact hc
  -- `encodeColor C` is strictly monotone on `C` and maps `C` into `[1, twoR]`;
  -- compare against `f(x) = x - k * twoR` by counting elements strictly below `c` in `C`.
  have hbelow : (C.filter (· < c)).card = c - k * twoR - 1 := by
    have hfilt : C.filter (· < c) = Finset.Icc (k * twoR + 1) (c - 1) := by
      ext x
      rw [Finset.mem_filter, hC, Finset.mem_Icc, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  -- On the other hand, `(C.filter (· < c)).card = encodeColor C c - 1`.
  have henc_card : (C.filter (· < c)).card = encodeColor C c - 1 := by
    have hbij : (C.filter (· < c)).card = (Finset.range (encodeColor C c - 1)).card := by
      refine Finset.card_bij
        (fun x hx => ((C.orderIsoOfFin rfl).symm ⟨x, (Finset.mem_filter.mp hx).1⟩).1)
        ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_range]
        simp only [encodeColor, hc, ↓reduceDIte, Nat.add_sub_cancel]
        exact (C.orderIsoOfFin rfl).symm.strictMono (show (⟨x, hx.1⟩ : C) < ⟨c, hc⟩ from hx.2)
      · intro x₁ hx₁ x₂ hx₂ heq
        have hfin : (C.orderIsoOfFin rfl).symm ⟨x₁, (Finset.mem_filter.mp hx₁).1⟩ =
            (C.orderIsoOfFin rfl).symm ⟨x₂, (Finset.mem_filter.mp hx₂).1⟩ := Fin.ext heq
        have hsub := (C.orderIsoOfFin rfl).symm.injective hfin
        exact congrArg Subtype.val hsub
      · intro j hj
        rw [Finset.mem_range] at hj
        simp only [encodeColor, hc, ↓reduceDIte, Nat.add_sub_cancel] at hj
        have hjlt : j < C.card := lt_trans hj ((C.orderIsoOfFin rfl).symm ⟨c, hc⟩).2
        let y := C.orderIsoOfFin rfl ⟨j, hjlt⟩
        refine ⟨y.1, Finset.mem_filter.mpr ⟨y.2, ?_⟩, ?_⟩
        · have hlt : (⟨j, hjlt⟩ : Fin C.card) < (C.orderIsoOfFin rfl).symm ⟨c, hc⟩ := hj
          have hlt2 := (C.orderIsoOfFin rfl).strictMono hlt
          rw [OrderIso.apply_symm_apply] at hlt2
          exact hlt2
        · change ((C.orderIsoOfFin rfl).symm (C.orderIsoOfFin rfl ⟨j, hjlt⟩)).1 = j
          simp
    rw [hbij, Finset.card_range]
  have h1 := (encodeColor_bounds hc).1
  omega

/-- Inverse `decodeColor` on `colorPairBlock μ η (k + 1)` is plain addition `k * (2 * r) + d`. -/
theorem decodeColor_colorPairBlock {μ η k d : ℕ}
    (hd1 : 1 ≤ d) (hd2 : d ≤ 2 * blockSize μ η) :
    decodeColor (colorPairBlock μ η (k + 1)) d = k * (2 * blockSize μ η) + d := by
  have hmem : k * (2 * blockSize μ η) + d ∈ colorPairBlock μ η (k + 1) := by
    rw [mem_colorPairBlock_iff (by omega), Nat.add_sub_cancel]
    have hmul : (k + 1) * (2 * blockSize μ η) = k * (2 * blockSize μ η) + 2 * blockSize μ η := by ring
    omega
  have henc := encodeColor_colorPairBlock hmem
  have hsub : k * (2 * blockSize μ η) + d - k * (2 * blockSize μ η) = d := by omega
  rw [hsub] at henc
  have hdec := decodeColor_encodeColor hmem
  rwa [henc] at hdec

/-- For `c ∈ colorPairBlock μ η (k + 1)` and `0 < blockSize μ η`, `(c - 1) / (2 * r) = k`. -/
theorem div_twoR_of_mem_colorPairBlock {μ η k c : ℕ} (hr : 0 < blockSize μ η)
    (hc : c ∈ colorPairBlock μ η (k + 1)) :
    (c - 1) / (2 * blockSize μ η) = k := by
  rw [mem_colorPairBlock_iff (by omega), Nat.add_sub_cancel] at hc
  have h2r : 0 < 2 * blockSize μ η := by omega
  have hmul : (k + 1) * (2 * blockSize μ η) = k * (2 * blockSize μ η) + 2 * blockSize μ η := by ring
  have h1 : k * (2 * blockSize μ η) ≤ c - 1 := by omega
  have h2 : c - 1 < (k + 1) * (2 * blockSize μ η) := by omega
  have hge : k ≤ (c - 1) / (2 * blockSize μ η) := (Nat.le_div_iff_mul_le h2r).mpr h1
  have hlt : (c - 1) / (2 * blockSize μ η) < k + 1 := (Nat.div_lt_iff_lt_mul h2r).mpr h2
  omega

/-- Every active color `c ∈ [1, η * (2 * r)]` lies in `colorPairBlock μ η ((c - 1) / (2 * r) + 1)`
with `(c - 1) / (2 * r) < η`. -/
theorem mem_colorPairBlock_of_active {μ η c : ℕ} (hr : 0 < blockSize μ η)
    (hc1 : 1 ≤ c) (hc2 : c ≤ η * (2 * blockSize μ η)) :
    (c - 1) / (2 * blockSize μ η) < η ∧
    c ∈ colorPairBlock μ η ((c - 1) / (2 * blockSize μ η) + 1) := by
  have h2r : 0 < 2 * blockSize μ η := by omega
  have hlt_mul : c - 1 < η * (2 * blockSize μ η) := by omega
  have hdiv_lt : (c - 1) / (2 * blockSize μ η) < η :=
    (Nat.div_lt_iff_lt_mul h2r).mpr hlt_mul
  refine ⟨hdiv_lt, ?_⟩
  rw [mem_colorPairBlock_iff (Nat.succ_pos _), Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have hdm := Nat.div_add_mod (c - 1) (2 * blockSize μ η)
  have hmod := Nat.mod_lt (c - 1) h2r
  have hcomm : (c - 1) / (2 * blockSize μ η) * (2 * blockSize μ η) =
      2 * blockSize μ η * ((c - 1) / (2 * blockSize μ η)) := Nat.mul_comm _ _
  have hsucc : ((c - 1) / (2 * blockSize μ η) + 1) * (2 * blockSize μ η) =
      (c - 1) / (2 * blockSize μ η) * (2 * blockSize μ η) + 2 * blockSize μ η := by ring
  omega

/-- Active color bound `activeColors μ η = η * (2 * blockSize μ η)`. -/
theorem activeColors_eq_mul_twoR (μ η : ℕ) :
    activeColors μ η = η * (2 * blockSize μ η) := by
  unfold activeColors; ring

/-- For a `SparsifyResult` whose `colorSets` are `colorPairBlock μ η (k + 1)` and satisfying
`SparsifyPost`, every u-fan `f ∈ sp.ufans` has `1 ≤ f.colorCenter ≤ η * (2 * r)` and belongs to
`subUFansRaw sp k` iff `(f.colorCenter - 1) / (2 * r) = k.val`. -/
theorem ufan_subIdx_spec {G : EdgeGraph ℕ ℕ} {μ : ℕ} {χ : ℕ → Option ℕ}
    {U : Finset (UFan3 ℕ ℕ)} {η K₁ : ℕ} {sp : SparsifyResult ℕ ℕ η}
    (hη : 10 ≤ η) (hμ : 10 * η < μ)
    (hcs : sp.colorSets = fun k : Fin η => colorPairBlock μ η (k.val + 1))
    (hsp : SparsifyPost G μ χ U η sp K₁) {f : UFan3 ℕ ℕ} (hf : f ∈ sp.ufans) :
    let twoR := 2 * blockSize μ η
    1 ≤ f.colorCenter ∧ f.colorCenter ≤ η * twoR ∧
    (f.colorCenter - 1) / twoR < η ∧
    (∀ k : Fin η, f ∈ subUFansRaw sp k ↔ (f.colorCenter - 1) / twoR = k.val) ∧
    (∀ k : Fin η, f ∈ subUFansRaw sp k →
      f.colorCenter ∈ colorPairBlock μ η (k.val + 1) ∧
      f.colorLeaf₁ ∈ colorPairBlock μ η (k.val + 1) ∧
      f.colorLeaf₂ ∈ colorPairBlock μ η (k.val + 1)) := by
  have hr : 0 < blockSize μ η := blockSize_pos (by omega) (by omega)
  obtain ⟨k0, hk0⟩ := hsp.2.2.2.2.2.2.1 f hf
  have huf := hsp.2.2.1.mem_ufan f hf
  have hsub_type : f.type ⊆ sp.colorSets k0 :=
    (huf.type_mem_colorTypes_self_iff).mp hk0
  have hcc_mem : f.colorCenter ∈ colorPairBlock μ η (k0.val + 1) := by
    have := hsub_type (by simp [UFan3.type] : f.colorCenter ∈ f.type)
    rwa [hcs] at this
  have hcl1_mem : f.colorLeaf₁ ∈ colorPairBlock μ η (k0.val + 1) := by
    have := hsub_type (by simp [UFan3.type] : f.colorLeaf₁ ∈ f.type)
    rwa [hcs] at this
  have hcl2_mem : f.colorLeaf₂ ∈ colorPairBlock μ η (k0.val + 1) := by
    have := hsub_type (by simp [UFan3.type] : f.colorLeaf₂ ∈ f.type)
    rwa [hcs] at this
  have hdiv0 : (f.colorCenter - 1) / (2 * blockSize μ η) = k0.val :=
    div_twoR_of_mem_colorPairBlock hr hcc_mem
  have hcc_b := (mem_colorPairBlock_iff (by omega)).mp hcc_mem
  have hle_q : (k0.val + 1) * (2 * blockSize μ η) ≤ η * (2 * blockSize μ η) :=
    Nat.mul_le_mul_right _ k0.isLt
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · intro k
    constructor
    · intro hfk
      rw [mem_subUFansRaw] at hfk
      have hsub_k : f.type ⊆ sp.colorSets k := (huf.type_mem_colorTypes_self_iff).mp hfk.2
      have hcc_k : f.colorCenter ∈ colorPairBlock μ η (k.val + 1) := by
        have := hsub_k (by simp [UFan3.type] : f.colorCenter ∈ f.type); rwa [hcs] at this
      exact div_twoR_of_mem_colorPairBlock hr hcc_k
    · intro hdiv
      have hkk : k = k0 := Fin.ext (by omega)
      subst hkk
      exact mem_subUFansRaw.mpr ⟨hf, hk0⟩
  · intro k hfk
    have hdiv : (f.colorCenter - 1) / (2 * blockSize μ η) = k.val := by
      rw [mem_subUFansRaw] at hfk
      have hsub_k : f.type ⊆ sp.colorSets k := (huf.type_mem_colorTypes_self_iff).mp hfk.2
      have hcc_k : f.colorCenter ∈ colorPairBlock μ η (k.val + 1) := by
        have := hsub_k (by simp [UFan3.type] : f.colorCenter ∈ f.type); rwa [hcs] at this
      exact div_twoR_of_mem_colorPairBlock hr hcc_k
    have hkk : k = k0 := Fin.ext (by omega)
    subst hkk
    exact ⟨hcc_mem, hcl1_mem, hcl2_mem⟩

/-! ### Edge bijection and renumbered subproblem transport -/

/-- A bijection between local edge indices `{0, …, m_k - 1}` and a subgraph edge set `E_k ⊆ ℕ`. -/
structure EdgeBij (E_k : Finset ℕ) (m_k : ℕ) where
  toOrig : ℕ → ℕ
  toLocal : ℕ → ℕ
  toOrig_mem : ∀ e' < m_k, toOrig e' ∈ E_k
  toLocal_lt : ∀ e ∈ E_k, toLocal e < m_k
  toLocal_toOrig : ∀ e' < m_k, toLocal (toOrig e') = e'
  toOrig_toLocal : ∀ e ∈ E_k, toOrig (toLocal e) = e

theorem EdgeBij.card_eq {E_k : Finset ℕ} {m_k : ℕ} (B : EdgeBij E_k m_k) :
    E_k.card = m_k := by
  rw [← Finset.card_range m_k]
  exact Finset.card_bij (fun e _ => B.toLocal e)
    (fun e he => Finset.mem_range.mpr (B.toLocal_lt e he))
    (fun e₁ he₁ e₂ he₂ heq => by
      have := congrArg B.toOrig heq
      rwa [B.toOrig_toLocal e₁ he₁, B.toOrig_toLocal e₂ he₂] at this)
    (fun e' he' => ⟨B.toOrig e', B.toOrig_mem e' (Finset.mem_range.mp he'),
      B.toLocal_toOrig e' (Finset.mem_range.mp he')⟩)

theorem EdgeBij.toOrig_injOn {E_k : Finset ℕ} {m_k : ℕ} (B : EdgeBij E_k m_k)
    {e₁ e₂ : ℕ} (h1 : e₁ < m_k) (h2 : e₂ < m_k) (heq : B.toOrig e₁ = B.toOrig e₂) :
    e₁ = e₂ := by
  have := congrArg B.toLocal heq
  rwa [B.toLocal_toOrig e₁ h1, B.toLocal_toOrig e₂ h2] at this

theorem EdgeBij.toLocal_injOn {E_k : Finset ℕ} {m_k : ℕ} (B : EdgeBij E_k m_k)
    {e₁ e₂ : ℕ} (h1 : e₁ ∈ E_k) (h2 : e₂ ∈ E_k) (heq : B.toLocal e₁ = B.toLocal e₂) :
    e₁ = e₂ := by
  have := congrArg B.toOrig heq
  rwa [B.toOrig_toLocal e₁ h1, B.toOrig_toLocal e₂ h2] at this

/-- Renumbered subgraph on `Finset.range m_k` induced by `B.toOrig : {0..m_k-1} → E_k ⊆ G.edges`. -/
def renumGraph (G : EdgeGraph ℕ ℕ) {E_k : Finset ℕ} {m_k : ℕ}
    (hE : E_k ⊆ G.edges) (B : EdgeBij E_k m_k) : EdgeGraph ℕ ℕ where
  edges := Finset.range m_k
  ends := fun e' => if e' < m_k then G.ends (B.toOrig e') else s(0, 1)
  loopless := by
    intro e' he'
    have hlt : e' < m_k := Finset.mem_range.mp he'
    simp only [hlt, ↓reduceIte]
    exact G.loopless (B.toOrig e') (hE (B.toOrig_mem e' hlt))

/-- Renumbered coloring on `{0, …, m_k - 1}` pulled back along `B.toOrig`. -/
def renumColoring (χ_k : ℕ → Option ℕ) (toOrig : ℕ → ℕ) : ℕ → Option ℕ :=
  fun e' => χ_k (toOrig e')

/-- Pullback of a renumbered coloring `χ'_k` on `{0, …, m_k - 1}` back to `E_k` along `B.toLocal`. -/
def pullbackColoring (χ'_k : ℕ → Option ℕ) (toLocal : ℕ → ℕ) : ℕ → Option ℕ :=
  fun e => χ'_k (toLocal e)

/-- Map the two edge IDs of a `UFan3` by `g : ℕ → ℕ`, preserving vertices and colors. -/
def mapUFanEdges (g : ℕ → ℕ) (f : UFan3 ℕ ℕ) : UFan3 ℕ ℕ where
  center := f.center
  leaf₁ := f.leaf₁
  leaf₂ := f.leaf₂
  edge₁ := g f.edge₁
  edge₂ := g f.edge₂
  colorCenter := f.colorCenter
  colorLeaf₁ := f.colorLeaf₁
  colorLeaf₂ := f.colorLeaf₂

@[simp] theorem mapUFanEdges_colorAt (g : ℕ → ℕ) (f : UFan3 ℕ ℕ) (x : ℕ) :
    (mapUFanEdges g f).colorAt x = f.colorAt x := rfl

@[simp] theorem mapUFanEdges_edges (g : ℕ → ℕ) (f : UFan3 ℕ ℕ) :
    (mapUFanEdges g f).edges = f.edges.image g := by
  ext e; simp [UFan3.edges, mapUFanEdges]

/-- Renumbered collection of u-fans on `{0, …, m_k - 1}`. -/
def renumUFans (U_k : Finset (UFan3 ℕ ℕ)) (toLocal : ℕ → ℕ) : Finset (UFan3 ℕ ℕ) :=
  U_k.image (mapUFanEdges toLocal)

theorem renumGraph_edges (G : EdgeGraph ℕ ℕ) {E_k : Finset ℕ} {m_k : ℕ}
    (hE : E_k ⊆ G.edges) (B : EdgeBij E_k m_k) :
    (renumGraph G hE B).edges = Finset.range m_k := rfl

theorem renumGraph_ends_of_lt (G : EdgeGraph ℕ ℕ) {E_k : Finset ℕ} {m_k : ℕ}
    (hE : E_k ⊆ G.edges) (B : EdgeBij E_k m_k) {e' : ℕ} (he' : e' < m_k) :
    (renumGraph G hE B).ends e' = G.ends (B.toOrig e') := by
  simp [renumGraph, he']

theorem renumGraph_ends_lt {G : EdgeGraph ℕ ℕ} {E_k : Finset ℕ} {m_k n : ℕ}
    (hE : E_k ⊆ G.edges) (B : EdgeBij E_k m_k)
    (hends : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < n) :
    ∀ e' ∈ (renumGraph G hE B).edges, ∀ x ∈ (renumGraph G hE B).ends e', x < n := by
  intro e' he' x hx
  have hlt : e' < m_k := Finset.mem_range.mp he'
  rw [renumGraph_ends_of_lt G hE B hlt] at hx
  exact hends (B.toOrig e') (hE (B.toOrig_mem e' hlt)) x hx

/-- Transport of `IsPartialColoring` forward along `EdgeBij`. -/
theorem renum_isPartialColoring {G : EdgeGraph ℕ ℕ} {E_k : Finset ℕ} {m_k μ_k : ℕ}
    {χ_k : ℕ → Option ℕ} (hE : E_k ⊆ G.edges) (B : EdgeBij E_k m_k)
    (hχ : (G.restrict E_k hE).IsPartialColoring μ_k χ_k) :
    (renumGraph G hE B).IsPartialColoring μ_k (renumColoring χ_k B.toOrig) := by
  refine ⟨?_, ?_⟩
  · intro e' he' c hc
    have hlt : e' < m_k := Finset.mem_range.mp he'
    exact hχ.color_bounds (B.toOrig_mem e' hlt) hc
  · intro e₁ he₁ e₂ he₂ hne ⟨x, hx₁, hx₂⟩ c hc₁ hc₂
    have h1 : e₁ < m_k := Finset.mem_range.mp he₁
    have h2 : e₂ < m_k := Finset.mem_range.mp he₂
    rw [renumGraph_ends_of_lt G hE B h1] at hx₁
    rw [renumGraph_ends_of_lt G hE B h2] at hx₂
    have hne' : B.toOrig e₁ ≠ B.toOrig e₂ := fun heq => hne (B.toOrig_injOn h1 h2 heq)
    exact hχ.2 (B.toOrig e₁) (B.toOrig_mem e₁ h1) (B.toOrig e₂) (B.toOrig_mem e₂ h2) hne' ⟨x, hx₁, hx₂⟩ c hc₁ hc₂

/-- Transport of `miss` forward along `EdgeBij`. -/
theorem renum_miss {G : EdgeGraph ℕ ℕ} {E_k : Finset ℕ} {m_k μ_k : ℕ}
    {χ_k : ℕ → Option ℕ} (hE : E_k ⊆ G.edges) (B : EdgeBij E_k m_k) (x : ℕ) :
    (renumGraph G hE B).miss μ_k (renumColoring χ_k B.toOrig) x =
      (G.restrict E_k hE).miss μ_k χ_k x := by
  ext c
  simp only [EdgeGraph.mem_miss]
  constructor
  · rintro ⟨hc, hfree⟩
    refine ⟨hc, fun e he hxe => ?_⟩
    have hlt := B.toLocal_lt e he
    have h1 := hfree (B.toLocal e) (Finset.mem_range.mpr hlt)
      (by rw [renumGraph_ends_of_lt G hE B hlt, B.toOrig_toLocal e he]; exact hxe)
    simpa [renumColoring, B.toOrig_toLocal e he] using h1
  · rintro ⟨hc, hfree⟩
    refine ⟨hc, fun e' he' hxe' => ?_⟩
    have hlt : e' < m_k := Finset.mem_range.mp he'
    rw [renumGraph_ends_of_lt G hE B hlt] at hxe'
    exact hfree (B.toOrig e') (B.toOrig_mem e' hlt) hxe'

/-- Transport of `IsSeparableUFans` forward along `EdgeBij`. -/
theorem renum_isSeparableUFans {G : EdgeGraph ℕ ℕ} {E_k : Finset ℕ} {m_k μ_k : ℕ}
    {χ_k : ℕ → Option ℕ} {U_k : Finset (UFan3 ℕ ℕ)}
    (hE : E_k ⊆ G.edges) (B : EdgeBij E_k m_k)
    (hU : IsSeparableUFans (G.restrict E_k hE) μ_k χ_k U_k) :
    IsSeparableUFans (renumGraph G hE B) μ_k (renumColoring χ_k B.toOrig)
      (renumUFans U_k B.toLocal) := by
  have huf_map : ∀ f ∈ U_k, IsUFan (renumGraph G hE B) μ_k (renumColoring χ_k B.toOrig)
      (mapUFanEdges B.toLocal f) := by
    intro f hf
    have huf := hU.mem_ufan f hf
    have he1 : B.toLocal f.edge₁ < m_k := B.toLocal_lt f.edge₁ huf.edge₁_mem
    have he2 : B.toLocal f.edge₂ < m_k := B.toLocal_lt f.edge₂ huf.edge₂_mem
    refine ⟨{
      center_ne_leaf₁ := huf.center_ne_leaf₁
      center_ne_leaf₂ := huf.center_ne_leaf₂
      leaf₁_ne_leaf₂ := huf.leaf₁_ne_leaf₂
      edge₁_mem := Finset.mem_range.mpr he1
      ends_edge₁ := by
        simp only [mapUFanEdges, renumGraph_ends_of_lt G hE B he1, B.toOrig_toLocal f.edge₁ huf.edge₁_mem]
        exact huf.ends_edge₁
      uncolored_edge₁ := by
        simp only [mapUFanEdges, renumColoring, B.toOrig_toLocal f.edge₁ huf.edge₁_mem]
        exact huf.uncolored_edge₁
      edge₂_mem := Finset.mem_range.mpr he2
      ends_edge₂ := by
        simp only [mapUFanEdges, renumGraph_ends_of_lt G hE B he2, B.toOrig_toLocal f.edge₂ huf.edge₂_mem]
        exact huf.ends_edge₂
      uncolored_edge₂ := by
        simp only [mapUFanEdges, renumColoring, B.toOrig_toLocal f.edge₂ huf.edge₂_mem]
        exact huf.uncolored_edge₂
      colorCenter_miss := by rw [renum_miss]; exact huf.colorCenter_miss
      colorLeaf₁_miss := by rw [renum_miss]; exact huf.colorLeaf₁_miss
      colorLeaf₂_miss := by rw [renum_miss]; exact huf.colorLeaf₂_miss
    }, huf.colorCenter_ne_leaf₁, huf.colorLeaf₁_eq_leaf₂⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro g hg
    obtain ⟨f, hfU, rfl⟩ := Finset.mem_image.mp hg
    exact (huf_map f hfU).toIsDamagedUFan
  · intro g₁ hg₁ g₂ hg₂ hne
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp hg₂
    have hne_f : f₁ ≠ f₂ := fun heq => hne (by rw [heq])
    rw [mapUFanEdges_edges, mapUFanEdges_edges, Finset.disjoint_left]
    intro e' he₁' he₂'
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he₁'
    obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp he₂'
    have h1E : e₁ ∈ E_k := by
      have huf := hU.mem_ufan f₁ hf₁
      simp only [UFan3.edges, Finset.mem_insert, Finset.mem_singleton] at he₁
      rcases he₁ with rfl | rfl <;> [exact huf.edge₁_mem; exact huf.edge₂_mem]
    have h2E : e₂ ∈ E_k := by
      have huf := hU.mem_ufan f₂ hf₂
      simp only [UFan3.edges, Finset.mem_insert, Finset.mem_singleton] at he₂
      rcases he₂ with rfl | rfl <;> [exact huf.edge₁_mem; exact huf.edge₂_mem]
    have hsame : e₁ = e₂ := B.toLocal_injOn h1E h2E heq.symm
    subst hsame
    exact Finset.disjoint_left.mp (hU.edge_disjoint f₁ hf₁ f₂ hf₂ hne_f) he₁ he₂
  · intro x g₁ hg₁ g₂ hg₂ c hc₁ hc₂
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp hg₂
    have heq := hU.color_inj x f₁ hf₁ f₂ hf₂ c hc₁ hc₂
    rw [heq]
  · intro g hg
    obtain ⟨f, hfU, rfl⟩ := Finset.mem_image.mp hg
    exact huf_map f hfU

theorem renumUFans_card {G : EdgeGraph ℕ ℕ} {E_k : Finset ℕ} {m_k μ_k : ℕ}
    {χ_k : ℕ → Option ℕ} {U_k : Finset (UFan3 ℕ ℕ)}
    (hE : E_k ⊆ G.edges) (B : EdgeBij E_k m_k)
    (hU : IsSeparableUFans (G.restrict E_k hE) μ_k χ_k U_k) :
    (renumUFans U_k B.toLocal).card = U_k.card := by
  refine Finset.card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq => ?_
  have huf1 := hU.mem_ufan f₁ hf₁
  have huf2 := hU.mem_ufan f₂ hf₂
  have he1 : f₁.edge₁ = f₂.edge₁ :=
    B.toLocal_injOn huf1.edge₁_mem huf2.edge₁_mem (congrArg UFan3.edge₁ heq)
  have he2 : f₁.edge₂ = f₂.edge₂ :=
    B.toLocal_injOn huf1.edge₂_mem huf2.edge₂_mem (congrArg UFan3.edge₂ heq)
  cases f₁; cases f₂
  simp only [mapUFanEdges, UFan3.mk.injEq] at heq
  simp only [UFan3.mk.injEq]
  exact ⟨heq.1, heq.2.1, heq.2.2.1, he1, he2, heq.2.2.2.2.2.1, heq.2.2.2.2.2.2.1, heq.2.2.2.2.2.2.2⟩

/-- Transport `ExtendDepthPost` backward from the renumbered subproblem `(renumGraph, renumColoring,
renumUFans)` to the model's `(G.restrict E_k hE, χ_k, U_k)`. -/
theorem pullback_extendDepthPost {G : EdgeGraph ℕ ℕ} {E_k : Finset ℕ} {m_k μ_k η K₁ K₂ s : ℕ}
    {χ_k χ'_k : ℕ → Option ℕ} {U_k : Finset (UFan3 ℕ ℕ)}
    (hE : E_k ⊆ G.edges) (B : EdgeBij E_k m_k)
    (hU : IsSeparableUFans (G.restrict E_k hE) μ_k χ_k U_k)
    (hpost : ExtendDepthPost (renumGraph G hE B) μ_k (renumColoring χ_k B.toOrig)
      (renumUFans U_k B.toLocal) η ⟨χ'_k, s⟩ K₁ K₂) :
    ExtendDepthPost (G.restrict E_k hE) μ_k χ_k U_k η
      ⟨pullbackColoring χ'_k B.toLocal, s⟩ K₁ K₂ := by
  obtain ⟨⟨S', hS'_uncol, hS'_ext, hS'_card⟩, hemp, hbase, hne⟩ := hpost
  have hcardU : (renumUFans U_k B.toLocal).card = U_k.card := renumUFans_card hE B hU
  have hcardE : (G.restrict E_k hE).edges.card = (renumGraph G hE B).edges.card := by
    simp [EdgeGraph.restrict, renumGraph, B.card_eq]
  have hemp_iff : renumUFans U_k B.toLocal = ∅ ↔ U_k = ∅ := by
    simp [renumUFans]
  let S : Finset ℕ := S'.image B.toOrig
  have hS_card : S.card = S'.card := by
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
    have h1 := Finset.mem_range.mp (EdgeGraph.mem_uncolored.mp (hS'_uncol he₁)).1
    have h2 := Finset.mem_range.mp (EdgeGraph.mem_uncolored.mp (hS'_uncol he₂)).1
    exact B.toOrig_injOn h1 h2 heq
  have hS_uncol : S ⊆ (G.restrict E_k hE).uncolored χ_k := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    have hu' := EdgeGraph.mem_uncolored.mp (hS'_uncol he')
    have hlt : e' < m_k := Finset.mem_range.mp hu'.1
    exact EdgeGraph.mem_uncolored.mpr ⟨B.toOrig_mem e' hlt, hu'.2⟩
  have hS_ext : (G.restrict E_k hE).ExtendsTo μ_k χ_k (pullbackColoring χ'_k B.toLocal) S := by
    obtain ⟨hS'_prop, hS'_tgt, hS'_pres⟩ := hS'_ext
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro e he c hc
      have hlt := B.toLocal_lt e he
      exact hS'_prop.color_bounds (Finset.mem_range.mpr hlt) hc
    · intro e₁ he₁ e₂ he₂ hne_e ⟨x, hx₁, hx₂⟩ c hc₁ hc₂
      have h1 := B.toLocal_lt e₁ he₁
      have h2 := B.toLocal_lt e₂ he₂
      have hne' : B.toLocal e₁ ≠ B.toLocal e₂ := fun heq => hne_e (B.toLocal_injOn he₁ he₂ heq)
      have hx₁' : x ∈ (renumGraph G hE B).ends (B.toLocal e₁) := by
        rw [renumGraph_ends_of_lt G hE B h1, B.toOrig_toLocal e₁ he₁]; exact hx₁
      have hx₂' : x ∈ (renumGraph G hE B).ends (B.toLocal e₂) := by
        rw [renumGraph_ends_of_lt G hE B h2, B.toOrig_toLocal e₂ he₂]; exact hx₂
      exact hS'_prop.2 (B.toLocal e₁) (Finset.mem_range.mpr h1) (B.toLocal e₂) (Finset.mem_range.mpr h2)
        hne' ⟨x, hx₁', hx₂'⟩ c hc₁ hc₂
    · intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      have hlt := Finset.mem_range.mp (EdgeGraph.mem_uncolored.mp (hS'_uncol he')).1
      simpa [pullbackColoring, B.toLocal_toOrig e' hlt] using hS'_tgt e' he'
    · intro e he hcol
      have hlt := B.toLocal_lt e he
      have hcol' : renumColoring χ_k B.toOrig (B.toLocal e) ≠ none := by
        simpa [renumColoring, B.toOrig_toLocal e he] using hcol
      exact hS'_pres (B.toLocal e) (Finset.mem_range.mpr hlt) hcol'
  refine ⟨⟨S, hS_uncol, hS_ext, ?_⟩, ?_, ?_, ?_⟩
  · rwa [hS_card, ← hcardU]
  · intro h0; exact hemp (hemp_iff.mpr h0)
  · intro hne0 hμ; rw [hcardE]; exact hbase (mt hemp_iff.mp hne0) hμ
  · intro hne0; rw [hcardE]; exact hne (mt hemp_iff.mp hne0)

/-! ### Heavy-child swap involution (`SwapSpec`, `swapInv`) -/

/-- Specification of the swap lists `(swapA, swapB)` for a subset `S ⊆ Finset.range m` of size
`mStar = S.card`: `swapA` lists the `s` holes in `Finset.range mStar \ S`, and `swapB` lists the
`s` overflow elements in `S \ Finset.range mStar`. -/
structure SwapSpec (m mStar : ℕ) (S : Finset ℕ) (swapA swapB : List ℕ) : Prop where
  sub : S ⊆ Finset.range m
  card_eq : S.card = mStar
  nodupA : swapA.Nodup
  nodupB : swapB.Nodup
  setA : swapA.toFinset = Finset.range mStar \ S
  setB : swapB.toFinset = S \ Finset.range mStar

theorem SwapSpec.length_eq {m mStar : ℕ} {S : Finset ℕ} {swapA swapB : List ℕ}
    (h : SwapSpec m mStar S swapA swapB) : swapA.length = swapB.length := by
  have h1 : swapA.length = (Finset.range mStar \ S).card := by
    rw [← List.toFinset_card_of_nodup h.nodupA, h.setA]
  have h2 : swapB.length = (S \ Finset.range mStar).card := by
    rw [← List.toFinset_card_of_nodup h.nodupB, h.setB]
  have h3 := Finset.card_sdiff_add_card_inter (Finset.range mStar) S
  have h4 := Finset.card_sdiff_add_card_inter S (Finset.range mStar)
  rw [Finset.inter_comm, Finset.card_range] at h3
  have hc := h.card_eq
  omega

theorem SwapSpec.length_le_sub {m mStar : ℕ} {S : Finset ℕ} {swapA swapB : List ℕ}
    (h : SwapSpec m mStar S swapA swapB) : swapA.length ≤ m - mStar := by
  rw [h.length_eq, ← List.toFinset_card_of_nodup h.nodupB, h.setB]
  have hsub : S \ Finset.range mStar ⊆ Finset.range m \ Finset.range mStar :=
    Finset.sdiff_subset_sdiff h.sub subset_rfl
  have hle := Finset.card_le_card hsub
  have hmStar : mStar ≤ m := by
    rw [← h.card_eq, ← Finset.card_range m]; exact Finset.card_le_card h.sub
  have hcard : (Finset.range m \ Finset.range mStar).card = m - mStar := by
    rw [Finset.card_sdiff_of_subset (Finset.range_mono hmStar), Finset.card_range, Finset.card_range]
  omega

/-- Involution swapping `swapA[t] ↔ swapB[t]` for every `t < swapA.length` and fixing all other
natural numbers. -/
def swapInv (swapA swapB : List ℕ) (x : ℕ) : ℕ :=
  if x ∈ swapA then swapB.getD (swapA.idxOf x) 0
  else if x ∈ swapB then swapA.getD (swapB.idxOf x) 0
  else x

theorem SwapSpec.mem_A_lt {m mStar : ℕ} {S : Finset ℕ} {swapA swapB : List ℕ}
    (h : SwapSpec m mStar S swapA swapB) {x : ℕ} (hx : x ∈ swapA) : x < mStar ∧ x ∉ S := by
  have hx' : x ∈ Finset.range mStar \ S := by rw [← h.setA]; exact List.mem_toFinset.mpr hx
  rw [Finset.mem_sdiff, Finset.mem_range] at hx'
  exact hx'

theorem SwapSpec.mem_B_ge {m mStar : ℕ} {S : Finset ℕ} {swapA swapB : List ℕ}
    (h : SwapSpec m mStar S swapA swapB) {x : ℕ} (hx : x ∈ swapB) : mStar ≤ x ∧ x ∈ S ∧ x < m := by
  have hx' : x ∈ S \ Finset.range mStar := by rw [← h.setB]; exact List.mem_toFinset.mpr hx
  rw [Finset.mem_sdiff, Finset.mem_range] at hx'
  exact ⟨Nat.not_lt.mp hx'.2, hx'.1, Finset.mem_range.mp (h.sub hx'.1)⟩

theorem SwapSpec.swapInv_at_A {m mStar : ℕ} {S : Finset ℕ} {swapA swapB : List ℕ}
    (h : SwapSpec m mStar S swapA swapB) {t : ℕ} (ht : t < swapA.length) :
    swapInv swapA swapB (swapA[t]'ht) = swapB[t]'(h.length_eq ▸ ht) := by
  have hmem : swapA[t]'ht ∈ swapA := List.getElem_mem ht
  simp only [swapInv, hmem, ↓reduceIte]
  have hidx : swapA.idxOf (swapA[t]'ht) = t := List.Nodup.idxOf_getElem h.nodupA t ht
  rw [hidx, List.getD_eq_getElem _ _ (h.length_eq ▸ ht)]

theorem SwapSpec.swapInv_at_B {m mStar : ℕ} {S : Finset ℕ} {swapA swapB : List ℕ}
    (h : SwapSpec m mStar S swapA swapB) {t : ℕ} (ht : t < swapB.length) :
    swapInv swapA swapB (swapB[t]'ht) = swapA[t]'(h.length_eq.symm ▸ ht) := by
  have hmemB : swapB[t]'ht ∈ swapB := List.getElem_mem ht
  have hnotA : swapB[t]'ht ∉ swapA := fun hA => by
    have := (h.mem_A_lt hA).1
    have := (h.mem_B_ge hmemB).1
    omega
  simp only [swapInv, hnotA, hmemB, ↓reduceIte]
  have hidx : swapB.idxOf (swapB[t]'ht) = t := List.Nodup.idxOf_getElem h.nodupB t ht
  rw [hidx, List.getD_eq_getElem _ _ (h.length_eq.symm ▸ ht)]

theorem SwapSpec.swapInv_invol {m mStar : ℕ} {S : Finset ℕ} {swapA swapB : List ℕ}
    (h : SwapSpec m mStar S swapA swapB) (x : ℕ) :
    swapInv swapA swapB (swapInv swapA swapB x) = x := by
  by_cases hA : x ∈ swapA
  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hA
    rw [h.swapInv_at_A ht, h.swapInv_at_B (h.length_eq ▸ ht)]
  · by_cases hB : x ∈ swapB
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hB
      rw [h.swapInv_at_B ht, h.swapInv_at_A (h.length_eq.symm ▸ ht)]
    · simp [swapInv, hA, hB]

/-- `swapInv swapA swapB` gives a self-inverse `EdgeBij S mStar`. -/
def SwapSpec.toEdgeBij {m mStar : ℕ} {S : Finset ℕ} {swapA swapB : List ℕ}
    (h : SwapSpec m mStar S swapA swapB) : EdgeBij S mStar where
  toOrig := swapInv swapA swapB
  toLocal := swapInv swapA swapB
  toOrig_mem := by
    intro e' he'
    by_cases hS : e' ∈ S
    · have hnotA : e' ∉ swapA := fun hA => (h.mem_A_lt hA).2 hS
      have hnotB : e' ∉ swapB := fun hB => by have := (h.mem_B_ge hB).1; omega
      simp [swapInv, hnotA, hnotB, hS]
    · have hA : e' ∈ swapA := List.mem_toFinset.mp (h.setA.symm ▸ Finset.mem_sdiff.mpr
        ⟨Finset.mem_range.mpr he', hS⟩)
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hA
      rw [h.swapInv_at_A ht]
      exact (h.mem_B_ge (List.getElem_mem (h.length_eq ▸ ht))).2.1
  toLocal_lt := by
    intro e he
    by_cases hlt : e < mStar
    · have hnotA : e ∉ swapA := fun hA => (h.mem_A_lt hA).2 he
      have hnotB : e ∉ swapB := fun hB => by have := (h.mem_B_ge hB).1; omega
      simp [swapInv, hnotA, hnotB, hlt]
    · have hB : e ∈ swapB := List.mem_toFinset.mp (h.setB.symm ▸ Finset.mem_sdiff.mpr
        ⟨he, fun hmem => hlt (Finset.mem_range.mp hmem)⟩)
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hB
      rw [h.swapInv_at_B ht]
      exact (h.mem_A_lt (List.getElem_mem (h.length_eq.symm ▸ ht))).1
  toLocal_toOrig := fun e' _ => h.swapInv_invol e'
  toOrig_toLocal := fun e _ => h.swapInv_invol e

/-! ### Config shrinking & `Assn.free` splitting helpers -/

/-- Shrink `SubColCfg` to a subproblem of size `m' ≤ cfg.m` and palette `μ' ≤ cfg.μ`, reusing the
exact same header and backing-array base addresses. -/
def subColCfgShrink (cfg : SubColCfg) (m' μ' : ℕ) : SubColCfg :=
  { cfg with m := m', μ := μ' }

/-- Shrink `UFan3Cfg` to a subproblem of size `m' ≤ uCfg.m` and palette `μ' ≤ uCfg.μ`, reusing the
exact same header and backing-array base addresses. -/
def ufan3CfgShrink (uCfg : UFan3Cfg) (m' μ' : ℕ) : UFan3Cfg :=
  { uCfg with m := m', μ := μ' }

theorem CfgMatch.shrink {cCfg : SubColCfg} {uCfg : UFan3Cfg}
    (hm : CfgMatch cCfg uCfg) (m' μ' : ℕ) :
    CfgMatch (subColCfgShrink cCfg m' μ') (ufan3CfgShrink uCfg m' μ') :=
  ⟨hm.1, rfl, rfl, hm.2.2.2.1, hm.2.2.2.2⟩

theorem subColWordOk_shrink {w : ℕ} {cfg : SubColCfg} (hW : SubColWordOk w cfg)
    {m' μ' : ℕ} (hm : m' ≤ cfg.m) (hμ : μ' ≤ cfg.μ) :
    SubColWordOk w (subColCfgShrink cfg m' μ') where
  key_lt := hW.key_lt
  m_lt := by have := hW.m_lt; dsimp [subColCfgShrink]; omega
  μ_lt := by have := hW.μ_lt; dsimp [subColCfgShrink]; omega
  dictH_lt := hW.dictH_lt
  uArr_bound := by have := hW.uArr_bound; dsimp [subColCfgShrink]; omega
  vArr_bound := by have := hW.vArr_bound; dsimp [subColCfgShrink]; omega
  phiArr_bound := by have := hW.phiArr_bound; dsimp [subColCfgShrink]; omega

theorem ufan3WordOk_shrink {w : ℕ} {uCfg : UFan3Cfg} (hW : UFan3WordOk w uCfg)
    {m' μ' : ℕ} (hm : m' ≤ uCfg.m) (hμ : μ' ≤ uCfg.μ) :
    UFan3WordOk w (ufan3CfgShrink uCfg m' μ') where
  key_lt := hW.key_lt
  rec_lt := by have := hW.rec_lt; dsimp [ufan3CfgShrink]; omega
  μ_lt := by have := hW.μ_lt; dsimp [ufan3CfgShrink]; omega
  dictH_lt := hW.dictH_lt
  rec_bound := by have := hW.rec_bound; dsimp [ufan3CfgShrink]; omega
  free_bound := by have := hW.free_bound; dsimp [ufan3CfgShrink]; omega
  owner_bound := by have := hW.owner_bound; dsimp [ufan3CfgShrink]; omega
  active_bound := by have := hW.active_bound; dsimp [ufan3CfgShrink]; omega

theorem subDictColorsFit_mono {μ₁ μ₂ : ℕ} {ds : DictState} (hle : μ₁ ≤ μ₂)
    (h : SubDictColorsFit μ₂ ds) : SubDictColorsFit μ₁ ds :=
  fun κB hκB => le_trans hle (h κB hκB)

/-- Split `Assn.free p b` into a prefix of length `a ≤ b` and the remaining tail. -/
theorem free_split_le (p : ℕ) {a b : ℕ} (h : a ≤ b) :
    Assn.free p b = Assn.free p a * Assn.free (p + a) (b - a) := by
  have heq : b = a + (b - a) := (Nat.add_sub_of_le h).symm
  conv_lhs => rw [heq]
  exact Assn.free_add p a (b - a)

/-- Split the four cleared backing regions of `SubColoringDS` (size `m`) into size-`m'` prefixes
and `(m - m')` tails. -/
theorem subCol_free_split_shrink (cH : ℕ) (cfg : SubColCfg) {m' : ℕ} (hm : m' ≤ cfg.m) :
    Assn.free cH 7 * Assn.free cfg.uArr cfg.m * Assn.free cfg.vArr cfg.m *
      Assn.free cfg.phiArr cfg.m =
    (Assn.free cH 7 * Assn.free cfg.uArr m' * Assn.free cfg.vArr m' *
      Assn.free cfg.phiArr m') *
    (Assn.free (cfg.uArr + m') (cfg.m - m') * Assn.free (cfg.vArr + m') (cfg.m - m') *
      Assn.free (cfg.phiArr + m') (cfg.m - m')) := by
  rw [free_split_le cfg.uArr hm, free_split_le cfg.vArr hm, free_split_le cfg.phiArr hm]
  ac_rfl

/-- Split the five cleared backing regions of `UFan3DS` (size `m`) into size-`m'` prefixes and
`(m - m')` tails. -/
theorem ufan3_free_split_shrink (uH : ℕ) (uCfg : UFan3Cfg) {m' : ℕ} (hm : m' ≤ uCfg.m) :
    Assn.free uH 9 * Assn.free uCfg.recBase (9 * uCfg.m) *
      Assn.free uCfg.freeIdBase uCfg.m * Assn.free uCfg.edgeOwnerBase uCfg.m *
      Assn.free uCfg.activeFansBase (2 * uCfg.m + 2) =
    (Assn.free uH 9 * Assn.free uCfg.recBase (9 * m') *
      Assn.free uCfg.freeIdBase m' * Assn.free uCfg.edgeOwnerBase m' *
      Assn.free uCfg.activeFansBase (2 * m' + 2)) *
    (Assn.free (uCfg.recBase + 9 * m') (9 * uCfg.m - 9 * m') *
      Assn.free (uCfg.freeIdBase + m') (uCfg.m - m') *
      Assn.free (uCfg.edgeOwnerBase + m') (uCfg.m - m') *
      Assn.free (uCfg.activeFansBase + (2 * m' + 2)) (2 * uCfg.m + 2 - (2 * m' + 2))) := by
  rw [free_split_le uCfg.recBase (by omega : 9 * m' ≤ 9 * uCfg.m),
      free_split_le uCfg.freeIdBase hm,
      free_split_le uCfg.edgeOwnerBase hm,
      free_split_le uCfg.activeFansBase (by omega : 2 * m' + 2 ≤ 2 * uCfg.m + 2)]
  ac_rfl

end VizingDet.Prog
