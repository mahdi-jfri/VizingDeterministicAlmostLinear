module

public import VizingDet.Main.Cor44Rel
public import VizingDet.Prog.Main.Cor44ExtPhase
import Mathlib.Tactic.Linarith

/-!
# Graph-isomorphism bridge from `localSubGraph` (`ℕ, ℕ`) to `x.graph` (`Fin n, Fin m`)

Transfers `IsSeparableUFans` and `ExtendDepthPost` from `Vizing.ExtendProg.localSubGraph x hsub`
(edges `Finset.range m'`, vertices `< x.n`) to `x.graph : EdgeGraph (Fin x.n) (Fin x.es.length)`
so that `Cor44LoopProg` can invoke `VizingDet.Cor44LoopInv.step` (`VizingDet/Main/Cor44Rel.lean`)
directly on `x.graph`.
-/

@[expose] public section

open WordRAM Vizing Vizing.ExtendProg VizingDet

namespace VizingDet.Prog

/-- Lift a `UFan3 ℕ ℕ` on `localSubGraph x hsub` into `UFan3 (Fin x.n) (Fin x.es.length)` on
`x.graph` (requires `0 < x.n` and `0 < x.es.length` for out-of-range defaults). -/
def liftUFan3 (x : ExtendToInput) (hsub : ∀ e ∈ x.sub, e < x.es.length)
    (hn : 0 < x.n) (hm : 0 < x.es.length) (f : UFan3 ℕ ℕ) :
    UFan3 (Fin x.n) (Fin x.es.length) where
  center := if h : f.center < x.n then ⟨f.center, h⟩ else ⟨0, hn⟩
  leaf₁ := if h : f.leaf₁ < x.n then ⟨f.leaf₁, h⟩ else ⟨0, hn⟩
  leaf₂ := if h : f.leaf₂ < x.n then ⟨f.leaf₂, h⟩ else ⟨0, hn⟩
  edge₁ := if h : f.edge₁ < x.sub.length then ⟨x.sub[f.edge₁]'h, hsub _ (List.getElem_mem h)⟩
           else ⟨0, hm⟩
  edge₂ := if h : f.edge₂ < x.sub.length then ⟨x.sub[f.edge₂]'h, hsub _ (List.getElem_mem h)⟩
           else ⟨0, hm⟩
  colorCenter := f.colorCenter
  colorLeaf₁ := f.colorLeaf₁
  colorLeaf₂ := f.colorLeaf₂

private theorem localSubGraph_ends_lt {x : ExtendToInput} {hsub : ∀ e ∈ x.sub, e < x.es.length}
    {e v : ℕ} (he : e ∈ (localSubGraph x hsub).edges) (hv : v ∈ (localSubGraph x hsub).ends e) :
    v < x.n := by
  have hlt : e < x.sub.length := Finset.mem_range.mp he
  rw [localSubGraph_ends hlt, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl <;> exact Fin.isLt _

private theorem localSubGraph_miss_iff {x : ExtendToInput} {hsub : ∀ e ∈ x.sub, e < x.es.length}
    {κ : ℕ} {col : List ℕ} {v : Fin x.n} {c : ℕ} :
    c ∈ (localSubGraph x hsub).miss κ (localCol x hsub col) v.val ↔
      c ∈ x.graph.miss κ (colOfList x.es.length col) v := by
  simp only [EdgeGraph.mem_miss]
  refine and_congr_right fun _ => ⟨fun h e he hv => ?_, fun h i hi hv => ?_⟩
  · have hmem : e.val ∈ x.sub := (mem_subFinset_iff x.es x.sub e).mp he
    obtain ⟨i, hi, hisub⟩ := List.getElem_of_mem hmem
    have hiE : i ∈ (localSubGraph x hsub).edges := Finset.mem_range.mpr hi
    have hiv : v.val ∈ (localSubGraph x hsub).ends i := by
      rw [localSubGraph_ends hi, Sym2.mem_iff]
      simp only [ExtendToInput.graph, subEdgeGraph_ends, List.get_eq_getElem, Sym2.mem_iff] at hv
      simp only [hisub]
      rcases hv with h1 | h1
      · exact Or.inl (congrArg Fin.val h1)
      · exact Or.inr (congrArg Fin.val h1)
    have hne := h i hiE hiv
    simp only [localCol, hi, ↓reduceDIte] at hne
    have heq : (⟨x.sub[i]'hi, hsub _ (List.getElem_mem hi)⟩ : Fin x.es.length) = e :=
      Fin.ext hisub
    rwa [heq] at hne
  · have hlt : i < x.sub.length := Finset.mem_range.mp hi
    let e : Fin x.es.length := ⟨x.sub[i]'hlt, hsub _ (List.getElem_mem hlt)⟩
    have heE : e ∈ x.graph.edges := (mem_subFinset_iff x.es x.sub e).mpr (List.getElem_mem hlt)
    have hev : v ∈ x.graph.ends e := by
      rw [localSubGraph_ends hlt, Sym2.mem_iff] at hv
      simp only [ExtendToInput.graph, subEdgeGraph_ends, List.get_eq_getElem, Sym2.mem_iff, e]
      rcases hv with h1 | h1
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext h1)
    have hne := h e heE hev
    simp only [localCol, hlt, ↓reduceDIte]
    exact hne

private theorem liftUFan3_isUFan {x : ExtendToInput} {hsub : ∀ e ∈ x.sub, e < x.es.length}
    (hn : 0 < x.n) (hm : 0 < x.es.length) {κ : ℕ} {col : List ℕ}
    {f : UFan3 ℕ ℕ} (hf : IsUFan (localSubGraph x hsub) κ (localCol x hsub col) f) :
    IsUFan x.graph κ (colOfList x.es.length col) (liftUFan3 x hsub hn hm f) := by
  have he1 : f.edge₁ < x.sub.length := Finset.mem_range.mp hf.edge₁_mem
  have he2 : f.edge₂ < x.sub.length := Finset.mem_range.mp hf.edge₂_mem
  have hc : f.center < x.n := localSubGraph_ends_lt hf.edge₁_mem (by rw [hf.ends_edge₁]; simp)
  have hl1 : f.leaf₁ < x.n := localSubGraph_ends_lt hf.edge₁_mem (by rw [hf.ends_edge₁]; simp)
  have hl2 : f.leaf₂ < x.n := localSubGraph_ends_lt hf.edge₂_mem (by rw [hf.ends_edge₂]; simp)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hf.colorCenter_ne_leaf₁, hf.colorLeaf₁_eq_leaf₂⟩
  · simp [liftUFan3, hc, hl1, Fin.ext_iff, hf.center_ne_leaf₁]
  · simp [liftUFan3, hc, hl2, Fin.ext_iff, hf.center_ne_leaf₂]
  · simp [liftUFan3, hl1, hl2, Fin.ext_iff, hf.leaf₁_ne_leaf₂]
  · simp only [liftUFan3, he1, ↓reduceDIte]
    exact (mem_subFinset_iff x.es x.sub _).mpr (List.getElem_mem he1)
  · simp only [liftUFan3, he1, hc, hl1, ↓reduceDIte, ExtendToInput.graph, subEdgeGraph_ends,
      List.get_eq_getElem]
    have h1 := hf.ends_edge₁; rw [localSubGraph_ends he1] at h1
    rw [Sym2.eq_iff] at h1 ⊢
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨Fin.ext ha, Fin.ext hb⟩
    · exact Or.inr ⟨Fin.ext ha, Fin.ext hb⟩
  · simp only [liftUFan3, he1, ↓reduceDIte]
    have h1 := hf.uncolored_edge₁; simp only [localCol, he1, ↓reduceDIte] at h1; exact h1
  · simp only [liftUFan3, he2, ↓reduceDIte]
    exact (mem_subFinset_iff x.es x.sub _).mpr (List.getElem_mem he2)
  · simp only [liftUFan3, he2, hc, hl2, ↓reduceDIte, ExtendToInput.graph, subEdgeGraph_ends,
      List.get_eq_getElem]
    have h2 := hf.ends_edge₂; rw [localSubGraph_ends he2] at h2
    rw [Sym2.eq_iff] at h2 ⊢
    rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨Fin.ext ha, Fin.ext hb⟩
    · exact Or.inr ⟨Fin.ext ha, Fin.ext hb⟩
  · simp only [liftUFan3, he2, ↓reduceDIte]
    have h2 := hf.uncolored_edge₂; simp only [localCol, he2, ↓reduceDIte] at h2; exact h2
  · simp only [liftUFan3, hc, ↓reduceDIte]
    exact localSubGraph_miss_iff.mp hf.colorCenter_miss
  · simp only [liftUFan3, hl1, ↓reduceDIte]
    exact localSubGraph_miss_iff.mp hf.colorLeaf₁_miss
  · simp only [liftUFan3, hl2, ↓reduceDIte]
    exact localSubGraph_miss_iff.mp hf.colorLeaf₂_miss

private theorem liftUFan3_injOn {x : ExtendToInput} {hsub : ∀ e ∈ x.sub, e < x.es.length}
    (hnd : x.sub.Nodup) (hn : 0 < x.n) (hm : 0 < x.es.length) {κ : ℕ} {col : List ℕ}
    {U : Finset (UFan3 ℕ ℕ)} (hU : IsSeparableUFans (localSubGraph x hsub) κ (localCol x hsub col) U) :
    Set.InjOn (liftUFan3 x hsub hn hm) U := by
  intro f₁ hf₁ f₂ hf₂ heq
  have h1 := hU.mem_ufan f₁ hf₁
  have h2 := hU.mem_ufan f₂ hf₂
  have he11 : f₁.edge₁ < x.sub.length := Finset.mem_range.mp h1.edge₁_mem
  have he12 : f₁.edge₂ < x.sub.length := Finset.mem_range.mp h1.edge₂_mem
  have he21 : f₂.edge₁ < x.sub.length := Finset.mem_range.mp h2.edge₁_mem
  have he22 : f₂.edge₂ < x.sub.length := Finset.mem_range.mp h2.edge₂_mem
  have hc1 : f₁.center < x.n := localSubGraph_ends_lt h1.edge₁_mem (by rw [h1.ends_edge₁]; simp)
  have hl11 : f₁.leaf₁ < x.n := localSubGraph_ends_lt h1.edge₁_mem (by rw [h1.ends_edge₁]; simp)
  have hl12 : f₁.leaf₂ < x.n := localSubGraph_ends_lt h1.edge₂_mem (by rw [h1.ends_edge₂]; simp)
  have hc2 : f₂.center < x.n := localSubGraph_ends_lt h2.edge₁_mem (by rw [h2.ends_edge₁]; simp)
  have hl21 : f₂.leaf₁ < x.n := localSubGraph_ends_lt h2.edge₁_mem (by rw [h2.ends_edge₁]; simp)
  have hl22 : f₂.leaf₂ < x.n := localSubGraph_ends_lt h2.edge₂_mem (by rw [h2.ends_edge₂]; simp)
  have hcen := congrArg (fun g => g.center.val) heq
  have hlf1 := congrArg (fun g => g.leaf₁.val) heq
  have hlf2 := congrArg (fun g => g.leaf₂.val) heq
  have hed1 := congrArg (fun g => g.edge₁.val) heq
  have hed2 := congrArg (fun g => g.edge₂.val) heq
  have hcc := congrArg UFan3.colorCenter heq
  have hcl1 := congrArg UFan3.colorLeaf₁ heq
  have hcl2 := congrArg UFan3.colorLeaf₂ heq
  simp only [liftUFan3, hc1, hl11, hl12, he11, he12, hc2, hl21, hl22, he21, he22,
    ↓reduceDIte] at hcen hlf1 hlf2 hed1 hed2 hcc hcl1 hcl2
  have hed1' : f₁.edge₁ = f₂.edge₁ := (List.Nodup.getElem_inj_iff hnd).mp hed1
  have hed2' : f₁.edge₂ = f₂.edge₂ := (List.Nodup.getElem_inj_iff hnd).mp hed2
  cases f₁; cases f₂
  simp only at hcen hlf1 hlf2 hed1' hed2' hcc hcl1 hcl2
  subst hcen; subst hlf1; subst hlf2; subst hed1'; subst hed2'; subst hcc; subst hcl1; subst hcl2
  rfl

/-- Lift a separable collection of u-fans on `localSubGraph x hsub` to `x.graph`, preserving
cardinality and `IsSeparableUFans`. -/
theorem liftUFan3_isSeparableUFans {x : ExtendToInput} {hsub : ∀ e ∈ x.sub, e < x.es.length}
    (hnd : x.sub.Nodup) (hn : 0 < x.n) (hm : 0 < x.es.length) {κ : ℕ} {col : List ℕ}
    {U : Finset (UFan3 ℕ ℕ)}
    (hU : IsSeparableUFans (localSubGraph x hsub) κ (localCol x hsub col) U) :
    let U' := U.image (liftUFan3 x hsub hn hm)
    IsSeparableUFans x.graph κ (colOfList x.es.length col) U' ∧ U'.card = U.card := by
  intro U'
  have hinj := liftUFan3_injOn hnd hn hm hU
  have hcard : U'.card = U.card := Finset.card_image_of_injOn hinj
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, hcard⟩
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    exact (liftUFan3_isUFan hn hm (hU.mem_ufan f hf)).toIsDamagedUFan
  · intro g₁ hg₁ g₂ hg₂ hne
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp hg₂
    have hfne : f₁ ≠ f₂ := fun h => hne (h ▸ rfl)
    have hdisj := hU.edge_disjoint f₁ hf₁ f₂ hf₂ hfne
    have h1 := hU.mem_ufan f₁ hf₁; have h2 := hU.mem_ufan f₂ hf₂
    have he11 : f₁.edge₁ < x.sub.length := Finset.mem_range.mp h1.edge₁_mem
    have he12 : f₁.edge₂ < x.sub.length := Finset.mem_range.mp h1.edge₂_mem
    have he21 : f₂.edge₁ < x.sub.length := Finset.mem_range.mp h2.edge₁_mem
    have he22 : f₂.edge₂ < x.sub.length := Finset.mem_range.mp h2.edge₂_mem
    rw [Finset.disjoint_left] at hdisj ⊢
    intro e he1 he2
    simp only [UFan3.edges, liftUFan3, he11, he12, he21, he22, ↓reduceDIte, Finset.mem_insert,
      Finset.mem_singleton] at he1 he2
    rcases he1 with rfl | rfl <;> rcases he2 with hEq | hEq
    · have h := (List.Nodup.getElem_inj_iff hnd).mp (congrArg Fin.val hEq)
      exact hdisj (a := f₁.edge₁) (by simp [UFan3.edges]) (by simp [UFan3.edges, h])
    · have h := (List.Nodup.getElem_inj_iff hnd).mp (congrArg Fin.val hEq)
      exact hdisj (a := f₁.edge₁) (by simp [UFan3.edges]) (by simp [UFan3.edges, h])
    · have h := (List.Nodup.getElem_inj_iff hnd).mp (congrArg Fin.val hEq)
      exact hdisj (a := f₁.edge₂) (by simp [UFan3.edges]) (by simp [UFan3.edges, h])
    · have h := (List.Nodup.getElem_inj_iff hnd).mp (congrArg Fin.val hEq)
      exact hdisj (a := f₁.edge₂) (by simp [UFan3.edges]) (by simp [UFan3.edges, h])
  · intro v g₁ hg₁ g₂ hg₂ c hc₁ hc₂
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp hg₂
    have h1 := hU.mem_ufan f₁ hf₁; have h2 := hU.mem_ufan f₂ hf₂
    have hcolAt : ∀ (f : UFan3 ℕ ℕ), IsUFan (localSubGraph x hsub) κ (localCol x hsub col) f →
        (liftUFan3 x hsub hn hm f).colorAt v = f.colorAt v.val := fun f hf => by
      have hc : f.center < x.n := localSubGraph_ends_lt hf.edge₁_mem (by rw [hf.ends_edge₁]; simp)
      have hl1 : f.leaf₁ < x.n := localSubGraph_ends_lt hf.edge₁_mem (by rw [hf.ends_edge₁]; simp)
      have hl2 : f.leaf₂ < x.n := localSubGraph_ends_lt hf.edge₂_mem (by rw [hf.ends_edge₂]; simp)
      simp only [UFan3.colorAt, liftUFan3, hc, hl1, hl2, ↓reduceDIte, Fin.ext_iff]
    rw [hcolAt f₁ h1] at hc₁; rw [hcolAt f₂ h2] at hc₂
    rw [hU.color_inj v.val f₁ hf₁ f₂ hf₂ c hc₁ hc₂]
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    exact liftUFan3_isUFan hn hm (hU.mem_ufan f hf)

/-- Lift `ExtendDepthPost` on `localSubGraph x hsub` to `ExtendPost` on `x.graph` (with step
constant `max (4 * K₁ + 12) (20 * K₂ + 2)`). -/
theorem lift_extendDepthPost_to_extendPost {x : ExtendToInput}
    {hsub : ∀ e ∈ x.sub, e < x.es.length} (hnd : x.sub.Nodup) (hn : 0 < x.n) (hm : 0 < x.es.length)
    {col₁ col₂ : List ℕ} {U : Finset (UFan3 ℕ ℕ)} {η steps K₁ K₂ : ℕ}
    (hU : IsSeparableUFans (localSubGraph x hsub) (x.graph.maxDeg + 1) (localCol x hsub col₁) U)
    (hη : 10 ≤ η)
    (hpost : ExtendDepthPost (localSubGraph x hsub) (x.graph.maxDeg + 1) (localCol x hsub col₁)
      U η ⟨localCol x hsub col₂, steps⟩ K₁ K₂) :
    ExtendPost x.graph (x.graph.maxDeg + 1) (colOfList x.es.length col₁)
      (U.image (liftUFan3 x hsub hn hm)) η
      ⟨colOfList x.es.length col₂, steps⟩ (max (4 * K₁ + 12) (20 * K₂ + 2)) := by
  have hext := extendDepthPost_to_extendPost hU hη hpost
  obtain ⟨⟨S, hSuncol, hSext, hScard⟩, hsteps⟩ := hext
  have hUcard : (U.image (liftUFan3 x hsub hn hm)).card = U.card :=
    (liftUFan3_isSeparableUFans hnd hn hm hU).2
  have hEcard : x.graph.edges.card = (localSubGraph x hsub).edges.card := by
    rw [localSubGraph_edges_card]
    exact subEdgeGraph_edges_card (hloop := x.hloop) hnd hsub
  let liftE : ℕ → Fin x.es.length := fun i =>
    if h : i < x.sub.length then ⟨x.sub[i]'h, hsub _ (List.getElem_mem h)⟩ else ⟨0, hm⟩
  have hS_lt : ∀ i ∈ S, i < x.sub.length := fun i hi =>
    Finset.mem_range.mp (EdgeGraph.mem_uncolored.mp (hSuncol hi)).1
  have hinjS : Set.InjOn liftE S := by
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 := hS_lt i₁ hi₁; have h2 := hS_lt i₂ hi₂
    simp only [liftE, h1, h2, ↓reduceDIte] at heq
    exact (List.Nodup.getElem_inj_iff hnd).mp (congrArg Fin.val heq)
  set S' := S.image liftE
  have hS'card : S'.card = S.card := Finset.card_image_of_injOn hinjS
  refine ⟨⟨S', ?_, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp he
    have hlt := hS_lt i hiS
    simp only [liftE, hlt, ↓reduceDIte]
    have hi_uncol := EdgeGraph.mem_uncolored.mp (hSuncol hiS)
    rw [EdgeGraph.mem_uncolored]
    refine ⟨(mem_subFinset_iff x.es x.sub _).mpr (List.getElem_mem hlt), ?_⟩
    have h2 := hi_uncol.2; simp only [localCol, hlt, ↓reduceDIte] at h2; exact h2
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨fun e he c hc => ?_, fun e₁ he₁ e₂ he₂ hne hsh c hc₁ hc₂ => ?_⟩
      · have hmem : e.val ∈ x.sub := (mem_subFinset_iff x.es x.sub e).mp he
        obtain ⟨i, hi, hisub⟩ := List.getElem_of_mem hmem
        have hc' : localCol x hsub col₂ i = some c := by
          simp only [localCol, hi, ↓reduceDIte]
          have : (⟨x.sub[i]'hi, hsub _ (List.getElem_mem hi)⟩ : Fin x.es.length) = e := Fin.ext hisub
          rwa [this]
        exact hSext.1.1 i (Finset.mem_range.mpr hi) c hc'
      · have hm1 : e₁.val ∈ x.sub := (mem_subFinset_iff x.es x.sub e₁).mp he₁
        have hm2 : e₂.val ∈ x.sub := (mem_subFinset_iff x.es x.sub e₂).mp he₂
        obtain ⟨i₁, hi₁, hs1⟩ := List.getElem_of_mem hm1
        obtain ⟨i₂, hi₂, hs2⟩ := List.getElem_of_mem hm2
        have hine : i₁ ≠ i₂ := fun h => hne (Fin.ext (hs1.symm.trans (h ▸ hs2)))
        obtain ⟨v, hv₁, hv₂⟩ := hsh
        have hsh' : ∃ w ∈ (localSubGraph x hsub).ends i₁, w ∈ (localSubGraph x hsub).ends i₂ := by
          refine ⟨v.val, ?_, ?_⟩
          · rw [localSubGraph_ends hi₁, Sym2.mem_iff]
            simp only [ExtendToInput.graph, subEdgeGraph_ends, List.get_eq_getElem, Sym2.mem_iff] at hv₁
            simp only [hs1]; rcases hv₁ with h | h <;> [exact Or.inl (congrArg Fin.val h); exact Or.inr (congrArg Fin.val h)]
          · rw [localSubGraph_ends hi₂, Sym2.mem_iff]
            simp only [ExtendToInput.graph, subEdgeGraph_ends, List.get_eq_getElem, Sym2.mem_iff] at hv₂
            simp only [hs2]; rcases hv₂ with h | h <;> [exact Or.inl (congrArg Fin.val h); exact Or.inr (congrArg Fin.val h)]
        have hc1' : localCol x hsub col₂ i₁ = some c := by
          simp only [localCol, hi₁, ↓reduceDIte]
          have : (⟨x.sub[i₁]'hi₁, hsub _ (List.getElem_mem hi₁)⟩ : Fin x.es.length) = e₁ := Fin.ext hs1
          rwa [this]
        have hc2' : localCol x hsub col₂ i₂ = some c := by
          simp only [localCol, hi₂, ↓reduceDIte]
          have : (⟨x.sub[i₂]'hi₂, hsub _ (List.getElem_mem hi₂)⟩ : Fin x.es.length) = e₂ := Fin.ext hs2
          rwa [this]
        exact hSext.1.2 i₁ (Finset.mem_range.mpr hi₁) i₂ (Finset.mem_range.mpr hi₂) hine hsh' c hc1' hc2'
    · intro e he
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp he
      have hlt := hS_lt i hiS
      simp only [liftE, hlt, ↓reduceDIte]
      have hne := hSext.2.1 i hiS
      simp only [localCol, hlt, ↓reduceDIte] at hne
      exact hne
    · intro e he hne
      have hmem : e.val ∈ x.sub := (mem_subFinset_iff x.es x.sub e).mp he
      obtain ⟨i, hi, hisub⟩ := List.getElem_of_mem hmem
      have hfeq : (⟨x.sub[i]'hi, hsub _ (List.getElem_mem hi)⟩ : Fin x.es.length) = e := Fin.ext hisub
      have hne' : localCol x hsub col₁ i ≠ none := by
        simp only [localCol, hi, ↓reduceDIte, hfeq]; exact hne
      have h2 := hSext.2.2 i (Finset.mem_range.mpr hi) hne'
      simp only [localCol, hi, ↓reduceDIte, hfeq] at h2
      exact h2
  · rw [hUcard, hS'card]; exact hScard
  · rw [hEcard]; exact hsteps

end VizingDet.Prog
