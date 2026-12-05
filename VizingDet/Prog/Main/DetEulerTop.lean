module

public import VizingDet.Prog.Main.DetEulerColorProg

/-!
# Root-level `OMeets` specialization of `detEulerColorProg` (Theorem 1.1)

Specializes `detEulerColorProg_omeets` to the full graph (`sub = List.range m`,
`col = List.replicate m 0`, `ctr = 2 * m + 1`), producing `detEulerTopOSpec`,
`detEulerTopConst`, `detEulerTopCost`, and `detEulerColorProg_top_omeets` using
`detEulerNodeBudgetNat_root_le` (`VizingDet/Main/Theorem11Rel.lean`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.DS9 VizingDet

namespace VizingDet.Prog

/-- Top-level separation-logic `OSpec` for `detEulerColorProg` on the full graph
(`sub = List.range m`, `col = 0`, `ctr = 2 * m + 1`) under `detDictCleanInv`. -/
def detEulerTopOSpec (cfg : Cor44ProgCfg) (K : ℕ) (colorBound keyBound : Option ℕ) (w : ℕ) :
    OSpec DS9.DictState EulerTopInput where
  pre x args ds :=
    let m := x.es.length
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let L := eulerPoolSize (detEulerPoolB cfg) (detEulerPoolC0 cfg) m (eulerExactDepth Δ)
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (headP : ℕ) (degP_ptr : ℕ) (vScrP : ℕ) (poolP : ℕ)
      (dictH : ℕ),
      ⌜args = [2 * m + 1, eP, x.n, m, sP, m, cP, headP, degP_ptr, vScrP, poolP, dictH] ∧
        detDictCleanInv dictH K colorBound keyBound ds ∧
        ColorBoundGe colorBound (Δ + 1) ∧
        KeyBoundGe keyBound (4 * x.n) ∧
        16 * m + cfg.dictCapConst ≤ K ∧
        G.IsSimple ∧
        detEulerWordBound cfg x.n m < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP (List.replicate m 0) *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate L 0)
  post x args _ r ds' :=
    let m := x.es.length
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let L := eulerPoolSize (detEulerPoolB cfg) (detEulerPoolC0 cfg) m (eulerExactDepth Δ)
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (headP : ℕ) (degP_ptr : ℕ) (vScrP : ℕ) (poolP : ℕ)
      (dictH : ℕ) (col' : List ℕ),
      ⌜args = [2 * m + 1, eP, x.n, m, sP, m, cP, headP, degP_ptr, vScrP, poolP, dictH] ∧
        r = Δ + 1 ∧
        detDictCleanInv dictH K colorBound keyBound ds' ∧
        col'.length = m ∧
        G.IsFullColoring (Δ + 1) (colOfList m col')⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP col' *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate L 0)

/-- Root-level step constant `(30 * detEulerDetCnode + 5 * cfg.C_cor)` matching
`detEulerNodeBudgetNat_root_le`. -/
def detEulerTopConst (cfg : Cor44ProgCfg) : ℕ :=
  30 * detEulerDetCnode + 5 * cfg.C_cor

/-- Root-level step bound of `detEulerColorProg` on `x : EulerTopInput`, matching the shape
of `DeterministicEdgeColoringStatement` (with exponent `cfg.E_exp + 1`). -/
def detEulerTopCost (cfg : Cor44ProgCfg) (x : EulerTopInput) : ℕ :=
  let G := EdgeGraph.ofEdgeList x.es x.hloop
  detEulerTopConst cfg *
    (x.es.length * 2 ^ ((cfg.E_exp + 1) * Nat.sqrt (Nat.log 2 G.maxDeg)) * Nat.log 2 x.n + 1)

private theorem subEdgeGraph_range_eq {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es) :
    subEdgeGraph es hloop (List.range es.length) = EdgeGraph.ofEdgeList es hloop := by
  have hedges : subFinset es (List.range es.length) = Finset.univ := by
    ext e
    simp [mem_subFinset_iff, e.isLt]
  unfold subEdgeGraph EdgeGraph.restrict EdgeGraph.ofEdgeList
  congr 1

/-- **Root-level deterministic `OMeets` theorem for `detEulerColorProg`**:
on any simple graph `G` with `m` edges and maximum degree `Δ`, `detEulerColorProg` computes a
full `(Δ + 1)`-edge coloring in at most
`detEulerTopConst cfg * (m * 2 ^ ((cfg.E_exp + 1) * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n + 1)`
oracle steps. -/
theorem detEulerColorProg_top_omeets {cfg : Cor44ProgCfg} {K : ℕ}
    {colorBound keyBound : Option ℕ} {O : Oracle DS9.DictState} {w : ℕ} {p : Program}
    {self : ℕ}
    (hOself : O.call self = none)
    (heuler : OMeets O w p self
      ((detEulerColorOSpec cfg K colorBound keyBound w).withCost fun x _ =>
        detEulerColorCost cfg x)) :
    OMeets O w p self
      ((detEulerTopOSpec cfg K colorBound keyBound w).withCost fun x _ =>
        detEulerTopCost cfg x) := by
  simp only [OMeets, hOself] at heuler ⊢
  obtain ⟨body, hproc, htri⟩ := heuler
  refine ⟨body, hproc, fun x args ds₀ => ?_⟩
  set m := x.es.length
  set G := EdgeGraph.ofEdgeList x.es x.hloop
  set Δ := G.maxDeg
  let xE : EulerColorInput := ⟨x.n, x.es, x.hloop, List.range m, List.replicate m 0, Δ⟩
  have hG_eq : xE.graph = G := subEdgeGraph_range_eq x.es x.hloop
  have hΔm : Δ ≤ m := simple_maxDeg_le_card
  have hctr_le : 2 ^ eulerExactDepth Δ ≤ 2 * m + 1 :=
    le_trans (two_pow_eulerExactDepth_le_two_mul_add_one Δ) (by omega)
  refine (OTri.pure_pre (φ := ∃ eP sP cP headP degP_ptr vScrP poolP dictH,
      args = [2 * m + 1, eP, x.n, m, sP, m, cP, headP, degP_ptr, vScrP, poolP, dictH])
    (P := fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ *
      ((detEulerTopOSpec cfg K colorBound keyBound w).withCost fun x _ =>
        detEulerTopCost cfg x).pre x args ds₀)
    (fun ⟨eP0, sP0, cP0, headP0, degP0, vScrP0, poolP0, dictH0, hargs_top⟩ => ?_)).mono_pre
    fun ρ ds => by
      dsimp only [OSpec.withCost, detEulerTopOSpec]
      simp only [Assn.iSup_mul, Assn.mul_iSup]
      refine iSup_le fun eP => iSup_le fun sP => iSup_le fun cP => iSup_le fun headP =>
        iSup_le fun degP_ptr => iSup_le fun vScrP => iSup_le fun poolP => iSup_le fun dictH => ?_
      refine Assn.pure_mul_le.mpr fun hρds => ?_
      refine le_trans ?_ (Assn.le_iSup_of eP (Assn.le_iSup_of sP (Assn.le_iSup_of cP
        (Assn.le_iSup_of headP (Assn.le_iSup_of degP_ptr (Assn.le_iSup_of vScrP
          (Assn.le_iSup_of poolP (Assn.le_iSup_of dictH le_rfl))))))))
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun hpre => ?_
      refine Assn.le_pure_mul ⟨eP, sP, cP, headP, degP_ptr, vScrP, poolP, dictH, hpre.1⟩ ?_
      refine Assn.le_pure_mul hρds ?_
      exact Assn.le_pure_mul hpre le_rfl
  refine (htri xE args ds₀).conseq (fun ρ ds => ?_) (fun o _ ds' => ?_)
  · dsimp only [OSpec.withCost, detEulerTopOSpec, detEulerColorOSpec]
    simp only [Assn.iSup_mul, Assn.mul_iSup]
    refine iSup_le fun eP => iSup_le fun sP => iSup_le fun cP => iSup_le fun headP =>
      iSup_le fun degP_ptr => iSup_le fun vScrP => iSup_le fun poolP => iSup_le fun dictH => ?_
    refine le_trans ?_ (Assn.le_iSup_of (2 * m + 1) (Assn.le_iSup_of eP (Assn.le_iSup_of sP
      (Assn.le_iSup_of cP (Assn.le_iSup_of headP (Assn.le_iSup_of degP_ptr
        (Assn.le_iSup_of vScrP (Assn.le_iSup_of poolP (Assn.le_iSup_of dictH le_rfl)))))))))
    refine Assn.pure_mul_le.mpr fun hρds => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hDs, hColB, hKeyB, hCap, hsimp, hwb⟩ => ?_
    have hmn2 : 1 ≤ m → 2 ≤ x.n := fun hm => by
      by_contra hlt
      have h0 := G.card_edges_eq_zero_of_card_le_one
        (by simpa [Fintype.card_fin] using (by omega : x.n ≤ 1))
      have hm_eq : G.edges.card = m := by simp [G, EdgeGraph.ofEdgeList, m]
      omega
    have hΔn : 3 ≤ Δ → 4 ≤ x.n := fun h3 => by
      have h := G.maxDeg_add_one_le_card hsimp (by omega)
      rw [Fintype.card_fin] at h
      omega
    have hcost_le : detEulerColorCost cfg xE ≤ detEulerTopCost cfg x := by
      dsimp only [detEulerColorCost, detEulerTopCost, detEulerTopConst, xE]
      rw [List.length_range]
      exact detEulerNodeBudgetNat_root_le hΔm hmn2 hΔn
    have hpureE : args = [2 * m + 1, eP, xE.n, xE.es.length, sP, xE.sub.length, cP, headP,
        degP_ptr, vScrP, poolP, dictH] ∧
        detDictCleanInv dictH K colorBound keyBound ds₀ ∧
        ColorBoundGe colorBound (xE.graph.maxDeg + 1) ∧
        KeyBoundGe keyBound (4 * xE.n) ∧
        16 * xE.sub.length + cfg.dictCapConst ≤ K ∧
        xE.sub.Nodup ∧
        (∀ e ∈ xE.sub, e < xE.es.length) ∧
        xE.col.length = xE.es.length ∧
        xE.graph.IsSimple ∧
        xE.graph.maxDeg ≤ xE.B ∧
        2 ^ eulerExactDepth xE.B ≤ 2 * m + 1 ∧
        detEulerWordBound cfg xE.n xE.es.length < 2 ^ w := by
      refine ⟨by simpa [xE, m] using hargs, hDs, hG_eq ▸ hColB, hKeyB, by simpa [xE, m] using hCap,
        List.nodup_range, fun e he => List.mem_range.mp he, List.length_replicate,
        hG_eq ▸ hsimp, by rw [hG_eq], hctr_le, hwb⟩
    have hcred_le : ($ (detEulerTopCost cfg x : ℤ) : Assn) ≤
        $ (detEulerColorCost cfg xE : ℤ) * Assn.gc := by
      rw [show (detEulerTopCost cfg x : ℤ) =
          (detEulerColorCost cfg xE : ℤ) +
            ((detEulerTopCost cfg x - detEulerColorCost cfg xE : ℕ) : ℤ) by omega,
        Assn.credits_add]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (Nat.cast_nonneg _))
    have hL_eq : detEulerPoolLen cfg xE =
        eulerPoolSize (detEulerPoolB cfg) (detEulerPoolC0 cfg) m (eulerExactDepth Δ) := by
      simp [detEulerPoolLen, xE]
    rw [← hL_eq]
    calc Assn.list eP (edgeCells (toNatEdges x.es)) *
          (Assn.list sP (List.range m) *
            (Assn.list cP (List.replicate m 0) *
              (Assn.list headP (List.replicate (x.n + 1) 0) *
                (Assn.list degP_ptr (List.replicate x.n 0) *
                  (Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
                    (Assn.list poolP (List.replicate (detEulerPoolLen cfg xE) 0) *
                      $ (detEulerTopCost cfg x : ℤ)))))))
        ≤ Assn.list eP (edgeCells (toNatEdges x.es)) *
          (Assn.list sP (List.range m) *
            (Assn.list cP (List.replicate m 0) *
              (Assn.list headP (List.replicate (x.n + 1) 0) *
                (Assn.list degP_ptr (List.replicate x.n 0) *
                  (Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
                    (Assn.list poolP (List.replicate (detEulerPoolLen cfg xE) 0) *
                      ($ (detEulerColorCost cfg xE : ℤ) * Assn.gc))))))) := by
          repeat refine Assn.mul_le_mul_of_le le_rfl ?_
          exact hcred_le
      _ = (Assn.list eP (edgeCells (toNatEdges x.es)) *
            Assn.list sP (List.range m) *
            Assn.list cP (List.replicate m 0) *
            Assn.list headP (List.replicate (x.n + 1) 0) *
            Assn.list degP_ptr (List.replicate x.n 0) *
            Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
            Assn.list poolP (List.replicate (detEulerPoolLen cfg xE) 0) *
            $ (detEulerColorCost cfg xE : ℤ)) * Assn.gc := by ac_rfl
      _ ≤ (⌜ρ = argRegs args ∧ ds = ds₀⌝ *
            (⌜_⌝ * Assn.list eP (edgeCells (toNatEdges xE.es)) *
              Assn.list sP xE.sub * Assn.list cP xE.col *
              Assn.list headP (List.replicate (xE.n + 1) 0) *
              Assn.list degP_ptr (List.replicate xE.n 0) *
              Assn.list vScrP (List.replicate (cfg.vertScratchSize xE.n) 0) *
              Assn.list poolP (List.replicate (detEulerPoolLen cfg xE) 0) *
              $ (detEulerColorCost cfg xE : ℤ))) * Assn.gc := by
          refine Assn.mul_le_mul_of_le ?_ le_rfl
          refine Assn.le_pure_mul hρds ?_
          have h1 := Assn.le_pure_mul hpureE (le_rfl :
            (Assn.list eP (edgeCells (toNatEdges xE.es)) *
              Assn.list sP xE.sub * Assn.list cP xE.col *
              Assn.list headP (List.replicate (xE.n + 1) 0) *
              Assn.list degP_ptr (List.replicate xE.n 0) *
              Assn.list vScrP (List.replicate (cfg.vertScratchSize xE.n) 0) *
              Assn.list poolP (List.replicate (detEulerPoolLen cfg xE) 0) *
              $ (detEulerColorCost cfg xE : ℤ)) ≤ _)
          simpa only [mul_assoc] using h1
      _ = _ := by ac_rfl
  · dsimp only [OSpec.withCost, detEulerTopOSpec, detEulerColorOSpec]
    refine iSup_le fun ctr => iSup_le fun eP => iSup_le fun sP => iSup_le fun cP =>
      iSup_le fun headP => iSup_le fun degP_ptr => iSup_le fun vScrP => iSup_le fun poolP =>
      iSup_le fun dictH => iSup_le fun col' => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨hargs, hr, hDs', hag, hfull⟩ => ?_
    have hctr_eq : ctr = 2 * m + 1 := by
      have heq := hargs.symm.trans hargs_top
      simp only [List.cons.injEq] at heq
      exact heq.1
    subst hctr_eq
    have hL_eq : detEulerPoolLen cfg xE =
        eulerPoolSize (detEulerPoolB cfg) (detEulerPoolC0 cfg) m (eulerExactDepth Δ) := by
      simp [detEulerPoolLen, xE]
    have hcol'_len : col'.length = m := by
      have := hag.1.symm
      simpa [xE, List.length_replicate] using this
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of eP (Assn.le_iSup_of sP (Assn.le_iSup_of cP (Assn.le_iSup_of headP
        (Assn.le_iSup_of degP_ptr (Assn.le_iSup_of vScrP (Assn.le_iSup_of poolP
          (Assn.le_iSup_of dictH (Assn.le_iSup_of col' le_rfl))))))))) le_rfl)
    have hpure_post : args = [2 * m + 1, eP, x.n, m, sP, m, cP, headP, degP_ptr, vScrP,
          poolP, dictH] ∧
        o.value = Δ + 1 ∧
        detDictCleanInv dictH K colorBound keyBound ds' ∧
        col'.length = m ∧
        G.IsFullColoring (Δ + 1) (colOfList m col') :=
      ⟨by simpa [xE, m] using hargs, by simpa [hG_eq] using hr, hDs', hcol'_len,
       by simpa [hG_eq, m] using hfull⟩
    rw [hL_eq]
    dsimp only [xE]
    have hreassoc :
        Assn.list eP (edgeCells (toNatEdges x.es)) *
          (Assn.list sP (List.range m) *
            (Assn.list cP col' *
              (Assn.list headP (List.replicate (x.n + 1) 0) *
                (Assn.list degP_ptr (List.replicate x.n 0) *
                  (Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
                    (Assn.list poolP (List.replicate
                      (eulerPoolSize (detEulerPoolB cfg) (detEulerPoolC0 cfg) m
                        (eulerExactDepth Δ)) 0))))))) =
        Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP (List.range m) *
          Assn.list cP col' * Assn.list headP (List.replicate (x.n + 1) 0) *
          Assn.list degP_ptr (List.replicate x.n 0) *
          Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
          Assn.list poolP (List.replicate
            (eulerPoolSize (detEulerPoolB cfg) (detEulerPoolC0 cfg) m
              (eulerExactDepth Δ)) 0) := by ac_rfl
    rw [hreassoc]
    have h1 := Assn.le_pure_mul hpure_post (le_rfl :
      (Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP (List.range m) *
        Assn.list cP col' * Assn.list headP (List.replicate (x.n + 1) 0) *
        Assn.list degP_ptr (List.replicate x.n 0) *
        Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
        Assn.list poolP (List.replicate
          (eulerPoolSize (detEulerPoolB cfg) (detEulerPoolC0 cfg) m
            (eulerExactDepth Δ)) 0)) ≤ _)
    have h2 : ⌜args = [2 * m + 1, eP, x.n, m, sP, m, cP, headP, degP_ptr, vScrP, poolP, dictH] ∧
          o.value = Δ + 1 ∧ detDictCleanInv dictH K colorBound keyBound ds' ∧
          col'.length = m ∧ G.IsFullColoring (Δ + 1) (colOfList m col')⌝ *
        (Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP (List.range m) *
          Assn.list cP col' * Assn.list headP (List.replicate (x.n + 1) 0) *
          Assn.list degP_ptr (List.replicate x.n 0) *
          Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
          Assn.list poolP (List.replicate
            (eulerPoolSize (detEulerPoolB cfg) (detEulerPoolC0 cfg) m
              (eulerExactDepth Δ)) 0)) =
        ⌜args = [2 * m + 1, eP, x.n, m, sP, m, cP, headP, degP_ptr, vScrP, poolP, dictH] ∧
          o.value = Δ + 1 ∧ detDictCleanInv dictH K colorBound keyBound ds' ∧
          col'.length = m ∧ G.IsFullColoring (Δ + 1) (colOfList m col')⌝ *
        Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP (List.range m) *
        Assn.list cP col' * Assn.list headP (List.replicate (x.n + 1) 0) *
        Assn.list degP_ptr (List.replicate x.n 0) *
        Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
        Assn.list poolP (List.replicate
          (eulerPoolSize (detEulerPoolB cfg) (detEulerPoolC0 cfg) m
            (eulerExactDepth Δ)) 0) := by
      simp only [mul_assoc]
    exact le_trans h1 (h2 ▸ Assn.le_mul_gc _)

end VizingDet.Prog
