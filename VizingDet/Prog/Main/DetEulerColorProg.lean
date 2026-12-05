module

public import Vizing.Sec10Prog.Module
public import Vizing.Sec10Prog.MainSetup
public import VizingDet.Prog.Main.Cor44Spec
public import WordRAM.Derec.Guard
public import WordRAM.Sep.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Guarded recursive deterministic WordRAM `Euler-Color` (Theorem 1.1, Section 4.1)

Formalizes the deterministic Euler-partition recursion of Section 4.1 (`mainalg.tex:80-88`) as a
guarded recursive WordRAM procedure `detEulerColorProg` parameterized by an oracle
`O : Oracle DS9.DictState` under the bounded shared-dictionary invariant
`detDictCleanInv dictH K colorBound keyBound` and a deterministic Corollary 4.4 callee `cor44P`
satisfying `Cor44ProgMeets`:

* **`detEulerColorProg`**: `WordRAM.guarded 0 rest` (`if ctr { rest } else { while 1 { skip } }`),
  halving the guard counter `ctr` (`ctr >>> 1`) on both recursive calls. Reuses the four
  deterministic glue procedures of `Vizing.sec10BaseMod` (`subMaxDeg`, `baseCaseColor`,
  `eulerPrepPart`, `eulerPostComb`), and calls `cor44P` whenever `0 < uncol` to extend the
  combined partial coloring to a **full** `(Δ(H) + 1)`-edge coloring.
* **`detEulerColorProg_isGuarded`**, **`detEulerColorProg_calls_mem`**, and
  **`detEulerColor_isGuarded`**: static guardedness certificates ready for `WordRAM.Derec`.
* **`detEulerColorProg_omeets`**: deterministic `OMeets` proof via `omeets_of_below` on the
  degree upper bound `B`, using the pure-`ℕ` recursive node budget
  `VizingDet.detEulerNodeBudgetNat`, the counter-halving lemmas
  `pos_of_two_pow_eulerExactDepth_le` / `two_pow_eulerExactDepth_half_le`, and the drop-bound
  bridge `cor44_pre_of_drop_bound` from `VizingDet/Main/Theorem11Rel.lean`.
* **`detEulerColorMod`** (`detEulerColorMod_noRand`): one-procedure deterministic module.
  (The root-level specialization `detEulerTopOSpec` / `detEulerColorProg_top_omeets` lives in
  `VizingDet/Prog/Main/DetEulerTop.lean`.)

Departure from the paper: As in `VizingDet/Main/Theorem11.lean`, each Euler split achieves
`Δ(Hᵢ) ≤ ⌊Δ(H)/2⌋ + 1` rather than `⌈Δ(H)/2⌉`, so the recursion stops at `Δ(H) ≤ 2` and uncolors
the `s ≤ 3` smallest classes (leaving `Δ(H) · λ ≤ 3 m(H)` uncolored edges for Corollary 4.4).
See `corrections/paper.md`, "The Euler partition, the degree bound".
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.DS9 VizingDet

namespace VizingDet.Prog

/-! ### Pool, word-size, and per-node cost constants -/

/-- Pool linear slope `B ≥ max 25 cfg.scratchSlope`. -/
def detEulerPoolB (cfg : Cor44ProgCfg) : ℕ := max 25 cfg.scratchSlope

/-- Pool constant term `C₀ ≥ max 20 cfg.scratchConst`. -/
def detEulerPoolC0 (cfg : Cor44ProgCfg) : ℕ := max 20 cfg.scratchConst

/-- Uniform global word-size bound covering Corollary 4.4 and all deterministic Section-10 glue
helpers across every recursive level (`m' ≤ m`). -/
def detEulerWordBound (cfg : Cor44ProgCfg) (n m : ℕ) : ℕ :=
  max (cfg.wordBound n m) (6 * m + 20)

/-- Per-node deterministic glue step constant `C_node = 8000` for `detEulerNodeBudgetNat`. -/
def detEulerDetCnode : ℕ := 8000

theorem detEulerPoolB_ge_25 (cfg : Cor44ProgCfg) : 25 ≤ detEulerPoolB cfg := le_max_left _ _
theorem detEulerPoolB_ge_slope (cfg : Cor44ProgCfg) : cfg.scratchSlope ≤ detEulerPoolB cfg :=
  le_max_right _ _
theorem detEulerPoolC0_ge_20 (cfg : Cor44ProgCfg) : 20 ≤ detEulerPoolC0 cfg := le_max_left _ _
theorem detEulerPoolC0_ge_const (cfg : Cor44ProgCfg) : cfg.scratchConst ≤ detEulerPoolC0 cfg :=
  le_max_right _ _

theorem detEulerPoolSize_ge_part (cfg : Cor44ProgCfg) (m' depth : ℕ) :
    m' + eulerScratchSize m' ≤
      eulerPoolSize (detEulerPoolB cfg) (detEulerPoolC0 cfg) m' depth := by
  have hB := detEulerPoolB_ge_25 cfg
  have hC := detEulerPoolC0_ge_20 cfg
  unfold eulerScratchSize eulerPoolSize
  nlinarith

theorem detEulerPoolSize_ge_comb (cfg : Cor44ProgCfg) {m' K depth : ℕ} (hK : K ≤ 2 * m' + 3) :
    m' + 2 * (K + 1) ≤
      eulerPoolSize (detEulerPoolB cfg) (detEulerPoolC0 cfg) m' depth := by
  have hB := detEulerPoolB_ge_25 cfg
  have hC := detEulerPoolC0_ge_20 cfg
  unfold eulerPoolSize
  nlinarith

theorem detEulerPoolSize_ge_cor44 (cfg : Cor44ProgCfg) (m' depth : ℕ) :
    cfg.edgeScratchSize m' ≤
      eulerPoolSize (detEulerPoolB cfg) (detEulerPoolC0 cfg) m' depth := by
  have hB := detEulerPoolB_ge_slope cfg
  have hC := detEulerPoolC0_ge_const cfg
  unfold Cor44ProgCfg.edgeScratchSize eulerPoolSize
  nlinarith

/-- Pool size required at recursive input `x : EulerColorInput` under Corollary 4.4 config `cfg`. -/
def detEulerPoolLen (cfg : Cor44ProgCfg) (x : EulerColorInput) : ℕ :=
  eulerPoolSize (detEulerPoolB cfg) (detEulerPoolC0 cfg) x.sub.length (eulerExactDepth x.B)

/-! ### Guarded recursive WordRAM procedure `detEulerColorProg` -/

/-- Guarded recursive deterministic WordRAM implementation of the Euler-partition recursion of
Theorem 1.1 (Section 4.1). Register `0` (`ctr`) is the halving guard counter; registers `1..11`
hold `(edges, n, m, sub, m', col, head, deg, vScr, pool, dictH)`. Returns `H.maxDeg + 1`. -/
wram_def detEulerColorProg (degP baseP prepP postP cor44P self : ℕ)
    (ctr, edges, n, m, sub, m', col, head, deg, vScr, pool, dictH) {
  if ctr {
    dH := degP(edges, sub, m', deg)
    if dH < 3 {
      r := baseP(edges, sub, m', col, deg)
      return dH + 1
    } else {
      m1 := prepP(edges, sub, m', n, head, deg, pool)
      m2 := m' - m1
      sub2 := pool + m1
      pool2 := pool + m'
      k1 := self(ctr >>> 1, edges, n, m, pool, m1, col, head, deg, vScr, pool2, dictH)
      k2 := self(ctr >>> 1, edges, n, m, sub2, m2, col, head, deg, vScr, pool2, dictH)
      uncol := postP(sub, m', sub2, m2, k1, k2, dH + 1, col, pool)
      if 0 < uncol {
        r2 := cor44P(edges, n, m, sub, m', dH, col, vScr, pool, dictH)
      } else {
        skip
      }
      return dH + 1
    }
  } else {
    while 1 {
      skip
    }
  }
}

/-- `detEulerColorProg` is a guarded recursive procedure on counter register `0`, provided none of
its non-recursive callees alias `self`. -/
theorem detEulerColorProg_isGuarded {degP baseP prepP postP cor44P self : ℕ}
    (h1 : degP ≠ self) (h2 : baseP ≠ self) (h3 : prepP ≠ self)
    (h4 : postP ≠ self) (h5 : cor44P ≠ self) :
    ∃ rest, detEulerColorProg degP baseP prepP postP cor44P self = WordRAM.guarded 0 rest ∧
      ¬ rest.Writes 0 ∧ rest.HalvesAt self 0 := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [Stmt.Writes]
  · simp [Stmt.HalvesAt, h1, h2, h3, h4, h5]

/-- Every procedure called directly inside `detEulerColorProg` is one of its five callees or
`self`. -/
theorem detEulerColorProg_calls_mem (degP baseP prepP postP cor44P self g : ℕ)
    (h : (detEulerColorProg degP baseP prepP postP cor44P self).Calls g) :
    g = degP ∨ g = baseP ∨ g = prepP ∨ g = postP ∨ g = cor44P ∨ g = self := by
  simp only [detEulerColorProg, Stmt.Calls, false_or, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

/-- One-procedure guarded recursive module for deterministic `Euler-Color`, parameterized by the
procedure name `cor44Name` of its Corollary 4.4 callee. -/
def detEulerColorMod (cor44Name : String) : Module String := ⟨[
  ("detEulerColor", fun idx =>
    detEulerColorProg (idx "subMaxDeg") (idx "baseCaseColor") (idx "eulerPrepPart")
      (idx "eulerPostComb") (idx cor44Name) (idx "detEulerColor"))
]⟩

/-- `detEulerColorMod` contains no `rand` statements. -/
theorem detEulerColorMod_noRand (cor44Name : String) : (detEulerColorMod cor44Name).NoRand := by
  wram_no_rand

/-- Any program placing `detEulerColorProg` at `self` with all five callees at indices `> self`
and all other procedures strictly non-recursive satisfies `Program.IsGuarded`. -/
theorem detEulerColor_isGuarded {p : Program} {degP baseP prepP postP cor44P self : ℕ}
    (hself : p.procs[self]? = some (detEulerColorProg degP baseP prepP postP cor44P self))
    (hdeg : self < degP) (hbase : self < baseP) (hprep : self < prepP)
    (hpost : self < postP) (hcor44 : self < cor44P)
    (hother : ∀ f s, f ≠ self → p.procs[f]? = some s → ∀ g, s.Calls g → f < g) :
    p.IsGuarded := by
  obtain ⟨rest, hbody, hnw, hhalves⟩ :=
    detEulerColorProg_isGuarded (degP := degP) (baseP := baseP) (prepP := prepP)
      (postP := postP) (cor44P := cor44P) (self := self)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  refine program_isGuarded_of_single_guarded (hbody ▸ hself) hnw hhalves (fun g hg => ?_) hother
  rw [← hbody] at hg
  rcases detEulerColorProg_calls_mem degP baseP prepP postP cor44P self g hg with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl hdeg
  · exact Or.inl hbase
  · exact Or.inl hprep
  · exact Or.inl hpost
  · exact Or.inl hcor44
  · exact Or.inr rfl

/-! ### Separation-logic specification and `OMeets` proof -/

/-- Separation-logic `OSpec` for deterministic `detEulerColorProg` under the bounded
shared-dictionary invariant `detDictCleanInv dictH K colorBound keyBound`. -/
def detEulerColorOSpec (cfg : Cor44ProgCfg) (K : ℕ) (colorBound keyBound : Option ℕ) (w : ℕ) :
    OSpec DS9.DictState EulerColorInput where
  pre := fun x args ds =>
    let H := x.graph
    ⨆ (ctr : ℕ) (eP : ℕ) (sP : ℕ) (cP : ℕ) (headP : ℕ) (degP_ptr : ℕ) (vScrP : ℕ)
      (poolP : ℕ) (dictH : ℕ),
      ⌜args = [ctr, eP, x.n, x.es.length, sP, x.sub.length, cP, headP, degP_ptr, vScrP,
          poolP, dictH] ∧
        detDictCleanInv dictH K colorBound keyBound ds ∧
        ColorBoundGe colorBound (H.maxDeg + 1) ∧
        KeyBoundGe keyBound (4 * x.n) ∧
        16 * x.sub.length + cfg.dictCapConst ≤ K ∧
        x.sub.Nodup ∧
        (∀ e ∈ x.sub, e < x.es.length) ∧
        x.col.length = x.es.length ∧
        H.IsSimple ∧
        H.maxDeg ≤ x.B ∧
        2 ^ eulerExactDepth x.B ≤ ctr ∧
        detEulerWordBound cfg x.n x.es.length < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate (detEulerPoolLen cfg x) 0)
  post := fun x args _ r ds' =>
    let H := x.graph
    ⨆ (ctr : ℕ) (eP : ℕ) (sP : ℕ) (cP : ℕ) (headP : ℕ) (degP_ptr : ℕ) (vScrP : ℕ)
      (poolP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [ctr, eP, x.n, x.es.length, sP, x.sub.length, cP, headP, degP_ptr, vScrP,
          poolP, dictH] ∧
        r = H.maxDeg + 1 ∧
        detDictCleanInv dictH K colorBound keyBound ds' ∧
        AgreeOutsideSub x.sub x.col col' ∧
        H.IsFullColoring (H.maxDeg + 1) (colOfList x.es.length col')⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP col' *
      Assn.list headP (List.replicate (x.n + 1) 0) *
      Assn.list degP_ptr (List.replicate x.n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list poolP (List.replicate (detEulerPoolLen cfg x) 0)

/-- Pure-`ℕ` step budget of `detEulerColorProg` on input `x : EulerColorInput`. -/
def detEulerColorCost (cfg : Cor44ProgCfg) (x : EulerColorInput) : ℕ :=
  detEulerNodeBudgetNat detEulerDetCnode cfg.C_cor cfg.E_exp x.sub.length x.B (Nat.log 2 x.n)

/-! ### Private arithmetic & graph helpers for the recursive step -/

private theorem sub_length_le_es_length' {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hloop : IsLoopless es) (hnd : sub.Nodup) (hsub : ∀ e ∈ sub, e < es.length) :
    sub.length ≤ es.length := by
  have hcard : (subFinset es sub).card ≤ (Finset.univ : Finset (Fin es.length)).card :=
    Finset.card_le_univ _
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hEq : (subFinset es sub).card = sub.length :=
    subEdgeGraph_edges_card (hloop := hloop) hnd hsub
  omega

private theorem maxDeg_le_sub_length' {x : EulerColorInput}
    (hnd : x.sub.Nodup) (hsub : ∀ e ∈ x.sub, e < x.es.length) :
    x.graph.maxDeg ≤ x.sub.length := by
  rw [← subEdgeGraph_edges_card (hloop := x.hloop) hnd hsub]
  unfold EdgeGraph.maxDeg
  exact Finset.sup_le fun v _ => Finset.card_le_card (Finset.filter_subset _ _)

private theorem local_det_cost_le {m' m2 K s : ℕ} (hm2 : m2 ≤ m') (hK : K ≤ 2 * m' + 3)
    (hs : s ≤ 3) :
    subMaxDegCost m' + eulerPrepPartCost m' + eulerPostCombCost m' m2 K s + 250 ≤
      detEulerDetCnode * (m' + 1) := by
  unfold subMaxDegCost eulerPrepPartCost eulerPostCombCost combineUncolorRelabelCost
    detEulerDetCnode
  nlinarith

private theorem base_det_cost_le (m' : ℕ) :
    subMaxDegCost m' + baseCaseColorCost m' + 100 ≤ detEulerDetCnode * (m' + 1) := by
  unfold subMaxDegCost baseCaseColorCost detEulerDetCnode
  omega

private theorem maxDeg_sub_le_of_subset {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {sub sub₁ : List ℕ} (hsub : ∀ e ∈ sub₁, e ∈ sub) :
    (subEdgeGraph es hloop sub₁).maxDeg ≤ (subEdgeGraph es hloop sub).maxDeg := by
  refine Finset.sup_le fun v _ => le_trans ?_ ((subEdgeGraph es hloop sub).deg_le_maxDeg v)
  refine Finset.card_le_card fun e he => ?_
  rw [EdgeGraph.mem_incident] at he ⊢
  refine ⟨?_, he.2⟩
  change e ∈ subFinset es sub
  rw [mem_subFinset_iff]
  exact hsub e.val ((mem_subFinset_iff es sub₁ e).mp he.1)

/-- Factored post-combine, optional Corollary 4.4, and return suffix of `detEulerColorProg`
(keeps each symbolic-execution proof small and fast). -/
private theorem detEulerColor_rec_tail {cfg : Cor44ProgCfg} {K : ℕ}
    {colorBound keyBound : Option ℕ} {O : Oracle DS9.DictState} {w : ℕ} {p : Program}
    {postP cor44P : ℕ}
    (hpost : OMeets O w p postP
      (((eulerPostCombSpec w).withCost fun x _ =>
        eulerPostCombCost x.1.length x.2.2.1.length (x.2.2.2.1 + x.2.2.2.2.1)
          (x.2.2.2.1 + x.2.2.2.2.1 - x.2.2.2.2.2.1)).toOSpec DS9.DictState))
    (hcor44 : OMeets O w p cor44P
      ((cor44ProgOSpec cfg K colorBound keyBound w).withCost fun x _ => cfg.stepBound x))
    {x : EulerColorInput} {ds₀ ds₂ : DS9.DictState} {cr : ℤ}
    {ctr eP sP cP headP degP_ptr vScrP poolP dictH dH m1 k1 k2 : ℕ}
    {sub₁ sub₂ col₁ col₂ : List ℕ} {names : List String}
    (hDs₂ : detDictCleanInv dictH K colorBound keyBound ds₂)
    (hColB : ColorBoundGe colorBound (x.graph.maxDeg + 1))
    (hKeyB : KeyBoundGe keyBound (4 * x.n))
    (hCap : 16 * x.sub.length + cfg.dictCapConst ≤ K)
    (hnd : x.sub.Nodup) (hnd₂ : sub₂.Nodup)
    (hsub : ∀ e ∈ x.sub, e < x.es.length) (hsub₂ : ∀ e ∈ sub₂, e < x.es.length)
    (hperm : (sub₁ ++ sub₂).Perm x.sub)
    (hdisj : Disjoint (subFinset x.es sub₁) (subFinset x.es sub₂))
    (hunion : subFinset x.es sub₁ ∪ subFinset x.es sub₂ = subFinset x.es x.sub)
    (hsub₁_sub : subFinset x.es sub₁ ⊆ x.graph.edges)
    (hsub₂_sub : subFinset x.es sub₂ ⊆ x.graph.edges)
    (hm₁_eq : sub₁.length = m1) (hm₂_eq : sub₂.length = x.sub.length - m1)
    (hlen12 : sub₁.length + sub₂.length = x.sub.length)
    (hsimp : x.graph.IsSimple) (hΔ3 : 3 ≤ x.graph.maxDeg) (hΔ_le_m' : x.graph.maxDeg ≤ x.sub.length)
    (hdH_eq : dH = x.graph.maxDeg)
    (hΔ₁_H : (subEdgeGraph x.es x.hloop sub₁).maxDeg ≤ x.graph.maxDeg / 2 + 1)
    (hΔ₂_H : (subEdgeGraph x.es x.hloop sub₂).maxDeg ≤ x.graph.maxDeg / 2 + 1)
    (hk1 : k1 = (subEdgeGraph x.es x.hloop sub₁).maxDeg + 1)
    (hk2 : k2 = (subEdgeGraph x.es x.hloop sub₂).maxDeg + 1)
    (hcol₁_len : col₁.length = x.es.length)
    (hag₁ : AgreeOutsideSub sub₁ x.col col₁)
    (hfull₁ : (subEdgeGraph x.es x.hloop sub₁).IsFullColoring
      ((subEdgeGraph x.es x.hloop sub₁).maxDeg + 1) (colOfList x.es.length col₁))
    (hag₂ : AgreeOutsideSub sub₂ col₁ col₂)
    (hfull₂ : (subEdgeGraph x.es x.hloop sub₂).IsFullColoring
      ((subEdgeGraph x.es x.hloop sub₂).maxDeg + 1) (colOfList x.es.length col₂))
    (hwb_cfg : cfg.wordBound x.n x.es.length < 2 ^ w)
    (hwb_6m : 6 * x.es.length + 20 < 2 ^ w)
    (hm'_le_m : x.sub.length ≤ x.es.length)
    (hL_ext : cfg.edgeScratchSize x.sub.length ≤ detEulerPoolLen cfg x)
    (hL_comb : ∀ K', K' ≤ 2 * x.sub.length + 3 → x.sub.length + 2 * (K' + 1) ≤ detEulerPoolLen cfg x)
    (hcr_le : (eulerPostCombCost x.sub.length sub₂.length (k1 + k2) (k1 + k2 - (x.graph.maxDeg + 1)) : ℤ) +
        (cfg.stepBound ⟨x.n, x.es, x.hloop, x.sub, (combineUncolorRelabelModel x.sub sub₂ k1 (k1 + k2)
          (k1 + k2 - (x.graph.maxDeg + 1)) col₂).1⟩ : ℤ) + 80 ≤ cr) :
    OSE O w p names
      [ctr, eP, x.n, x.es.length, sP, x.sub.length, cP, headP, degP_ptr, vScrP, poolP, dictH,
       dH, 0, m1, x.sub.length - m1, poolP + m1, poolP + x.sub.length, k1, k2, 0, 0]
      ds₂ cr
      [Assn.list eP (edgeCells (toNatEdges x.es)),
       Assn.list sP x.sub,
       Assn.list cP col₂,
       Assn.list headP (List.replicate (x.n + 1) 0),
       Assn.list degP_ptr (List.replicate x.n 0),
       Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0),
       Assn.list poolP sub₁,
       Assn.list (poolP + m1) sub₂,
       Assn.list (poolP + x.sub.length) (List.replicate (detEulerPoolLen cfg x - x.sub.length) 0)]
      (.seq (.call 20 postP [.reg 4, .reg 5, .reg 16, .reg 15, .reg 18, .reg 19,
          .bin .add (.reg 12) (.const 1), .reg 6, .reg 10])
        (.seq (.cond (.bin .lt (.const 0) (.reg 20))
            (.call 21 cor44P [.reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 12, .reg 6,
              .reg 9, .reg 10, .reg 11])
            .nop)
          (.ret (.bin .add (.reg 12) (.const 1)))))
      (fun o _ ds' => (detEulerColorOSpec cfg K colorBound keyBound w).post x
        [ctr, eP, x.n, x.es.length, sP, x.sub.length, cP, headP, degP_ptr, vScrP, poolP, dictH]
        ds₀ o.value ds') := by
  set H := x.graph
  set m' := x.sub.length
  set ΔH := H.maxDeg
  set L := detEulerPoolLen cfg x
  set H₁ := subEdgeGraph x.es x.hloop sub₁
  set H₂ := subEdgeGraph x.es x.hloop sub₂
  set κ₁ := H₁.maxDeg + 1
  set κ₂ := H₂.maxDeg + 1
  set K_comb := κ₁ + κ₂
  set target := ΔH + 1
  set s_drop := K_comb - target
  have hcol₂_len : col₂.length = x.es.length := hag₂.1.symm.trans hcol₁_len
  have hsub₁_mem : ∀ e ∈ sub₁, e ∈ x.sub := fun e he =>
    hperm.mem_iff.mp (List.mem_append_left sub₂ he)
  have hsub₂_mem : ∀ e ∈ sub₂, e ∈ x.sub := fun e he =>
    hperm.mem_iff.mp (List.mem_append_right sub₁ he)
  have hdisj_list : ∀ e ∈ sub₁, e ∉ sub₂ := by
    have hnd12 := (List.nodup_append.1 (hperm.nodup_iff.2 hnd)).2.2
    intro e he1 he2; exact hnd12 e he1 e he2 rfl
  have hcol₁_on_col₂ : H₁.IsPartialColoring κ₁ (colOfList x.es.length col₂) := by
    have heq := colOfList_eq_on_sub_of_agreeOutside (es := x.es) (sub₁ := sub₁) (sub₂ := sub₂)
      hcol₁_len hdisj_list hag₂
    exact (isPartialColoring_congr_on_edges (fun e he => heq e he)).1 hfull₁.1
  have hunc₁_zero : (H₁.uncolored (colOfList x.es.length col₂)).card = 0 := by
    have heq := colOfList_eq_on_sub_of_agreeOutside (es := x.es) (sub₁ := sub₁) (sub₂ := sub₂)
      hcol₁_len hdisj_list hag₂
    rw [← uncolored_congr_on_edges (fun e he => heq e he),
      (EdgeGraph.isFullColoring_iff_uncolored_empty.mp hfull₁).2, Finset.card_empty]
  have hunc₂_zero : (H₂.uncolored (colOfList x.es.length col₂)).card = 0 := by
    rw [(EdgeGraph.isFullColoring_iff_uncolored_empty.mp hfull₂).2, Finset.card_empty]
  have hΔ_sum : ΔH ≤ H₁.maxDeg + H₂.maxDeg :=
    EdgeGraph.maxDeg_le_add_of_partition hdisj hunion hsub₁_sub hsub₂_sub
  have htK : target ≤ K_comb := by omega
  have hs_le_3 : s_drop ≤ 3 := by omega
  have hK_le_2m3 : K_comb ≤ 2 * m' + 3 := by omega
  have hK_sub_s : K_comb - s_drop = target := by omega
  have hL_comb' : m' + 2 * (K_comb + 1) ≤ L := hL_comb K_comb hK_le_2m3
  have hsh_comb := shiftSub2Run_combine x.hloop hsub hnd hperm hcol₂_len hcol₁_on_col₂ hfull₂.1
  have hle2_col₂ : ∀ e ∈ sub₂, col₂.getD e 0 + κ₁ ≤ K_comb := fun e he => by
    have he_lt : e < x.es.length := hsub₂ e he
    let fe : Fin x.es.length := ⟨e, he_lt⟩
    have hfe : fe ∈ H₂.edges := (mem_subFinset_iff x.es sub₂ fe).2 he
    cases hval : col₂.getD e 0 with
    | zero => omega
    | succ c =>
      have hsome : colOfList x.es.length col₂ fe = some (c + 1) :=
        colOfList_eq_some_iff.2 ⟨hval, by omega⟩
      have hlt : c + 1 ≤ κ₂ := (hfull₂.1.1 fe hfe (c + 1) hsome).2
      omega
  have hsub_col₂ : ∀ e ∈ x.sub, e < col₂.length := fun e he => hcol₂_len ▸ hsub e he
  have hsub₂_col₂ : ∀ e ∈ sub₂, e < col₂.length := fun e he => hcol₂_len ▸ hsub₂ e he
  have hsh_le : ∀ e ∈ x.sub, (shiftSub2Run κ₁ col₂ sub₂).getD e 0 ≤ K_comb := hsh_comb.2.1
  have hdH1_eq : dH + 1 = target := by rw [hdH_eq]
  have hsub2_ptr : poolP + m1 = poolP + sub₁.length := by rw [hm₁_eq]
  have hsub2_len : x.sub.length - m1 = sub₂.length := hm₂_eq.symm
  have hmw_post : x.sub.length + 1 < 2 ^ w := by omega
  have hKw_post : 2 * (K_comb + 1) + 1 < 2 ^ w := by omega
  have hw1_post : 1 < 2 ^ w := by omega
  have hsub2_atom : Assn.list (poolP + m1) sub₂ ≤ Assn.list (poolP + sub₁.length) sub₂ :=
    le_of_eq (by rw [hm₁_eq])
  sep_apply hsub2_atom
  sep_step from (x.sub, sub₁, sub₂, κ₁, κ₂, target, col₂, L)
  set resComb := combineUncolorRelabelModel x.sub sub₂ κ₁ K_comb s_drop col₂
  set colDrop := resComb.1
  set uncol := resComb.2
  have hcomb_spec := combineUncolorRelabelModel_spec x.hloop hsub hnd hperm hcol₂_len
    (by omega : s_drop ≤ K_comb) hcol₁_on_col₂ hfull₂.1
  have hcolDrop_len : colDrop.length = x.es.length := hcomb_spec.1
  have hcolDrop_part : H.IsPartialColoring target (colOfList x.es.length colDrop) := by
    have h1 := hcomb_spec.2.2.1; rwa [hK_sub_s] at h1
  have huncol_eq : uncol = (H.uncolored (colOfList x.es.length colDrop)).card :=
    hcomb_spec.2.2.2.1
  have hag_drop : AgreeOutsideSub x.sub x.col colDrop :=
    AgreeOutsideSub.trans
      (AgreeOutsideSub.trans (AgreeOutsideSub.mono hsub₁_mem hag₁)
        (AgreeOutsideSub.mono hsub₂_mem hag₂))
      hcomb_spec.2.1
  have hdrop_lam : ΔH * (H.uncolored (colOfList x.es.length colDrop)).card ≤ 3 * m' := by
    have hdrop_raw := hcomb_spec.2.2.2.2.2
    rw [hunc₁_zero, hunc₂_zero, Nat.add_zero, Nat.sub_zero] at hdrop_raw
    have hH_card : H.edges.card = m' := subEdgeGraph_edges_card hnd hsub
    have hpre := cor44_pre_of_drop_bound (H := H) (E₁ := subFinset x.es sub₁)
      (E₂ := subFinset x.es sub₂) hdisj hunion hsub₁_sub hsub₂_sub hΔ₁_H hΔ₂_H
      (χDrop := colOfList x.es.length colDrop)
      (by
        rw [hH_card]
        change (H₁.maxDeg + 1 + (H₂.maxDeg + 1)) * (H.uncolored (colOfList x.es.length colDrop)).card ≤
          (H₁.maxDeg + 1 + (H₂.maxDeg + 1) - (H.maxDeg + 1)) * m'
        rw [← huncol_eq]
        exact hdrop_raw)
    have hres := hpre.2.2.2
    rw [hH_card] at hres
    exact hres
  have hcr_le' : (eulerPostCombCost x.sub.length sub₂.length (κ₁ + κ₂) (κ₁ + κ₂ - target) : ℤ) +
      (cfg.stepBound ⟨x.n, x.es, x.hloop, x.sub, colDrop⟩ : ℤ) + 80 ≤ cr := by
    simpa only [hk1, hk2, κ₁, κ₂, target, K_comb, s_drop, resComb, colDrop] using hcr_le
  sep_step
  · -- `0 < uncol`: call Corollary 4.4 (`cor44P`)
    have huncol_pos : 1 ≤ (H.uncolored (colOfList x.es.length colDrop)).card := by omega
    sep_apply (list_replicate_split_le_eq poolP hL_ext).le
    let xC : ExtendToInput := ⟨x.n, x.es, x.hloop, x.sub, colDrop⟩
    have hC_dH : dH = xC.graph.maxDeg := hdH_eq
    have hC_colB : ColorBoundGe colorBound (xC.graph.maxDeg + 1) := hColB
    have hC_keyB : KeyBoundGe keyBound (4 * xC.n) := hKeyB
    have hC_cap : 16 * xC.sub.length + cfg.dictCapConst ≤ K := hCap
    have hC_nd : xC.sub.Nodup := hnd
    have hC_sub : ∀ e ∈ xC.sub, e < xC.es.length := hsub
    have hC_clen : xC.col.length = xC.es.length := hcolDrop_len
    have hC_simp : xC.graph.IsSimple := hsimp
    have hC_d3 : 3 ≤ xC.graph.maxDeg := hΔ3
    have hC_part : xC.graph.IsPartialColoring (xC.graph.maxDeg + 1)
        (colOfList xC.es.length xC.col) := hcolDrop_part
    have hC_pos : 1 ≤ (xC.graph.uncolored (colOfList xC.es.length xC.col)).card := huncol_pos
    have hC_lam : xC.graph.maxDeg *
        (xC.graph.uncolored (colOfList xC.es.length xC.col)).card ≤ 3 * xC.sub.length := hdrop_lam
    have hC_wb : cfg.wordBound xC.n xC.es.length < 2 ^ w := hwb_cfg
    sep_step from xC with _ hDs₃ hag₃ hfull₃
    sep_apply (list_replicate_split_le_eq poolP hL_ext).ge
    have hag_final : AgreeOutsideSub x.sub x.col col' := AgreeOutsideSub.trans hag_drop hag₃
    have hcr_xC : (eulerPostCombCost x.sub.length sub₂.length (κ₁ + κ₂) (κ₁ + κ₂ - target) : ℤ) +
        (cfg.stepBound xC : ℤ) + 80 ≤ cr := hcr_le'
    sep_run
  · -- `uncol = 0`: `skip`, already a full coloring!
    have hfull_drop : H.IsFullColoring target (colOfList x.es.length colDrop) := by
      rw [EdgeGraph.isFullColoring_iff_uncolored_empty]
      exact ⟨hcolDrop_part, Finset.card_eq_zero.mp (by omega)⟩
    have hstep_nn : (0 : ℤ) ≤ (cfg.stepBound ⟨x.n, x.es, x.hloop, x.sub, colDrop⟩ : ℤ) :=
      Nat.cast_nonneg _
    sep_run

/-- Main `OMeets` theorem for `detEulerColorProg` via `omeets_of_below` on `x.B`:
given the four deterministic glue procedures of `Vizing.sec10BaseMod` (lifted to oracle `O`)
and a Corollary 4.4 callee `cor44P` satisfying `Cor44ProgMeets`, proves that `detEulerColorProg`
computes a full `(Δ(H) + 1)`-edge coloring of every simple subgraph `H` within
`detEulerColorCost cfg x` oracle steps, restoring all scratch memory to zeros and preserving
`detDictCleanInv`. -/
theorem detEulerColorProg_omeets {cfg : Cor44ProgCfg} {K : ℕ} {colorBound keyBound : Option ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program}
    {degP baseP prepP postP cor44P self : ℕ}
    (hOself : O.call self = none)
    (hp : p.procs[self]? = some (detEulerColorProg degP baseP prepP postP cor44P self))
    (hdeg : OMeets O w p degP
      (((subMaxDegSpec w).withCost fun x _ => subMaxDegCost x.2.2.length).toOSpec DS9.DictState))
    (hbase : OMeets O w p baseP
      (((baseCaseColorSpec w).withCost fun x _ => baseCaseColorCost x.2.2.1.length).toOSpec DS9.DictState))
    (hprep : OMeets O w p prepP
      (((eulerPrepPartSpec w).withCost fun x _ => eulerPrepPartCost x.2.2.1.length).toOSpec DS9.DictState))
    (hpost : OMeets O w p postP
      (((eulerPostCombSpec w).withCost fun x _ =>
        eulerPostCombCost x.1.length x.2.2.1.length (x.2.2.2.1 + x.2.2.2.2.1)
          (x.2.2.2.1 + x.2.2.2.2.1 - x.2.2.2.2.2.1)).toOSpec DS9.DictState))
    (hcor44 : Cor44ProgMeets cfg K colorBound keyBound O w p cor44P) :
    OMeets O w p self
      ((detEulerColorOSpec cfg K colorBound keyBound w).withCost fun x _ =>
        detEulerColorCost cfg x) := by
  refine omeets_of_below (fun (x : EulerColorInput) _ => x.B) hOself hp fun N ih => ?_
  unfold Cor44ProgMeets at hcor44
  sep_enter x with hB_lt hDs hColB hKeyB hCap hnd hsub hcol_len hsimp hHB hctr hwb
  set H := x.graph
  set m' := x.sub.length
  set ΔH := H.maxDeg
  set L := detEulerPoolLen cfg x
  have hloop : IsLoopless x.es := x.hloop
  have hm'_le_m : m' ≤ x.es.length := sub_length_le_es_length' x.hloop hnd hsub
  have hΔ_le_m' : ΔH ≤ m' := maxDeg_le_sub_length' hnd hsub
  have hwb_cfg : cfg.wordBound x.n x.es.length < 2 ^ w :=
    lt_of_le_of_lt (le_max_left _ _) hwb
  have hwb_6m : 6 * x.es.length + 20 < 2 ^ w :=
    lt_of_le_of_lt (le_max_right _ _) hwb
  have hctr_pos : 0 < ctr := pos_of_two_pow_eulerExactDepth_le hctr
  have hctr_ne : ctr ≠ 0 := by omega
  have hmaxDeg_eq : multiMaxDegree (subgraphEdges x.es x.sub) = ΔH :=
    (subEdgeGraph_maxDeg (hloop := x.hloop) hnd hsub).symm
  -- Step 1: guard branch `if ctr` (always taken since `0 < ctr`, so `sep_step` closes the else branch)
  sep_step
  -- `ctr ≠ 0`: compute `dH := degP(edges, sub, m', deg)`
  sep_step from (⟨x.n, x.es, x.sub⟩ : Σ n : ℕ, List (Fin n × Fin n) × List ℕ)
  have hdH_eq : dH = x.graph.maxDeg := hdH.trans hmaxDeg_eq
  -- Step 2: `if dH < 3`
  sep_step
  · -- Base case: `ΔH < 3`
    have hΔ2 : ΔH ≤ 2 := by rw [← hmaxDeg_eq]; omega
    have hbase_bud : detEulerDetCnode * (x.sub.length + 1) ≤ detEulerColorCost cfg x :=
      detEulerNodeBudgetNat_base detEulerDetCnode cfg.C_cor cfg.E_exp x.sub.length x.B (Nat.log 2 x.n)
    have hbase_cost := base_det_cost_le x.sub.length
    have hbm_ag := baseCaseRun_agreeOutside x.es x.col (List.replicate x.n 0) x.sub
    have hbm_full := (baseCaseRun_coloring x.hloop hsub hnd hcol_len hΔ2).2.1
    sep_step from (⟨x.n, x.es, x.sub, x.col⟩ :
        Σ n : ℕ, List (Fin n × Fin n) × List ℕ × List ℕ)
    sep_run
  · -- Recursive case: `3 ≤ ΔH`
    have hΔ3 : 3 ≤ ΔH := by rw [← hmaxDeg_eq]; omega
    have hB3 : 3 ≤ x.B := by omega
    have hB'_lt : x.B / 2 + 1 < N := by omega
    have hctr_half : 2 ^ eulerExactDepth (x.B / 2 + 1) ≤ ctr / 2 :=
      two_pow_eulerExactDepth_half_le hB3 hctr
    have hctr_shr : ctr >>> 1 = ctr / 2 := Nat.shiftRight_eq_div_pow ctr 1
    have hL_part : m' + eulerScratchSize m' ≤ L :=
      detEulerPoolSize_ge_part cfg m' (eulerExactDepth x.B)
    have hL_ext : cfg.edgeScratchSize m' ≤ L :=
      detEulerPoolSize_ge_cor44 cfg m' (eulerExactDepth x.B)
    have hL_pos : 0 < L := by unfold eulerScratchSize at hL_part; omega
    sep_words
    have hpool_bd : poolP + L ≤ 2 ^ w := by
      have hne : List.replicate L 0 ≠ [] := by simp [Nat.ne_of_gt hL_pos]
      have h := hwords_4 hne
      simp only [List.length_replicate] at h
      wr_omega
    -- Call `m1 := prepP(edges, sub, m', n, head, deg, pool)`
    sep_step from (⟨x.n, x.es, x.sub, L⟩ :
        Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ)
    set sp := eulerPartitionModel x.es x.sub
    set sub₁ := sp.1
    set sub₂ := sp.2
    have hsp := eulerPartitionModel_spec x.hloop hsub
    have hperm : (sub₁ ++ sub₂).Perm x.sub := hsp.1
    have hm₁_eq : sub₁.length = (m' + 1) / 2 := hsp.2.1
    have hm₂_eq : sub₂.length = m' / 2 := hsp.2.2.1
    have hpart_fin := subFinset_partition_of_perm hnd hsub hperm
    have hnd₁ : sub₁.Nodup := hpart_fin.1
    have hnd₂ : sub₂.Nodup := hpart_fin.2.1
    have hsub₁ : ∀ e ∈ sub₁, e < x.es.length := hpart_fin.2.2.1
    have hsub₂ : ∀ e ∈ sub₂, e < x.es.length := hpart_fin.2.2.2.1
    have hdisj : Disjoint (subFinset x.es sub₁) (subFinset x.es sub₂) := hpart_fin.2.2.2.2.1
    have hunion : subFinset x.es sub₁ ∪ subFinset x.es sub₂ = subFinset x.es x.sub :=
      hpart_fin.2.2.2.2.2
    have hsub₁_mem : ∀ e ∈ sub₁, e ∈ x.sub := fun e he =>
      hperm.mem_iff.mp (List.mem_append_left sub₂ he)
    have hsub₂_mem : ∀ e ∈ sub₂, e ∈ x.sub := fun e he =>
      hperm.mem_iff.mp (List.mem_append_right sub₁ he)
    have hΔ₁_H : (subEdgeGraph x.es x.hloop sub₁).maxDeg ≤ ΔH / 2 + 1 := by
      rw [subEdgeGraph_maxDeg hnd₁ hsub₁]
      have h := hsp.2.2.2.2.2.2.2.1
      rw [hmaxDeg_eq] at h
      have hne : ΔH ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at h
      exact h
    have hΔ₂_H : (subEdgeGraph x.es x.hloop sub₂).maxDeg ≤ ΔH / 2 + 1 := by
      rw [subEdgeGraph_maxDeg hnd₂ hsub₂]
      have h := hsp.2.2.2.2.2.2.2.2.1
      rw [hmaxDeg_eq] at h
      have hne : ΔH ≠ 0 := by omega
      simp only [hne, ↓reduceIte] at h
      exact h
    have hB₁ : (subEdgeGraph x.es x.hloop sub₁).maxDeg ≤ x.B / 2 + 1 :=
      le_trans hΔ₁_H (by omega)
    have hB₂ : (subEdgeGraph x.es x.hloop sub₂).maxDeg ≤ x.B / 2 + 1 :=
      le_trans hΔ₂_H (by omega)
    have hΔ₁_le : (subEdgeGraph x.es x.hloop sub₁).maxDeg ≤ ΔH :=
      maxDeg_sub_le_of_subset hsub₁_mem
    have hΔ₂_le : (subEdgeGraph x.es x.hloop sub₂).maxDeg ≤ ΔH :=
      maxDeg_sub_le_of_subset hsub₂_mem
    have hpool_m1_lt : poolP + m1 < 2 ^ w := by unfold eulerScratchSize at hL_part; omega
    have hpool_m'_lt : poolP + m' < 2 ^ w := by unfold eulerScratchSize at hL_part; omega
    -- Arithmetic assignments: `m2 := m' - m1; sub2 := pool + m1; pool2 := pool + m'`
    sep_step; sep_step; sep_step
    -- Recursive call 1 on `sub₁`
    let x₁ : EulerColorInput := ⟨x.n, x.es, x.hloop, sub₁, x.col, x.B / 2 + 1⟩
    set L₁ := detEulerPoolLen cfg x₁
    have hL₁_le : L₁ ≤ L - m' := by
      have hk : eulerExactDepth (x.B / 2 + 1) + 1 = eulerExactDepth x.B :=
        eulerExactDepth_step hB3
      have hrec := eulerPoolSize_rec_le (B := detEulerPoolB cfg) (C0 := detEulerPoolC0 cfg)
        (m' := m') (m₁ := sub₁.length) (depth := eulerExactDepth (x.B / 2 + 1))
        (le_trans (by omega) (detEulerPoolB_ge_25 cfg)) (by omega)
      change eulerPoolSize (detEulerPoolB cfg) (detEulerPoolC0 cfg) sub₁.length
        (eulerExactDepth (x.B / 2 + 1)) ≤ L - m'
      have hL_eq : L = eulerPoolSize (detEulerPoolB cfg) (detEulerPoolC0 cfg) m'
          (eulerExactDepth (x.B / 2 + 1) + 1) := by
        dsimp only [L, detEulerPoolLen]; rw [hk]
      omega
    sep_apply (list_replicate_split_le_eq (poolP + m') hL₁_le).le
    have hB₁_lt : x₁.B < N := hB'_lt
    have hCap₁ : 16 * x₁.sub.length + cfg.dictCapConst ≤ K := by
      change 16 * sub₁.length + cfg.dictCapConst ≤ K; omega
    have hnd₁' : x₁.sub.Nodup := hnd₁
    have hsub₁' : ∀ e ∈ x₁.sub, e < x₁.es.length := hsub₁
    have hcol₁_pre : x₁.col.length = x₁.es.length := hcol_len
    have hColB₁ : ColorBoundGe colorBound (x₁.graph.maxDeg + 1) :=
      hColB.mono (by dsimp only [EulerColorInput.graph, x₁]; omega)
    have hKeyB₁ : KeyBoundGe keyBound (4 * x₁.n) := hKeyB
    have hsub₁_sub : subFinset x.es sub₁ ⊆ H.edges := by
      change subFinset x.es sub₁ ⊆ subFinset x.es x.sub
      rw [← hunion]; exact Finset.subset_union_left
    have hsub₂_sub : subFinset x.es sub₂ ⊆ H.edges := by
      change subFinset x.es sub₂ ⊆ subFinset x.es x.sub
      rw [← hunion]; exact Finset.subset_union_right
    have hsimp₁ : x₁.graph.IsSimple := hsimp.restrict _ hsub₁_sub
    have hHB₁ : x₁.graph.maxDeg ≤ x₁.B := hB₁
    have hctr₁ : 2 ^ eulerExactDepth x₁.B ≤ ctr >>> 1 := by rw [hctr_shr]; exact hctr_half
    have hwb₁ : detEulerWordBound cfg x₁.n x₁.es.length < 2 ^ w := hwb
    have hm1_len : m1 = x₁.sub.length := by rw [hm1, hm₁_eq]
    sep_step from x₁ with _ hDs₁ hag₁ hfull₁
    -- Recombine `pool[m'..L-1]` after call 1, split for call 2
    sep_apply (list_replicate_split_le_eq (poolP + m') hL₁_le).ge
    let x₂ : EulerColorInput := ⟨x.n, x.es, x.hloop, sub₂, col', x.B / 2 + 1⟩
    set L₂ := detEulerPoolLen cfg x₂
    have hL₂_le : L₂ ≤ L - m' := by
      have hk : eulerExactDepth (x.B / 2 + 1) + 1 = eulerExactDepth x.B :=
        eulerExactDepth_step hB3
      have hrec := eulerPoolSize_rec_le (B := detEulerPoolB cfg) (C0 := detEulerPoolC0 cfg)
        (m' := m') (m₁ := sub₂.length) (depth := eulerExactDepth (x.B / 2 + 1))
        (le_trans (by omega) (detEulerPoolB_ge_25 cfg)) (by omega)
      change eulerPoolSize (detEulerPoolB cfg) (detEulerPoolC0 cfg) sub₂.length
        (eulerExactDepth (x.B / 2 + 1)) ≤ L - m'
      have hL_eq : L = eulerPoolSize (detEulerPoolB cfg) (detEulerPoolC0 cfg) m'
          (eulerExactDepth (x.B / 2 + 1) + 1) := by
        dsimp only [L, detEulerPoolLen]; rw [hk]
      omega
    sep_apply (list_replicate_split_le_eq (poolP + m') hL₂_le).le
    have hcol₁_len : col'.length = x.es.length := hag₁.1.symm.trans hcol_len
    have hB₂_lt : x₂.B < N := hB'_lt
    have hCap₂ : 16 * x₂.sub.length + cfg.dictCapConst ≤ K := by
      change 16 * sub₂.length + cfg.dictCapConst ≤ K; omega
    have hnd₂' : x₂.sub.Nodup := hnd₂
    have hsub₂' : ∀ e ∈ x₂.sub, e < x₂.es.length := hsub₂
    have hcol₂_pre : x₂.col.length = x₂.es.length := hcol₁_len
    have hColB₂ : ColorBoundGe colorBound (x₂.graph.maxDeg + 1) :=
      hColB.mono (by dsimp only [EulerColorInput.graph, x₂]; omega)
    have hKeyB₂ : KeyBoundGe keyBound (4 * x₂.n) := hKeyB
    have hsimp₂ : x₂.graph.IsSimple := hsimp.restrict _ hsub₂_sub
    have hHB₂ : x₂.graph.maxDeg ≤ x₂.B := hB₂
    have hctr₂ : 2 ^ eulerExactDepth x₂.B ≤ ctr >>> 1 := by rw [hctr_shr]; exact hctr_half
    have hwb₂ : detEulerWordBound cfg x₂.n x₂.es.length < 2 ^ w := hwb
    have hm2_len : m' - m1 = x₂.sub.length := by rw [hm1, hm₂_eq]; omega
    sep_step from x₂ with _ hDs₂ hag₂ hfull₂
    -- Recombine `pool[m'..L-1]` after call 2, then delegate to `detEulerColor_rec_tail`
    sep_apply (list_replicate_split_le_eq (poolP + m') hL₂_le).ge
    have hΔ_sum : ΔH ≤ (subEdgeGraph x.es x.hloop sub₁).maxDeg +
        (subEdgeGraph x.es x.hloop sub₂).maxDeg :=
      EdgeGraph.maxDeg_le_add_of_partition hdisj hunion hsub₁_sub hsub₂_sub
    have hK_le_2m3 : k1 + k2 ≤ 2 * m' + 3 := by
      rw [hk1, hk2]; change (subEdgeGraph x.es x.hloop sub₁).maxDeg + 1 +
        ((subEdgeGraph x.es x.hloop sub₂).maxDeg + 1) ≤ 2 * m' + 3; omega
    have hs_le_3 : k1 + k2 - (ΔH + 1) ≤ 3 := by
      rw [hk1, hk2]; change (subEdgeGraph x.es x.hloop sub₁).maxDeg + 1 +
        ((subEdgeGraph x.es x.hloop sub₂).maxDeg + 1) - (ΔH + 1) ≤ 3; omega
    have hbud_step := detEulerNodeBudgetNat_step (C_node := detEulerDetCnode)
      (C_cor := cfg.C_cor) (E_exp := cfg.E_exp) (mH := x.sub.length) (m₁ := sub₁.length)
      (m₂ := sub₂.length) (ΔH := x.graph.maxDeg) (B := x.B) (logN := Nat.log 2 x.n) hB3 hHB
      (by omega)
    have hloc_le := local_det_cost_le (m' := x.sub.length) (m2 := sub₂.length) (K := k1 + k2)
      (s := k1 + k2 - (x.graph.maxDeg + 1)) (by omega) hK_le_2m3 hs_le_3
    have hcr_tail : (eulerPostCombCost x.sub.length sub₂.length (k1 + k2)
          (k1 + k2 - (x.graph.maxDeg + 1)) : ℤ) +
        (cfg.stepBound ⟨x.n, x.es, x.hloop, x.sub, (combineUncolorRelabelModel x.sub sub₂ k1
          (k1 + k2) (k1 + k2 - (x.graph.maxDeg + 1)) col'_1).1⟩ : ℤ) + 80 ≤
        (detEulerColorCost cfg x : ℤ) - 2 - (subMaxDegCost x.sub.length : ℤ) - 10 -
          (eulerPrepPartCost x.sub.length : ℤ) - 24 - (detEulerColorCost cfg x₁ : ℤ) - 16 -
          (detEulerColorCost cfg x₂ : ℤ) - 16 := by
      have hbudZ : ((detEulerDetCnode * (x.sub.length + 1) : ℕ) : ℤ) +
          (detEulerColorCost cfg x₁ : ℤ) + (detEulerColorCost cfg x₂ : ℤ) +
          (cfg.stepBound ⟨x.n, x.es, x.hloop, x.sub, (combineUncolorRelabelModel x.sub sub₂ k1
            (k1 + k2) (k1 + k2 - (x.graph.maxDeg + 1)) col'_1).1⟩ : ℤ) ≤
          (detEulerColorCost cfg x : ℤ) := by
        exact_mod_cast hbud_step
      have hlocZ : (subMaxDegCost x.sub.length : ℤ) + (eulerPrepPartCost x.sub.length : ℤ) +
          (eulerPostCombCost x.sub.length sub₂.length (k1 + k2)
            (k1 + k2 - (x.graph.maxDeg + 1)) : ℤ) + 250 ≤
          ((detEulerDetCnode * (x.sub.length + 1) : ℕ) : ℤ) := by
        exact_mod_cast hloc_le
      wr_linarith [hbudZ, hlocZ]
    have htail := detEulerColor_rec_tail hpost hcor44 (x := x) (ds₀ := ds) (ds₂ := ds_2)
      (ctr := ctr) (eP := eP) (sP := sP) (cP := cP) (headP := headP) (degP_ptr := degP_ptr)
      (vScrP := vScrP) (poolP := poolP) (dictH := dictH) (dH := dH) (m1 := m1)
      (k1 := k1) (k2 := k2) (sub₁ := sub₁) (sub₂ := sub₂) (col₁ := col') (col₂ := col'_1)
      (names := ["ctr", "edges", "n", "m", "sub", "m'", "col", "head", "deg", "vScr", "pool",
        "dictH", "dH", "r", "m1", "m2", "sub2", "pool2", "k1", "k2", "uncol", "r2"])
      hDs₂ hColB hKeyB hCap hnd hnd₂ hsub hsub₂ hperm hdisj hunion hsub₁_sub hsub₂_sub
      hm1_len.symm hm2_len.symm (by omega) hsimp hΔ3 hΔ_le_m' hdH_eq hΔ₁_H hΔ₂_H hk1 hk2
      hcol₁_len hag₁ hfull₁ hag₂ hfull₂ hwb_cfg hwb_6m hm'_le_m hL_ext
      (fun K' hK' => detEulerPoolSize_ge_comb cfg hK') hcr_tail
    exact htail.mono_pre fun _ _ => le_of_eq (by
      simp only [List.prod_cons, List.prod_nil, mul_one, x₁, x₂, m', L]
      ac_rfl)


end VizingDet.Prog
