module

public import Vizing.Final.EulerHelpers
public import Vizing.Final.MultiEulerBridge
public import Vizing.Statement.Graph
public import VizingDet.Main.Theorem11Rel
import VizingDet.Coloring.Activate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Model and proof of Theorem 1.1 (Section 4.1)

This file formalizes the deterministic Euler-partition recursion of Section 4.1
(`mainalg.tex`, lines 80–88) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and
T. Zhang, *Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2) as a Lean
model parameterized by `Extend-Coloring` (`ExtendModel` satisfying `Lemma43Statement`):

* `DetEulerSubproblem`, `DetEulerColorResult`, `detEulerColorRecWith`, `detEulerColorWith`, and
  `detEulerColor` (plugging in `Vizing.eulerPartitionAlgoOfModel` from
  `Vizing/Graph/EulerModel.lean`): line-by-line recursive model stopping at `Δ(H) ≤ 2` via
  `Vizing.baseCaseColor`, splitting via Euler partition (`Δ(Hᵢ) ≤ ⌊Δ(H)/2⌋ + 1`), recursing on
  `H₁` and `H₂`, combining their colorings (`≤ Δ(H) + 4` colors), uncoloring the `s ≤ 3` smallest
  color classes (`Vizing.uncolorAndRelabel`, leaving `Δ(H) · λ ≤ 3 · m(H)` uncolored edges), and
  completing the `(Δ(H) + 1)`-coloring via Corollary 4.4 (`cor44`).
* **`theorem_1_1_model_with`** and **`theorem_1_1_model`**: prove that for every simple graph `G`:
  1. `detEulerColor extend G` returns a full `(Δ + 1)`-edge coloring (`G.IsFullColoring (Δ + 1)`).
  2. The recursion depth is bounded by `D = Vizing.eulerExactDepth Δ ≤ Nat.clog 2 Δ = O(log Δ)`.
  3. At every level `d < D`, the edge counts of all subproblems at depth `d` sum to at most `m`
     (with at most `2 ^ d` subproblems at depth `d`), and each subproblem pays only Corollary 4.4's
     step bound on its own edges `mH` (no `n` term; see `README.md`, "Space").
  4. Total abstract model steps are `O(m · 2^{13 √(log₂ Δ)} · log n + 1)` (both in real-exponent
     form and in the discrete `2^{13 · ⌊√⌊log₂ Δ⌋⌋}` form matching `VizingDet/Statement/Main.lean`),
     and multiplying by Section 8's `O(log Δ)` balanced-tree factor per operation gives
     `O(m · 2^{14 √(log₂ Δ)} · log n + 1)`, matching the paper's `O(m · 2^{14 √(log₂ Δ)} · log n)`.
* **`theorem_1_1_model_isEdgeColoring`**: bridges `detEulerColor` on `EdgeGraph.ofSimpleGraph` to
  `Vizing.IsEdgeColoring G (G.maxDegree + 1) χ` for every `G : SimpleGraph (Fin n)`.
* **`main_models_nonvacuous`**: explicit non-vacuity witness on `V = Fin 4, E = Fin 6` (holding
  `K₄` with `Δ = 3`, exercising the recursive Euler partition and Corollary 4.4) showing
  `∃ extend : ExtendModel (Fin 4) (Fin 6), Lemma43Statement extend 1`.

Departure from the paper: Section 4.1 (`mainalg.tex:80`) claims the Euler partition splits `G` into
`G₁, G₂` with `Δ(Gᵢ) ≤ ⌈Δ/2⌉`, combines to `Δ + 3` colors, and uncolors two color classes; this
degree bound fails on `K₃`. The model uses the standard Euler partition bound `Δ(Gᵢ) ≤ ⌊Δ/2⌋ + 1`
(`Vizing.eulerPartitionModel_spec`), combines to at most `Δ + 4` colors, uncolors the `s ≤ 3`
smallest classes (`Δ · λ ≤ 3 m`, still `O(m/Δ)`), and colors `Δ ≤ 2` directly via
`Vizing.baseCaseColor`. See `corrections/paper.md`, "The Euler partition, the degree bound".
-/

@[expose] public section

namespace VizingDet

open Vizing

/-! ### Result types and recursive model of Theorem 1.1 (Section 4.1) -/

/-- Execution record of one internal subproblem `H` (`3 ≤ H.maxDeg`) in the Euler-partition
recursion of Section 4.1. -/
structure DetEulerSubproblem where
  depth : ℕ
  mH : ℕ
  ΔH : ℕ
  lamBefore : ℕ
  cor44Steps : ℕ

/-- Result of running the deterministic Euler-partition coloring model. -/
structure DetEulerColorResult (E : Type*) where
  coloring : E → Option ℕ
  eulerDetSteps : ℕ
  cor44Steps : ℕ
  subproblems : List DetEulerSubproblem

namespace DetEulerColorResult

variable {E : Type*}

/-- Total abstract model steps (`eulerDetSteps + cor44Steps`). -/
def totalSteps (r : DetEulerColorResult E) : ℕ :=
  r.eulerDetSteps + r.cor44Steps

end DetEulerColorResult

section Theorem11Model

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- **Recursive model of Theorem 1.1 (Section 4.1, `mainalg.tex:80-88`):**
- If `H.maxDeg ≤ 2`: directly compute a full `(H.maxDeg + 1)`-edge coloring via
  `Vizing.baseCaseColor`.
- If `3 ≤ H.maxDeg`: split `H` into edge-disjoint `H₁, H₂` via `ep.split H`
  (`Δ(Hᵢ) ≤ ⌊Δ(H)/2⌋ + 1 < Δ(H)`), recurse on `H₁` and `H₂`, combine their colorings into a
  `K`-coloring (`K ≤ Δ(H) + 4`), uncolor the `s = K - (Δ(H) + 1) ≤ 3` smallest color classes and
  relabel to `[Δ(H) + 1]`, and complete the coloring via Corollary 4.4 (`cor44`).

Terminates by strong recursion on `H.maxDeg`.

Departure from the paper: uses `Δ(Hᵢ) ≤ ⌊Δ(H)/2⌋ + 1`, drops `s ≤ 3` smallest classes, and handles
`Δ(H) ≤ 2` directly. See `corrections/paper.md`, "The Euler partition, the degree bound". -/
noncomputable def detEulerColorRecWith (ep : EulerPartitionAlgo V E) (extend : ExtendModel V E)
    (depth : ℕ) (H : EdgeGraph V E) : DetEulerColorResult E :=
  if hbase : H.maxDeg ≤ 2 then
    let bc := baseCaseColor H
    ⟨bc.1, bc.2, 0, []⟩
  else
    let sp := ep.split H
    let E₁ := sp.1
    let E₂ := sp.2.1
    let sSplit := sp.2.2
    let hspec := ep.spec H
    have h₁ : E₁ ⊆ H.edges := by
      rw [← hspec.2.1]; exact Finset.subset_union_left
    have h₂ : E₂ ⊆ H.edges := by
      rw [← hspec.2.1]; exact Finset.subset_union_right
    let H₁ := H.restrict E₁ h₁
    let H₂ := H.restrict E₂ h₂
    have _hdec₁ : H₁.maxDeg < H.maxDeg := by
      have hle : H₁.maxDeg ≤ H.maxDeg / 2 + 1 := hspec.2.2.1 h₁
      omega
    have _hdec₂ : H₂.maxDeg < H.maxDeg := by
      have hle : H₂.maxDeg ≤ H.maxDeg / 2 + 1 := hspec.2.2.2.1 h₂
      omega
    let res₁ := detEulerColorRecWith ep extend (depth + 1) H₁
    let res₂ := detEulerColorRecWith ep extend (depth + 1) H₂
    let χComb := combineColorings E₁ (H₁.maxDeg + 1) res₁.coloring res₂.coloring
    let K := (H₁.maxDeg + 1) + (H₂.maxDeg + 1)
    let s := K - (H.maxDeg + 1)
    let χDrop := uncolorAndRelabel H χComb K s
    let mH := H.edges.card
    let lamBefore := (H.uncolored χDrop).card
    let extRes := cor44 extend H χDrop
    let nodeDet := sSplit + (12 * mH + 1)
    let sub : DetEulerSubproblem := ⟨depth, mH, H.maxDeg, lamBefore, extRes.totalSteps⟩
    ⟨extRes.coloring,
      nodeDet + res₁.eulerDetSteps + res₂.eulerDetSteps,
      extRes.totalSteps + res₁.cor44Steps + res₂.cor44Steps,
      res₁.subproblems ++ res₂.subproblems ++ [sub]⟩
termination_by H.maxDeg

/-- Top-level deterministic Euler-partition coloring model parameterized by `ep` and `extend`. -/
noncomputable def detEulerColorWith (ep : EulerPartitionAlgo V E) (extend : ExtendModel V E)
    (G : EdgeGraph V E) : DetEulerColorResult E :=
  detEulerColorRecWith ep extend 0 G

/-- Top-level deterministic Euler-partition coloring model of Theorem 1.1 (Section 4.1) using
`Vizing.eulerPartitionAlgoOfModel` (`Vizing/Graph/EulerModel.lean`) and `extend`. -/
noncomputable def detEulerColor (extend : ExtendModel V E) (G : EdgeGraph V E) :
    DetEulerColorResult E :=
  detEulerColorWith eulerPartitionAlgoOfModel extend G

/-! ### Strong-induction analysis of `detEulerColorRecWith` -/

/-- Strong-induction invariant for `detEulerColorRecWith`, parameterized by analysis-only upper
bounds `B ≥ H.maxDeg` and `M ≥ H.edges.card`, proved by calling the relational node lemmas
`detEulerNode_base_rel`, `combine_uncolor_cor44_pre`, and `detEulerNode_step_rel` from
`VizingDet/Main/Theorem11Rel.lean`. -/
private theorem detEulerColorRecWith_spec (ep : EulerPartitionAlgo V E)
    {extend : ExtendModel V E} {K_ext : ℕ} (hext : Lemma43Statement extend K_ext) (M : ℕ) :
    ∀ (B : ℕ) (depth : ℕ) (H : EdgeGraph V E),
      H.IsSimple →
      H.maxDeg ≤ B →
      H.edges.card ≤ M →
      let res := detEulerColorRecWith ep extend depth H
      let k := eulerExactDepth B
      let mH := H.edges.card
      let Cnode := detEulerNodeConst ep.constEuler
      let Ccor := cor44StepConst 3 K_ext
      DetEulerNodePost H Cnode Ccor B M res.coloring res.eulerDetSteps res.cor44Steps ∧
      (∀ sub ∈ res.subproblems,
        depth ≤ sub.depth ∧ sub.depth < depth + k ∧
        3 ≤ sub.ΔH ∧ sub.ΔH ≤ sub.mH ∧ sub.ΔH ≤ B ∧ sub.mH ≤ M ∧
        sub.ΔH * sub.lamBefore ≤ 3 * sub.mH ∧
        (sub.cor44Steps : ℝ) ≤
          (Ccor : ℝ) * (sub.mH : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 sub.ΔH) *
            (Real.log (sub.mH : ℝ) + 1)) ∧
      (∀ j < k,
        ((res.subproblems.filter (fun s => s.depth == depth + j)).map (·.mH)).sum ≤ mH ∧
        (res.subproblems.filter (fun s => s.depth == depth + j)).length ≤ 2 ^ j) := by
  intro B
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    intro depth H hsimp hB hM
    unfold detEulerColorRecWith
    by_cases hbase : H.maxDeg ≤ 2
    · rw [dite_eq_left_of_eq_true (eq_true hbase)]
      dsimp only
      have hbc := baseCaseColor_spec hbase
      have hbase_steps : (baseCaseColor H).2 ≤ detEulerNodeConst ep.constEuler * (H.edges.card + 1) := by
        have h1 : 10 * H.edges.card + 1 ≤ (ep.constEuler + 12) * (H.edges.card + 1) := by
          have : (ep.constEuler + 12) * (H.edges.card + 1) =
              ep.constEuler * (H.edges.card + 1) + 12 * H.edges.card + 12 := by ring
          omega
        exact le_trans hbc.2.2 h1
      exact ⟨detEulerNode_base_rel hbc.1 hbase_steps, fun _ h => by simp at h, fun _ _ => by simp⟩
    · rw [dite_eq_right_of_eq_false (eq_false hbase)]
      dsimp only
      have hΔ3 : 3 ≤ H.maxDeg := by omega
      have hB3 : 3 ≤ B := by omega
      have hΔm : H.maxDeg ≤ H.edges.card := H.maxDeg_le_card_edges
      set B' := B / 2 + 1
      have hB'_lt : B' < B := by omega
      set sp := ep.split H
      set E₁ := sp.1
      set E₂ := sp.2.1
      set sSplit := sp.2.2
      have hsp := ep.spec H
      have hdisj : Disjoint E₁ E₂ := hsp.1
      have hunion : E₁ ∪ E₂ = H.edges := hsp.2.1
      have h₁ : E₁ ⊆ H.edges := by rw [← hunion]; exact Finset.subset_union_left
      have h₂ : E₂ ⊆ H.edges := by rw [← hunion]; exact Finset.subset_union_right
      set H₁ := H.restrict E₁ h₁
      set H₂ := H.restrict E₂ h₂
      have hm_sum : H₁.edges.card + H₂.edges.card = H.edges.card := by
        change E₁.card + E₂.card = H.edges.card
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hΔ₁_H : H₁.maxDeg ≤ H.maxDeg / 2 + 1 := hsp.2.2.1 h₁
      have hΔ₂_H : H₂.maxDeg ≤ H.maxDeg / 2 + 1 := hsp.2.2.2.1 h₂
      have hB₁ : H₁.maxDeg ≤ B' :=
        le_trans hΔ₁_H (Nat.add_le_add_right (Nat.div_le_div_right hB) 1)
      have hB₂ : H₂.maxDeg ≤ B' :=
        le_trans hΔ₂_H (Nat.add_le_add_right (Nat.div_le_div_right hB) 1)
      have hM₁ : H₁.edges.card ≤ M := by omega
      have hM₂ : H₂.edges.card ≤ M := by omega
      have hih₁ := ih B' hB'_lt (depth + 1) H₁ (hsimp.restrict E₁ h₁) hB₁ hM₁
      have hih₂ := ih B' hB'_lt (depth + 1) H₂ (hsimp.restrict E₂ h₂) hB₂ hM₂
      set res₁ := detEulerColorRecWith ep extend (depth + 1) H₁
      set res₂ := detEulerColorRecWith ep extend (depth + 1) H₂
      -- Combine child colorings and uncolor `s ≤ 3` smallest classes via `combine_uncolor_cor44_pre`
      have hdrop := combine_uncolor_cor44_pre hdisj hunion h₁ h₂ hΔ₁_H hΔ₂_H
        hih₁.1.isFull hih₂.1.isFull
      set χComb := combineColorings E₁ (H₁.maxDeg + 1) res₁.coloring res₂.coloring
      set K := (H₁.maxDeg + 1) + (H₂.maxDeg + 1)
      set s := K - (H.maxDeg + 1)
      set χDrop := uncolorAndRelabel H χComb K s
      set mH := H.edges.card
      set lamBefore := (H.uncolored χDrop).card
      -- Run Corollary 4.4 on `(H, χDrop)` and package as `Cor44RelPost`
      set extRes := cor44 extend H χDrop
      have hcor := corollary_4_4 hext hsimp hdrop.1 hdrop.2
      have hcorRel : Cor44RelPost H extRes.coloring extRes.totalSteps (cor44StepConst 3 K_ext) :=
        ⟨hcor.1, hcor.2.2.2.2.2.1⟩
      -- Local deterministic Euler overhead bound
      have hnode_det : sSplit + (12 * mH + 1) ≤ detEulerNodeConst ep.constEuler * (mH + 1) := by
        have hsp_steps : sSplit ≤ ep.constEuler * (mH + 1) := hsp.2.2.2.2
        have hdist : detEulerNodeConst ep.constEuler * (mH + 1) =
            ep.constEuler * (mH + 1) + 12 * mH + 12 := by
          unfold detEulerNodeConst; ring
        omega
      -- Combine parent node postcondition via `detEulerNode_step_rel`
      have hnodePost := detEulerNode_step_rel hΔ3 hB hM hdisj hunion h₁ h₂
        hih₁.1 hih₂.1 hcorRel hnode_det
      -- Depth step and subproblem list / level-sum properties
      set k := eulerExactDepth B
      set k' := eulerExactDepth B'
      have hk_eq : k' + 1 = k := eulerExactDepth_step hB3
      set sub : DetEulerSubproblem := ⟨depth, mH, H.maxDeg, lamBefore, extRes.totalSteps⟩
      set subs := res₁.subproblems ++ res₂.subproblems ++ [sub]
      have hsubs_mem : ∀ s' ∈ subs,
          depth ≤ s'.depth ∧ s'.depth < depth + k ∧
          3 ≤ s'.ΔH ∧ s'.ΔH ≤ s'.mH ∧ s'.ΔH ≤ B ∧ s'.mH ≤ M ∧
          s'.ΔH * s'.lamBefore ≤ 3 * s'.mH ∧
          (s'.cor44Steps : ℝ) ≤
            (cor44StepConst 3 K_ext : ℝ) * (s'.mH : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 s'.ΔH) *
              (Real.log (s'.mH : ℝ) + 1) := by
        intro s' hs'
        simp only [subs, List.mem_append, List.mem_singleton] at hs'
        rcases hs' with (h1 | h2) | rfl
        · have hp := hih₁.2.1 s' h1
          exact ⟨by omega, by omega, hp.2.2.1, hp.2.2.2.1, le_trans hp.2.2.2.2.1 hB'_lt.le,
            hp.2.2.2.2.2⟩
        · have hp := hih₂.2.1 s' h2
          exact ⟨by omega, by omega, hp.2.2.1, hp.2.2.2.1, le_trans hp.2.2.2.2.1 hB'_lt.le,
            hp.2.2.2.2.2⟩
        · exact ⟨le_rfl, by dsimp only [sub]; omega, hΔ3, hΔm, hB, hM, hdrop.2, hcorRel.2⟩
      have hlevels : ∀ j < k,
          ((subs.filter (fun s' => s'.depth == depth + j)).map (·.mH)).sum ≤ mH ∧
          (subs.filter (fun s' => s'.depth == depth + j)).length ≤ 2 ^ j := by
        intro j hj
        cases j with
        | zero =>
          have hf1 : res₁.subproblems.filter (fun s' => s'.depth == depth) = [] := by
            rw [List.filter_eq_nil_iff]
            intro s' hs'
            have hp := (hih₁.2.1 s' hs').1
            simp only [beq_iff_eq]; omega
          have hf2 : res₂.subproblems.filter (fun s' => s'.depth == depth) = [] := by
            rw [List.filter_eq_nil_iff]
            intro s' hs'
            have hp := (hih₂.2.1 s' hs').1
            simp only [beq_iff_eq]; omega
          simp only [Nat.add_zero, subs, List.filter_append, hf1, hf2, List.nil_append,
            List.filter_cons, List.filter_nil, sub, beq_self_eq_true, ↓reduceIte,
            List.map_singleton, List.sum_singleton, List.length_singleton, pow_zero, le_refl,
            and_self]
        | succ j' =>
          have hj' : j' < k' := by omega
          have hdj : depth + (j' + 1) = (depth + 1) + j' := by omega
          rw [hdj]
          have hsub_ne : (sub.depth == (depth + 1) + j') = false := by
            simp only [sub, beq_eq_false_iff_ne]; omega
          have hl1 := hih₁.2.2 j' hj'
          have hl2 := hih₂.2.2 j' hj'
          have hfilt : subs.filter (fun s' => s'.depth == (depth + 1) + j') =
              res₁.subproblems.filter (fun s' => s'.depth == (depth + 1) + j') ++
              res₂.subproblems.filter (fun s' => s'.depth == (depth + 1) + j') := by
            simp [subs, List.filter_append, hsub_ne]
          rw [hfilt, List.map_append, List.sum_append, List.length_append]
          refine ⟨by omega, ?_⟩
          rw [pow_succ, Nat.mul_two]
          omega
      exact ⟨hnodePost, hsubs_mem, hlevels⟩

/-! ### Theorem 1.1 as a model (`theorem_1_1_model_with` and `theorem_1_1_model`) -/

/-- **Theorem 1.1 (Section 4.1, `mainalg.tex:80-88`) as a model, parameterized by `ep` and `extend`:**
for every simple graph `G` on `n = Fintype.card V` vertices with `m = G.edges.card` edges and
maximum degree `Δ = G.maxDeg`:
1. **Correctness:** `res.coloring` is a full `(Δ + 1)`-edge coloring of `G`.
2. **Recursion structure:** with depth bound `D = Vizing.eulerExactDepth Δ`:
   - if `Δ ≤ 2`, `D = 0`, `res.subproblems = []`, and `res.totalSteps ≤ 10 * m + 1`;
   - if `3 ≤ Δ`, `1 ≤ D ≤ Nat.clog 2 Δ`, every internal subproblem has `depth < D`,
     `3 ≤ ΔH ≤ mH`, `ΔH ≤ Δ`, `ΔH * lamBefore ≤ 3 * mH`, and pays only Corollary 4.4's step
     bound on its own edges `mH` (no `n` term), and at every level `d < D` the edge counts sum
     to at most `m` with at most `2 ^ d` subproblems.
3. **Total step bounds:**
   - Real-exponent model steps: `O(m · 2^{13 √(log₂ Δ)} · log n + 1)`;
   - Real-exponent with Section 8's `O(log Δ)` BST factor: `O(m · 2^{14 √(log₂ Δ)} · log n + 1)`;
   - Discrete form matching `VizingDet/Statement/Main.lean` (both raw and with BST factor).

Departure from the paper: uses `Δ(Gᵢ) ≤ ⌊Δ/2⌋ + 1` with `s ≤ 3` uncolored classes and base case
`Δ ≤ 2`. See `corrections/paper.md`, "The Euler partition, the degree bound". -/
theorem theorem_1_1_model_with (ep : EulerPartitionAlgo V E)
    {extend : ExtendModel V E} {K_ext : ℕ} (hext : Lemma43Statement extend K_ext)
    {G : EdgeGraph V E} (hsimp : G.IsSimple) :
    let res := detEulerColorWith ep extend G
    let m := G.edges.card
    let Δ := G.maxDeg
    let n := Fintype.card V
    let D := eulerExactDepth Δ
    let Ctot := thm11TotalConstWith ep.constEuler K_ext
    let Cdisc := thm11DiscreteConstWith ep.constEuler K_ext
    G.IsFullColoring (Δ + 1) res.coloring ∧
    (Δ ≤ 2 → D = 0 ∧ res.subproblems = [] ∧ res.totalSteps ≤ 10 * m + 1) ∧
    (3 ≤ Δ →
      1 ≤ D ∧ D ≤ Nat.clog 2 Δ ∧
      (∀ sub ∈ res.subproblems,
        sub.depth < D ∧ 3 ≤ sub.ΔH ∧ sub.ΔH ≤ sub.mH ∧ sub.ΔH ≤ Δ ∧
        sub.ΔH * sub.lamBefore ≤ 3 * sub.mH ∧
        (sub.cor44Steps : ℝ) ≤
          (cor44StepConst 3 K_ext : ℝ) * (sub.mH : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 sub.ΔH) *
            (Real.log (sub.mH : ℝ) + 1)) ∧
      (∀ d < D,
        ((res.subproblems.filter (fun s => s.depth == d)).map (·.mH)).sum ≤ m ∧
        (res.subproblems.filter (fun s => s.depth == d)).length ≤ 2 ^ d)) ∧
    (res.totalSteps : ℝ) ≤
      (Ctot : ℝ) * ((m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) + 1) ∧
    ((res.totalSteps * (Nat.log 2 (Δ + 1) + 1) : ℕ) : ℝ) ≤
      (6 * Ctot : ℝ) * ((m : ℝ) * (2 : ℝ) ^ (14 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) + 1) ∧
    res.totalSteps ≤
      Cdisc * (m * 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n + 1) ∧
    res.totalSteps * (Nat.log 2 (Δ + 1) + 1) ≤
      6 * Cdisc * (m * 2 ^ (14 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n + 1) := by
  set res := detEulerColorWith ep extend G
  set m := G.edges.card
  set Δ := G.maxDeg
  set n := Fintype.card V
  set D := eulerExactDepth Δ
  set Ccor := cor44StepConst 3 K_ext
  have hrec := detEulerColorRecWith_spec ep hext m Δ 0 G hsimp le_rfl le_rfl
  change DetEulerNodePost G (detEulerNodeConst ep.constEuler) Ccor Δ m
      res.coloring res.eulerDetSteps res.cor44Steps ∧
    (∀ sub ∈ res.subproblems,
      0 ≤ sub.depth ∧ sub.depth < 0 + D ∧
      3 ≤ sub.ΔH ∧ sub.ΔH ≤ sub.mH ∧ sub.ΔH ≤ Δ ∧ sub.mH ≤ m ∧
      sub.ΔH * sub.lamBefore ≤ 3 * sub.mH ∧
      (sub.cor44Steps : ℝ) ≤
        (Ccor : ℝ) * (sub.mH : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 sub.ΔH) *
          (Real.log (sub.mH : ℝ) + 1)) ∧
    (∀ j < D,
      ((res.subproblems.filter (fun s => s.depth == 0 + j)).map (·.mH)).sum ≤ m ∧
      (res.subproblems.filter (fun s => s.depth == 0 + j)).length ≤ 2 ^ j) at hrec
  have hbase_branch : Δ ≤ 2 → D = 0 ∧ res.subproblems = [] ∧ res.totalSteps ≤ 10 * m + 1 := by
    intro hle2
    have hD0 : D = 0 := eulerExactDepth_of_le_two hle2
    have hres_eq : res = ⟨(baseCaseColor G).1, (baseCaseColor G).2, 0, []⟩ := by
      unfold res detEulerColorWith detEulerColorRecWith
      exact dite_eq_left_of_eq_true (eq_true hle2)
    have hbc := baseCaseColor_spec hle2
    rw [hres_eq]
    refine ⟨hD0, rfl, ?_⟩
    simpa [DetEulerColorResult.totalSteps] using hbc.2.2
  have hrec_branch : 3 ≤ Δ →
      1 ≤ D ∧ D ≤ Nat.clog 2 Δ ∧
      (∀ sub ∈ res.subproblems,
        sub.depth < D ∧ 3 ≤ sub.ΔH ∧ sub.ΔH ≤ sub.mH ∧ sub.ΔH ≤ Δ ∧
        sub.ΔH * sub.lamBefore ≤ 3 * sub.mH ∧
        (sub.cor44Steps : ℝ) ≤
          (Ccor : ℝ) * (sub.mH : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 sub.ΔH) *
            (Real.log (sub.mH : ℝ) + 1)) ∧
      (∀ d < D,
        ((res.subproblems.filter (fun s => s.depth == d)).map (·.mH)).sum ≤ m ∧
        (res.subproblems.filter (fun s => s.depth == d)).length ≤ 2 ^ d) := by
    intro hΔ3
    refine ⟨eulerExactDepth_pos hΔ3, eulerExactDepth_le_clog hΔ3, ?_, ?_⟩
    · intro sub hsub
      have hp := hrec.2.1 sub hsub
      exact ⟨by simpa using hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.2⟩
    · intro d hd
      simpa using hrec.2.2 d hd
  have hroot := detEulerNode_root_rel hsimp hrec.1 (fun h2 => (hbase_branch h2).2.2)
  exact ⟨hroot.1, hbase_branch, hrec_branch, hroot.2.1, hroot.2.2.1, hroot.2.2.2.1, hroot.2.2.2.2⟩

/-- **Theorem 1.1 (Section 4.1, `mainalg.tex:80-88`) as a model** with the concrete Euler partition
`Vizing.eulerPartitionAlgoOfModel` (`Vizing/Graph/EulerModel.lean`, `constEuler = 1`). -/
theorem theorem_1_1_model {extend : ExtendModel V E} {K_ext : ℕ}
    (hext : Lemma43Statement extend K_ext) {G : EdgeGraph V E} (hsimp : G.IsSimple) :
    let res := detEulerColor extend G
    let m := G.edges.card
    let Δ := G.maxDeg
    let n := Fintype.card V
    let D := eulerExactDepth Δ
    let Ctot := thm11TotalConst K_ext
    let Cdisc := thm11DiscreteConst K_ext
    G.IsFullColoring (Δ + 1) res.coloring ∧
    (Δ ≤ 2 → D = 0 ∧ res.subproblems = [] ∧ res.totalSteps ≤ 10 * m + 1) ∧
    (3 ≤ Δ →
      1 ≤ D ∧ D ≤ Nat.clog 2 Δ ∧
      (∀ sub ∈ res.subproblems,
        sub.depth < D ∧ 3 ≤ sub.ΔH ∧ sub.ΔH ≤ sub.mH ∧ sub.ΔH ≤ Δ ∧
        sub.ΔH * sub.lamBefore ≤ 3 * sub.mH ∧
        (sub.cor44Steps : ℝ) ≤
          (cor44StepConst 3 K_ext : ℝ) * (sub.mH : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 sub.ΔH) *
            (Real.log (sub.mH : ℝ) + 1)) ∧
      (∀ d < D,
        ((res.subproblems.filter (fun s => s.depth == d)).map (·.mH)).sum ≤ m ∧
        (res.subproblems.filter (fun s => s.depth == d)).length ≤ 2 ^ d)) ∧
    (res.totalSteps : ℝ) ≤
      (Ctot : ℝ) * ((m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) + 1) ∧
    ((res.totalSteps * (Nat.log 2 (Δ + 1) + 1) : ℕ) : ℝ) ≤
      (6 * Ctot : ℝ) * ((m : ℝ) * (2 : ℝ) ^ (14 * sqrtLog2 Δ) * (Nat.log 2 n : ℝ) + 1) ∧
    res.totalSteps ≤
      Cdisc * (m * 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n + 1) ∧
    res.totalSteps * (Nat.log 2 (Δ + 1) + 1) ≤
      6 * Cdisc * (m * 2 ^ (14 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n + 1) :=
  theorem_1_1_model_with eulerPartitionAlgoOfModel hext hsimp

end Theorem11Model

/-! ### Bridge to `SimpleGraph (Fin n)` and `Vizing.IsEdgeColoring` -/

/-- **Bridge to `IsEdgeColoring` (`Vizing/Statement/Graph.lean`) for Theorem 1.1:**
running `detEulerColor` on `EdgeGraph.ofSimpleGraph G es hes` computes a valid
`(G.maxDegree + 1)`-edge coloring of every simple graph `G : SimpleGraph (Fin n)`, within the
discrete step bound matching `VizingDet/Statement/Main.lean` (both raw model steps and multiplied
by the `O(log Δ)` balanced-tree factor). -/
theorem theorem_1_1_model_isEdgeColoring {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {es : List (Fin n × Fin n)} (hes : IsEdgeList G es)
    {extend : ExtendModel (Fin n) (Fin es.length)} {K_ext : ℕ}
    (hext : Lemma43Statement extend K_ext) :
    let G' := EdgeGraph.ofSimpleGraph G es hes
    let res := detEulerColor extend G'
    (∃ χ_s : Sym2 (Fin n) → ℕ, IsEdgeColoring G (G.maxDegree + 1) χ_s ∧
      ∀ i : Fin es.length, res.coloring i = some (χ_s s((es.get i).1, (es.get i).2))) ∧
    res.totalSteps ≤
      thm11DiscreteConst K_ext *
        (G.edgeFinset.card * 2 ^ (13 * Nat.sqrt (Nat.log 2 G.maxDegree)) * Nat.log 2 n + 1) ∧
    res.totalSteps * (Nat.log 2 (G.maxDegree + 1) + 1) ≤
      6 * thm11DiscreteConst K_ext *
        (G.edgeFinset.card * 2 ^ (14 * Nat.sqrt (Nat.log 2 G.maxDegree)) * Nat.log 2 n + 1) := by
  set G' := EdgeGraph.ofSimpleGraph G es hes
  have hmod := theorem_1_1_model hext (EdgeGraph.isSimple_ofSimpleGraph hes)
  have hdeg : G'.maxDeg = G.maxDegree := EdgeGraph.maxDeg_ofSimpleGraph hes
  have hcard : G'.edges.card = G.edgeFinset.card := EdgeGraph.card_edges_ofSimpleGraph hes
  have hfull : G'.IsFullColoring (G.maxDegree + 1) (detEulerColor extend G').coloring := by
    rw [← hdeg]; exact hmod.1
  refine ⟨EdgeGraph.exists_isEdgeColoring_of_isFullColoring hfull, ?_, ?_⟩
  · have h1 := hmod.2.2.2.2.2.1
    rw [hcard, hdeg, Fintype.card_fin] at h1
    exact h1
  · have h2 := hmod.2.2.2.2.2.2
    rw [hcard, hdeg, Fintype.card_fin] at h2
    exact h2

/-! ### Non-vacuity witness (`Lemma43Statement` on `Fin 4`, `Fin 6`, covering `K₄`) -/

/-- **Non-vacuity of the tool contract `Lemma43Statement`:**
on `V = Fin 4` and `E = Fin 6` (which holds `K₄` with `Δ = 3`, exercising the recursive Euler
partition and Corollary 4.4), every separable collection of u-fans has `|U| ≤ 3 ≤ 100`, so
activating a single u-fan satisfies `Lemma43Statement` with constant `K = 1`. -/
theorem main_models_nonvacuous :
    ∃ extend : ExtendModel (Fin 4) (Fin 6), Lemma43Statement extend 1 := by
  classical
  let ext : ExtendModel (Fin 4) (Fin 6) := fun G μ χ U _ =>
    if hne : U.Nonempty then
      ⟨activateUFan3 G μ χ hne.choose, 1⟩
    else
      ⟨χ, 0⟩
  refine ⟨ext, fun G μ χ U η hχ hU hη => ?_⟩
  dsimp only [ext]
  have hη1 : (1 : ℝ) < (η : ℝ) := by exact_mod_cast (by omega : 1 < η)
  have hlog_nn : 0 ≤ Real.log (μ : ℝ) / Real.log (η : ℝ) := by
    rcases eq_or_ne μ 0 with rfl | hμ0
    · simp
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hμ0))
        (le_of_lt (Real.log_pos hη1))
  have hstep_ge1 : (1 : ℝ) ≤
      (1 : ℝ) * ((G.edges.card : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) + 1) := by
    have hnn : 0 ≤ (G.edges.card : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 4)) hlog_nn
    linarith
  by_cases hne : U.Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hne)]
    refine ⟨?_, by simpa using hstep_ge1⟩
    set f := hne.choose
    have hfU : f ∈ U := hne.choose_spec
    have hf : IsUFan G μ χ f := hU.2 f hfU
    have hact := activateUFan3_extends_chosen hχ hf
    set e := activateUFan3Edge G μ χ f
    refine ⟨{e}, Finset.singleton_subset_iff.mpr hf.toIsDamagedUFan.activateUFan3Edge_mem_uncolored,
      hact, ?_⟩
    rw [Finset.card_singleton, Nat.cast_one]
    have hU_le3 : U.card ≤ 3 := by
      have h1 : 2 * U.card ≤ G.edges.card := hU.1.two_mul_card_le_edges
      have h2 : G.edges.card ≤ Fintype.card (Fin 6) := Finset.card_le_univ G.edges
      simp only [Fintype.card_fin] at h2
      omega
    have h100_le : (100 : ℝ) ≤ (100 : ℝ) ^ (Real.log (μ : ℝ) / Real.log (η : ℝ) + 1) := by
      calc (100 : ℝ) = (100 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 100).symm
        _ ≤ (100 : ℝ) ^ (Real.log (μ : ℝ) / Real.log (η : ℝ) + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hpow_pos : (0 : ℝ) < (100 : ℝ) ^ (Real.log (μ : ℝ) / Real.log (η : ℝ) + 1) :=
      Real.rpow_pos_of_pos (by norm_num) _
    rw [div_le_one hpow_pos]
    have hU_R : (U.card : ℝ) ≤ 3 := by exact_mod_cast hU_le3
    linarith
  · rw [dite_eq_right_of_eq_false (eq_false hne)]
    refine ⟨?_, by simpa using le_trans (by norm_num : (0 : ℝ) ≤ 1) hstep_ge1⟩
    refine ⟨∅, Finset.empty_subset _, ⟨hχ, fun _ h => by simp at h, fun _ _ h => h⟩, ?_⟩
    have h0 : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [h0]

end VizingDet
