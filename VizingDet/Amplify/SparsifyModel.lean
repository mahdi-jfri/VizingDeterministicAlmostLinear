module

public import VizingDet.Amplify.Relabel
public import VizingDet.Amplify.PathLength
public import VizingDet.Main.Specs
import Mathlib.Data.Finset.Max

/-!
# Algorithm 4 (`Sparsify-Types`) as a Lean model (Section 5.2 and Section 5.4)

This file defines Algorithm 4 (`Sparsify-Types`, `alg:amplify`, `amplify.tex`, lines 143–161) as a
Lean model following the paper's listing line by line, together with its abstract step count from
Section 5.4 (`amplify.tex`, lines 280–302) for the linear-space implementation (see `README.md`,
"Space"):

* `orderedBlockPairs η`: the pairs `(i, i')` with `1 ≤ i < i' ≤ 2η`.
* `SparsifyChoices V E`: packages the three tie-breaking choices made in each iteration of
  Algorithm 4 (`pickK` for `argmin_{k ∈ [η]} |Û_k|`, `pickPair` for
  `argmax_{1 ≤ i < i' ≤ 2η} |𝒰_{i,i'} \ ℬ_{k*}|`, and `orderPaths` for the flip order in
  `Modify-Types`), together with `defaultSparsifyChoices`.
* Step counts (`relabelSteps`, `socialWalkCount`, `findBadSteps`, `modifyBatchSteps`,
  `sparsifyIterSteps`): one step per Section 3.5 operation or map lookup and one per edge of a
  path walked, expressed directly in terms of `findBadUFans`, `relevantPartnerBlocks`, and
  `socialWalkCost` (`VizingDet/Amplify/BadUFans.lean`, `PathLength.lean`), counting each `|Û_k|`
  and `|𝒰_{i,i'} \ ℬ_{k*}|` in `O(1)` extra space rather than building explicit collections (see
  `README.md`, "Space").
* `sparsifyFuel η := 8 * η ^ 2 / 100 + 1`: the iteration fuel bound (proved never to be exhausted
  before `100 * |Û| ≥ λ` in `VizingDet/Amplify/Sparsify.lean`).
* `sparsifyIter`, `sparsifyLoop`, `sparsifyTypesWith`, and `sparsifyTypes : SparsifyModel V E`.
-/

@[expose] public section

namespace VizingDet

open Vizing

variable {V E : Type*}

/-! ### Ordered block pairs and Algorithm 4 tie-breaking choices -/

/-- The set of ordered pairs `(i, i')` with `1 ≤ i < i' ≤ 2η` (Algorithm 4, line 4). -/
def orderedBlockPairs (η : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (2 * η) ×ˢ Finset.Icc 1 (2 * η)).filter fun p => p.1 < p.2

theorem mem_orderedBlockPairs {η : ℕ} {p : ℕ × ℕ} :
    p ∈ orderedBlockPairs η ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 2 * η := by
  simp only [orderedBlockPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

theorem orderedBlockPairs_nonempty {η : ℕ} (hη : 1 ≤ η) : (orderedBlockPairs η).Nonempty :=
  ⟨(1, 2), mem_orderedBlockPairs.mpr ⟨le_rfl, by omega, by omega⟩⟩

/-- Tie-breaking choices made in each iteration of Algorithm 4 (`Sparsify-Types`):
1. `pickK`: chooses `k* ∈ argmin_{k ∈ [η]} |Û_k|` (Algorithm 4, line 3).
2. `pickPair`: chooses `(i*, i'*) ∈ argmax_{1 ≤ i < i' ≤ 2η} |𝒰_{i,i'} \ ℬ_{k*}|` (line 4).
3. `orderPaths`: chooses a duplicate-free list ordering of `𝒫_{k*}(𝒱)` for `Modify-Types` (line 6).

Parameterizing the model by `SparsifyChoices` lets any verified implementation break ties in its
own way while reusing the analysis of Section 5.3–5.4. -/
structure SparsifyChoices (V E : Type*) [DecidableEq V] [DecidableEq E] where
  pickK : (μ η : ℕ) → Finset (UFan3 V E) → ℕ
  pickK_spec : ∀ μ η U, 1 ≤ η →
    pickK μ η U ∈ Finset.Icc 1 η ∧
    ∀ k' ∈ Finset.Icc 1 η,
      (socialUFansAt μ η (pickK μ η U) U).card ≤ (socialUFansAt μ η k' U).card
  pickPair : EdgeGraph V E → (μ η : ℕ) → (E → Option ℕ) → Finset (UFan3 V E) → ℕ → ℕ × ℕ
  pickPair_spec : ∀ G μ η χ U k, 1 ≤ η →
    let p := pickPair G μ η χ U k
    p ∈ orderedBlockPairs η ∧
    ∀ q ∈ orderedBlockPairs η,
      (ufansOfBlockPair μ η q.1 q.2 U \ badUFans G μ η χ U k).card ≤
        (ufansOfBlockPair μ η p.1 p.2 U \ badUFans G μ η χ U k).card
  orderPaths : Finset (AltPathSpec V E) → List (AltPathSpec V E)
  orderPaths_spec : ∀ P, (orderPaths P).Nodup ∧ (orderPaths P).toFinset = P

/-- Canonical choice instance for `SparsifyChoices V E`. -/
noncomputable def defaultSparsifyChoices [DecidableEq V] [DecidableEq E] :
    SparsifyChoices V E where
  pickK μ η U :=
    if hη : 1 ≤ η then
      (Finset.exists_min_image (Finset.Icc 1 η) (fun k => (socialUFansAt μ η k U).card)
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hη⟩⟩).choose
    else 0
  pickK_spec μ η U hη := by
    simp only [hη, ↓reduceDIte]
    exact (Finset.exists_min_image (Finset.Icc 1 η) (fun k => (socialUFansAt μ η k U).card)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hη⟩⟩).choose_spec
  pickPair G μ η χ U k :=
    if hη : 1 ≤ η then
      (Finset.exists_max_image (orderedBlockPairs η)
        (fun p => (ufansOfBlockPair μ η p.1 p.2 U \ badUFans G μ η χ U k).card)
        (orderedBlockPairs_nonempty hη)).choose
    else (0, 0)
  pickPair_spec G μ η χ U k hη := by
    simp only [hη, ↓reduceDIte]
    exact (Finset.exists_max_image (orderedBlockPairs η)
      (fun p => (ufansOfBlockPair μ η p.1 p.2 U \ badUFans G μ η χ U k).card)
      (orderedBlockPairs_nonempty hη)).choose_spec
  orderPaths P := P.toList
  orderPaths_spec P := ⟨Finset.nodup_toList P, Finset.toList_toFinset P⟩

/-! ### Step-count definitions (Section 5.4; see `README.md`, "Space") -/

/-- Model steps for Claim 5.2 preprocessing and Algorithm 4 line 1:
counting frequencies (`2|U|`), bucket-sorting the `≤ 2|U|` occurring colors and building the
relabeling map (`5|U| + 1`), relabeling `χ` (`|E(G)|`), and relabeling/filtering `U` (`2|U|`). -/
def relabelSteps (G : EdgeGraph V E) (U : Finset (UFan3 V E)) : ℕ :=
  G.edges.card + 9 * U.card + 1

/-- Total number of `k`-relevant alternating-path walks performed by Section 5.4's
"Finding `k`-Bad U-Fans" procedure (`findBadUFans`): for each social u-fan `f' ∈ Û` and each
vertex `x ∈ f'.vertices` with assigned color `c = c_{f'}(x)`, one walk per partner block
`p ∈ relevantPartnerBlocks η k (colorBlockIdx μ η c)` (`2η - 2` walks when `c ∈ 𝒞_k`, and `2`
walks otherwise). -/
def socialWalkCount [DecidableEq V] [DecidableEq E]
    (μ η : ℕ) (U : Finset (UFan3 V E)) (k : ℕ) : ℕ :=
  ∑ f' ∈ socialUFans μ η U,
    ∑ x ∈ f'.vertices,
      match f'.colorAt x with
      | none => 0
      | some c => (relevantPartnerBlocks η k (colorBlockIdx μ η c)).card

/-- Model steps for Section 5.4's "Finding `k`-Bad U-Fans" (`findBadUFans G μ η χ U k`):
* `U.card`: scanning `U` to identify the social u-fans `Û` and initialize `ℬ_k ← Û`;
* `socialWalkCost G μ η χ U k`: one step per edge traversed across every walk `(f', x, p)` in
  `findBadUFans`—for each `f' ∈ Û`, each `x ∈ f'.vertices` with `f'.colorAt x = some c`, and each
  `p ∈ relevantPartnerBlocks η k (colorBlockIdx μ η c)`, this pays
  `(G.maxAltPath μ χ c (blockColor μ η p (colorBlockOffset μ η c)) x).length`;
* `3 * socialWalkCount μ η U k`: `3` constant-work operations for each walk `(f', x, p)` in
  `findBadUFans` (starting the traversal at `x`, the far-endpoint `Find-U-Fan_𝒰` lookup in
  `socialWalkCandidate`, and checking `¬ IsSocial` / `targetBlockAt` and inserting into `ℬ_k`). -/
noncomputable def findBadSteps [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ η : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E)) (k : ℕ) : ℕ :=
  U.card + socialWalkCost G μ η χ U k + 3 * socialWalkCount μ η U k

/-- Model steps for `Modify-Types(𝒱, k)` in Section 5.4 ("Implementing `Modify-Types(𝒱, k)`"):
`3|𝒱|` steps to scan `𝒱` and collect its `k`-relevant paths, plus `|P| + 4` steps per distinct
path `P ∈ 𝒫_k(𝒱)` (walking/flipping `|P|` edges and updating up to two endpoint u-fans). -/
noncomputable def modifyBatchSteps [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ η : ℕ) (χ : E → Option ℕ) (k : ℕ) (V' : Finset (UFan3 V E)) : ℕ :=
  3 * V'.card + ∑ p ∈ batchPaths G μ η χ k V', (p.edges.card + 4)

/-- Model steps for one iteration of Algorithm 4 (Section 5.4; see `README.md`, "Space"):
1. Counting `|Û_k|` for each `k ∈ [η]` in `O(1)` extra space and choosing `k*`: `η * |U| + 2η`.
2. Finding `ℬ_{k*}` via `findBadUFans`: `findBadSteps G μ η χ U k*`.
3. Counting `|𝒰_{i,i'} \ ℬ_{k*}|` for each `1 ≤ i < i' ≤ 2η` in `O(1)` extra space, choosing
   `(i*, i'*)`, and collecting `𝒱`: `2η² * |U| + 8η²`.
4. Running `Modify-Types(𝒱, k*)`: `modifyBatchSteps G μ η χ k* V'`.
5. Scanning and deleting damaged u-fans (line 7) and cleaning scratch: `2|U|`. -/
noncomputable def sparsifyIterSteps [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (μ η : ℕ) (χ : E → Option ℕ) (U : Finset (UFan3 V E))
    (k : ℕ) (V' : Finset (UFan3 V E)) : ℕ :=
  (η * U.card + 2 * η) +
  findBadSteps G μ η χ U k +
  (2 * η ^ 2 * U.card + 8 * η ^ 2) +
  modifyBatchSteps G μ η χ k V' +
  2 * U.card

/-! ### Algorithm 4 (`Sparsify-Types`) model -/

/-- State carried across iterations of the while loop of Algorithm 4 (`Sparsify-Types`). -/
structure SparsifyState (V E : Type*) where
  coloring : E → Option ℕ
  ufans : Finset (UFan3 V E)
  iters : ℕ
  steps : ℕ

/-- Iteration fuel `8η²/100 + 1` for Algorithm 4's while loop.
`VizingDet/Amplify/Sparsify.lean` proves that the loop always terminates with `λ ≤ 100 |Û|`
before or at the end of `sparsifyFuel η` iterations. -/
def sparsifyFuel (η : ℕ) : ℕ :=
  8 * η ^ 2 / 100 + 1

/-- One iteration of the while loop of Algorithm 4 (`amplify.tex:150-155`):
chooses `k*`, computes `ℬ_{k*}` via Section 5.4's `findBadUFans`, chooses `(i*, i'*)`, sets
`𝒱 ← 𝒰_{i*,i'*} \ ℬ_{k*}`, calls `Modify-Types(𝒱, k*)`, and removes all damaged u-fans from `𝒰`. -/
noncomputable def sparsifyIter [DecidableEq V] [DecidableEq E]
    (choices : SparsifyChoices V E) (G : EdgeGraph V E) (μ η : ℕ)
    (st : SparsifyState V E) : SparsifyState V E :=
  let kStar := choices.pickK μ η st.ufans
  let bad := findBadUFans G μ η st.coloring st.ufans kStar
  let pair := choices.pickPair G μ η st.coloring st.ufans kStar
  let V' := ufansOfBlockPair μ η pair.1 pair.2 st.ufans \ bad
  let ps := choices.orderPaths (batchPaths G μ η st.coloring kStar V')
  let modRes := modifyBatch st.coloring st.ufans ps
  let U' := modRes.2.filter fun f => IsUFan G μ modRes.1 f
  let iterSteps := sparsifyIterSteps G μ η st.coloring st.ufans kStar V'
  { coloring := modRes.1
    ufans := U'
    iters := st.iters + 1
    steps := st.steps + iterSteps }

/-- Fueled while loop of Algorithm 4 (`while 100 * |Û| < λ`, `amplify.tex:149-156`). -/
noncomputable def sparsifyLoop [DecidableEq V] [DecidableEq E]
    (choices : SparsifyChoices V E) (G : EdgeGraph V E) (μ η lam : ℕ) :
    ℕ → SparsifyState V E → SparsifyState V E
  | 0, st => st
  | fuel + 1, st =>
    if 100 * (socialUFans μ η st.ufans).card < lam then
      sparsifyLoop choices G μ η lam fuel (sparsifyIter choices G μ η st)
    else
      st

/-- **Algorithm 4 (`Sparsify-Types`, Section 5.2, `alg:amplify`)** parameterized by tie-breaking
choices `choices`:
0. Relabels colors by `relabelColor U` (Claim 5.2).
1. Filters `U` to types in `[q] × [q]` (line 1).
2. Runs the while loop `while 100 * |Û| < λ` with fuel `sparsifyFuel η` (lines 2–8).
3. Sets `U ← Û` (line 9) and returns the disjoint color sets `𝒞_1, …, 𝒞_η`. -/
noncomputable def sparsifyTypesWith [DecidableEq V] [DecidableEq E]
    (choices : SparsifyChoices V E) : SparsifyModel V E :=
  fun G μ χ U η =>
    let π := relabelColor U
    let χ₀ := relabelColoring π χ
    let U₀ := activeFilter μ η (relabelUFans π U)
    let initState : SparsifyState V E :=
      { coloring := χ₀
        ufans := U₀
        iters := 0
        steps := relabelSteps G U }
    let finalState := sparsifyLoop choices G μ η U.card (sparsifyFuel η) initState
    let U_out := socialUFans μ η finalState.ufans
    { coloring := finalState.coloring
      ufans := U_out
      colorSets := fun k => colorPairBlock μ η (k.val + 1)
      steps := finalState.steps + finalState.ufans.card }

/-- **Algorithm 4 (`Sparsify-Types`)** instantiated with `defaultSparsifyChoices`, matching the
shared `SparsifyModel V E` signature of `VizingDet/Main/Specs.lean`. -/
noncomputable def sparsifyTypes [DecidableEq V] [DecidableEq E] : SparsifyModel V E :=
  sparsifyTypesWith defaultSparsifyChoices

end VizingDet
