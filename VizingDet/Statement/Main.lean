module

public import WordRAM.Model
public import WordRAM.Space
public import Vizing.Statement.Graph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Log

/-!
# The theorem: statement

This file states, over the machine of `WordRAM/Model.lean`, the main result of S. Assadi,
S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in
Deterministic Almost-Linear Time* (arXiv:2510.12619v2), Section 1 ("Introduction"):

> **Theorem 1.1.** There is a deterministic algorithm that, for any `n`-vertex `m`-edge graph
> `G = (V, E)` with maximum degree `Δ`, computes a `(Δ + 1)`-coloring of `G` in
> `m · 2^{O(√(log Δ))} · log n = m^{1+o(1)}` time.

The graph notions are those of the first paragraph of Section 1:

> Let `G = (V, E)` be a simple and undirected `n`-vertex `m`-edge graph with maximum degree `Δ`.
> A proper `μ`-edge coloring (shortly, `μ`-coloring) `χ : E → {1, 2, …, μ}` of `G`, for an integer
> parameter `μ ∈ ℕ⁺`, is an assignment of colors `χ(e)` to each edge `e ∈ E`, where no two adjacent
> edges receive the same color.

These are the notions of the paper that this one builds on, *Vizing's Theorem in Near-Linear
Time* (arXiv:2410.05240v3), and the statement uses its formal definitions:
`Vizing/Statement/Graph.lean` of the package `VizingNearLinear` (`IsEdgeList`, `encodeGraph`,
`IsEdgeColoring`).

How the statement reads the words of the paper:

* "A deterministic algorithm": one program `P` of the word RAM with no `rand` statement
  (`Program.IsDeterministic`), so that a run never reads the random bits `ω`. The statement asks
  for the run on every `ω`; for a deterministic program these runs are all the same. `P` has no
  recursion (`Program.IsNonRecursive`; see the space below).
* The machine is the word RAM of `WordRAM/Model.lean`, at the word size `linearWordSize c input`
  of `WordRAM/Space.lean` for one fixed constant `c`: the number of bits of `N = len + max + 2`
  (the length of the input, plus its largest number, plus two), plus `c`. So words have
  `Θ(log N)` bits, as in the standard word RAM. Vertex and edge identifiers are words, and each
  operation on words costs one step.
* "For any `n`-vertex `m`-edge graph `G`": `G : SimpleGraph (Fin n)`, read by the program as
  `encodeGraph n es` for a list `es` of its edges in any order (`IsEdgeList`). `m` is the number
  of edges, `G.edgeFinset.card`, and `Δ` is `G.maxDegree`. Isolated vertices are allowed.
* "Computes a `(Δ + 1)`-coloring of `G`": the run halts, and its output is the list of the colors
  of the edges of `es`, in the order of `es`, under a `(Δ + 1)`-edge coloring of `G`
  (`IsEdgeColoring`, colors `1, …, Δ + 1`).
* "In `m · 2^{O(√(log Δ))} · log n` time": within `K · (m · 2 ^ (C · ⌊√⌊log₂ Δ⌋⌋) · ⌊log₂ n⌋ + 1)`
  steps for constants `C` and `K` fixed with the program. The `+ 1` is the constant work that
  every run does, also for a graph with no edges. The floors change only the constants: since
  `√(log₂ Δ) ≤ ⌊√⌊log₂ Δ⌋⌋ + 2`, a bound `m · 2 ^ (C · √(log₂ Δ)) · log₂ n` is at most
  `4 ^ C · m · 2 ^ (C · ⌊√⌊log₂ Δ⌋⌋) · log₂ n`, and `log₂ n ≤ 2 ⌊log₂ n⌋` for `n ≥ 2`. For
  `Δ ≤ 1` the factor `2 ^ (C · ⌊√⌊log₂ Δ⌋⌋)` is `1`.
* The bound is the first form in Theorem 1.1, which is the bound that the proof gives (Section 4.1:
  `O(m · 2^{14 √(log₂ Δ)} · log n)`).

**Space.** The theorem of the paper bounds the time only. The paper bounds the space of its data
structures, in the text of Section 8: it implements every map and set with balanced binary trees,
each of the maps and sets "can be implemented with `O(m)` space", and it keeps the sets
`miss_χ(u) ∩ C[deg_G(u) + 1]` instead of `miss_χ(u)` "to ensure that the space complexity and
initialization time of the data structures are `Õ(m)` and not `Ω(Δn)`" (a footnote of Section 8).
The statement adds a space bound for the whole run, as the statement of Theorem 1.1 of
arXiv:2410.05240v3 in the package `VizingNearLinear` does: the program runs in space `O(n + m)`.
Without it, the memory of the model, which starts zeroed and needs no initialization, would let a
program keep the maps of Section 8 in tables indexed by a vertex and a color, and the balanced
binary trees of the paper would not be needed. The bound has `n` because the graph may have
isolated vertices: the sets `miss_χ(u) ∩ C[deg_G(u) + 1]` have between `n` and `2m + n` elements in
all. It is stated with the two definitions of `WordRAM/Space.lean`:
* every address is a word, so a run at the word size `linearWordSize c input` reaches at most
  `2 ^ (c + 1) * N` memory cells, and `N ≤ n + 3m + 4` for the input `encodeGraph n es`;
* the program has no recursion, so its call stack, which the model keeps outside memory, holds at
  most one frame of each procedure, and a frame has a number of registers fixed by the program.
-/

@[expose] public section

namespace VizingDet

open WordRAM Vizing

/-- Program `P`, at word size `w` and with random bits `ω`, halts on the edge list `es` of the
simple graph `G` within `T` steps, with the colors of the edges of `es`, in the order of `es`,
under a `κ`-edge coloring of `G`. -/
def HaltsWithColoring (w : ℕ) (P : Program) {n : ℕ} (G : SimpleGraph (Fin n))
    (es : List (Fin n × Fin n)) (κ T : ℕ) (ω : ℕ → Bool) : Prop :=
  ∃ out cost, RunsTo w P (encodeGraph n es) ω out cost ∧
    (∃ χ : Sym2 (Fin n) → ℕ, IsEdgeColoring G κ χ ∧ out = es.map fun e => χ s(e.1, e.2)) ∧
    cost ≤ T

/-- **Theorem 1.1** (Section 1), in space `O(n + m)` (see the module docstring). There are a word
size constant `c`, one deterministic program `P` without recursion, and constants `C` and `K`
with the following property. For every simple graph `G` on `n` vertices with `m` edges and
maximum degree `Δ`, every list `es` of its edges, and all random bits `ω` (which `P` does not
read), `P` halts on `encodeGraph n es`, at word size `linearWordSize c`, with a `(Δ + 1)`-edge
coloring of `G` within `K · (m · 2 ^ (C · ⌊√⌊log₂ Δ⌋⌋) · ⌊log₂ n⌋ + 1)` steps. -/
def DeterministicEdgeColoringStatement : Prop :=
  ∃ c : ℕ, ∃ P : Program, P.IsDeterministic ∧ P.IsNonRecursive ∧ ∃ C K : ℕ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (es : List (Fin n × Fin n)),
      IsEdgeList G es → ∀ ω : ℕ → Bool,
        HaltsWithColoring (linearWordSize c (encodeGraph n es)) P G es (G.maxDegree + 1)
          (K * (G.edgeFinset.card * 2 ^ (C * Nat.sqrt (Nat.log 2 G.maxDegree)) *
            Nat.log 2 n + 1)) ω

end VizingDet
