# Vizing's theorem in deterministic almost-linear time, in Lean

This repository contains a Lean 4 proof of Theorem 1.1 of S. Assadi, S. Behnezhad,
S. Bhattacharya, M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in Deterministic
Almost-Linear Time* ([arXiv:2510.12619v2](https://arxiv.org/abs/2510.12619v2)).

> **Theorem 1.1.** There is a deterministic algorithm that, for any `n`-vertex `m`-edge graph
> `G = (V, E)` with maximum degree `Δ`, computes a `(Δ + 1)`-coloring of `G` in
> `m · 2^{O(√(log Δ))} · log n = m^{1+o(1)}` time.

The algorithm is one program for the word RAM, with no random bits. The proof shows that on every
input the program halts with a correct coloring within the time bound, in space `O(n + m)`.

```lean
theorem VizingDet.theorem_1_1 : DeterministicEdgeColoringStatement
```

[`VizingDet/Comparator/Challenge.lean`](VizingDet/Comparator/Challenge.lean) states the theorem, and
[`VizingDet/Comparator/Solution.lean`](VizingDet/Comparator/Solution.lean) proves it. The challenge
imports only Mathlib: it repeats the four files of the statement word for word, so it can be checked
without the library.

The formalization found places where the paper is wrong or leaves a step out. The proofs here fix
them. [`corrections/paper.md`](corrections/paper.md) describes each one, and
[`paper/vizing-deterministic-almost-linear-corrected.pdf`](paper/vizing-deterministic-almost-linear-corrected.pdf)
is a copy of the paper with each one corrected in place. None of them changes the theorem.

- The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.
- The library has about 120 files and 64,000 lines of Lean, excluding dependencies. It builds on
  the formalization of the earlier paper of the same authors (see "Cited results").

## The statement

| Theorem | Statement | Graph | Colors | Time | Space |
| --- | --- | --- | --- | --- | --- |
| `theorem_1_1` | `DeterministicEdgeColoringStatement` | simple | `Δ + 1` | `m · 2^{O(√(log Δ))} · log n` | `O(n + m)` |

The statement is in [`VizingDet/Statement/Main.lean`](VizingDet/Statement/Main.lean). It says:
there are a word size constant `c`, one program `P` with no `rand` statement and no recursion, and
constants `C` and `K` with the following property. For every simple graph `G` on `n` vertices with
`m` edges and maximum degree `Δ`, every list `es` of its edges, and all random bits `ω` (which `P`
does not read), `P` halts on the list, at the word size `linearWordSize c`, with the colors of the
edges of `es` under a `(Δ + 1)`-edge coloring of `G`, within
`K · (m · 2 ^ (C · ⌊√⌊log₂ Δ⌋⌋) · ⌊log₂ n⌋ + 1)` steps.

- The input is `n`, then `m`, then the two ends of each edge, in any order. Each edge appears
  once. Isolated vertices are allowed. These are the definitions of the formalization of the
  earlier paper (`Vizing/Statement/Graph.lean` of the package
  [VizingNearLinear](https://github.com/mahdi-jfri/VizingNearLinear)).
- The output is the list of the colors of the edges, in the order of the input. Edges with a
  common end get distinct colors, and every color is in `{1, …, Δ + 1}`.
- The time bound is the first form in Theorem 1.1, `m · 2^{O(√(log Δ))} · log n`, which is the
  bound that the proof gives.

[`VizingDet/Checks/StatementExamples.lean`](VizingDet/Checks/StatementExamples.lean) checks the
definitions on the triangle, the factor `2 ^ (C · ⌊√⌊log₂ Δ⌋⌋)` on small values, and the bound on
the memory of a run.

## Readings of the paper

The docstring of [`VizingDet/Statement/Main.lean`](VizingDet/Statement/Main.lean) explains how the
statement reads the paper. In short:

- "A deterministic algorithm" is one program with no `rand` statement
  (`WordRAM.Program.IsDeterministic`). The statement asks for the run on all random bits. For a
  deterministic program these runs are all the same. No probability appears in any proof.
- Time `m · 2^{O(√(log Δ))} · log n` means at most `K · (m · 2 ^ (C · ⌊√⌊log₂ Δ⌋⌋) · ⌊log₂ n⌋ + 1)`
  steps for constants `C` and `K`. The floors change only the constants. The `+ 1` is the
  constant work of every run, also for a graph with no edges. The proof gives `C = 14`.
- A `μ`-coloring uses the colors `1, …, μ`. The paper's set of colors `C` with `|C| = μ` is read as
  `{1, …, μ}`, as its Section 5.1 does ("by relabeling the colors, we can assume that
  `C = [μ]`").

## The machine model

The machine is the word RAM of the package [WordRAM](https://github.com/mahdi-jfri/WordRam)
(`WordRAM/Model.lean`, pinned in [`lakefile.toml`](lakefile.toml)). A program is a list of
procedures. Every operation on words costs one step, whatever the values are, and a call costs as
much as a frame of constant size. Vertex and edge names are words, as in the standard word RAM.
The package also provides the program logic, the proof tactics and the linking of programs that
the proofs use.

Words have `⌊log₂ N⌋ + 1 + c` bits (`linearWordSize c`, `WordRAM/Space.lean`), where `N` is the
length of the input plus its largest number plus two. So words have `Θ(log N)` bits.

## Space

Theorem 1.1 bounds only the time. The paper bounds the space of its data structures in the text
of Section 8: each map and set "can be implemented with `O(m)` space", and it keeps the sets
`miss_χ(u) ∩ C[deg_G(u) + 1]` in place of `miss_χ(u)` so that the space and the initialization time
are `Õ(m)` and not `Ω(Δn)`. The statement bounds the space of the whole run by `O(n + m)`, in the
same form as Theorem 1.1 of the earlier paper's formalization. Without such a bound, a program
could keep the maps of Section 8 in tables indexed by a vertex and a color, since the memory of
the model starts at zero, and the balanced search trees of the paper would not be needed. The
bound has an `n` because isolated vertices are allowed: the sets
`miss_χ(u) ∩ C[deg_G(u) + 1]` have between `n` and `2m + n` elements in all.

The bound uses the two definitions of `WordRAM/Space.lean`. At the word size `linearWordSize c`, a
run can address at most `2^{c+1} · N` cells, and `N ≤ n + 3m + 4`. The program has no recursion
(`WordRAM.Program.IsNonRecursive`), so its call stack holds at most one frame of each procedure.
The programs of the proofs are written with recursion (the Euler partition and `Extend-Coloring`),
each guarded by a counter that halves on every call, and WordRAM compiles them into programs
without it (`WordRAM/Derec/`).

The paper does not discuss the space of the whole algorithm, so the programs take a few steps
that the paper does not spell out:

- **Subproblems have no `n` term.** The Euler partition (Section 4.1) and `Extend-Coloring`
  (Section 7) recurse on subgraphs on the same vertex set. Each subproblem is built and solved in
  time that depends on its own number of edges, not on `n`: arrays indexed by vertex are read
  where they are zero, and scans go over the ends of the edges, never over all vertices.
- **Memory is given back.** Every scratch block comes from the caller zeroed and goes back
  zeroed. `Extend-Coloring` keeps its subproblems in one pool of `O(m)` words that it splits like
  a stack. The largest subproblem reuses the data structures of its parent, and each of the
  others has at most half of the parent's edges. So the memory in use stays `O(n + m)` along the
  whole recursion, not `O(η n)` per level.
- **Section 5.4.** Each iteration of `Sparsify-Types` needs only the sizes of the collections
  `Û_k` and `𝒰_{i,i'} \ ℬ_{k*}` to choose `k*` and `(i*, i'*)`. The program counts each by a pass
  over `𝒰` (`η` passes for the `Û_k`, about `2η²` for the pairs), with `O(1)` extra words, and
  builds only the batch it flips. These passes cost what the paper's analysis of Section 5.4
  charges, so each iteration still takes `O(m η² log μ)` time.

## The dictionary

Section 8 keeps the maps of the earlier paper's data structures (its Section 9) in balanced
binary search trees instead of hash maps, so that every operation is deterministic and takes
`O(log μ)` time. The formalization of the earlier paper keeps all of these structures in arrays,
except the maps `φ_u` (color to edge) and `ψ_u` (color to u-fan), which it reaches through one
dictionary with the keys `(4u, c)` and `(4u + 1, c)`. Its proofs treat the dictionary as an oracle
(`Vizing.DS9.rdictOracle`), so that any dictionary that meets the oracle's contract can be used.

This library supplies a deterministic one (`VizingDet/DS/Dict/`, `VizingDet/DS/BST/`): one AVL
tree for each key prefix (that is, for each vertex and map), keyed by the color, with the roots in
an array indexed by the prefix. A tree holds at most `Δ + 2` keys, so each operation takes
`O(log Δ)` steps. One global tree keyed by pairs would take `O(log m)` steps per operation and add
a factor `log n` to the bound. Two facts make the trees per prefix work, and the oracle model of
the package VizingNearLinear states both as optional bounds:

- **Colors.** With the color bound `κ = Δ + 1`, the oracle accepts an insertion only of a key
  whose color is at most `κ`. So each tree holds at most `κ + 1` keys.
- **Prefixes.** With the key bound `B = 4n`, the oracle accepts an insertion only of a key whose
  prefix is below `B`. So the array of roots needs one entry for each prefix below the capacity of
  the dictionary, which is `O(n + m)`. Memory starts at zero, so the run opens the dictionary once
  and never clears the array, which would take `O(n + m)` time.

The trees have no recursion. The run opens the dictionary once, and each phase that builds its
structures on it removes its keys before it returns, so two phases never hold keys at the same
time. The cost of a run is the cost of its oracle calls, each counted as one step, plus
`O(log Δ)` for each call (`VizingDet.Dict.detDictMod_combine_entry`).

## Cited results

The paper builds on the earlier paper of the same authors, *Vizing's Theorem in Near-Linear
Time* (arXiv:2410.05240v3), cited as [ABBC2025]. Its formalization is the package
[VizingNearLinear](https://github.com/mahdi-jfri/VizingNearLinear), library `Vizing`, which this
library imports. Every result of another work that the proofs use is proved, in that package
or here:

- Lemma 3.3, which is [ABBC2025, Lemma 6.2] (`Construct-U-Fans`): `Vizing.lemma_6_2` and its
  program in `Vizing/Sec7Prog/`, here with the deterministic dictionary above
  (`VizingDet.lemma_3_3`);
- Lemma 3.4, which is [ABBC2025, Lemma 5.4], for the u-fans of this paper, whose two leaves may
  have different colors (`VizingDet.lemma_3_4`);
- the Euler partition [Gabow et al. 1985, Sinnamon 2019] (`Vizing/Graph/EulerModel.lean`);
- the activation of u-fans of [ABBC2025, Algorithm 8], which `Color-Small` uses
  (`Vizing.EdgeGraph.activateUFansK`);
- balanced binary search trees, with `O(log s)` time per operation on `s` keys (proved here, in
  `VizingDet/DS/BST/`).

## The paper's results

| Paper | Lean | File |
| --- | --- | --- |
| Lemma 3.3 | `VizingDet.lemma_3_3` | `VizingDet/Coloring/ConstructUFans.lean` |
| Lemma 3.4 | `VizingDet.lemma_3_4` | `VizingDet/Coloring/Flip.lean` |
| Claim 3.5 | `VizingDet.claim_3_5` | `VizingDet/Coloring/Queries.lean` |
| Lemma 4.1 | `VizingDet.lemma_4_1` | `VizingDet/Amplify/Sparsify.lean` |
| Lemma 4.2 | `VizingDet.lemma_4_2` | `VizingDet/ColorSmall/Main.lean` |
| Lemma 4.3 | `VizingDet.lemma_4_3` | `VizingDet/Main/Extend.lean` |
| Corollary 4.4 | `VizingDet.corollary_4_4` | `VizingDet/Main/Cor44.lean` |
| Claims 5.1, 5.2, 5.4, 5.6 | `VizingDet.claim_5_1`, `claim_5_2`, `claim_5_4`, `claim_5_6` | `VizingDet/Amplify/` |
| Lemmas 5.3 and 5.5, Corollary 5.7 | `VizingDet.lemma_5_3`, `lemma_5_5`, `corollary_5_7` | `VizingDet/Amplify/` |
| Claim 7.1 | `VizingDet.claim_7_1` | `VizingDet/Main/Subproblem.lean` |
| Theorem 1.1 | `VizingDet.theorem_1_1` | `VizingDet/Final/Assembly.lean` |

These are statements about models: Lean functions that follow the paper's algorithms step by
step, with the paper's count of time. The programs of `VizingDet/Prog/` are proved to meet the
conclusions of these lemmas, at a cost that is a constant times the model's count. The theorem
is about the programs.

## Where the proof departs from the paper

The statement is the paper's, read as above. The proofs follow the
paper. Where a statement, an algorithm or a step of a proof is wrong as written, the proofs make
the smallest change that repairs it, and [`corrections/paper.md`](corrections/paper.md) gives each
one with the Lean names that prove it. It has 12 entries:

- 2 statements that are false as written: Claim 3.5 (it needs `deg(x) + 1 ≤ μ`) and Lemma 5.3
  (`Û` grows by at least `|𝒱|`, not exactly `|𝒱|`). Their corrected forms are enough for the
  proofs.
- 5 steps of algorithms that fail as written: the Euler partition, which cannot always give halves
  of maximum degree `⌈Δ/2⌉`, Algorithm 2 (`Compute-Paths`) on u-fans of both orientations, the
  activation step of `Color-Small`, `Extend-Coloring` on subproblems without u-fans, and the
  separability check of `Insert_𝒰`.
- 3 steps of proofs that do not follow as written (Lemma 3.3, Corollary 4.4 and Lemma 5.5), and
  2 steps that fail in a trivial case (Algorithms 1 and 2).

None of them changes the theorem.

Besides these corrections, the proofs make a few choices that the paper leaves open:

- **The dictionary** and **the space**, as described above.
- **The colors of a subproblem.** `Extend-Coloring` gives subproblem `k` the colors
  `1, …, |𝒞_k|`, by the map that keeps the order of `𝒞_k`, and maps them back when the
  subproblem returns.
- **`η`.** Corollary 4.4 takes `η = 10 · ⌈2^{√(log₂ Δ)}⌉`. The program computes the integer
  `η = 10 · 2^{⌊√⌊log₂ Δ⌋⌋ + 1}`, which is between `10 · 2^{√(log₂ Δ)}` and
  `20 · 2^{√(log₂ Δ)}` (`VizingDet.cor44Eta_ge_ten_mul_two_rpow` and
  `VizingDet.cor44Eta_le_twenty_mul_two_rpow`). The proof uses only these two bounds.
- **No sorting in Section 8.** The input already names the vertices `0, …, n − 1`, so the
  preprocessing step of Section 8 that sorts them is not needed.

## Layout

| Path | Contents |
| --- | --- |
| `VizingDet/Statement` | the statement of Theorem 1.1 |
| `VizingDet/Coloring` | u-fans (Definition 3.1), separable collections, flips, Lemmas 3.3 and 3.4, Claim 3.5 |
| `VizingDet/Amplify` | `Sparsify-Types` (Section 5) and Lemma 4.1 |
| `VizingDet/ColorSmall` | `Color-Small` (Section 6) and Lemma 4.2 |
| `VizingDet/Main` | `Extend-Coloring` (Section 7) and Lemma 4.3, Corollary 4.4, the Euler partition recursion (Section 4.1) |
| `VizingDet/Sec8` | the data structures of Section 8, as programs |
| `VizingDet/DS` | the AVL trees and the deterministic dictionary |
| `VizingDet/Prog` | the programs of Sections 4 to 7 and their proofs |
| `VizingDet/Final` | the program of Theorem 1.1, its compilation without recursion, and the theorem |
| `VizingDet/Checks` | the axiom check, and checks of the definitions on small examples |
| `VizingDet/Comparator/Challenge.lean` | the statement, for comparator, with only Mathlib imports |
| `VizingDet/Comparator/Solution.lean` | the theorem |
| `corrections` | the corrections to the paper |
| `paper` | the corrected copy of the paper, from its LaTeX source |

The docstrings cite the paper by section and result number. Some also give lines of a file of the
paper's LaTeX source, such as `amplify.tex:191`. These are lines of the source of version 2 on
arXiv. The corrected copy in `paper/` adds text to these files, so its line numbers differ.

## Build

The build uses Lean `v4.35.0` and Mathlib `56a0058`. To download Mathlib's prebuilt files and
build, run from the repository root:

```sh
lake exe cache get
lake build
```

The build prints two warnings from WordRAM and one expected `sorry` warning, for the statement of
`VizingDet/Comparator/Challenge.lean`.

The corrected copy of the paper is built by `paper/build.sh`, with `pdflatex` and `bibtex`.

## Checking

The build above also builds `VizingDet/Checks/Axioms.lean`, which fails unless every declaration of
the library uses only `propext`, `Classical.choice` and `Quot.sound`.

[`comparator.json`](comparator.json) sets up [comparator](https://github.com/leanprover/comparator)
for `VizingDet/Comparator/Challenge.lean` and `VizingDet/Comparator/Solution.lean`. Comparator
checks that the theorem of the solution has the statement of the challenge, that every definition
the statement uses is the same in both, and that the proof uses only the three axioms. It also
checks the proofs again with the independent kernel `nanoda`. Lean `v4.35.0` includes comparator as
`lake comparator`, which needs [bubblewrap](https://github.com/containers/bubblewrap) (`bwrap`).
`nanoda_bin` is in the `bin` directory of the Lean toolchain. After the build above, run:

```sh
PATH="$(dirname "$(elan which lean)"):$PATH" lake comparator
```

Comparator writes the export of the solution to the temporary directory. If `/tmp` is small,
point `TMPDIR` to a directory with enough space. We have run comparator with this configuration
and the default stack size, and it accepts the solution: both nanoda and Lean's own kernel accept
it.

The paper is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), and so is
the corrected copy in `paper/`. The rest of this repository is licensed under
[Apache-2.0](LICENSE).
