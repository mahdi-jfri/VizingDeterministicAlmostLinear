# Corrections to *Vizing's Theorem in Deterministic Almost-Linear Time*

S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in
Deterministic Almost-Linear Time*, [arXiv:2510.12619v2](https://arxiv.org/abs/2510.12619v2).

The corrected copy of the paper is `paper/vizing-deterministic-almost-linear-corrected.pdf` in this
repository. Each correction there has a note marked F1, F2, …, in the order of the text, and the
entries below are in the same order.

## 1. Lemma 3.3, extending the coloring

**Kind.** Proof gap.

**Where.** Section 3.3, Lemma 3.3, item 1 (citing [ABBC2025, Lemma 6.2]), read with the definition
of "extending `χ` to `U`" in Section 3.1.

**What is wrong.** Section 3.1 defines "extending `χ` to `U`" to mean modifying `χ` so that every
edge in `U` becomes colored without creating any new uncolored edges. Item 1 of Lemma 3.3 states
that the deterministic algorithm of [ABBC2025, Lemma 6.2] (`Construct-U-Fans`) either "extends the
coloring to `Ω(λ)` uncolored edges" or modifies `χ` to obtain a separable collection of `Ω(λ)`
u-fans. However, `Construct-U-Fans` can uncolor edges that were colored: its procedure
`Update-Path` uncolors edges on Vizing chains [ABBC2025, Section 7], and shifting a Vizing fan
colors one edge of the fan and uncolors another. So the set of uncolored edges can change rather
than shrink. Thus the strict reading of "extending" from
Section 3.1 does not follow from [ABBC2025, Lemma 6.2].

**Fix.** State item 1 of Lemma 3.3 in terms of the number of uncolored edges: the algorithm
modifies `χ` into a partial `(Δ + 1)`-coloring `χ'` that never increases the number of uncolored
edges, and either decreases that count by at least `Ω(λ)` (explicitly, at least `λ / 18`) or
produces a separable collection of at least `Ω(λ)` (explicitly, at least `λ / 18`) u-fans. This is
what [ABBC2025, Lemma 6.2] proves, and Corollary 4.4 (the only caller of Lemma 3.3) uses only the
count of remaining uncolored edges. Corollary 4.4 and Theorem 1.1 are unchanged.

**Lean.** `VizingDet.lemma_3_3` and `VizingDet.lemma_3_3_all` in
`VizingDet/Coloring/ConstructUFans.lean` (derived from `Vizing.EdgeGraph.lemma_6_2` in
`Vizing/ConstructUFans/Main.lean` of the package VizingNearLinear), `VizingDet.ConstructUFansRelPost`
in `VizingDet/Main/Cor44Rel.lean`, and `VizingDet.Prog.cor44CufPhase_omeets` in
`VizingDet/Prog/Main/Cor44CufPhase.lean`.

## 2. Algorithm 1, a path of length zero

**Kind.** Degenerate case.

**Where.** Section 3.4, Algorithm 1 (`Flip-Path(P)`), lines 3–6, and Lemma 3.4.

**What is wrong.** Let `P` be a maximal `{α, β}`-alternating path with endpoints `x` and `y`. For
each `z ∈ {x, y}`, line 4 checks whether "there exists `f ∈ 𝒰` such that `c_f(z) ∈ {α, β}`" and
lines 5–6 replace `c_f(z)` by the other color in `{α, β}`. When `|P| = 0`, the path consists of a
single vertex `x = y` at which both `α` and `β` are missing. By Definition 3.2, two distinct u-fans
`f_1, f_2 ∈ 𝒰` can then contain `x` with `c_{f_1}(x) = α` and `c_{f_2}(x) = β`. Updating only one
of them (say setting `c_{f_1}(x) ← β` while leaving `c_{f_2}(x) = β`) gives both u-fans the color
`β` at `x`, violating condition 2 of Definition 3.2 (separability) and falsifying Lemma 3.4. For a
minimal counterexample, take two edge-disjoint u-fans `f_1 = (x, v_1, w_1, α, γ, γ)` and
`f_2 = (x, v_2, w_2, β, δ, δ)` centered at `x` with `α, β ∈ miss_χ(x)`, and call `Flip-Path(P)` on
the length-`0` `{α, β}`-path `P` at `x`.

**Fix.** Treat `{x, y}` as a set (visiting `x` once when `x = y`), and at each distinct endpoint
`z ∈ {x, y}`, simultaneously swap `α` and `β` in `c_f(z)` for every u-fan `f ∈ 𝒰` with
`c_f(z) ∈ {α, β}`. When `|P| ≥ 1`, only one of `α, β` is missing at each endpoint, so by
separability at most one u-fan is updated at `x` and at most one at `y`. When `|P| = 0`, at most
two u-fans have `c_f(x) ∈ {α, β}` (one with `α` and one with `β`), and swapping both preserves
condition 2 of Definition 3.2. In both cases, at most two u-fans are modified (and hence at most
two are damaged), so Lemma 3.4 and all later results hold unchanged.

**Lean.** `VizingDet.flipUFan3`, `VizingDet.flipCollection`, `VizingDet.flip`, and
`VizingDet.lemma_3_4` in `VizingDet/Coloring/Flip.lean`; `VizingDet.Sec8.u3SwapColorsAt` and
`VizingDet.Sec8.u3SwapColorsAt_omeets` in `VizingDet/Sec8/UFan3Update.lean`; and
`VizingDet.Sec8.flipPath3` and `VizingDet.Sec8.flipPath3_omeets` in `VizingDet/Sec8/FlipPath.lean`.

## 3. Claim 3.5, a missing color outside `C_𝒰(u)`

**Kind.** Statement mistake.

**Where.** Section 3.5, Claim 3.5 (and the footnote on `Missing-Color_𝒰(x)` immediately above it),
and Section 8 ("Implementing a Separable Collection", claiming `C̄_𝒰(u) ≠ ∅`).

**What is wrong.** Claim 3.5 states that for any partial `μ`-coloring `χ`, any separable collection
`𝒰`, and any vertex `x ∈ V`, the set `miss_χ(x) \ C_𝒰(x)` is non-empty. Its proof uses the
inequality `|miss_χ(x)| ≥ d + 1`, where `d` is the number of uncolored edges incident on `x`. If
`x` has `c` colored incident edges, then `c + d = deg_G(x)` and
`|miss_χ(x)| = μ - c = μ - deg_G(x) + d`, which is at least `d + 1` only when `deg_G(x) + 1 ≤ μ`.
When `μ ≤ deg_G(x)` (which occurs in recursive subproblems of `Extend-Coloring` in Section 7, where
`|𝒞_k|` can be smaller than vertex degrees), Claim 3.5 fails. For a minimal counterexample, take
`μ = 2` and a `5`-vertex star with center `u`, four uncolored edges `(u, v_1), (u, v_2), (u, v_3),
(u, v_4)`, and `𝒰 = {f_1, f_2}` where `f_1 = (u, v_1, v_2, 1, 2, 2)` and
`f_2 = (u, v_3, v_4, 2, 1, 1)`. The collection `𝒰` is separable, yet `miss_χ(u) = {1, 2} = C_𝒰(u)`,
so `miss_χ(u) \ C_𝒰(u) = ∅` and `C̄_𝒰(u) = ∅`.

**Fix.** Add the hypothesis `deg_G(x) + 1 ≤ μ` to Claim 3.5 (and to the claim `C̄_𝒰(u) ≠ ∅` in
Section 8). Under `deg_G(x) + 1 ≤ μ`, the proof's inequality `|miss_χ(x)| ≥ d + 1` holds (and in
fact `|miss_χ(x) ∩ C[deg_G(x) + 1]| ≥ d + 1`), while separability gives `|C_𝒰(x)| ≤ d`, so both
`miss_χ(x) \ C_𝒰(x)` and `C̄_𝒰(x)` are non-empty. In the whole algorithm, only `Construct-U-Fans`
(Lemma 3.3) queries `Missing-Color_𝒰`, and it runs with `μ = Δ + 1`, where
`deg_G(x) + 1 ≤ Δ + 1 = μ` holds at every vertex. The subroutines of Sections 5, 6, and 7
(`Sparsify-Types`, `Color-Small`, and `Extend-Coloring`) never call `Missing-Color_𝒰`, so their
data structures omit `C̄_𝒰(u)` and need no degree bound on `μ`. No later result changes.

**Lean.** `VizingDet.claim_3_5`, `VizingDet.claim_3_5_maxDeg`, and
`VizingDet.claim_3_5_inter_deg_succ` in `VizingDet/Coloring/Queries.lean`; and
`VizingDet.Sec8.subColoringDS` (`VizingDet/Sec8/SubColoringDef.lean`) and `VizingDet.Sec8.ufan3DS`
(`VizingDet/Sec8/UFan3Def.lean`), which serve Sections 5–7 without `C̄_𝒰(u)`.

## 4. Corollary 4.4, the time of Lemma 3.3

**Kind.** Proof gap.

**Where.** Section 4.1, proof of Corollary 4.4.

**What is wrong.** The proof applies Lemma 3.3 to a partial `(Δ + 1)`-coloring with
`λ = O(m / Δ)` uncolored edges and says that this takes `O(m)` time. Lemma 3.3 itself runs in
`O((m + Δλ) log Δ)` time because of the `O(log Δ)` balanced-tree overhead per operation (Section 8).
For `λ = O(m / Δ)`, Lemma 3.3 takes `O(m log Δ)` time, not `O(m)`.

**Fix.** Replace `O(m)` by `O(m log Δ)` for each call to Lemma 3.3. In each iteration of
Corollary 4.4, Lemma 4.3 (`Extend-Coloring`) is called with `η = 10 · ⌈2^{√(log₂ Δ)}⌉` and runs in
`O(m · 2^{4 √(log₂ Δ)} log² Δ)` time. Because `log Δ ≤ log² Δ` for all `Δ ≥ 2`, the `O(m log Δ)`
cost of Lemma 3.3 is absorbed into the per-iteration bound
`O(m · 2^{4 √(log₂ Δ)} log² Δ) ≤ O(m · 2^{6 √(log₂ Δ)})`. Across
`O(100^{√(log₂ Δ)} log λ) = O(2^{7 √(log₂ Δ)} log n)` iterations, Corollary 4.4's
`O(m · 2^{13 √(log₂ Δ)} log n)` bound and Theorem 1.1 are unchanged.

**Lean.** `VizingDet.cor44Round_spec` in `VizingDet/Main/Cor44Rel.lean`, `VizingDet.corollary_4_4`
in `VizingDet/Main/Cor44.lean`, `VizingDet.Prog.cor44Prog` and `VizingDet.Prog.cor44Prog_omeets` in
`VizingDet/Prog/Main/Cor44LoopProg.lean`, and `VizingDet.theorem_1_1_of_cor44` in
`VizingDet/Final/Theorem11OfCallees.lean` (absorbing the `O(log Δ)` dictionary factor via
`VizingDet.natLog2_succ_add_one_le_six_mul_two_pow_sqrt` in `VizingDet/Main/Arith.lean`).

## 5. The Euler partition, the degree bound

**Kind.** Algorithm mistake.

**Where.** Section 4.1, proof of Theorem 1.1.

**What is wrong.** The proof claims that an Euler partition splits a general graph `G` of maximum
degree `Δ` into two edge-disjoint subgraphs `G_1` and `G_2` on the same vertex set with
`Δ(G_i) ≤ ⌈Δ / 2⌉`, and gives no base case for the recursion. The degree bound `⌈Δ / 2⌉` is false
for non-bipartite graphs. For a minimal counterexample, take the triangle `G = K_3` (`Δ = 2`,
`m = 3`): any partition of its `3` edges into `G_1` and `G_2` places at least `2` edges in one
subgraph, and any `2` edges of `K_3` share a vertex, so `max(Δ(G_1), Δ(G_2)) = 2 > 1 = ⌈2 / 2⌉`.
More generally, no partition of a `2k`-regular graph with an odd number of edges (such as
`K_{2k+1}` for odd `k`) satisfies `Δ(G_i) ≤ k`, because forcing every vertex to have degree `k` in
each half would make `m = 2 |E(G_1)|` even. Moreover, under the true Euler-partition bound
`⌊Δ / 2⌋ + 1`, the maximum degree does not decrease at `Δ = 2` (`⌊2 / 2⌋ + 1 = 2`), so the
recursion needs a base case.

**Fix.** Use the true Euler-partition bound `Δ(G_i) ≤ ⌊Δ / 2⌋ + 1` whenever `Δ > 0`, and stop the
recursion at the base case `Δ(H) ≤ 2`, where `H` is a disjoint union of paths and cycles and can be
`(Δ(H) + 1)`-edge colored directly in `O(m(H) + 1)` time. For `Δ(H) ≥ 3`, split `H` into
edge-disjoint subgraphs `G_1` and `G_2` with `Δ(G_i) ≤ ⌊Δ(H) / 2⌋ + 1 < Δ(H)` and recurse on each
half. Combining their `(Δ(G_i) + 1)`-colorings uses
`K = Δ(G_1) + Δ(G_2) + 2 ≤ 2 ⌊Δ(H) / 2⌋ + 4 ≤ Δ(H) + 4` colors (instead of `Δ(H) + 3`). Uncolor
the `s = K - (Δ(H) + 1) ≤ 3` smallest color classes (instead of `2`), which contain at most
`s · m(H) / K ≤ 3 m(H) / Δ(H) = O(m(H) / Δ(H))` edges (using `K ≥ Δ(H) + 2 > Δ(H)` since
`Δ(G_1) + Δ(G_2) ≥ Δ(H)`), and recolor them with Corollary 4.4. At depth `i`, the degree upper
bound `Δ̂_i = ⌊(Δ - 2) / 2^i⌋ + 2` reaches `2` in `⌊log₂(Δ - 2)⌋ + 1 ≤ ⌈log₂ Δ⌉ = O(log Δ)`
levels. Thus the recursion depth stays `O(log Δ)` and Theorem 1.1 holds with the same
`O(m · 2^{14 √(log₂ Δ)} log n)` time bound.

**Lean.** Counterexamples `Vizing.not_exists_ceil_half_partition_K3` and
`Vizing.not_exists_ceil_half_partition_of_even_regular_odd_edges` in `Vizing/Graph/Subgraph.lean`,
partition bound `Vizing.eulerPartitionModel_spec` in `Vizing/Graph/EulerModel.lean`, and depth
bounds `Vizing.deltaHat` and `Vizing.eulerExactDepth` in `Vizing/Final/EulerColorArith.lean`
(package VizingNearLinear); recursion lemmas `VizingDet.combine_uncolor_cor44_pre` and
`VizingDet.detEulerNode_step_rel` in `VizingDet/Main/Theorem11Rel.lean`; model
`VizingDet.detEulerColor` and `VizingDet.theorem_1_1_model` in `VizingDet/Main/Theorem11.lean`; and
program `VizingDet.Prog.detEulerColorProg` and `VizingDet.Prog.detEulerColorProg_omeets` in
`VizingDet/Prog/Main/DetEulerColorProg.lean`.

## 6. Algorithm 2 and Claim 5.1, u-fans of both orientations

**Kind.** Algorithm mistake.

**Where.** Section 5.1, Algorithm 2 (`Compute-Paths(f, k)`), lines 2–7, and Claim 5.1.

**What is wrong.** Because `C_i × C_{i'}` denotes the set of unordered color pairs
`{{α, β} | α ∈ C_i, β ∈ C_{i'}}`, the set `𝒰_{i,i'} \ Û` (with `i ≠ i'`) contains u-fans of both
orientations: those with center color in `C_i` and leaf color in `C_{i'}`, and those with center
color in `C_{i'}` and leaf color in `C_i`. Algorithm 2 assigns target blocks `ℓ` and `ℓ'` by vertex
role (sending the center's block to `ℓ` and the leaves' block to `ℓ'`), so u-fans of opposite
orientations in `𝒰_{i,i'} \ Û` pair the same source block with two different target blocks in
`{2k - 1, 2k}`. This falsifies Claim 5.1 and breaks simultaneous flipping in Algorithm 3
(`Modify-Types`). For a minimal counterexample, take `η ≥ 3`, `k = 1`, `i = 3`, `i' = 5`, and
colors `a = C_1(1)`, `b = C_2(1)`, `c = C_3(1)`, `d = C_5(1)`. Take two vertex-disjoint u-fans
`f = (u, v, w, c, d, d)` and `f' = (u', v', w', d, c, c)` in `𝒰_{3,5} \ Û`, together with two fresh
vertices `x, y` and colored edges `χ(u, x) = a`, `χ(v', x) = b`, and `χ(x, y) = c` (with
`a, b ∈ miss_χ(y)`). Algorithm 2 sets `ℓ = 1, ℓ' = 2` for both `f` and `f'`, emitting the
`{a, c}`-path `P_u = ((u, x), (x, y))` for `f` and the `{b, c}`-path `P_{v'} = ((v', x), (x, y))`
for `f'`. These two paths share the edge `(x, y)` and are not the same, falsifying Claim 5.1.
Moreover, flipping `P_u` and then `P_{v'}` gives both `(u, x)` and `(v', x)` the color `c`,
producing an improper coloring.

**Fix.** In Algorithm 2, assign target blocks from the ordered pair of blocks
`(i_min, i_max) := (min(i, i'), max(i, i'))` rather than by vertex role. Set
`(ℓ_min, ℓ_max) ← (2k - 1, 2k)`, and if `i_min = 2k` or `i_max = 2k - 1`, swap them to
`(ℓ_min, ℓ_max) ← (2k, 2k - 1)`. Then set `(ℓ, ℓ') ← (ℓ_min, ℓ_max)` if `i < i'`, and
`(ℓ, ℓ') ← (ℓ_max, ℓ_min)` if `i > i'` (omitting the path for any side whose source block equals
its target block). Now every u-fan in `𝒰_{i,i'} \ Û`, regardless of orientation, pairs
colors in `C_{i_min}` only with `C_{ℓ_min}` and colors in `C_{i_max}` only with `C_{ℓ_max}`. For
any two paths `P ∈ 𝒫_k(f)` and `P' ∈ 𝒫_k(f')` with `f, f' ∈ 𝒰_{i,i'} \ Û`, their two-color pairs
are either equal (so `P` and `P'` are equal or edge-disjoint) or disjoint (so `P` and `P'` are
edge-disjoint). Thus Claim 5.1 holds, Algorithm 3's flips commute and make every u-fan in `𝒱`
aligned in `C_{2k - 1} × C_{2k}`, and every social u-fan still hits the same set of `k`-relevant
color pairs, leaving Lemma 5.3, Claim 5.6, and Section 5.4 unchanged.

**Lean.** `VizingDet.targetBlocksOrdered`, `VizingDet.targetBlocks`, and `VizingDet.computePaths`
in `VizingDet/Amplify/Defs.lean`; `VizingDet.claim_5_1`, `VizingDet.claim_5_1_strong`, and
`VizingDet.modifyBatch_eq_of_toFinset_eq` in `VizingDet/Amplify/Claim51.lean`; and
`VizingDet.Prog.spModifyBatch` and `VizingDet.Prog.spModifyBatch_omeets` in
`VizingDet/Prog/Sparsify/ModifyBatch.lean`.

## 7. Algorithm 2, a block that is already the target

**Kind.** Degenerate case.

**Where.** Section 5.1, Algorithm 2 (`Compute-Paths(f, k)`), lines 3–7, and the paragraph
immediately preceding Algorithm 2.

**What is wrong.** Let `f = (u, v, w, C_i(j), C_{i'}(j'), C_{i'}(j'))` be a non-social u-fan
(`i ≠ i'` and `{i, i'} ≠ {2k - 1, 2k}`). If one of `i` or `i'` already lies in `{2k - 1, 2k}`, then
lines 3–5 set `ℓ = i` (when `i ∈ {2k - 1, 2k}`) or `ℓ' = i'` (when `i' ∈ {2k - 1, 2k}`). Lines 6–7
then define `P_u` to be the `{C_ℓ(j), C_i(j)}`-alternating path starting at `u`, or `P_v, P_w` to
be the `{C_{ℓ'}(j'), C_{i'}(j')}`-alternating paths starting at `v` and `w`. When `ℓ = i` (for
example, `k = 1`, `i = 1`, `i' = 3`, which gives `ℓ = 1 = i`), the two colors `C_ℓ(j)` and `C_i(j)`
are identical. An alternating path requires two distinct colors, and passing a single-color pair
`{c, c}` to Algorithm 1 (`Flip-Path`) leaves line 5 (`Let c' ∈ {c, c} \ {c}`) undefined.

**Fix.** In Algorithm 2, emit `P_u` only when `ℓ ≠ i`, and emit `P_v` and `P_w` only when
`ℓ' ≠ i'`. When `ℓ = i` (respectively `ℓ' = i'`), the color assigned to `u` (respectively `v` and
`w`) already belongs to `C_ℓ ⊆ 𝒞_k` (respectively `C_{ℓ'} ⊆ 𝒞_k`). Together with the orientation fix
for Algorithm 2 and Claim 5.1, no path emitted for any other u-fan in the same batch
`𝒱 ⊆ 𝒰_{i,i'} \ Û` uses a color from that block, so that vertex keeps its color in `𝒞_k` without
any flip, and after `Modify-Types(𝒱, k)` the u-fan `f` is aligned in `C_{2k - 1} × C_{2k}`. All
later results in Section 5 stand (together with the orientation fix for Algorithm 2 and Claim 5.1).

**Lean.** `VizingDet.computePaths` in `VizingDet/Amplify/Defs.lean`,
`VizingDet.mem_computePaths_spec` in `VizingDet/Amplify/Claim51.lean`, and
`VizingDet.Prog.spModifyVertex` and `VizingDet.Prog.spModifyBatch` in
`VizingDet/Prog/Sparsify/ModifyBatch.lean`.

## 8. Lemma 5.3, the growth of `Û`

**Kind.** Statement mistake.

**Where.** Section 5.3, Lemma 5.3 and its proof.

**What is wrong.** Lemma 5.3 states that during an iteration of Algorithm 4 (`Sparsify-Types`)
calling `Modify-Types(𝒱, k*)` (and removing damaged u-fans), "the size of `Û` increases by `|𝒱|`"
(exact equality `|Û'| = |Û| + |𝒱|`). This is false because `k*`-goodness only prevents the flips
from changing any u-fan already in `Û`. A flipped path can still end at a non-social u-fan
`g ∈ 𝒰 \ (Û ∪ 𝒱)` and turn `g` into a social u-fan, so `|Û|` can grow by more than `|𝒱|`. For a
minimal counterexample, take `η ≥ 3`, `k* = 1`, and a batch `𝒱 = {f}` with
`f = (u, v, w, C_3(1), C_5(1), C_5(1))`, together with a vertex-disjoint non-social u-fan
`g = (u', v', w', C_3(1), C_2(1), C_2(1)) ∈ 𝒰 \ Û`. Suppose the graph has a single colored edge
`(u, u')` of color `C_1(1)` (with `C_3(1)` missing at both `u` and `u'`), so the
`{C_1(1), C_3(1)}`-alternating path `P_u` from `u` is `((u, u'))` and ends at `u'`, while `P_v` and
`P_w` meet no other u-fans. Then `f` is `1`-good (no u-fan in `Û` is touched), and flipping `P_u`
sets `c_g(u') ← C_1(1)`, turning `g` into the valid aligned (hence social) u-fan
`(u', v', w', C_1(1), C_2(1), C_2(1))` of type `{C_1(1), C_2(1)} ∈ C_1 × C_2`. Both `f` and `g`
enter `Û`, so `|Û|` increases by `2 > 1 = |𝒱|`.

**Fix.** Change Lemma 5.3 to say that `|Û|` increases by at least `|𝒱|` (that is,
`|Û'| ≥ |Û| + |𝒱|`), while `|𝒰|` decreases by at most `3 |𝒱|`. The proof already establishes both
inequalities: no u-fan in `Û` is modified, every u-fan in `𝒱` becomes a valid aligned u-fan
(entering `Û'`), and each of the at most `3 |𝒱|` paths in `𝒫_{k*}(𝒱)` modifies at most one u-fan
outside `𝒱`. Claim 5.4's invariant `|𝒰| + 3 |Û| ≥ 3λ / 5` needs only `|Û'| - |Û| ≥ |𝒱|` and
`|𝒰| - |𝒰'| ≤ 3 |𝒱|`, and Corollary 5.7 already states "increases by at least", so Claim 5.4,
Corollary 5.7, and Lemma 4.1 are unchanged.

**Lean.** `VizingDet.lemma_5_3` in `VizingDet/Amplify/Batch.lean`, and `VizingDet.claim_5_4_step`
and `VizingDet.claim_5_4` in `VizingDet/Amplify/Sparsify.lean`.

## 9. Lemma 5.5, the number of pairs

**Kind.** Proof gap.

**Where.** Section 5.3, Lemma 5.5 and its proof (equations (1)–(2)), Corollary 5.7, and Section 5.4
("Implementation of `Sparsify-Types`").

**What is wrong.** The proof of Lemma 5.5 claims that the subsets
`{𝒰_{i,i'}}_{1 ≤ i < i' ≤ η} ∪ {𝒰_{i,i}}_{i ∈ [η]}` partition `𝒰`, concludes that
`𝒰 \ ℬ_{k*} = ⋃_{1 ≤ i < i' ≤ η} (𝒰_{i,i'} \ ℬ_{k*})`, and averages over `η²` pairs to obtain
`|𝒰_{i*,i'*} \ ℬ_{k*}| ≥ (1 / η²) |𝒰 \ ℬ_{k*}| ≥ λ / (4η²)`. There are `2η` color blocks
`C_1, …, C_{2η}`, not `η`, so the indices run over `1 ≤ i < i' ≤ 2η` (as in Algorithm 4, line 4,
and the statement of Lemma 5.5). Section 5.4 makes the same `[η]` slip when listing
`{𝒰_{i,i'} \ ℬ_{k*}}`. There are `C(2η, 2) = η(2η - 1)` pairs with `1 ≤ i < i' ≤ 2η`. Even after
omitting the `η` aligned pairs `(2k - 1, 2k)` (whose u-fans are social and therefore in `ℬ_{k*}`),
there remain `2η(η - 1)` non-aligned pairs, which exceeds `η²` for every `η ≥ 3` (and Lemma 4.1
requires `η ≥ 10`). Thus the factor `1 / η²` in equation (2) does not follow, and distributing
`|𝒰 \ ℬ_{k*}| = λ / 4` evenly across the `2η(η - 1)` non-aligned pairs gives at most
`λ / (8η(η - 1)) < λ / (4η²)` per pair.

**Fix.** Index the partition over `1 ≤ i < i' ≤ 2η` (both in Lemma 5.5 and in Section 5.4). Because
there are `η(2η - 1) ≤ 2η²` pairs with `1 ≤ i < i' ≤ 2η` (and `2η(η - 1) < 2η²` non-aligned pairs),
averaging gives `|𝒰_{i*,i'*} \ ℬ_{k*}| ≥ (1 / (2η²)) |𝒰 \ ℬ_{k*}|`. Combining this with Claim 5.4
(`|𝒰| ≥ λ / 2`) and Claim 5.6 (`|ℬ_{k*}| ≤ 7(λ / 100) + 6η(λ / (100η)) ≤ λ / 4`) yields
`|𝒱| ≥ λ / (8η²)` in Lemma 5.5 and an increase of at least `λ / (8η²)` in Corollary 5.7 (in place
of `λ / (4η²)`). Algorithm 4 stops once `|Û| ≥ λ / 100`, so it executes at most
`⌊8η² / 100⌋ + 1 = O(η²)` iterations. Each iteration still takes `O(m η² log μ)` time over the
`O(η²)` pairs, so Lemma 4.1's `O(m η⁴ log μ)` bound and all later results are unchanged.

**Lean.** `VizingDet.card_orderedBlockPairs_le`, `VizingDet.averaging_max_goodBatch`,
`VizingDet.lemma_5_5`, `VizingDet.corollary_5_7`, `VizingDet.sparsifyLoop_iters_le`, and
`VizingDet.lemma_4_1` in `VizingDet/Amplify/Sparsify.lean`; and `VizingDet.Prog.sparsifyTypesProg`
and `VizingDet.Prog.sparsifyTypesProg_omeets` in `VizingDet/Prog/Sparsify/Main.lean`.

## 10. `Color-Small`, activating the u-fans of one type

**Kind.** Algorithm mistake.

**Where.** Section 6, proof of Lemma 4.2 (`Color-Small`).

**What is wrong.** After finding the most common type `τ* = {α, β}` (which occurs on
`ℓ ≥ |𝒰| / μ²` u-fans), the proof says: "We then activate these u-fans by flipping only alternating
paths with type `τ*`, extending the coloring to `ℓ` uncolored edges in `O(n log μ)` time, and
remove the u-fans whose type changed during this process from `𝒰`." Four errors occur in this step.
First, as in [ABBC2025, Algorithm 8], activating a u-fan `f = (u, v, w, α', β')` flips an
`{α, β}`-alternating path `P_v` (not ending at `u`) and then sets `χ(u, v) ← α'`. That newly
colored edge joins `P_v` with the `{α, β}`-path `P_u` starting at `u`, which can end at a leaf of a
later u-fan of type `τ*`. For a counterexample, take `ℓ` vertex-disjoint u-fans `f_1, …, f_ℓ` of
type `{α, β}` (`c_{f_i}(u_i) = α`, `c_{f_i}(v_i) = c_{f_i}(w_i) = β`), attach an `α`-edge
`(v_1, b_0)` and `2`-edge paths `u_i -β- a_i -α- v_{i+1}` for `1 ≤ i < ℓ` (all auxiliary vertices
distinct), plus an `α`-edge at each `w_i` and a `β`-edge at `u_ℓ`. If the activation processes
`f_1, …, f_ℓ` in order and flips the path from the leaf `v_i` each time (the paper does not say
which leaf it uses), then the path from `v_i` has length `3i - 2`, so the iteration takes `Ω(ℓ²)`
steps on a graph with `O(ℓ)` vertices and edges, instead of `O(n log μ)`. Second, two u-fans of the same type `{α, β}` in a separable collection
need not be vertex-disjoint (one can assign `α` and the other `β` to a shared vertex `x`), which
also allows coloring an edge at `x` to extend a length-`0` path into a previously flipped path.
Third, activating one u-fan of type `τ*` can damage another u-fan of type `τ*` (so one iteration
need not color all `ℓ` edges), and when the flipped path has length `0`, setting `χ(u, v) ← α'`
removes `α'` from `miss_χ(v)` and invalidates any other u-fan `g ∈ 𝒰` with `c_g(v) = α'` without
changing `τ(g)`. Fourth, charging `O(n log μ)` per iteration exceeds the claimed `O(m μ² log μ)`
total time whenever `m ≪ n`, such as on the sparse subgraphs `G_k` at the leaves of
`Extend-Coloring` (Section 7; see `README.md`, "Space").

**Fix.** In each iteration, let `Φ` be the set of u-fans of the most common type `τ* = {α, β}` in
`𝒰`. Because every u-fan has a `2`-element type from the `μ` colors, there are
`C(μ, 2) ≤ μ² / 2` types, so `|Φ| ≥ 2 |𝒰| / μ²`. First, greedily extract a maximal pairwise
vertex-disjoint subset `Φ_0 ⊆ Φ` in `O(|𝒰|)` time. By separability, at most two u-fans of type
`{α, β}` can share any vertex (one assigning `α`, one assigning `β`), so each `f ∈ Φ_0` shares a
vertex with at most `3` other u-fans in `Φ` (at most one per vertex of `f`), giving
`|Φ_0| ≥ |Φ| / 4`. Next, activate `Φ_0` using merge-blocking (the repaired [ABBC2025, Algorithm 8]):
while `Φ_0 ≠ ∅`, pick `f = (u, v, w, α', β') ∈ Φ_0`, walk the maximal `{α, β}`-alternating path
`P_u` from `u` to its far endpoint `z`, choose a leaf `chosen ∈ {v, w} \ {z}` (so the maximal
`{α, β}`-path `P_chosen` from `chosen` does not end at `u`), flip `P_chosen` (ending at `y`), and
set `χ(u, chosen) ← α'`. Remove `f` and any u-fan in `𝒰` invalidated at `y` (or at `chosen` when
`|P_chosen| = 0`) from both `𝒰` and `Φ_0`, and remove any u-fan in `Φ_0` containing `z` from `Φ_0`
only (leaving it in `𝒰`). Because the merged path from `y` to `z` has neither endpoint in `Φ_0`,
every edge of color `α` or `β` is walked at most once in the iteration, giving
`O((m_α + m_β + |𝒰|) log μ) = O(m log μ)` time per iteration with no `n` term. Each activation
removes at most `3` u-fans from `Φ_0` (`f`, at `y`, at `z`) and at most `2` u-fans from `𝒰` (`f`,
and at `y` or `chosen`), so the iteration colors `k ≥ ⌈|Φ_0| / 3⌉ ≥ |𝒰| / (6 μ²)` edges while
reducing `|𝒰|` by at least `k` and at most `2k`. After `μ²` iterations,
`|𝒰| ≤ λ · (1 - 1 / (6 μ²))^{μ²} ≤ (9 / 10) λ` (using `(1 - 1 / (6 M))^M ≤ 9 / 10` for every
`M ≥ 1`), so at least `(λ - (9 / 10) λ) / 2 = λ / 20 ≥ λ / 100` edges are colored in
`O(m μ² log μ)` time. Lemma 4.2 and all later results are unchanged.

**Lean.** `VizingDet.IsMostCommonType.two_mul_card_le`, `VizingDet.greedyVertexDisjoint`,
`VizingDet.greedyVertexDisjoint_spec`, `VizingDet.activateUFansK_card_ufans_le_add_two_mul_colored`,
and `VizingDet.one_sub_inv_six_pow_le` in `VizingDet/ColorSmall/Basic.lean`;
`VizingDet.colorSmallStep` and `VizingDet.colorSmallStep_spec` in `VizingDet/ColorSmall/Model.lean`;
`VizingDet.lemma_4_2_strong` and `VizingDet.lemma_4_2` in `VizingDet/ColorSmall/Main.lean`; and the
programs `VizingDet.Prog.csBuildGreedyPhi` (`VizingDet/Prog/ColorSmall/GreedyPhi.lean`),
`VizingDet.Prog.activate3UFans` (`VizingDet/Prog/ColorSmall/Activate3Loop.lean`),
`VizingDet.Prog.colorSmallCore` (`VizingDet/Prog/ColorSmall/Loop.lean`), and
`VizingDet.Prog.colorSmallEntry_omeets` (`VizingDet/Prog/ColorSmall/Adapter.lean`), using
`Vizing.EdgeGraph.activateUFansK` in `Vizing/ColorUFans/Activate.lean` (package VizingNearLinear).

## 11. `Extend-Coloring` on empty subproblems

**Kind.** Algorithm mistake.

**Where.** Section 7.1, "Recursive Case" of `Extend-Coloring`, and Section 7.2, running-time
analysis of Lemma 4.3.

**What is wrong.** In the recursive case (`μ > 10η`), `Extend-Coloring` calls
`Extend-Coloring(G_k, χ_k, 𝒰_k, η)` for every `k ∈ [η]`, including when `𝒰_k = ∅`. Recursing
unconditionally on empty subproblems builds a full `η`-ary recursion tree of depth
`d = ⌈log_η(μ / (10η))⌉`, which has `Θ(η^d) = Θ(μ / η)` nodes, each costing at least `O(1)` time.
Because Lemma 4.3's bound `O(m η⁴ log² μ / log η)` has no linear `μ` term, it fails whenever `μ` is
much larger than `m`. For a counterexample, take a `2`-edge star (`m = 2`) with `1` u-fan
(`λ = 1`), `η = 10`, and `μ = 10^t` for large `t`: recursing on empty subproblems visits `10^{t - 2}`
nodes, so it takes at least `10^{t - 2}` steps, whereas `m η⁴ log² μ / log η = O(t²)`.

**Fix.** Add an empty-instance guard at the start of `Extend-Coloring`: if `𝒰 = ∅`, return `χ`
immediately in `O(1)` time without recursing (and empty subproblems can also be skipped before
recursing). When `𝒰 = ∅`, Lemma 4.3 asks to color at least `0` edges, which returning `χ`
satisfies. With this guard, every recursive call that performs more than `O(1)` work has
`|𝒰_k| ≥ 1`, hence `m_k = |E_k| ≥ 2` edges (since each u-fan contains `2` edges), and its `η` child
calls (including any `O(1)`-time empty children) cost `O(η) = O(m_k η⁴)` charged to the parent.
Summing over the edge-disjoint subproblems at each of the `O(log μ / log η)` levels gives
`O(m η⁴ log μ)` per level and `O(m η⁴ log² μ / log η)` in total. Lemma 4.3 and all later results
are unchanged.

**Lean.** `VizingDet.extendColoring`, `VizingDet.extendColoring_empty`,
`VizingDet.ExtendDepthPost`, `VizingDet.extendDepthPost_empty`, and `VizingDet.lemma_4_3` in
`VizingDet/Main/Extend.lean`; and `VizingDet.Prog.extendProg` and `VizingDet.Prog.extendProg_omeets`
in `VizingDet/Prog/Extend/ExtendProg.lean`.

## 12. `Insert_𝒰`, the check of separability

**Kind.** Algorithm mistake.

**Where.** Section 8.1, "Implementing `Insert_𝒰(f)`".

**What is wrong.** The text claims that "by performing at most `3` queries to the maps `ψ_u`, we
can check if `𝒰 ∪ {f}` is separable". This is false because `ψ_u(c)` indexes only vertex-color
pairs `(x, c_f(x))` and checks only Condition 2 of Definition 3.2 (that the colors assigned to each
vertex are distinct), omitting Condition 1 (that all u-fans in `𝒰` are edge-disjoint). For a
minimal counterexample, take a `4`-vertex star with center `u`, three uncolored leaves
`v_1, v_2, v_3`, `μ = 4`, and `𝒰 = {f_1}` where `f_1 = (u, v_1, v_2, 1, 2, 2)`. Calling
`Insert_𝒰(f_2)` for `f_2 = (u, v_1, v_3, 3, 4, 4)` queries `ψ_u(3)`, `ψ_{v_1}(4)`, and `ψ_{v_3}(4)`,
finds all three empty, and inserts `f_2` into `𝒰` even though `f_1` and `f_2` share the edge
`(u, v_1)`, violating Condition 1 of Definition 3.2.

**Fix.** Maintain an edge-indexed array `edgeOwner` of length `m` (zero-initialized, recording the
identifier of the unique u-fan in `𝒰` containing each edge, or `0` if none). In `Insert_𝒰(f)` for
`f = (u, v, w, c_f(u), c_f(v), c_f(w))`, check that `f` is a valid (possibly damaged) u-fan, check
`edgeOwner[(u, v)]` and `edgeOwner[(u, w)]`, and perform the three `ψ` queries `ψ_u(c_f(u))`,
`ψ_v(c_f(v))`, and `ψ_w(c_f(w))`. Return success without changing `𝒰` if `f` is already in `𝒰`,
and return `fail` if either edge belongs to another u-fan or any of the three `ψ` entries is
occupied. Update `edgeOwner` on every insertion and deletion. This uses `O(m)` space and `O(1)`
extra time per operation, preserves the `O(log μ)` time and `O(m)` space bounds of Section 8, and
enforces both conditions of Definition 3.2. No later result changes.

**Lean.** `VizingDet.IsInsertResult` in `VizingDet/Coloring/Queries.lean`; and
`VizingDet.Sec8.u3CheckValid`, `VizingDet.Sec8.u3Insert`, and `VizingDet.Sec8.u3Insert_omeets` in
`VizingDet/Sec8/UFan3Insert.lean`.
