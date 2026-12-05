module

public import Vizing.ConstructUFans.Main
public import VizingDet.Coloring.UFan

/-!
# Lemma 3.3 (`Construct-U-Fans` in `UFan3` terms, Section 3.3)

This file restates Lemma 3.3 (`lem:build u-fans`, `prelim.tex`, lines 80–86) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2) — which cites
[ABBC2025, Lemma 6.2] — in terms of `UFan3` and `IsSeparableUFans`, derived directly from
`Vizing.EdgeGraph.lemma_6_2` (`Vizing/ConstructUFans/Main.lean`) through `ofUComponents`:

* `ofUComponents_uFanCollection`: `ofUComponents (uFanCollection U) = ofUComponents U`.
* **`lemma_3_3`**: from a simple graph `G`, a partial `(Δ + 1)`-edge coloring `χ₀`, a set
  `U_in ⊆ G.uncolored χ₀` of `λ` uncolored edges, and a `Missing-Color_U` oracle `mc`,
  `Vizing.EdgeGraph.constructUFans` produces `(χ', U')` such that `ofUComponents U'` is a
  separable collection of `UFan3` u-fans (`IsSeparableUFans`), the number of uncolored edges never
  grows, and either it drops by at least `λ / 18` or `|ofUComponents U'| ≥ λ / 18`, in at most
  `390 · (m + Δλ + 1)` model
  steps. (At the program level, Section 8's balanced binary search trees turn each dictionary step
  into `O(log Δ)` time, giving the paper's `O((m + Δλ) log Δ)` bound.)
* **`lemma_3_3_all`**: the special case `U_in = G.uncolored χ₀`.
* **`lemma_3_3_nonvacuous`**: non-vacuity on `K₂` (`Vizing.EdgeGraph.constructUFans_nonvacuous_K2`).
-/

@[expose] public section

namespace VizingDet

open Vizing

variable {V E : Type*}

/-- Extracting `UFan3` u-fans from `uFanCollection U` is the same as extracting them directly from
`U`. -/
theorem ofUComponents_uFanCollection [DecidableEq V] [DecidableEq E]
    (U : Finset (Vizing.UComponent V E)) :
    ofUComponents (EdgeGraph.uFanCollection U) = ofUComponents U := by
  ext f
  simp only [mem_ofUComponents, EdgeGraph.mem_uFanCollection]
  constructor
  · rintro ⟨f₀, ⟨hf₀U, _⟩, rfl⟩
    exact ⟨f₀, hf₀U, rfl⟩
  · rintro ⟨f₀, hf₀U, rfl⟩
    exact ⟨f₀, ⟨hf₀U, f₀, rfl⟩, rfl⟩

/-- `ofUComponents U` is the image of `EdgeGraph.uFans U` under `UFan3.ofUFan`. -/
theorem ofUComponents_eq_image_uFans [DecidableEq V] [DecidableEq E]
    (U : Finset (Vizing.UComponent V E)) :
    ofUComponents U = (EdgeGraph.uFans U).image UFan3.ofUFan := by
  ext f
  simp only [mem_ofUComponents, Finset.mem_image, EdgeGraph.mem_uFans]

/-- **Lemma 3.3** (Section 3.3, `lem:build u-fans`; [ABBC2025, Lemma 6.2]):
Given a simple graph `G` with `m` edges and maximum degree `Δ`, a partial `(Δ + 1)`-edge coloring
`χ₀`, a set `U_in ⊆ G.uncolored χ₀` of `λ = U_in.card` uncolored edges, and a `Missing-Color_U`
oracle `mc` (which exists by `Vizing.EdgeGraph.exists_missingColorOracle` / Claim 3.5), the model
`Vizing.EdgeGraph.constructUFans` produces `(χ', U')` such that, letting
`U_fans := ofUComponents U' : Finset (UFan3 V E)`:
1. `χ'` is a proper partial `(Δ + 1)`-edge coloring with `|uncolored(χ')| ≤ |uncolored(χ₀)|`.
2. `U_fans` is a separable collection of u-fans (`IsSeparableUFans`) under `χ'`.
3. Either the number of uncolored edges drops by at least `λ / 18`
   (`λ ≤ 18 · (|uncolored(χ₀)| - |uncolored(χ')|)`) or `U_fans` contains at least `λ / 18` u-fans
   (`λ ≤ 18 · |U_fans|`).

Departure from the paper: the paper's outcome 1, "extends the coloring to `Ω(λ)` uncolored edges",
read with `prelim.tex:11`, would also forbid new uncolored edges. `Construct-U-Fans` shifts Vizing
fans, which can uncolor edges that were colored, so this lemma gives the count, which is what
Corollary 4.4 uses. See `corrections/paper.md`, "Lemma 3.3, extending the coloring".
4. The total number of model steps (including `U'.card` steps to extract `U_fans` from `U'`) is at
   most `390 · (m + Δ · λ + 1)`.

At the program level, implementing the dictionary with balanced binary search trees (Section 8)
gives the paper's `O((m + Δλ) log Δ)` time bound. -/
theorem lemma_3_3 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {mc : EdgeGraph.MissingColorOracle V E} (hmc : G.IsMissingColorOracle (G.maxDeg + 1) mc)
    {χ₀ : E → Option ℕ} (hχ₀ : G.IsPartialColoring (G.maxDeg + 1) χ₀)
    {U_in : Finset E} (hU_in : U_in ⊆ G.uncolored χ₀) :
    let κ := G.maxDeg + 1
    let res := G.constructUFans κ mc χ₀ U_in
    let lam := U_in.card
    let U_fans := ofUComponents res.U
    G.IsPartialColoring κ res.χ ∧
    IsSeparableUFans G κ res.χ U_fans ∧
    (G.uncolored res.χ).card ≤ (G.uncolored χ₀).card ∧
    (lam ≤ 18 * ((G.uncolored χ₀).card - (G.uncolored res.χ).card) ∨ lam ≤ 18 * U_fans.card) ∧
    res.steps + res.U.card ≤ 390 * (G.edges.card + G.maxDeg * lam + 1) := by
  obtain ⟨hpart, hsep, hfans, huncol, hdisj, hsteps⟩ := EdgeGraph.lemma_6_2 hsimp hmc hχ₀ hU_in
  let res := G.constructUFans (G.maxDeg + 1) mc χ₀ U_in
  have hof_eq : ofUComponents (EdgeGraph.uFanCollection res.U) = ofUComponents res.U :=
    ofUComponents_uFanCollection res.U
  have hcard : (ofUComponents res.U).card = (EdgeGraph.uFanCollection res.U).card := by
    rw [← hof_eq]
    exact card_ofUComponents_eq hfans
  have hsep3 : IsSeparableUFans G (G.maxDeg + 1) res.χ (ofUComponents res.U) := by
    rw [← hof_eq]
    exact isSeparableUFans_ofUComponents hsep
  refine ⟨hpart, hsep3, huncol, ?_, hsteps⟩
  rw [hcard]
  exact hdisj

/-- **Lemma 3.3 (all-uncolored-edges special case, `U_in = G.uncolored χ₀`):**
instantiation of `lemma_3_3` on the full set of uncolored edges of `χ₀`. -/
theorem lemma_3_3_all [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {mc : EdgeGraph.MissingColorOracle V E} (hmc : G.IsMissingColorOracle (G.maxDeg + 1) mc)
    {χ₀ : E → Option ℕ} (hχ₀ : G.IsPartialColoring (G.maxDeg + 1) χ₀) :
    let κ := G.maxDeg + 1
    let res := G.constructUFans κ mc χ₀ (G.uncolored χ₀)
    let lam := (G.uncolored χ₀).card
    let U_fans := ofUComponents res.U
    G.IsPartialColoring κ res.χ ∧
    IsSeparableUFans G κ res.χ U_fans ∧
    (G.uncolored res.χ).card ≤ lam ∧
    (lam ≤ 18 * (lam - (G.uncolored res.χ).card) ∨ lam ≤ 18 * U_fans.card) ∧
    res.steps + res.U.card ≤ 390 * (G.edges.card + G.maxDeg * lam + 1) :=
  lemma_3_3 hsimp hmc hχ₀ (Finset.Subset.refl _)

/-- Non-vacuity of `lemma_3_3`: on `K₂`, all hypotheses of `lemma_3_3` (including the
`Missing-Color` oracle) are simultaneously satisfiable. -/
theorem lemma_3_3_nonvacuous :
    let G : EdgeGraph (Fin 2) Unit :=
      ⟨{()}, fun _ => s((0 : Fin 2), (1 : Fin 2)), fun _ _ => by decide⟩
    G.IsSimple ∧
    G.maxDeg = 1 ∧
    G.IsPartialColoring (G.maxDeg + 1) (fun _ => none) ∧
    (G.uncolored (fun _ => none)).card = 1 ∧
    (∃ mc, G.IsMissingColorOracle (G.maxDeg + 1) mc) :=
  EdgeGraph.constructUFans_nonvacuous_K2

end VizingDet
