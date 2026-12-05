module

public import VizingDet.Main.Cor44Rel

/-!
# Model and proof of Corollary 4.4 (Section 4.1)

This file formalizes Corollary 4.4 (`cor:extend`, `mainalg.tex`, lines 66–76) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Deterministic Almost-Linear Time* (arXiv:2510.12619v2) as a deterministic Lean
model parameterized by `Extend-Coloring` (`ExtendModel` satisfying `Lemma43Statement`), deriving
its correctness, round bound, and step bounds directly from the relational round and loop lemmas in
`VizingDet/Main/Cor44Rel.lean`:

* `lemma43_steps_real`: single adapter extracting the real-logarithm step bound from
  `Lemma43Statement` (delegating to `extendPost_steps_real`).
* `Cor44IterLog`, `Cor44Result`, `cor44Step`, `cor44Loop`, `cor44`: line-by-line model of the
  rounds of Corollary 4.4.
* `cor44Step_satisfies_round` and `cor44Step_spec`: shows `cor44Step` satisfies `Cor44RoundStep`
  and derives the single-round guarantees from `cor44Round_spec`.
* `cor44Loop_preserves_inv` and **`corollary_4_4`**: maintains `Cor44LoopInv` across `cor44Loop`
  and derives all conclusions of Corollary 4.4 from `Cor44LoopInv.finish`.

Notes on the paper's proof (`mainalg.tex:71-73`):
1. The paper takes `η = 10 · ⌈2^{√(log₂ Δ)}⌉`. The model uses the integer
   `cor44Eta Δ = 10 · 2^{⌊√⌊log₂ Δ⌋⌋ + 1}`, which satisfies
   `10 · 2^{√(log₂ Δ)} ≤ η ≤ 20 · 2^{√(log₂ Δ)} + 20`.
2. `mainalg.tex:71` writes that Lemma 3.3 runs "in `O(m)` time", whereas Lemma 3.3 (`prelim.tex:81`)
   gives `O((m + Δλ) log Δ) = O(m log Δ)` when `λ = O(m/Δ)` (it is `O(m)` in abstract model steps,
   and `O(m log Δ)` with Section 8's balanced trees). This slip changes no conclusion: `O(m log Δ)`
   is absorbed into the per-iteration bound `O(m · 2^{4 √(log₂ Δ)} log² Δ) ≤ O(m · 2^{6 √(log₂ Δ)})`.
   See `corrections/paper.md`, "Corollary 4.4, the time of Lemma 3.3".
-/

@[expose] public section

namespace VizingDet

open Vizing

/-! ### Single adapter for `Lemma43Statement`'s step bound -/

/-- Single adapter extracting the real-logarithm step bound
`K · (m · η⁴ · (log μ / log η + 1) + 1)` from `Lemma43Statement`. -/
theorem lemma43_steps_real {V E : Type*} [DecidableEq V] [DecidableEq E]
    {extend : ExtendModel V E} {K : ℕ} (hext : Lemma43Statement extend K)
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)} {η : ℕ}
    (hχ : G.IsPartialColoring μ χ) (hU : IsSeparableUFans G μ χ U) (hη : 10 ≤ η) :
    ((extend G μ χ U η).steps : ℝ) ≤
      (K : ℝ) * ((G.edges.card : ℝ) * (η : ℝ) ^ 4 *
        (Real.log (μ : ℝ) / Real.log (η : ℝ) + 1) + 1) :=
  extendPost_steps_real (hext G μ χ U η hχ hU hη)

/-! ### Model constants specialized to `C_cuf = 390`, `C_ov = 1` -/

/-- Per-round model-step constant `390 · (C_lam + 2) + 320001 · K_ext + 1` when `Δ · λ ≤ C_lam · m`. -/
def cor44RoundConst (C_lam K_ext : ℕ) : ℕ :=
  cor44RoundConstGen 390 C_lam K_ext 1

/-- Total model-step constant `1800 · cor44RoundConst C_lam K_ext` for the `m`-only bound
`O(m · 2^{12 √(log₂ Δ)} · (log λ + 1))`. -/
def cor44StepConst (C_lam K_ext : ℕ) : ℕ :=
  cor44StepConstGen 390 C_lam K_ext 1

/-- Total model-step constant `5 · cor44StepConst C_lam K_ext` for the `n`-based bound
`O(m · 2^{12 √(log₂ Δ)} · log n)`. -/
def cor44TotalConst (C_lam K_ext : ℕ) : ℕ :=
  cor44TotalConstGen 390 C_lam K_ext 1

/-- Discrete total model-step constant `2^12 · cor44TotalConst C_lam K_ext` for the
`2^{12 · ⌊√⌊log₂ Δ⌋⌋}` bound matching `VizingDet/Statement/Main.lean`. -/
def cor44DiscreteConst (C_lam K_ext : ℕ) : ℕ :=
  cor44DiscreteConstGen 390 C_lam K_ext 1

/-! ### Model of Corollary 4.4 -/

/-- Execution log of one round of Corollary 4.4. -/
structure Cor44IterLog where
  lamBefore : ℕ
  lamAfter : ℕ
  calledExtend : Bool
  steps : ℕ

/-- Result of running the Corollary 4.4 model. -/
structure Cor44Result (E : Type*) where
  coloring : E → Option ℕ
  iters : List Cor44IterLog

namespace Cor44Result

variable {E : Type*}

/-- Number of rounds executed by Corollary 4.4. -/
def numRounds (r : Cor44Result E) : ℕ := r.iters.length

/-- Total abstract model steps across all rounds of Corollary 4.4. -/
def totalSteps (r : Cor44Result E) : ℕ := (r.iters.map (·.steps)).sum

end Cor44Result

section Cor44Model

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- One round of Corollary 4.4 (`mainalg.tex:71`):
1. Apply Lemma 3.3 (`Vizing.EdgeGraph.constructUFans` with `μ = Δ + 1` colors on all uncolored
   edges, using a `Missing-Color` oracle from `Vizing.EdgeGraph.exists_missingColorOracle`).
2. If Lemma 3.3 already colored at least `λ / 18` edges (`λ ≤ 18 · (λ - λ₁)`), keep `χ₁`.
3. Otherwise, run `Extend-Coloring` (`extend`) on the separable collection `U_fans` of `UFan3`
   u-fans with `μ = Δ + 1` and `η = cor44Eta Δ`. -/
noncomputable def cor44Step (extend : ExtendModel V E) (G : EdgeGraph V E)
    (χ : E → Option ℕ) : (E → Option ℕ) × Cor44IterLog :=
  let Δ := G.maxDeg
  let κ := Δ + 1
  let hκ : ∀ x : V, G.deg x + 1 ≤ κ := fun x => Nat.succ_le_succ (G.deg_le_maxDeg x)
  let mc := (G.exists_missingColorOracle hκ).choose
  let lam := (G.uncolored χ).card
  let cufRes := G.constructUFans κ mc χ (G.uncolored χ)
  let χ₁ := cufRes.χ
  let lam₁ := (G.uncolored χ₁).card
  let sCuf := cufRes.steps + cufRes.U.card
  if lam ≤ 18 * (lam - lam₁) then
    (χ₁, ⟨lam, lam₁, false, sCuf + 1⟩)
  else
    let U_fans := ofUComponents cufRes.U
    let extRes := extend G κ χ₁ U_fans (cor44Eta Δ)
    let lam₂ := (G.uncolored extRes.coloring).card
    (extRes.coloring, ⟨lam, lam₂, true, sCuf + extRes.steps + 1⟩)

/-- Fuelled round loop of Corollary 4.4: repeats `cor44Step` while uncolored edges remain. -/
noncomputable def cor44Loop (extend : ExtendModel V E) (G : EdgeGraph V E) :
    ℕ → (E → Option ℕ) → Cor44Result E
  | 0, χ => ⟨χ, []⟩
  | fuel + 1, χ =>
    if (G.uncolored χ).card = 0 then
      ⟨χ, []⟩
    else
      let step := cor44Step extend G χ
      let rest := cor44Loop extend G fuel step.1
      ⟨rest.coloring, step.2 :: rest.iters⟩

/-- **Lean model of Corollary 4.4 (`mainalg.tex:66-76`):**
runs `cor44Loop` with fuel `(G.uncolored χ).card` (since every active round strictly decreases the
number of uncolored edges by at least `1`). -/
noncomputable def cor44 (extend : ExtendModel V E) (G : EdgeGraph V E)
    (χ : E → Option ℕ) : Cor44Result E :=
  cor44Loop extend G (G.uncolored χ).card χ

/-! ### Reproving `cor44Step_spec` and `corollary_4_4` from `Cor44Rel.lean` -/

/-- `cor44Step` satisfies the relational round predicate `Cor44RoundStep G 390 K_ext 1`. -/
theorem cor44Step_satisfies_round {extend : ExtendModel V E} {K_ext : ℕ}
    (hext : Lemma43Statement extend K_ext)
    {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + 1) χ) :
    let step := cor44Step extend G χ
    step.2.lamBefore = (G.uncolored χ).card ∧
    step.2.lamAfter = (G.uncolored step.1).card ∧
    Cor44RoundStep G 390 K_ext 1 χ step.1 step.2.steps := by
  set Δ := G.maxDeg
  set κ := Δ + 1
  have hκ : ∀ x : V, G.deg x + 1 ≤ κ := fun x => Nat.succ_le_succ (G.deg_le_maxDeg x)
  set mc := (G.exists_missingColorOracle hκ).choose
  have hmc : G.IsMissingColorOracle κ mc := (G.exists_missingColorOracle hκ).choose_spec
  have hcuf := constructUFansRelPost_of_lemma_3_3 hsimp hmc hχ
  set cufRes := G.constructUFans κ mc χ (G.uncolored χ)
  set χ₁ := cufRes.χ
  set lam := (G.uncolored χ).card
  set lam₁ := (G.uncolored χ₁).card
  set sCuf := cufRes.steps + cufRes.U.card
  set U_fans := ofUComponents cufRes.U
  unfold cor44Step
  change let step : (E → Option ℕ) × Cor44IterLog :=
      if lam ≤ 18 * (lam - lam₁) then (χ₁, ⟨lam, lam₁, false, sCuf + 1⟩)
      else
        let extRes := extend G κ χ₁ U_fans (cor44Eta Δ)
        (extRes.coloring, ⟨lam, (G.uncolored extRes.coloring).card, true, sCuf + extRes.steps + 1⟩)
    step.2.lamBefore = lam ∧
    step.2.lamAfter = (G.uncolored step.1).card ∧
    Cor44RoundStep G 390 K_ext 1 χ step.1 step.2.steps
  by_cases hbr : lam ≤ 18 * (lam - lam₁)
  · simp only [hbr, ↓reduceIte]
    exact ⟨trivial, rfl, χ₁, U_fans, sCuf, hcuf, Or.inl ⟨hbr, rfl, le_rfl⟩⟩
  · simp only [hbr, ↓reduceIte]
    have hU_ge : lam ≤ 18 * U_fans.card := hcuf.progress.resolve_left hbr
    have h43 : ExtendPost G κ χ₁ U_fans (cor44Eta Δ)
        (extend G κ χ₁ U_fans (cor44Eta Δ)) K_ext :=
      hext G κ χ₁ U_fans (cor44Eta Δ) hcuf.isPartial hcuf.sep (ten_le_cor44Eta Δ)
    exact ⟨trivial, trivial, χ₁, U_fans, sCuf, hcuf,
      Or.inr ⟨hU_ge, extend G κ χ₁ U_fans (cor44Eta Δ), h43, rfl, le_rfl⟩⟩

/-- Specification of one active round `cor44Step`, derived directly from `cor44Round_spec`. -/
theorem cor44Step_spec {extend : ExtendModel V E} {K_ext : ℕ}
    (hext : Lemma43Statement extend K_ext)
    {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + 1) χ)
    (hlam_pos : 1 ≤ (G.uncolored χ).card) :
    let step := cor44Step extend G χ
    let lam := (G.uncolored χ).card
    let lam' := (G.uncolored step.1).card
    let Δ := G.maxDeg
    let m := G.edges.card
    G.IsPartialColoring (Δ + 1) step.1 ∧
    step.2.lamBefore = lam ∧
    step.2.lamAfter = lam' ∧
    lam' < lam ∧
    (lam' : ℝ) ≤ (1 - 1 / cor44DecayDenom Δ) * (lam : ℝ) ∧
    (∀ C_lam : ℕ, Δ * lam ≤ C_lam * m →
      (step.2.steps : ℝ) ≤
        (cor44RoundConst C_lam K_ext : ℝ) * (m : ℝ) * (2 : ℝ) ^ (5 * sqrtLog2 Δ)) := by
  have hrel := cor44Step_satisfies_round hext hsimp hχ
  have hr := cor44Round_spec hsimp hlam_pos hrel.2.2
  exact ⟨hr.1, hrel.1, hrel.2.1, hr.2.1, hr.2.2.1, hr.2.2.2⟩

/-- `cor44Loop` preserves `Cor44LoopInv` and terminates with `0` uncolored edges whenever
`(G.uncolored χ).card ≤ fuel`. -/
private theorem cor44Loop_preserves_inv {extend : ExtendModel V E} {K_ext : ℕ}
    (hext : Lemma43Statement extend K_ext)
    {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {C_lam : ℕ} {χ₀ : E → Option ℕ}
    (hlam0 : G.maxDeg * (G.uncolored χ₀).card ≤ C_lam * G.edges.card) :
    ∀ (fuel : ℕ) (t steps : ℕ) (χ : E → Option ℕ),
      Cor44LoopInv G 390 C_lam K_ext 1 χ₀ t χ steps →
      (G.uncolored χ).card ≤ fuel →
      let res := cor44Loop extend G fuel χ
      Cor44LoopInv G 390 C_lam K_ext 1 χ₀ (t + res.numRounds) res.coloring
        (steps + res.totalSteps) ∧
      (G.uncolored res.coloring).card = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro t steps χ hinv hfuel
    simp only [cor44Loop, Cor44Result.numRounds, Cor44Result.totalSteps, List.length_nil,
      List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨hinv, Nat.eq_zero_of_le_zero hfuel⟩
  | succ f ih =>
    intro t steps χ hinv hfuel
    dsimp only
    by_cases h0 : (G.uncolored χ).card = 0
    · have hres_eq : cor44Loop extend G (f + 1) χ = ⟨χ, []⟩ := by simp [cor44Loop, h0]
      simp only [hres_eq, Cor44Result.numRounds, Cor44Result.totalSteps, List.length_nil,
        List.map_nil, List.sum_nil, Nat.add_zero]
      exact ⟨hinv, h0⟩
    · have hpos : 1 ≤ (G.uncolored χ).card := Nat.pos_of_ne_zero h0
      have hrel := cor44Step_satisfies_round hext hsimp hinv.isPartial
      set step := cor44Step extend G χ
      have hstep := hinv.step hsimp hlam0 hpos hrel.2.2
      have hih := ih (t + 1) (steps + step.2.steps) step.1 hstep.1
        (Nat.le_of_lt_succ (lt_of_lt_of_le hstep.2 hfuel))
      set rest := cor44Loop extend G f step.1
      have hres_eq : cor44Loop extend G (f + 1) χ = ⟨rest.coloring, step.2 :: rest.iters⟩ := by
        simp [cor44Loop, h0, step, rest]
      have hrounds : t + (cor44Loop extend G (f + 1) χ).numRounds = t + 1 + rest.numRounds := by
        rw [hres_eq]; simp [Cor44Result.numRounds]; omega
      have hsteps : steps + (cor44Loop extend G (f + 1) χ).totalSteps =
          steps + step.2.steps + rest.totalSteps := by
        rw [hres_eq]; simp [Cor44Result.totalSteps]; omega
      rw [hrounds, hsteps, hres_eq]
      exact hih

/-- **Corollary 4.4 (`cor:extend`, Section 4.1, `mainalg.tex:66-76`):**
Given a simple graph `G` with `n = Fintype.card V` vertices, `m = G.edges.card` edges, and maximum
degree `Δ = G.maxDeg`, a partial `(Δ + 1)`-edge coloring `χ` with `λ = (G.uncolored χ).card`
uncolored edges satisfying `Δ · λ ≤ C_lam · m` (`λ = O(m / Δ)`), and an `Extend-Coloring` model
satisfying `Lemma43Statement extend K_ext`, the deterministic model `cor44 extend G χ`:

1. **Correctness:** returns a full `(Δ + 1)`-edge coloring `χ'` extending `χ` to all uncolored
   edges (`G.IsFullColoring (Δ + 1) χ'` and `G.ExtendsTo (Δ + 1) χ χ' (G.uncolored χ)`).
2. **Round bound:** executes at most `1800 · 100^{√(log₂ Δ)} · log λ + 1` rounds (and `0` rounds
   if `λ = 0`), which is `O(100^{√(log₂ Δ)} · log λ) = O(2^{7 √(log₂ Δ)} · log n)`.
3. **Edge-only model step bound (no `n` term; see `README.md`, "Space"):**
   `totalSteps ≤ cor44StepConst C_lam K_ext · m · 2^{12 √(log₂ Δ)} · (log λ + 1)`
   (and hence also with `log m + 1` in place of `log λ + 1`).
4. **Vertex-log model step bounds (real and discrete forms, plus BST `log Δ` factor):**
   - `totalSteps ≤ cor44TotalConst C_lam K_ext · m · 2^{12 √(log₂ Δ)} · Nat.log 2 n`;
   - `totalSteps · (Nat.log 2 (Δ + 1) + 1) ≤ 6 · cor44TotalConst C_lam K_ext · m · 2^{13 √(log₂ Δ)} · Nat.log 2 n`;
   - `totalSteps ≤ cor44DiscreteConst C_lam K_ext · (m · 2^{12 · ⌊√⌊log₂ Δ⌋⌋} · Nat.log 2 n)`;
   - `totalSteps · (Nat.log 2 (Δ + 1) + 1) ≤ 6 · cor44DiscreteConst C_lam K_ext · (m · 2^{13 · ⌊√⌊log₂ Δ⌋⌋} · Nat.log 2 n)`.

Proved directly from the relational loop invariant `Cor44LoopInv` (`Cor44Rel.lean`).

Notes on `mainalg.tex:71-73`:
- The model uses `η = cor44Eta Δ = 10 · 2^{⌊√⌊log₂ Δ⌋⌋ + 1}` in place of
  `10 · ⌈2^{√(log₂ Δ)}⌉`.
- `mainalg.tex:71` states Lemma 3.3 runs "in `O(m)` time" instead of `O((m + Δλ) log Δ) = O(m log Δ)`.
  This slip changes no conclusion since `O(m log Δ)` is absorbed into `O(m · 2^{6 √(log₂ Δ)})`.
  See `corrections/paper.md`, "Corollary 4.4, the time of Lemma 3.3". -/
theorem corollary_4_4 {extend : ExtendModel V E} {K_ext : ℕ}
    (hext : Lemma43Statement extend K_ext)
    {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + 1) χ)
    {C_lam : ℕ} (hlam : G.maxDeg * (G.uncolored χ).card ≤ C_lam * G.edges.card) :
    let res := cor44 extend G χ
    let Δ := G.maxDeg
    let m := G.edges.card
    let n := Fintype.card V
    let lam := (G.uncolored χ).card
    G.IsFullColoring (Δ + 1) res.coloring ∧
    G.ExtendsTo (Δ + 1) χ res.coloring (G.uncolored χ) ∧
    (lam = 0 → res.numRounds = 0 ∧ res.totalSteps = 0) ∧
    (res.numRounds : ℝ) ≤ 1800 * (100 : ℝ) ^ sqrtLog2 Δ * Real.log (lam : ℝ) + 1 ∧
    (res.totalSteps : ℝ) ≤
      (cor44StepConst C_lam K_ext : ℝ) * (m : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 Δ) *
        (Real.log (lam : ℝ) + 1) ∧
    (res.totalSteps : ℝ) ≤
      (cor44StepConst C_lam K_ext : ℝ) * (m : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 Δ) *
        (Real.log (m : ℝ) + 1) ∧
    (res.totalSteps : ℝ) ≤
      (cor44TotalConst C_lam K_ext : ℝ) * (m : ℝ) * (2 : ℝ) ^ (12 * sqrtLog2 Δ) *
        (Nat.log 2 n : ℝ) ∧
    ((res.totalSteps * (Nat.log 2 (Δ + 1) + 1) : ℕ) : ℝ) ≤
      (6 * cor44TotalConst C_lam K_ext : ℝ) * (m : ℝ) * (2 : ℝ) ^ (13 * sqrtLog2 Δ) *
        (Nat.log 2 n : ℝ) ∧
    res.totalSteps ≤
      cor44DiscreteConst C_lam K_ext * (m * 2 ^ (12 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n) ∧
    res.totalSteps * (Nat.log 2 (Δ + 1) + 1) ≤
      6 * cor44DiscreteConst C_lam K_ext *
        (m * 2 ^ (13 * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n) := by
  have hinv0 : Cor44LoopInv G 390 C_lam K_ext 1 χ 0 χ 0 := Cor44LoopInv.init hχ
  have hrun := cor44Loop_preserves_inv hext hsimp hlam (G.uncolored χ).card 0 0 χ hinv0 le_rfl
  simp only [Nat.zero_add] at hrun
  exact hrun.1.finish hsimp hrun.2

end Cor44Model

end VizingDet
