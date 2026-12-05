module

public import VizingDet.DS.Dict.ExecSeq
public import Vizing.Prob.OracleBridge
public import Vizing.DictWrap.OneSession
import Mathlib.Tactic

/-!
# Deterministic pointwise combine for `rdictOracle`

Replaces `rdictOracle w dp isPriv` by the real deterministic dictionary procedures without using
measure theory (`HashCond.combine`), working pointwise via `Vizing.execOracle_sim_exec2`
(`Vizing/Prob/HashCond.lean`).

Main theorems:
* `runsTo2_to_runsTo_of_det`: for any deterministic program `p` (`p.IsDeterministic`), a
  two-stream execution `RunsTo2 w p isHash input ωA ωH out cost` yields single-tape
  `RunsTo w p input ω out cost` for **every** `ω : ℕ → Bool`.
* `detDict_combine_runsOracle` (Item 4): if an oracle run `RunsOracle w p dp.isHash isPriv
  (rdictModel w dp isPriv) ds₀ input ωA out costA ops` terminates from a closed state with no
  `dp.fClear` calls and `OpsKeysInCap dp ops`, and `p` is deterministic with `DetDictSpecs`, then
  for every `ω : ℕ → Bool` there exists `cost` with `RunsTo w p input ω out cost` and
  `cost ≤ costA + detDictSeqCost κ ops.length` (and hence `≤ costA + detDictSeqCost κ costA`).
* `detDict_combine_runsToO` and `detDict_combine_omeets_entry`: direct bridges from `RunsToO` and
  `OMeets` entry judgments under `rdictOracle w dp isPriv` to `∀ ω, ∃ out cost, RunsTo ...`.
* `detDict_combine_runsOracle_of_keyBound`, `detDict_combine_runsToO_of_keyBound`,
  `detDict_combine_omeets_entry_of_keyBound`, and `detDict_combine_omeets_entryFor_of_keyBound`:
  key-bound variants (`dp.keyBound = some B`) that require no `OpsKeysInCap` hypothesis, with
  explicit entry-level cost bound
  `T_A + detDictAssemblyConst * (T_A + 1) * (Nat.log 2 (κ + 1) + 1)` (`detDictAssemblyConst = 8782`).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9

namespace VizingDet.Dict

/-! ### Two-stream to single-tape execution for deterministic programs -/

private theorem expr_eval_pos_irrel (w : ℕ) (e : Expr) (mem regs : ℕ → ℕ) (p₁ p₂ : ℕ) :
    e.eval w ⟨mem, regs, p₁⟩ = e.eval w ⟨mem, regs, p₂⟩ := by
  induction e with
  | const _ => rfl
  | reg _ => rfl
  | load a ih => simp [Expr.eval, ih]
  | bin _ _ _ iha ihb => simp [Expr.eval, iha, ihb]

private theorem evalArgs_pos_irrel (w : ℕ) (args : List Expr) (mem regs : ℕ → ℕ) (p₁ p₂ : ℕ) :
    evalArgs w ⟨mem, regs, p₁⟩ args = evalArgs w ⟨mem, regs, p₂⟩ args := by
  induction args with
  | nil => rfl
  | cons e es ih => simp [evalArgs, expr_eval_pos_irrel w e mem regs p₁ p₂, ih]

/-- For a deterministic program `p` (`p.IsDeterministic`) and a `rand`-free statement `s`, any
terminating two-stream execution `exec2` yields a single-tape `exec` run with the exact same
outcome, final memory, final registers, and step count, for **every** random tape `ω` and starting
position `pos`. -/
theorem exec2_to_exec_of_noRand {w : ℕ} {p : Program} {isHash : ℕ → Bool}
    {ωA ωH ω : ℕ → Bool} (hdet : p.IsDeterministic) :
    ∀ {fuel : ℕ} {inHash : Bool} {s : Stmt} {st st' : State2} {o : Outcome} {c : ℕ},
      s.NoRand →
      exec2 w p isHash ωA ωH fuel inHash s st = some (o, st', c) →
      ∀ pos, exec w p ω fuel s ⟨st.mem, st.regs, pos⟩ = some (o, ⟨st'.mem, st'.regs, pos⟩, c) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [exec2] at h
  | succ fuel ih =>
    intro inHash s st st' o c hnr h pos
    cases s with
    | nop =>
      simp only [exec2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h; rfl
    | assign r e =>
      simp only [exec2] at h
      have heq := expr_eval_pos_irrel w e st.mem st.regs 0 pos
      cases he : e.eval w st.toState with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [exec, ← heq, State2.toState] at he ⊢
        simp [he]
    | store a e =>
      simp only [exec2] at h
      have haq := expr_eval_pos_irrel w a st.mem st.regs 0 pos
      have heq := expr_eval_pos_irrel w e st.mem st.regs 0 pos
      cases ha : a.eval w st.toState with
      | none => simp [ha] at h
      | some x =>
        cases he : e.eval w st.toState with
        | none => simp [ha, he] at h
        | some v =>
          simp only [ha, he, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp only [exec, ← haq, ← heq, State2.toState] at ha he ⊢
          simp [ha, he]
    | rand _ => exact absurd hnr (by simp [Stmt.NoRand])
    | seq s t =>
      simp only [Stmt.NoRand] at hnr
      simp only [exec2] at h
      cases hs : exec2 w p isHash ωA ωH fuel inHash s st with
      | none => simp [hs] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, c₁⟩
        have hs' := ih hnr.1 hs pos
        cases o₁ with
        | returned v =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp [exec, hs']
        | normal =>
          simp only [hs] at h
          cases ht : exec2 w p isHash ωA ωH fuel inHash t st₁ with
          | none => simp [ht] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, c₂⟩
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have ht' := ih hnr.2 ht pos
            simp [exec, hs', ht']
    | cond e s t =>
      simp only [Stmt.NoRand] at hnr
      simp only [exec2] at h
      have heq := expr_eval_pos_irrel w e st.mem st.regs 0 pos
      cases he : e.eval w st.toState with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hb : exec2 w p isHash ωA ωH fuel inHash (if v = 0 then t else s) st with
        | none => simp [hb] at h
        | some res =>
          rcases res with ⟨o₁, st₁, c₁⟩
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hnr_b : (if v = 0 then t else s).NoRand := by split_ifs <;> [exact hnr.2; exact hnr.1]
          have hb' := ih hnr_b hb pos
          simp only [exec, ← heq, State2.toState] at he ⊢
          simp [he, hb']
    | loop e body =>
      simp only [Stmt.NoRand] at hnr
      simp only [exec2] at h
      have heq := expr_eval_pos_irrel w e st.mem st.regs 0 pos
      cases he : e.eval w st.toState with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp only [exec, ← heq, State2.toState] at he ⊢
          simp [he, hv]
        · simp only [hv, ↓reduceIte] at h
          cases hb : exec2 w p isHash ωA ωH fuel inHash body st with
          | none => simp [hb] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, c₁⟩
            have hb' := ih hnr hb pos
            cases o₁ with
            | returned u =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              simp only [exec, ← heq, State2.toState] at he ⊢
              simp [he, hv, hb']
            | normal =>
              simp only [hb] at h
              cases hl : exec2 w p isHash ωA ωH fuel inHash (.loop e body) st₁ with
              | none => simp [hl] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, c₂⟩
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                have hl' := ih (s := .loop e body) hnr hl pos
                simp only [exec, ← heq, State2.toState] at he ⊢
                simp [he, hv, hb', hl']
    | call r f args =>
      simp only [exec2] at h
      have haq := evalArgs_pos_irrel w args st.mem st.regs 0 pos
      cases hargs : evalArgs w st.toState args with
      | none => simp [hargs] at h
      | some vs =>
        cases hproc : p.procs[f]? with
        | none => simp [hargs, hproc] at h
        | some body =>
          simp only [hargs, hproc] at h
          cases hb : exec2 w p isHash ωA ωH fuel (inHash || isHash f) body
              { st with regs := fun i => vs.getD i 0 } with
          | none => rw [hb] at h; cases h
          | some res =>
            rcases res with ⟨o₁, st₁, c₁⟩
            rw [hb] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hbody_nr : body.NoRand := hdet body (List.mem_of_getElem? hproc)
            have hb' := ih hbody_nr hb pos
            simp only [exec, ← haq, State2.toState] at hargs ⊢
            simp only [hargs, hproc]
            rw [hb']
            rfl
    | ret e =>
      simp only [exec2] at h
      have heq := expr_eval_pos_irrel w e st.mem st.regs 0 pos
      cases he : e.eval w st.toState with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [exec, ← heq, State2.toState] at he ⊢
        simp [he]

/-- For a deterministic program `p`, any two-stream `RunsTo2` execution gives single-tape `RunsTo`
with the exact same output and cost, for every random tape `ω : ℕ → Bool`. -/
theorem runsTo2_to_runsTo_of_det {w : ℕ} {p : Program} {isHash : ℕ → Bool}
    {input out : List ℕ} {ωA ωH : ℕ → Bool} {cost : ℕ}
    (hdet : p.IsDeterministic)
    (h2 : RunsTo2 w p isHash input ωA ωH out cost) (ω : ℕ → Bool) :
    RunsTo w p input ω out cost := by
  obtain ⟨fuel, hrun⟩ := h2
  unfold run2 at hrun
  cases hex : exec2 w p isHash ωA ωH fuel false (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, posA := 0, posH := 0 } with
  | none => rw [hex] at hrun; cases hrun
  | some res =>
    rcases res with ⟨o, st', c⟩
    rw [hex] at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    have hex1 := exec2_to_exec_of_noRand (ω := ω) hdet (s := .call 0 0 [.const input.length])
      (by simp [Stmt.NoRand]) hex 0
    refine ⟨fuel, ?_⟩
    unfold run
    rw [hex1]

/-! ### Acceptance and operation-count bound from `execOracle` -/

theorem execOracle_accepts_and_ops_le {σ : Type} {w : ℕ} {p : Program} {isHash isPriv : ℕ → Bool}
    {M : DictModel σ} {ωA : ℕ → Bool} :
    ∀ {fuel : ℕ} {s : Stmt} {st st' : State} {ds ds' : σ} {o : Outcome}
      {cA : ℕ} {ops : List (ℕ × List ℕ)},
      execOracle w p isHash isPriv M ωA fuel s st ds = some (o, st', ds', cA, ops) →
      ModelAccepts M ds ops ds' ∧ ops.length ≤ cA := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [execOracle] at h
  | succ fuel ih =>
    intro s st st' ds ds' o cA ops h
    cases s with
    | nop =>
      simp only [execOracle, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl, -, rfl⟩ := h; exact ⟨.nil _, by simp⟩
    | assign r e =>
      simp only [execOracle] at h
      cases he : Vizing.evalOut w isPriv st e with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl, -, rfl⟩ := h; exact ⟨.nil _, by simp⟩
    | store a e =>
      simp only [execOracle] at h
      cases ha : Vizing.evalOut w isPriv st a with
      | none => simp [ha] at h
      | some x =>
        cases he : Vizing.evalOut w isPriv st e with
        | none => simp [ha, he] at h
        | some v =>
          simp only [ha, he] at h
          cases hp : isPriv x with
          | true => simp [hp] at h
          | false =>
            simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, -, rfl, -, rfl⟩ := h; exact ⟨.nil _, by simp⟩
    | rand _ =>
      simp only [execOracle, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl, -, rfl⟩ := h; exact ⟨.nil _, by simp⟩
    | ret e =>
      simp only [execOracle] at h
      cases he : Vizing.evalOut w isPriv st e with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl, -, rfl⟩ := h; exact ⟨.nil _, by simp⟩
    | seq s t =>
      simp only [execOracle] at h
      cases hs : execOracle w p isHash isPriv M ωA fuel s st ds with
      | none => simp [hs] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, ds₁, c₁, ops₁⟩
        obtain ⟨hacc₁, h1⟩ := ih hs
        cases o₁ with
        | returned v =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl, rfl, rfl⟩ := h; exact ⟨hacc₁, by omega⟩
        | normal =>
          simp only [hs] at h
          cases ht : execOracle w p isHash isPriv M ωA fuel t st₁ ds₁ with
          | none => simp [ht] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, ds₂, c₂, ops₂⟩
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, -, rfl, rfl, rfl⟩ := h
            obtain ⟨hacc₂, h2⟩ := ih ht
            exact ⟨hacc₁.append hacc₂, by simp only [List.length_append]; omega⟩
    | cond e s t =>
      simp only [execOracle] at h
      cases he : Vizing.evalOut w isPriv st e with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hb : execOracle w p isHash isPriv M ωA fuel (if v = 0 then t else s) st ds with
        | none => simp [hb] at h
        | some res =>
          rcases res with ⟨o₁, st₁, ds₁, c₁, ops₁⟩
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl, rfl, rfl⟩ := h
          obtain ⟨hacc, h1⟩ := ih hb
          exact ⟨hacc, by omega⟩
    | loop e body =>
      simp only [execOracle] at h
      cases he : Vizing.evalOut w isPriv st e with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl, -, rfl⟩ := h; exact ⟨.nil _, by simp⟩
        · simp only [hv, ↓reduceIte] at h
          cases hb : execOracle w p isHash isPriv M ωA fuel body st ds with
          | none => simp [hb] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, ds₁, c₁, ops₁⟩
            obtain ⟨hacc₁, h1⟩ := ih hb
            cases o₁ with
            | returned u =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, -, rfl, rfl, rfl⟩ := h; exact ⟨hacc₁, by omega⟩
            | normal =>
              simp only [hb] at h
              cases hl : execOracle w p isHash isPriv M ωA fuel (.loop e body) st₁ ds₁ with
              | none => simp [hl] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, ds₂, c₂, ops₂⟩
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, -, rfl, rfl, rfl⟩ := h
                obtain ⟨hacc₂, h2⟩ := ih hl
                exact ⟨hacc₁.append hacc₂, by simp only [List.length_append]; omega⟩
    | call r f args =>
      simp only [execOracle] at h
      cases hargs : Vizing.evalArgsOut w isPriv st args with
      | none => simp [hargs] at h
      | some vs =>
        simp only [hargs] at h
        cases hh : isHash f with
        | true =>
          simp only [hh, ↓reduceIte] at h
          cases hm : M ds f vs with
          | none => simp [hm] at h
          | some res =>
            rcases res with ⟨u, ds₁⟩
            simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, -, rfl, rfl, rfl⟩ := h
            exact ⟨.singleton hm, by simp⟩
        | false =>
          simp only [hh, Bool.false_eq_true, ↓reduceIte] at h
          cases hproc : p.procs[f]? with
          | none => simp [hproc] at h
          | some body =>
            simp only [hproc] at h
            cases hb : execOracle w p isHash isPriv M ωA fuel body
                { st with regs := fun i => vs.getD i 0 } ds with
            | none => rw [hb] at h; cases h
            | some res =>
              rcases res with ⟨o₁, st₁, ds₁, c₁, ops₁⟩
              rw [hb] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, -, rfl, rfl, rfl⟩ := h
              obtain ⟨hacc, h1⟩ := ih hb
              exact ⟨hacc, by omega⟩

theorem runsOracle_ops_length_le {σ : Type} {w : ℕ} {p : Program} {isHash isPriv : ℕ → Bool}
    {M : DictModel σ} {ds₀ : σ} {input : List ℕ} {ωA : ℕ → Bool} {out : List ℕ} {costA : ℕ}
    {ops : List (ℕ × List ℕ)}
    (h : RunsOracle w p isHash isPriv M ds₀ input ωA out costA ops) :
    ops.length ≤ costA := by
  obtain ⟨fuel, hrun⟩ := h
  unfold runOracle at hrun
  cases hex : execOracle w p isHash isPriv M ωA fuel (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } ds₀ with
  | none => rw [hex] at hrun; cases hrun
  | some res =>
    rcases res with ⟨o, st, ds₁, cA, ops₁⟩
    rw [hex] at hrun
    dsimp only at hrun
    split_ifs at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, rfl, rfl⟩ := hrun
    exact (execOracle_accepts_and_ops_le hex).2

/-! ### Deterministic pointwise combine (Item 4) -/

/-- **Deterministic pointwise combine from `RunsOracle` (Item 4):**
if the oracle execution `RunsOracle w p dp.isHash isPriv (rdictModel w dp isPriv)` of a
deterministic program `p` (containing the placed deterministic dictionary procedures `DetDictSpecs`)
halts from a closed state `ds₀` with output `out`, oracle cost `costA`, and operation log `ops`
(with no `dp.fClear` calls and `OpsKeysInCap dp ops`), then for **every** `ω : ℕ → Bool`, `p`
halts on `input` with output `out` in `cost ≤ costA + detDictSeqCost κ ops.length` steps. -/
theorem detDict_combine_runsOracle {w κ : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (hdet : p.IsDeterministic)
    (hS : DetDictSpecs w p dp isPriv) (hcb : dp.colorBound = some κ)
    {input : List ℕ} (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    {ds₀ : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    {ωA : ℕ → Bool} {out : List ℕ} {costA : ℕ} {ops : List (ℕ × List ℕ)}
    (hO : RunsOracle w p dp.isHash isPriv (rdictModel w dp isPriv) ds₀ input ωA out costA ops)
    (hNoClear : ∀ c ∈ ops, c.1 ≠ dp.fClear)
    (hKeys : OpsKeysInCap dp ops) :
    ∀ ω : ℕ → Bool, ∃ cost, RunsTo w p input ω out cost ∧
      cost ≤ costA + detDictSeqCost κ ops.length := by
  obtain ⟨fuel, hrun⟩ := hO
  unfold runOracle at hrun
  cases hex : execOracle w p dp.isHash isPriv (rdictModel w dp isPriv) ωA fuel
      (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } ds₀ with
  | none => rw [hex] at hrun; cases hrun
  | some res =>
    rcases res with ⟨o, stA', ds', cA, ops₁⟩
    rw [hex] at hrun
    dsimp only at hrun
    cases hall : (List.range (stA'.regs 0)).all (fun i => !isPriv i) with
    | false => simp [hall] at hrun
    | true =>
      simp only [hall, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl, rfl⟩ := hrun
      have hAcc : ModelAccepts (rdictModel w dp isPriv) ds₀ ops₁ ds' :=
        (execOracle_accepts_and_ops_le hex).1
      obtain ⟨memH', posH', cH, hExec, hcH⟩ :=
        detDict_execDictSeq hS hcb hwords hpriv_in hclosed hAcc hNoClear hKeys (fun _ => false)
      obtain ⟨fuel₂, mem', hex2, hOut, _⟩ :=
        execOracle_sim_exec2 hex hExec (fun _ _ => rfl) (fun _ _ => rfl)
      have hout_eq : (List.range (stA'.regs 0)).map mem' = (List.range (stA'.regs 0)).map stA'.mem := by
        refine List.map_congr_left fun i hi => hOut i ?_
        have hbi : (!isPriv i) = true := List.all_eq_true.mp hall i hi
        simpa using hbi
      have hRuns2 : RunsTo2 w p dp.isHash input ωA (fun _ => false)
          ((List.range (stA'.regs 0)).map stA'.mem) (cA + cH) := by
        refine ⟨fuel₂, ?_⟩
        unfold run2
        rw [hex2]
        simp [hout_eq]
      intro ω
      exact ⟨cA + cH, runsTo2_to_runsTo_of_det hdet hRuns2 ω, Nat.add_le_add_left hcH cA⟩

/-- Direct bridge from `RunsToO (rdictOracle w dp isPriv)` to `∀ ω, RunsTo` (deriving `hNoClear`
automatically when procedure `0` never reaches `dp.fClear`, and bounding `ops.length ≤ costA`). -/
theorem detDict_combine_runsToO {w κ : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (hdet : p.IsDeterministic)
    (hS : DetDictSpecs w p dp isPriv) (hcb : dp.colorBound = some κ)
    {input : List ℕ} (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    {ds₀ ds' : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    {ωA : ℕ → Bool} {out : List ℕ} {costA : ℕ}
    (hRunO : RunsToO (rdictOracle w dp isPriv) w p ds₀ input ωA out ds' costA)
    (hNoClear : ∀ g, p.Reaches 0 g → g ≠ dp.fClear)
    (hKeys : ∀ ops, ModelAccepts (rdictModel w dp isPriv) ds₀ ops ds' → OpsKeysInCap dp ops) :
    ∀ ω : ℕ → Bool, ∃ cost, RunsTo w p input ω out cost ∧
      cost ≤ costA + detDictSeqCost κ costA := by
  obtain ⟨ops, hAcc, hRunLog⟩ := runsToO_ofModel_to_withLog hRunO []
  rw [List.nil_append] at hRunLog
  have hO : RunsOracle w p dp.isHash isPriv (rdictModel w dp isPriv) ds₀ input ωA out costA ops :=
    runsToO_ofModel_withLog_to_runsOracle hRunLog
  have hnc : ∀ c ∈ ops, c.1 ≠ dp.fClear := by
    obtain ⟨o, st', hrun, _, _⟩ := runsToO_iff_exists_runsO.mp hRunLog
    obtain ⟨fuel, hf⟩ := hrun
    have hall : (Stmt.call 0 0 [.const input.length]).AllCalls p (fun g => g ≠ dp.fClear) := by
      intro f hf_dir k hfk
      simp only [Stmt.DirectCalls] at hf_dir
      subst hf_dir
      exact hNoClear k hfk
    exact Vizing.DictWrap.execO_ofModel_withLog_allCalls hall (fun _ h => by cases h) hf
  have hlen_le : ops.length ≤ costA := runsOracle_ops_length_le hO
  intro ω
  obtain ⟨cost, hrun, hcost⟩ :=
    detDict_combine_runsOracle hdet hS hcb hwords hpriv_in hclosed hO hnc (hKeys ops hAcc) ω
  refine ⟨cost, hrun, le_trans hcost (Nat.add_le_add_left ?_ costA)⟩
  simp only [detDictSeqCost]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlen_le)

/-- Entry-level deterministic combine from `OMeets (rdictOracle w dp isPriv) w p 0 (entryOSpec ...)`:
for every `ω : ℕ → Bool`, `p` halts on `input` with a good output in
`cost ≤ (T_A input + 2) + detDictSeqCost κ (T_A input + 2)` steps. -/
theorem detDict_combine_omeets_entry {w κ : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {T_A : List ℕ → ℕ} {Good : List ℕ → Vizing.DS9.DictState → List ℕ → Vizing.DS9.DictState → Prop}
    (hdet : p.IsDeterministic)
    (hS : DetDictSpecs w p dp isPriv) (hcb : dp.colorBound = some κ)
    (hhash0 : dp.isHash 0 = false)
    (hp : OMeets (rdictOracle w dp isPriv) w p 0 (entryOSpec (rdictOracle w dp isPriv) w T_A Good))
    {input : List ℕ} (hlen : input.length < 2 ^ w) (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    {ds₀ : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    (hNoClear : ∀ g, p.Reaches 0 g → g ≠ dp.fClear)
    (hKeys : ∀ ds' ops, ModelAccepts (rdictModel w dp isPriv) ds₀ ops ds' → OpsKeysInCap dp ops) :
    ∀ ω : ℕ → Bool, ∃ out cost, RunsTo w p input ω out cost ∧
      (∃ ds', Good input ds₀ out ds') ∧
      cost ≤ (T_A input + 2) + detDictSeqCost κ (T_A input + 2) := by
  have hO0 : (rdictOracle w dp isPriv).call 0 = none := rdictOracle_call_of_not_isHash hhash0
  obtain ⟨out, ds', costA, hRunO, hGood, hcostA⟩ :=
    runsToO_of_omeets_entry hO0 hp hlen hwords hpriv_in ds₀ (fun _ => false)
  intro ω
  obtain ⟨cost, hrun, hcost⟩ :=
    detDict_combine_runsToO hdet hS hcb hwords hpriv_in hclosed hRunO hNoClear (hKeys ds') ω
  refine ⟨out, cost, hrun, ⟨ds', hGood⟩, le_trans hcost ?_⟩
  refine Nat.add_le_add hcostA ?_
  simp only [detDictSeqCost]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcostA)

/-! ### Key-bound combine theorems (no `OpsKeysInCap` hypothesis) -/

/-- Any terminating `RunsOracle` run accepts its logged operation sequence `ops` under `M`. -/
theorem runsOracle_accepts {σ : Type} {w : ℕ} {p : Program} {isHash isPriv : ℕ → Bool}
    {M : DictModel σ} {ds₀ : σ} {input : List ℕ} {ωA : ℕ → Bool} {out : List ℕ} {costA : ℕ}
    {ops : List (ℕ × List ℕ)}
    (h : RunsOracle w p isHash isPriv M ds₀ input ωA out costA ops) :
    ∃ ds', ModelAccepts M ds₀ ops ds' := by
  obtain ⟨fuel, hrun⟩ := h
  unfold runOracle at hrun
  cases hex : execOracle w p isHash isPriv M ωA fuel (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } ds₀ with
  | none => rw [hex] at hrun; cases hrun
  | some res =>
    rcases res with ⟨o, st, ds₁, cA, ops₁⟩
    rw [hex] at hrun
    dsimp only at hrun
    split_ifs at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨-, -, rfl⟩ := hrun
    exact ⟨ds₁, (execOracle_accepts_and_ops_le hex).1⟩

/-- Key-bound variant of `detDict_combine_runsOracle`: when `dp.keyBound = some B`, `OpsKeysInCap`
is derived automatically from `RunsOracle` via `opsKeysInCap_of_modelAccepts`. -/
theorem detDict_combine_runsOracle_of_keyBound {w κ B : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool}
    (hdet : p.IsDeterministic)
    (hS : DetDictSpecs w p dp isPriv) (hcb : dp.colorBound = some κ) (hkb : dp.keyBound = some B)
    {input : List ℕ} (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    {ds₀ : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    {ωA : ℕ → Bool} {out : List ℕ} {costA : ℕ} {ops : List (ℕ × List ℕ)}
    (hO : RunsOracle w p dp.isHash isPriv (rdictModel w dp isPriv) ds₀ input ωA out costA ops)
    (hNoClear : ∀ c ∈ ops, c.1 ≠ dp.fClear) :
    ∀ ω : ℕ → Bool, ∃ cost, RunsTo w p input ω out cost ∧
      cost ≤ costA + detDictSeqCost κ ops.length := by
  obtain ⟨_, hAcc⟩ := runsOracle_accepts hO
  exact detDict_combine_runsOracle hdet hS hcb hwords hpriv_in hclosed hO hNoClear
    (opsKeysInCap_of_modelAccepts hS.hDistinct hkb hclosed hAcc)

/-- Key-bound variant of `detDict_combine_runsToO`: when `dp.keyBound = some B`, no `OpsKeysInCap`
assumption is required. -/
theorem detDict_combine_runsToO_of_keyBound {w κ B : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool}
    (hdet : p.IsDeterministic)
    (hS : DetDictSpecs w p dp isPriv) (hcb : dp.colorBound = some κ) (hkb : dp.keyBound = some B)
    {input : List ℕ} (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    {ds₀ ds' : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    {ωA : ℕ → Bool} {out : List ℕ} {costA : ℕ}
    (hRunO : RunsToO (rdictOracle w dp isPriv) w p ds₀ input ωA out ds' costA)
    (hNoClear : ∀ g, p.Reaches 0 g → g ≠ dp.fClear) :
    ∀ ω : ℕ → Bool, ∃ cost, RunsTo w p input ω out cost ∧
      cost ≤ costA + detDictSeqCost κ costA :=
  detDict_combine_runsToO hdet hS hcb hwords hpriv_in hclosed hRunO hNoClear
    (fun _ hAcc => opsKeysInCap_of_modelAccepts hS.hDistinct hkb hclosed hAcc)

/-- Explicit multiplicative constant for the entry-level assembly cost bound
`T_A input + detDictAssemblyConst * (T_A input + 1) * (Nat.log 2 (κ + 1) + 1)`. -/
def detDictAssemblyConst : ℕ := 2 * detDictOpConst + 2

theorem detDictAssemblyConst_eq : detDictAssemblyConst = 8782 := by
  decide

theorem detDict_entry_cost_le (T_A κ : ℕ) :
    (T_A + 2) + detDictSeqCost κ (T_A + 2) ≤
    T_A + detDictAssemblyConst * (T_A + 1) * (Nat.log 2 (κ + 1) + 1) := by
  simp only [detDictSeqCost, detDictAssemblyConst]
  set L := Nat.log 2 (κ + 1) + 1
  have hL : 1 ≤ L := Nat.succ_le_succ (Nat.zero_le _)
  have h1 : 2 ≤ 2 * (T_A + 1) * L := by nlinarith
  have h2 : detDictOpConst * (T_A + 2) * L ≤ 2 * detDictOpConst * (T_A + 1) * L := by
    have hT : T_A + 2 ≤ 2 * (T_A + 1) := by omega
    have hmul : detDictOpConst * (T_A + 2) ≤ detDictOpConst * (2 * (T_A + 1)) :=
      Nat.mul_le_mul_left detDictOpConst hT
    calc detDictOpConst * (T_A + 2) * L
        ≤ detDictOpConst * (2 * (T_A + 1)) * L := Nat.mul_le_mul_right L hmul
      _ = 2 * detDictOpConst * (T_A + 1) * L := by ring
  have hsplit : (2 * detDictOpConst + 2) * (T_A + 1) * L =
      2 * detDictOpConst * (T_A + 1) * L + 2 * (T_A + 1) * L := by ring
  omega

/-- Key-bound entry-level deterministic combine from `OMeets (rdictOracle w dp isPriv) w p 0`:
when `dp.colorBound = some κ` and `dp.keyBound = some B`, no `OpsKeysInCap` hypothesis is needed,
and for every `ω : ℕ → Bool`, `p` halts on `input` with a good output in
`cost ≤ T_A input + detDictAssemblyConst * (T_A input + 1) * (Nat.log 2 (κ + 1) + 1)` steps. -/
theorem detDict_combine_omeets_entry_of_keyBound {w κ B : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool}
    {T_A : List ℕ → ℕ} {Good : List ℕ → Vizing.DS9.DictState → List ℕ → Vizing.DS9.DictState → Prop}
    (hdet : p.IsDeterministic)
    (hS : DetDictSpecs w p dp isPriv) (hcb : dp.colorBound = some κ) (hkb : dp.keyBound = some B)
    (hhash0 : dp.isHash 0 = false)
    (hp : OMeets (rdictOracle w dp isPriv) w p 0 (entryOSpec (rdictOracle w dp isPriv) w T_A Good))
    {input : List ℕ} (hlen : input.length < 2 ^ w) (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    {ds₀ : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    (hNoClear : ∀ g, p.Reaches 0 g → g ≠ dp.fClear) :
    ∀ ω : ℕ → Bool, ∃ out cost, RunsTo w p input ω out cost ∧
      (∃ ds', Good input ds₀ out ds') ∧
      cost ≤ T_A input + detDictAssemblyConst * (T_A input + 1) * (Nat.log 2 (κ + 1) + 1) := by
  intro ω
  obtain ⟨out, cost, hrun, hgood, hcost⟩ :=
    detDict_combine_omeets_entry hdet hS hcb hhash0 hp hlen hwords hpriv_in hclosed hNoClear
      (fun _ _ hAcc => opsKeysInCap_of_modelAccepts hS.hDistinct hkb hclosed hAcc) ω
  exact ⟨out, cost, hrun, hgood, le_trans hcost (detDict_entry_cost_le (T_A input) κ)⟩

/-- Whole-program entry theorem under an oracle for `entryOSpecFor` (structured valid inputs
`x : α` encoded as `enc x` with precondition `Valid x ds₀`). -/
theorem runsToO_of_omeets_entryFor {σ : Type} {α : Type*} {O : Oracle σ} {w : ℕ} {p : Program}
    {enc : α → List ℕ} {Valid : α → σ → Prop} {T : α → ℕ}
    {Good : α → σ → List ℕ → σ → Prop}
    (hO0 : O.call 0 = none) (hp : OMeets O w p 0 (entryOSpecFor O w enc Valid T Good))
    {x : α} {ds₀ : σ} (hvalid : Valid x ds₀)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    (hpriv_in : ∀ i < (enc x).length, O.isPriv i = false) (ω : ℕ → Bool) :
    ∃ out ds' cost, RunsToO O w p ds₀ (enc x) ω out ds' cost ∧
      Good x ds₀ out ds' ∧ cost ≤ T x + 2 := by
  simp only [OMeets, hO0] at hp
  obtain ⟨body, hproc, ht⟩ := hp
  obtain ⟨h₁, hl₁, hin₁, hok₁⟩ :=
    Assn.exists_list_of_listAt (w := w) (listAt_initMem (enc x)) (by omega)
  let S_free : Set ℕ := {a | (enc x).length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false}
  let h₂ : Heap := Heap.restrict S_free (fun _ => 0)
  have hd₁₂ : h₁.Disjoint h₂ := by
    intro a
    by_cases ha : a < (enc x).length
    · refine Or.inr ?_
      simp [h₂, Heap.restrict, S_free, Nat.not_le.mpr ha]
    · refine Or.inl ?_
      by_contra hne
      have := Assn.list_dom hl₁ hne
      omega
  have hokO₁ : h₁.AddrOkO O.isPriv w := by
    intro a v ha
    have hmem := Assn.list_dom hl₁ (b := a) (by simp [ha])
    exact ⟨hok₁ a v ha, hpriv_in a (by omega)⟩
  have hokO₂ : h₂.AddrOkO O.isPriv w := by
    intro a v ha
    by_cases hS : a ∈ S_free
    · exact ⟨hS.2.1, hS.2.2⟩
    · simp [h₂, Heap.restrict, hS] at ha
  have hin₂ : h₂.In (initMem (enc x)) := by
    refine Heap.in_restrict.mpr fun a ha => ?_
    exact zeroFrom_initMem (enc x) a ha.1
  have hcells : Assn.cells S_free (fun _ => 0) h₂ 0 := ⟨rfl, rfl⟩
  have hmem : ∀ a, initMem (enc x) a < 2 ^ w := initMem_words_lt hwords
  have hpre : (⌜argRegs [(enc x).length] = argRegs [(enc x).length] ∧ ds₀ = ds₀⌝ *
      (entryOSpecFor O w enc Valid T Good).pre x [(enc x).length] ds₀) (h₁.union h₂) (T x) := by
    refine Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, Assn.pure_credits_apply.mpr ⟨⟨rfl, hvalid⟩, ?_⟩⟩
    rw [sub_self]
    exact Assn.mul_intro hd₁₂ hl₁ hcells
  obtain ⟨o, st', ds', k, h', hrun, ⟨c', hq⟩, hin', hok', -, -, -, hk⟩ :=
    (ht x [(enc x).length] ds₀).runs
      (fun _ _ _ => Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
      (st := startState [(enc x).length] (initMem (enc x)) 0) hpre
      ((Heap.in_union hd₁₂).mpr ⟨hin₁, hin₂⟩) (Heap.addrOkO_union.mpr ⟨hokO₁, hokO₂⟩)
      (wordsOk_startState (by simpa using hlen) hmem) ω
  obtain ⟨h_out, h_gc, c₁, c₂, hd, rfl, -, hpost, -⟩ := hq
  obtain ⟨out, hout⟩ := (Assn.iSup_apply _ _ _).mp hpost
  obtain ⟨⟨hv, hgood⟩, hlo⟩ := Assn.pure_mul_apply.mp hout
  have hat : ListAt st'.mem 0 out := Assn.listAt_of_list hlo ((Heap.in_union hd).mp hin').1
  have hok_out : h_out.AddrOkO O.isPriv w := (Heap.addrOkO_union.mp hok').1
  refine ⟨out, ds', argsSize [.const (enc x).length] + k + 1, ?_, hgood, ?_⟩
  · refine runsToO_iff_exists_runsO.mpr ⟨.normal,
      { st' with regs := Function.update (fun _ => 0) 0 o.value },
      (runsO_call_proc_iff hO0).mpr ⟨[(enc x).length], body, o, st', k,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, hlen], hproc, hrun, rfl, rfl, rfl⟩, ?_, ?_⟩
    · simp only [Function.update_self, List.all_eq_true, List.mem_range, Bool.not_eq_true']
      intro i hi
      rw [hv] at hi
      obtain ⟨g₁, g₂, _, _, _, rfl, -, ⟨rfl, -⟩, -⟩ :=
        Assn.list_le_pointsTo hi h_out c₁ hlo
      have hok_g₁ := (Heap.addrOkO_union.mp hok_out).1
      simpa using (Heap.addrOkO_single.mp hok_g₁).2
    · simp only [Function.update_self]
      refine List.ext_getElem (by simp [hv]) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range]
      simpa using (hat i hi).symm
  · simp only [argsSize, Expr.size]; omega

/-- Key-bound entry-level deterministic combine from `OMeets` on `entryOSpecFor` (for structured
valid inputs `x : α` with precondition `Valid x ds₀`, matching `Vizing/Sec10Prog/MainProg.lean`). -/
theorem detDict_combine_omeets_entryFor_of_keyBound {α : Type*} {w κ B : ℕ} {p : Program}
    {dp : RDictProcs} {isPriv : ℕ → Bool}
    {enc : α → List ℕ} {Valid : α → Vizing.DS9.DictState → Prop} {T_A : α → ℕ}
    {Good : α → Vizing.DS9.DictState → List ℕ → Vizing.DS9.DictState → Prop}
    (hdet : p.IsDeterministic)
    (hS : DetDictSpecs w p dp isPriv) (hcb : dp.colorBound = some κ) (hkb : dp.keyBound = some B)
    (hhash0 : dp.isHash 0 = false)
    (hp : OMeets (rdictOracle w dp isPriv) w p 0
      (entryOSpecFor (rdictOracle w dp isPriv) w enc Valid T_A Good))
    {x : α} {ds₀ : Vizing.DS9.DictState} (hvalid : Valid x ds₀) (hclosed : ds₀ (3, 0) = none)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    (hpriv_in : ∀ a < (enc x).length, isPriv a = false)
    (hNoClear : ∀ g, p.Reaches 0 g → g ≠ dp.fClear) :
    ∀ ω : ℕ → Bool, ∃ out cost, RunsTo w p (enc x) ω out cost ∧
      (∃ ds', Good x ds₀ out ds') ∧
      cost ≤ T_A x + detDictAssemblyConst * (T_A x + 1) * (Nat.log 2 (κ + 1) + 1) := by
  have hO0 : (rdictOracle w dp isPriv).call 0 = none := rdictOracle_call_of_not_isHash hhash0
  obtain ⟨out, ds', costA, hRunO, hGood, hcostA⟩ :=
    runsToO_of_omeets_entryFor hO0 hp hvalid hlen hwords hpriv_in (fun _ => false)
  intro ω
  obtain ⟨cost, hrun, hcost⟩ :=
    detDict_combine_runsToO_of_keyBound hdet hS hcb hkb hwords hpriv_in hclosed hRunO hNoClear ω
  refine ⟨out, cost, hrun, ⟨ds', hGood⟩, le_trans hcost (le_trans ?_ (detDict_entry_cost_le (T_A x) κ))⟩
  refine Nat.add_le_add hcostA ?_
  simp only [detDictSeqCost]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcostA)

end VizingDet.Dict
