module

public import Vizing.Sec7Prog.ExtendBridge
public import VizingDet.DS.Dict.Module

/-!
# Deterministic Section 7 & DS9 bridge (`DetSec7Bridge`)

In `VizingNearLinear`, `Vizing.DS9.DS9Placed` and `Vizing.Sec7Prog.Sec7Placed` include
`ds9SampleMod` (`uSampleFan`) and `ds9RandLeafMod` (`randBelowMask`), which contain `Stmt.rand`
and therefore cannot appear inside a deterministic (`Program.IsDeterministic`) program `p`.
However, none of `sec7ProgMod`, `fanProgUMod`, `fanCommonMod`, `ds9DetMod`, `dllMod`, `vsetsMod`,
`idxSetMod`, or `colorCountMod` contains `Stmt.rand` or calls `uSampleFan` / `randBelowMask`.

This module defines **`DetDS9Placed`** and **`DetSec7Placed`** (omitting `ds9SampleMod` and
`ds9RandLeafMod`) for any closed deterministic program `p`, and proves:

* **`OMeets.of_prefix_closed`**: any `OMeets` judgment on an extension `p'` that agrees with `p` on
  all indices `< p.procs.length` pulls back verbatim to `p` whenever `p` is call-closed (`p.Closed`).
* **`detSec7_constructUFansProgMeets`**: discharges `ConstructUFansProgMeets sec7ConstructUFansProgCfg`
  directly on the deterministic program `p` for arbitrary `(memSize, kMin, colorBound, keyBound)`.
* **`detDS9_ds9Init_omeets`** and **`detDS9_ds9Clear_omeets`**: discharges `ds9Init` and `ds9Clear`
  directly on the deterministic program `p` for arbitrary `(memSize, kMin, colorBound, keyBound)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 Vizing.ExtendProg Vizing.Sec7Prog Vizing.FanProg VizingDet.Dict

namespace VizingDet.Prog

/-! ### 1. Call-closed program prefix pullback (`OMeets.of_prefix_closed`) -/

/-- Every procedure body in `p` only calls procedure indices strictly below `p.procs.length`. -/
def ProgramClosed (p : Program) : Prop :=
  ∀ f < p.procs.length, ∀ s, p.procs[f]? = some s → ∀ g, s.DirectCalls g → g < p.procs.length

/-- Statement-level closure: every direct call in `s` targets an index `< N`. -/
private def stmtCallsLt (N : ℕ) (s : Stmt) : Prop :=
  ∀ g, s.DirectCalls g → g < N

private theorem execO_of_prefix_closed {σ : Type} {O : Oracle σ} {w : ℕ} {p p' : Program}
    {ω : ℕ → Bool}
    (hpref : ∀ i < p.procs.length, p'.procs[i]? = p.procs[i]?)
    (hclosed : ProgramClosed p) :
    ∀ fuel s st ds res,
      stmtCallsLt p.procs.length s →
      execO O w p' ω fuel s st ds = some res →
      execO O w p ω fuel s st ds = some res := by
  intro fuel
  induction fuel with
  | zero => intro s st ds res _ h; simp [execO] at h
  | succ fuel ih =>
    intro s st ds res hs h
    cases s with
    | nop | assign _ _ | store _ _ | rand _ | ret _ =>
      simpa [execO] using h
    | seq s₁ s₂ =>
      simp only [execO] at h ⊢
      have hs₁ : stmtCallsLt p.procs.length s₁ := fun g hg => hs g (Or.inl hg)
      have hs₂ : stmtCallsLt p.procs.length s₂ := fun g hg => hs g (Or.inr hg)
      cases h1 : execO O w p' ω fuel s₁ st ds with
      | none => simp [h1] at h
      | some r1 =>
        rcases r1 with ⟨o₁, st₁, ds₁, c₁⟩
        rw [ih s₁ st ds _ hs₁ h1]
        simp only [h1] at h ⊢
        cases o₁ with
        | returned v => exact h
        | normal =>
          dsimp only at h ⊢
          cases h2 : execO O w p' ω fuel s₂ st₁ ds₁ with
          | none => simp [h2] at h
          | some r2 =>
            rcases r2 with ⟨o₂, st₂, ds₂, c₂⟩
            rw [ih s₂ st₁ ds₁ _ hs₂ h2]
            simpa [h2] using h
    | cond e s₁ s₂ =>
      simp only [execO] at h ⊢
      have hs₁ : stmtCallsLt p.procs.length s₁ := fun g hg => hs g (Or.inl hg)
      have hs₂ : stmtCallsLt p.procs.length s₂ := fun g hg => hs g (Or.inr hg)
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        split_ifs at h ⊢ with hv
        · cases h2 : execO O w p' ω fuel s₂ st ds with
          | none => simp [h2] at h
          | some r2 =>
            rw [ih s₂ st ds _ hs₂ h2]
            simpa [h2] using h
        · cases h1 : execO O w p' ω fuel s₁ st ds with
          | none => simp [h1] at h
          | some r1 =>
            rw [ih s₁ st ds _ hs₁ h1]
            simpa [h1] using h
    | loop e body =>
      simp only [execO] at h ⊢
      have hb : stmtCallsLt p.procs.length body := fun g hg => hs g hg
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        split_ifs at h ⊢ with hv
        · exact h
        · cases h1 : execO O w p' ω fuel body st ds with
          | none => simp [h1] at h
          | some r1 =>
            rcases r1 with ⟨o₁, st₁, ds₁, c₁⟩
            rw [ih body st ds _ hb h1]
            simp only [h1] at h ⊢
            cases o₁ with
            | returned v' => exact h
            | normal =>
              dsimp only at h ⊢
              cases h2 : execO O w p' ω fuel (.loop e body) st₁ ds₁ with
              | none => simp [h2] at h
              | some r2 =>
                rw [ih (.loop e body) st₁ ds₁ _ hs h2]
                simpa [h2] using h
    | call r f args =>
      simp only [execO] at h ⊢
      have hf_lt : f < p.procs.length := hs f rfl
      cases ha : WordRAM.evalArgsOut w O.isPriv st args with
      | none => simp [ha] at h
      | some vs =>
        simp only [ha] at h ⊢
        cases ho : O.call f with
        | some fn => simpa [ho] using h
        | none =>
          simp only [ho] at h ⊢
          rw [hpref f hf_lt] at h
          cases hp : p.procs[f]? with
          | none => simp [hp] at h
          | some body =>
            simp only [hp] at h ⊢
            have hbody_cl : stmtCallsLt p.procs.length body := hclosed f hf_lt body hp
            cases hb : execO O w p' ω fuel body { mem := st.mem, regs := fun i => vs.getD i 0, pos := st.pos } ds with
            | none =>
              rw [hb] at h; cases h
            | some r1 =>
              rw [hb] at h
              rw [ih body _ ds _ hbody_cl hb]
              exact h

private theorem otri_of_prefix_closed {σ : Type} {O : Oracle σ} {w : ℕ} {p p' : Program}
    {P : Regs → σ → Assn} {s : Stmt} {Q : Outcome → Regs → σ → Assn}
    (hpref : ∀ i < p.procs.length, p'.procs[i]? = p.procs[i]?)
    (hclosed : ProgramClosed p) (hs : stmtCallsLt p.procs.length s)
    (htri : OTri O w p' P s Q) :
    OTri O w p P s Q := by
  intro st ds ω h hf c hpre hdisj hin hok hw
  obtain ⟨o, st', ds', k, h', c', ⟨fuel, hex⟩, hpost, hdisj', hin', hok', hk⟩ :=
    htri st ds ω h hf c hpre hdisj hin hok hw
  exact ⟨o, st', ds', k, h', c', ⟨fuel, execO_of_prefix_closed hpref hclosed fuel s st ds _ hs hex⟩,
    hpost, hdisj', hin', hok', hk⟩

/-- Pull back an `OMeets` specification from any extension `p'` agreeing with `p` on all indices
`< p.procs.length`, provided `p` is call-closed (`ProgramClosed p`). -/
theorem omeets_of_prefix_closed {σ : Type} {α : Type} {O : Oracle σ} {w : ℕ} {p p' : Program}
    {f : ℕ} {S : OSpec σ α}
    (hpref : ∀ i < p.procs.length, p'.procs[i]? = p.procs[i]?)
    (hclosed : ProgramClosed p) (hf : f < p.procs.length)
    (hm : OMeets O w p' f S) :
    OMeets O w p f S := by
  unfold OMeets at hm ⊢
  cases ho : O.call f with
  | some fn => simpa [ho] using hm
  | none =>
    simp only [ho] at hm ⊢
    obtain ⟨body, hbody', htri⟩ := hm
    rw [hpref f hf] at hbody'
    refine ⟨body, hbody', fun x args ds =>
      otri_of_prefix_closed hpref hclosed (hclosed f hf body hbody') (htri x args ds)⟩

/-! ### 2. Deterministic placement bundles (`DetDS9Placed`, `DetSec7Placed`) -/

/-- Deterministic DS9 placement: all deterministic Section 9 modules (`ds9DetMod`, `dllMod`,
`vsetsMod`, `idxSetMod`, `colorCountMod`) placed in `p`, WITHOUT `ds9SampleMod` or `ds9RandLeafMod`. -/
structure DetDS9Placed (p : Program) (idx : String → ℕ) : Prop where
  det : ds9DetMod.Placed p idx
  dll : dllMod.Placed p idx
  vsets : vsetsMod.Placed p idx
  idxSet : idxSetMod.Placed p idx
  cc : colorCountMod.Placed p idx
  rdictDistinct : (rdictProcsOfIdx idx).Distinct
  rdictLt :
    idx "rdictInit" < p.procs.length ∧
    idx "rdictLookup" < p.procs.length ∧
    idx "rdictInsert" < p.procs.length ∧
    idx "rdictDelete" < p.procs.length ∧
    idx "rdictClear" < p.procs.length
  notHash : ∀ name ∈ linkNames [ds9DetMod, dllMod, vsetsMod, idxSetMod, colorCountMod],
    (rdictProcsOfIdx idx).isHash (idx name) = false

/-- Deterministic Section 7 placement: `sec7ProgMod`, `fanProgUMod`, `fanCommonMod`, and
`DetDS9Placed` in a call-closed deterministic program `p`. -/
structure DetSec7Placed (p : Program) (idx : String → ℕ) : Prop where
  closed : ProgramClosed p
  sec7 : sec7ProgMod.Placed p idx
  fanU : fanProgUMod.Placed p idx
  fanCommon : fanCommonMod.Placed p idx
  ds9 : DetDS9Placed p idx
  notHashSec7 : ∀ nm ∈ sec7ProgMod.names, (rdictProcsOfIdx idx).isHash (idx nm) = false
  notHashFanU : ∀ nm ∈ fanProgUMod.names, (rdictProcsOfIdx idx).isHash (idx nm) = false
  notHashFanCommon : ∀ nm ∈ fanCommonMod.names, (rdictProcsOfIdx idx).isHash (idx nm) = false

/-! ### 3. Proof-only ghost extension (`ghostSampleProg`, `ghostSampleIdx`) -/

private def ghostSampleProg (p : Program) : Program :=
  ⟨p.procs ++ [uSampleFan (p.procs.length + 1), randBelowMask]⟩

private def ghostSampleIdx (p : Program) (idx : String → ℕ) (nm : String) : ℕ :=
  if nm = "uSampleFan" then p.procs.length
  else if nm = "randBelowMask" then p.procs.length + 1
  else idx nm

private theorem ghostSampleProg_pref (p : Program) :
    ∀ i < p.procs.length, (ghostSampleProg p).procs[i]? = p.procs[i]? := by
  intro i hi
  simp [ghostSampleProg, List.getElem?_append_left hi]

private theorem ghostSample_rdictProcs_eq (p : Program) (idx : String → ℕ)
    (memSize : ℕ → ℕ) (kMin : ℕ) (cb kb : Option ℕ) :
    rdictProcsOfIdx (ghostSampleIdx p idx) memSize kMin cb kb =
      rdictProcsOfIdx idx memSize kMin cb kb := by
  simp [rdictProcsOfIdx, ghostSampleIdx]

private theorem placed_ghostSample_of_noRef {m : Module String} {p : Program} {idx : String → ℕ}
    (hm : m.Placed p idx)
    (hnames : ∀ nm b, (nm, b) ∈ m.procs →
      nm ≠ "uSampleFan" ∧ nm ≠ "randBelowMask" ∧ b (ghostSampleIdx p idx) = b idx) :
    m.Placed (ghostSampleProg p) (ghostSampleIdx p idx) := by
  intro nm b hmem
  obtain ⟨hne1, hne2, hbeq⟩ := hnames nm b hmem
  have hget := hm nm b hmem
  have hlt : idx nm < p.procs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
    cases hget
  have hidx : ghostSampleIdx p idx nm = idx nm := by simp [ghostSampleIdx, hne1, hne2]
  rw [hidx, ghostSampleProg_pref p (idx nm) hlt, hbeq]
  exact hget

private theorem ghostSample_not_mem_names {m : Module String}
    (h1 : "uSampleFan" ∉ m.names) (h2 : "randBelowMask" ∉ m.names)
    (nm : String) (b : Body String) (hmem : (nm, b) ∈ m.procs) :
    nm ≠ "uSampleFan" ∧ nm ≠ "randBelowMask" := by
  have hnm : nm ∈ m.names := List.mem_map.mpr ⟨(nm, b), hmem, rfl⟩
  exact ⟨fun h => h1 (h ▸ hnm), fun h => h2 (h ▸ hnm)⟩

private theorem DetSec7Placed.toGhostSec7Placed {p : Program} {idx : String → ℕ}
    (hP : DetSec7Placed p idx) :
    Sec7Placed (ghostSampleProg p) (ghostSampleIdx p idx) := by
  have hidx_ne : ∀ nm, nm ≠ "uSampleFan" → nm ≠ "randBelowMask" →
      ghostSampleIdx p idx nm = idx nm := fun nm h1 h2 => by simp [ghostSampleIdx, h1, h2]
  have hsec7 : sec7ProgMod.Placed (ghostSampleProg p) (ghostSampleIdx p idx) :=
    placed_ghostSample_of_noRef hP.sec7 fun nm b hmem => by
      simp only [sec7ProgMod, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      repeat
        first
        | (rcases hmem with ⟨rfl, rfl⟩ | hmem; · exact ⟨by decide, by decide, rfl⟩)
        | (rcases hmem with ⟨rfl, rfl⟩; exact ⟨by decide, by decide, rfl⟩)
  have hfanU : fanProgUMod.Placed (ghostSampleProg p) (ghostSampleIdx p idx) :=
    placed_ghostSample_of_noRef hP.fanU fun nm b hmem => by
      simp only [fanProgUMod, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      repeat
        first
        | (rcases hmem with ⟨rfl, rfl⟩ | hmem; · exact ⟨by decide, by decide, rfl⟩)
        | (rcases hmem with ⟨rfl, rfl⟩; exact ⟨by decide, by decide, rfl⟩)
  have hfanC : fanCommonMod.Placed (ghostSampleProg p) (ghostSampleIdx p idx) :=
    placed_ghostSample_of_noRef hP.fanCommon fun nm b hmem => by
      simp only [fanCommonMod, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      repeat
        first
        | (rcases hmem with ⟨rfl, rfl⟩ | hmem; · exact ⟨by decide, by decide, rfl⟩)
        | (rcases hmem with ⟨rfl, rfl⟩; exact ⟨by decide, by decide, rfl⟩)
  have hdet : ds9DetMod.Placed (ghostSampleProg p) (ghostSampleIdx p idx) :=
    placed_ghostSample_of_noRef hP.ds9.det fun nm b hmem => by
      simp only [ds9DetMod, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      repeat
        first
        | (rcases hmem with ⟨rfl, rfl⟩ | hmem; · exact ⟨by decide, by decide, rfl⟩)
        | (rcases hmem with ⟨rfl, rfl⟩; exact ⟨by decide, by decide, rfl⟩)
  have hdll : dllMod.Placed (ghostSampleProg p) (ghostSampleIdx p idx) :=
    placed_ghostSample_of_noRef hP.ds9.dll fun nm b hmem => by
      simp only [dllMod, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      repeat
        first
        | (rcases hmem with ⟨rfl, rfl⟩ | hmem; · exact ⟨by decide, by decide, rfl⟩)
        | (rcases hmem with ⟨rfl, rfl⟩; exact ⟨by decide, by decide, rfl⟩)
  have hvsets : vsetsMod.Placed (ghostSampleProg p) (ghostSampleIdx p idx) :=
    placed_ghostSample_of_noRef hP.ds9.vsets fun nm b hmem => by
      simp only [vsetsMod, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      repeat
        first
        | (rcases hmem with ⟨rfl, rfl⟩ | hmem; · exact ⟨by decide, by decide, rfl⟩)
        | (rcases hmem with ⟨rfl, rfl⟩; exact ⟨by decide, by decide, rfl⟩)
  have hidxSet : idxSetMod.Placed (ghostSampleProg p) (ghostSampleIdx p idx) :=
    placed_ghostSample_of_noRef hP.ds9.idxSet fun nm b hmem => by
      simp only [idxSetMod, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      repeat
        first
        | (rcases hmem with ⟨rfl, rfl⟩ | hmem; · exact ⟨by decide, by decide, rfl⟩)
        | (rcases hmem with ⟨rfl, rfl⟩; exact ⟨by decide, by decide, rfl⟩)
  have hcc : colorCountMod.Placed (ghostSampleProg p) (ghostSampleIdx p idx) :=
    placed_ghostSample_of_noRef hP.ds9.cc fun nm b hmem => by
      simp only [colorCountMod, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      repeat
        first
        | (rcases hmem with ⟨rfl, rfl⟩ | hmem; · exact ⟨by decide, by decide, rfl⟩)
        | (rcases hmem with ⟨rfl, rfl⟩; exact ⟨by decide, by decide, rfl⟩)
  have hsample : ds9SampleMod.Placed (ghostSampleProg p) (ghostSampleIdx p idx) := by
    intro nm b hmem
    simp only [ds9SampleMod, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    simp [ghostSampleProg, ghostSampleIdx]
  have hrand : ds9RandLeafMod.Placed (ghostSampleProg p) (ghostSampleIdx p idx) := by
    intro nm b hmem
    simp only [ds9RandLeafMod, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    simp [ghostSampleProg, ghostSampleIdx]
  have hnotHash_ds9 : ∀ name ∈ linkNames ds9CoreMods,
      (rdictProcsOfIdx (ghostSampleIdx p idx)).isHash (ghostSampleIdx p idx name) = false := by
    intro name hmem
    rw [ghostSample_rdictProcs_eq]
    by_cases hs : name = "uSampleFan"
    · subst hs
      rw [RDictProcs.isHash_eq_false_iff]
      simp only [ghostSampleIdx, ↓reduceIte, rdictProcsOfIdx]
      have := hP.ds9.rdictLt; omega
    · by_cases hr : name = "randBelowMask"
      · subst hr
        rw [RDictProcs.isHash_eq_false_iff]
        simp only [ghostSampleIdx, show ("randBelowMask" : String) ≠ "uSampleFan" by decide,
          ↓reduceIte, rdictProcsOfIdx]
        have := hP.ds9.rdictLt; omega
      · rw [hidx_ne name hs hr]
        refine hP.ds9.notHash name ?_
        have hmem' : name ∈ ds9DetMod.names ∨ name ∈ ds9SampleMod.names ∨ name ∈ dllMod.names ∨
            name ∈ vsetsMod.names ∨ name ∈ idxSetMod.names ∨ name ∈ colorCountMod.names ∨
            name ∈ ds9RandLeafMod.names := by
          simpa [ds9CoreMods, linkNames, linkProcs, Module.names] using hmem
        have hns : name ∉ ds9SampleMod.names := by simp [ds9SampleMod, Module.names, hs]
        have hnr : name ∉ ds9RandLeafMod.names := by simp [ds9RandLeafMod, Module.names, hr]
        rcases hmem' with h | h | h | h | h | h | h
        · simp [linkNames, linkProcs, Module.names] at h ⊢; exact Or.inl h
        · exact absurd h hns
        · simp [linkNames, linkProcs, Module.names] at h ⊢; exact Or.inr (Or.inl h)
        · simp [linkNames, linkProcs, Module.names] at h ⊢; exact Or.inr (Or.inr (Or.inl h))
        · simp [linkNames, linkProcs, Module.names] at h ⊢; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · simp [linkNames, linkProcs, Module.names] at h ⊢; exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exact absurd h hnr
  refine ⟨hsec7, hfanU, hfanC,
    ⟨hdet, hsample, hdll, hvsets, hidxSet, hcc, hrand,
      by rw [ghostSample_rdictProcs_eq]; exact hP.ds9.rdictDistinct, hnotHash_ds9⟩,
    fun nm hnm => ?_, fun nm hnm => ?_, fun nm hnm => ?_⟩
  · rw [ghostSample_rdictProcs_eq, hidx_ne nm (by intro h; subst h; simp [sec7ProgMod, Module.names] at hnm)
      (by intro h; subst h; simp [sec7ProgMod, Module.names] at hnm)]
    exact hP.notHashSec7 nm hnm
  · rw [ghostSample_rdictProcs_eq, hidx_ne nm (by intro h; subst h; simp [fanProgUMod, Module.names] at hnm)
      (by intro h; subst h; simp [fanProgUMod, Module.names] at hnm)]
    exact hP.notHashFanU nm hnm
  · rw [ghostSample_rdictProcs_eq, hidx_ne nm (by intro h; subst h; simp [fanCommonMod, Module.names] at hnm)
      (by intro h; subst h; simp [fanCommonMod, Module.names] at hnm)]
    exact hP.notHashFanCommon nm hnm

private theorem placed_idx_lt {m : Module String} {p : Program} {idx : String → ℕ}
    (hm : m.Placed p idx) {nm : String} {b : Body String} (hmem : (nm, b) ∈ m.procs) :
    idx nm < p.procs.length := by
  have hget := hm nm b hmem
  by_contra hge
  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
  cases hget

/-! ### 4. Pulled-back deterministic specifications on `p` -/

/-- Discharge `ConstructUFansProgMeets sec7ConstructUFansProgCfg` directly on the deterministic
program `p` (without `ds9SampleMod` or `ds9RandLeafMod`). -/
theorem detSec7_constructUFansProgMeets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : DetSec7Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := detDictMemSize) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    ConstructUFansProgMeets sec7ConstructUFansProgCfg
      (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv w p
      (idx "constructUFansExtend") := by
  have hghost := sec7_placed_constructUFansProgMeets (w := w) hP.toGhostSec7Placed isPriv
    memSize kMin colorBound keyBound
  rw [ghostSample_rdictProcs_eq] at hghost
  have hidx_eq : ghostSampleIdx p idx "constructUFansExtend" = idx "constructUFansExtend" := by
    simp [ghostSampleIdx]
  rw [hidx_eq] at hghost
  have hlt : idx "constructUFansExtend" < p.procs.length :=
    placed_idx_lt hP.sec7 (by simp [sec7ProgMod]; rfl)
  exact omeets_of_prefix_closed (ghostSampleProg_pref p) hP.closed hlt hghost

/-- Discharge `ds9Init` directly on the deterministic program `p` for arbitrary
`(memSize, kMin, colorBound, keyBound)` (requires `16 < 2 ^ w`). -/
theorem detDS9_ds9Init_omeets {w : ℕ} (hw : 16 < 2 ^ w) {p : Program} {idx : String → ℕ}
    (hP : DetSec7Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := detDictMemSize) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv)
      w p (idx "ds9Init")
      ((ds9InitSpec w).withCost fun x _ => 2750 * x.1.m + 190 * x.1.κ + 900) := by
  have hghost := (ds9_placed_specs hw hP.toGhostSec7Placed.ds9 isPriv
    memSize kMin colorBound keyBound).ds9Init
  rw [ghostSample_rdictProcs_eq] at hghost
  have hidx_eq : ghostSampleIdx p idx "ds9Init" = idx "ds9Init" := by simp [ghostSampleIdx]
  rw [hidx_eq] at hghost
  have hlt : idx "ds9Init" < p.procs.length :=
    placed_idx_lt hP.ds9.det (by simp [ds9DetMod]; rfl)
  exact omeets_of_prefix_closed (ghostSampleProg_pref p) hP.closed hlt hghost

/-- Discharge `ds9Clear` directly on the deterministic program `p` for arbitrary
`(memSize, kMin, colorBound, keyBound)` (requires `16 < 2 ^ w`). -/
theorem detDS9_ds9Clear_omeets {w : ℕ} (hw : 16 < 2 ^ w) {p : Program} {idx : String → ℕ}
    (hP : DetSec7Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := detDictMemSize) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv)
      w p (idx "ds9Clear")
      ((ds9ClearSpec w).withCost fun x _ => 1860 * x.1.m + 130 * x.1.κ + 1630) := by
  have hghost := (ds9_placed_specs hw hP.toGhostSec7Placed.ds9 isPriv
    memSize kMin colorBound keyBound).ds9Clear
  rw [ghostSample_rdictProcs_eq] at hghost
  have hidx_eq : ghostSampleIdx p idx "ds9Clear" = idx "ds9Clear" := by simp [ghostSampleIdx]
  rw [hidx_eq] at hghost
  have hlt : idx "ds9Clear" < p.procs.length :=
    placed_idx_lt hP.ds9.det (by simp [ds9DetMod]; rfl)
  exact omeets_of_prefix_closed (ghostSampleProg_pref p) hP.closed hlt hghost

end VizingDet.Prog
