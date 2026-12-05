module

public import VizingDet.Final.Program

/-!
# Guardedness, call closure, `rdictClear` unreachability, and `DetSec7Placed` (`VizingDet/Final/Guarded.lean`)

Verifies the global call-graph properties of the complete 22-module deterministic Theorem 1.1
WordRAM program `detVizingProgram` (`VizingDet/Final/Program.lean`):

* **`detVizingProgram_isGuarded`**: `detVizingProgram.IsGuarded`, with `"detEulerColor"` (index `4`)
  and `"extendColoring"` (index `detExtIdx`) as the two guarded recursive procedures on register `0`
  (via `detEulerColorProg_isGuarded` and `extendMod_extendColoring_isGuarded`), and every other
  procedure strictly calling higher indices.
* **`detVizingProgram_closed_and_noClear`**: `ProgramClosed detVizingProgram` (every direct call
  targets `< detVizingProgram.procs.length`) and `∀ g, detVizingProgram.Reaches 0 g → g ≠ detVizingIdx "rdictClear"`.
* **`detVizingProgram_sec7Placed`**: concrete `DetSec7Placed detVizingProgram detVizingIdx`
  (without the randomized `ds9SampleMod` or `ds9RandLeafMod`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open Vizing Vizing.DS9 Vizing.ExtendProg Vizing.Sec7Prog Vizing.FanProg
open VizingDet VizingDet.Prog VizingDet.Sec8 VizingDet.Dict

namespace VizingDet

/-! ### 1. Chunked call-order checker for all non-recursive procedures -/

private def stmtCallsInRange (lo hi forbid : ℕ) : Stmt → Bool
  | .nop | .assign _ _ | .store _ _ | .rand _ | .ret _ => true
  | .call _ f _ => decide (lo < f ∧ f < hi ∧ f ≠ forbid)
  | .seq s₁ s₂ => stmtCallsInRange lo hi forbid s₁ && stmtCallsInRange lo hi forbid s₂
  | .cond _ s₁ s₂ => stmtCallsInRange lo hi forbid s₁ && stmtCallsInRange lo hi forbid s₂
  | .loop _ s => stmtCallsInRange lo hi forbid s

private theorem stmtCallsInRange_sound {lo hi forbid : ℕ} {s : Stmt}
    (h : stmtCallsInRange lo hi forbid s = true) :
    ∀ g, s.Calls g → lo < g ∧ g < hi ∧ g ≠ forbid := by
  induction s with
  | nop | assign _ _ | store _ _ | rand _ | ret _ => intro g hg; cases hg
  | call _ f _ =>
    intro g hg
    simp only [Stmt.Calls] at hg; subst hg
    simpa [stmtCallsInRange] using h
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [stmtCallsInRange, Bool.and_eq_true] at h
    intro g hg; rcases hg with h1 | h2
    · exact ih₁ h.1 g h1
    · exact ih₂ h.2 g h2
  | cond _ s₁ s₂ ih₁ ih₂ =>
    simp only [stmtCallsInRange, Bool.and_eq_true] at h
    intro g hg; rcases hg with h1 | h2
    · exact ih₁ h.1 g h1
    · exact ih₂ h.2 g h2
  | loop _ s ih =>
    intro g hg; exact ih h g hg

private theorem directCalls_imp_calls {s : Stmt} {g : ℕ} (h : s.DirectCalls g) : s.Calls g := by
  induction s with
  | nop | assign _ _ | store _ _ | rand _ | ret _ => cases h
  | call _ f _ => exact h
  | seq s₁ s₂ ih₁ ih₂ => rcases h with h1 | h2; exact Or.inl (ih₁ h1); exact Or.inr (ih₂ h2)
  | cond _ s₁ s₂ ih₁ ih₂ => rcases h with h1 | h2; exact Or.inl (ih₁ h1); exact Or.inr (ih₂ h2)
  | loop _ s ih => exact ih h

private def checkProcsRange (idx : String → ℕ) (hi forbid : ℕ) :
    ℕ → List (String × Body String) → Bool
  | _, [] => true
  | i, (_, b) :: rest =>
    stmtCallsInRange i hi forbid (b idx) && checkProcsRange idx hi forbid (i + 1) rest

private theorem checkProcsRange_sound {idx : String → ℕ} {hi forbid : ℕ} :
    ∀ {off : ℕ} {ps : List (String × Body String)},
      checkProcsRange idx hi forbid off ps = true →
      ∀ k (hk : k < ps.length) g, (ps[k].2 idx).Calls g → off + k < g ∧ g < hi ∧ g ≠ forbid
  | _, [], _, k, hk, _, _ => absurd hk (Nat.not_lt_zero k)
  | off, (_, _) :: _, h, 0, _, g, hg => by
    simp only [checkProcsRange, Bool.and_eq_true] at h
    simpa using stmtCallsInRange_sound h.1 g hg
  | off, (_, _) :: rest, h, k + 1, hk, g, hg => by
    simp only [checkProcsRange, Bool.and_eq_true] at h
    have ih := checkProcsRange_sound h.2 k (by simpa using hk) g (by simpa using hg)
    omega

private theorem checkProcsRange_append {idx : String → ℕ} {hi forbid off : ℕ}
    {ps₁ ps₂ : List (String × Body String)}
    (h₁ : checkProcsRange idx hi forbid off ps₁ = true)
    (h₂ : checkProcsRange idx hi forbid (off + ps₁.length) ps₂ = true) :
    checkProcsRange idx hi forbid off (ps₁ ++ ps₂) = true := by
  induction ps₁ generalizing off with
  | nil => simpa using h₂
  | cons hd tl ih =>
    simp only [List.cons_append, checkProcsRange, Bool.and_eq_true] at h₁ ⊢
    exact ⟨h₁.1, ih h₁.2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using h₂)⟩

private def detTotalProcs : ℕ := (detNameChunks.map List.length).sum
private def detClearIdx : ℕ := fastDetIdx "rdictClear"
private def detExtIdx : ℕ := fastDetIdx "extendColoring"

private def detPreExtProcs : List (String × Body String) :=
  linkProcs [sec10BaseMod, graphMod, arrayMod, cor44Mod detVizingExtCfg]

private def detPostExtProcs : List (String × Body String) :=
  (extendMod "sparsifyTypes" "colorSmallEntry").procs.drop 1 ++
  linkProcs [sparsifyMod, colorSmallMod, sec7ProgMod, fanProgUMod, fanCommonMod,
    sec8Mod, ds9DetMod, dllMod, vsetsMod, idxSetMod, colorCountMod, detDictMod]

private theorem checkPreExt :
    checkProcsRange fastDetIdx detTotalProcs detClearIdx 5 detPreExtProcs = true := by
  have h1 : checkProcsRange fastDetIdx detTotalProcs detClearIdx 5 sec10BaseMod.procs = true := by decide
  have h2 : checkProcsRange fastDetIdx detTotalProcs detClearIdx (5 + sec10BaseMod.procs.length)
      graphMod.procs = true := by decide
  have h3 : checkProcsRange fastDetIdx detTotalProcs detClearIdx
      (5 + sec10BaseMod.procs.length + graphMod.procs.length) arrayMod.procs = true := by decide
  have h4 : checkProcsRange fastDetIdx detTotalProcs detClearIdx
      (5 + sec10BaseMod.procs.length + graphMod.procs.length + arrayMod.procs.length)
      (cor44Mod detVizingExtCfg).procs = true := by decide
  simp only [detPreExtProcs, linkProcs_cons, linkProcs_nil, List.append_nil]
  exact checkProcsRange_append h1 (checkProcsRange_append h2 (checkProcsRange_append h3 h4))

private theorem checkPostExt_part1 :
    let b := 5 + detPreExtProcs.length + 1
    checkProcsRange fastDetIdx detTotalProcs detClearIdx b
      ((extendMod "sparsifyTypes" "colorSmallEntry").procs.drop 1 ++
        linkProcs [sparsifyMod, colorSmallMod]) = true := by
  set b := 5 + detPreExtProcs.length + 1
  set extRest := (extendMod "sparsifyTypes" "colorSmallEntry").procs.drop 1
  have he1 : checkProcsRange fastDetIdx detTotalProcs detClearIdx b (extRest.take 15) = true := by decide
  have he2 : checkProcsRange fastDetIdx detTotalProcs detClearIdx (b + 15) (extRest.drop 15) = true := by decide
  have he : checkProcsRange fastDetIdx detTotalProcs detClearIdx b extRest = true := by
    rw [← List.take_append_drop 15 extRest]
    exact checkProcsRange_append he1 (by
      have hlen : (extRest.take 15).length = 15 := rfl
      rw [hlen]; exact he2)
  set bSp := b + extRest.length
  have hsp1 : checkProcsRange fastDetIdx detTotalProcs detClearIdx bSp (sparsifyMod.procs.take 17) = true := by decide
  have hsp2 : checkProcsRange fastDetIdx detTotalProcs detClearIdx (bSp + 17) (sparsifyMod.procs.drop 17) = true := by decide
  have hsp : checkProcsRange fastDetIdx detTotalProcs detClearIdx bSp sparsifyMod.procs = true := by
    rw [← List.take_append_drop 17 sparsifyMod.procs]
    exact checkProcsRange_append hsp1 (by
      have hlen : (sparsifyMod.procs.take 17).length = 17 := rfl
      rw [hlen]; exact hsp2)
  have hcs : checkProcsRange fastDetIdx detTotalProcs detClearIdx
      (bSp + sparsifyMod.procs.length) colorSmallMod.procs = true := by decide
  simp only [linkProcs_cons, linkProcs_nil, List.append_nil]
  exact checkProcsRange_append he (checkProcsRange_append hsp hcs)

private theorem checkPostExt_part2 :
    let b := 5 + detPreExtProcs.length + 1 +
      ((extendMod "sparsifyTypes" "colorSmallEntry").procs.drop 1 ++
        linkProcs [sparsifyMod, colorSmallMod]).length
    checkProcsRange fastDetIdx detTotalProcs detClearIdx b
      (linkProcs [sec7ProgMod, fanProgUMod, fanCommonMod, sec8Mod]) = true := by
  set b := 5 + detPreExtProcs.length + 1 +
    ((extendMod "sparsifyTypes" "colorSmallEntry").procs.drop 1 ++
      linkProcs [sparsifyMod, colorSmallMod]).length
  have hs7a : checkProcsRange fastDetIdx detTotalProcs detClearIdx b (sec7ProgMod.procs.take 21) = true := by decide
  have hs7b : checkProcsRange fastDetIdx detTotalProcs detClearIdx (b + 21) ((sec7ProgMod.procs.drop 21).take 21) = true := by decide
  have hs7c : checkProcsRange fastDetIdx detTotalProcs detClearIdx (b + 42) (sec7ProgMod.procs.drop 42) = true := by decide
  have hs7_split : sec7ProgMod.procs =
      sec7ProgMod.procs.take 21 ++ ((sec7ProgMod.procs.drop 21).take 21 ++ sec7ProgMod.procs.drop 42) := by
    have hA := List.take_append_drop 21 (sec7ProgMod.procs.drop 21)
    rw [List.drop_drop] at hA
    have hB := List.take_append_drop 21 sec7ProgMod.procs
    rw [← hA] at hB; exact hB.symm
  have hs7 : checkProcsRange fastDetIdx detTotalProcs detClearIdx b sec7ProgMod.procs = true := by
    rw [hs7_split]
    exact checkProcsRange_append hs7a (by
      have hlen : (sec7ProgMod.procs.take 21).length = 21 := rfl
      rw [hlen]
      exact checkProcsRange_append hs7b (by
        have hlen2 : ((sec7ProgMod.procs.drop 21).take 21).length = 21 := rfl
        rw [hlen2]; exact hs7c))
  have h2 : checkProcsRange fastDetIdx detTotalProcs detClearIdx (b + sec7ProgMod.procs.length)
      fanProgUMod.procs = true := by decide
  have h3 : checkProcsRange fastDetIdx detTotalProcs detClearIdx
      (b + sec7ProgMod.procs.length + fanProgUMod.procs.length)
      fanCommonMod.procs = true := by decide
  set b8 := b + sec7ProgMod.procs.length + fanProgUMod.procs.length + fanCommonMod.procs.length
  have hs8a : checkProcsRange fastDetIdx detTotalProcs detClearIdx b8 (sec8Mod.procs.take 20) = true := by decide
  have hs8b : checkProcsRange fastDetIdx detTotalProcs detClearIdx (b8 + 20) (sec8Mod.procs.drop 20) = true := by decide
  have h4 : checkProcsRange fastDetIdx detTotalProcs detClearIdx b8 sec8Mod.procs = true := by
    rw [← List.take_append_drop 20 sec8Mod.procs]
    exact checkProcsRange_append hs8a (by
      have hlen : (sec8Mod.procs.take 20).length = 20 := rfl
      rw [hlen]; exact hs8b)
  simp only [linkProcs_cons, linkProcs_nil, List.append_nil]
  exact checkProcsRange_append hs7 (checkProcsRange_append h2 (checkProcsRange_append h3 h4))

private theorem checkPostExt_part3 :
    let b := 5 + detPreExtProcs.length + 1 +
      ((extendMod "sparsifyTypes" "colorSmallEntry").procs.drop 1 ++
        linkProcs [sparsifyMod, colorSmallMod]).length +
      (linkProcs [sec7ProgMod, fanProgUMod, fanCommonMod, sec8Mod]).length
    checkProcsRange fastDetIdx detTotalProcs detClearIdx b
      (linkProcs [ds9DetMod, dllMod, vsetsMod, idxSetMod, colorCountMod, detDictMod]) = true := by
  set b := 5 + detPreExtProcs.length + 1 +
    ((extendMod "sparsifyTypes" "colorSmallEntry").procs.drop 1 ++
      linkProcs [sparsifyMod, colorSmallMod]).length +
    (linkProcs [sec7ProgMod, fanProgUMod, fanCommonMod, sec8Mod]).length
  have hd1 : checkProcsRange fastDetIdx detTotalProcs detClearIdx b (ds9DetMod.procs.take 21) = true := by decide
  have hd2 : checkProcsRange fastDetIdx detTotalProcs detClearIdx (b + 21) ((ds9DetMod.procs.drop 21).take 20) = true := by decide
  have hd3 : checkProcsRange fastDetIdx detTotalProcs detClearIdx (b + 41) (ds9DetMod.procs.drop 41) = true := by decide
  have hd_split : ds9DetMod.procs =
      ds9DetMod.procs.take 21 ++ ((ds9DetMod.procs.drop 21).take 20 ++ ds9DetMod.procs.drop 41) := by
    have hA := List.take_append_drop 20 (ds9DetMod.procs.drop 21)
    rw [List.drop_drop] at hA
    have hB := List.take_append_drop 21 ds9DetMod.procs
    rw [← hA] at hB; exact hB.symm
  have h1 : checkProcsRange fastDetIdx detTotalProcs detClearIdx b ds9DetMod.procs = true := by
    rw [hd_split]
    exact checkProcsRange_append hd1 (by
      have hlen : (ds9DetMod.procs.take 21).length = 21 := rfl
      rw [hlen]
      exact checkProcsRange_append hd2 (by
        have hlen2 : ((ds9DetMod.procs.drop 21).take 20).length = 20 := rfl
        rw [hlen2]; exact hd3))
  have h2 : checkProcsRange fastDetIdx detTotalProcs detClearIdx (b + ds9DetMod.procs.length)
      dllMod.procs = true := by decide
  have h3 : checkProcsRange fastDetIdx detTotalProcs detClearIdx
      (b + ds9DetMod.procs.length + dllMod.procs.length) vsetsMod.procs = true := by decide
  have h4 : checkProcsRange fastDetIdx detTotalProcs detClearIdx
      (b + ds9DetMod.procs.length + dllMod.procs.length + vsetsMod.procs.length)
      idxSetMod.procs = true := by decide
  have h5 : checkProcsRange fastDetIdx detTotalProcs detClearIdx
      (b + ds9DetMod.procs.length + dllMod.procs.length + vsetsMod.procs.length +
        idxSetMod.procs.length) colorCountMod.procs = true := by decide
  have h6 : checkProcsRange fastDetIdx detTotalProcs detClearIdx
      (b + ds9DetMod.procs.length + dllMod.procs.length + vsetsMod.procs.length +
        idxSetMod.procs.length + colorCountMod.procs.length) detDictMod.procs = true := by decide
  simp only [linkProcs_cons, linkProcs_nil, List.append_nil]
  exact checkProcsRange_append h1 (checkProcsRange_append h2 (checkProcsRange_append h3
    (checkProcsRange_append h4 (checkProcsRange_append h5 h6))))

private theorem checkPostExt_all :
    checkProcsRange fastDetIdx detTotalProcs detClearIdx
      (5 + detPreExtProcs.length + 1) detPostExtProcs = true := by
  have hsplit : detPostExtProcs =
      ((extendMod "sparsifyTypes" "colorSmallEntry").procs.drop 1 ++
        linkProcs [sparsifyMod, colorSmallMod]) ++
      (linkProcs [sec7ProgMod, fanProgUMod, fanCommonMod, sec8Mod] ++
        linkProcs [ds9DetMod, dllMod, vsetsMod, idxSetMod, colorCountMod, detDictMod]) := by
    simp [detPostExtProcs, linkProcs_cons, linkProcs_nil, List.append_assoc]
  rw [hsplit]
  exact checkProcsRange_append checkPostExt_part1
    (checkProcsRange_append checkPostExt_part2 checkPostExt_part3)

private theorem detVizingProgram_len : detVizingProgram.procs.length = detTotalProcs := by
  have h1 : detVizingProgram.procs.length = (linkNames (detVizingMods detVizingCProg)).length := by
    simp [detVizingProgram, detVizingProgramAt, link, linkNames]
  rw [h1, linkNames_detVizingMods_eq_flatten, List.length_flatten]; rfl

private theorem detExtIdx_eq : detExtIdx = 5 + detPreExtProcs.length := by decide

private theorem detVizingProgram_nonRec_calls {f : ℕ} {s : Stmt}
    (hf5 : 5 ≤ f) (hfExt : f ≠ detExtIdx)
    (hs : detVizingProgram.procs[f]? = some s) {g : ℕ} (hg : s.Calls g) :
    f < g ∧ g < detTotalProcs ∧ g ≠ detClearIdx := by
  have hf_lt : f < detTotalProcs := by
    by_contra hge
    have hnone : detVizingProgram.procs[f]? = none :=
      List.getElem?_eq_none (by rw [detVizingProgram_len]; omega)
    rw [hnone] at hs; cases hs
  let headProcs := linkProcs
    [detVizingMainMod detVizingMainCfg detVizingCProg "rdictInit",
     log2WordMod, initRangeMod, writeOutputMod, detEulerColorMod "cor44Prog"]
  let extHead : String × Body String :=
    ("extendColoring", fun idx =>
      extendProg (idx "extendColoring") (idx "u3Count") (idx "colorSmallEntry")
        (idx "sparsifyTypes") (idx "extSplitAll") (idx "extLoadLight") (idx "extFinishLight")
        (idx "extPrepHeavy") (idx "extFinishHeavyA") (idx "extFinishHeavyB"))
  have hext_cons : (extendMod "sparsifyTypes" "colorSmallEntry").procs =
      extHead :: (extendMod "sparsifyTypes" "colorSmallEntry").procs.drop 1 := rfl
  have hprocs : linkProcs (detVizingMods detVizingCProg) =
      headProcs ++ detPreExtProcs ++ [extHead] ++ detPostExtProcs := by
    simp only [detVizingMods, detVizingTailMods, headProcs, detPreExtProcs, detPostExtProcs,
      linkProcs_cons, linkProcs_nil, List.append_nil, List.append_assoc]
    conv_lhs => rw [hext_cons]
    simp only [List.cons_append, List.nil_append]
  have hhead_len : headProcs.length = 5 := by
    simp [headProcs, detVizingMainMod, log2WordMod, initRangeMod, writeOutputMod,
      detEulerColorMod, linkProcs]
  have hidx_eq : linkIndex (detVizingMods detVizingCProg) = fastDetIdx := by
    rw [linkIndex_detVizingMods_eq, detVizingIdx_eq_fast]
  have hext_eq := detExtIdx_eq
  by_cases hlt : f < detExtIdx
  · have hk : f - 5 < detPreExtProcs.length := by omega
    have hget : detVizingProgram.procs[f]? = some (detPreExtProcs[f - 5].2 fastDetIdx) := by
      simp only [detVizingProgram, detVizingProgramAt, link, List.getElem?_map, hprocs]
      rw [List.append_assoc headProcs, List.append_assoc headProcs,
        List.getElem?_append_right (by omega), hhead_len,
        List.append_assoc detPreExtProcs,
        List.getElem?_append_left hk, List.getElem?_eq_getElem hk, Option.map_some, hidx_eq]
    rw [hget, Option.some.injEq] at hs
    rw [← hs] at hg
    have hres := checkProcsRange_sound checkPreExt (f - 5) hk g hg
    omega
  · have hgt : detExtIdx < f := by omega
    have htot := detVizingProgram_len
    simp only [detVizingProgram, detVizingProgramAt, link, List.length_map] at htot
    rw [hprocs] at htot
    simp only [List.length_append, List.length_singleton, hhead_len] at htot
    have hk : f - (detExtIdx + 1) < detPostExtProcs.length := by omega
    have hget : detVizingProgram.procs[f]? =
        some (detPostExtProcs[f - (detExtIdx + 1)].2 fastDetIdx) := by
      simp only [detVizingProgram, detVizingProgramAt, link, List.getElem?_map, hprocs]
      rw [List.getElem?_append_right (by simp [List.length_append, hhead_len]; omega)]
      have hlen_pre : (headProcs ++ detPreExtProcs ++ [extHead]).length = detExtIdx + 1 := by
        simp [List.length_append, hhead_len]; omega
      rw [hlen_pre, List.getElem?_eq_getElem hk, Option.map_some, hidx_eq]
    rw [hget, Option.some.injEq] at hs
    rw [← hs] at hg
    have hres := checkProcsRange_sound checkPostExt_all (f - (detExtIdx + 1)) hk g hg
    omega

/-! ### 2. `IsGuarded`, `ProgramClosed`, `hNoClear`, and `DetSec7Placed` -/

/-- **Guardedness (`Program.IsGuarded`) of the complete 22-module deterministic Theorem 1.1 program**,
with `"detEulerColor"` (index `4`) and `"extendColoring"` (index `detExtIdx`) as the two guarded
recursive procedures on register `0`, and every other procedure calling strictly higher indices. -/
theorem detVizingProgram_isGuarded : detVizingProgram.IsGuarded := by
  have hidx_eq : detVizingIdx = fastDetIdx := detVizingIdx_eq_fast
  have hidx0 : detVizingIdx "detVizingMain" = 0 := detVizingProgram_idx0
  have hidx4 : detVizingIdx "detEulerColor" = 4 := by rw [hidx_eq]; decide
  have hidxExt : detVizingIdx "extendColoring" = detExtIdx := by rw [hidx_eq]; rfl
  have hp0 : detVizingProgram.procs[0]? = some (detVizingMainProg detVizingMainCfg.vertArrays
      detVizingMainCfg.poolSlope detVizingMainCfg.poolConst detVizingMainCfg.dictCapConst
      detVizingCProg (detVizingIdx "log2Word") (detVizingIdx "rdictInit")
      (detVizingIdx "initRange") 4 (detVizingIdx "writeOutput")) := by
    rw [← hidx0, ← hidx4]
    exact detVizingProgram_mainPlaced.get (n := "detVizingMain") (by simp [detVizingMainMod]; rfl)
  have hp4 : detVizingProgram.procs[4]? = some (detEulerColorProg (detVizingIdx "subMaxDeg")
      (detVizingIdx "baseCaseColor") (detVizingIdx "eulerPrepPart")
      (detVizingIdx "eulerPostComb") (detVizingIdx "cor44Prog") 4) := by
    rw [← hidx4]
    exact detVizingProgram_eulerPlaced.get (n := "detEulerColor") (by simp [detEulerColorMod]; rfl)
  have hpExt : detVizingProgram.procs[detExtIdx]? = some (extendProg detExtIdx
      (detVizingIdx "u3Count") (detVizingIdx "colorSmallEntry") (detVizingIdx "sparsifyTypes")
      (detVizingIdx "extSplitAll") (detVizingIdx "extLoadLight") (detVizingIdx "extFinishLight")
      (detVizingIdx "extPrepHeavy") (detVizingIdx "extFinishHeavyA")
      (detVizingIdx "extFinishHeavyB")) := by
    rw [← hidxExt]
    exact detVizingProgram_extendModPlaced.get (n := "extendColoring") (by simp [extendMod]; rfl)
  have hord0 : 0 < detVizingIdx "log2Word" ∧ 0 < detVizingIdx "rdictInit" ∧
      0 < detVizingIdx "initRange" ∧ 0 < 4 ∧ 0 < detVizingIdx "writeOutput" := by
    rw [hidx_eq]; decide
  have hord4 : 4 < detVizingIdx "subMaxDeg" ∧ 4 < detVizingIdx "baseCaseColor" ∧
      4 < detVizingIdx "eulerPrepPart" ∧ 4 < detVizingIdx "eulerPostComb" ∧
      4 < detVizingIdx "cor44Prog" := by rw [hidx_eq]; decide
  have hordExt : detExtIdx < fastDetIdx "u3Count" ∧ detExtIdx < fastDetIdx "colorSmallEntry" ∧
      detExtIdx < fastDetIdx "sparsifyTypes" ∧ detExtIdx < fastDetIdx "extSplitAll" ∧
      detExtIdx < fastDetIdx "extLoadLight" ∧ detExtIdx < fastDetIdx "extFinishLight" ∧
      detExtIdx < fastDetIdx "extPrepHeavy" ∧ detExtIdx < fastDetIdx "extFinishHeavyA" ∧
      detExtIdx < fastDetIdx "extFinishHeavyB" := by decide
  obtain ⟨rest4, hbody4, hnw4, hhalves4⟩ :=
    detEulerColorProg_isGuarded (degP := detVizingIdx "subMaxDeg")
      (baseP := detVizingIdx "baseCaseColor") (prepP := detVizingIdx "eulerPrepPart")
      (postP := detVizingIdx "eulerPostComb") (cor44P := detVizingIdx "cor44Prog")
      (self := 4) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨restExt, hbodyExt, hnwExt, hhalvesExt⟩ :=
    extendMod_extendColoring_isGuarded detVizingProgram_extendModPlaced
      (by rw [hidxExt, hidx_eq]; omega) (by rw [hidxExt, hidx_eq]; omega) (by rw [hidxExt, hidx_eq]; omega)
      (by rw [hidxExt, hidx_eq]; omega) (by rw [hidxExt, hidx_eq]; omega) (by rw [hidxExt, hidx_eq]; omega)
      (by rw [hidxExt, hidx_eq]; omega) (by rw [hidxExt, hidx_eq]; omega) (by rw [hidxExt, hidx_eq]; omega)
  rw [hidxExt] at hbodyExt hhalvesExt
  refine ⟨fun f => detVizingProgram.procs.length - f,
    fun f => if f = 4 ∨ f = detExtIdx then some 0 else none,
    fun f s hs => ?_⟩
  have hf_lt : f < detVizingProgram.procs.length := (List.getElem?_eq_some_iff.mp hs).1
  by_cases hf4 : f = 4
  · subst hf4
    rw [hp4, Option.some.injEq] at hs; subst hs
    refine ⟨fun g hg => ?_, fun j hj => ?_⟩
    · rcases detEulerColorProg_calls_mem (detVizingIdx "subMaxDeg") (detVizingIdx "baseCaseColor")
        (detVizingIdx "eulerPrepPart") (detVizingIdx "eulerPostComb") (detVizingIdx "cor44Prog") 4
        g hg with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (by dsimp only; omega)
      · exact Or.inl (by dsimp only; omega)
      · exact Or.inl (by dsimp only; omega)
      · exact Or.inl (by dsimp only; omega)
      · exact Or.inl (by dsimp only; omega)
      · exact Or.inr ⟨rfl, by simp⟩
    · simp only [true_or, ↓reduceIte, Option.some.injEq] at hj; subst hj
      exact ⟨rest4, hbody4, hnw4, hhalves4⟩
  · by_cases hfE : f = detExtIdx
    · subst hfE
      rw [hpExt, Option.some.injEq] at hs; subst hs
      refine ⟨fun g hg => ?_, fun j hj => ?_⟩
      · have hmem := extendProg_calls_mem detExtIdx (detVizingIdx "u3Count")
          (detVizingIdx "colorSmallEntry") (detVizingIdx "sparsifyTypes")
          (detVizingIdx "extSplitAll") (detVizingIdx "extLoadLight")
          (detVizingIdx "extFinishLight") (detVizingIdx "extPrepHeavy")
          (detVizingIdx "extFinishHeavyA") (detVizingIdx "extFinishHeavyB") g hg
        rw [hidx_eq] at hmem
        clear hg
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (by dsimp only; omega)
        · exact Or.inl (by dsimp only; omega)
        · exact Or.inl (by dsimp only; omega)
        · exact Or.inl (by dsimp only; omega)
        · exact Or.inl (by dsimp only; omega)
        · exact Or.inl (by dsimp only; omega)
        · exact Or.inl (by dsimp only; omega)
        · exact Or.inl (by dsimp only; omega)
        · exact Or.inl (by dsimp only; omega)
        · exact Or.inr ⟨rfl, by simp⟩
      · simp only [or_true, ↓reduceIte, Option.some.injEq] at hj; subst hj
        rw [hpExt, Option.some.injEq] at hbodyExt
        exact ⟨restExt, hbodyExt, hnwExt, hhalvesExt⟩
    · refine ⟨fun g hg => Or.inl ?_, fun j hj => by simp [hf4, hfE] at hj⟩
      have hfg : f < g := by
        by_cases hf5 : 5 ≤ f
        · exact (detVizingProgram_nonRec_calls hf5 hfE hs hg).1
        · have hcases : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl
          · rw [hp0, Option.some.injEq] at hs; subst hs
            simp only [detVizingMainProg, Stmt.Calls, or_false, false_or] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl <;> omega
          · have hp1 : detVizingProgram.procs[1]? = some log2WordProg := by
              have h1 : detVizingIdx "log2Word" = 1 := by rw [hidx_eq]; decide
              rw [← h1]
              exact detVizingProgram_log2Placed.get (n := "log2Word") (by simp [log2WordMod]; rfl)
            rw [hp1, Option.some.injEq] at hs; subst hs
            unfold log2WordProg at hg; simp [Stmt.Calls] at hg
          · have hp2 : detVizingProgram.procs[2]? = some initRangeProg := by
              have h2 : detVizingIdx "initRange" = 2 := by rw [hidx_eq]; decide
              rw [← h2]
              exact detVizingProgram_initPlaced.get (n := "initRange") (by simp [initRangeMod]; rfl)
            rw [hp2, Option.some.injEq] at hs; subst hs
            unfold initRangeProg at hg; simp [Stmt.Calls, forRange, forUp] at hg
          · have hp3 : detVizingProgram.procs[3]? = some writeOutput := by
              have h3 : detVizingIdx "writeOutput" = 3 := by rw [hidx_eq]; decide
              rw [← h3]
              exact detVizingProgram_woPlaced.get (n := "writeOutput") (by simp [writeOutputMod]; rfl)
            rw [hp3, Option.some.injEq] at hs; subst hs
            unfold writeOutput at hg; simp [Stmt.Calls, forRange, forUp] at hg
      dsimp only; omega

/-- Call-closure (`ProgramClosed`) and `rdictClear` unreachability (`hNoClear`) for
`detVizingProgram`. -/
theorem detVizingProgram_closed_and_noClear :
    ProgramClosed detVizingProgram ∧
    (∀ g, detVizingProgram.Reaches 0 g → g ≠ detVizingIdx "rdictClear") := by
  have hidx_eq : detVizingIdx = fastDetIdx := detVizingIdx_eq_fast
  have hlen : detVizingProgram.procs.length = detTotalProcs := detVizingProgram_len
  have hclear_eq : detVizingIdx "rdictClear" = detClearIdx := by rw [hidx_eq]; rfl
  have hdir_prop : ∀ (f : ℕ) (s : Stmt), detVizingProgram.procs[f]? = some s →
      ∀ g, s.DirectCalls g → g < detTotalProcs ∧ g ≠ detClearIdx := by
    intro f s hs g hg
    have hgC : s.Calls g := directCalls_imp_calls hg
    by_cases hfE : f = detExtIdx
    · subst hfE
      have hidxExt : detVizingIdx "extendColoring" = detExtIdx := by rw [hidx_eq]; rfl
      have hpExt : detVizingProgram.procs[detExtIdx]? = some (extendProg detExtIdx
          (detVizingIdx "u3Count") (detVizingIdx "colorSmallEntry") (detVizingIdx "sparsifyTypes")
          (detVizingIdx "extSplitAll") (detVizingIdx "extLoadLight") (detVizingIdx "extFinishLight")
          (detVizingIdx "extPrepHeavy") (detVizingIdx "extFinishHeavyA")
          (detVizingIdx "extFinishHeavyB")) := by
        rw [← hidxExt]
        exact detVizingProgram_extendModPlaced.get (n := "extendColoring") (by simp [extendMod]; rfl)
      rw [hpExt, Option.some.injEq] at hs; subst hs
      have hmem := extendProg_calls_mem detExtIdx (detVizingIdx "u3Count")
        (detVizingIdx "colorSmallEntry") (detVizingIdx "sparsifyTypes")
        (detVizingIdx "extSplitAll") (detVizingIdx "extLoadLight")
        (detVizingIdx "extFinishLight") (detVizingIdx "extPrepHeavy")
        (detVizingIdx "extFinishHeavyA") (detVizingIdx "extFinishHeavyB") g hgC
      rw [hidx_eq] at hmem
      clear hg hgC
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · by_cases hf5 : 5 ≤ f
      · have h := detVizingProgram_nonRec_calls hf5 hfE hs hgC
        exact ⟨h.2.1, h.2.2⟩
      · have hcases : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · have hp0 : detVizingProgram.procs[0]? = some (detVizingMainProg detVizingMainCfg.vertArrays
              detVizingMainCfg.poolSlope detVizingMainCfg.poolConst detVizingMainCfg.dictCapConst
              detVizingCProg (detVizingIdx "log2Word") (detVizingIdx "rdictInit")
              (detVizingIdx "initRange") (detVizingIdx "detEulerColor")
              (detVizingIdx "writeOutput")) := by
            have h0 : detVizingIdx "detVizingMain" = 0 := detVizingProgram_idx0
            rw [← h0]
            exact detVizingProgram_mainPlaced.get (n := "detVizingMain") (by simp [detVizingMainMod]; rfl)
          rw [hp0, Option.some.injEq] at hs; subst hs
          simp only [detVizingMainProg, Stmt.Calls, or_false, false_or] at hgC
          rcases hgC with rfl | rfl | rfl | rfl | rfl <;> (rw [hidx_eq]; decide)
        · have hp1 : detVizingProgram.procs[1]? = some log2WordProg := by
            have h1 : detVizingIdx "log2Word" = 1 := by rw [hidx_eq]; decide
            rw [← h1]
            exact detVizingProgram_log2Placed.get (n := "log2Word") (by simp [log2WordMod]; rfl)
          rw [hp1, Option.some.injEq] at hs; subst hs
          unfold log2WordProg at hgC; simp [Stmt.Calls] at hgC
        · have hp2 : detVizingProgram.procs[2]? = some initRangeProg := by
            have h2 : detVizingIdx "initRange" = 2 := by rw [hidx_eq]; decide
            rw [← h2]
            exact detVizingProgram_initPlaced.get (n := "initRange") (by simp [initRangeMod]; rfl)
          rw [hp2, Option.some.injEq] at hs; subst hs
          unfold initRangeProg at hgC; simp [Stmt.Calls, forRange, forUp] at hgC
        · have hp3 : detVizingProgram.procs[3]? = some writeOutput := by
            have h3 : detVizingIdx "writeOutput" = 3 := by rw [hidx_eq]; decide
            rw [← h3]
            exact detVizingProgram_woPlaced.get (n := "writeOutput") (by simp [writeOutputMod]; rfl)
          rw [hp3, Option.some.injEq] at hs; subst hs
          unfold writeOutput at hgC; simp [Stmt.Calls, forRange, forUp] at hgC
        · have hp4 : detVizingProgram.procs[4]? = some (detEulerColorProg (detVizingIdx "subMaxDeg")
              (detVizingIdx "baseCaseColor") (detVizingIdx "eulerPrepPart")
              (detVizingIdx "eulerPostComb") (detVizingIdx "cor44Prog") 4) := by
            have h4 : detVizingIdx "detEulerColor" = 4 := by rw [hidx_eq]; decide
            rw [← h4]
            exact detVizingProgram_eulerPlaced.get (n := "detEulerColor") (by simp [detEulerColorMod]; rfl)
          rw [hp4, Option.some.injEq] at hs; subst hs
          rcases detEulerColorProg_calls_mem _ _ _ _ _ _ g hgC with
            rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | (rw [hidx_eq]; decide) | decide
  refine ⟨fun f _ s hs g hg => hlen ▸ (hdir_prop f s hs g hg).1, fun g hreach => ?_⟩
  rw [hclear_eq]
  cases hreach with
  | refl => decide
  | step _ hp hdir => exact (hdir_prop _ _ hp _ hdir).2

/-- Concrete `DetSec7Placed` certificate for `detVizingProgram` (without randomized `ds9SampleMod`
or `ds9RandLeafMod`). -/
theorem detVizingProgram_sec7Placed :
    DetSec7Placed detVizingProgram detVizingIdx := by
  have hidx_eq := detVizingIdx_eq_fast
  have hlen := detVizingProgram_len
  have hnotHash_ds9 : ∀ nm ∈ linkNames [ds9DetMod, dllMod, vsetsMod, idxSetMod, colorCountMod],
      (rdictProcsOfIdx fastDetIdx).isHash (fastDetIdx nm) = false := by
    have h1 := notHash_of_chunk_lt (ds9DetMod.names.take 21) (by decide)
    have h2 := notHash_of_chunk_lt ((ds9DetMod.names.drop 21).take 20) (by decide)
    have h3 := notHash_of_chunk_lt (ds9DetMod.names.drop 41) (by decide)
    have h4 := notHash_of_chunk_lt
      (dllMod.names ++ vsetsMod.names ++ idxSetMod.names ++ colorCountMod.names) (by decide)
    intro nm hnm
    have hmem : nm ∈ ds9DetMod.names ∨ nm ∈ dllMod.names ∨ nm ∈ vsetsMod.names ∨
        nm ∈ idxSetMod.names ∨ nm ∈ colorCountMod.names := by
      simpa [linkNames, linkProcs, Module.names] using hnm
    rcases hmem with hd | hrest
    · have hsplit : ds9DetMod.names =
          ds9DetMod.names.take 21 ++ ((ds9DetMod.names.drop 21).take 20 ++ ds9DetMod.names.drop 41) := by
        have hA := List.take_append_drop 20 (ds9DetMod.names.drop 21)
        rw [List.drop_drop] at hA
        have hB := List.take_append_drop 21 ds9DetMod.names
        rw [← hA] at hB; exact hB.symm
      rw [hsplit] at hd
      simp only [List.mem_append] at hd
      rcases hd with ha | hb | hc
      · exact h1 nm ha
      · exact h2 nm hb
      · exact h3 nm hc
    · refine h4 nm ?_
      simp only [List.mem_append]
      rcases hrest with a | b | c | d
      · exact Or.inl (Or.inl (Or.inl a))
      · exact Or.inl (Or.inl (Or.inr b))
      · exact Or.inl (Or.inr c)
      · exact Or.inr d
  have hnotHash_sec7 : ∀ nm ∈ sec7ProgMod.names,
      (rdictProcsOfIdx fastDetIdx).isHash (fastDetIdx nm) = false := by
    have h1 := notHash_of_chunk_lt (sec7ProgMod.names.take 21) (by decide)
    have h2 := notHash_of_chunk_lt ((sec7ProgMod.names.drop 21).take 21) (by decide)
    have h3 := notHash_of_chunk_lt (sec7ProgMod.names.drop 42) (by decide)
    intro nm hnm
    have hsplit : sec7ProgMod.names =
        sec7ProgMod.names.take 21 ++ ((sec7ProgMod.names.drop 21).take 21 ++ sec7ProgMod.names.drop 42) := by
      have hA := List.take_append_drop 21 (sec7ProgMod.names.drop 21)
      rw [List.drop_drop] at hA
      have hB := List.take_append_drop 21 sec7ProgMod.names
      rw [← hA] at hB; exact hB.symm
    rw [hsplit] at hnm
    simp only [List.mem_append] at hnm
    rcases hnm with ha | hb | hc
    · exact h1 nm ha
    · exact h2 nm hb
    · exact h3 nm hc
  refine ⟨detVizingProgram_closed_and_noClear.1,
    detVizingProgram_sec7ModPlaced,
    detVizingProgram_fanUModPlaced,
    detVizingProgram_fanCommonModPlaced,
    ⟨detVizingProgram_ds9DetModPlaced,
     detVizingProgram_dllModPlaced,
     detVizingProgram_vsetsModPlaced,
     detVizingProgram_idxSetModPlaced,
     detVizingProgram_colorCountModPlaced,
     detVizingProgram_rdictDistinct,
     by rw [hidx_eq, hlen]; decide,
     by rw [hidx_eq]; exact hnotHash_ds9⟩,
    by rw [hidx_eq]; exact hnotHash_sec7,
    by rw [hidx_eq]; exact notHash_of_chunk_lt fanProgUMod.names (by decide),
    by rw [hidx_eq]; exact notHash_of_chunk_lt fanCommonMod.names (by decide)⟩

end VizingDet
