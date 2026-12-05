module

public import VizingDet.Final.Theorem11OfCallees
public import VizingDet.Prog.Extend.Module
public import VizingDet.Prog.Sparsify.Bundle
public import VizingDet.Prog.ColorSmall.Module

/-!
# The unified deterministic Theorem 1.1 WordRAM program (`VizingDet/Final/Program.lean`)

Links all **22 deterministic WordRAM modules** implementing Theorem 1.1
(*Vizing's Theorem in Deterministic Almost-Linear Time*, arXiv:2510.12619v2) into a single
guarded recursive program `detVizingProgram` (procedure `0` = `detVizingMain`), in strict
caller-before-callee order with exactly two guarded recursive procedures (`detEulerColor` and
`extendColoring`, both guarded on register `0`):

1. **Top-level driver & Section 10 Euler partition**: `detVizingMainMod`, `log2WordMod`,
   `initRangeMod`, `writeOutputMod`, `detEulerColorMod`, `sec10BaseMod`, `graphMod`, `arrayMod`.
2. **Corollary 4.4 & Section 4–7 subroutines**: `cor44Mod`, `extendMod` (Lemma 4.3, Section 7),
   `sparsifyMod` (Lemma 4.1, Section 5), `colorSmallMod` (Lemma 4.2, Section 6).
3. **Lemma 3.3 (`Construct-U-Fans`) & Section 8–9 data structures**: `sec7ProgMod`, `fanProgUMod`,
   `fanCommonMod`, `sec8Mod`, `ds9DetMod`, `dllMod`, `vsetsMod`, `idxSetMod`, `colorCountMod`.
4. **Deterministic AVL dictionary**: `detDictMod`.

## Breaking the `cProg` / `derecDetMinC` circularity
`detVizingMainProg` embeds the compile-time linear-word-size constant `c` only as an `.const`
literal. Because `WordRAM.Derec.stmtLen` and `WordRAM.Derec.stmtRegBound` depend only on AST
shape, `derecDetMinC (detVizingProgramAt c) = derecDetMinC (detVizingProgramAt 0)`. Setting
`detVizingCProg := max detVizingMainCfg.detMainLinearWordC (derecDetMinC (detVizingProgramAt 0))`
and `detVizingProgram := detVizingProgramAt detVizingCProg` satisfies both bounds with no
circularity.

Guardedness (`detVizingProgram_isGuarded`), call closure (`detVizingProgram_closed_and_noClear`),
and `detVizingProgram_sec7Placed` are proved in `VizingDet/Final/Guarded.lean`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std WordRAM.Derec
open Vizing Vizing.DS9 Vizing.ExtendProg Vizing.Sec7Prog Vizing.FanProg
open VizingDet VizingDet.Prog VizingDet.Sec8 VizingDet.Dict

namespace VizingDet

/-! ### 1. Fixed Theorem 1.1 configuration and 22-module link order -/

/-- Combined `Extend-Coloring` configuration (`Sparsify-Types` + `Color-Small`). -/
def detVizingExtCfg : ExtendProgCfg :=
  extendProgCfgOf sparsifyProgCfg colorSmallProgCfg

/-- Combined Corollary 4.4 configuration (`Construct-U-Fans` + `Extend-Coloring`). -/
def detVizingCorCfg : Cor44ProgCfg :=
  cor44ProgCfg sec7ConstructUFansProgCfg detVizingExtCfg

/-- Top-level main configuration for Theorem 1.1. -/
def detVizingMainCfg : DetMainCfg := ⟨detVizingCorCfg⟩

/-- The 21 deterministic modules after `detVizingMainMod`, in strict caller-before-callee order
(with `detEulerColor` and `extendColoring` as the two guarded recursive procedures, and
`detDictMod` last). -/
def detVizingTailMods : List (Module String) :=
  [ log2WordMod,
    initRangeMod,
    writeOutputMod,
    detEulerColorMod "cor44Prog",
    sec10BaseMod,
    graphMod,
    arrayMod,
    cor44Mod detVizingExtCfg,
    extendMod "sparsifyTypes" "colorSmallEntry",
    sparsifyMod,
    colorSmallMod,
    sec7ProgMod,
    fanProgUMod,
    fanCommonMod,
    sec8Mod,
    ds9DetMod,
    dllMod,
    vsetsMod,
    idxSetMod,
    colorCountMod,
    detDictMod ]

/-- All 22 deterministic modules of Theorem 1.1 at compile-time word-size constant `c`. -/
def detVizingMods (c : ℕ) : List (Module String) :=
  detVizingMainMod detVizingMainCfg c "rdictInit" :: detVizingTailMods

/-- Linked deterministic Theorem 1.1 program at compile-time word-size constant `c`. -/
def detVizingProgramAt (c : ℕ) : Program :=
  link (detVizingMods c)

/-- Shared procedure-name index table (independent of `c`). -/
def detVizingIdx : String → ℕ :=
  linkIndex (detVizingMods 0)

theorem linkNames_detVizingMods_eq (c : ℕ) :
    linkNames (detVizingMods c) = linkNames (detVizingMods 0) := by
  simp [detVizingMods, detVizingMainMod, linkNames, linkProcs]

theorem linkIndex_detVizingMods_eq (c : ℕ) :
    linkIndex (detVizingMods c) = detVizingIdx := by
  funext nm
  change (linkNames (detVizingMods c)).idxOf nm = (linkNames (detVizingMods 0)).idxOf nm
  rw [linkNames_detVizingMods_eq c]

/-! ### 2. Breaking the `cProg` / `derecDetMinC` circularity -/

private theorem detVizingMainProg_stmtLen_eq (c₁ c₂ : ℕ) :
    stmtLen (detVizingMainProg detVizingMainCfg.vertArrays detVizingMainCfg.poolSlope
      detVizingMainCfg.poolConst detVizingMainCfg.dictCapConst c₁
      (detVizingIdx "log2Word") (detVizingIdx "rdictInit") (detVizingIdx "initRange")
      (detVizingIdx "detEulerColor") (detVizingIdx "writeOutput")) =
    stmtLen (detVizingMainProg detVizingMainCfg.vertArrays detVizingMainCfg.poolSlope
      detVizingMainCfg.poolConst detVizingMainCfg.dictCapConst c₂
      (detVizingIdx "log2Word") (detVizingIdx "rdictInit") (detVizingIdx "initRange")
      (detVizingIdx "detEulerColor") (detVizingIdx "writeOutput")) := rfl

private theorem detVizingMainProg_stmtRegBound_eq (c₁ c₂ : ℕ) :
    stmtRegBound (detVizingMainProg detVizingMainCfg.vertArrays detVizingMainCfg.poolSlope
      detVizingMainCfg.poolConst detVizingMainCfg.dictCapConst c₁
      (detVizingIdx "log2Word") (detVizingIdx "rdictInit") (detVizingIdx "initRange")
      (detVizingIdx "detEulerColor") (detVizingIdx "writeOutput")) =
    stmtRegBound (detVizingMainProg detVizingMainCfg.vertArrays detVizingMainCfg.poolSlope
      detVizingMainCfg.poolConst detVizingMainCfg.dictCapConst c₂
      (detVizingIdx "log2Word") (detVizingIdx "rdictInit") (detVizingIdx "initRange")
      (detVizingIdx "detEulerColor") (detVizingIdx "writeOutput")) := rfl

theorem derecDetMinC_detVizingProgramAt (c : ℕ) :
    derecDetMinC (detVizingProgramAt c) = derecDetMinC (detVizingProgramAt 0) := by
  have hprocs : ∀ k, (detVizingProgramAt k).procs =
      detVizingMainProg detVizingMainCfg.vertArrays detVizingMainCfg.poolSlope
        detVizingMainCfg.poolConst detVizingMainCfg.dictCapConst k
        (detVizingIdx "log2Word") (detVizingIdx "rdictInit") (detVizingIdx "initRange")
        (detVizingIdx "detEulerColor") (detVizingIdx "writeOutput") ::
      (linkProcs detVizingTailMods).map (fun nb => nb.2 detVizingIdx) := by
    intro k
    change (linkProcs (detVizingMods k)).map (fun nb => nb.2 (linkIndex (detVizingMods k))) = _
    rw [linkIndex_detVizingMods_eq k]
    rfl
  have hlen : (detVizingProgramAt c).procs.length = (detVizingProgramAt 0).procs.length := by
    rw [hprocs c, hprocs 0]; rfl
  have hcomp : (compileProg (detVizingProgramAt c)).length =
      (compileProg (detVizingProgramAt 0)).length := by
    simp only [compileProg, compileProcsAux_length]
    rw [hprocs c, hprocs 0]
    simp only [List.map_cons, List.sum_cons, procLen]
    rw [detVizingMainProg_stmtLen_eq c 0]
  have hreg : progRegBound (detVizingProgramAt c) = progRegBound (detVizingProgramAt 0) := by
    unfold progRegBound
    rw [hprocs c, hprocs 0]
    rw [List.foldr_cons, List.foldr_cons]
    rw [detVizingMainProg_stmtRegBound_eq c 0]
  unfold derecDetMinC
  rw [hlen, hcomp, hreg]

/-- Fixed compile-time linear-word-size constant for Theorem 1.1:
`max detVizingMainCfg.detMainLinearWordC (derecDetMinC (detVizingProgramAt 0))`. -/
def detVizingCProg : ℕ :=
  max detVizingMainCfg.detMainLinearWordC (derecDetMinC (detVizingProgramAt 0))

/-- The unified deterministic Theorem 1.1 WordRAM program (`procedure 0 = detVizingMain`). -/
def detVizingProgram : Program :=
  detVizingProgramAt detVizingCProg

theorem detVizingCProg_ge_lin : detVizingMainCfg.detMainLinearWordC ≤ detVizingCProg :=
  le_max_left _ _

theorem detVizingCProg_ge_derec : derecDetMinC detVizingProgram ≤ detVizingCProg := by
  unfold detVizingProgram
  rw [derecDetMinC_detVizingProgramAt]
  exact le_max_right _ _

/-! ### 3. Chunked lookup and `Nodup` across all 22 modules -/

private theorem list_idxOf_append_det {α : Type} [BEq α] [LawfulBEq α]
    (l₁ l₂ : List α) (a : α) :
    (l₁ ++ l₂).idxOf a = if l₁.idxOf a < l₁.length then l₁.idxOf a else l₁.length + l₂.idxOf a := by
  induction l₁ with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.cons_append, List.idxOf_cons, List.length_cons]
    by_cases h : (hd == a) = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, ih]
      split_ifs with hlt <;> omega

/-- Chunked index lookup (keeps recursion depth small in kernel `decide`). -/
def detChunkedIdxOf (s : String) : List (List String) → ℕ
  | [] => 0
  | c :: cs =>
    let i := c.idxOf s
    if i < c.length then i else c.length + detChunkedIdxOf s cs

private theorem list_idxOf_flatten_eq (s : String) (cs : List (List String)) :
    cs.flatten.idxOf s = detChunkedIdxOf s cs := by
  induction cs with
  | nil => simp [detChunkedIdxOf]
  | cons c cs ih =>
    simp only [List.flatten_cons, detChunkedIdxOf, list_idxOf_append_det, ih]

/-- 17 small chunks (each ≤ 31 names) covering all 22 modules in exact link order. -/
def detNameChunks : List (List String) :=
  [ ["detVizingMain", "log2Word", "initRange", "writeOutput", "detEulerColor"] ++
      sec10BaseMod.names ++ graphMod.names ++ arrayMod.names,
    cor44ModNames,
    extendModNames.take 16,
    extendModNames.drop 16,
    sparsifyMod.names.take 17,
    sparsifyMod.names.drop 17,
    colorSmallMod.names,
    sec7ProgMod.names.take 21,
    (sec7ProgMod.names.drop 21).take 21,
    sec7ProgMod.names.drop 42,
    fanProgUMod.names ++ fanCommonMod.names,
    sec8Mod.names.take 20,
    sec8Mod.names.drop 20,
    ds9DetMod.names.take 21,
    (ds9DetMod.names.drop 21).take 20,
    ds9DetMod.names.drop 41,
    dllMod.names ++ vsetsMod.names ++ idxSetMod.names ++ colorCountMod.names ++ detDictMod.names ]

/-- Fast chunked index table equal to `detVizingIdx`. -/
def fastDetIdx (nm : String) : ℕ := detChunkedIdxOf nm detNameChunks

theorem linkNames_detVizingMods_eq_flatten (c : ℕ) :
    linkNames (detVizingMods c) = detNameChunks.flatten := by
  have hext : extendModNames.take 16 ++ extendModNames.drop 16 = extendModNames :=
    List.take_append_drop 16 _
  have hsp : sparsifyMod.names.take 17 ++ sparsifyMod.names.drop 17 = sparsifyMod.names :=
    List.take_append_drop 17 _
  have hs7 : sec7ProgMod.names.take 21 ++ ((sec7ProgMod.names.drop 21).take 21 ++
      sec7ProgMod.names.drop 42) = sec7ProgMod.names := by
    have hA := List.take_append_drop 21 (sec7ProgMod.names.drop 21)
    rw [List.drop_drop] at hA
    have hB := List.take_append_drop 21 sec7ProgMod.names
    rw [← hA] at hB; exact hB
  have hs8 : sec8Mod.names.take 20 ++ sec8Mod.names.drop 20 = sec8Mod.names :=
    List.take_append_drop 20 _
  have hd9 : ds9DetMod.names.take 21 ++ ((ds9DetMod.names.drop 21).take 20 ++
      ds9DetMod.names.drop 41) = ds9DetMod.names := by
    have hA := List.take_append_drop 20 (ds9DetMod.names.drop 21)
    rw [List.drop_drop] at hA
    have hB := List.take_append_drop 21 ds9DetMod.names
    rw [← hA] at hB; exact hB
  simp only [detNameChunks, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]
  have hL :
      extendModNames.take 16 ++ (extendModNames.drop 16 ++
        (sparsifyMod.names.take 17 ++ (sparsifyMod.names.drop 17 ++
        (colorSmallMod.names ++ (sec7ProgMod.names.take 21 ++
        ((sec7ProgMod.names.drop 21).take 21 ++ (sec7ProgMod.names.drop 42 ++
        (fanProgUMod.names ++ (fanCommonMod.names ++
        (sec8Mod.names.take 20 ++ (sec8Mod.names.drop 20 ++
        (ds9DetMod.names.take 21 ++ ((ds9DetMod.names.drop 21).take 20 ++
        (ds9DetMod.names.drop 41 ++ (dllMod.names ++ (vsetsMod.names ++
        (idxSetMod.names ++ (colorCountMod.names ++ detDictMod.names)))))))))))))))))) =
      extendModNames ++ (sparsifyMod.names ++ (colorSmallMod.names ++
        (sec7ProgMod.names ++ (fanProgUMod.names ++ (fanCommonMod.names ++ (sec8Mod.names ++
        (ds9DetMod.names ++ (dllMod.names ++ (vsetsMod.names ++ (idxSetMod.names ++
        (colorCountMod.names ++ detDictMod.names))))))))))) := by
    rw [← List.append_assoc (extendModNames.take 16), hext,
      ← List.append_assoc (sparsifyMod.names.take 17), hsp,
      ← List.append_assoc (sec7ProgMod.names.drop 21 |>.take 21),
      ← List.append_assoc (sec7ProgMod.names.take 21), hs7,
      ← List.append_assoc (sec8Mod.names.take 20), hs8,
      ← List.append_assoc (ds9DetMod.names.drop 21 |>.take 20),
      ← List.append_assoc (ds9DetMod.names.take 21), hd9]
  rw [hL]
  have hext_nm : (extendMod "sparsifyTypes" "colorSmallEntry").names = extendModNames := rfl
  have hcor_nm : (cor44Mod detVizingExtCfg).names = cor44ModNames := rfl
  simp only [detVizingMods, detVizingTailMods, detVizingMainMod, log2WordMod, initRangeMod,
    writeOutputMod, detEulerColorMod, linkNames, linkProcs, Module.names, List.flatMap_cons,
    List.flatMap_nil, List.map_append, List.map_cons, List.cons_append, List.nil_append,
    List.append_nil] at hext_nm hcor_nm ⊢
  rw [hcor_nm, hext_nm]

theorem detVizingIdx_eq_fast : detVizingIdx = fastDetIdx := by
  funext nm
  change (linkNames (detVizingMods 0)).idxOf nm = detChunkedIdxOf nm detNameChunks
  rw [linkNames_detVizingMods_eq_flatten 0, list_idxOf_flatten_eq]

private theorem not_mem_of_contains_false :
    ∀ {xs : List String} {x : String}, xs.contains x = false → x ∉ xs
  | [], _, _ => List.not_mem_nil
  | y :: ys, x, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    intro hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h.1 rfl
    · exact not_mem_of_contains_false h.2 hm'

private def checkNodupChunk : List String → Bool
  | [] => true
  | x :: xs => (!xs.contains x) && checkNodupChunk xs

private theorem nodup_of_checkChunk : ∀ {xs : List String}, checkNodupChunk xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [checkNodupChunk, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨not_mem_of_contains_false h.1, nodup_of_checkChunk h.2⟩

private def checkDisjointChunks (c₁ c₂ : List String) : Bool :=
  c₁.all fun x => !c₂.contains x

private theorem disjoint_of_checkChunks {c₁ c₂ : List String} (h : checkDisjointChunks c₁ c₂ = true) :
    ∀ x ∈ c₁, x ∉ c₂ := by
  intro x hx
  simp only [checkDisjointChunks, List.all_eq_true, Bool.not_eq_true'] at h
  exact not_mem_of_contains_false (h x hx)

private def checkAllChunks : List (List String) → Bool
  | [] => true
  | c :: cs => checkNodupChunk c && cs.all (checkDisjointChunks c) && checkAllChunks cs

private theorem nodup_flatten_of_checkAll :
    ∀ {cs : List (List String)}, checkAllChunks cs = true → cs.flatten.Nodup
  | [], _ => List.nodup_nil
  | c :: cs, h => by
    simp only [checkAllChunks, Bool.and_eq_true, List.all_eq_true] at h
    rw [List.flatten_cons, List.nodup_append]
    refine ⟨nodup_of_checkChunk h.1.1, nodup_flatten_of_checkAll h.2, fun x hx y hy hxy => ?_⟩
    subst hxy
    obtain ⟨c', hc', hxc'⟩ := List.mem_flatten.mp hy
    exact disjoint_of_checkChunks (h.1.2 c' hc') x hx hxc'

private def checkDisjointLists (cs₁ cs₂ : List (List String)) : Bool :=
  cs₁.all fun c₁ => cs₂.all (checkDisjointChunks c₁)

private theorem nodup_flatten_append_of_check {cs₁ cs₂ : List (List String)}
    (h₁ : cs₁.flatten.Nodup) (h₂ : cs₂.flatten.Nodup)
    (hdisj : checkDisjointLists cs₁ cs₂ = true) :
    (cs₁ ++ cs₂).flatten.Nodup := by
  rw [List.flatten_append, List.nodup_append]
  refine ⟨h₁, h₂, fun x hx y hy hxy => ?_⟩
  subst hxy
  obtain ⟨c₁, hc₁, hxc₁⟩ := List.mem_flatten.mp hx
  obtain ⟨c₂, hc₂, hxc₂⟩ := List.mem_flatten.mp hy
  simp only [checkDisjointLists, List.all_eq_true] at hdisj
  exact disjoint_of_checkChunks (hdisj c₁ hc₁ c₂ hc₂) x hxc₁ hxc₂

private def detQ1 : List (List String) := detNameChunks.take 4
private def detQ2 : List (List String) := (detNameChunks.drop 4).take 4
private def detQ3 : List (List String) := (detNameChunks.drop 8).take 4
private def detQ4 : List (List String) := detNameChunks.drop 12

private theorem detQ1_nodup : detQ1.flatten.Nodup := nodup_flatten_of_checkAll (by decide)
private theorem detQ2_nodup : detQ2.flatten.Nodup := nodup_flatten_of_checkAll (by decide)
private theorem detQ3_nodup : detQ3.flatten.Nodup := nodup_flatten_of_checkAll (by decide)
private theorem detQ4_nodup : detQ4.flatten.Nodup := nodup_flatten_of_checkAll (by decide)
private theorem detQ12_disj : checkDisjointLists detQ1 detQ2 = true := by decide
private theorem detQ34_disj : checkDisjointLists detQ3 detQ4 = true := by decide
private theorem detQ13_disj : checkDisjointLists detQ1 detQ3 = true := by decide
private theorem detQ14_disj : checkDisjointLists detQ1 detQ4 = true := by decide
private theorem detQ23_disj : checkDisjointLists detQ2 detQ3 = true := by decide
private theorem detQ24_disj : checkDisjointLists detQ2 detQ4 = true := by decide

private theorem detNameChunks_nodup : detNameChunks.flatten.Nodup := by
  have hsplit : detNameChunks = (detQ1 ++ detQ2) ++ (detQ3 ++ detQ4) := by
    have hA := List.take_append_drop 4 (detNameChunks.drop 8)
    rw [List.drop_drop] at hA
    have hB := List.take_append_drop 4 (detNameChunks.drop 4)
    rw [List.drop_drop] at hB
    have hC := List.take_append_drop 4 detNameChunks
    rw [← hA] at hB; rw [← hB] at hC
    simpa [detQ1, detQ2, detQ3, detQ4, List.append_assoc] using hC.symm
  have h12 : (detQ1 ++ detQ2).flatten.Nodup :=
    nodup_flatten_append_of_check detQ1_nodup detQ2_nodup detQ12_disj
  have h34 : (detQ3 ++ detQ4).flatten.Nodup :=
    nodup_flatten_append_of_check detQ3_nodup detQ4_nodup detQ34_disj
  have hd_all : checkDisjointLists (detQ1 ++ detQ2) (detQ3 ++ detQ4) = true := by
    have h13 := detQ13_disj; have h14 := detQ14_disj
    have h23 := detQ23_disj; have h24 := detQ24_disj
    simp only [checkDisjointLists, List.all_append, Bool.and_eq_true, List.all_eq_true] at h13 h14 h23 h24 ⊢
    exact ⟨fun c hc => ⟨h13 c hc, h14 c hc⟩, fun c hc => ⟨h23 c hc, h24 c hc⟩⟩
  rw [hsplit]
  exact nodup_flatten_append_of_check h12 h34 hd_all

/-- All procedure names across all 22 modules of `detVizingMods c` are pairwise distinct. -/
theorem detVizingMods_nodup (c : ℕ) : (linkNames (detVizingMods c)).Nodup := by
  rw [linkNames_detVizingMods_eq_flatten c]
  exact detNameChunks_nodup

/-! ### 4. Determinism (`Program.IsDeterministic`) across all 22 modules -/

private theorem log2WordMod_noRand : log2WordMod.NoRand := by unfold log2WordMod; wram_no_rand
private theorem initRangeMod_noRand : initRangeMod.NoRand := by unfold initRangeMod; wram_no_rand
private theorem writeOutputMod_noRand : writeOutputMod.NoRand := by unfold writeOutputMod; wram_no_rand
private theorem graphMod_noRand : graphMod.NoRand := by unfold graphMod; wram_no_rand
private theorem arrayMod_noRand : arrayMod.NoRand := by unfold arrayMod; wram_no_rand

/-- The entire 22-module linked program `detVizingProgram` contains zero `Stmt.rand` statements. -/
theorem detVizingProgram_isDeterministic : detVizingProgram.IsDeterministic := by
  refine link_isDeterministic fun m hm => ?_
  simp only [detVizingMods, detVizingTailMods, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact detVizingMainMod_noRand _ _ _
  · exact log2WordMod_noRand
  · exact initRangeMod_noRand
  · exact writeOutputMod_noRand
  · exact detEulerColorMod_noRand _
  · exact sec10BaseMod_noRand
  · exact graphMod_noRand
  · exact arrayMod_noRand
  · exact cor44Mod_noRand _
  · exact extendMod_noRand _ _
  · exact sparsifyMod_noRand
  · exact colorSmallMod_noRand
  · exact sec7ProgMod_noRand
  · exact fanProgUMod_noRand
  · exact fanCommonMod_noRand
  · exact sec8Mod_noRand
  · exact ds9DetMod_noRand
  · exact dllMod_noRand
  · exact vsetsMod_noRand
  · exact idxSetMod_noRand
  · exact colorCountMod_noRand
  · exact detDictMod_noRand

/-! ### 5. Individual module placements (`wram_module_mem`, zero module unfolding) -/

theorem detVizingProgram_placed_mod {m : Module String}
    (hm : m ∈ detVizingMods detVizingCProg) :
    m.Placed detVizingProgram detVizingIdx := by
  have h := link_placed (detVizingMods_nodup detVizingCProg) hm
  rwa [linkIndex_detVizingMods_eq] at h

theorem detVizingProgram_mainPlaced :
    (detVizingMainMod detVizingMainCfg detVizingCProg "rdictInit").Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods; wram_module_mem)

theorem detVizingProgram_log2Placed : log2WordMod.Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_initPlaced : initRangeMod.Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_woPlaced : writeOutputMod.Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_eulerPlaced :
    (detEulerColorMod "cor44Prog").Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_sec10Placed : sec10BaseMod.Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_graphPlaced : graphMod.Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_arrayPlaced : arrayMod.Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_cor44Placed :
    (cor44Mod detVizingExtCfg).Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_extendModPlaced :
    (extendMod "sparsifyTypes" "colorSmallEntry").Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_sparsifyModPlaced : sparsifyMod.Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_colorSmallModPlaced : colorSmallMod.Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_sec7ModPlaced : sec7ProgMod.Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_fanUModPlaced : fanProgUMod.Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_fanCommonModPlaced : fanCommonMod.Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_sec8ModPlaced : sec8Mod.Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_ds9DetModPlaced : ds9DetMod.Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_dllModPlaced : dllMod.Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_vsetsModPlaced : vsetsMod.Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_idxSetModPlaced : idxSetMod.Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_colorCountModPlaced : colorCountMod.Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

theorem detVizingProgram_dictPlaced : detDictMod.Placed detVizingProgram detVizingIdx :=
  detVizingProgram_placed_mod (by unfold detVizingMods detVizingTailMods; wram_module_mem)

/-! ### 6. Non-hash disjointness and placement bundles -/

theorem notHash_of_chunk_lt (nms : List String)
    (h : nms.all (fun x => decide (fastDetIdx x < fastDetIdx "rdictInit")) = true) :
    ∀ nm ∈ nms, (rdictProcsOfIdx fastDetIdx).isHash (fastDetIdx nm) = false := by
  have h5 : fastDetIdx "rdictInit" ≤ fastDetIdx "rdictLookup" ∧
      fastDetIdx "rdictInit" ≤ fastDetIdx "rdictInsert" ∧
      fastDetIdx "rdictInit" ≤ fastDetIdx "rdictDelete" ∧
      fastDetIdx "rdictInit" ≤ fastDetIdx "rdictClear" := by decide
  intro nm hnm
  have hlt : fastDetIdx nm < fastDetIdx "rdictInit" := by
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    exact h nm hnm
  rw [RDictProcs.isHash_eq_false_iff]
  dsimp only [rdictProcsOfIdx]
  omega

theorem detVizingProgram_idx0 : detVizingIdx "detVizingMain" = 0 := by
  rw [detVizingIdx_eq_fast]; decide

theorem detVizingProgram_rdictDistinct : (rdictProcsOfIdx detVizingIdx).Distinct := by
  rw [detVizingIdx_eq_fast]; unfold RDictProcs.Distinct rdictProcsOfIdx; decide

theorem detVizingProgram_notHash_nonDict :
    ∀ nm ∈ detTheorem11NonDictNames,
      (rdictProcsOfIdx detVizingIdx).isHash (detVizingIdx nm) = false := by
  rw [detVizingIdx_eq_fast]
  exact notHash_of_chunk_lt detTheorem11NonDictNames (by decide)

theorem detVizingProgram_notHash_cor44 :
    ∀ nm ∈ cor44ModNames, (rdictProcsOfIdx detVizingIdx).isHash (detVizingIdx nm) = false := by
  rw [detVizingIdx_eq_fast]
  exact notHash_of_chunk_lt cor44ModNames (by decide)

theorem detVizingProgram_notHash_extend :
    ∀ nm ∈ extendModNames, (rdictProcsOfIdx detVizingIdx).isHash (detVizingIdx nm) = false := by
  rw [detVizingIdx_eq_fast]
  have h1 := notHash_of_chunk_lt (extendModNames.take 16) (by decide)
  have h2 := notHash_of_chunk_lt (extendModNames.drop 16) (by decide)
  intro nm hnm
  rw [← List.take_append_drop 16 extendModNames, List.mem_append] at hnm
  rcases hnm with ha | hb
  · exact h1 nm ha
  · exact h2 nm hb

theorem detVizingProgram_notHash_sparsify :
    ∀ nm ∈ linkNames [sparsifyMod],
      (rdictProcsOfIdx detVizingIdx).isHash (detVizingIdx nm) = false := by
  rw [detVizingIdx_eq_fast]
  have h1 := notHash_of_chunk_lt (sparsifyMod.names.take 17) (by decide)
  have h2 := notHash_of_chunk_lt (sparsifyMod.names.drop 17) (by decide)
  intro nm hnm
  have hnm' : nm ∈ sparsifyMod.names := by simpa [linkNames, linkProcs, Module.names] using hnm
  rw [← List.take_append_drop 17 sparsifyMod.names, List.mem_append] at hnm'
  rcases hnm' with ha | hb
  · exact h1 nm ha
  · exact h2 nm hb

theorem detVizingProgram_notHash_colorSmall :
    ∀ nm ∈ linkNames [colorSmallMod],
      (rdictProcsOfIdx detVizingIdx).isHash (detVizingIdx nm) = false := by
  rw [detVizingIdx_eq_fast]
  have h1 := notHash_of_chunk_lt colorSmallMod.names (by decide)
  intro nm hnm
  exact h1 nm (by simpa [linkNames, linkProcs, Module.names] using hnm)

theorem detVizingProgram_notHash_sec8 :
    ∀ nm ∈ linkNames sec8CoreMods,
      (rdictProcsOfIdx detVizingIdx).isHash (detVizingIdx nm) = false := by
  rw [detVizingIdx_eq_fast]
  have h1 := notHash_of_chunk_lt (sec8Mod.names.take 20) (by decide)
  have h2 := notHash_of_chunk_lt (sec8Mod.names.drop 20) (by decide)
  have h3 := notHash_of_chunk_lt (dllMod.names ++ idxSetMod.names) (by decide)
  intro nm hnm
  have hmem : nm ∈ sec8Mod.names ∨ nm ∈ dllMod.names ∨ nm ∈ idxSetMod.names := by
    simpa [sec8CoreMods, linkNames, linkProcs, Module.names] using hnm
  rcases hmem with h8 | hrest
  · rw [← List.take_append_drop 20 sec8Mod.names, List.mem_append] at h8
    rcases h8 with ha | hb
    · exact h1 nm ha
    · exact h2 nm hb
  · refine h3 nm ?_
    simp only [List.mem_append]
    rcases hrest with a | b
    · exact Or.inl a
    · exact Or.inr b

private theorem mk_sec8Placed_detDict {idx : String → ℕ} {p : Program} {cb kb : Option ℕ}
    (h1 : sec8Mod.Placed p idx) (h2 : dllMod.Placed p idx) (h3 : idxSetMod.Placed p idx)
    (hdist : (rdictProcsOfIdx idx).Distinct)
    (hnh : ∀ nm ∈ linkNames sec8CoreMods, (rdictProcsOfIdx idx).isHash (idx nm) = false) :
    Sec8Placed (detDictRDictProcs idx cb kb) p idx :=
  ⟨h1, h2, h3, rfl, rfl, rfl, hdist, hnh⟩

private theorem detDictRDictProcs_isHash_eq {idx : String → ℕ} {cb kb : Option ℕ} (f : ℕ) :
    (detDictRDictProcs idx cb kb).isHash f = (rdictProcsOfIdx idx).isHash f := rfl

/-- Concrete `Sec8Placed` certificate for `detVizingProgram` and any `(cb, kb)` dictionary bounds. -/
theorem detVizingProgram_sec8Placed (cb kb : Option ℕ) :
    Sec8Placed (detDictRDictProcs detVizingIdx cb kb) detVizingProgram detVizingIdx :=
  mk_sec8Placed_detDict detVizingProgram_sec8ModPlaced detVizingProgram_dllModPlaced
    detVizingProgram_idxSetModPlaced detVizingProgram_rdictDistinct detVizingProgram_notHash_sec8

/-- Concrete `ExtendPlaced` certificate for `detVizingProgram`. -/
theorem detVizingProgram_extendPlaced (cb kb : Option ℕ) :
    ExtendPlaced (detDictRDictProcs detVizingIdx cb kb) "sparsifyTypes" "colorSmallEntry"
      detVizingProgram detVizingIdx :=
  ⟨detVizingProgram_extendModPlaced,
   detVizingProgram_sec8Placed cb kb,
   fun nm hnm => (detDictRDictProcs_isHash_eq _).trans (detVizingProgram_notHash_extend nm hnm)⟩

/-- Concrete `SparsifyPlaced` certificate for `detVizingProgram`. -/
theorem detVizingProgram_sparsifyPlaced (cb kb : Option ℕ) :
    SparsifyPlaced (detDictRDictProcs detVizingIdx cb kb) detVizingProgram detVizingIdx :=
  ⟨detVizingProgram_sparsifyModPlaced,
   detVizingProgram_sec8Placed cb kb,
   fun nm hnm => (detDictRDictProcs_isHash_eq _).trans (detVizingProgram_notHash_sparsify nm hnm)⟩

/-- Concrete `ColorSmallPlaced` certificate for `detVizingProgram`. -/
theorem detVizingProgram_colorSmallPlaced (cb kb : Option ℕ) :
    ColorSmallPlaced (detDictRDictProcs detVizingIdx cb kb) detVizingProgram detVizingIdx :=
  ⟨detVizingProgram_colorSmallModPlaced,
   detVizingProgram_sec8Placed cb kb,
   fun nm hnm => (detDictRDictProcs_isHash_eq _).trans (detVizingProgram_notHash_colorSmall nm hnm)⟩

end VizingDet
