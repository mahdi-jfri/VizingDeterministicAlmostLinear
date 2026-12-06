module

public import VizingDet.Prog.Extend.ExtendProg
public import VizingDet.Sec8.Bundle
public import WordRAM.Derec.Guard

/-!
# Bundled `Extend-Coloring` WordRAM Module (`extendMod`, Lemma 4.3, Section 7)

Bundles all 31 deterministic WordRAM procedures of `Extend-Coloring` into a single `Module String`
parameterized by the procedure names `(sparsifyName colorSmallName : String)` of `Sparsify-Types`
and `Color-Small`, in strict caller-before-callee order (`extendColoring` first, followed by its
splitting, light-child, heavy-child, and subproblem-DS helpers):

* `extendMod (sparsifyName colorSmallName : String) : Module String`: all 31 deterministic
  procedures (`extendMod_noRand`, `extendMod_names_nodup`).
* `ExtendPlaced (dp : RDictProcs) (sparsifyName colorSmallName : String) (p : Program) (idx : String → ℕ)`:
  placement contract combining `(extendMod sparsifyName colorSmallName).Placed p idx`,
  `Sec8Placed dp p idx`, and non-hash disjointness for all 31 procedure names.
* `extendProg_calls_mem`, `extendMod_extendColoring_isGuarded`, and `extendMod_isGuarded`:
  guarded-recursion theorems ready for `WordRAM.derec_linear` / `derec_linear_explicit`.
* `extendMod_omeets`: single combined theorem proving that if `idx sparsifyName` meets
  `sparsifyProgOSpec w spCfg` and `idx colorSmallName` meets `colorSmallProgOSpec w csCfg` under
  `rdictOracle w dp isPriv`, then `idx "extendColoring"` meets
  `extendProgOSpec w (extendProgCfgOf spCfg csCfg)` under `rdictOracle w dp isPriv`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Module definition (strict caller-before-callee order) -/

/-- All 31 deterministic WordRAM procedures of `Extend-Coloring`, parameterized by the procedure
names of `Sparsify-Types` (`sparsifyName`) and `Color-Small` (`colorSmallName`).
Procedure 0 of the module is `"extendColoring"`, which is guarded self-recursive on register `0`;
all remaining 30 procedures are strictly non-recursive and ordered caller-before-callee. -/
def extendMod (sparsifyName colorSmallName : String) : Module String := ⟨[
  -- Tier 0: Guarded recursive `Extend-Coloring` entry
  ("extendColoring", fun idx =>
    extendProg (idx "extendColoring") (idx "u3Count") (idx colorSmallName) (idx sparsifyName)
      (idx "extSplitAll") (idx "extLoadLight") (idx "extFinishLight")
      (idx "extPrepHeavy") (idx "extFinishHeavyA") (idx "extFinishHeavyB")),
  -- Tier 1: Combined splitting wrapper
  ("extSplitAll", fun idx =>
    extSplitAll (idx "extSplitA") (idx "extSplitB1") (idx "extSplitB2")
      (idx "extSplitC1") (idx "extSplitC2")),
  -- Tier 2: Splitting, light-child, and heavy-child phase wrappers
  ("extSplitA", fun idx =>
    extSplitA (idx "extSaveHeaders") (idx "extExtractEdges") (idx "extExtractFans")
      (idx "subColClear") (idx "u3Clear") (idx "extClassifyFans")),
  ("extSplitB1", fun idx =>
    extSplitB1 (idx "extClassifyEdges") (idx "extFindHeavy")),
  ("extSplitB2", fun idx =>
    extSplitB2 (idx "extComputeOffsets") (idx "extBuildSwapA")),
  ("extSplitC1", fun idx =>
    extSplitC1 (idx "extBuildSwapB") (idx "extPackLightEdges")),
  ("extSplitC2", fun idx =>
    extSplitC2 (idx "extPackFans") (idx "ds9ArrZero")),
  ("extLoadLight", fun idx =>
    extLoadLight (idx "extUnpackLightEdges") (idx "extBuildSubDS") (idx "ds9ArrZero")),
  ("extFinishLight", fun idx =>
    extFinishLight (idx "extWriteBackLight") (idx "subColClear") (idx "u3Clear")),
  ("extPrepHeavy", fun idx =>
    extPrepHeavy (idx "extSaveNonStarAndPackStar") (idx "extBuildSubDS") (idx "ds9ArrZero")),
  ("extFinishHeavyA", fun idx =>
    extFinishHeavyA (idx "extSaveHeaders") (idx "extExtractEdges")
      (idx "subColClear") (idx "u3Clear")),
  ("extFinishHeavyB", fun idx =>
    extFinishHeavyB (idx "extDecodeStarColors") (idx "extUndoSwaps") (idx "extRestoreNonStar")
      (idx "extBuildSubDS") (idx "ds9ArrZero")),
  -- Tier 3: Subproblem data-structure construction
  ("extBuildSubDS", fun idx =>
    extBuildSubDS (idx "subColWriteHeader") (idx "subColInit")
      (idx "u3WriteHeader") (idx "u3Init") (idx "extInsertFans")),
  ("extInsertFans", fun idx =>
    extInsertFans (idx "u3Insert")),
  -- Tier 4: Pure `MeetsPriv` helpers (never call the dictionary)
  ("extExtractFans", fun idx =>
    extExtractFans (idx "u3CopyActiveIds") (idx "u3ReadRec") (idx "ds9ArrZero")),
  ("extSaveHeaders", fun _ => extSaveHeaders),
  ("extExtractEdges", fun _ => extExtractEdges),
  ("extClassifyFans", fun _ => extClassifyFans),
  ("extClassifyEdges", fun _ => extClassifyEdges),
  ("extFindHeavy", fun _ => extFindHeavy),
  ("extComputeOffsets", fun _ => extComputeOffsets),
  ("extBuildSwapA", fun _ => extBuildSwapA),
  ("extBuildSwapB", fun _ => extBuildSwapB),
  ("extPackLightEdges", fun _ => extPackLightEdges),
  ("extPackFans", fun _ => extPackFans),
  ("extUnpackLightEdges", fun _ => extUnpackLightEdges),
  ("extWriteBackLight", fun _ => extWriteBackLight),
  ("extSaveNonStarAndPackStar", fun _ => extSaveNonStarAndPackStar),
  ("extDecodeStarColors", fun _ => extDecodeStarColors),
  ("extUndoSwaps", fun _ => extUndoSwaps),
  ("extRestoreNonStar", fun _ => extRestoreNonStar)
]⟩

/-- The 31 procedure names exported by `extendMod` (independent of `sparsifyName` and
`colorSmallName`). -/
def extendModNames : List String :=
  ["extendColoring", "extSplitAll",
   "extSplitA", "extSplitB1", "extSplitB2", "extSplitC1", "extSplitC2",
   "extLoadLight", "extFinishLight", "extPrepHeavy", "extFinishHeavyA", "extFinishHeavyB",
   "extBuildSubDS", "extInsertFans",
   "extExtractFans", "extSaveHeaders", "extExtractEdges",
   "extClassifyFans", "extClassifyEdges", "extFindHeavy", "extComputeOffsets",
   "extBuildSwapA", "extBuildSwapB", "extPackLightEdges", "extPackFans",
   "extUnpackLightEdges", "extWriteBackLight", "extSaveNonStarAndPackStar",
   "extDecodeStarColors", "extUndoSwaps", "extRestoreNonStar"]

theorem extendMod_names_eq (sparsifyName colorSmallName : String) :
    (extendMod sparsifyName colorSmallName).procs.map Prod.fst = extendModNames := rfl

theorem extendMod_names_nodup : extendModNames.Nodup :=
  nodup_of_check (by decide)

theorem extendMod_linkNames_nodup (sparsifyName colorSmallName : String) :
    (linkNames [extendMod sparsifyName colorSmallName]).Nodup := by
  simpa [linkNames, linkProcs_cons, linkProcs_nil, extendMod_names_eq] using extendMod_names_nodup

/-- Every procedure in `extendMod` is deterministic (`NoRand`). -/
theorem extendMod_noRand (sparsifyName colorSmallName : String) :
    (extendMod sparsifyName colorSmallName).NoRand := by
  unfold extendMod
  wram_no_rand

/-! ### Placement contract (`ExtendPlaced`) -/

/-- The 17 pure `MeetsPriv` helper procedure names in `extendMod` that never call the dictionary. -/
def extendNoDictNames : List String :=
  ["extExtractFans", "extSaveHeaders", "extExtractEdges",
   "extClassifyFans", "extClassifyEdges", "extFindHeavy", "extComputeOffsets",
   "extBuildSwapA", "extBuildSwapB", "extPackLightEdges", "extPackFans",
   "extUnpackLightEdges", "extWriteBackLight", "extSaveNonStarAndPackStar",
   "extDecodeStarColors", "extUndoSwaps", "extRestoreNonStar"]

/-- Placement contract for linking `extendMod` alongside `Sec8Placed` into any host program `p`
with index table `idx` and arbitrary dictionary parameters `dp : RDictProcs`. -/
structure ExtendPlaced (dp : RDictProcs) (sparsifyName colorSmallName : String)
    (p : Program) (idx : String → ℕ) : Prop where
  ext : (extendMod sparsifyName colorSmallName).Placed p idx
  sec8 : Sec8Placed dp p idx
  notHash : ∀ nm ∈ extendModNames, dp.isHash (idx nm) = false

/-! ### Guarded recursion theorems for `WordRAM.derec_linear` / `derec_linear_explicit` -/

/-- Every procedure called directly inside `extendProg` is one of its 9 non-recursive callees or
`self`. -/
theorem extendProg_calls_mem (self fU3Cnt fColorSmall fSparsify fSplitAll
    fLoadLight fFinishLight fPrepHeavy fFinishHeavyA fFinishHeavyB g : ℕ)
    (h : (extendProg self fU3Cnt fColorSmall fSparsify fSplitAll
      fLoadLight fFinishLight fPrepHeavy fFinishHeavyA fFinishHeavyB).Calls g) :
    g = fU3Cnt ∨ g = fColorSmall ∨ g = fSparsify ∨ g = fSplitAll ∨
    g = fLoadLight ∨ g = fFinishLight ∨ g = fPrepHeavy ∨
    g = fFinishHeavyA ∨ g = fFinishHeavyB ∨ g = self := by
  simp only [extendProg, forRange, forUp, Stmt.Calls, false_or, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | (rfl | rfl | rfl) | rfl | rfl | rfl | rfl <;> tauto

/-- `"extendColoring"` placed via `extendMod` is guarded recursive on register `0` (`ctr`),
provided its index does not alias any of its 9 non-recursive callees. -/
theorem extendMod_extendColoring_isGuarded {sparsifyName colorSmallName : String}
    {p : Program} {idx : String → ℕ}
    (hExt : (extendMod sparsifyName colorSmallName).Placed p idx)
    (h1 : idx "u3Count" ≠ idx "extendColoring")
    (h2 : idx colorSmallName ≠ idx "extendColoring")
    (h3 : idx sparsifyName ≠ idx "extendColoring")
    (h4 : idx "extSplitAll" ≠ idx "extendColoring")
    (h5 : idx "extLoadLight" ≠ idx "extendColoring")
    (h6 : idx "extFinishLight" ≠ idx "extendColoring")
    (h7 : idx "extPrepHeavy" ≠ idx "extendColoring")
    (h8 : idx "extFinishHeavyA" ≠ idx "extendColoring")
    (h9 : idx "extFinishHeavyB" ≠ idx "extendColoring") :
    ∃ rest, p.procs[idx "extendColoring"]? = some (WordRAM.guarded 0 rest) ∧
      ¬ rest.Writes 0 ∧ rest.HalvesAt (idx "extendColoring") 0 := by
  have hproc : p.procs[idx "extendColoring"]? = some (extendProg (idx "extendColoring")
      (idx "u3Count") (idx colorSmallName) (idx sparsifyName) (idx "extSplitAll")
      (idx "extLoadLight") (idx "extFinishLight") (idx "extPrepHeavy")
      (idx "extFinishHeavyA") (idx "extFinishHeavyB")) :=
    hExt.get (show ("extendColoring", fun idx =>
      extendProg (idx "extendColoring") (idx "u3Count") (idx colorSmallName) (idx sparsifyName)
        (idx "extSplitAll") (idx "extLoadLight") (idx "extFinishLight")
        (idx "extPrepHeavy") (idx "extFinishHeavyA") (idx "extFinishHeavyB")) ∈
      (extendMod sparsifyName colorSmallName).procs by simp [extendMod])
  obtain ⟨rest, hbody, hnw, hhalves⟩ := extendProg_isGuarded h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨rest, hbody ▸ hproc, hnw, hhalves⟩

/-- **Program-level `Program.IsGuarded` theorem** (ready for `WordRAM.derec_linear` /
`derec_linear_explicit`): any program `p` placing `extendMod` with `idx "extendColoring"` strictly
below its 9 non-recursive callees and all other procedures strictly non-recursive (`f < g`)
satisfies `p.IsGuarded`. -/
theorem extendMod_isGuarded {sparsifyName colorSmallName : String}
    {p : Program} {idx : String → ℕ}
    (hExt : (extendMod sparsifyName colorSmallName).Placed p idx)
    (h1 : idx "extendColoring" < idx "u3Count")
    (h2 : idx "extendColoring" < idx colorSmallName)
    (h3 : idx "extendColoring" < idx sparsifyName)
    (h4 : idx "extendColoring" < idx "extSplitAll")
    (h5 : idx "extendColoring" < idx "extLoadLight")
    (h6 : idx "extendColoring" < idx "extFinishLight")
    (h7 : idx "extendColoring" < idx "extPrepHeavy")
    (h8 : idx "extendColoring" < idx "extFinishHeavyA")
    (h9 : idx "extendColoring" < idx "extFinishHeavyB")
    (hother : ∀ f s, f ≠ idx "extendColoring" → p.procs[f]? = some s → ∀ g, s.Calls g → f < g) :
    p.IsGuarded := by
  set self := idx "extendColoring"
  have hproc : p.procs[self]? = some (extendProg self
      (idx "u3Count") (idx colorSmallName) (idx sparsifyName) (idx "extSplitAll")
      (idx "extLoadLight") (idx "extFinishLight") (idx "extPrepHeavy")
      (idx "extFinishHeavyA") (idx "extFinishHeavyB")) :=
    hExt.get (show ("extendColoring", fun idx =>
      extendProg (idx "extendColoring") (idx "u3Count") (idx colorSmallName) (idx sparsifyName)
        (idx "extSplitAll") (idx "extLoadLight") (idx "extFinishLight")
        (idx "extPrepHeavy") (idx "extFinishHeavyA") (idx "extFinishHeavyB")) ∈
      (extendMod sparsifyName colorSmallName).procs by simp [extendMod])
  obtain ⟨rest, hbody, hnw, hhalves⟩ :=
    extendProg_isGuarded (Nat.ne_of_gt h1) (Nat.ne_of_gt h2) (Nat.ne_of_gt h3) (Nat.ne_of_gt h4)
      (Nat.ne_of_gt h5) (Nat.ne_of_gt h6) (Nat.ne_of_gt h7) (Nat.ne_of_gt h8) (Nat.ne_of_gt h9)
  refine ⟨fun f => p.procs.length - f, fun f => if f = self then some 0 else none,
    fun f s hs => ?_⟩
  have hf : f < p.procs.length := (List.getElem?_eq_some_iff.mp hs).1
  by_cases hfeq : f = self
  · subst hfeq
    rw [hproc] at hs
    have hseq : s = extendProg self (idx "u3Count") (idx colorSmallName) (idx sparsifyName)
        (idx "extSplitAll") (idx "extLoadLight") (idx "extFinishLight") (idx "extPrepHeavy")
        (idx "extFinishHeavyA") (idx "extFinishHeavyB") := (Option.some.inj hs).symm
    subst hseq
    refine ⟨fun g hg => ?_, fun j hj => ?_⟩
    · rcases extendProg_calls_mem _ _ _ _ _ _ _ _ _ _ g hg with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · simp only [↓reduceIte, Option.some.injEq] at hj
      subst hj
      exact ⟨rest, hbody, hnw, hhalves⟩
  · refine ⟨fun g hg => Or.inl ?_, fun j hj => ?_⟩
    · have hfg := hother f s hfeq hs g hg
      dsimp only; omega
    · simp [hfeq] at hj

/-! ### Non-oracle closure for pure `MeetsPriv` helpers -/

private theorem extendNoDictNames_subset :
    ∀ nm ∈ extendNoDictNames, nm ∈ extendModNames := by
  decide

private theorem ExtendPlaced.ext_both {dp : RDictProcs} {sparsifyName colorSmallName : String}
    {p : Program} {idx : String → ℕ}
    (hP : ExtendPlaced dp sparsifyName colorSmallName p idx)
    (nm : String) (b : Body String)
    (hmem : (nm, b) ∈ (extendMod sparsifyName colorSmallName).procs) :
    dp.isHash (idx nm) = false ∧ p.procs[idx nm]? = some (b idx) := by
  refine ⟨hP.notHash nm ?_, hP.ext.get hmem⟩
  rw [← extendMod_names_eq sparsifyName colorSmallName]
  exact List.mem_map.mpr ⟨(nm, b), hmem, rfl⟩

private theorem ExtendPlaced.ext_at {dp : RDictProcs} {sparsifyName colorSmallName : String}
    {p : Program} {idx : String → ℕ}
    (hP : ExtendPlaced dp sparsifyName colorSmallName p idx)
    (k : ℕ) (hk : k < 31) :
    let e := (extendMod sparsifyName colorSmallName).procs[k]'hk
    dp.isHash (idx e.1) = false ∧ p.procs[idx e.1]? = some (e.2 idx) :=
  hP.ext_both _ _ (List.getElem_mem (l := (extendMod sparsifyName colorSmallName).procs) (n := k) hk)

private theorem ExtendPlaced.noDict_closed {dp : RDictProcs} {sparsifyName colorSmallName : String}
    {p : Program} {idx : String → ℕ}
    (hP : ExtendPlaced dp sparsifyName colorSmallName p idx) {nm : String} {body : Stmt} {h : ℕ}
    (hnm : nm ∈ extendNoDictNames) (hbody : p.procs[idx nm]? = some body)
    (hdir : body.DirectCalls h) :
    (∃ nm' ∈ extendNoDictNames, h = idx nm') ∨ (∃ nm' ∈ sec8NoDictNames, h = idx nm') := by
  have hproc_at : ∀ k (hk : k < 31),
      ((extendMod sparsifyName colorSmallName).procs[k]'hk).1 = nm →
      (((extendMod sparsifyName colorSmallName).procs[k]'hk).2 idx).DirectCalls h := by
    intro k hk hnm_eq
    have hget := (hP.ext_at k hk).2
    rw [hnm_eq, hbody, Option.some.injEq] at hget
    rw [← hget]; exact hdir
  simp only [extendNoDictNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · have hd := hproc_at 14 (by decide) rfl
    simp only [extendMod, List.getElem_cons_succ, List.getElem_cons_zero,
      extExtractFans, forRange, forUp, Stmt.DirectCalls, false_or, or_false] at hd
    rcases hd with rfl | rfl | (rfl | rfl)
    · exact Or.inr ⟨"u3CopyActiveIds", by decide, rfl⟩
    · exact Or.inr ⟨"u3ReadRec", by decide, rfl⟩
    · exact Or.inr ⟨"ds9ArrZero", by decide, rfl⟩
    · exact Or.inr ⟨"ds9ArrZero", by decide, rfl⟩
  · have hd := hproc_at 15 (by decide) rfl; simp [extendMod, extSaveHeaders, Stmt.DirectCalls] at hd
  · have hd := hproc_at 16 (by decide) rfl; simp [extendMod, extExtractEdges, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_at 17 (by decide) rfl; simp [extendMod, extClassifyFans, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_at 18 (by decide) rfl; simp [extendMod, extClassifyEdges, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_at 19 (by decide) rfl; simp [extendMod, extFindHeavy, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_at 20 (by decide) rfl; simp [extendMod, extComputeOffsets, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_at 21 (by decide) rfl; simp [extendMod, extBuildSwapA, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_at 22 (by decide) rfl; simp [extendMod, extBuildSwapB, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_at 23 (by decide) rfl; simp [extendMod, extPackLightEdges, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_at 24 (by decide) rfl; simp [extendMod, extPackFans, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_at 25 (by decide) rfl; simp [extendMod, extUnpackLightEdges, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_at 26 (by decide) rfl; simp [extendMod, extWriteBackLight, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_at 27 (by decide) rfl; simp [extendMod, extSaveNonStarAndPackStar, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_at 28 (by decide) rfl; simp [extendMod, extDecodeStarColors, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_at 29 (by decide) rfl; simp [extendMod, extUndoSwaps, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_at 30 (by decide) rfl; simp [extendMod, extRestoreNonStar, forRange, forUp, Stmt.DirectCalls] at hd

private theorem ExtendPlaced.noOracle_of_noDict {w : ℕ} {dp : RDictProcs}
    {sparsifyName colorSmallName : String} {p : Program} {idx : String → ℕ}
    (hP : ExtendPlaced dp sparsifyName colorSmallName p idx) (isPriv : ℕ → Bool)
    (hSec8NoO : ∀ nm ∈ sec8NoDictNames, p.NoOracle (rdictOracle w dp isPriv) (idx nm))
    {nm : String} (hnm : nm ∈ extendNoDictNames) :
    p.NoOracle (rdictOracle w dp isPriv) (idx nm) := by
  let S : ℕ → Prop :=
    fun f => (∃ nm' ∈ extendNoDictNames, f = idx nm') ∨ p.NoOracle (rdictOracle w dp isPriv) f
  have hS_none : ∀ f, S f → (rdictOracle w dp isPriv).call f = none := by
    rintro f (⟨nm', hnm', rfl⟩ | hno)
    · exact rdictOracle_call_of_not_isHash (hP.notHash nm' (extendNoDictNames_subset nm' hnm'))
    · exact hno f .refl
  have hS_closed : ∀ g body h, S g → p.procs[g]? = some body → body.DirectCalls h → S h := by
    rintro g body h (⟨nm', hnm', rfl⟩ | hno) hbody hdir
    · rcases hP.noDict_closed hnm' hbody hdir with ⟨nm'', hnm'', rfl⟩ | ⟨nm'', hnm'', rfl⟩
      · exact Or.inl ⟨nm'', hnm'', rfl⟩
      · exact Or.inr (hSec8NoO nm'' hnm'')
    · exact Or.inr (fun g' hg' => hno g' ((Program.Reaches.step .refl hbody hdir).trans hg'))
  exact noOracle_of_closed S hS_none hS_closed (Or.inl ⟨nm, hnm, rfl⟩)

/-! ### Main module theorem (`extendMod_omeets`) -/

/-- **Main module specification theorem for `extendMod` (Lemma 4.3, Section 7)**:
given `ExtendPlaced dp sparsifyName colorSmallName p idx`, `15 < 2 ^ w`, and oracle specifications
for `idx sparsifyName` (`sparsifyProgOSpec w spCfg`) and `idx colorSmallName`
(`colorSmallProgOSpec w csCfg`) under `rdictOracle w dp isPriv`, the recursive procedure
`idx "extendColoring"` meets `extendProgOSpec w (extendProgCfgOf spCfg csCfg)` under
`rdictOracle w dp isPriv`. -/
theorem extendMod_omeets {w : ℕ} {dp : RDictProcs} {sparsifyName colorSmallName : String}
    {p : Program} {idx : String → ℕ}
    {spCfg : SparsifyProgCfg} {csCfg : ColorSmallProgCfg}
    (hw : 15 < 2 ^ w)
    (hP : ExtendPlaced dp sparsifyName colorSmallName p idx)
    (isPriv : ℕ → Bool)
    (hSp : OMeets (rdictOracle w dp isPriv) w p (idx sparsifyName) (sparsifyProgOSpec w spCfg))
    (hCS : OMeets (rdictOracle w dp isPriv) w p (idx colorSmallName) (colorSmallProgOSpec w csCfg)) :
    OMeets (rdictOracle w dp isPriv) w p (idx "extendColoring")
      (extendProgOSpec w (extendProgCfgOf spCfg csCfg)) := by
  have hS8 := sec8_placed_specs hw hP.sec8 isPriv
  have hnoO : ∀ nm ∈ extendNoDictNames, p.NoOracle (rdictOracle w dp isPriv) (idx nm) :=
    fun nm hnm => hP.noOracle_of_noDict isPriv hS8.noOracle hnm
  have hArrZeroP : MeetsPriv w p (idx "ds9ArrZero")
      (arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14) :=
    arrZero_meetsPriv (by omega)
      (hP.sec8.dll.get (show ("ds9ArrZero", fun _ => arrZero) ∈ dllMod.procs by simp [dllMod]))
  have hArrZero := hArrZeroP.toOracle (hS8.noOracle "ds9ArrZero" (by decide))
  -- Tier 4: Pure `MeetsPriv` helpers lifted to `OMeets` (indices 14..30 of `extendMod`)
  have hExtF := (extExtractFans_meetsPriv hw (hP.ext_at 14 (by decide)).2
    hS8.u3CopyActiveIds hS8.u3ReadRec hArrZeroP).toOracle (hnoO "extExtractFans" (by decide))
  have hSaveH := (extSaveHeaders_meetsPriv hw (hP.ext_at 15 (by decide)).2).toOracle
    (hnoO "extSaveHeaders" (by decide))
  have hExtE := (extExtractEdges_meetsPriv (w := w) (by omega) (hP.ext_at 16 (by decide)).2).toOracle
    (hnoO "extExtractEdges" (by decide))
  have hClsF0 := (extClassifyFans_meetsPriv hw (hP.ext_at 17 (by decide)).2).toOracle
    (hnoO "extClassifyFans" (by decide))
  have hClsF : OMeets (rdictOracle w dp isPriv) w p (idx "extClassifyFans")
      (((extClassifyFansSpec w).withCost fun x _ => 110 * x.fanList.length + 35).toOSpec DictState) :=
    hClsF0.conseq (fun q args ds => by
      simp only [Spec.toOSpec, Spec.withCost]
      rw [Assn.credits_sub ((110 * q.fanList.length + 35 : ℕ) : ℤ)
            ((110 * q.fanList.length + 30 : ℕ) : ℤ), ← mul_assoc]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by omega)))
      (fun _ _ _ _ _ => Assn.le_mul_gc _)
  have hClsE := (extClassifyEdges_meetsPriv hw (hP.ext_at 18 (by decide)).2).toOracle
    (hnoO "extClassifyEdges" (by decide))
  have hFindH := (extFindHeavy_meetsPriv hw (hP.ext_at 19 (by decide)).2).toOracle
    (hnoO "extFindHeavy" (by decide))
  have hCompOff := (extComputeOffsets_meetsPriv hw (hP.ext_at 20 (by decide)).2).toOracle
    (hnoO "extComputeOffsets" (by decide))
  have hSwapA := (extBuildSwapA_meetsPriv hw (hP.ext_at 21 (by decide)).2).toOracle
    (hnoO "extBuildSwapA" (by decide))
  have hSwapB := (extBuildSwapB_meetsPriv hw (hP.ext_at 22 (by decide)).2).toOracle
    (hnoO "extBuildSwapB" (by decide))
  have hPackE := (extPackLightEdges_meetsPriv hw (hP.ext_at 23 (by decide)).2).toOracle
    (hnoO "extPackLightEdges" (by decide))
  have hPackF := (extPackFans_meetsPriv hw (hP.ext_at 24 (by decide)).2).toOracle
    (hnoO "extPackFans" (by decide))
  have hUnpack := (extUnpackLightEdges_meetsPriv hw (hP.ext_at 25 (by decide)).2).toOracle
    (hnoO "extUnpackLightEdges" (by decide))
  have hWB := (extWriteBackLight_meetsPriv hw (hP.ext_at 26 (by decide)).2).toOracle
    (hnoO "extWriteBackLight" (by decide))
  have hPackStar := (extSaveNonStarAndPackStar_meetsPriv hw (hP.ext_at 27 (by decide)).2).toOracle
    (hnoO "extSaveNonStarAndPackStar" (by decide))
  have hDec := (extDecodeStarColors_meetsPriv hw (hP.ext_at 28 (by decide)).2).toOracle
    (hnoO "extDecodeStarColors" (by decide))
  have hUndo := (extUndoSwaps_meetsPriv hw (hP.ext_at 29 (by decide)).2).toOracle
    (hnoO "extUndoSwaps" (by decide))
  have hRest := (extRestoreNonStar_meetsPriv hw (hP.ext_at 30 (by decide)).2).toOracle
    (hnoO "extRestoreNonStar" (by decide))
  -- Tier 3: Subproblem DS builder (indices 12..13)
  have hInsFP := hP.ext_at 13 (by decide)
  have hInsF := extInsertFans_omeets hw hInsFP.1 hInsFP.2 isPriv hS8.u3Insert
  have hBuildP := hP.ext_at 12 (by decide)
  have hBuild := extBuildSubDS_omeets hw hBuildP.1 hBuildP.2 isPriv
    (hS8.subColWriteHeader.toOracle (hS8.noOracle "subColWriteHeader" (by decide)))
    hS8.subColInit
    (hS8.u3WriteHeader.toOracle (hS8.noOracle "u3WriteHeader" (by decide)))
    (hS8.u3Init.toOracle (hS8.noOracle "u3Init" (by decide)))
    hInsF
  -- Tier 2: Splitting, light-child, and heavy-child phase wrappers (indices 2..11)
  have hSplitAP := hP.ext_at 2 (by decide)
  have hSplitA := extSplitA_omeets hw hSplitAP.1 hSplitAP.2 isPriv
    hSaveH hExtE hExtF hS8.subColClear hS8.u3Clear hClsF
  have hSplitB1P := hP.ext_at 3 (by decide)
  have hSplitB1 := extSplitB1_omeets hw hSplitB1P.1 hSplitB1P.2 isPriv hClsE hFindH
  have hSplitB2P := hP.ext_at 4 (by decide)
  have hSplitB2 := extSplitB2_omeets hw hSplitB2P.1 hSplitB2P.2 isPriv hCompOff hSwapA
  have hSplitC1P := hP.ext_at 5 (by decide)
  have hSplitC1 := extSplitC1_omeets hw hSplitC1P.1 hSplitC1P.2 isPriv hSwapB hPackE
  have hSplitC2P := hP.ext_at 6 (by decide)
  have hSplitC2 := extSplitC2_omeets hw hSplitC2P.1 hSplitC2P.2 isPriv hPackF hArrZero
  have hLoadLP := hP.ext_at 7 (by decide)
  have hLoadL := extLoadLight_omeets hw hLoadLP.1 hLoadLP.2 isPriv hUnpack hBuild hArrZero
  have hFinLP := hP.ext_at 8 (by decide)
  have hFinL := extFinishLight_omeets hw hFinLP.1 hFinLP.2 isPriv hWB hS8.subColClear hS8.u3Clear
  have hPrepHP := hP.ext_at 9 (by decide)
  have hPrepH := extPrepHeavy_omeets hw hPrepHP.1 hPrepHP.2 isPriv hPackStar hBuild hArrZero
  have hFinHAP := hP.ext_at 10 (by decide)
  have hFinHA := extFinishHeavyA_omeets hw hFinHAP.1 hFinHAP.2 isPriv
    hSaveH hExtE hS8.subColClear hS8.u3Clear
  have hFinHBP := hP.ext_at 11 (by decide)
  have hFinHB := extFinishHeavyB_omeets hw hFinHBP.1 hFinHBP.2 isPriv
    hDec hUndo hRest hBuild hArrZero
  -- Tier 1: Combined splitting wrapper (index 1)
  have hSplitAllP := hP.ext_at 1 (by decide)
  have hSplitAll := extSplitAll_omeets hw hSplitAllP.1 hSplitAllP.2 isPriv
    hSplitA hSplitB1 hSplitB2 hSplitC1 hSplitC2
  -- Tier 0: Recursive `Extend-Coloring` (index 0)
  have hExtP := hP.ext_at 0 (by decide)
  exact extendProg_omeets hw hExtP.1 hExtP.2 isPriv
    (hS8.u3Count.toOracle (hS8.noOracle "u3Count" (by decide)))
    hCS hSp hSplitAll hLoadL hFinL hPrepH hFinHA hFinHB

end VizingDet.Prog
