module

public import VizingDet.Prog.ColorSmall.Adapter
public import VizingDet.Sec8.Bundle

/-!
# Bundled `Color-Small` module (`colorSmallMod`), placement, and combined theorem (Item 5)

Bundles all 22 deterministic WordRAM procedures implementing `Color-Small` (Section 6, Lemma 4.2)
into a single caller-before-callee `Module String` (`colorSmallMod`) on top of Section 8's data
structures (`VizingDet/Sec8/Bundle.lean`):

* `colorSmallMod : Module String` with `colorSmallMod_noRand : colorSmallMod.NoRand` (no `rand`
  statements anywhere in the module).
* `colorSmallCoreMods := colorSmallMod :: sec8CoreMods`,
  `colorSmallFullMods := colorSmallCoreMods ++ [rdictStubMod]`,
  `colorSmallFullProg := link colorSmallFullMods`,
  `colorSmallFullIdx := linkIndex colorSmallFullMods`.
* `colorSmallCoreMods_nodup`, `colorSmallFullMods_nodup`, and
  `colorSmallFullProg_isNonRecursive : colorSmallFullProg.IsNonRecursive` (native non-recursion:
  every procedure only calls strictly higher indices).
* `ColorSmallPlaced dp p idx` and `ColorSmallSpecs w dp p idx isPriv`: parameterized by an
  **arbitrary** `dp : RDictProcs` (supporting any `dp.colorBound`, `dp.keyBound`, `dp.memSize`,
  and `dp.kMin`) and arbitrary `isPriv : ℕ → Bool`.
* `colorSmall_placed_specs` and `colorSmall_placed_ospec`: combined theorem proving every
  `Color-Small` operation — in particular `colorSmallEntry` against the shared
  `colorSmallProgOSpec w colorSmallProgCfg` (`VizingDet/Prog/Specs.lean`), as well as
  `colorSmallCore` and `colorSmallProg` — meets its oracle specification under
  `rdictOracle w dp isPriv` whenever `15 < 2 ^ w`.
* `colorSmallFullProg_placed` and `colorSmallFullProg_specs`: non-vacuous concrete instantiation
  on the standalone linked program `colorSmallFullProg`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.DS9 Vizing.EdgeGraph Vizing.Sec8Prog
open VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Module definition (caller-before-callee order) -/

/-- All 22 deterministic WordRAM procedures of `Color-Small` (Section 6, Lemma 4.2), ordered
strictly caller-before-callee so that linking `colorSmallMod :: sec8CoreMods ++ [rdictStubMod]` is
non-recursive (`Program.IsNonRecursive`). -/
def colorSmallMod : Module String := ⟨[
  -- Tier 1: Top-level entry points (`colorSmallEntry`, `colorSmallProg`, `colorSmallCore`)
  ("colorSmallEntry", fun idx => colorSmallEntry (idx "colorSmallCore")),
  ("colorSmallProg", fun idx => colorSmallProg (idx "colorSmallCore")),
  ("colorSmallCore", fun idx => colorSmallCore (idx "u3Count") (idx "idxSetInit")
    (idx "csIterStep") (idx "csDrainUFans") (idx "idxSetClear") (idx "csZeroSmall")),
  -- Tier 2: Single iteration, collection drain, and small-buffer zeroing
  ("csIterStep", fun idx => csIterStep (idx "u3CopyActiveIds") (idx "csMostCommonType")
    (idx "csBuildGreedyPhi") (idx "activate3UFans")),
  ("csDrainUFans", fun idx => csDrainUFans (idx "u3Count") (idx "u3GetActiveId")
    (idx "u3DeleteById")),
  ("csZeroSmall", fun _ => csZeroSmall),
  -- Tier 3: Merge-blocking activation of `Φ₀`
  ("activate3UFans", fun idx => activate3UFans (idx "phi3Size") (idx "phi3GetFirst")
    (idx "activate3Step")),
  ("activate3Step", fun idx => activate3Step (idx "u3ReadRec") (idx "phi3Remove")
    (idx "u3DeleteById") (idx "subAltPathWalk") (idx "subAltPathFlip") (idx "subColSet")
    (idx "activate3DeleteDamaged") (idx "activate3RemoveZ")),
  ("activate3DeleteDamaged", fun idx => activate3DeleteDamaged (idx "u3FindUFan")
    (idx "phi3LookupVert") (idx "u3ReadRec") (idx "phi3Remove") (idx "u3DeleteById")),
  ("activate3RemoveZ", fun idx => activate3RemoveZ (idx "phi3LookupVert") (idx "u3ReadRec")
    (idx "phi3Remove")),
  -- Tier 4: Greedy maximal vertex-disjoint subset `Φ₀` and most common type
  ("csBuildGreedyPhi", fun idx => csBuildGreedyPhi (idx "u3ReadRec") (idx "csTypeMatches")
    (idx "phi3CheckDisj3") (idx "phi3Insert")),
  ("csMostCommonType", fun idx => csMostCommonType (idx "csCountTypes") (idx "csZeroTypeCounts")),
  ("csCountTypes", fun idx => csCountTypes (idx "u3ReadRec") (idx "csTypeCode")),
  ("csZeroTypeCounts", fun idx => csZeroTypeCounts (idx "u3ReadRec") (idx "csTypeCode")),
  ("csTypeMatches", fun _ => csTypeMatches),
  ("csTypeCode", fun _ => csTypeCode),
  -- Tier 5: `phi3DS` operations
  ("phi3Size", fun idx => phi3Size (idx "idxSetSize")),
  ("phi3GetFirst", fun idx => phi3GetFirst (idx "idxSetGet")),
  ("phi3Insert", fun idx => phi3Insert (idx "idxSetInsert")),
  ("phi3Remove", fun idx => phi3Remove (idx "idxSetDelete")),
  ("phi3LookupVert", fun _ => phi3LookupVert),
  ("phi3CheckDisj3", fun _ => phi3CheckDisj3)
]⟩

/-- Every procedure in `colorSmallMod` is deterministic (contains no `rand` statement). -/
theorem colorSmallMod_noRand : colorSmallMod.NoRand := by
  unfold colorSmallMod
  wram_no_rand

/-! ### Linked standalone module lists and distinctness -/

/-- `colorSmallMod` together with all deterministic Section 8 core modules (without a dictionary
implementation, ready for linking with any dictionary module). -/
def colorSmallCoreMods : List (Module String) :=
  colorSmallMod :: sec8CoreMods

/-- Standalone full module list: `colorSmallCoreMods` linked with the oracle module `rdictStubMod`. -/
def colorSmallFullMods : List (Module String) :=
  colorSmallCoreMods ++ [rdictStubMod]

/-- Standalone linked program for `Color-Small` + Section 8 + the oracle dictionary module `rdictStubMod`. -/
def colorSmallFullProg : Program := link colorSmallFullMods

/-- Index table of `colorSmallFullProg`. -/
def colorSmallFullIdx : String → ℕ := linkIndex colorSmallFullMods

theorem colorSmallCoreMods_nodup : (linkNames colorSmallCoreMods).Nodup :=
  nodup_of_check (by decide)

theorem colorSmallFullMods_nodup : (linkNames colorSmallFullMods).Nodup :=
  nodup_of_check (by decide)

/-! ### Native non-recursion (`Program.IsNonRecursive`) -/

private def stmtCallsAboveCS (bound : ℕ) : Stmt → Bool
  | .nop | .assign _ _ | .store _ _ | .rand _ | .ret _ => true
  | .call _ f _ => decide (bound < f)
  | .seq s₁ s₂ => stmtCallsAboveCS bound s₁ && stmtCallsAboveCS bound s₂
  | .cond _ s₁ s₂ => stmtCallsAboveCS bound s₁ && stmtCallsAboveCS bound s₂
  | .loop _ s => stmtCallsAboveCS bound s

private theorem stmtCallsAboveCS_sound {bound : ℕ} {s : Stmt}
    (h : stmtCallsAboveCS bound s = true) :
    ∀ j, s.Calls j → bound < j := by
  induction s with
  | nop | assign _ _ | store _ _ | rand _ | ret _ =>
    intro j hj; cases hj
  | call _ f _ =>
    intro j hj
    simp only [Stmt.Calls] at hj; subst hj
    simpa [stmtCallsAboveCS] using h
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [stmtCallsAboveCS, Bool.and_eq_true] at h
    intro j hj; rcases hj with hj | hj
    · exact ih₁ h.1 j hj
    · exact ih₂ h.2 j hj
  | cond _ s₁ s₂ ih₁ ih₂ =>
    simp only [stmtCallsAboveCS, Bool.and_eq_true] at h
    intro j hj; rcases hj with hj | hj
    · exact ih₁ h.1 j hj
    · exact ih₂ h.2 j hj
  | loop _ s ih =>
    intro j hj; exact ih h j hj

private def checkProcsAboveCS (idx : String → ℕ) : ℕ → List (String × Body String) → Bool
  | _, [] => true
  | off, (_, b) :: rest => stmtCallsAboveCS off (b idx) && checkProcsAboveCS idx (off + 1) rest

private theorem checkProcsAboveCS_sound {idx : String → ℕ} :
    ∀ {off : ℕ} {ps : List (String × Body String)},
      checkProcsAboveCS idx off ps = true →
      ∀ (k : ℕ) (hk : k < ps.length) (j : ℕ),
        (ps[k].2 idx).Calls j → off + k < j
  | _, [], _, k, hk, _, _ => absurd hk (Nat.not_lt_zero k)
  | off, (_, _) :: _, h, 0, _, j, hj => by
    simp only [checkProcsAboveCS, Bool.and_eq_true] at h
    simpa using stmtCallsAboveCS_sound h.1 j hj
  | off, (_, _) :: rest, h, k + 1, hk, j, hj => by
    simp only [checkProcsAboveCS, Bool.and_eq_true] at h
    have ih := checkProcsAboveCS_sound h.2 k (by simpa using hk) j (by simpa using hj)
    omega

private theorem checkProcsAboveCS_append {idx : String → ℕ} {off : ℕ}
    {ps₁ ps₂ : List (String × Body String)}
    (h₁ : checkProcsAboveCS idx off ps₁ = true)
    (h₂ : checkProcsAboveCS idx (off + ps₁.length) ps₂ = true) :
    checkProcsAboveCS idx off (ps₁ ++ ps₂) = true := by
  induction ps₁ generalizing off with
  | nil => simpa using h₂
  | cons hd tl ih =>
    simp only [List.cons_append, checkProcsAboveCS, Bool.and_eq_true] at h₁ ⊢
    exact ⟨h₁.1, ih h₁.2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using h₂)⟩

private theorem checkProcsAboveCS_csMod :
    checkProcsAboveCS colorSmallFullIdx 0 colorSmallMod.procs = true := by
  decide

private theorem checkProcsAboveCS_sec8Mod :
    checkProcsAboveCS colorSmallFullIdx 22 sec8Mod.procs = true := by
  decide

private theorem checkProcsAboveCS_rest :
    checkProcsAboveCS colorSmallFullIdx 60 (linkProcs [dllMod, idxSetMod, rdictStubMod]) = true := by
  have h1 : checkProcsAboveCS colorSmallFullIdx 60 dllMod.procs = true := by decide
  have h2 : checkProcsAboveCS colorSmallFullIdx 64 idxSetMod.procs = true := by decide
  have h3 : checkProcsAboveCS colorSmallFullIdx 75 rdictStubMod.procs = true := by decide
  simp only [linkProcs_cons, linkProcs_nil, List.append_nil]
  exact checkProcsAboveCS_append h1 (checkProcsAboveCS_append h2 h3)

/-- `colorSmallFullProg = link colorSmallFullMods` is non-recursive
(`Program.IsNonRecursive`): every procedure at index `i` only calls strictly higher indices `j > i`. -/
theorem colorSmallFullProg_isNonRecursive : colorSmallFullProg.IsNonRecursive := by
  have hall : checkProcsAboveCS colorSmallFullIdx 0 (linkProcs colorSmallFullMods) = true := by
    have hcons : linkProcs colorSmallFullMods = colorSmallMod.procs ++
        (sec8Mod.procs ++ linkProcs [dllMod, idxSetMod, rdictStubMod]) := by
      simp [colorSmallFullMods, colorSmallCoreMods, sec8CoreMods, linkProcs_cons]
    rw [hcons]
    refine checkProcsAboveCS_append checkProcsAboveCS_csMod ?_
    rw [Nat.zero_add, show colorSmallMod.procs.length = 22 from rfl]
    refine checkProcsAboveCS_append checkProcsAboveCS_sec8Mod ?_
    rw [show 22 + sec8Mod.procs.length = 60 from rfl]
    exact checkProcsAboveCS_rest
  intro i s hs j hj
  have hi : i < (linkProcs colorSmallFullMods).length := by
    by_contra hge
    have : colorSmallFullProg.procs[i]? = none :=
      List.getElem?_eq_none (by simp [colorSmallFullProg]; omega)
    rw [this] at hs; cases hs
  have hs_eq : ((linkProcs colorSmallFullMods)[i].2 colorSmallFullIdx) = s := by
    have : colorSmallFullProg.procs[i]? = some ((linkProcs colorSmallFullMods)[i].2 colorSmallFullIdx) := by
      simp [colorSmallFullProg, link, colorSmallFullIdx, hi]
    rw [this] at hs
    exact Option.some.inj hs
  rw [← hs_eq] at hj
  simpa using checkProcsAboveCS_sound hall i hi j hj

/-! ### Non-oracle call-graph closure for `MeetsPriv` callees -/

/-- The 14 procedures of `colorSmallMod` that never call the dictionary. -/
def colorSmallNoDictNames : List String :=
  ["csZeroSmall", "activate3RemoveZ", "csBuildGreedyPhi", "csMostCommonType",
   "csCountTypes", "csZeroTypeCounts", "csTypeMatches", "csTypeCode",
   "phi3Size", "phi3GetFirst", "phi3Insert", "phi3Remove",
   "phi3LookupVert", "phi3CheckDisj3"]

private theorem colorSmallNoDictNames_subset_mod :
    ∀ nm ∈ colorSmallNoDictNames, nm ∈ linkNames [colorSmallMod] := by
  decide

/-! ### Placement bundle (`ColorSmallPlaced`) for arbitrary `dp : RDictProcs` -/

/-- Placement contract for linking `colorSmallMod` together with `Sec8Placed` into any host
program `p` with index table `idx` and arbitrary dictionary parameters `dp : RDictProcs`
(allowing any `dp.colorBound`, `dp.keyBound`, `dp.memSize`, and `dp.kMin`). -/
structure ColorSmallPlaced (dp : RDictProcs) (p : Program) (idx : String → ℕ) : Prop where
  cs : colorSmallMod.Placed p idx
  sec8 : Sec8Placed dp p idx
  notHash : ∀ name ∈ linkNames [colorSmallMod], dp.isHash (idx name) = false

private theorem ColorSmallPlaced.cs_both {dp : RDictProcs} {p : Program} {idx : String → ℕ}
    (hP : ColorSmallPlaced dp p idx) (name : String) (b : Body String)
    (hmem : (name, b) ∈ colorSmallMod.procs) :
    dp.isHash (idx name) = false ∧ p.procs[idx name]? = some (b idx) := by
  refine ⟨hP.notHash name ?_, hP.cs.get hmem⟩
  rw [linkNames, linkProcs_cons, linkProcs_nil, List.append_nil]
  exact List.mem_map.mpr ⟨(name, b), hmem, rfl⟩

private theorem ColorSmallPlaced.noDict_closed {dp : RDictProcs} {p : Program} {idx : String → ℕ}
    (hP : ColorSmallPlaced dp p idx) {nm : String} {body : Stmt} {h : ℕ}
    (hnm : nm ∈ colorSmallNoDictNames) (hbody : p.procs[idx nm]? = some body)
    (hdir : body.DirectCalls h) :
    (∃ nm' ∈ colorSmallNoDictNames, h = idx nm') ∨ (∃ nm' ∈ sec8NoDictNames, h = idx nm') := by
  have hproc_eq : ∀ {b : Body String}, (nm, b) ∈ colorSmallMod.procs → (b idx).DirectCalls h :=
    fun hmemM => by have hget := hP.cs.get hmemM; rw [hget, Option.some.injEq] at hbody; rwa [hbody]
  simp only [colorSmallNoDictNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := hproc_eq (by simp [colorSmallMod]; rfl)
    simp [csZeroSmall, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [colorSmallMod]; rfl)
    simp only [activate3RemoveZ, Stmt.DirectCalls, or_false, false_or] at hd
    rcases hd with rfl | rfl | rfl
    · exact Or.inl ⟨"phi3LookupVert", by decide, rfl⟩
    · exact Or.inr ⟨"u3ReadRec", by decide, rfl⟩
    · exact Or.inl ⟨"phi3Remove", by decide, rfl⟩
  · have hd := hproc_eq (by simp [colorSmallMod]; rfl)
    simp only [csBuildGreedyPhi, forRange, forUp, Stmt.DirectCalls, or_false, false_or] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨"u3ReadRec", by decide, rfl⟩
    · exact Or.inl ⟨"csTypeMatches", by decide, rfl⟩
    · exact Or.inl ⟨"phi3CheckDisj3", by decide, rfl⟩
    · exact Or.inl ⟨"phi3Insert", by decide, rfl⟩
  · have hd := hproc_eq (by simp [colorSmallMod]; rfl)
    simp only [csMostCommonType, Stmt.DirectCalls, or_false] at hd
    rcases hd with rfl | rfl
    · exact Or.inl ⟨"csCountTypes", by decide, rfl⟩
    · exact Or.inl ⟨"csZeroTypeCounts", by decide, rfl⟩
  · have hd := hproc_eq (by simp [colorSmallMod]; rfl)
    simp only [csCountTypes, forRange, forUp, Stmt.DirectCalls, or_false, false_or] at hd
    rcases hd with rfl | rfl
    · exact Or.inr ⟨"u3ReadRec", by decide, rfl⟩
    · exact Or.inl ⟨"csTypeCode", by decide, rfl⟩
  · have hd := hproc_eq (by simp [colorSmallMod]; rfl)
    simp only [csZeroTypeCounts, forRange, forUp, Stmt.DirectCalls, or_false, false_or] at hd
    rcases hd with rfl | rfl
    · exact Or.inr ⟨"u3ReadRec", by decide, rfl⟩
    · exact Or.inl ⟨"csTypeCode", by decide, rfl⟩
  · have hd := hproc_eq (by simp [colorSmallMod]; rfl)
    simp [csTypeMatches, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [colorSmallMod]; rfl)
    simp [csTypeCode, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [colorSmallMod]; rfl)
    simp only [phi3Size, Stmt.DirectCalls, or_false] at hd
    subst hd; exact Or.inr ⟨"idxSetSize", by decide, rfl⟩
  · have hd := hproc_eq (by simp [colorSmallMod]; rfl)
    simp only [phi3GetFirst, Stmt.DirectCalls, or_false] at hd
    subst hd; exact Or.inr ⟨"idxSetGet", by decide, rfl⟩
  · have hd := hproc_eq (by simp [colorSmallMod]; rfl)
    simp only [phi3Insert, Stmt.DirectCalls, or_false] at hd
    subst hd; exact Or.inr ⟨"idxSetInsert", by decide, rfl⟩
  · have hd := hproc_eq (by simp [colorSmallMod]; rfl)
    simp only [phi3Remove, Stmt.DirectCalls, or_false] at hd
    subst hd; exact Or.inr ⟨"idxSetDelete", by decide, rfl⟩
  · have hd := hproc_eq (by simp [colorSmallMod]; rfl)
    simp [phi3LookupVert, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [colorSmallMod]; rfl)
    simp [phi3CheckDisj3, Stmt.DirectCalls] at hd

private theorem ColorSmallPlaced.noOracle_of_noDict {w : ℕ} {dp : RDictProcs} {p : Program}
    {idx : String → ℕ} (hP : ColorSmallPlaced dp p idx) (isPriv : ℕ → Bool)
    (hSec8NoO : ∀ nm ∈ sec8NoDictNames, p.NoOracle (rdictOracle w dp isPriv) (idx nm))
    {nm : String} (hnm : nm ∈ colorSmallNoDictNames) :
    p.NoOracle (rdictOracle w dp isPriv) (idx nm) := by
  let O := rdictOracle w dp isPriv
  let S : ℕ → Prop := fun f => (∃ nm' ∈ colorSmallNoDictNames, f = idx nm') ∨ p.NoOracle O f
  have hS_none : ∀ f, S f → O.call f = none := by
    rintro f (⟨nm', hnm', rfl⟩ | hno)
    · exact rdictOracle_call_of_not_isHash
        (hP.notHash nm' (colorSmallNoDictNames_subset_mod nm' hnm'))
    · exact hno f Program.Reaches.refl
  have hS_closed : ∀ g body h, S g → p.procs[g]? = some body → body.DirectCalls h → S h := by
    rintro g body h (⟨nm', hnm', rfl⟩ | hno) hbody hdir
    · rcases hP.noDict_closed hnm' hbody hdir with hcs | hsec8
      · exact Or.inl hcs
      · rcases hsec8 with ⟨nm'', hnm'', rfl⟩
        exact Or.inr (hSec8NoO nm'' hnm'')
    · refine Or.inr (fun k hk => hno k ?_)
      exact Program.Reaches.trans (Program.Reaches.step Program.Reaches.refl hbody hdir) hk
  exact noOracle_of_closed S hS_none hS_closed (Or.inl ⟨nm, hnm, rfl⟩)

/-! ### Combined specification bundle (`ColorSmallSpecs`) and theorem (`colorSmall_placed_specs`) -/

/-- Complete specification bundle for `Color-Small` (Section 6, Lemma 4.2) under
`rdictOracle w dp isPriv`, parameterized by an arbitrary `dp : RDictProcs` and `isPriv`. -/
structure ColorSmallSpecs (w : ℕ) (dp : RDictProcs) (p : Program) (idx : String → ℕ)
    (isPriv : ℕ → Bool) : Prop where
  noOracle : ∀ nm ∈ colorSmallNoDictNames, p.NoOracle (rdictOracle w dp isPriv) (idx nm)
  csMostCommonType : MeetsPriv w p (idx "csMostCommonType")
    ((csMostCommonTypeSpec w).withCost fun x _ => 490 * x.2.2.2.2.2.1.length + 140)
  csBuildGreedyPhi : MeetsPriv w p (idx "csBuildGreedyPhi")
    ((csBuildGreedyPhiSpec w).withCost fun x _ => 440 * x.2.2.2.2.2.1.length + 50)
  activate3UFans : OMeets (rdictOracle w dp isPriv) w p (idx "activate3UFans")
    ((activate3UFansSpec w).withCost fun x _ =>
      let (_, _, G, st₀, _, α, β, _, _, _) := x
      500 * (2 * (G.colorCount st₀.coloring α + G.colorCount st₀.coloring β) +
        15 * st₀.primed.card) + 120)
  csIterStep : OMeets (rdictOracle w dp isPriv) w p (idx "csIterStep")
    ((csIterStepSpec w).withCost fun x _ => 5500 * x.1.m)
  csDrainUFans : OMeets (rdictOracle w dp isPriv) w p (idx "csDrainUFans")
    ((csDrainUFansSpec w).withCost fun x _ => 520 * x.2.2.1.card + 80)
  colorSmallCore : OMeets (rdictOracle w dp isPriv) w p (idx "colorSmallCore")
    ((colorSmallCoreSpec w).withCost fun x _ => colorSmallCoreCost * (x.1.m * x.1.μ ^ 2 + 1))
  colorSmallProg : OMeets (rdictOracle w dp isPriv) w p (idx "colorSmallProg")
    ((colorSmallProgSpec w).withCost fun x _ => colorSmallProgCost * (x.1.m * x.1.μ ^ 2 + 1))
  colorSmallEntry : OMeets (rdictOracle w dp isPriv) w p (idx "colorSmallEntry")
    (colorSmallProgOSpec w colorSmallProgCfg)

/-- **Combined `Color-Small` specification theorem**: in any host program `p` satisfying
`ColorSmallPlaced dp p idx`, every `Color-Small` procedure — in particular `colorSmallEntry`
meeting `colorSmallProgOSpec w colorSmallProgCfg`, as well as `colorSmallCore` and
`colorSmallProg` — meets its oracle specification under `rdictOracle w dp isPriv`, for arbitrary
`dp : RDictProcs` (any `dp.colorBound`, `dp.keyBound`, `dp.memSize`, `dp.kMin`) and arbitrary
`isPriv : ℕ → Bool`, whenever `15 < 2 ^ w`. -/
theorem colorSmall_placed_specs {w : ℕ} (hw : 15 < 2 ^ w) {dp : RDictProcs} {p : Program}
    {idx : String → ℕ} (hP : ColorSmallPlaced dp p idx) (isPriv : ℕ → Bool) :
    ColorSmallSpecs w dp p idx isPriv := by
  have hS := sec8_placed_specs hw hP.sec8 isPriv
  have hnoO_cs : ∀ nm ∈ colorSmallNoDictNames, p.NoOracle (rdictOracle w dp isPriv) (idx nm) :=
    fun nm hnm => hP.noOracle_of_noDict isPriv hS.noOracle hnm
  -- `idxSet` `MeetsPriv` operations from `hP.sec8.idxSet`
  have hIdxInit : MeetsPriv w p (idx "idxSetInit")
      (idxSetInitSpec.withCost fun _ _ => 12) :=
    idxSetInit_meetsPriv
      (hP.sec8.idxSet.get (show ("idxSetInit", fun _ => idxSetInit) ∈ idxSetMod.procs by simp [idxSetMod]))
  have hIdxSize : MeetsPriv w p (idx "idxSetSize")
      (idxSetSizeSpec.withCost fun _ _ => 10) :=
    idxSetSize_meetsPriv
      (hP.sec8.idxSet.get (show ("idxSetSize", fun _ => idxSetSize) ∈ idxSetMod.procs by simp [idxSetMod]))
  have hIdxGet : MeetsPriv w p (idx "idxSetGet")
      (idxSetGetSpec.withCost fun _ _ => 14) :=
    idxSetGet_meetsPriv
      (hP.sec8.idxSet.get (show ("idxSetGet", fun _ => idxSetGet) ∈ idxSetMod.procs by simp [idxSetMod]))
  have hIdxIns : MeetsPriv w p (idx "idxSetInsert")
      (idxSetInsertSpec.withCost fun _ _ => 55) :=
    idxSetInsert_meetsPriv
      (hP.sec8.idxSet.get (show ("idxSetInsert", fun _ => idxSetInsert) ∈ idxSetMod.procs by simp [idxSetMod]))
  have hIdxDel : MeetsPriv w p (idx "idxSetDelete")
      (idxSetDeleteSpec.withCost fun _ _ => 100) :=
    idxSetDelete_meetsPriv
      (hP.sec8.idxSet.get (show ("idxSetDelete", fun _ => idxSetDelete) ∈ idxSetMod.procs by simp [idxSetMod]))
  have hIdxClear : MeetsPriv w p (idx "idxSetClear")
      (idxSetClearSpec.withCost fun x _ => 55 * x.2.card + 45) :=
    idxSetClear_meetsPriv
      (hP.sec8.idxSet.get (show ("idxSetClear", fun _ => idxSetClear) ∈ idxSetMod.procs by simp [idxSetMod]))
  -- Tier 5: `phi3DS` operations (`MeetsPriv`)
  have hPhiSize := phi3Size_meetsPriv
    (hP.cs.get (show ("phi3Size", fun idx => phi3Size (idx "idxSetSize")) ∈ colorSmallMod.procs by
      simp [colorSmallMod])) hIdxSize
  have hPhiFirst := phi3GetFirst_meetsPriv
    (hP.cs.get (show ("phi3GetFirst", fun idx => phi3GetFirst (idx "idxSetGet")) ∈ colorSmallMod.procs by
      simp [colorSmallMod])) hIdxGet
  have hPhiIns := phi3Insert_meetsPriv
    (hP.cs.get (show ("phi3Insert", fun idx => phi3Insert (idx "idxSetInsert")) ∈ colorSmallMod.procs by
      simp [colorSmallMod])) hIdxIns
  have hPhiRem := phi3Remove_meetsPriv
    (hP.cs.get (show ("phi3Remove", fun idx => phi3Remove (idx "idxSetDelete")) ∈ colorSmallMod.procs by
      simp [colorSmallMod])) hIdxDel
  have hPhiLookup := phi3LookupVert_meetsPriv (w := w)
    (hP.cs.get (show ("phi3LookupVert", fun _ => phi3LookupVert) ∈ colorSmallMod.procs by
      simp [colorSmallMod]))
  have hPhiDisj := phi3CheckDisj3_meetsPriv (w := w)
    (hP.cs.get (show ("phi3CheckDisj3", fun _ => phi3CheckDisj3) ∈ colorSmallMod.procs by
      simp [colorSmallMod]))
  -- Tier 4: Most common type and greedy `Φ₀` (`MeetsPriv`)
  have hTypeCode := csTypeCode_meetsPriv (w := w) (by omega)
    (hP.cs.get (show ("csTypeCode", fun _ => csTypeCode) ∈ colorSmallMod.procs by
      simp [colorSmallMod]))
  have hTypeMatch := csTypeMatches_meetsPriv (w := w) (by omega)
    (hP.cs.get (show ("csTypeMatches", fun _ => csTypeMatches) ∈ colorSmallMod.procs by
      simp [colorSmallMod]))
  have hCountTypes := csCountTypes_meetsPriv (by omega)
    (hP.cs.get (show ("csCountTypes", fun idx => csCountTypes (idx "u3ReadRec") (idx "csTypeCode")) ∈
      colorSmallMod.procs by simp [colorSmallMod])) hS.u3ReadRec hTypeCode
  have hZeroCounts := csZeroTypeCounts_meetsPriv (by omega)
    (hP.cs.get (show ("csZeroTypeCounts", fun idx => csZeroTypeCounts (idx "u3ReadRec") (idx "csTypeCode")) ∈
      colorSmallMod.procs by simp [colorSmallMod])) hS.u3ReadRec hTypeCode
  have hMostCommon := csMostCommonType_meetsPriv
    (hP.cs.get (show ("csMostCommonType", fun idx => csMostCommonType (idx "csCountTypes") (idx "csZeroTypeCounts")) ∈
      colorSmallMod.procs by simp [colorSmallMod])) hCountTypes hZeroCounts
  have hBuildPhi := csBuildGreedyPhi_meetsPriv
    (hP.cs.get (show ("csBuildGreedyPhi", fun idx => csBuildGreedyPhi (idx "u3ReadRec")
      (idx "csTypeMatches") (idx "phi3CheckDisj3") (idx "phi3Insert")) ∈ colorSmallMod.procs by
      simp [colorSmallMod])) hS.u3ReadRec hTypeMatch hPhiDisj hPhiIns
  -- Tier 3: Merge-blocking activation of `Φ₀`
  have hRemZ := activate3RemoveZ_meetsPriv
    (hP.cs.get (show ("activate3RemoveZ", fun idx => activate3RemoveZ (idx "phi3LookupVert")
      (idx "u3ReadRec") (idx "phi3Remove")) ∈ colorSmallMod.procs by simp [colorSmallMod]))
    hPhiLookup hS.u3ReadRec hPhiRem
  have hDelDmgP := hP.cs_both "activate3DeleteDamaged" _ (by simp [colorSmallMod]; rfl)
  have hDelDmg := activate3DeleteDamaged_omeets (w := w) (dp := dp) hDelDmgP.1 hDelDmgP.2 isPriv
    hS.u3FindUFan
    (hPhiLookup.toOracle (hnoO_cs "phi3LookupVert" (by decide)))
    (hS.u3ReadRec.toOracle (hS.noOracle "u3ReadRec" (by decide)))
    (hPhiRem.toOracle (hnoO_cs "phi3Remove" (by decide)))
    hS.u3DeleteById
  have hActStepP := hP.cs_both "activate3Step" _ (by simp [colorSmallMod]; rfl)
  have hActStep := activate3Step_omeets (w := w) (dp := dp) hActStepP.1 hActStepP.2 isPriv
    (hS.u3ReadRec.toOracle (hS.noOracle "u3ReadRec" (by decide)))
    (hPhiRem.toOracle (hnoO_cs "phi3Remove" (by decide)))
    hS.u3DeleteById hS.subAltPathWalk hS.subAltPathFlip hS.subColSet hDelDmg
    (hRemZ.toOracle (hnoO_cs "activate3RemoveZ" (by decide)))
  have hActUFansP := hP.cs_both "activate3UFans" _ (by simp [colorSmallMod]; rfl)
  have hActUFans := activate3UFans_omeets (w := w) (dp := dp) hActUFansP.1 hActUFansP.2 isPriv
    (hPhiSize.toOracle (hnoO_cs "phi3Size" (by decide)))
    (hPhiFirst.toOracle (hnoO_cs "phi3GetFirst" (by decide)))
    hActStep
  -- Tier 2: `csZeroSmall`, `csDrainUFans`, `csIterStep`
  have hZeroSmall := csZeroSmall_meetsPriv (w := w) (by omega)
    (hP.cs.get (show ("csZeroSmall", fun _ => csZeroSmall) ∈ colorSmallMod.procs by
      simp [colorSmallMod]))
  have hDrainP := hP.cs_both "csDrainUFans" _ (by simp [colorSmallMod]; rfl)
  have hDrain := csDrainUFans_omeets (w := w) (dp := dp) hDrainP.1 hDrainP.2 isPriv
    (hS.u3Count.toOracle (hS.noOracle "u3Count" (by decide)))
    (hS.u3GetActiveId.toOracle (hS.noOracle "u3GetActiveId" (by decide)))
    hS.u3DeleteById
  have hIterP := hP.cs_both "csIterStep" _ (by simp [colorSmallMod]; rfl)
  have hIter := csIterStep_omeets (w := w) (dp := dp) hIterP.1 hIterP.2 isPriv
    (hS.u3CopyActiveIds.toOracle (hS.noOracle "u3CopyActiveIds" (by decide)))
    (hMostCommon.toOracle (hnoO_cs "csMostCommonType" (by decide)))
    (hBuildPhi.toOracle (hnoO_cs "csBuildGreedyPhi" (by decide)))
    hActUFans
  -- Tier 1: `colorSmallCore`, `colorSmallProg`, and `colorSmallEntry`
  have hCoreP := hP.cs_both "colorSmallCore" _ (by simp [colorSmallMod]; rfl)
  have hCore := colorSmallCore_omeets (w := w) (dp := dp) hCoreP.1 hCoreP.2 isPriv
    (hS.u3Count.toOracle (hS.noOracle "u3Count" (by decide)))
    (hIdxInit.toOracle (hS.noOracle "idxSetInit" (by decide)))
    hIter hDrain
    (hIdxClear.toOracle (hS.noOracle "idxSetClear" (by decide)))
    (hZeroSmall.toOracle (hnoO_cs "csZeroSmall" (by decide)))
  have hProgP := hP.cs_both "colorSmallProg" _ (by simp [colorSmallMod]; rfl)
  have hProg := colorSmallProg_omeets (w := w) (dp := dp) hProgP.1 hProgP.2 isPriv hCore
  have hEntryP := hP.cs_both "colorSmallEntry" _ (by simp [colorSmallMod]; rfl)
  have hEntry := colorSmallEntry_omeets (w := w) (dp := dp) hEntryP.1 hEntryP.2 isPriv hCore
  exact {
    noOracle := hnoO_cs
    csMostCommonType := hMostCommon
    csBuildGreedyPhi := hBuildPhi
    activate3UFans := hActUFans
    csIterStep := hIter
    csDrainUFans := hDrain
    colorSmallCore := hCore
    colorSmallProg := hProg
    colorSmallEntry := hEntry
  }

/-- Direct theorem: in any host program `p` satisfying `ColorSmallPlaced dp p idx`, the entry
procedure `"colorSmallEntry"` meets the shared `colorSmallProgOSpec w colorSmallProgCfg` under
`rdictOracle w dp isPriv`, for arbitrary `dp : RDictProcs` and `isPriv : ℕ → Bool`, whenever
`15 < 2 ^ w`. -/
theorem colorSmall_placed_ospec {w : ℕ} (hw : 15 < 2 ^ w) {dp : RDictProcs} {p : Program}
    {idx : String → ℕ} (hP : ColorSmallPlaced dp p idx) (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p (idx "colorSmallEntry")
      (colorSmallProgOSpec w colorSmallProgCfg) :=
  (colorSmall_placed_specs hw hP isPriv).colorSmallEntry

/-! ### Non-vacuous standalone instantiation -/

/-- Build `RDictProcs` for `colorSmallFullIdx` with arbitrary `memSize`, `kMin`, `colorBound`,
and `keyBound`. -/
def colorSmallRDictProcs (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) : RDictProcs where
  fInit := colorSmallFullIdx "rdictInit"
  fLookup := colorSmallFullIdx "rdictLookup"
  fInsert := colorSmallFullIdx "rdictInsert"
  fDelete := colorSmallFullIdx "rdictDelete"
  fClear := colorSmallFullIdx "rdictClear"
  memSize := memSize
  kMin := kMin
  colorBound := colorBound
  keyBound := keyBound

/-- Non-vacuous concrete placement: `colorSmallFullProg` satisfies `ColorSmallPlaced` for
`colorSmallRDictProcs` with arbitrary `memSize`, `kMin`, `colorBound`, and `keyBound`. -/
theorem colorSmallFullProg_placed (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    ColorSmallPlaced (colorSmallRDictProcs memSize kMin colorBound keyBound)
      colorSmallFullProg colorSmallFullIdx := by
  have h75 : colorSmallFullIdx "rdictInit" = 75 ∧ colorSmallFullIdx "rdictLookup" = 76 ∧
      colorSmallFullIdx "rdictInsert" = 77 ∧ colorSmallFullIdx "rdictDelete" = 78 ∧
      colorSmallFullIdx "rdictClear" = 79 := by decide
  have hlt : ∀ name ∈ linkNames colorSmallCoreMods, colorSmallFullIdx name < 75 := by
    intro name hcore
    have hlen : (linkNames colorSmallCoreMods).length = 75 := by decide
    have hidx : colorSmallFullIdx name = (linkNames colorSmallCoreMods).idxOf name := by
      unfold colorSmallFullIdx linkIndex
      rw [colorSmallFullMods, show linkNames (colorSmallCoreMods ++ [rdictStubMod]) =
          linkNames colorSmallCoreMods ++ linkNames [rdictStubMod] by
        simp [linkNames, linkProcs_append], List.idxOf_append_of_mem hcore]
    rw [hidx, ← hlen]
    exact List.idxOf_lt_length_of_mem hcore
  have hnotHash_core : ∀ name ∈ linkNames colorSmallCoreMods,
      (colorSmallRDictProcs memSize kMin colorBound keyBound).isHash (colorSmallFullIdx name) = false := by
    intro name hcore
    have hname := hlt name hcore
    rw [RDictProcs.isHash_eq_false_iff]
    dsimp only [colorSmallRDictProcs]; omega
  refine ⟨?_, ?_, ?_⟩
  · exact link_placed colorSmallFullMods_nodup (by
      simp only [colorSmallFullMods, colorSmallCoreMods, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]; left; left; trivial)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact link_placed colorSmallFullMods_nodup (by
        simp only [colorSmallFullMods, colorSmallCoreMods, sec8CoreMods, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false]; left; right; left; trivial)
    · exact link_placed colorSmallFullMods_nodup (by
        simp only [colorSmallFullMods, colorSmallCoreMods, sec8CoreMods, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false]; left; right; right; left; trivial)
    · exact link_placed colorSmallFullMods_nodup (by
        simp only [colorSmallFullMods, colorSmallCoreMods, sec8CoreMods, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false]; left; right; right; right; trivial)
    · simp only [colorSmallRDictProcs]
    · simp only [colorSmallRDictProcs]
    · simp only [colorSmallRDictProcs]
    · dsimp only [RDictProcs.Distinct, colorSmallRDictProcs]; omega
    · intro name hsec8
      exact hnotHash_core name (by
        rw [colorSmallCoreMods, linkNames, linkProcs_cons, List.map_append, List.mem_append]
        exact Or.inr hsec8)
  · intro name hcs
    exact hnotHash_core name (by
      rw [colorSmallCoreMods, linkNames, linkProcs_cons, List.map_append, List.mem_append]
      rw [linkNames, linkProcs_cons, linkProcs_nil, List.append_nil] at hcs
      exact Or.inl hcs)

/-- Non-vacuous concrete instantiation: the standalone linked program `colorSmallFullProg`
satisfies `ColorSmallSpecs` for every word size `w` with `15 < 2 ^ w`, every `isPriv : ℕ → Bool`,
and arbitrary dictionary parameters `memSize`, `kMin`, `colorBound`, and `keyBound`. -/
theorem colorSmallFullProg_specs {w : ℕ} (hw : 15 < 2 ^ w) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    ColorSmallSpecs w (colorSmallRDictProcs memSize kMin colorBound keyBound)
      colorSmallFullProg colorSmallFullIdx isPriv :=
  colorSmall_placed_specs hw (colorSmallFullProg_placed memSize kMin colorBound keyBound) isPriv

end VizingDet.Prog
