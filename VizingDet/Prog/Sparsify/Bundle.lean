module

public import VizingDet.Prog.Sparsify.Main
public import VizingDet.Sec8.Bundle

/-!
# Bundled `Sparsify-Types` module (`sparsifyMod`), placement, and combined theorem (Item 4)

Bundles all 34 deterministic Word-RAM procedures implementing `Sparsify-Types` (Section 5,
Algorithm 4, Lemma 4.1) into a single caller-before-callee `Module String` (`sparsifyMod`) on top
of Section 8's data structures (`VizingDet/Sec8/Bundle.lean`):

* `sparsifyMod : Module String` with `sparsifyMod_noRand : sparsifyMod.NoRand` (no `rand`
  statements anywhere in the module).
* `sparsifyCoreMods := sparsifyMod :: sec8CoreMods`,
  `sparsifyFullMods := sparsifyCoreMods ++ [rdictStubMod]`,
  `sparsifyFullProg := link sparsifyFullMods`,
  `sparsifyFullIdx := linkIndex sparsifyFullMods`.
* `sparsifyCoreMods_nodup`, `sparsifyFullMods_nodup`, and
  `sparsifyFullProg_isNonRecursive : sparsifyFullProg.IsNonRecursive` (native non-recursion:
  every procedure only calls strictly higher indices).
* `SparsifyPlaced dp p idx` and `SparsifySpecs w dp p idx isPriv`: parameterized by an
  **arbitrary** `dp : RDictProcs` (supporting any `dp.colorBound`, `dp.keyBound`, `dp.memSize`,
  and `dp.kMin`) and arbitrary `isPriv : ℕ → Bool`.
* `sparsify_placed_specs` and `sparsify_placed_ospec`: combined theorem proving every
  `Sparsify-Types` procedure — in particular `"sparsifyTypes"` (`sparsifyTypesProg`) against the
  shared `sparsifyProgOSpec w sparsifyProgCfg` (`VizingDet/Prog/Specs.lean`) — meets its oracle
  specification under `rdictOracle w dp isPriv` whenever `15 < 2 ^ w`.
* `sparsifyFullProg_placed` and `sparsifyFullProg_specs`: non-vacuous concrete instantiation on
  the standalone linked program `sparsifyFullProg`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.DS9 Vizing.EdgeGraph
open VizingDet VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Module definition (caller-before-callee order) -/

/-- All 34 deterministic Word-RAM procedures of `Sparsify-Types` (Section 5, Algorithm 4,
Lemma 4.1), ordered strictly caller-before-callee so that linking
`sparsifyMod :: sec8CoreMods ++ [rdictStubMod]` is non-recursive
(`Program.IsNonRecursive`). -/
def sparsifyMod : Module String := ⟨[
  -- Tier 1: Top-level Algorithm 4 entry point and social-count wrapper
  ("sparsifyTypes", fun idx => sparsifyTypesProg (idx "u3Count") (idx "spRelabel")
    (idx "spCountSocial") (idx "spIter") (idx "spFilterSocial")),
  ("spCountSocial", fun idx => spCountSocial (idx "u3CopyActiveIds")
    (idx "spCountSocialOfIds") (idx "ds9ArrZero")),
  -- Tier 2: Single iteration of Algorithm 4 (`spIter`, `spIterSetup`)
  ("spIter", fun idx => spIter (idx "spIterSetup") (idx "spModifyBatch")
    (idx "spRemoveDamaged") (idx "ds9ArrZero")),
  ("spIterSetup", fun idx => spIterSetup (idx "u3Count") (idx "u3CopyActiveIds")
    (idx "spPickK") (idx "spFindBad") (idx "spPickPair") (idx "spCollectBatch")),
  -- Tier 3: Algorithms 2 & 3 (`Modify-Types` / `Compute-Paths` via Claim 5.1)
  ("spModifyBatch", fun idx => spModifyBatch (idx "spModifyBatchLoop")),
  ("spModifyBatchLoop", fun idx => spModifyBatchLoop (idx "u3ReadRec") (idx "spModifyVertex")),
  ("spModifyVertex", fun idx => spModifyVertex (idx "flipPath3")),
  -- Tier 4: Batch selection (`O(1)`-space nested loop over ordered block pairs)
  ("spCollectBatch", fun idx => spCollectBatch (idx "u3ReadRec")),
  ("spPickPair", fun idx => spPickPair (idx "spCountPairGood")),
  ("spCountPairGood", fun idx => spCountPairGood (idx "u3ReadRec")),
  -- Tier 5: Section 5.4 search for `ℬ_k` and choice of `k*`
  ("spFindBad", fun idx => spFindBad (idx "u3ReadRec") (idx "spMarkBadVertex")),
  ("spMarkBadVertex", fun idx => spMarkBadVertex (idx "spMarkBadInK") (idx "spMarkBadWalk")),
  ("spMarkBadInK", fun idx => spMarkBadInK (idx "spMarkBadWalk")),
  ("spMarkBadWalk", fun idx => spMarkBadWalk (idx "subAltPathWalk") (idx "spCheckTargetMark")),
  ("spCheckTargetMark", fun idx => spCheckTargetMark (idx "u3FindUFan") (idx "u3ReadRec")
    (idx "spTargetBlock")),
  ("spTargetBlock", fun _ => spTargetBlock),
  ("spPickK", fun idx => spPickK (idx "u3ReadRec")),
  -- Tier 6: Claim 5.2 relabeling (`spRelabel` and its sub-procedures)
  ("spRelabel", fun idx => spRelabel (idx "spBuildPerm") (idx "spRelabelColoring")
    (idx "u3CopyActiveIds") (idx "spCollectRelabeledUFans") (idx "spRebuildUFans")
    (idx "spCleanPermDict") (idx "ds9ArrZero")),
  ("spBuildPerm", fun idx => spBuildPerm (idx "u3CopyActiveIds") (idx "spCountColorFreq")
    (idx "spBucketCountAndPrefix") (idx "spBucketScatterAndZero")
    (idx "spReplaceTag2WithRank") (idx "spFillLowUnused") (idx "ds9ArrZero")),
  ("spRelabelColoring", fun idx => spRelabelColoring (idx "subColCopyArrays")
    (idx "spLookupPerm") (idx "subColClear") (idx "subColWriteHeader") (idx "subColInit")
    (idx "ds9ArrZero")),
  ("spCollectRelabeledUFans", fun idx => spCollectRelabeledUFans (idx "u3ReadRec")
    (idx "spLookupPerm")),
  ("spRebuildUFans", fun idx => spRebuildUFans (idx "u3Clear") (idx "u3WriteHeader")
    (idx "u3Init") (idx "u3Insert")),
  ("spCleanPermDict", fun idx => spCleanPermDict (idx "rdictDelete")),
  ("spLookupPerm", fun idx => spLookupPerm (idx "rdictLookup")),
  ("spFillLowUnused", fun idx => spFillLowUnused (idx "rdictLookup") (idx "rdictInsert")),
  ("spReplaceTag2WithRank", fun idx => spReplaceTag2WithRank (idx "rdictDelete")
    (idx "rdictInsert")),
  ("spBucketScatterAndZero", fun _ => spBucketScatterAndZero),
  ("spBucketCountAndPrefix", fun _ => spBucketCountAndPrefix),
  ("spCountColorFreq", fun idx => spCountColorFreq (idx "u3ReadRec") (idx "spRecordColor")),
  ("spRecordColor", fun idx => spRecordColor (idx "rdictLookup") (idx "rdictInsert")),
  -- Tier 7: Shared scan/filter/copy helpers (`Common.lean`)
  ("spFilterSocial", fun idx => spFilterSocial (idx "u3CopyActiveIds") (idx "u3ReadRec")
    (idx "u3DeleteById") (idx "ds9ArrZero")),
  ("spRemoveDamaged", fun idx => spRemoveDamaged (idx "u3ReadRec") (idx "u3DeleteById")),
  ("spCountSocialOfIds", fun idx => spCountSocialOfIds (idx "u3ReadRec")),
  ("subColCopyArrays", fun _ => subColCopyArrays)
]⟩

/-- Every procedure in `sparsifyMod` is deterministic (contains no `rand` statement). -/
theorem sparsifyMod_noRand : sparsifyMod.NoRand := by
  unfold sparsifyMod
  wram_no_rand

/-! ### Linked standalone module lists and distinctness -/

/-- `sparsifyMod` together with all deterministic Section 8 core modules (without a dictionary
implementation, ready for linking with any dictionary module). -/
def sparsifyCoreMods : List (Module String) :=
  sparsifyMod :: sec8CoreMods

/-- Standalone full module list: `sparsifyCoreMods` linked with the oracle module `rdictStubMod`. -/
def sparsifyFullMods : List (Module String) :=
  sparsifyCoreMods ++ [rdictStubMod]

/-- Standalone linked program for `Sparsify-Types` + Section 8 + the oracle dictionary module `rdictStubMod`. -/
def sparsifyFullProg : Program := link sparsifyFullMods

/-- Index table of `sparsifyFullProg`. -/
def sparsifyFullIdx : String → ℕ := linkIndex sparsifyFullMods

theorem sparsifyCoreMods_nodup : (linkNames sparsifyCoreMods).Nodup :=
  nodup_of_check (by decide)

theorem sparsifyFullMods_nodup : (linkNames sparsifyFullMods).Nodup :=
  nodup_of_check (by decide)

/-! ### Native non-recursion (`Program.IsNonRecursive`) -/

private def stmtCallsAboveSP (bound : ℕ) : Stmt → Bool
  | .nop | .assign _ _ | .store _ _ | .rand _ | .ret _ => true
  | .call _ f _ => decide (bound < f)
  | .seq s₁ s₂ => stmtCallsAboveSP bound s₁ && stmtCallsAboveSP bound s₂
  | .cond _ s₁ s₂ => stmtCallsAboveSP bound s₁ && stmtCallsAboveSP bound s₂
  | .loop _ s => stmtCallsAboveSP bound s

private theorem stmtCallsAboveSP_sound {bound : ℕ} {s : Stmt}
    (h : stmtCallsAboveSP bound s = true) :
    ∀ j, s.Calls j → bound < j := by
  induction s with
  | nop | assign _ _ | store _ _ | rand _ | ret _ =>
    intro j hj; cases hj
  | call _ f _ =>
    intro j hj
    simp only [Stmt.Calls] at hj; subst hj
    simpa [stmtCallsAboveSP] using h
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [stmtCallsAboveSP, Bool.and_eq_true] at h
    intro j hj; rcases hj with hj | hj
    · exact ih₁ h.1 j hj
    · exact ih₂ h.2 j hj
  | cond _ s₁ s₂ ih₁ ih₂ =>
    simp only [stmtCallsAboveSP, Bool.and_eq_true] at h
    intro j hj; rcases hj with hj | hj
    · exact ih₁ h.1 j hj
    · exact ih₂ h.2 j hj
  | loop _ s ih =>
    intro j hj; exact ih h j hj

private def checkProcsAboveSP (idx : String → ℕ) : ℕ → List (String × Body String) → Bool
  | _, [] => true
  | off, (_, b) :: rest => stmtCallsAboveSP off (b idx) && checkProcsAboveSP idx (off + 1) rest

private theorem checkProcsAboveSP_sound {idx : String → ℕ} :
    ∀ {off : ℕ} {ps : List (String × Body String)},
      checkProcsAboveSP idx off ps = true →
      ∀ (k : ℕ) (hk : k < ps.length) (j : ℕ),
        (ps[k].2 idx).Calls j → off + k < j
  | _, [], _, k, hk, _, _ => absurd hk (Nat.not_lt_zero k)
  | off, (_, _) :: _, h, 0, _, j, hj => by
    simp only [checkProcsAboveSP, Bool.and_eq_true] at h
    simpa using stmtCallsAboveSP_sound h.1 j hj
  | off, (_, _) :: rest, h, k + 1, hk, j, hj => by
    simp only [checkProcsAboveSP, Bool.and_eq_true] at h
    have ih := checkProcsAboveSP_sound h.2 k (by simpa using hk) j (by simpa using hj)
    omega

private theorem checkProcsAboveSP_append {idx : String → ℕ} {off : ℕ}
    {ps₁ ps₂ : List (String × Body String)}
    (h₁ : checkProcsAboveSP idx off ps₁ = true)
    (h₂ : checkProcsAboveSP idx (off + ps₁.length) ps₂ = true) :
    checkProcsAboveSP idx off (ps₁ ++ ps₂) = true := by
  induction ps₁ generalizing off with
  | nil => simpa using h₂
  | cons hd tl ih =>
    simp only [List.cons_append, checkProcsAboveSP, Bool.and_eq_true] at h₁ ⊢
    exact ⟨h₁.1, ih h₁.2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using h₂)⟩

private theorem checkProcsAboveSP_spMod :
    checkProcsAboveSP sparsifyFullIdx 0 sparsifyMod.procs = true := by
  decide

private theorem checkProcsAboveSP_sec8Mod :
    checkProcsAboveSP sparsifyFullIdx 34 sec8Mod.procs = true := by
  decide

private theorem checkProcsAboveSP_rest :
    checkProcsAboveSP sparsifyFullIdx 72 (linkProcs [dllMod, idxSetMod, rdictStubMod]) = true := by
  have h1 : checkProcsAboveSP sparsifyFullIdx 72 dllMod.procs = true := by decide
  have h2 : checkProcsAboveSP sparsifyFullIdx 76 idxSetMod.procs = true := by decide
  have h3 : checkProcsAboveSP sparsifyFullIdx 87 rdictStubMod.procs = true := by decide
  simp only [linkProcs_cons, linkProcs_nil, List.append_nil]
  exact checkProcsAboveSP_append h1 (checkProcsAboveSP_append h2 h3)

/-- `sparsifyFullProg = link sparsifyFullMods` is non-recursive
(`Program.IsNonRecursive`): every procedure at index `i` only calls strictly higher indices
`j > i`. -/
theorem sparsifyFullProg_isNonRecursive : sparsifyFullProg.IsNonRecursive := by
  have hall : checkProcsAboveSP sparsifyFullIdx 0 (linkProcs sparsifyFullMods) = true := by
    have hcons : linkProcs sparsifyFullMods = sparsifyMod.procs ++
        (sec8Mod.procs ++ linkProcs [dllMod, idxSetMod, rdictStubMod]) := by
      simp [sparsifyFullMods, sparsifyCoreMods, sec8CoreMods, linkProcs_cons]
    rw [hcons]
    refine checkProcsAboveSP_append checkProcsAboveSP_spMod ?_
    rw [Nat.zero_add, show sparsifyMod.procs.length = 34 from rfl]
    refine checkProcsAboveSP_append checkProcsAboveSP_sec8Mod ?_
    rw [show 34 + sec8Mod.procs.length = 72 from rfl]
    exact checkProcsAboveSP_rest
  intro i s hs j hj
  have hi : i < (linkProcs sparsifyFullMods).length := by
    by_contra hge
    have : sparsifyFullProg.procs[i]? = none :=
      List.getElem?_eq_none (by simp [sparsifyFullProg]; omega)
    rw [this] at hs; cases hs
  have hs_eq : ((linkProcs sparsifyFullMods)[i].2 sparsifyFullIdx) = s := by
    have : sparsifyFullProg.procs[i]? = some ((linkProcs sparsifyFullMods)[i].2 sparsifyFullIdx) := by
      simp [sparsifyFullProg, link, sparsifyFullIdx, hi]
    rw [this] at hs
    exact Option.some.inj hs
  rw [← hs_eq] at hj
  simpa using checkProcsAboveSP_sound hall i hi j hj

/-! ### Non-oracle call-graph closure for `MeetsPriv` callees -/

/-- The 10 procedures of `sparsifyMod` that never call the dictionary. -/
def sparsifyNoDictNames : List String :=
  ["spCountSocial", "spCollectBatch", "spPickPair", "spCountPairGood",
   "spTargetBlock", "spPickK", "spBucketScatterAndZero", "spBucketCountAndPrefix",
   "spCountSocialOfIds", "subColCopyArrays"]

private theorem sparsifyNoDictNames_subset_mod :
    ∀ nm ∈ sparsifyNoDictNames, nm ∈ linkNames [sparsifyMod] := by
  decide

/-! ### Placement bundle (`SparsifyPlaced`) for arbitrary `dp : RDictProcs` -/

/-- Placement contract for linking `sparsifyMod` together with `Sec8Placed` into any host
program `p` with index table `idx` and arbitrary dictionary parameters `dp : RDictProcs`
(allowing any `dp.colorBound`, `dp.keyBound`, `dp.memSize`, and `dp.kMin`). -/
structure SparsifyPlaced (dp : RDictProcs) (p : Program) (idx : String → ℕ) : Prop where
  sp : sparsifyMod.Placed p idx
  sec8 : Sec8Placed dp p idx
  notHash : ∀ name ∈ linkNames [sparsifyMod], dp.isHash (idx name) = false

private theorem SparsifyPlaced.sp_both {dp : RDictProcs} {p : Program} {idx : String → ℕ}
    (hP : SparsifyPlaced dp p idx) (name : String) (b : Body String)
    (hmem : (name, b) ∈ sparsifyMod.procs) :
    dp.isHash (idx name) = false ∧ p.procs[idx name]? = some (b idx) := by
  refine ⟨hP.notHash name ?_, hP.sp.get hmem⟩
  rw [linkNames, linkProcs_cons, linkProcs_nil, List.append_nil]
  exact List.mem_map.mpr ⟨(name, b), hmem, rfl⟩

private theorem SparsifyPlaced.noDict_closed {dp : RDictProcs} {p : Program} {idx : String → ℕ}
    (hP : SparsifyPlaced dp p idx) {nm : String} {body : Stmt} {h : ℕ}
    (hnm : nm ∈ sparsifyNoDictNames) (hbody : p.procs[idx nm]? = some body)
    (hdir : body.DirectCalls h) :
    (∃ nm' ∈ sparsifyNoDictNames, h = idx nm') ∨ (∃ nm' ∈ sec8NoDictNames, h = idx nm') := by
  have hproc_eq : ∀ {b : Body String}, (nm, b) ∈ sparsifyMod.procs → (b idx).DirectCalls h :=
    fun hmemM => by have hget := hP.sp.get hmemM; rw [hget, Option.some.injEq] at hbody; rwa [hbody]
  simp only [sparsifyNoDictNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := hproc_eq (by simp [sparsifyMod]; rfl)
    simp only [spCountSocial, Stmt.DirectCalls, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨"u3CopyActiveIds", by decide, rfl⟩
    · exact Or.inl ⟨"spCountSocialOfIds", by decide, rfl⟩
    · exact Or.inr ⟨"ds9ArrZero", by decide, rfl⟩
    · exact Or.inr ⟨"ds9ArrZero", by decide, rfl⟩
  · have hd := hproc_eq (by simp [sparsifyMod]; rfl)
    simp only [spCollectBatch, forRange, forUp, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact Or.inr ⟨"u3ReadRec", by decide, rfl⟩
  · have hd := hproc_eq (by simp [sparsifyMod]; rfl)
    simp only [spPickPair, forRange, forUp, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact Or.inl ⟨"spCountPairGood", by decide, rfl⟩
  · have hd := hproc_eq (by simp [sparsifyMod]; rfl)
    simp only [spCountPairGood, forRange, forUp, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact Or.inr ⟨"u3ReadRec", by decide, rfl⟩
  · have hd := hproc_eq (by simp [sparsifyMod]; rfl)
    simp [spTargetBlock, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [sparsifyMod]; rfl)
    simp only [spPickK, forRange, forUp, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact Or.inr ⟨"u3ReadRec", by decide, rfl⟩
  · have hd := hproc_eq (by simp [sparsifyMod]; rfl)
    simp [spBucketScatterAndZero, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [sparsifyMod]; rfl)
    simp [spBucketCountAndPrefix, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [sparsifyMod]; rfl)
    simp only [spCountSocialOfIds, forRange, forUp, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact Or.inr ⟨"u3ReadRec", by decide, rfl⟩
  · have hd := hproc_eq (by simp [sparsifyMod]; rfl)
    simp [subColCopyArrays, forRange, forUp, Stmt.DirectCalls] at hd

private theorem SparsifyPlaced.noOracle_of_noDict {w : ℕ} {dp : RDictProcs} {p : Program}
    {idx : String → ℕ} (hP : SparsifyPlaced dp p idx) (isPriv : ℕ → Bool)
    (hSec8NoO : ∀ nm ∈ sec8NoDictNames, p.NoOracle (rdictOracle w dp isPriv) (idx nm))
    {nm : String} (hnm : nm ∈ sparsifyNoDictNames) :
    p.NoOracle (rdictOracle w dp isPriv) (idx nm) := by
  let O := rdictOracle w dp isPriv
  let S : ℕ → Prop := fun f => (∃ nm' ∈ sparsifyNoDictNames, f = idx nm') ∨ p.NoOracle O f
  have hS_none : ∀ f, S f → O.call f = none := by
    rintro f (⟨nm', hnm', rfl⟩ | hno)
    · exact rdictOracle_call_of_not_isHash
        (hP.notHash nm' (sparsifyNoDictNames_subset_mod nm' hnm'))
    · exact hno f Program.Reaches.refl
  have hS_closed : ∀ g body h, S g → p.procs[g]? = some body → body.DirectCalls h → S h := by
    rintro g body h (⟨nm', hnm', rfl⟩ | hno) hbody hdir
    · rcases hP.noDict_closed hnm' hbody hdir with hsp | hsec8
      · exact Or.inl hsp
      · rcases hsec8 with ⟨nm'', hnm'', rfl⟩
        exact Or.inr (hSec8NoO nm'' hnm'')
    · refine Or.inr (fun k hk => hno k ?_)
      exact Program.Reaches.trans (Program.Reaches.step Program.Reaches.refl hbody hdir) hk
  exact noOracle_of_closed S hS_none hS_closed (Or.inl ⟨nm, hnm, rfl⟩)

/-! ### Combined specification bundle (`SparsifySpecs`) and theorem (`sparsify_placed_specs`) -/

/-- Complete specification bundle for `Sparsify-Types` (Section 5, Algorithm 4, Lemma 4.1) under
`rdictOracle w dp isPriv`, parameterized by an arbitrary `dp : RDictProcs` and `isPriv`. -/
structure SparsifySpecs (w : ℕ) (dp : RDictProcs) (p : Program) (idx : String → ℕ)
    (isPriv : ℕ → Bool) : Prop where
  noOracle : ∀ nm ∈ sparsifyNoDictNames, p.NoOracle (rdictOracle w dp isPriv) (idx nm)
  spRelabel : OMeets (rdictOracle w dp isPriv) w p (idx "spRelabel")
    ((spRelabelSpec w).withCost fun x _ => 3200 * relabelSteps x.2.2.1 x.2.2.2.2.1)
  spIter : OMeets (rdictOracle w dp isPriv) w p (idx "spIter")
    ((spIterSpec w).withCost fun x _ =>
      let (_, uCfg, _, _, _, _, η) := x
      36000 * uCfg.m * η ^ 2)
  sparsifyTypes : OMeets (rdictOracle w dp isPriv) w p (idx "sparsifyTypes")
    (sparsifyProgOSpec w sparsifyProgCfg)

/-- **Combined `Sparsify-Types` specification theorem**: in any host program `p` satisfying
`SparsifyPlaced dp p idx`, every `Sparsify-Types` procedure — in particular `"sparsifyTypes"`
meeting `sparsifyProgOSpec w sparsifyProgCfg` (`VizingDet/Prog/Specs.lean`) — meets its oracle
specification under `rdictOracle w dp isPriv`, for arbitrary `dp : RDictProcs` (any
`dp.colorBound`, `dp.keyBound`, `dp.memSize`, `dp.kMin`) and arbitrary `isPriv : ℕ → Bool`,
whenever `15 < 2 ^ w`. -/
theorem sparsify_placed_specs {w : ℕ} (hw : 15 < 2 ^ w) {dp : RDictProcs} {p : Program}
    {idx : String → ℕ} (hP : SparsifyPlaced dp p idx) (isPriv : ℕ → Bool) :
    SparsifySpecs w dp p idx isPriv := by
  have hdp : dp.Distinct := hP.sec8.rdictDistinct
  have hS := sec8_placed_specs hw hP.sec8 isPriv
  have hnoO : ∀ nm ∈ sparsifyNoDictNames, p.NoOracle (rdictOracle w dp isPriv) (idx nm) :=
    fun nm hnm => hP.noOracle_of_noDict isPriv hS.noOracle hnm
  have hArrZero : MeetsPriv w p (idx "ds9ArrZero")
      (arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14) :=
    arrZero_meetsPriv (by omega)
      (hP.sec8.dll.get (show ("ds9ArrZero", fun _ => arrZero) ∈ dllMod.procs by simp [dllMod]))
  have hArrZeroO := hArrZero.toOracle (hS.noOracle "ds9ArrZero" (by decide))
  have hU3CountO := hS.u3Count.toOracle (hS.noOracle "u3Count" (by decide))
  have hU3CopyIdsO := hS.u3CopyActiveIds.toOracle (hS.noOracle "u3CopyActiveIds" (by decide))
  have hU3ReadRecO := hS.u3ReadRec.toOracle (hS.noOracle "u3ReadRec" (by decide))
  have hU3WriteHdrO := hS.u3WriteHeader.toOracle (hS.noOracle "u3WriteHeader" (by decide))
  have hU3InitO := hS.u3Init.toOracle (hS.noOracle "u3Init" (by decide))
  have hSubColWriteHdrO := hS.subColWriteHeader.toOracle (hS.noOracle "subColWriteHeader" (by decide))
  -- Tier 7: `Common.lean` helpers
  have hCopyArr := subColCopyArrays_meetsPriv (w := w) (by omega)
    (hP.sp.get (show ("subColCopyArrays", fun _ => subColCopyArrays) ∈ sparsifyMod.procs by
      simp [sparsifyMod]))
  have hCntSocIds := spCountSocialOfIds_meetsPriv (w := w) hw
    (hP.sp.get (show ("spCountSocialOfIds", fun idx => spCountSocialOfIds (idx "u3ReadRec")) ∈
      sparsifyMod.procs by simp [sparsifyMod])) hS.u3ReadRec
  have hRemDamP := hP.sp_both "spRemoveDamaged" _ (by simp [sparsifyMod]; rfl)
  have hRemDam := spRemoveDamaged_omeets (w := w) (dp := dp) hw hRemDamP.1 hRemDamP.2 isPriv
    hU3ReadRecO hS.u3DeleteById
  have hFiltSocP := hP.sp_both "spFilterSocial" _ (by simp [sparsifyMod]; rfl)
  have hFiltSoc := spFilterSocial_omeets (w := w) (dp := dp) hw hFiltSocP.1 hFiltSocP.2 isPriv
    hU3CopyIdsO hU3ReadRecO hS.u3DeleteById hArrZeroO
  -- Tier 6: Claim 5.2 relabeling
  have hRecColP := hP.sp_both "spRecordColor" _ (by simp [sparsifyMod]; rfl)
  have hRecCol := spRecordColor_omeets (w := w) hdp (by omega) hRecColP.1
    (by simpa only [← hP.sec8.fLookup_eq, ← hP.sec8.fInsert_eq] using hRecColP.2) isPriv
  have hCntFreqP := hP.sp_both "spCountColorFreq" _ (by simp [sparsifyMod]; rfl)
  have hCntFreq := spCountColorFreq_omeets (w := w) (dp := dp) hw hCntFreqP.1 hCntFreqP.2 isPriv
    hU3ReadRecO hRecCol
  have hBuckPre := spBucketCountAndPrefix_meetsPriv (w := w) (by omega)
    (hP.sp.get (show ("spBucketCountAndPrefix", fun _ => spBucketCountAndPrefix) ∈
      sparsifyMod.procs by simp [sparsifyMod]))
  have hBuckScat := spBucketScatterAndZero_meetsPriv (w := w) (by omega)
    (hP.sp.get (show ("spBucketScatterAndZero", fun _ => spBucketScatterAndZero) ∈
      sparsifyMod.procs by simp [sparsifyMod]))
  have hRepRankP := hP.sp_both "spReplaceTag2WithRank" _ (by simp [sparsifyMod]; rfl)
  have hRepRank := spReplaceTag2WithRank_omeets (w := w) hdp (by omega) hRepRankP.1
    (by simpa only [← hP.sec8.fDelete_eq, ← hP.sec8.fInsert_eq] using hRepRankP.2) isPriv
  have hFillLowP := hP.sp_both "spFillLowUnused" _ (by simp [sparsifyMod]; rfl)
  have hFillLow := spFillLowUnused_omeets (w := w) hdp (by omega) hFillLowP.1
    (by simpa only [← hP.sec8.fLookup_eq, ← hP.sec8.fInsert_eq] using hFillLowP.2) isPriv
  have hLookPermP := hP.sp_both "spLookupPerm" _ (by simp [sparsifyMod]; rfl)
  have hLookPerm := spLookupPerm_omeets (w := w) hdp (by omega) hLookPermP.1
    (by simpa only [← hP.sec8.fLookup_eq] using hLookPermP.2) isPriv
  have hCleanPermP := hP.sp_both "spCleanPermDict" _ (by simp [sparsifyMod]; rfl)
  have hCleanPerm := spCleanPermDict_omeets (w := w) hdp (by omega) hCleanPermP.1
    (by simpa only [← hP.sec8.fDelete_eq] using hCleanPermP.2) isPriv
  have hRebuildP := hP.sp_both "spRebuildUFans" _ (by simp [sparsifyMod]; rfl)
  have hRebuild := spRebuildUFans_omeets (w := w) (dp := dp) (by omega) hRebuildP.1 hRebuildP.2
    isPriv hS.u3Clear hU3WriteHdrO hU3InitO hS.u3Insert
  have hCollectUFP := hP.sp_both "spCollectRelabeledUFans" _ (by simp [sparsifyMod]; rfl)
  have hCollectUF := spCollectRelabeledUFans_omeets (w := w) (dp := dp) (by omega)
    hCollectUFP.1 hCollectUFP.2 isPriv hU3ReadRecO hLookPerm
  have hRelabColP := hP.sp_both "spRelabelColoring" _ (by simp [sparsifyMod]; rfl)
  have hRelabCol := spRelabelColoring_omeets (w := w) (dp := dp) (by omega)
    hRelabColP.1 hRelabColP.2 isPriv
    (hCopyArr.toOracle (hnoO "subColCopyArrays" (by decide)))
    hLookPerm hS.subColClear hSubColWriteHdrO hS.subColInit hArrZeroO
  have hBuildPermP := hP.sp_both "spBuildPerm" _ (by simp [sparsifyMod]; rfl)
  have hBuildPerm := spBuildPerm_omeets (w := w) (dp := dp) (by omega)
    hBuildPermP.1 hBuildPermP.2 isPriv
    hU3CopyIdsO hCntFreq
    (hBuckPre.toOracle (hnoO "spBucketCountAndPrefix" (by decide)))
    (hBuckScat.toOracle (hnoO "spBucketScatterAndZero" (by decide)))
    hRepRank hFillLow hArrZeroO
  have hRelabelP := hP.sp_both "spRelabel" _ (by simp [sparsifyMod]; rfl)
  have hRelabel := spRelabel_omeets (w := w) (dp := dp) (by omega) hRelabelP.1 hRelabelP.2 isPriv
    hBuildPerm hRelabCol hU3CopyIdsO hCollectUF hRebuild hCleanPerm hArrZeroO
  -- Tier 5: Section 5.4 search for `ℬ_k` and `k*`
  have hw8 : 8 < 2 ^ w := by omega
  have hPickK := spPickK_meetsPriv (w := w) hw8
    (hP.sp.get (show ("spPickK", fun idx => spPickK (idx "u3ReadRec")) ∈ sparsifyMod.procs by
      simp [sparsifyMod])) hS.u3ReadRec
  have hTargetBlk := spTargetBlock_meetsPriv (w := w) hw8
    (hP.sp.get (show ("spTargetBlock", fun _ => spTargetBlock) ∈ sparsifyMod.procs by
      simp [sparsifyMod]))
  have hCheckMarkP := hP.sp_both "spCheckTargetMark" _ (by simp [sparsifyMod]; rfl)
  have hCheckMark := spCheckTargetMark_omeets (w := w) (dp := dp) hw8
    hCheckMarkP.1 hCheckMarkP.2 isPriv hS.u3FindUFan hU3ReadRecO
    (hTargetBlk.toOracle (hnoO "spTargetBlock" (by decide)))
  have hMarkWalkP := hP.sp_both "spMarkBadWalk" _ (by simp [sparsifyMod]; rfl)
  have hMarkWalk := spMarkBadWalk_omeets (w := w) (dp := dp) hw8
    hMarkWalkP.1 hMarkWalkP.2 isPriv hS.subAltPathWalk hCheckMark
  have hMarkInKP := hP.sp_both "spMarkBadInK" _ (by simp [sparsifyMod]; rfl)
  have hMarkInK := spMarkBadInK_omeets (w := w) (dp := dp) hw8
    hMarkInKP.1 hMarkInKP.2 isPriv hMarkWalk
  have hMarkVertP := hP.sp_both "spMarkBadVertex" _ (by simp [sparsifyMod]; rfl)
  have hMarkVert := spMarkBadVertex_omeets (w := w) (dp := dp) hw8
    hMarkVertP.1 hMarkVertP.2 isPriv hMarkInK hMarkWalk
  have hFindBadP := hP.sp_both "spFindBad" _ (by simp [sparsifyMod]; rfl)
  have hFindBad := spFindBad_omeets (w := w) (dp := dp) hw8
    hFindBadP.1 hFindBadP.2 isPriv hU3ReadRecO hMarkVert
  -- Tier 4: Batch selection
  have hCntPair := spCountPairGood_meetsPriv (w := w) hw8
    (hP.sp.get (show ("spCountPairGood", fun idx => spCountPairGood (idx "u3ReadRec")) ∈
      sparsifyMod.procs by simp [sparsifyMod])) hS.u3ReadRec
  have hPickPair := spPickPair_meetsPriv (w := w) hw8
    (hP.sp.get (show ("spPickPair", fun idx => spPickPair (idx "spCountPairGood")) ∈
      sparsifyMod.procs by simp [sparsifyMod])) hCntPair
  have hCollectBatch := spCollectBatch_meetsPriv (w := w) hw8
    (hP.sp.get (show ("spCollectBatch", fun idx => spCollectBatch (idx "u3ReadRec")) ∈
      sparsifyMod.procs by simp [sparsifyMod])) hS.u3ReadRec
  -- Tier 3: `Modify-Types` (Algorithms 2 & 3)
  have hModVertP := hP.sp_both "spModifyVertex" _ (by simp [sparsifyMod]; rfl)
  have hModVert := spModifyVertex_omeets (w := w) (dp := dp) hw8
    hModVertP.1 hModVertP.2 isPriv hS.flipPath3
  have hModLoopP := hP.sp_both "spModifyBatchLoop" _ (by simp [sparsifyMod]; rfl)
  have hModLoop := spModifyBatchLoop_omeets (w := w) (dp := dp) hw8
    hModLoopP.1 hModLoopP.2 isPriv hU3ReadRecO hModVert
  have hModBatchP := hP.sp_both "spModifyBatch" _ (by simp [sparsifyMod]; rfl)
  have hModBatch := spModifyBatch_omeets (w := w) (dp := dp) hw8
    hModBatchP.1 hModBatchP.2 isPriv hModLoop
  -- Tier 2: Single iteration (`spIterSetup`, `spIter`)
  have hIterSetupP := hP.sp_both "spIterSetup" _ (by simp [sparsifyMod]; rfl)
  have hIterSetup := spIterSetup_omeets (w := w) (dp := dp) hw
    hIterSetupP.1 hIterSetupP.2 isPriv
    hU3CountO hU3CopyIdsO
    (hPickK.toOracle (hnoO "spPickK" (by decide)))
    hFindBad
    (hPickPair.toOracle (hnoO "spPickPair" (by decide)))
    (hCollectBatch.toOracle (hnoO "spCollectBatch" (by decide)))
  have hIterP := hP.sp_both "spIter" _ (by simp [sparsifyMod]; rfl)
  have hIter := spIter_omeets (w := w) (dp := dp) hw hIterP.1 hIterP.2 isPriv
    hIterSetup hModBatch hRemDam hArrZeroO
  -- Tier 1: `spCountSocial` and top-level `sparsifyTypes`
  have hCntSoc := spCountSocial_meetsPriv (w := w) hw
    (hP.sp.get (show ("spCountSocial", fun idx => spCountSocial (idx "u3CopyActiveIds")
      (idx "spCountSocialOfIds") (idx "ds9ArrZero")) ∈ sparsifyMod.procs by simp [sparsifyMod]))
    hS.u3CopyActiveIds hCntSocIds hArrZero
  have hMainP := hP.sp_both "sparsifyTypes" _ (by simp [sparsifyMod]; rfl)
  have hMain := sparsifyTypesProg_omeets (w := w) (dp := dp) hw hMainP.1 hMainP.2 isPriv
    hU3CountO hRelabel
    (hCntSoc.toOracle (hnoO "spCountSocial" (by decide)))
    hIter hFiltSoc
  exact ⟨hnoO, hRelabel, hIter, hMain⟩

/-- Direct projection of `sparsify_placed_specs`: in any host program `p` satisfying
`SparsifyPlaced dp p idx`, procedure `idx "sparsifyTypes"` meets the shared Section 4 oracle
specification `sparsifyProgOSpec w sparsifyProgCfg` under `rdictOracle w dp isPriv`, for
arbitrary `dp : RDictProcs` and `isPriv : ℕ → Bool`, whenever `15 < 2 ^ w`. -/
theorem sparsify_placed_ospec {w : ℕ} (hw : 15 < 2 ^ w) {dp : RDictProcs} {p : Program}
    {idx : String → ℕ} (hP : SparsifyPlaced dp p idx) (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p (idx "sparsifyTypes")
      (sparsifyProgOSpec w sparsifyProgCfg) :=
  (sparsify_placed_specs hw hP isPriv).sparsifyTypes

/-! ### Non-vacuous standalone instantiation -/

/-- Build `RDictProcs` for `sparsifyFullIdx` with arbitrary `memSize`, `kMin`, `colorBound`,
and `keyBound`. -/
def sparsifyRDictProcs (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) : RDictProcs where
  fInit := sparsifyFullIdx "rdictInit"
  fLookup := sparsifyFullIdx "rdictLookup"
  fInsert := sparsifyFullIdx "rdictInsert"
  fDelete := sparsifyFullIdx "rdictDelete"
  fClear := sparsifyFullIdx "rdictClear"
  memSize := memSize
  kMin := kMin
  colorBound := colorBound
  keyBound := keyBound

/-- Non-vacuous concrete placement: `sparsifyFullProg` satisfies `SparsifyPlaced` for
`sparsifyRDictProcs` with arbitrary `memSize`, `kMin`, `colorBound`, and `keyBound`. -/
theorem sparsifyFullProg_placed (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    SparsifyPlaced (sparsifyRDictProcs memSize kMin colorBound keyBound)
      sparsifyFullProg sparsifyFullIdx := by
  have hlen : (linkNames sparsifyCoreMods).length = 87 := by decide
  have hfull_names : linkNames sparsifyFullMods =
      linkNames sparsifyCoreMods ++ linkNames [rdictStubMod] := by
    simp [sparsifyFullMods, linkNames, linkProcs_append]
  have hstub_idx : ∀ s, s ∉ linkNames sparsifyCoreMods →
      sparsifyFullIdx s = 87 + (linkNames [rdictStubMod]).idxOf s := by
    intro s hs
    unfold sparsifyFullIdx linkIndex
    rw [hfull_names, List.idxOf_append_of_notMem hs, hlen]
  have h87 : sparsifyFullIdx "rdictInit" = 87 ∧ sparsifyFullIdx "rdictLookup" = 88 ∧
      sparsifyFullIdx "rdictInsert" = 89 ∧ sparsifyFullIdx "rdictDelete" = 90 ∧
      sparsifyFullIdx "rdictClear" = 91 := by
    rw [hstub_idx "rdictInit" (by decide), hstub_idx "rdictLookup" (by decide),
      hstub_idx "rdictInsert" (by decide), hstub_idx "rdictDelete" (by decide),
      hstub_idx "rdictClear" (by decide)]
    decide
  have hlt : ∀ name ∈ linkNames sparsifyCoreMods, sparsifyFullIdx name < 87 := by
    intro name hcore
    have hidx : sparsifyFullIdx name = (linkNames sparsifyCoreMods).idxOf name := by
      unfold sparsifyFullIdx linkIndex
      rw [hfull_names, List.idxOf_append_of_mem hcore]
    rw [hidx, ← hlen]
    exact List.idxOf_lt_length_of_mem hcore
  have hnotHash_core : ∀ name ∈ linkNames sparsifyCoreMods,
      (sparsifyRDictProcs memSize kMin colorBound keyBound).isHash (sparsifyFullIdx name) = false := by
    intro name hcore
    have hname := hlt name hcore
    rw [RDictProcs.isHash_eq_false_iff]
    dsimp only [sparsifyRDictProcs]; omega
  refine ⟨?_, ?_, ?_⟩
  · exact link_placed sparsifyFullMods_nodup (by
      simp only [sparsifyFullMods, sparsifyCoreMods, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]; left; left; trivial)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact link_placed sparsifyFullMods_nodup (by
        simp only [sparsifyFullMods, sparsifyCoreMods, sec8CoreMods, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false]; left; right; left; trivial)
    · exact link_placed sparsifyFullMods_nodup (by
        simp only [sparsifyFullMods, sparsifyCoreMods, sec8CoreMods, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false]; left; right; right; left; trivial)
    · exact link_placed sparsifyFullMods_nodup (by
        simp only [sparsifyFullMods, sparsifyCoreMods, sec8CoreMods, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false]; left; right; right; right; trivial)
    · simp only [sparsifyRDictProcs]
    · simp only [sparsifyRDictProcs]
    · simp only [sparsifyRDictProcs]
    · dsimp only [RDictProcs.Distinct, sparsifyRDictProcs]; omega
    · intro name hsec8
      exact hnotHash_core name (by
        rw [sparsifyCoreMods, linkNames, linkProcs_cons, List.map_append, List.mem_append]
        exact Or.inr hsec8)
  · intro name hsp
    exact hnotHash_core name (by
      rw [sparsifyCoreMods, linkNames, linkProcs_cons, List.map_append, List.mem_append]
      rw [linkNames, linkProcs_cons, linkProcs_nil, List.append_nil] at hsp
      exact Or.inl hsp)

/-- Non-vacuous concrete instantiation: the standalone linked program `sparsifyFullProg`
satisfies `SparsifySpecs` for every word size `w` with `15 < 2 ^ w`, every `isPriv : ℕ → Bool`,
and arbitrary dictionary parameters `memSize`, `kMin`, `colorBound`, and `keyBound`. -/
theorem sparsifyFullProg_specs {w : ℕ} (hw : 15 < 2 ^ w) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    SparsifySpecs w (sparsifyRDictProcs memSize kMin colorBound keyBound)
      sparsifyFullProg sparsifyFullIdx isPriv :=
  sparsify_placed_specs hw (sparsifyFullProg_placed memSize kMin colorBound keyBound) isPriv

end VizingDet.Prog
