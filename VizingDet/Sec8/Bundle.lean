module

public import VizingDet.Sec8.SubColoringInit
public import VizingDet.Sec8.UFan3Insert
public import VizingDet.Sec8.UFan3Delete
public import VizingDet.Sec8.FlipPath
public import Vizing.DS9.Bundle

/-!
# Section 8 data structures: bundled non-recursive module and combined specifications

Bundles all 38 deterministic Section 8 WordRAM procedures (`VizingDet/Sec8/`) together with
`Vizing.DS9.dllMod` and `Vizing.idxSetMod` in strict caller-before-callee non-recursive order
(`ds.tex`, Section 8):

* `sec8Mod`: all 38 deterministic Section 8 procedures (`sec8Mod_noRand`).
* `sec8CoreMods`: `[sec8Mod, dllMod, idxSetMod]` (for downstream programs linking their own
  callers together with either `rdictStubMod` or any deterministic dictionary implementation).
* `sec8Mods` / `sec8Prog` / `sec8Idx`: standalone linked program with `rdictStubMod` at the end.
* `sec8Mods_nodup`, `sec8CoreMods_nodup`, and `sec8Prog_isNonRecursive`: distinct names and
  native non-recursion (`Program.IsNonRecursive`, without `derec`).
* `Sec8Placed dp p idx` and `Sec8Specs w dp p idx isPriv`: parameterized by an **arbitrary**
  `dp : RDictProcs` (supporting any `dp.colorBound : Option ℕ`, any `dp.keyBound : Option ℕ`,
  any `dp.memSize`, and any `dp.kMin`, working with both the unrestricted restarting hashmap and
  deterministic color- and key-bounded dictionaries).
* `sec8_placed_specs`: single combined theorem discharging all `dllMod` and `idxSetMod` callees
  via `MeetsPriv` and `noOracle_of_closed` and exposing every Section 8 specification under
  `rdictOracle w dp isPriv` for arbitrary `isPriv : ℕ → Bool`.
* `sec8Prog_placed` / `sec8Prog_specs`: non-vacuous concrete instantiation showing `Sec8Placed`
  is satisfiable for arbitrary `memSize`, `kMin`, `colorBound`, and `keyBound`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.DS9

namespace VizingDet.Sec8

/-! ### Module definitions (strict caller-before-callee order) -/

/-- All 38 deterministic Section 8 data-structure procedures in strict caller-before-callee order.
All procedure names are unique and disjoint from `dllMod`, `idxSetMod`, and `rdictStubMod`. -/
def sec8Mod : Module String := ⟨[
  -- Tier 1: Algorithm 1 (`Flip-Path`) & top-level `UFan3DS` composites
  ("flipPath3", fun idx => flipPath3 (idx "subAltPathFlip") (idx "u3SwapColorsAt")),
  ("flipPathBuf3", fun idx => flipPathBuf3 (idx "subAltPathFlipBuf") (idx "u3SwapColorsAt")),
  ("u3Insert", fun idx =>
    u3Insert (idx "u3CheckValid") (idx "u3ReadOwner") (idx "u3SlotMatch")
      (idx "u3FindUFan") (idx "u3InsertCommit")),
  ("u3Delete", fun idx =>
    u3Delete (idx "u3ReadOwner") (idx "u3SlotMatch") (idx "u3DeleteById")),
  ("u3Clear", fun idx =>
    u3Clear (idx "u3ClearDict") (idx "idxSetClear") (idx "ds9ArrZero")),
  -- Tier 2: mid-level `UFan3DS` & alternating-path procedures
  ("u3CheckValid", fun idx =>
    u3CheckValid (idx "subColCheckEnds") (idx "subColGet") (idx "subColEdgeOfColor")),
  ("u3InsertCommit", fun idx =>
    u3InsertCommit (idx "u3AllocIdRaw") (idx "u3WriteRec")
      (idx "idxSetInsert") (idx "rdictInsert")),
  ("u3DeleteById", fun idx =>
    u3DeleteById (idx "u3WriteRec") (idx "u3PushFreeId")
      (idx "idxSetDelete") (idx "rdictDelete")),
  ("u3ClearDict", fun idx => u3ClearDict (idx "rdictDelete")),
  ("u3SetColorAt", fun idx =>
    u3SetColorAt (idx "u3UpdateSlotColor") (idx "rdictDelete") (idx "rdictInsert")),
  ("u3SwapColorsAt", fun idx =>
    u3SwapColorsAt (idx "rdictLookup") (idx "u3UpdateSlotColor")
      (idx "rdictDelete") (idx "rdictInsert")),
  ("u3Init", fun idx => u3Init (idx "idxSetInit")),
  ("u3Count", fun idx => u3Count (idx "idxSetSize")),
  ("u3GetActiveId", fun idx => u3GetActiveId (idx "idxSetGet")),
  ("u3CopyActiveIds", fun idx => u3CopyActiveIds (idx "idxSetCopy")),
  ("u3FindUFan", fun idx => u3FindUFan (idx "rdictLookup")),
  ("subAltPathWalk", fun idx =>
    subAltPathWalk (idx "subColEdgeOfColor") (idx "subColOtherEnd")),
  ("subAltPathTraverse", fun idx =>
    altPathTraverse (idx "subColEdgeOfColor") (idx "subColOtherEnd")),
  ("subAltPathFlip", fun idx =>
    altPathFlip (idx "subColEdgeOfColor") (idx "subColOtherEnd") (idx "subColSet")),
  ("subAltPathFlipBuf", fun idx =>
    altPathFlipBuf (idx "subColGet") (idx "subColSet")),
  -- Tier 3: `SubColoringDS` composite procedures
  ("subColInit", fun idx => subColInit (idx "rdictInsert")),
  ("subColClear", fun idx => subColClear (idx "rdictDelete") (idx "ds9ArrZero")),
  ("subColSet", fun idx =>
    subColSet (idx "subColGet") (idx "subColUncolorEdge") (idx "subColColorEdge")),
  ("subColUncolorEdge", fun idx => subColUncolorEdge (idx "rdictDelete")),
  ("subColColorEdge", fun idx => subColColorEdge (idx "rdictInsert")),
  ("subColEdgeOfColor", fun idx => subColEdgeOfColor (idx "rdictLookup")),
  -- Tier 4: zero-callee leaf procedures
  ("subColWriteHeader", fun _ => subColWriteHeader),
  ("subColGet", fun _ => subColGet),
  ("subColOtherEnd", fun _ => subColOtherEnd),
  ("subColCheckEnds", fun _ => subColCheckEnds),
  ("u3WriteHeader", fun _ => u3WriteHeader),
  ("u3ReadRec", fun _ => u3ReadRec),
  ("u3ReadOwner", fun _ => u3ReadOwner),
  ("u3SlotMatch", fun _ => u3SlotMatch),
  ("u3WriteRec", fun _ => u3WriteRec),
  ("u3AllocIdRaw", fun _ => u3AllocIdRaw),
  ("u3PushFreeId", fun _ => u3PushFreeId),
  ("u3UpdateSlotColor", fun _ => u3UpdateSlotColor)
]⟩

/-- Core Section 8 module list (`sec8Mod` + `dllMod` + `idxSetMod`, without the 5 dictionary
slots so callers can append either `rdictStubMod` or any real dictionary module). -/
def sec8CoreMods : List (Module String) :=
  [sec8Mod, dllMod, idxSetMod]

/-- Complete standalone Section 8 module list with oracle-intercepted dictionary slots at the end. -/
def sec8Mods : List (Module String) :=
  sec8CoreMods ++ [rdictStubMod]

/-- Standalone linked Section 8 program. -/
def sec8Prog : Program := link sec8Mods

/-- Procedure-name index table for `sec8Prog`. -/
def sec8Idx : String → ℕ := linkIndex sec8Mods

/-! ### Determinism, distinct names, and native non-recursion -/

theorem sec8Mod_noRand : sec8Mod.NoRand := by
  unfold sec8Mod
  wram_no_rand

theorem sec8Mods_nodup : (linkNames sec8Mods).Nodup :=
  nodup_of_check (by decide)

theorem sec8CoreMods_nodup : (linkNames sec8CoreMods).Nodup :=
  nodup_of_check (by decide)

private def stmtCallsAbove8 (i : ℕ) : Stmt → Bool
  | .nop | .assign _ _ | .store _ _ | .rand _ | .ret _ => true
  | .call _ f _ => decide (i < f)
  | .seq s₁ s₂ => stmtCallsAbove8 i s₁ && stmtCallsAbove8 i s₂
  | .cond _ s₁ s₂ => stmtCallsAbove8 i s₁ && stmtCallsAbove8 i s₂
  | .loop _ s => stmtCallsAbove8 i s

private theorem stmtCallsAbove8_sound {i : ℕ} {s : Stmt} (h : stmtCallsAbove8 i s = true) :
    ∀ j, s.Calls j → i < j := by
  induction s with
  | nop | assign _ _ | store _ _ | rand _ | ret _ => intro j hj; cases hj
  | call _ f _ =>
    intro j hj
    simp only [Stmt.Calls] at hj; subst hj
    simpa [stmtCallsAbove8] using h
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [stmtCallsAbove8, Bool.and_eq_true] at h
    intro j hj; rcases hj with h1 | h2
    · exact ih₁ h.1 j h1
    · exact ih₂ h.2 j h2
  | cond _ s₁ s₂ ih₁ ih₂ =>
    simp only [stmtCallsAbove8, Bool.and_eq_true] at h
    intro j hj; rcases hj with h1 | h2
    · exact ih₁ h.1 j h1
    · exact ih₂ h.2 j h2
  | loop _ s ih =>
    intro j hj; exact ih h j hj

private def checkProcsAbove8 (idx : String → ℕ) : ℕ → List (String × Body String) → Bool
  | _, [] => true
  | i, (_, b) :: rest => stmtCallsAbove8 i (b idx) && checkProcsAbove8 idx (i + 1) rest

private theorem checkProcsAbove8_sound {idx : String → ℕ} :
    ∀ {off : ℕ} {ps : List (String × Body String)},
      checkProcsAbove8 idx off ps = true →
      ∀ k (hk : k < ps.length) j, (ps[k].2 idx).Calls j → off + k < j
  | _, [], _, k, hk, _, _ => absurd hk (Nat.not_lt_zero k)
  | off, (_, b) :: rest, h, 0, _, j, hj => by
    simp only [checkProcsAbove8, Bool.and_eq_true] at h
    simpa using stmtCallsAbove8_sound h.1 j hj
  | off, (_, _) :: rest, h, k + 1, hk, j, hj => by
    simp only [checkProcsAbove8, Bool.and_eq_true] at h
    have ih := checkProcsAbove8_sound h.2 k (by simpa using hk) j (by simpa using hj)
    omega

private theorem checkProcsAbove8_append {idx : String → ℕ} {off : ℕ}
    {ps₁ ps₂ : List (String × Body String)}
    (h₁ : checkProcsAbove8 idx off ps₁ = true)
    (h₂ : checkProcsAbove8 idx (off + ps₁.length) ps₂ = true) :
    checkProcsAbove8 idx off (ps₁ ++ ps₂) = true := by
  induction ps₁ generalizing off with
  | nil => simpa using h₂
  | cons hd tl ih =>
    simp only [List.cons_append, checkProcsAbove8, Bool.and_eq_true] at h₁ ⊢
    exact ⟨h₁.1, ih h₁.2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using h₂)⟩

private theorem checkProcsAbove8_sec8Mod :
    checkProcsAbove8 sec8Idx 0 sec8Mod.procs = true := by
  decide

private theorem checkProcsAbove8_sec8Rest :
    checkProcsAbove8 sec8Idx 38 (linkProcs [dllMod, idxSetMod, rdictStubMod]) = true := by
  have h1 : checkProcsAbove8 sec8Idx 38 dllMod.procs = true := by decide
  have h2 : checkProcsAbove8 sec8Idx 42 idxSetMod.procs = true := by decide
  have h3 : checkProcsAbove8 sec8Idx 53 rdictStubMod.procs = true := by decide
  simp only [linkProcs_cons, linkProcs_nil, List.append_nil]
  exact checkProcsAbove8_append h1 (checkProcsAbove8_append h2 h3)

/-- `sec8Prog = link sec8Mods` is non-recursive (`Program.IsNonRecursive`): every
procedure at index `i` only calls procedures at strictly higher indices `j > i`. -/
theorem sec8Prog_isNonRecursive : sec8Prog.IsNonRecursive := by
  have hall : checkProcsAbove8 sec8Idx 0 (linkProcs sec8Mods) = true := by
    have hcons : linkProcs sec8Mods = sec8Mod.procs ++
        linkProcs [dllMod, idxSetMod, rdictStubMod] := by
      simp [sec8Mods, sec8CoreMods, linkProcs_cons]
    rw [hcons]
    refine checkProcsAbove8_append checkProcsAbove8_sec8Mod ?_
    simpa only [Nat.zero_add, show sec8Mod.procs.length = 38 from rfl] using checkProcsAbove8_sec8Rest
  intro i s hs j hj
  have hi : i < (linkProcs sec8Mods).length := by
    by_contra hge
    have : sec8Prog.procs[i]? = none := List.getElem?_eq_none (by simp [sec8Prog]; omega)
    rw [this] at hs; cases hs
  have hs_eq : ((linkProcs sec8Mods)[i].2 sec8Idx) = s := by
    have : sec8Prog.procs[i]? = some ((linkProcs sec8Mods)[i].2 sec8Idx) := by
      simp [sec8Prog, link, sec8Idx, hi]
    rw [this] at hs
    exact Option.some.inj hs
  rw [← hs_eq] at hj
  simpa using checkProcsAbove8_sound hall i hi j hj

/-! ### Non-oracle call-graph closure for `MeetsPriv` callees -/

/-- The finite list of procedure names in `sec8Mod` that never call the dictionary. -/
def sec8NoDictModNames : List String :=
  ["u3Init", "u3Count", "u3GetActiveId", "u3CopyActiveIds",
   "subColWriteHeader", "subColGet", "subColOtherEnd", "subColCheckEnds",
   "u3WriteHeader", "u3ReadRec", "u3ReadOwner", "u3SlotMatch",
   "u3WriteRec", "u3AllocIdRaw", "u3PushFreeId", "u3UpdateSlotColor"]

/-- The finite list of library procedure names (`dllMod` + `idxSetMod`) that never call the
dictionary. -/
def sec8NoDictLibNames : List String :=
  ["ds9ArrZero", "ds9DllPrepend", "ds9DllUnlink", "ds9DllCopy",
   "idxSetInit", "idxSetNew", "idxSetSize", "idxSetCap", "idxSetGet", "idxSetMem",
   "idxSetInsert", "idxSetDelete", "idxSetCopy", "idxSetFillAll", "idxSetClear"]

/-- Every procedure name in `sec8CoreMods` that never calls the dictionary. -/
def sec8NoDictNames : List String :=
  sec8NoDictModNames ++ sec8NoDictLibNames

/-! ### Placement bundle (`Sec8Placed`) for arbitrary `dp : RDictProcs` -/

/-- Placement contract for linking Section 8 data structures into any host program `p` with index
table `idx` and arbitrary dictionary parameters `dp : RDictProcs` (allowing any `dp.colorBound`,
`dp.keyBound`, `dp.memSize`, and `dp.kMin`). -/
structure Sec8Placed (dp : RDictProcs) (p : Program) (idx : String → ℕ) : Prop where
  sec8 : sec8Mod.Placed p idx
  dll : dllMod.Placed p idx
  idxSet : idxSetMod.Placed p idx
  fLookup_eq : dp.fLookup = idx "rdictLookup"
  fInsert_eq : dp.fInsert = idx "rdictInsert"
  fDelete_eq : dp.fDelete = idx "rdictDelete"
  rdictDistinct : dp.Distinct
  notHash : ∀ name ∈ linkNames sec8CoreMods, dp.isHash (idx name) = false

/-- Build `RDictProcs` for `sec8Idx` with arbitrary `memSize`, `kMin`, `colorBound`, and
`keyBound`. -/
def sec8RDictProcs (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) : RDictProcs where
  fInit := sec8Idx "rdictInit"
  fLookup := sec8Idx "rdictLookup"
  fInsert := sec8Idx "rdictInsert"
  fDelete := sec8Idx "rdictDelete"
  fClear := sec8Idx "rdictClear"
  memSize := memSize
  kMin := kMin
  colorBound := colorBound
  keyBound := keyBound

/-- Non-vacuous concrete placement: `sec8Prog` satisfies `Sec8Placed` for `sec8RDictProcs` with
arbitrary `memSize`, `kMin`, `colorBound` (`none` or `some κB`), and `keyBound` (`none` or
`some B`). -/
theorem sec8Prog_placed (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    Sec8Placed (sec8RDictProcs memSize kMin colorBound keyBound) sec8Prog sec8Idx := by
  have h53 : sec8Idx "rdictInit" = 53 ∧ sec8Idx "rdictLookup" = 54 ∧
      sec8Idx "rdictInsert" = 55 ∧ sec8Idx "rdictDelete" = 56 ∧
      sec8Idx "rdictClear" = 57 := by decide
  have hlt : ∀ name ∈ linkNames sec8CoreMods, sec8Idx name < 53 := by
    intro name hcore
    have hlen : (linkNames sec8CoreMods).length = 53 := by decide
    have hidx : sec8Idx name = (linkNames sec8CoreMods).idxOf name := by
      unfold sec8Idx linkIndex
      rw [sec8Mods, show linkNames (sec8CoreMods ++ [rdictStubMod]) =
          linkNames sec8CoreMods ++ linkNames [rdictStubMod] by
        simp [linkNames, linkProcs_append], List.idxOf_append_of_mem hcore]
    rw [hidx, ← hlen]
    exact List.idxOf_lt_length_of_mem hcore
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact link_placed sec8Mods_nodup (by
      simp only [sec8Mods, sec8CoreMods, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; left; left; trivial)
  · exact link_placed sec8Mods_nodup (by
      simp only [sec8Mods, sec8CoreMods, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; left; right; left; trivial)
  · exact link_placed sec8Mods_nodup (by
      simp only [sec8Mods, sec8CoreMods, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; left; right; right; trivial)
  · simp only [sec8RDictProcs]
  · simp only [sec8RDictProcs]
  · simp only [sec8RDictProcs]
  · dsimp only [RDictProcs.Distinct, sec8RDictProcs]; omega
  · intro name hcore
    have hname := hlt name hcore
    rw [RDictProcs.isHash_eq_false_iff]
    dsimp only [sec8RDictProcs]; omega

private theorem Sec8Placed.noDict_closed_mod {dp : RDictProcs} {p : Program} {idx : String → ℕ}
    (hP : Sec8Placed dp p idx) {nm : String} {body : Stmt} {h : ℕ}
    (hnm : nm ∈ sec8NoDictModNames) (hbody : p.procs[idx nm]? = some body)
    (hdir : body.DirectCalls h) :
    ∃ nm' ∈ sec8NoDictNames, h = idx nm' := by
  have hproc_eq : ∀ {b : Body String}, (nm, b) ∈ sec8Mod.procs → (b idx).DirectCalls h :=
    fun hmemM => by have hget := hP.sec8.get hmemM; rw [hget, Option.some.injEq] at hbody; rwa [hbody]
  simp only [sec8NoDictModNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · have hd := hproc_eq (by simp [sec8Mod]; rfl)
    simp only [u3Init, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"idxSetInit", by decide, rfl⟩
  · have hd := hproc_eq (by simp [sec8Mod]; rfl)
    simp only [u3Count, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"idxSetSize", by decide, rfl⟩
  · have hd := hproc_eq (by simp [sec8Mod]; rfl)
    simp only [u3GetActiveId, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"idxSetGet", by decide, rfl⟩
  · have hd := hproc_eq (by simp [sec8Mod]; rfl)
    simp only [u3CopyActiveIds, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"idxSetCopy", by decide, rfl⟩
  · have hd := hproc_eq (by simp [sec8Mod]; rfl); simp [subColWriteHeader, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [sec8Mod]; rfl); simp [subColGet, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [sec8Mod]; rfl); simp [subColOtherEnd, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [sec8Mod]; rfl); simp [subColCheckEnds, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [sec8Mod]; rfl); simp [u3WriteHeader, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [sec8Mod]; rfl); simp [u3ReadRec, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [sec8Mod]; rfl); simp [u3ReadOwner, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [sec8Mod]; rfl); simp [u3SlotMatch, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [sec8Mod]; rfl); simp [u3WriteRec, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [sec8Mod]; rfl); simp [u3AllocIdRaw, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [sec8Mod]; rfl); simp [u3PushFreeId, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [sec8Mod]; rfl); simp [u3UpdateSlotColor, Stmt.DirectCalls] at hd

private theorem Sec8Placed.noDict_closed_lib {dp : RDictProcs} {p : Program} {idx : String → ℕ}
    (hP : Sec8Placed dp p idx) {nm : String} {body : Stmt} {h : ℕ}
    (hnm : nm ∈ sec8NoDictLibNames) (hbody : p.procs[idx nm]? = some body)
    (hdir : body.DirectCalls h) :
    ∃ nm' ∈ sec8NoDictNames, h = idx nm' := by
  have hdll : ∀ {b : Body String}, (nm, b) ∈ dllMod.procs → (b idx).DirectCalls h :=
    fun hmemM => by have hget := hP.dll.get hmemM; rw [hget, Option.some.injEq] at hbody; rwa [hbody]
  have his : ∀ {b : Body String}, (nm, b) ∈ idxSetMod.procs → (b idx).DirectCalls h :=
    fun hmemM => by have hget := hP.idxSet.get hmemM; rw [hget, Option.some.injEq] at hbody; rwa [hbody]
  simp only [sec8NoDictLibNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · have hd := hdll (by simp [dllMod]; rfl); simp [arrZero, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hdll (by simp [dllMod]; rfl); simp [dllPrepend, Stmt.DirectCalls] at hd
  · have hd := hdll (by simp [dllMod]; rfl); simp [dllUnlink, Stmt.DirectCalls] at hd
  · have hd := hdll (by simp [dllMod]; rfl); simp [dllCopy, Stmt.DirectCalls] at hd
  · have hd := his (by simp [idxSetMod]; rfl); simp [idxSetInit, Stmt.DirectCalls] at hd
  · have hd := his (by simp [idxSetMod]; rfl); simp [idxSetNew, Stmt.DirectCalls] at hd
  · have hd := his (by simp [idxSetMod]; rfl); simp [idxSetSize, Stmt.DirectCalls] at hd
  · have hd := his (by simp [idxSetMod]; rfl); simp [idxSetCap, Stmt.DirectCalls] at hd
  · have hd := his (by simp [idxSetMod]; rfl); simp [idxSetGet, Stmt.DirectCalls] at hd
  · have hd := his (by simp [idxSetMod]; rfl); simp [idxSetMem, Stmt.DirectCalls] at hd
  · have hd := his (by simp [idxSetMod]; rfl); simp [idxSetInsert, Stmt.DirectCalls] at hd
  · have hd := his (by simp [idxSetMod]; rfl); simp [idxSetDelete, Stmt.DirectCalls] at hd
  · have hd := his (by simp [idxSetMod]; rfl); simp [idxSetCopy, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := his (by simp [idxSetMod]; rfl); simp [idxSetFillAll, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := his (by simp [idxSetMod]; rfl); simp [idxSetClear, forRange, forUp, Stmt.DirectCalls] at hd

private theorem sec8NoDictNames_subset_core :
    ∀ nm ∈ sec8NoDictNames, nm ∈ linkNames sec8CoreMods := by
  decide

private theorem Sec8Placed.noOracle_of_noDict {w : ℕ} {dp : RDictProcs} {p : Program}
    {idx : String → ℕ} (hP : Sec8Placed dp p idx) (isPriv : ℕ → Bool)
    {nm : String} (hnm : nm ∈ sec8NoDictNames) :
    p.NoOracle (rdictOracle w dp isPriv) (idx nm) := by
  let S : ℕ → Prop := fun f => ∃ nm' ∈ sec8NoDictNames, f = idx nm'
  have hS_none : ∀ f, S f → (rdictOracle w dp isPriv).call f = none := by
    rintro f ⟨nm', hnm', rfl⟩
    exact rdictOracle_call_of_not_isHash (hP.notHash nm' (sec8NoDictNames_subset_core nm' hnm'))
  have hS_closed : ∀ g body h, S g → p.procs[g]? = some body → body.DirectCalls h → S h := by
    rintro g body h ⟨nm', hnm', rfl⟩ hbody hdir
    simp only [sec8NoDictNames, List.mem_append] at hnm'
    rcases hnm' with hmod | hlib
    · exact hP.noDict_closed_mod hmod hbody hdir
    · exact hP.noDict_closed_lib hlib hbody hdir
  exact noOracle_of_closed S hS_none hS_closed ⟨nm, hnm, rfl⟩

private theorem Sec8Placed.sec8_both {dp : RDictProcs} {p : Program} {idx : String → ℕ}
    (hP : Sec8Placed dp p idx) (name : String) (b : Body String)
    (hmem : (name, b) ∈ sec8Mod.procs) :
    dp.isHash (idx name) = false ∧ p.procs[idx name]? = some (b idx) := by
  refine ⟨hP.notHash name ?_, hP.sec8.get hmem⟩
  rw [sec8CoreMods, linkNames, linkProcs_cons, List.map_append, List.mem_append]
  exact Or.inl (List.mem_map.mpr ⟨(name, b), hmem, rfl⟩)

/-! ### Combined specification bundle (`Sec8Specs`) and theorem (`sec8_placed_specs`) -/

/-- Complete specification bundle for every Section 8 data-structure operation under
`rdictOracle w dp isPriv`, parameterized by an arbitrary `dp : RDictProcs` and `isPriv`. -/
structure Sec8Specs (w : ℕ) (dp : RDictProcs) (p : Program) (idx : String → ℕ)
    (isPriv : ℕ → Bool) : Prop where
  -- Non-oracle closure for lifting `MeetsPriv` operations into `OMeets`
  noOracle : ∀ nm ∈ sec8NoDictNames, p.NoOracle (rdictOracle w dp isPriv) (idx nm)
  -- Item 1: `SubColoringDS` operations
  subColWriteHeader : MeetsPriv w p (idx "subColWriteHeader")
    (subColWriteHeaderSpec.withCost fun _ _ => 65)
  subColGet : MeetsPriv w p (idx "subColGet")
    ((subColGetSpec w).withCost fun _ _ => 30)
  subColOtherEnd : MeetsPriv w p (idx "subColOtherEnd")
    ((subColOtherEndSpec w).withCost fun _ _ => 55)
  subColCheckEnds : MeetsPriv w p (idx "subColCheckEnds")
    ((subColCheckEndsSpec w).withCost fun _ _ => 65)
  subColEdgeOfColor : OMeets (rdictOracle w dp isPriv) w p (idx "subColEdgeOfColor")
    ((subColEdgeOfColorSpec w).withCost fun _ _ => 45)
  subColUncolorEdge : OMeets (rdictOracle w dp isPriv) w p (idx "subColUncolorEdge")
    ((subColUncolorEdgeSpec w).withCost fun _ _ => 160)
  subColColorEdge : OMeets (rdictOracle w dp isPriv) w p (idx "subColColorEdge")
    ((subColColorEdgeSpec w).withCost fun _ _ => 165)
  subColSet : OMeets (rdictOracle w dp isPriv) w p (idx "subColSet")
    ((subColSetSpec w).withCost fun _ _ => 400)
  subColInit : OMeets (rdictOracle w dp isPriv) w p (idx "subColInit")
    ((subColInitSpec w).withCost fun x _ => 130 * x.1.m + 65)
  subColClear : OMeets (rdictOracle w dp isPriv) w p (idx "subColClear")
    ((subColClearSpec w).withCost fun x _ => 150 * x.1.m + 260)
  -- Item 2: Alternating-path walk, traverse, and flip on `SubColoringDS`
  subAltPathWalk : OMeets (rdictOracle w dp isPriv) w p (idx "subAltPathWalk")
    ((subAltPathWalkSpec w).withCost fun x _ =>
      let (cfg, G, χ, x0, a, b, _, _) := x
      150 * (G.maxAltPath cfg.μ χ a b x0).length + 180)
  subAltPathTraverse : OMeets (rdictOracle w dp isPriv) w p (idx "subAltPathTraverse")
    ((subAltPathTraverseSpec w).withCost fun x _ =>
      let (cfg, G, χ, x0, a, b, cap, _, _) := x
      160 * min (G.maxAltPath cfg.μ χ a b x0).length cap + 200)
  subAltPathFlip : OMeets (rdictOracle w dp isPriv) w p (idx "subAltPathFlip")
    ((subAltPathFlipSpec w).withCost fun x _ =>
      let (cfg, G, χ, x0, a, b, _, _) := x
      950 * (G.maxAltPath cfg.μ χ a b x0).length + 650)
  subAltPathFlipBuf : OMeets (rdictOracle w dp isPriv) w p (idx "subAltPathFlipBuf")
    ((subAltPathFlipBufSpec w).withCost fun x _ => 950 * x.2.2.2.2.1.length + 180)
  -- Item 3: `UFan3DS` operations
  u3WriteHeader : MeetsPriv w p (idx "u3WriteHeader")
    (u3WriteHeaderSpec.withCost fun _ _ => 80)
  u3Init : MeetsPriv w p (idx "u3Init")
    ((u3InitSpec w).withCost fun _ _ => 45)
  u3Count : MeetsPriv w p (idx "u3Count")
    ((u3CountSpec w).withCost fun _ _ => 35)
  u3GetActiveId : MeetsPriv w p (idx "u3GetActiveId")
    ((u3GetActiveIdSpec w).withCost fun _ _ => 40)
  u3CopyActiveIds : MeetsPriv w p (idx "u3CopyActiveIds")
    ((u3CopyActiveIdsSpec w).withCost fun x _ => 30 * x.2.2.1.card + 55)
  u3ReadRec : MeetsPriv w p (idx "u3ReadRec")
    ((u3ReadRecSpec w).withCost fun _ _ => 135)
  u3ReadOwner : MeetsPriv w p (idx "u3ReadOwner")
    ((u3ReadOwnerSpec w).withCost fun _ _ => 30)
  u3SlotMatch : MeetsPriv w p (idx "u3SlotMatch")
    ((u3SlotMatchSpec w).withCost fun _ _ => 185)
  u3FindUFan : OMeets (rdictOracle w dp isPriv) w p (idx "u3FindUFan")
    ((u3FindUFanSpec w).withCost fun _ _ => 55)
  u3CheckValid : OMeets (rdictOracle w dp isPriv) w p (idx "u3CheckValid")
    ((u3CheckValidSpec w).withCost fun _ _ => 540)
  u3Insert : OMeets (rdictOracle w dp isPriv) w p (idx "u3Insert")
    ((u3InsertSpec w).withCost fun _ _ => 1350)
  u3DeleteById : OMeets (rdictOracle w dp isPriv) w p (idx "u3DeleteById")
    ((u3DeleteByIdSpec w).withCost fun _ _ => 420)
  u3Delete : OMeets (rdictOracle w dp isPriv) w p (idx "u3Delete")
    ((u3DeleteSpec w).withCost fun _ _ => 720)
  u3SetColorAt : OMeets (rdictOracle w dp isPriv) w p (idx "u3SetColorAt")
    ((u3SetColorAtSpec w).withCost fun _ _ => 240)
  u3SwapColorsAt : OMeets (rdictOracle w dp isPriv) w p (idx "u3SwapColorsAt")
    ((u3SwapColorsAtSpec w).withCost fun _ _ => 480)
  u3Clear : OMeets (rdictOracle w dp isPriv) w p (idx "u3Clear")
    ((u3ClearSpec w).withCost fun x _ => 480 * x.1.m + 450)
  -- Item 4: Algorithm 1 (`Flip-Path`) on `SubColoringDS * UFan3DS`
  flipPath3 : OMeets (rdictOracle w dp isPriv) w p (idx "flipPath3")
    ((flipPath3Spec w).withCost fun x _ =>
      let (cCfg, _, G, χ, _, _, x0, a, b, _, _) := x
      950 * (G.maxAltPath cCfg.μ χ a b x0).length + 1680)
  flipPathBuf3 : OMeets (rdictOracle w dp isPriv) w p (idx "flipPathBuf3")
    ((flipPathBuf3Spec w).withCost fun x _ => 950 * x.2.2.2.2.2.2.2.1.length + 1200)

/-- **Combined Section 8 specification theorem**: in any host program `p` satisfying
`Sec8Placed dp p idx`, every Section 8 data-structure operation meets its specification under
`rdictOracle w dp isPriv`, for arbitrary `dp : RDictProcs` (including any `dp.colorBound` and
`dp.keyBound`) and arbitrary `isPriv : ℕ → Bool`, whenever `15 < 2 ^ w`. -/
theorem sec8_placed_specs {w : ℕ} (hw : 15 < 2 ^ w) {dp : RDictProcs} {p : Program}
    {idx : String → ℕ} (hP : Sec8Placed dp p idx) (isPriv : ℕ → Bool) :
    Sec8Specs w dp p idx isPriv := by
  have hdp : dp.Distinct := hP.rdictDistinct
  have hnoO : ∀ nm ∈ sec8NoDictNames, p.NoOracle (rdictOracle w dp isPriv) (idx nm) :=
    fun nm hnm => hP.noOracle_of_noDict isPriv hnm
  -- Library `MeetsPriv` specs (`dllMod` + `idxSetMod`)
  have hArrZero : MeetsPriv w p (idx "ds9ArrZero")
      (arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14) :=
    arrZero_meetsPriv (by omega)
      (hP.dll.get (show ("ds9ArrZero", fun _ => arrZero) ∈ dllMod.procs by simp [dllMod]))
  have hIdxInit : MeetsPriv w p (idx "idxSetInit")
      (idxSetInitSpec.withCost fun _ _ => 12) :=
    idxSetInit_meetsPriv
      (hP.idxSet.get (show ("idxSetInit", fun _ => idxSetInit) ∈ idxSetMod.procs by simp [idxSetMod]))
  have hIdxSize : MeetsPriv w p (idx "idxSetSize")
      (idxSetSizeSpec.withCost fun _ _ => 10) :=
    idxSetSize_meetsPriv
      (hP.idxSet.get (show ("idxSetSize", fun _ => idxSetSize) ∈ idxSetMod.procs by simp [idxSetMod]))
  have hIdxGet : MeetsPriv w p (idx "idxSetGet")
      (idxSetGetSpec.withCost fun _ _ => 14) :=
    idxSetGet_meetsPriv
      (hP.idxSet.get (show ("idxSetGet", fun _ => idxSetGet) ∈ idxSetMod.procs by simp [idxSetMod]))
  have hIdxIns : MeetsPriv w p (idx "idxSetInsert")
      (idxSetInsertSpec.withCost fun _ _ => 55) :=
    idxSetInsert_meetsPriv
      (hP.idxSet.get (show ("idxSetInsert", fun _ => idxSetInsert) ∈ idxSetMod.procs by simp [idxSetMod]))
  have hIdxDel : MeetsPriv w p (idx "idxSetDelete")
      (idxSetDeleteSpec.withCost fun _ _ => 100) :=
    idxSetDelete_meetsPriv
      (hP.idxSet.get (show ("idxSetDelete", fun _ => idxSetDelete) ∈ idxSetMod.procs by simp [idxSetMod]))
  have hIdxCopy : MeetsPriv w p (idx "idxSetCopy")
      (idxSetCopySpec.withCost fun x _ => 30 * x.2.1.card + 25) :=
    idxSetCopy_meetsPriv
      (hP.idxSet.get (show ("idxSetCopy", fun _ => idxSetCopy) ∈ idxSetMod.procs by simp [idxSetMod]))
  have hIdxClear : MeetsPriv w p (idx "idxSetClear")
      (idxSetClearSpec.withCost fun x _ => 55 * x.2.card + 45) :=
    idxSetClear_meetsPriv
      (hP.idxSet.get (show ("idxSetClear", fun _ => idxSetClear) ∈ idxSetMod.procs by simp [idxSetMod]))
  -- Tier 4: zero-callee leaves (`MeetsPriv`)
  have hSubColWriteHdr := subColWriteHeader_meetsPriv (w := w) (by omega)
    (hP.sec8.get (show ("subColWriteHeader", fun _ => subColWriteHeader) ∈ sec8Mod.procs by simp [sec8Mod]))
  have hSubColGet := subColGet_meetsPriv (w := w) (by omega)
    (hP.sec8.get (show ("subColGet", fun _ => subColGet) ∈ sec8Mod.procs by simp [sec8Mod]))
  have hSubColOtherEnd := subColOtherEnd_meetsPriv (w := w) (by omega)
    (hP.sec8.get (show ("subColOtherEnd", fun _ => subColOtherEnd) ∈ sec8Mod.procs by simp [sec8Mod]))
  have hSubColCheckEnds := subColCheckEnds_meetsPriv (w := w) (by omega)
    (hP.sec8.get (show ("subColCheckEnds", fun _ => subColCheckEnds) ∈ sec8Mod.procs by simp [sec8Mod]))
  have hU3WriteHdr := u3WriteHeader_meetsPriv (w := w) (by omega)
    (hP.sec8.get (show ("u3WriteHeader", fun _ => u3WriteHeader) ∈ sec8Mod.procs by simp [sec8Mod]))
  have hU3ReadRec := u3ReadRec_meetsPriv (w := w) (by omega)
    (hP.sec8.get (show ("u3ReadRec", fun _ => u3ReadRec) ∈ sec8Mod.procs by simp [sec8Mod]))
  have hU3ReadOwner := u3ReadOwner_meetsPriv (w := w) (by omega)
    (hP.sec8.get (show ("u3ReadOwner", fun _ => u3ReadOwner) ∈ sec8Mod.procs by simp [sec8Mod]))
  have hU3SlotMatch := u3SlotMatch_meetsPriv (w := w) (by omega)
    (hP.sec8.get (show ("u3SlotMatch", fun _ => u3SlotMatch) ∈ sec8Mod.procs by simp [sec8Mod]))
  have hU3WriteRec := u3WriteRec_meetsPriv (w := w) (by omega)
    (hP.sec8.get (show ("u3WriteRec", fun _ => u3WriteRec) ∈ sec8Mod.procs by simp [sec8Mod]))
  have hU3AllocIdRaw := u3AllocIdRaw_meetsPriv (w := w) (by omega)
    (hP.sec8.get (show ("u3AllocIdRaw", fun _ => u3AllocIdRaw) ∈ sec8Mod.procs by simp [sec8Mod]))
  have hU3PushFreeId := u3PushFreeId_meetsPriv (w := w) (by omega)
    (hP.sec8.get (show ("u3PushFreeId", fun _ => u3PushFreeId) ∈ sec8Mod.procs by simp [sec8Mod]))
  have hU3UpdateSlotColor := u3UpdateSlotColor_meetsPriv (w := w) (by omega)
    (hP.sec8.get (show ("u3UpdateSlotColor", fun _ => u3UpdateSlotColor) ∈ sec8Mod.procs by simp [sec8Mod]))
  -- Non-dictionary `UFan3DS` wrappers (`MeetsPriv`)
  have hU3Init := u3Init_meetsPriv (w := w) (by omega)
    (hP.sec8.get (show ("u3Init", fun idx => u3Init (idx "idxSetInit")) ∈ sec8Mod.procs by simp [sec8Mod])) hIdxInit
  have hU3Count := u3Count_meetsPriv (w := w) (by omega)
    (hP.sec8.get (show ("u3Count", fun idx => u3Count (idx "idxSetSize")) ∈ sec8Mod.procs by simp [sec8Mod])) hIdxSize
  have hU3GetActiveId := u3GetActiveId_meetsPriv (w := w) (by omega)
    (hP.sec8.get (show ("u3GetActiveId", fun idx => u3GetActiveId (idx "idxSetGet")) ∈ sec8Mod.procs by simp [sec8Mod])) hIdxGet
  have hU3CopyActiveIds := u3CopyActiveIds_meetsPriv (w := w) (by omega)
    (hP.sec8.get (show ("u3CopyActiveIds", fun idx => u3CopyActiveIds (idx "idxSetCopy")) ∈ sec8Mod.procs by simp [sec8Mod])) hIdxCopy
  -- Tier 3: `SubColoringDS` oracle procedures
  have hEocP := hP.sec8_both "subColEdgeOfColor" _ (by simp [sec8Mod]; rfl)
  have hSubColEdgeOfColor := subColEdgeOfColor_omeets (w := w) hdp (by omega) hEocP.1
    (by simpa only [← hP.fLookup_eq] using hEocP.2) isPriv
  have hUncP := hP.sec8_both "subColUncolorEdge" _ (by simp [sec8Mod]; rfl)
  have hSubColUncolorEdge := subColUncolorEdge_omeets (w := w) hdp (by omega) hUncP.1
    (by simpa only [← hP.fDelete_eq] using hUncP.2) isPriv
  have hColP := hP.sec8_both "subColColorEdge" _ (by simp [sec8Mod]; rfl)
  have hSubColColorEdge := subColColorEdge_omeets (w := w) hdp (by omega) hColP.1
    (by simpa only [← hP.fInsert_eq] using hColP.2) isPriv
  have hSetP := hP.sec8_both "subColSet" _ (by simp [sec8Mod]; rfl)
  have hSubColSet := subColSet_omeets (w := w) (dp := dp) hSetP.1 hSetP.2 isPriv
    (hSubColGet.toOracle (hnoO "subColGet" (by decide)))
    hSubColUncolorEdge hSubColColorEdge
  have hInitP := hP.sec8_both "subColInit" _ (by simp [sec8Mod]; rfl)
  have hSubColInit := subColInit_omeets (w := w) hdp (by omega) hInitP.1
    (by simpa only [← hP.fInsert_eq] using hInitP.2) isPriv
  have hClearP := hP.sec8_both "subColClear" _ (by simp [sec8Mod]; rfl)
  have hSubColClear := subColClear_omeets (w := w) hdp (by omega) hClearP.1
    (by simpa only [← hP.fDelete_eq] using hClearP.2) isPriv
    (hArrZero.toOracle (hnoO "ds9ArrZero" (by decide)))
  -- Tier 2: Alternating paths & `UFan3DS` oracle procedures
  have hWalkP := hP.sec8_both "subAltPathWalk" _ (by simp [sec8Mod]; rfl)
  have hSubAltPathWalk := subAltPathWalk_omeets (w := w) (dp := dp) hw hWalkP.1 hWalkP.2 isPriv
    hSubColEdgeOfColor (hSubColOtherEnd.toOracle (hnoO "subColOtherEnd" (by decide)))
  have hTravP := hP.sec8_both "subAltPathTraverse" _ (by simp [sec8Mod]; rfl)
  have hSubAltPathTraverse := subAltPathTraverse_omeets (w := w) (dp := dp) hw hTravP.1 hTravP.2 isPriv
    hSubColEdgeOfColor (hSubColOtherEnd.toOracle (hnoO "subColOtherEnd" (by decide)))
  have hFlipP := hP.sec8_both "subAltPathFlip" _ (by simp [sec8Mod]; rfl)
  have hSubAltPathFlip := subAltPathFlip_omeets (w := w) (dp := dp) hw hFlipP.1 hFlipP.2 isPriv
    hSubColEdgeOfColor (hSubColOtherEnd.toOracle (hnoO "subColOtherEnd" (by decide))) hSubColSet
  have hFlipBufP := hP.sec8_both "subAltPathFlipBuf" _ (by simp [sec8Mod]; rfl)
  have hSubAltPathFlipBuf := subAltPathFlipBuf_omeets (w := w) (dp := dp) hw hFlipBufP.1 hFlipBufP.2 isPriv
    (hSubColGet.toOracle (hnoO "subColGet" (by decide))) hSubColSet
  have hFindP := hP.sec8_both "u3FindUFan" _ (by simp [sec8Mod]; rfl)
  have hU3FindUFan := u3FindUFan_omeets (w := w) hdp (by omega) hFindP.1
    (by simpa only [← hP.fLookup_eq] using hFindP.2) isPriv
  have hCheckP := hP.sec8_both "u3CheckValid" _ (by simp [sec8Mod]; rfl)
  have hU3CheckValid := u3CheckValid_omeets (w := w) (dp := dp) (by omega) hCheckP.1 hCheckP.2 isPriv
    (hSubColCheckEnds.toOracle (hnoO "subColCheckEnds" (by decide)))
    (hSubColGet.toOracle (hnoO "subColGet" (by decide)))
    hSubColEdgeOfColor
  have hInsCommP := hP.sec8_both "u3InsertCommit" _ (by simp [sec8Mod]; rfl)
  have hU3InsertCommit := u3InsertCommit_omeets (w := w) hdp (by omega) hInsCommP.1
    (by simpa only [← hP.fInsert_eq] using hInsCommP.2) isPriv
    (hU3AllocIdRaw.toOracle (hnoO "u3AllocIdRaw" (by decide)))
    (hU3WriteRec.toOracle (hnoO "u3WriteRec" (by decide)))
    (hIdxIns.toOracle (hnoO "idxSetInsert" (by decide)))
  have hDelIdP := hP.sec8_both "u3DeleteById" _ (by simp [sec8Mod]; rfl)
  have hU3DeleteById := u3DeleteById_omeets (w := w) hdp (by omega) hDelIdP.1
    (by simpa only [← hP.fDelete_eq] using hDelIdP.2) isPriv
    (hU3WriteRec.toOracle (hnoO "u3WriteRec" (by decide)))
    (hU3PushFreeId.toOracle (hnoO "u3PushFreeId" (by decide)))
    (hIdxDel.toOracle (hnoO "idxSetDelete" (by decide)))
  have hClearDictP := hP.sec8_both "u3ClearDict" _ (by simp [sec8Mod]; rfl)
  have hU3ClearDict := u3ClearDict_omeets (w := w) hdp (by omega) hClearDictP.1
    (by simpa only [← hP.fDelete_eq] using hClearDictP.2) isPriv
  have hSetColP := hP.sec8_both "u3SetColorAt" _ (by simp [sec8Mod]; rfl)
  have hU3SetColorAt := u3SetColorAt_omeets (w := w) hdp (by omega) hSetColP.1
    (by simpa only [← hP.fDelete_eq, ← hP.fInsert_eq] using hSetColP.2) isPriv
    (hU3UpdateSlotColor.toOracle (hnoO "u3UpdateSlotColor" (by decide)))
  have hSwapColP := hP.sec8_both "u3SwapColorsAt" _ (by simp [sec8Mod]; rfl)
  have hU3SwapColorsAt := u3SwapColorsAt_omeets (w := w) hdp (by omega) hSwapColP.1
    (by simpa only [← hP.fLookup_eq, ← hP.fDelete_eq, ← hP.fInsert_eq] using hSwapColP.2) isPriv
    (hU3UpdateSlotColor.toOracle (hnoO "u3UpdateSlotColor" (by decide)))
  -- Tier 1: Top-level `UFan3DS` composites & Algorithm 1 (`Flip-Path`)
  have hInsP := hP.sec8_both "u3Insert" _ (by simp [sec8Mod]; rfl)
  have hU3Insert := u3Insert_omeets (w := w) (dp := dp) hInsP.1 hInsP.2 isPriv
    hU3CheckValid
    (hU3ReadOwner.toOracle (hnoO "u3ReadOwner" (by decide)))
    (hU3SlotMatch.toOracle (hnoO "u3SlotMatch" (by decide)))
    hU3FindUFan hU3InsertCommit
  have hDelP := hP.sec8_both "u3Delete" _ (by simp [sec8Mod]; rfl)
  have hU3Delete := u3Delete_omeets (w := w) (dp := dp) (by omega) hDelP.1 hDelP.2 isPriv
    (hU3ReadOwner.toOracle (hnoO "u3ReadOwner" (by decide)))
    (hU3SlotMatch.toOracle (hnoO "u3SlotMatch" (by decide)))
    hU3DeleteById
  have hU3ClearP := hP.sec8_both "u3Clear" _ (by simp [sec8Mod]; rfl)
  have hU3Clear := u3Clear_omeets (w := w) (dp := dp) (by omega) hU3ClearP.1 hU3ClearP.2 isPriv
    hU3ClearDict
    (hIdxClear.toOracle (hnoO "idxSetClear" (by decide)))
    (hArrZero.toOracle (hnoO "ds9ArrZero" (by decide)))
  have hFP3P := hP.sec8_both "flipPath3" _ (by simp [sec8Mod]; rfl)
  have hFlipPath3 := flipPath3_omeets (w := w) (dp := dp) hFP3P.1 hFP3P.2 isPriv
    hSubAltPathFlip hU3SwapColorsAt
  have hFPB3P := hP.sec8_both "flipPathBuf3" _ (by simp [sec8Mod]; rfl)
  have hFlipPathBuf3 := flipPathBuf3_omeets (w := w) (dp := dp) hFPB3P.1 hFPB3P.2 isPriv
    hSubAltPathFlipBuf hU3SwapColorsAt
  exact {
    noOracle := hnoO
    subColWriteHeader := hSubColWriteHdr
    subColGet := hSubColGet
    subColOtherEnd := hSubColOtherEnd
    subColCheckEnds := hSubColCheckEnds
    subColEdgeOfColor := hSubColEdgeOfColor
    subColUncolorEdge := hSubColUncolorEdge
    subColColorEdge := hSubColColorEdge
    subColSet := hSubColSet
    subColInit := hSubColInit
    subColClear := hSubColClear
    subAltPathWalk := hSubAltPathWalk
    subAltPathTraverse := hSubAltPathTraverse
    subAltPathFlip := hSubAltPathFlip
    subAltPathFlipBuf := hSubAltPathFlipBuf
    u3WriteHeader := hU3WriteHdr
    u3Init := hU3Init
    u3Count := hU3Count
    u3GetActiveId := hU3GetActiveId
    u3CopyActiveIds := hU3CopyActiveIds
    u3ReadRec := hU3ReadRec
    u3ReadOwner := hU3ReadOwner
    u3SlotMatch := hU3SlotMatch
    u3FindUFan := hU3FindUFan
    u3CheckValid := hU3CheckValid
    u3Insert := hU3Insert
    u3DeleteById := hU3DeleteById
    u3Delete := hU3Delete
    u3SetColorAt := hU3SetColorAt
    u3SwapColorsAt := hU3SwapColorsAt
    u3Clear := hU3Clear
    flipPath3 := hFlipPath3
    flipPathBuf3 := hFlipPathBuf3
  }

/-- Non-vacuous concrete instantiation: the standalone linked program `sec8Prog` satisfies
`Sec8Specs w (sec8RDictProcs memSize kMin colorBound keyBound) sec8Prog sec8Idx isPriv` for every
word size `w` with `15 < 2 ^ w`, every private region `isPriv : ℕ → Bool`, and arbitrary
dictionary parameters `memSize`, `kMin`, `colorBound` (`none` or `some κB`), and `keyBound`
(`none` or `some B`). -/
theorem sec8Prog_specs {w : ℕ} (hw : 15 < 2 ^ w) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    Sec8Specs w (sec8RDictProcs memSize kMin colorBound keyBound) sec8Prog sec8Idx isPriv :=
  sec8_placed_specs hw (sec8Prog_placed memSize kMin colorBound keyBound) isPriv

end VizingDet.Sec8
