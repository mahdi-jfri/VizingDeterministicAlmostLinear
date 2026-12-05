module

public import VizingDet.DS.Dict.Combine
public import WordRAM.Module
public import WordRAM.Space

/-!
# Deterministic dictionary module (`detDictMod`) and `RDictProcs` bundle

Packages the five deterministic dictionary procedures (`detDictInit`, `detDictLookup`,
`detDictInsert`, `detDictDelete`, `detDictClear`) together with `VizingDet.BST.bstMod` into a
single non-recursive, `rand`-free module `detDictMod : Module String` (20 procedures total),
ordered strictly callers-before-callees.

The five dictionary entry points use the exact procedure names expected by `Vizing.DS9.ds9DetMod`
and `Vizing.DS9.rdictProcsOfIdx` (`"rdictInit"`, `"rdictLookup"`, `"rdictInsert"`, `"rdictDelete"`,
`"rdictClear"`), so `detDictMod` is a drop-in replacement for `rdictStubMod` / `rdictMod` in any
program linked with `Vizing.DS9.ds9CoreMods`.

## Summary of public dictionary procedures

| Name | Procedure | Cost (`Meets` / `Oracle.priv`) | Asymptotic (`MeetsO`) |
| --- | --- | --- | --- |
| `"rdictInit"` | `detDictInit` | `detDictInitCost = 50` | `O(1)` |
| `"rdictLookup"` | `detDictLookup` | `230 * (Nat.log 2 (κ + 1) + 1)` | `O(log (κ + 1) + 1)` |
| `"rdictInsert"` | `detDictInsert` | `4390 * (Nat.log 2 (κ + 1) + 1)` | `O(log (κ + 1) + 1)` |
| `"rdictDelete"` | `detDictDelete` | `3502 * (Nat.log 2 (κ + 1) + 1)` | `O(log (κ + 1) + 1)` |
| `"rdictClear"` | `detDictClear` | `detDictClearCost = 10` | `O(1)` |

Private memory size: `detDictMemSize K = 4 + 3 * K + 5 * (K / 2)` words, with `kMin = 2`,
optional `colorBound = some κ`, and optional `keyBound = some B` (`detDictRDictProcs idx (some κ)
(some B)` is definitionally equal to `Vizing.DS9.rdictProcsOfIdx idx detDictMemSize 2 (some κ)
(some B)`).

## Assembly interface (`detDictMod_combine_entry`) and `derec_linear_explicit`

`detDictMod_combine_entry` takes a deterministic program `p` placing `detDictMod` and an `OMeets`
entry judgment for procedure `0` against `rdictOracle w (detDictRDictProcs idx (some κ) (some B))
isPriv` with cost `T_A`, and produces for **every** `ω : ℕ → Bool` an output `out` and step count
`cost` such that `RunsTo w p input ω out cost`, `∃ ds', Good input ds₀ out ds'`, and
`cost ≤ T_A input + 8782 * (T_A input + 1) * (Nat.log 2 (κ + 1) + 1)`.

To remove guarded recursion at word size `w := linearWordSize c input`:
* Since `detDictMod_isNonRecursive` places `detDictMod` in strict caller-before-callee order,
  linking it at the end of a guarded program preserves `p.IsGuarded`.
* With `E y k := (∃ ds', Good input ds₀ y ds') ∧ k ≤ T_A input + 8782 * (T_A input + 1) *
  (Nat.log 2 (κ + 1) + 1)`, the pointwise `∀ ω` guarantee gives
  `coins {ω | ∃ y k, RunsTo w p input ω y k ∧ E y k} = 1`, so `Vizing.derec_linear_explicit`
  yields `coins`-measure `1` (hence existence of a witness `ω₀`) for
  `RunsTo (linearWordSize (c + 1) input) (compileHost p) input ω₀ y cost'` with
  `cost' ≤ A * k + B * (input.length + y.length) + C`. Because `compileHost p` is deterministic
  when `p.IsDeterministic`, that witness transfers to every `ω` (or one can transport `RunsTo`
  pointwise via `WordRAM.Derec.compileHost_runsTo` / `WordRAM.derec_runsTo` without `coins`).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.BST

namespace VizingDet.Dict

/-! ### Modules and `RDictProcs` binding -/

/-- Module containing the five deterministic dictionary entry procedures (`"rdictInit"`,
`"rdictLookup"`, `"rdictInsert"`, `"rdictDelete"`, `"rdictClear"`), calling into `bstMod`. -/
def detDictProcsMod : Module String := ⟨[
  ("rdictInit",   fun idx => detDictInit (idx "bstPoolInit")),
  ("rdictLookup", fun idx => detDictLookup (idx "bstFind")),
  ("rdictInsert", fun idx => detDictInsert (idx "bstInsert")),
  ("rdictDelete", fun idx => detDictDelete (idx "bstDelete")),
  ("rdictClear",  fun _   => detDictClear)
]⟩

/-- Complete deterministic dictionary module: the five `"rdict*"` entry procedures followed by the
15 AVL BST procedures of `bstMod`, in strict caller-before-callee order. -/
def detDictMod : Module String := ⟨detDictProcsMod.procs ++ bstMod.procs⟩

/-- `RDictProcs` descriptor bound to the indices of `detDictMod`, with `memSize := detDictMemSize`,
`kMin := 2`, optional `colorBound`, and optional `keyBound`. Definitionally equal to
`Vizing.DS9.rdictProcsOfIdx idx detDictMemSize 2 colorBound keyBound`. -/
def detDictRDictProcs (idx : String → ℕ)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) : RDictProcs where
  fInit := idx "rdictInit"
  fLookup := idx "rdictLookup"
  fInsert := idx "rdictInsert"
  fDelete := idx "rdictDelete"
  fClear := idx "rdictClear"
  memSize := detDictMemSize
  kMin := 2
  colorBound := colorBound
  keyBound := keyBound

@[simp] theorem detDictRDictProcs_memSize (idx : String → ℕ)
    (colorBound keyBound : Option ℕ) :
    (detDictRDictProcs idx colorBound keyBound).memSize = detDictMemSize := rfl

@[simp] theorem detDictRDictProcs_kMin (idx : String → ℕ)
    (colorBound keyBound : Option ℕ) :
    (detDictRDictProcs idx colorBound keyBound).kMin = 2 := rfl

@[simp] theorem detDictRDictProcs_colorBound (idx : String → ℕ)
    (colorBound keyBound : Option ℕ) :
    (detDictRDictProcs idx colorBound keyBound).colorBound = colorBound := rfl

@[simp] theorem detDictRDictProcs_keyBound (idx : String → ℕ)
    (colorBound keyBound : Option ℕ) :
    (detDictRDictProcs idx colorBound keyBound).keyBound = keyBound := rfl

/-! ### Determinism, distinct names, and native non-recursion -/

theorem detDictProcsMod_noRand : detDictProcsMod.NoRand := by
  unfold detDictProcsMod
  wram_no_rand

theorem detDictMod_noRand : detDictMod.NoRand := by
  intro q hq idx
  simp only [detDictMod, List.mem_append] at hq
  rcases hq with h1 | h2
  · exact detDictProcsMod_noRand q h1 idx
  · exact bstMod_noRand q h2 idx

theorem detDictMod_isDeterministic : (link [detDictMod]).IsDeterministic :=
  link_isDeterministic fun m hm => by
    simp only [List.mem_singleton] at hm
    subst hm
    exact detDictMod_noRand

theorem detDictMod_names_nodup : (linkNames [detDictMod]).Nodup :=
  nodup_of_check (by decide)

private def callsAbove (k : ℕ) : Stmt → Bool
  | .call _ g _ => decide (k < g)
  | .seq s t => callsAbove k s && callsAbove k t
  | .cond _ s t => callsAbove k s && callsAbove k t
  | .loop _ body => callsAbove k body
  | _ => true

private theorem calls_of_callsAbove {k : ℕ} {s : Stmt} (h : callsAbove k s = true) :
    ∀ j, s.Calls j → k < j := by
  induction s with
  | call _ g _ =>
    intro j hj
    simp only [Stmt.Calls] at hj
    subst hj
    simpa [callsAbove] using h
  | seq s t ihs iht =>
    simp only [callsAbove, Bool.and_eq_true] at h
    rintro j (hj | hj)
    · exact ihs h.1 j hj
    · exact iht h.2 j hj
  | cond _ s t ihs iht =>
    simp only [callsAbove, Bool.and_eq_true] at h
    rintro j (hj | hj)
    · exact ihs h.1 j hj
    · exact iht h.2 j hj
  | loop _ body ih => intro j hj; exact ih h j hj
  | _ => intro _ hj; cases hj

/-- Every procedure in `detDictMod` calls only strictly later procedures, so `link [detDictMod]`
is non-recursive (`Program.IsNonRecursive`). -/
theorem detDictMod_isNonRecursive : (link [detDictMod]).IsNonRecursive := by
  have hall : (List.finRange (link [detDictMod]).procs.length).all
      (fun i => callsAbove i.val (link [detDictMod]).procs[i.val]) = true := by decide
  intro i s hs j hcall
  have hi : i < (link [detDictMod]).procs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hs
    cases hs
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hs
  subst hs
  have hmem : (⟨i, hi⟩ : Fin (link [detDictMod]).procs.length) ∈
      List.finRange (link [detDictMod]).procs.length := List.mem_finRange _
  exact calls_of_callsAbove (List.all_eq_true.mp hall ⟨i, hi⟩ hmem) j hcall

private theorem linkIndex_ne_of_ne {ms : List (Module String)}
    {a b : String} (ha : a ∈ linkNames ms) (hb : b ∈ linkNames ms) (hne : a ≠ b) :
    linkIndex ms a ≠ linkIndex ms b := by
  intro heq
  have ha' : (linkNames ms)[(linkNames ms).idxOf a]'(List.idxOf_lt_length_of_mem ha) = a :=
    List.getElem_idxOf _
  have hb' : (linkNames ms)[(linkNames ms).idxOf b]'(List.idxOf_lt_length_of_mem hb) = b :=
    List.getElem_idxOf _
  have heq' : (linkNames ms).idxOf a = (linkNames ms).idxOf b := heq
  exact hne (ha'.symm.trans (by simp only [heq']; exact hb'))

/-- Whenever `detDictMod` appears in a linked module list `ms`, the five dictionary procedure
indices in `detDictRDictProcs (linkIndex ms) colorBound keyBound` are pairwise distinct. -/
theorem detDictRDictProcs_distinct_of_mem {ms : List (Module String)}
    (hmemM : detDictMod ∈ ms)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    (detDictRDictProcs (linkIndex ms) colorBound keyBound).Distinct := by
  have hmem : ∀ s ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"],
      s ∈ linkNames ms := by
    intro s hs
    simp only [linkNames, linkProcs, List.mem_map, List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact ⟨("rdictInit", fun idx => detDictInit (idx "bstPoolInit")),
        ⟨detDictMod, hmemM, by simp [detDictMod, detDictProcsMod]⟩, rfl⟩
    · exact ⟨("rdictLookup", fun idx => detDictLookup (idx "bstFind")),
        ⟨detDictMod, hmemM, by simp [detDictMod, detDictProcsMod]⟩, rfl⟩
    · exact ⟨("rdictInsert", fun idx => detDictInsert (idx "bstInsert")),
        ⟨detDictMod, hmemM, by simp [detDictMod, detDictProcsMod]⟩, rfl⟩
    · exact ⟨("rdictDelete", fun idx => detDictDelete (idx "bstDelete")),
        ⟨detDictMod, hmemM, by simp [detDictMod, detDictProcsMod]⟩, rfl⟩
    · exact ⟨("rdictClear", fun _ => detDictClear),
        ⟨detDictMod, hmemM, by simp [detDictMod, detDictProcsMod]⟩, rfl⟩
  have hne : ∀ a b,
      a ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"] →
      b ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"] →
      a ≠ b → linkIndex ms a ≠ linkIndex ms b :=
    fun a b ha hb hab => linkIndex_ne_of_ne (hmem a ha) (hmem b hb) hab
  dsimp only [RDictProcs.Distinct, detDictRDictProcs]
  exact ⟨hne "rdictInit" "rdictLookup" (by simp) (by simp) (by decide),
    hne "rdictInit" "rdictInsert" (by simp) (by simp) (by decide),
    hne "rdictInit" "rdictDelete" (by simp) (by simp) (by decide),
    hne "rdictInit" "rdictClear" (by simp) (by simp) (by decide),
    hne "rdictLookup" "rdictInsert" (by simp) (by simp) (by decide),
    hne "rdictLookup" "rdictDelete" (by simp) (by simp) (by decide),
    hne "rdictLookup" "rdictClear" (by simp) (by simp) (by decide),
    hne "rdictInsert" "rdictDelete" (by simp) (by simp) (by decide),
    hne "rdictInsert" "rdictClear" (by simp) (by simp) (by decide),
    hne "rdictDelete" "rdictClear" (by simp) (by simp) (by decide)⟩

/-! ### Placement splitting and module theorems (Item 5) -/

theorem detDictMod_placed_split {p : Program} {idx : String → ℕ}
    (hp : detDictMod.Placed p idx) :
    detDictProcsMod.Placed p idx ∧ bstMod.Placed p idx :=
  ⟨fun _ _ hq => hp _ _ (List.mem_append_left _ hq),
   fun _ _ hq => hp _ _ (List.mem_append_right _ hq)⟩

/-- **Single module theorem (`DetDictSpecs` under `Oracle.priv`):**
whenever `detDictMod` is placed in `p` with `5 < 2 ^ w` and distinct dictionary indices, all five
dictionary procedures meet their `Oracle.priv (fun a => !isPriv a)` specifications. -/
theorem detDictMod_specs {w : ℕ} {p : Program} {idx : String → ℕ} {isPriv : ℕ → Bool}
    {colorBound keyBound : Option ℕ}
    (hw : 5 < 2 ^ w) (hp : detDictMod.Placed p idx)
    (hdist : (detDictRDictProcs idx colorBound keyBound).Distinct) :
    DetDictSpecs w p (detDictRDictProcs idx colorBound keyBound) isPriv := by
  obtain ⟨hdict, hbst⟩ := detDictMod_placed_split hp
  obtain ⟨hpi, _, _, hfind, hins, hdel⟩ := bstMod_meetsPriv hw hbst (fun a => !isPriv a)
  exact {
    hDistinct := hdist
    hMemSize := rfl
    hInit := detDictInit_omeets (by omega)
      (hdict.get (n := "rdictInit") (b := fun idx => detDictInit (idx "bstPoolInit"))
        (by simp [detDictProcsMod])) hpi
    hLookup := detDictLookup_omeets (by omega)
      (hdict.get (n := "rdictLookup") (b := fun idx => detDictLookup (idx "bstFind"))
        (by simp [detDictProcsMod])) hfind
    hInsert := detDictInsert_omeets hw
      (hdict.get (n := "rdictInsert") (b := fun idx => detDictInsert (idx "bstInsert"))
        (by simp [detDictProcsMod])) hins
    hDelete := detDictDelete_omeets hw
      (hdict.get (n := "rdictDelete") (b := fun idx => detDictDelete (idx "bstDelete"))
        (by simp [detDictProcsMod])) hdel
    hClear := detDictClear_meetsPriv
      (hdict.get (n := "rdictClear") (b := fun _ => detDictClear)
        (by simp [detDictProcsMod])) (fun a => !isPriv a)
  }

/-- Explicit-cost `Meets` correctness of all five dictionary procedures in `detDictMod`. -/
theorem detDictMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 5 < 2 ^ w)
    (hp : detDictMod.Placed p idx) :
    Meets w p (idx "rdictInit") (detDictInitSpec.withCost fun _ _ => detDictInitCost) ∧
    Meets w p (idx "rdictLookup") ((detDictLookupSpec w).withCost fun x _ => detDictLookupCost x.2.2) ∧
    Meets w p (idx "rdictInsert") (detDictInsertSpec.withCost fun x _ => detDictInsertCost x.2.2) ∧
    Meets w p (idx "rdictDelete") (detDictDeleteSpec.withCost fun x _ => detDictDeleteCost x.2.2) ∧
    Meets w p (idx "rdictClear") (detDictClearSpec.withCost fun _ _ => detDictClearCost) := by
  obtain ⟨hdict, hbst⟩ := detDictMod_placed_split hp
  obtain ⟨hpi, _, _, hfind, hins, hdel⟩ := bstMod_meets hw hbst
  exact ⟨
    detDictInit_meets (by omega)
      (hdict.get (n := "rdictInit") (b := fun idx => detDictInit (idx "bstPoolInit"))
        (by simp [detDictProcsMod])) hpi,
    detDictLookup_meets (by omega)
      (hdict.get (n := "rdictLookup") (b := fun idx => detDictLookup (idx "bstFind"))
        (by simp [detDictProcsMod])) hfind,
    detDictInsert_meets hw
      (hdict.get (n := "rdictInsert") (b := fun idx => detDictInsert (idx "bstInsert"))
        (by simp [detDictProcsMod])) hins,
    detDictDelete_meets hw
      (hdict.get (n := "rdictDelete") (b := fun idx => detDictDelete (idx "bstDelete"))
        (by simp [detDictProcsMod])) hdel,
    detDictClear_meets
      (hdict.get (n := "rdictClear") (b := fun _ => detDictClear)
        (by simp [detDictProcsMod]))⟩

/-- Asymptotic (`MeetsO`) correctness of all five dictionary procedures in `detDictMod`:
`O(1)` for init and clear, and `O(Nat.log 2 (κ + 1) + 1)` for lookup, insert, and delete. -/
theorem detDictMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 5 < 2 ^ w)
    (hp : detDictMod.Placed p idx) :
    MeetsO w p (idx "rdictInit") detDictInitSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "rdictLookup") (detDictLookupSpec w) (fun x _ => Nat.log 2 (x.2.2 + 1) + 1) ∧
    MeetsO w p (idx "rdictInsert") detDictInsertSpec (fun x _ => Nat.log 2 (x.2.2 + 1) + 1) ∧
    MeetsO w p (idx "rdictDelete") detDictDeleteSpec (fun x _ => Nat.log 2 (x.2.2 + 1) + 1) ∧
    MeetsO w p (idx "rdictClear") detDictClearSpec (fun _ _ => 1) := by
  obtain ⟨hI, hL, hIn, hD, hC⟩ := detDictMod_meets hw hp
  exact ⟨
    MeetsO.of_meets hI ⟨detDictInitCost, fun _ => by simp⟩,
    MeetsO.of_meets hL ⟨detDictLookupConst, fun _ => le_rfl⟩,
    MeetsO.of_meets hIn ⟨detDictInsertConst, fun _ => le_rfl⟩,
    MeetsO.of_meets hD ⟨detDictDeleteConst, fun _ => le_rfl⟩,
    MeetsO.of_meets hC ⟨detDictClearCost, fun _ => by simp⟩⟩

/-- Convenience end-to-end combine directly from `detDictMod.Placed p idx` (with explicit
`OpsKeysInCap`, supporting arbitrary `keyBound : Option ℕ`). -/
theorem detDictMod_combine_runsOracle {w κ : ℕ} {p : Program} {idx : String → ℕ}
    {isPriv : ℕ → Bool} {keyBound : Option ℕ}
    (hw : 5 < 2 ^ w) (hdet : p.IsDeterministic)
    (hp : detDictMod.Placed p idx)
    (hdist : (detDictRDictProcs idx (some κ) keyBound).Distinct)
    {input : List ℕ} (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    {ds₀ : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    {ωA : ℕ → Bool} {out : List ℕ} {costA : ℕ} {ops : List (ℕ × List ℕ)}
    (hO : RunsOracle w p (detDictRDictProcs idx (some κ) keyBound).isHash isPriv
      (rdictModel w (detDictRDictProcs idx (some κ) keyBound) isPriv) ds₀ input ωA out costA ops)
    (hNoClear : ∀ c ∈ ops, c.1 ≠ (detDictRDictProcs idx (some κ) keyBound).fClear)
    (hKeys : OpsKeysInCap (detDictRDictProcs idx (some κ) keyBound) ops) :
    ∀ ω : ℕ → Bool, ∃ cost, RunsTo w p input ω out cost ∧
      cost ≤ costA + detDictSeqCost κ ops.length :=
  detDict_combine_runsOracle hdet (detDictMod_specs hw hp hdist) rfl hwords hpriv_in hclosed
    hO hNoClear hKeys

/-- Key-bound `RunsOracle` combine directly from `detDictMod.Placed p idx`: with `keyBound = some B`,
no `OpsKeysInCap` assumption is required. -/
theorem detDictMod_combine_runsOracle_of_keyBound {w κ B : ℕ} {p : Program} {idx : String → ℕ}
    {isPriv : ℕ → Bool}
    (hw : 5 < 2 ^ w) (hdet : p.IsDeterministic)
    (hp : detDictMod.Placed p idx)
    (hdist : (detDictRDictProcs idx (some κ) (some B)).Distinct)
    {input : List ℕ} (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    {ds₀ : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    {ωA : ℕ → Bool} {out : List ℕ} {costA : ℕ} {ops : List (ℕ × List ℕ)}
    (hO : RunsOracle w p (detDictRDictProcs idx (some κ) (some B)).isHash isPriv
      (rdictModel w (detDictRDictProcs idx (some κ) (some B)) isPriv) ds₀ input ωA out costA ops)
    (hNoClear : ∀ c ∈ ops, c.1 ≠ (detDictRDictProcs idx (some κ) (some B)).fClear) :
    ∀ ω : ℕ → Bool, ∃ cost, RunsTo w p input ω out cost ∧
      cost ≤ costA + detDictSeqCost κ ops.length :=
  detDict_combine_runsOracle_of_keyBound hdet (detDictMod_specs hw hp hdist) rfl rfl
    hwords hpriv_in hclosed hO hNoClear

/-- **Final assembly theorem for the deterministic dictionary (`detDictMod`):**
for any deterministic program `p` that places `detDictMod` at `idx` with word size `5 < 2 ^ w`,
setting `dp := detDictRDictProcs idx (some κ) (some B)` (definitionally equal to
`Vizing.DS9.rdictProcsOfIdx idx detDictMemSize 2 (some κ) (some B)`), any `OMeets` entry judgment
for procedure `0` against `rdictOracle w dp isPriv` with oracle cost bound `T_A` and no reachable
`dp.fClear` calls yields a full single-tape WordRAM execution `RunsTo w p input ω out cost` for
**every** `ω : ℕ → Bool`, with a good output `(∃ ds', Good input ds₀ out ds')` and total cost
`cost ≤ T_A input + detDictAssemblyConst * (T_A input + 1) * (Nat.log 2 (κ + 1) + 1)`
(`detDictAssemblyConst = 8782`). -/
theorem detDictMod_combine_entry {w κ B : ℕ} {p : Program} {idx : String → ℕ}
    {isPriv : ℕ → Bool}
    {T_A : List ℕ → ℕ}
    {Good : List ℕ → Vizing.DS9.DictState → List ℕ → Vizing.DS9.DictState → Prop}
    (hw : 5 < 2 ^ w) (hdet : p.IsDeterministic)
    (hp : detDictMod.Placed p idx)
    (hdist : (detDictRDictProcs idx (some κ) (some B)).Distinct)
    (hhash0 : (detDictRDictProcs idx (some κ) (some B)).isHash 0 = false)
    (hmain : OMeets (rdictOracle w (detDictRDictProcs idx (some κ) (some B)) isPriv) w p 0
      (entryOSpec (rdictOracle w (detDictRDictProcs idx (some κ) (some B)) isPriv) w T_A Good))
    {input : List ℕ} (hlen : input.length < 2 ^ w) (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    {ds₀ : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    (hNoClear : ∀ g, p.Reaches 0 g → g ≠ (detDictRDictProcs idx (some κ) (some B)).fClear) :
    ∀ ω : ℕ → Bool, ∃ out cost, RunsTo w p input ω out cost ∧
      (∃ ds', Good input ds₀ out ds') ∧
      cost ≤ T_A input + detDictAssemblyConst * (T_A input + 1) * (Nat.log 2 (κ + 1) + 1) :=
  detDict_combine_omeets_entry_of_keyBound hdet (detDictMod_specs hw hp hdist) rfl rfl
    hhash0 hmain hlen hwords hpriv_in hclosed hNoClear

/-- Structured-input (`entryOSpecFor`) variant of `detDictMod_combine_entry`, supporting a validity
precondition `Valid x ds₀` on structured inputs `x : α` encoded as `enc x` (matching
`Vizing/Sec10Prog/MainProg.lean` and `Vizing/Sec10Prog/Theorem11.lean`). -/
theorem detDictMod_combine_entryFor {α : Type*} {w κ B : ℕ} {p : Program} {idx : String → ℕ}
    {isPriv : ℕ → Bool}
    {enc : α → List ℕ} {Valid : α → Vizing.DS9.DictState → Prop} {T_A : α → ℕ}
    {Good : α → Vizing.DS9.DictState → List ℕ → Vizing.DS9.DictState → Prop}
    (hw : 5 < 2 ^ w) (hdet : p.IsDeterministic)
    (hp : detDictMod.Placed p idx)
    (hdist : (detDictRDictProcs idx (some κ) (some B)).Distinct)
    (hhash0 : (detDictRDictProcs idx (some κ) (some B)).isHash 0 = false)
    (hmain : OMeets (rdictOracle w (detDictRDictProcs idx (some κ) (some B)) isPriv) w p 0
      (entryOSpecFor (rdictOracle w (detDictRDictProcs idx (some κ) (some B)) isPriv) w
        enc Valid T_A Good))
    {x : α} {ds₀ : Vizing.DS9.DictState} (hvalid : Valid x ds₀) (hclosed : ds₀ (3, 0) = none)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    (hpriv_in : ∀ a < (enc x).length, isPriv a = false)
    (hNoClear : ∀ g, p.Reaches 0 g → g ≠ (detDictRDictProcs idx (some κ) (some B)).fClear) :
    ∀ ω : ℕ → Bool, ∃ out cost, RunsTo w p (enc x) ω out cost ∧
      (∃ ds', Good x ds₀ out ds') ∧
      cost ≤ T_A x + detDictAssemblyConst * (T_A x + 1) * (Nat.log 2 (κ + 1) + 1) :=
  detDict_combine_omeets_entryFor_of_keyBound hdet (detDictMod_specs hw hp hdist) rfl rfl
    hhash0 hmain hvalid hclosed hlen hwords hpriv_in hNoClear

/-- Concrete values of the explicit cost constants of the deterministic dictionary. -/
theorem detDict_cost_constants_values :
    detDictInitCost = 50 ∧ detDictLookupConst = 230 ∧ detDictInsertConst = 4390 ∧
    detDictDeleteConst = 3502 ∧ detDictClearCost = 10 ∧ detDictOpConst = 4390 ∧
    detDictAssemblyConst = 8782 := by
  decide

end VizingDet.Dict
