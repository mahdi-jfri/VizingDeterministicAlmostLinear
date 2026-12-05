module

public import VizingDet.DS.BST.PoolInit
public import VizingDet.DS.BST.Find
public import VizingDet.DS.BST.Insert
public import VizingDet.DS.BST.Delete
public import WordRAM.Module
public import WordRAM.Space

/-!
# Balanced binary search tree module (`bstMod`)

Packages all 15 WordRAM procedures of the iterative AVL search tree library into a single module
`bstMod : Module String`, ordered top-down (callers before callees) so that linking it into any
program preserves `Program.IsNonRecursive`.

## Summary of public procedures

All operations require `5 < 2 ^ w` (i.e. `w ≥ 3`) and use zero recursion and zero random bits.
Each node occupies **5 words** `(key, val, left, right, height)`. A pool of capacity `cap` nodes
and path-stack capacity `stackCap` uses `poolRegionSize cap stackCap = 3 + stackCap + 5 * cap`
words (setting `stackCap = 2 * w` suffices for every AVL tree in memory, well below `3 * w`).

| Name | Procedure | Cost (`Meets`) | Asymptotic (`MeetsO`) |
| --- | --- | --- | --- |
| `"bstPoolInit"` | `poolInit(p, stackCap)` | `poolInitCost = 20` | `O(1)` |
| `"bstPoolAlloc"` | `poolAlloc(pool)` | `poolAllocCost = 26` | `O(1)` |
| `"bstPoolFree"` | `poolFree(pool, node)` | `poolFreeCost = 20` | `O(1)` |
| `"bstFind"` | `find(root, k)` | `findConst * (Nat.log 2 (s + 1) + 1)` | `O(log (s + 1) + 1)` |
| `"bstInsert"` | `insert(pool, root, k, v)` | `insertConst * (Nat.log 2 (s + 1) + 1)` | `O(log (s + 1) + 1)` |
| `"bstDelete"` | `delete(pool, root, k)` | `deleteConst * (Nat.log 2 (s + 1) + 1)` | `O(log (s + 1) + 1)` |

## Using a table of roots with one shared pool

Because `treeAssn 0 (fun _ => none) 0 = 1`, a zeroed table of `K` root words
`Assn.table rootsBase K (fun _ => 0)` already owns `∏ i ∈ Finset.range K, treeAssn 0 (fun _ => none) 0`
at zero initialization cost. For any operation on key prefix `i < K`, the caller frames off all
other trees `j ≠ i`, passes `roots[i]` (and `pool` for `insert`/`delete`), and writes the returned
root back to `roots[i]`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace VizingDet.BST

/-- The complete BST module, ordered callers-before-callees so every internal call goes strictly
forward (`i < j`). -/
def bstMod : Module String := ⟨[
  ("bstDelete",         fun idx => delete (idx "bstDeleteFound")),
  ("bstDeleteFound",    fun idx => deleteFound (idx "bstPoolFree") (idx "bstRebalanceUp")
                                     (idx "bstDeleteTwoChild")),
  ("bstDeleteTwoChild", fun idx => deleteTwoChild (idx "bstPoolFree") (idx "bstRebalanceUp")),
  ("bstInsert",         fun idx => insert (idx "bstAllocLeaf") (idx "bstRebalance")
                                     (idx "bstRebalanceUp")),
  ("bstAllocLeaf",      fun idx => allocLeaf (idx "bstPoolAlloc")),
  ("bstFind",           fun _   => find),
  ("bstRebalanceUp",    fun idx => rebalanceUp (idx "bstRebalance")),
  ("bstRebalance",      fun idx => rebalance (idx "bstNodeHt") (idx "bstFixHt")
                                     (idx "bstRotLeft") (idx "bstRotRight")),
  ("bstRotLeft",        fun idx => rotLeft (idx "bstFixHt")),
  ("bstRotRight",       fun idx => rotRight (idx "bstFixHt")),
  ("bstFixHt",          fun idx => fixHt (idx "bstNodeHt")),
  ("bstNodeHt",         fun _   => nodeHt),
  ("bstPoolInit",       fun _   => poolInit),
  ("bstPoolAlloc",      fun _   => poolAlloc),
  ("bstPoolFree",       fun _   => poolFree)
]⟩

/-- None of the procedures in `bstMod` uses `rand`. -/
theorem bstMod_noRand : bstMod.NoRand := by
  unfold bstMod
  wram_no_rand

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

/-- Every procedure in `bstMod` calls only strictly later procedures in `bstMod`, so linking
`bstMod` on its own is non-recursive (`Program.IsNonRecursive`). -/
theorem bstMod_isNonRecursive : (link [bstMod]).IsNonRecursive := by
  have hall : (List.finRange (link [bstMod]).procs.length).all
      (fun i => callsAbove i.val (link [bstMod]).procs[i.val]) = true := by decide
  intro i s hs j hcall
  have hi : i < (link [bstMod]).procs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hs
    cases hs
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hs
  subst hs
  have hmem : (⟨i, hi⟩ : Fin (link [bstMod]).procs.length) ∈
      List.finRange (link [bstMod]).procs.length := List.mem_finRange _
  exact calls_of_callsAbove (List.all_eq_true.mp hall ⟨i, hi⟩ hmem) j hcall

/-- Explicit-cost private-region-parametric correctness of all public procedures in `bstMod`, in
any program that places `bstMod` (definitionally matching `Vizing.MeetsPriv`). -/
theorem bstMod_meetsPriv {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 5 < 2 ^ w)
    (hp : bstMod.Placed p idx) (isPriv : ℕ → Bool) :
    OMeets (Oracle.priv isPriv) w p (idx "bstPoolInit") ((poolInitSpec.withCost fun _ _ => poolInitCost).toOSpec Unit) ∧
    OMeets (Oracle.priv isPriv) w p (idx "bstPoolAlloc") ((poolAllocSpec.withCost fun _ _ => poolAllocCost).toOSpec Unit) ∧
    OMeets (Oracle.priv isPriv) w p (idx "bstPoolFree") ((poolFreeSpec.withCost fun _ _ => poolFreeCost).toOSpec Unit) ∧
    OMeets (Oracle.priv isPriv) w p (idx "bstFind") (((findSpec w).withCost fun x _ => findCost x.2).toOSpec Unit) ∧
    OMeets (Oracle.priv isPriv) w p (idx "bstInsert") ((insertSpec.withCost fun x _ => insertCost x.2.1).toOSpec Unit) ∧
    OMeets (Oracle.priv isPriv) w p (idx "bstDelete") ((deleteSpec.withCost fun x _ => deleteCost x.2.1).toOSpec Unit) := by
  have hpi  := poolInit_meetsPriv (w := w) (by omega)
    (hp.get (n := "bstPoolInit") (b := fun _ => poolInit) (by simp [bstMod])) isPriv
  have hpaC := poolAllocCore_meetsPriv (w := w) hw
    (hp.get (n := "bstPoolAlloc") (b := fun _ => poolAlloc) (by simp [bstMod])) isPriv
  have hpa  := poolAlloc_meetsPriv (w := w) hw
    (hp.get (n := "bstPoolAlloc") (b := fun _ => poolAlloc) (by simp [bstMod])) isPriv
  have hpfC := poolFreeCore_meetsPriv (w := w)
    (hp.get (n := "bstPoolFree") (b := fun _ => poolFree) (by simp [bstMod])) isPriv
  have hpf  := poolFree_meetsPriv (w := w)
    (hp.get (n := "bstPoolFree") (b := fun _ => poolFree) (by simp [bstMod])) isPriv
  have hnh  := nodeHt_meetsPriv (w := w) (by omega)
    (hp.get (n := "bstNodeHt") (b := fun _ => nodeHt) (by simp [bstMod])) isPriv
  have hfh  := fixHt_omeets (w := w) (by omega)
    (hp.get (n := "bstFixHt") (b := fun idx => fixHt (idx "bstNodeHt")) (by simp [bstMod])) hnh
  have hrr  := rotRight_omeets (w := w) (by omega)
    (hp.get (n := "bstRotRight") (b := fun idx => rotRight (idx "bstFixHt")) (by simp [bstMod])) hfh
  have hrl  := rotLeft_omeets (w := w) (by omega)
    (hp.get (n := "bstRotLeft") (b := fun idx => rotLeft (idx "bstFixHt")) (by simp [bstMod])) hfh
  have hreb := rebalance_omeets (w := w) (by omega)
    (hp.get (n := "bstRebalance") (b := fun idx => rebalance (idx "bstNodeHt") (idx "bstFixHt")
      (idx "bstRotLeft") (idx "bstRotRight")) (by simp [bstMod])) hnh hfh hrl hrr
  have hrup := rebalanceUp_omeets (w := w) (by omega)
    (hp.get (n := "bstRebalanceUp") (b := fun idx => rebalanceUp (idx "bstRebalance"))
      (by simp [bstMod])) hreb
  have hal  := allocLeaf_omeets (w := w) hw
    (hp.get (n := "bstAllocLeaf") (b := fun idx => allocLeaf (idx "bstPoolAlloc"))
      (by simp [bstMod])) hpaC
  have hfind := find_meetsPriv (w := w) (by omega)
    (hp.get (n := "bstFind") (b := fun _ => find) (by simp [bstMod])) isPriv
  have hins := insert_omeets (w := w) hw
    (hp.get (n := "bstInsert") (b := fun idx => insert (idx "bstAllocLeaf") (idx "bstRebalance")
      (idx "bstRebalanceUp")) (by simp [bstMod])) hal hreb hrup
  have hdtc := deleteTwoChild_omeets (w := w) hw
    (hp.get (n := "bstDeleteTwoChild") (b := fun idx => deleteTwoChild (idx "bstPoolFree")
      (idx "bstRebalanceUp")) (by simp [bstMod])) hpfC hrup
  have hdf  := deleteFound_omeets (w := w) hw
    (hp.get (n := "bstDeleteFound") (b := fun idx => deleteFound (idx "bstPoolFree")
      (idx "bstRebalanceUp") (idx "bstDeleteTwoChild")) (by simp [bstMod])) hpfC hrup hdtc
  have hdel := delete_omeets (w := w) hw
    (hp.get (n := "bstDelete") (b := fun idx => delete (idx "bstDeleteFound"))
      (by simp [bstMod])) hdf
  exact ⟨hpi, hpa, hpf, hfind, hins, hdel⟩

/-- Explicit-cost correctness of all public procedures in `bstMod`, in any program that places
`bstMod`. -/
theorem bstMod_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 5 < 2 ^ w)
    (hp : bstMod.Placed p idx) :
    Meets w p (idx "bstPoolInit") (poolInitSpec.withCost fun _ _ => poolInitCost) ∧
    Meets w p (idx "bstPoolAlloc") (poolAllocSpec.withCost fun _ _ => poolAllocCost) ∧
    Meets w p (idx "bstPoolFree") (poolFreeSpec.withCost fun _ _ => poolFreeCost) ∧
    Meets w p (idx "bstFind") ((findSpec w).withCost fun x _ => findCost x.2) ∧
    Meets w p (idx "bstInsert") (insertSpec.withCost fun x _ => insertCost x.2.1) ∧
    Meets w p (idx "bstDelete") (deleteSpec.withCost fun x _ => deleteCost x.2.1) := by
  obtain ⟨hpi, hpa, hpf, hfind, hins, hdel⟩ := bstMod_meetsPriv hw hp (fun _ => false)
  exact ⟨meets_iff_omeets_none.mpr hpi, meets_iff_omeets_none.mpr hpa,
    meets_iff_omeets_none.mpr hpf, meets_iff_omeets_none.mpr hfind,
    meets_iff_omeets_none.mpr hins, meets_iff_omeets_none.mpr hdel⟩

/-- Asymptotic (`MeetsO`) correctness of all public procedures in `bstMod`, in any program that
places `bstMod`: `O(1)` per pool operation and `O(Nat.log 2 (s + 1) + 1)` per tree operation. -/
theorem bstMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 5 < 2 ^ w)
    (hp : bstMod.Placed p idx) :
    MeetsO w p (idx "bstPoolInit") poolInitSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "bstPoolAlloc") poolAllocSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "bstPoolFree") poolFreeSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "bstFind") (findSpec w) (fun x _ => Nat.log 2 (x.2 + 1) + 1) ∧
    MeetsO w p (idx "bstInsert") insertSpec (fun x _ => Nat.log 2 (x.2.1 + 1) + 1) ∧
    MeetsO w p (idx "bstDelete") deleteSpec (fun x _ => Nat.log 2 (x.2.1 + 1) + 1) := by
  obtain ⟨hpi, hpa, hpf, hfind, hins, hdel⟩ := bstMod_meets hw hp
  exact ⟨
    MeetsO.of_meets hpi ⟨poolInitCost, fun _ => by simp⟩,
    MeetsO.of_meets hpa ⟨poolAllocCost, fun _ => by simp⟩,
    MeetsO.of_meets hpf ⟨poolFreeCost, fun _ => by simp⟩,
    MeetsO.of_meets hfind ⟨findConst, fun _ => le_rfl⟩,
    MeetsO.of_meets hins ⟨insertConst, fun _ => le_rfl⟩,
    MeetsO.of_meets hdel ⟨deleteConst, fun _ => le_rfl⟩⟩

/-- Helper for callers maintaining a table of `K` tree roots: a zeroed array of `K` words
simultaneously owns `K` empty AVL trees at zero initialization cost. -/
theorem table_zero_le_empty_trees (rootsBase K : ℕ) :
    Assn.free rootsBase K ≤
      Assn.table rootsBase K (fun _ => 0) * ∏ _i ∈ Finset.range K, treeAssn 0 (fun _ => none) 0 := by
  have hprod : (∏ _i ∈ Finset.range K, treeAssn 0 (fun _ => none) 0) = 1 := by
    simp [treeAssn_empty]
  rw [hprod, mul_one]
  have htab : Assn.table rootsBase K (fun _ => 0) = Assn.list rootsBase (List.replicate K 0) := by
    rw [Assn.list_eq_prod, List.length_replicate, Assn.table]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < K := Finset.mem_range.mp hi
    rw [List.getD_eq_getElem _ _ (by simp [hi']), List.getElem_replicate]
  rw [htab]
  exact le_rfl

/-- Concrete values of the explicit cost constants `A` for reference. -/
theorem cost_constants_values :
    poolInitCost = 20 ∧ poolAllocCost = 26 ∧ poolFreeCost = 20 ∧
    findConst = 100 ∧ insertConst = 2170 ∧ deleteConst = 1726 := by
  decide

end VizingDet.BST
