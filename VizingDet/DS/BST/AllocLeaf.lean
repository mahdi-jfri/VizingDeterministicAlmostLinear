module

public import VizingDet.DS.BST.PoolAlloc

/-!
# Leaf allocation (`allocLeaf`)

Allocates a fresh 5-word node from the pool and initializes it as the 1-node tree
`.node k v .nil .nil 1` in `O(1)` steps. Used by `insert`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace VizingDet.BST

/-- Allocate and initialize a single-node tree `(k, v, 0, 0, 1)` from `pool`. -/
wram_def allocLeaf (poolAlloc : ℕ) (pool, k, v) {
  n := poolAlloc(pool)
  mem[n] := k
  mem[n + 1] := v
  mem[n + 2] := 0
  mem[n + 3] := 0
  mem[n + 4] := 1
  return n
}

/-- Specification of `allocLeaf` on `poolCore`. -/
def allocLeafSpec : Spec ℕ where
  pre avail args :=
    ⨆ (p : ℕ) (k : ℕ) (v : ℕ), ⌜args = [p, k, v] ∧ 1 ≤ avail⌝ * poolCore p avail
  post avail args ret :=
    ⨆ (p : ℕ) (k : ℕ) (v : ℕ),
      ⌜args = [p, k, v] ∧ ret ≠ 0⌝ * poolCore p (avail - 1) *
      treeRep ret (.node k v .nil .nil 1)

/-- Explicit cost of `allocLeaf`. -/
def allocLeafCost : ℕ := poolAllocCost + 55

theorem allocLeaf_omeets {w : ℕ} {p : Program} {f pa : ℕ} {isPriv : ℕ → Bool} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some (allocLeaf pa))
    (hpa : OMeets (Oracle.priv isPriv) w p pa ((poolAllocCoreSpec.withCost fun _ _ => poolAllocCost).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f ((allocLeafSpec.withCost fun _ _ => allocLeafCost).toOSpec Unit) := by
  sep_enter avail
  sep_step
  sep_apply block5_eq_pointsTo5 n
  sep_run
  have hnil : (1 : Assn) ≤ treeRep 0 .nil := by simp [treeRep_nil, Assn.pure_of_holds]
  have hleaf : (n ↦ k) * (n + 1 ↦ v) * (n + 2 ↦ 0) * (n + 3 ↦ 0) * (n + 4 ↦ 1) ≤
      treeRep n (.node k v .nil .nil 1) := by
    calc (n ↦ k) * (n + 1 ↦ v) * (n + 2 ↦ 0) * (n + 3 ↦ 0) * (n + 4 ↦ 1)
        = (n ↦ k) * (n + 1 ↦ v) * (n + 2 ↦ 0) * (n + 3 ↦ 0) * (n + 4 ↦ 1) * 1 * 1 := by
          simp
      _ ≤ (n ↦ k) * (n + 1 ↦ v) * (n + 2 ↦ 0) * (n + 3 ↦ 0) * (n + 4 ↦ 1) *
            treeRep 0 .nil * treeRep 0 .nil :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hnil) hnil
      _ ≤ treeRep n (.node k v .nil .nil 1) := treeRep_node_intro (by assumption)
  sep_apply hleaf
  sep_entail
  simp [allocLeafCost]

theorem allocLeaf_meets {w : ℕ} {p : Program} {f pa : ℕ} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some (allocLeaf pa))
    (hpa : Meets w p pa (poolAllocCoreSpec.withCost fun _ _ => poolAllocCost)) :
    Meets w p f (allocLeafSpec.withCost fun _ _ => allocLeafCost) :=
  meets_iff_omeets_none.mpr (allocLeaf_omeets hw hp (meets_iff_omeets_none.mp hpa))

end VizingDet.BST
