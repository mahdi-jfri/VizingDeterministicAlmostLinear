module

public import VizingDet.DS.BST.Rep
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.OracleSpec
public import WordRAM.Syntax

/-!
# Node pool allocation (`poolAlloc`)

Allocates one 5-word node from the pool in `O(1)` steps: pops from the free list when non-empty,
otherwise bumps the unused-region pointer by `5`. Returns the nonzero address of the 5-word block.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace VizingDet.BST

/-- Allocate one 5-word node from `pool`, returning its nonzero address. -/
wram_def poolAlloc (pool) {
  fh := mem[pool]
  if fh {
    nxt := mem[fh]
    mem[pool] := nxt
    return fh
  } else {
    b := mem[pool + 1]
    mem[pool + 1] := b + 5
    return b
  }
}

/-- Specification of `poolAlloc` on `poolCore` (used internally by `bstInsert` while the scratch
path array is framed off). -/
def poolAllocCoreSpec : Spec ℕ where
  pre avail args := ⨆ (p : ℕ), ⌜args = [p] ∧ 1 ≤ avail⌝ * poolCore p avail
  post avail args v :=
    ⨆ (p : ℕ), ⌜args = [p] ∧ v ≠ 0⌝ * poolCore p (avail - 1) * Assn.block v 5

/-- Public specification of `poolAlloc` on the full `poolAssn`. -/
def poolAllocSpec : Spec (ℕ × ℕ) where
  pre := fun (avail, stackCap) args =>
    ⨆ (p : ℕ), ⌜args = [p] ∧ 1 ≤ avail⌝ * poolAssn p avail stackCap
  post := fun (avail, stackCap) args v =>
    ⨆ (p : ℕ), ⌜args = [p] ∧ v ≠ 0⌝ * poolAssn p (avail - 1) stackCap * Assn.block v 5

/-- Split a non-empty bump block (with sentinel) into one 5-word node and the remaining bump
block (with sentinel). -/
private theorem bump_take {b n : ℕ} (hn : 1 ≤ n) :
    Assn.block b (5 * n + 1) = Assn.block b 5 * Assn.block (b + 5) (5 * (n - 1) + 1) := by
  have heq : 5 * n + 1 = 5 + (5 * (n - 1) + 1) := by omega
  rw [heq, Assn.block_add]

/-- Explicit cost of `poolAlloc`. -/
def poolAllocCost : ℕ := 26

theorem poolAllocCore_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some poolAlloc) :
    ∀ isPriv, OMeets (Oracle.priv isPriv) w p f ((poolAllocCoreSpec.withCost fun _ _ => poolAllocCost).toOSpec Unit) := by
  intro isPriv
  sep_enter avail
  sep_apply poolCore_eq p_1 avail
  sep_step
  sep_step
  · -- free list is non-empty (`fh ≠ 0`): pop head
    sep_apply freeList_open_ne hcond
    sep_run
    sep_apply pointsTo_block4_le_block5 raw.freeHead nxt
    sep_apply poolCore_intro ⟨nxt, raw.freeLen - 1, raw.bump, raw.bumpLeft⟩
      (by dsimp only; omega) (by dsimp only; omega)
    sep_entail
    simp [poolAllocCost]
  · -- free list is empty (`fh = 0`): bump allocate
    sep_apply freeList_head_zero
    have hbl : 1 ≤ raw.bumpLeft := by omega
    sep_words
    have hlt : raw.bump + 5 < 2 ^ w := by
      have h1 : raw.bump + (5 * raw.bumpLeft + 1) ≤ 2 ^ w := by
        apply_assumption; omega
      omega
    sep_apply bump_take hbl
    sep_run
    have hcore : (p_1 ↦ 0) * (p_1 + 1 ↦ raw.bump + 5) *
        Assn.block (raw.bump + 5) (5 * (raw.bumpLeft - 1) + 1) ≤ poolCore p_1 (avail - 1) := by
      have hc := poolCore_intro (p := p_1) (avail := avail - 1)
        ⟨0, 0, raw.bump + 5, raw.bumpLeft - 1⟩ (by dsimp only; omega) (by dsimp only; omega)
      have hz : freeList 0 0 = 1 := by simp [freeList, Assn.pure_of_holds]
      rwa [hz, mul_one] at hc
    sep_apply hcore
    sep_entail
    simp [poolAllocCost]

theorem poolAllocCore_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some poolAlloc) :
    Meets w p f (poolAllocCoreSpec.withCost fun _ _ => poolAllocCost) :=
  meets_iff_omeets_none.mpr (poolAllocCore_meetsPriv hw hp (fun _ => false))

theorem poolAlloc_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some poolAlloc) :
    ∀ isPriv, OMeets (Oracle.priv isPriv) w p f ((poolAllocSpec.withCost fun _ _ => poolAllocCost).toOSpec Unit) := by
  intro isPriv
  have hcore := poolAllocCore_meetsPriv hw hp isPriv
  refine OMeets.of_body rfl hp fun ⟨avail, stackCap⟩ args _ => ?_
  refine OTri.mono_pre (P := fun ρ ds => ⨆ p_1, ⌜args = [p_1]⌝ *
      (⌜ρ = argRegs args ∧ ds = ()⌝ * (poolAllocCoreSpec.withCost fun _ _ => poolAllocCost).pre avail args *
        Assn.block (p_1 + 2) stackCap)) ?_ ?_
  · refine OTri.exists_pre fun p_1 => OTri.pure_pre fun hargs => ?_
    have ht := hcore.tri rfl hp avail args ()
    refine (ht.frame (Assn.block (p_1 + 2) stackCap)).conseq (fun ρ ds => ?_) (fun o _ ds => ?_)
    · exact Assn.le_mul_gc _
    · simp only [Spec.toOSpec, Spec.withCost, poolAllocCoreSpec, poolAllocSpec, poolAssn_eq]
      rw [Assn.mul_iSup, Assn.iSup_mul]
      refine Assn.iSup_le_iff'.mpr fun p' => ?_
      rw [show ⌜True⌝ * (⌜args = [p'] ∧ o.value ≠ 0⌝ * poolCore p' (avail - 1) * Assn.block o.value 5) *
            Assn.block (p_1 + 2) stackCap =
          ⌜args = [p'] ∧ o.value ≠ 0⌝ * (⌜True⌝ *
            (poolCore p' (avail - 1) * Assn.block (p_1 + 2) stackCap * Assn.block o.value 5)) by ac_rfl,
        Assn.pure_mul_le]
      rintro ⟨hargs', hv⟩
      have hpeq : p' = p_1 := by rw [hargs] at hargs'; injection hargs' with h1; exact h1.symm
      subst hpeq
      refine le_trans ?_ (Assn.le_mul_gc _)
      refine Assn.mul_le_mul_of_le le_rfl (Assn.le_iSup_of p' ?_)
      rw [Assn.pure_of_holds (And.intro hargs' hv), one_mul]
  · intro ρ ds
    simp only [Spec.toOSpec, Spec.withCost, poolAllocSpec, poolAllocCoreSpec, poolAssn_eq]
    rw [Assn.iSup_mul, Assn.mul_iSup]
    refine Assn.iSup_le_iff'.mpr fun p_1 => Assn.le_iSup_of p_1 ?_
    rw [show ⌜ρ = argRegs args ∧ True⌝ *
        (⌜args = [p_1] ∧ 1 ≤ avail⌝ * (poolCore p_1 avail * Assn.block (p_1 + 2) stackCap) *
          $ (poolAllocCost : ℤ)) =
        ⌜args = [p_1] ∧ 1 ≤ avail⌝ * (⌜ρ = argRegs args ∧ True⌝ *
          (poolCore p_1 avail * $ (poolAllocCost : ℤ) * Assn.block (p_1 + 2) stackCap)) by ac_rfl,
      Assn.pure_mul_le]
    rintro ⟨hargs, hav⟩
    rw [Assn.pure_of_holds hargs, one_mul]
    calc ⌜ρ = argRegs args ∧ True⌝ * (poolCore p_1 avail * $ (poolAllocCost : ℤ) * Assn.block (p_1 + 2) stackCap)
        = ⌜ρ = argRegs args ∧ True⌝ * ((⌜args = [p_1] ∧ 1 ≤ avail⌝ * poolCore p_1 avail) *
            $ (poolAllocCost : ℤ)) * Assn.block (p_1 + 2) stackCap := by
            rw [Assn.pure_of_holds (And.intro hargs hav), one_mul]; ac_rfl
      _ ≤ _ := by
          gcongr
          exact Assn.le_iSup_of p_1 le_rfl

theorem poolAlloc_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some poolAlloc) :
    Meets w p f (poolAllocSpec.withCost fun _ _ => poolAllocCost) :=
  meets_iff_omeets_none.mpr (poolAlloc_meetsPriv hw hp (fun _ => false))

theorem poolAlloc_meetsO {w : ℕ} {p : Program} {f : ℕ} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some poolAlloc) :
    MeetsO w p f poolAllocSpec fun _ _ => 1 :=
  MeetsO.of_meets (poolAlloc_meets hw hp) ⟨poolAllocCost, fun _ => by simp⟩

end VizingDet.BST
