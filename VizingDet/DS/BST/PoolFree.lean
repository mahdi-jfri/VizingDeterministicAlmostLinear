module

public import VizingDet.DS.BST.Rep
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.OracleSpec
public import WordRAM.Syntax

/-!
# Node pool release (`poolFree`)

Returns a 5-word node at nonzero address `node` to the pool's free list in `O(1)` steps,
incrementing the pool's available node count by `1`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace VizingDet.BST

/-- Return a 5-word node at `node` to the free list of `pool`. -/
wram_def poolFree (pool, node) {
  fh := mem[pool]
  mem[node] := fh
  mem[pool] := node
  return 0
}

/-- Specification of `poolFree` on `poolCore` (used internally by `bstDelete` while the scratch
path array is framed off). -/
def poolFreeCoreSpec : Spec ℕ where
  pre avail args :=
    ⨆ (p : ℕ) (a : ℕ), ⌜args = [p, a] ∧ a ≠ 0⌝ * poolCore p avail * Assn.block a 5
  post avail args v :=
    ⨆ (p : ℕ) (a : ℕ), ⌜args = [p, a] ∧ v = 0⌝ * poolCore p (avail + 1)

/-- Public specification of `poolFree` on the full `poolAssn`. -/
def poolFreeSpec : Spec (ℕ × ℕ) where
  pre := fun (avail, stackCap) args =>
    ⨆ (p : ℕ) (a : ℕ), ⌜args = [p, a] ∧ a ≠ 0⌝ * poolAssn p avail stackCap * Assn.block a 5
  post := fun (avail, stackCap) args v =>
    ⨆ (p : ℕ) (a : ℕ), ⌜args = [p, a] ∧ v = 0⌝ * poolAssn p (avail + 1) stackCap

/-- Explicit cost of `poolFree`. -/
def poolFreeCost : ℕ := 20

theorem poolFreeCore_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some poolFree) :
    ∀ isPriv, OMeets (Oracle.priv isPriv) w p f ((poolFreeCoreSpec.withCost fun _ _ => poolFreeCost).toOSpec Unit) := by
  intro isPriv
  sep_enter avail
  sep_apply poolCore_eq p_1 avail
  sep_apply block5_split1 a
  sep_run
  sep_apply freeList_push (a := a) (nxt := raw.freeHead) (n := raw.freeLen) h
  sep_apply poolCore_intro ⟨a, raw.freeLen + 1, raw.bump, raw.bumpLeft⟩
    (by dsimp only; omega) (by dsimp only; omega)
  sep_entail
  simp [poolFreeCost]

theorem poolFreeCore_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some poolFree) :
    Meets w p f (poolFreeCoreSpec.withCost fun _ _ => poolFreeCost) :=
  meets_iff_omeets_none.mpr (poolFreeCore_meetsPriv hp (fun _ => false))

theorem poolFree_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some poolFree) :
    ∀ isPriv, OMeets (Oracle.priv isPriv) w p f ((poolFreeSpec.withCost fun _ _ => poolFreeCost).toOSpec Unit) := by
  intro isPriv
  have hcore := poolFreeCore_meetsPriv (w := w) hp isPriv
  refine OMeets.of_body rfl hp fun ⟨avail, stackCap⟩ args _ => ?_
  refine OTri.mono_pre (P := fun ρ ds => ⨆ (p_1 : ℕ) (a : ℕ), ⌜args = [p_1, a]⌝ *
      (⌜ρ = argRegs args ∧ ds = ()⌝ * (poolFreeCoreSpec.withCost fun _ _ => poolFreeCost).pre avail args *
        Assn.block (p_1 + 2) stackCap)) ?_ ?_
  · refine OTri.exists_pre fun p_1 => OTri.exists_pre fun a => OTri.pure_pre fun hargs => ?_
    have ht := hcore.tri rfl hp avail args ()
    refine (ht.frame (Assn.block (p_1 + 2) stackCap)).conseq (fun ρ ds => ?_) (fun o _ ds => ?_)
    · exact Assn.le_mul_gc _
    · simp only [Spec.toOSpec, Spec.withCost, poolFreeCoreSpec, poolFreeSpec, poolAssn_eq]
      rw [Assn.mul_iSup, Assn.iSup_mul]
      refine Assn.iSup_le_iff'.mpr fun p' => ?_
      rw [Assn.mul_iSup, Assn.iSup_mul]
      refine Assn.iSup_le_iff'.mpr fun a' => ?_
      rw [show ⌜True⌝ * (⌜args = [p', a'] ∧ o.value = 0⌝ * poolCore p' (avail + 1)) *
            Assn.block (p_1 + 2) stackCap =
          ⌜args = [p', a'] ∧ o.value = 0⌝ * (⌜True⌝ *
            (poolCore p' (avail + 1) * Assn.block (p_1 + 2) stackCap)) by ac_rfl,
        Assn.pure_mul_le]
      rintro ⟨hargs', hv⟩
      have hpeq : p' = p_1 ∧ a' = a := by
        rw [hargs] at hargs'; injection hargs' with h1 h2; injection h2 with h3; exact ⟨h1.symm, h3.symm⟩
      rcases hpeq with ⟨rfl, rfl⟩
      refine le_trans ?_ (Assn.le_mul_gc _)
      refine Assn.mul_le_mul_of_le le_rfl (Assn.le_iSup_of p' (Assn.le_iSup_of a' ?_))
      rw [Assn.pure_of_holds (And.intro hargs' hv), one_mul]
  · intro ρ ds
    simp only [Spec.toOSpec, Spec.withCost, poolFreeSpec, poolFreeCoreSpec, poolAssn_eq]
    rw [Assn.iSup_mul, Assn.mul_iSup]
    refine Assn.iSup_le_iff'.mpr fun p_1 => Assn.le_iSup_of p_1 ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]
    refine Assn.iSup_le_iff'.mpr fun a => Assn.le_iSup_of a ?_
    rw [show ⌜ρ = argRegs args ∧ True⌝ *
        (⌜args = [p_1, a] ∧ a ≠ 0⌝ * (poolCore p_1 avail * Assn.block (p_1 + 2) stackCap) *
          Assn.block a 5 * $ (poolFreeCost : ℤ)) =
        ⌜args = [p_1, a] ∧ a ≠ 0⌝ * (⌜ρ = argRegs args ∧ True⌝ *
          (poolCore p_1 avail * Assn.block a 5 * $ (poolFreeCost : ℤ) *
            Assn.block (p_1 + 2) stackCap)) by ac_rfl,
      Assn.pure_mul_le]
    rintro ⟨hargs, ha⟩
    rw [Assn.pure_of_holds hargs, one_mul]
    calc ⌜ρ = argRegs args ∧ True⌝ *
          (poolCore p_1 avail * Assn.block a 5 * $ (poolFreeCost : ℤ) *
            Assn.block (p_1 + 2) stackCap)
        = ⌜ρ = argRegs args ∧ True⌝ * ((⌜args = [p_1, a] ∧ a ≠ 0⌝ * poolCore p_1 avail * Assn.block a 5) *
            $ (poolFreeCost : ℤ)) * Assn.block (p_1 + 2) stackCap := by
            rw [Assn.pure_of_holds (And.intro hargs ha), one_mul]; ac_rfl
      _ ≤ _ := by
          gcongr
          exact Assn.le_iSup_of p_1 (Assn.le_iSup_of a le_rfl)

theorem poolFree_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some poolFree) :
    Meets w p f (poolFreeSpec.withCost fun _ _ => poolFreeCost) :=
  meets_iff_omeets_none.mpr (poolFree_meetsPriv hp (fun _ => false))

theorem poolFree_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some poolFree) :
    MeetsO w p f poolFreeSpec fun _ _ => 1 :=
  MeetsO.of_meets (poolFree_meets hp) ⟨poolFreeCost, fun _ => by simp⟩

end VizingDet.BST
