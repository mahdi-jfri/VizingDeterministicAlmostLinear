module

public import VizingDet.DS.BST.Rep
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.OracleSpec
public import WordRAM.Syntax

/-!
# Node pool initialization (`poolInit`)

Initializes a node pool in a caller-provided region of `poolRegionSize cap stackCap =
3 + stackCap + 5 * cap` words at base address `p`. The region need not be zeroed (any
`Assn.block p (poolRegionSize cap stackCap)` suffices; a zeroed region `Assn.free` or tank slice
converts via `Assn.free_le_block`). `poolInit` writes only the 2-word header (`freeHead := 0`,
`bump := p + 2 + stackCap`) in `O(1)` steps and returns `p`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace VizingDet.BST

/-- Initialize a node pool at `p` with scratch path capacity `stackCap`. -/
wram_def poolInit (p, stackCap) {
  mem[p] := 0
  mem[p + 1] := p + 2 + stackCap
  return p
}

/-- Specification of `poolInit`: turns any block of `poolRegionSize cap stackCap` words at `p`
into a live `poolAssn p cap stackCap` in `O(1)` steps without zeroing the region. -/
def poolInitSpec : Spec (ℕ × ℕ) where
  pre := fun (cap, stackCap) args =>
    ⨆ (p : ℕ), ⌜args = [p, stackCap]⌝ * Assn.block p (poolRegionSize cap stackCap)
  post := fun (cap, stackCap) args v =>
    ⨆ (p : ℕ), ⌜args = [p, stackCap] ∧ v = p⌝ * poolAssn p cap stackCap

/-- Split `Assn.block p (poolRegionSize cap stackCap)` into the 2 header cells, the scratch array,
and the bump block (with its trailing sentinel cell). -/
private theorem block_poolRegion_open (p cap stackCap : ℕ) :
    Assn.block p (poolRegionSize cap stackCap) =
      ⨆ (h0 : ℕ) (h1 : ℕ),
        (p ↦ h0) * (p + 1 ↦ h1) * Assn.block (p + 2) stackCap *
        Assn.block (p + 2 + stackCap) (5 * cap + 1) := by
  have hsz : poolRegionSize cap stackCap = 1 + (1 + (stackCap + (5 * cap + 1))) := by
    simp only [poolRegionSize]; omega
  rw [hsz, Assn.block_add, Assn.block_add, Assn.block_add,
    Assn.block_succ p 0, Assn.block_succ (p + 1) 0, Assn.block_zero, Assn.block_zero]
  simp only [mul_one, Assn.iSup_mul, Assn.mul_iSup]
  rw [iSup_comm]
  refine iSup_congr fun h0 => iSup_congr fun h1 => ?_
  rw [show p + 1 + 1 = p + 2 by omega]
  ac_rfl

/-- Explicit cost of `poolInit`. -/
def poolInitCost : ℕ := 20

theorem poolInit_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some poolInit) :
    ∀ isPriv, OMeets (Oracle.priv isPriv) w p f ((poolInitSpec.withCost fun _ _ => poolInitCost).toOSpec Unit) := by
  intro isPriv
  sep_enter ⟨cap, stackCap⟩
  sep_words
  have hbound : p_1 + poolRegionSize cap stackCap ≤ 2 ^ w := by
    apply hwords; simp [poolRegionSize]
  have hlt : p_1 + 2 + stackCap < 2 ^ w := by
    simp only [poolRegionSize] at hbound; omega
  sep_apply block_poolRegion_open p_1 cap stackCap
  sep_run
  have hcore : (p_1 ↦ 0) * (p_1 + 1 ↦ p_1 + 2 + stackCap) *
      freeList 0 0 * Assn.block (p_1 + 2 + stackCap) (5 * cap + 1) ≤ poolCore p_1 cap :=
    poolCore_intro ⟨0, 0, p_1 + 2 + stackCap, cap⟩ (by dsimp only; omega) (by dsimp only; omega)
  have h0 : freeList 0 0 = 1 := by simp [freeList, Assn.pure_of_holds]
  rw [h0, mul_one] at hcore
  sep_apply hcore
  rw [poolAssn_eq]
  sep_entail
  simp [poolInitCost]

theorem poolInit_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some poolInit) :
    Meets w p f (poolInitSpec.withCost fun _ _ => poolInitCost) :=
  meets_iff_omeets_none.mpr (poolInit_meetsPriv hw hp (fun _ => false))

theorem poolInit_meetsO {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some poolInit) :
    MeetsO w p f poolInitSpec fun _ _ => 1 :=
  MeetsO.of_meets (poolInit_meets hw hp) ⟨poolInitCost, fun _ => by simp⟩

end VizingDet.BST
