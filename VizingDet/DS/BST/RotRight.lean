module

public import VizingDet.DS.BST.FixHt

/-!
# Right rotation (`rotRight`)

Performs a single right rotation around a node `y` whose left child `x` is non-empty, updating the
heights of `y` and `x` via `fixHt` and returning `x`. Matches `rotRightTree` in `O(1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace VizingDet.BST

/-- Right rotation around `y` (requires non-empty left child `x`); returns the new root `x`. -/
wram_def rotRight (fixHt : ℕ) (y) {
  x := mem[y + 2]
  b := mem[x + 3]
  mem[y + 2] := b
  mem[x + 3] := y
  d := fixHt(y)
  d := fixHt(x)
  return x
}

/-- Parameters of `rotRight`: `(ky, vy, kx, vx, a, b, c, hx, hy)`. -/
abbrev RotRightArg := ℕ × ℕ × ℕ × ℕ × Tree × Tree × Tree × ℕ × ℕ

/-- Specification of `rotRight`: transforms `.node ky vy (.node kx vx a b hx) c hy` into
`rotRightTree (...)` and returns the new nonzero root address. -/
def rotRightSpec (w : ℕ) : Spec RotRightArg where
  pre := fun (ky, vy, kx, vx, a, b, c, hx, hy) args =>
    ⨆ (y : ℕ), ⌜args = [y] ∧ a.ht + 2 < 2 ^ w ∧ b.ht + 2 < 2 ^ w ∧ c.ht + 2 < 2 ^ w⌝ *
      treeRep y (.node ky vy (.node kx vx a b hx) c hy)
  post := fun (ky, vy, kx, vx, a, b, c, hx, hy) args ret =>
    ⨆ (y : ℕ), ⌜args = [y] ∧ ret ≠ 0⌝ *
      treeRep ret (rotRightTree (.node ky vy (.node kx vx a b hx) c hy))

/-- Explicit cost of `rotRight`. -/
def rotRightCost : ℕ := 2 * fixHtCost + 40

theorem rotRight_omeets {w : ℕ} {p : Program} {f fh : ℕ} {isPriv : ℕ → Bool} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some (rotRight fh))
    (hfh : OMeets (Oracle.priv isPriv) w p fh (((fixHtSpec w).withCost fun _ _ => fixHtCost).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((rotRightSpec w).withCost fun _ _ => rotRightCost).toOSpec Unit) := by
  sep_enter ⟨ky, vy, kx, vx, a, b, c, hx, hy⟩
  sep_apply treeRep_node y ky vy (.node kx vx a b hx) c hy
  sep_apply treeRep_node lp kx vx a b hx
  iterate 4 sep_step
  sep_apply treeRep_node_intro (r := y) (k := ky) (v := vy) (lp := rp_1) (rp := rp)
    (h := hy) (l := b) (rt := c) h_3
  have hbc : max b.ht c.ht + 1 < 2 ^ w := by omega
  sep_step
  have hy' : (fixHtTree (.node ky vy b c hy)).ht = max b.ht c.ht + 1 := rfl
  have hax : max a.ht (fixHtTree (.node ky vy b c hy)).ht + 1 < 2 ^ w := by
    rw [hy']; omega
  sep_apply treeRep_node_intro (r := lp) (k := kx) (v := vx) (lp := lp_1) (rp := y)
    (h := hx) (l := a) (rt := fixHtTree (.node ky vy b c hy)) h_4
  sep_run
  simp [rotRightCost]; omega

theorem rotRight_meets {w : ℕ} {p : Program} {f fh : ℕ} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some (rotRight fh))
    (hfh : Meets w p fh ((fixHtSpec w).withCost fun _ _ => fixHtCost)) :
    Meets w p f ((rotRightSpec w).withCost fun _ _ => rotRightCost) :=
  meets_iff_omeets_none.mpr (rotRight_omeets hw hp (meets_iff_omeets_none.mp hfh))

end VizingDet.BST
