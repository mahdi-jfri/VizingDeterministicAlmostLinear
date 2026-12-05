module

public import VizingDet.DS.BST.FixHt

/-!
# Left rotation (`rotLeft`)

Performs a single left rotation around a node `x` whose right child `y` is non-empty, updating the
heights of `x` and `y` via `fixHt` and returning `y`. Matches `rotLeftTree` in `O(1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace VizingDet.BST

/-- Left rotation around `x` (requires non-empty right child `y`); returns the new root `y`. -/
wram_def rotLeft (fixHt : ℕ) (x) {
  y := mem[x + 3]
  b := mem[y + 2]
  mem[x + 3] := b
  mem[y + 2] := x
  d := fixHt(x)
  d := fixHt(y)
  return y
}

/-- Parameters of `rotLeft`: `(kx, vx, ky, vy, a, b, c, hx, hy)`. -/
abbrev RotLeftArg := ℕ × ℕ × ℕ × ℕ × Tree × Tree × Tree × ℕ × ℕ

/-- Specification of `rotLeft`: transforms `.node kx vx a (.node ky vy b c hy) hx` into
`rotLeftTree (...)` and returns the new nonzero root address. -/
def rotLeftSpec (w : ℕ) : Spec RotLeftArg where
  pre := fun (kx, vx, ky, vy, a, b, c, hx, hy) args =>
    ⨆ (x : ℕ), ⌜args = [x] ∧ a.ht + 2 < 2 ^ w ∧ b.ht + 2 < 2 ^ w ∧ c.ht + 2 < 2 ^ w⌝ *
      treeRep x (.node kx vx a (.node ky vy b c hy) hx)
  post := fun (kx, vx, ky, vy, a, b, c, hx, hy) args ret =>
    ⨆ (x : ℕ), ⌜args = [x] ∧ ret ≠ 0⌝ *
      treeRep ret (rotLeftTree (.node kx vx a (.node ky vy b c hy) hx))

/-- Explicit cost of `rotLeft`. -/
def rotLeftCost : ℕ := 2 * fixHtCost + 40

theorem rotLeft_omeets {w : ℕ} {p : Program} {f fh : ℕ} {isPriv : ℕ → Bool} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some (rotLeft fh))
    (hfh : OMeets (Oracle.priv isPriv) w p fh (((fixHtSpec w).withCost fun _ _ => fixHtCost).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((rotLeftSpec w).withCost fun _ _ => rotLeftCost).toOSpec Unit) := by
  sep_enter ⟨kx, vx, ky, vy, a, b, c, hx, hy⟩
  sep_apply treeRep_node x kx vx a (.node ky vy b c hy) hx
  sep_apply treeRep_node rp ky vy b c hy
  iterate 4 sep_step
  sep_apply treeRep_node_intro (r := x) (k := kx) (v := vx) (lp := lp) (rp := lp_1)
    (h := hx) (l := a) (rt := b) h_3
  have hab : max a.ht b.ht + 1 < 2 ^ w := by omega
  sep_step
  have hx' : (fixHtTree (.node kx vx a b hx)).ht = max a.ht b.ht + 1 := rfl
  have hxc : max (fixHtTree (.node kx vx a b hx)).ht c.ht + 1 < 2 ^ w := by
    rw [hx']; omega
  sep_apply treeRep_node_intro (r := rp) (k := ky) (v := vy) (lp := x) (rp := rp_1)
    (h := hy) (l := fixHtTree (.node kx vx a b hx)) (rt := c) h_4
  sep_run
  simp [rotLeftCost]; omega

theorem rotLeft_meets {w : ℕ} {p : Program} {f fh : ℕ} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some (rotLeft fh))
    (hfh : Meets w p fh ((fixHtSpec w).withCost fun _ _ => fixHtCost)) :
    Meets w p f ((rotLeftSpec w).withCost fun _ _ => rotLeftCost) :=
  meets_iff_omeets_none.mpr (rotLeft_omeets hw hp (meets_iff_omeets_none.mp hfh))

end VizingDet.BST
