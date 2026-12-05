module

public import VizingDet.DS.BST.Rep
public import WordRAM.Sep.CostSpec
public import WordRAM.Sep.OracleSpec
public import WordRAM.Syntax

/-!
# Lookup in an AVL search tree (`find`)

Searches the tree rooted at `root` for key `k` using a simple `while` loop (no recursion, no
pool access). Returns `v + 1` if `m k = some v`, and `0` if `m k = none`, in
`findConst * (Nat.log 2 (s + 1) + 1)` steps where `s` is the number of keys in the tree.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace VizingDet.BST

/-- Return value convention of `find`: `v + 1` when `m k = some v`, and `0` when `m k = none`. -/
def findResult (m : ℕ → Option ℕ) (k : ℕ) : ℕ :=
  match m k with
  | none => 0
  | some v => v + 1

/-- Lookup key `k` in the AVL tree rooted at `root`; returns `v + 1` if found, `0` otherwise. -/
wram_def find (root, k) {
  cur := root
  while cur {
    ck := mem[cur]
    if k == ck {
      return mem[cur + 1] + 1
    } else {
      if k < ck {
        cur := mem[cur + 2]
      } else {
        cur := mem[cur + 3]
      }
    }
  }
  return 0
}

/-- Specification of `find`: given a valid AVL tree at `root` representing `(m, s)` whose mapped
value at `k` (if any) satisfies `v + 1 < 2 ^ w`, returns `findResult m k` without modifying the
tree. -/
def findSpec (w : ℕ) : Spec ((ℕ → Option ℕ) × ℕ) where
  pre := fun (m, s) args =>
    ⨆ (root : ℕ) (k : ℕ),
      ⌜args = [root, k] ∧ (∀ v, m k = some v → v + 1 < 2 ^ w)⌝ *
      treeAssn root m s
  post := fun (m, s) args ret =>
    ⨆ (root : ℕ) (k : ℕ),
      ⌜args = [root, k] ∧ ret = findResult m k⌝ *
      treeAssn root m s

/-- Per-level credit budget of `find`. -/
def findStepCost : ℕ := 35

/-- Explicit multiplicative constant `A` in `findCost s = A * (Nat.log 2 (s + 1) + 1)`. -/
def findConst : ℕ := 2 * findStepCost + 30

/-- Explicit cost of `find`: `findConst * (Nat.log 2 (s + 1) + 1)`. -/
def findCost (s : ℕ) : ℕ := findConst * (Nat.log 2 (s + 1) + 1)

theorem find_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 3 < 2 ^ w)
    (hp : p.procs[f]? = some find) :
    ∀ isPriv, OMeets (Oracle.priv isPriv) w p f (((findSpec w).withCost fun x _ => findCost x.2).toOSpec Unit) := by
  intro isPriv
  sep_enter ⟨m, s⟩ with hv_lt
  sep_apply treeAssn_eq root m s
  obtain ⟨hbal0, hbst0⟩ := h
  sep_step
  -- Loop state: `(curT, curAddr, ctx, ckReg)`
  sep_while
    (fun (st : Tree × ℕ × List Frame × ℕ) =>
      (⟨[root, k, st.2.1, st.2.2.2], (),
        st.1.IsBST ∧ st.1.toMap k = t.toMap k ∧ plug st.2.2.1 st.1 = t,
        (findStepCost * st.1.height + 15 : ℕ),
        [ctxRep root st.2.1 st.2.2.1, treeRep st.2.1 st.1]⟩ : OSInv Unit))
    (fun st => st.1.height)
    from (t, root, [], 0)
    with ⟨curT, curAddr, ctx, ckReg⟩
  · -- Loop body: `curAddr ≠ 0`
    cases curT with
    | nil =>
      sep_apply treeRep_nil_contra hcond
      exact False.elim h
    | node ck cv l rt ht =>
      obtain ⟨hbst_l, hbst_r, hlt_l, hgt_r⟩ := Tree.isBST_node_iff.mp hinv
      sep_apply treeRep_node curAddr ck cv l rt ht
      sep_step
      sep_step
      · -- Found: `k == ck`
        subst hcond_1
        have hmap_k : t.toMap k = some cv := by
          rw [← hinv_1]; exact hinv.toMap_node_eq
        have hcv_lt : cv + 1 < 2 ^ w := hv_lt cv (h_1 ▸ hmap_k)
        sep_run
        sep_apply treeRep_node_intro (r := curAddr) (k := k) (v := cv) (lp := lp) (rp := rp)
          (h := ht) (l := l) (rt := rt) h
        sep_apply ctxRep_plug root curAddr ctx (.node k cv l rt ht)
        rw [hinv_2]
        sep_apply treeAssn_intro ⟨hbal0, hbst0⟩ h_1 h_2
        sep_entail
        · simp [findStepCost]; omega
        · simp [findResult, ← h_1, hmap_k]
      · -- Not equal: branch on `k < ck`
        sep_step
        · -- Go left (`k < ck`)
          sep_step
          let fr : Frame := ⟨.left, curAddr, ck, cv, rt, rp, ht⟩
          have hfr : (curAddr ↦ ck) * (curAddr + 1 ↦ cv) * (curAddr + 2 ↦ lp) *
              (curAddr + 3 ↦ rp) * (curAddr + 4 ↦ ht) * treeRep rp rt * ctxRep root curAddr ctx ≤
              ctxRep root lp (fr :: ctx) := by
            simp only [ctxRep_cons, Frame.rep, fr]
            rw [Assn.pure_of_holds h, one_mul]
          sep_apply hfr
          sep_exists (l, lp, fr :: ctx, ck)
          · simp [findStepCost, Tree.height_node, Nat.mul_add]; omega
          · simp [Tree.height_node]
          · rw [← hinv_1]; exact (hinv.toMap_node_lt hcond_2).symm
        · -- Go right (`ck < k`)
          have hgt : ck < k := by omega
          sep_step
          let fr : Frame := ⟨.right, curAddr, ck, cv, l, lp, ht⟩
          have hfr : (curAddr ↦ ck) * (curAddr + 1 ↦ cv) * (curAddr + 2 ↦ lp) *
              (curAddr + 3 ↦ rp) * (curAddr + 4 ↦ ht) * treeRep lp l * ctxRep root curAddr ctx ≤
              ctxRep root rp (fr :: ctx) := by
            simp only [ctxRep_cons, Frame.rep, fr]
            rw [Assn.pure_of_holds h, one_mul]
          sep_apply hfr
          sep_exists (rt, rp, fr :: ctx, ck)
          · simp [findStepCost, Tree.height_node, Nat.mul_add]; omega
          · simp [Tree.height_node]
          · rw [← hinv_1]; exact (hinv.toMap_node_gt hgt).symm
  · -- Loop exit: `curAddr = 0`, key not found
    sep_apply treeRep_zero_le
    subst h
    have hnone : t.toMap k = none := by rw [← hinv_1]; rfl
    sep_run
    have hnil : (1 : Assn) ≤ treeRep 0 .nil := by simp [treeRep_nil, Assn.pure_of_holds]
    have hplug : ctxRep root 0 ctx ≤ treeRep root (plug ctx .nil) := by
      calc ctxRep root 0 ctx = ctxRep root 0 ctx * 1 := (mul_one _).symm
        _ ≤ ctxRep root 0 ctx * treeRep 0 .nil := Assn.mul_le_mul_of_le le_rfl hnil
        _ ≤ treeRep root (plug ctx .nil) := ctxRep_plug root 0 ctx .nil
    sep_apply hplug
    rw [hinv_2]
    sep_apply treeAssn_intro ⟨hbal0, hbst0⟩ h_1 h_2
    sep_entail
    simp [findResult, ← h_1, hnone]
  · rw [ctxRep_nil]; sep_entail
    have hht := hbal0.height_le_two_log
    rw [h_2] at hht
    simp [findCost, findConst, findStepCost]
    omega

theorem find_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 3 < 2 ^ w)
    (hp : p.procs[f]? = some find) :
    Meets w p f ((findSpec w).withCost fun x _ => findCost x.2) :=
  meets_iff_omeets_none.mpr (find_meetsPriv hw hp (fun _ => false))

theorem find_meetsO {w : ℕ} {p : Program} {f : ℕ} (hw : 3 < 2 ^ w)
    (hp : p.procs[f]? = some find) :
    MeetsO w p f (findSpec w) fun x _ => Nat.log 2 (x.2 + 1) + 1 :=
  MeetsO.of_meets (find_meets hw hp) ⟨findConst, fun _ => le_rfl⟩

end VizingDet.BST
