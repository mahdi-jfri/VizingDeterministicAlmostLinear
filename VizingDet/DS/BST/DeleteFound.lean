module

public import VizingDet.DS.BST.DeleteTwoChild

/-!
# Dispatching deletion at a found node (`deleteFound`)

Given a found node `x` holding key `kx` along with its ancestor zipper `ctxAbove` and scratch
array `pathBase`:
- If `x.left = 0`, frees `x` and either returns `x.right` (when `x` was the root) or rebalances up
  from `x.right`.
- Else if `x.right = 0`, frees `x` and either returns `x.left` (when `x` was the root) or
  rebalances up from `x.left`.
- Else calls `deleteTwoChild`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace VizingDet.BST

/-- Delete the node at `x`, whose ancestor path is in `pathBase[0 .. top - 1]`. Returns the new
root address. -/
wram_def deleteFound (poolFree rebalanceUp deleteTwoChild : ℕ) (pool, pathBase, top, x) {
  l := mem[x + 2]
  r := mem[x + 3]
  if l == 0 {
    d := poolFree(pool, x)
    if top == 0 {
      return r
    } else {
      res := rebalanceUp(pathBase, top, x, r)
      return res
    }
  } else {
    if r == 0 {
      d := poolFree(pool, x)
      if top == 0 {
        return l
      } else {
        res := rebalanceUp(pathBase, top, x, l)
        return res
      }
    } else {
      res := deleteTwoChild(pool, pathBase, top, x)
      return res
    }
  }
}

/-- Explicit cost of `deleteFound` for a tree of height `H`. -/
def deleteFoundCost (H : ℕ) : ℕ := deleteTwoChildCost H + 60

/-- Specification of `deleteFound`: same as `deleteTwoChildSpec` without the `rt ≠ .nil`
requirement. -/
def deleteFoundSpec (w : ℕ) : Spec DeleteTwoArg where
  pre := fun (ctxAbove, kx, vx, lt, rt, hx, avail, pathBuf, root) args =>
    ⨆ (pool : ℕ) (pathBase : ℕ) (x : ℕ),
      let cur := Tree.node kx vx lt rt hx
      let t0 := plug ctxAbove cur
      ⌜args = [pool, pathBase, ctxAbove.length, x] ∧
        cur.IsBalanced ∧
        CtxValid cur.height ctxAbove ∧ t0.IsBST ∧
        ctxRootHeight cur.height ctxAbove + 2 < 2 ^ w ∧
        ctxRootHeight cur.height ctxAbove ≤ pathBuf.length ∧
        PathMatches pathBuf ctxAbove⌝ *
      poolCore pool avail * Assn.list pathBase pathBuf *
      ctxRep root x ctxAbove * treeRep x cur
  post := fun (ctxAbove, kx, vx, lt, rt, hx, avail, pathBuf, _) args ret =>
    ⨆ (pool : ℕ) (pathBase : ℕ) (x : ℕ),
      let t0 := plug ctxAbove (.node kx vx lt rt hx)
      ⌜args = [pool, pathBase, ctxAbove.length, x]⌝ *
      poolCore pool (avail + 1) * Assn.block pathBase pathBuf.length *
      treeAssn ret (Function.update t0.toMap kx none) (t0.size - 1)

theorem deleteFound_omeets {w : ℕ} {p : Program} {f pf rebUp dtc : ℕ} {isPriv : ℕ → Bool}
    (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some (deleteFound pf rebUp dtc))
    (hpf : OMeets (Oracle.priv isPriv) w p pf ((poolFreeCoreSpec.withCost fun _ _ => poolFreeCost).toOSpec Unit))
    (hrebUp : OMeets (Oracle.priv isPriv) w p rebUp (((rebalanceUpSpec w).withCost fun x _ => rebalanceUpCost x.1.length).toOSpec Unit))
    (hdtc : OMeets (Oracle.priv isPriv) w p dtc (((deleteTwoChildSpec w).withCost fun x _ =>
      deleteTwoChildCost (ctxRootHeight (Tree.node x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1).height x.1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((deleteFoundSpec w).withCost fun x _ =>
      deleteFoundCost (ctxRootHeight (Tree.node x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1).height x.1)).toOSpec Unit) := by
  sep_enter ⟨ctxAbove, kx, vx, lt, rt, hx, avail, pathBuf, root⟩
    with hcur_bal hcv_ab hbst0 hrh_w hrh_len hpm_ab
  set cur := Tree.node kx vx lt rt hx
  set t0 := plug ctxAbove cur
  set H := ctxRootHeight cur.height ctxAbove
  obtain ⟨hbal_l, hbal_r, hhx_eq, hlr_b, hrl_b⟩ := hcur_bal
  have hlen_le_H : ctxAbove.length ≤ H := by
    have := ctxValid_length_add_le hcv_ab; omega
  sep_apply treeRep_node x kx vx lt rt hx
  sep_step
  sep_step
  sep_step
  · -- Branch 1: `l == 0` (`lt = .nil`)
    subst hcond
    sep_apply treeRep_zero_le
    subst h_1
    sep_apply pointsTo_star_ctxRep_topSibNe x kx root x ctxAbove
    have htop_ne : TopSibNe x ctxAbove := h_1 h
    sep_apply pointsTo5_le_block5 x kx vx 0 rp hx
    sep_step
    obtain ⟨hbst_del, _, hmap_del, hsz_del⟩ := plug_delete_left_nil hbst0
    sep_step
    · -- `top == 0` (`ctxAbove = []`)
      cases ctxAbove with
      | nil =>
        sep_run
        sep_apply treeAssn_intro ⟨hbal_r, hbst_del⟩ hmap_del hsz_del
        sep_apply Assn.list_le_block (rfl : pathBuf.length = pathBuf.length)
        sep_entail
        simp only [deleteFoundCost, deleteTwoChildCost, rebalanceUpCost]; omega
      | cons _ _ => simp at hcond
    · -- `top ≠ 0`: rebalance up from `rt`
      have hrt_h1 : rt.height ≤ (Tree.node kx vx .nil rt hx).height + 1 := by
        simp [Tree.height]; omega
      have hrt_h2 : (Tree.node kx vx .nil rt hx).height ≤ rt.height + 1 := by
        simp [Tree.height]
      sep_step from (ctxAbove, rt, (Tree.node kx vx .nil rt hx).height, pathBuf, root)
      sep_run
      have hfinal_bal := rebalanceUpTree_isBalanced hcv_ab hbal_r hrt_h1 hrt_h2
      have hfinal_ino := inorder_rebalanceUpTree ctxAbove rt
      have hfinal_avl : (rebalanceUpTree ctxAbove rt).IsAVL :=
        ⟨hfinal_bal.1, (Tree.isBST_iff_of_inorder_eq hfinal_ino).mpr hbst_del⟩
      have hfinal_map : (rebalanceUpTree ctxAbove rt).toMap = Function.update t0.toMap kx none := by
        rw [Tree.toMap_eq_of_inorder_eq hfinal_ino, hmap_del]
      have hfinal_sz : (rebalanceUpTree ctxAbove rt).size = t0.size - 1 := by
        rw [Tree.size_eq_of_inorder_eq hfinal_ino, hsz_del]
      sep_apply treeAssn_intro hfinal_avl hfinal_map hfinal_sz
      sep_apply Assn.list_le_block (rfl : pathBuf.length = pathBuf.length)
      sep_entail
      simp only [deleteFoundCost, deleteTwoChildCost, rebalanceUpCost]
      have hle_c : rebalanceUpStepCost * ctxAbove.length ≤ rebalanceUpStepCost * H :=
        Nat.mul_le_mul_left _ hlen_le_H
      omega
  · -- `l ≠ 0`: test `r == 0`
    sep_step
    · -- Branch 2: `r == 0` (`rt = .nil`)
      subst hcond_1
      sep_apply treeRep_zero_le
      subst h_1
      sep_apply pointsTo_star_ctxRep_topSibNe x kx root x ctxAbove
      have htop_ne : TopSibNe x ctxAbove := h_1 h
      sep_apply pointsTo5_le_block5 x kx vx lp 0 hx
      sep_step
      obtain ⟨hbst_del, _, hmap_del, hsz_del⟩ := plug_delete_right_nil hbst0
      sep_step
      · -- `top == 0` (`ctxAbove = []`)
        cases ctxAbove with
        | nil =>
          sep_run
          sep_apply treeAssn_intro ⟨hbal_l, hbst_del⟩ hmap_del hsz_del
          sep_apply Assn.list_le_block (rfl : pathBuf.length = pathBuf.length)
          sep_entail
          simp only [deleteFoundCost, deleteTwoChildCost, rebalanceUpCost]; omega
        | cons _ _ => simp at hcond_1
      · -- `top ≠ 0`: rebalance up from `lt`
        have hlt_h1 : lt.height ≤ (Tree.node kx vx lt .nil hx).height + 1 := by
          simp [Tree.height]; omega
        have hlt_h2 : (Tree.node kx vx lt .nil hx).height ≤ lt.height + 1 := by
          simp [Tree.height]
        sep_step from (ctxAbove, lt, (Tree.node kx vx lt .nil hx).height, pathBuf, root)
        sep_run
        have hfinal_bal := rebalanceUpTree_isBalanced hcv_ab hbal_l hlt_h1 hlt_h2
        have hfinal_ino := inorder_rebalanceUpTree ctxAbove lt
        have hfinal_avl : (rebalanceUpTree ctxAbove lt).IsAVL :=
          ⟨hfinal_bal.1, (Tree.isBST_iff_of_inorder_eq hfinal_ino).mpr hbst_del⟩
        have hfinal_map : (rebalanceUpTree ctxAbove lt).toMap = Function.update t0.toMap kx none := by
          rw [Tree.toMap_eq_of_inorder_eq hfinal_ino, hmap_del]
        have hfinal_sz : (rebalanceUpTree ctxAbove lt).size = t0.size - 1 := by
          rw [Tree.size_eq_of_inorder_eq hfinal_ino, hsz_del]
        sep_apply treeAssn_intro hfinal_avl hfinal_map hfinal_sz
        sep_apply Assn.list_le_block (rfl : pathBuf.length = pathBuf.length)
        sep_entail
        simp only [deleteFoundCost, deleteTwoChildCost, rebalanceUpCost]
        have hle_c : rebalanceUpStepCost * ctxAbove.length ≤ rebalanceUpStepCost * H :=
          Nat.mul_le_mul_left _ hlen_le_H
        omega
    · -- Branch 3: `l ≠ 0 ∧ r ≠ 0`, call `deleteTwoChild`
      sep_apply treeRep_ne_zero_height_pos hcond_1
      have hrt_ne : rt ≠ .nil := fun hr0 => by rw [hr0] at h_1; simp [Tree.height] at h_1
      sep_apply treeRep_node_intro (r := x) (k := kx) (v := vx) (lp := lp) (rp := rp)
        (h := hx) (l := lt) (rt := rt) h
      sep_run
      simp only [deleteFoundCost, H, cur]; omega

theorem deleteFound_meets {w : ℕ} {p : Program} {f pf rebUp dtc : ℕ} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some (deleteFound pf rebUp dtc))
    (hpf : Meets w p pf (poolFreeCoreSpec.withCost fun _ _ => poolFreeCost))
    (hrebUp : Meets w p rebUp ((rebalanceUpSpec w).withCost fun x _ => rebalanceUpCost x.1.length))
    (hdtc : Meets w p dtc ((deleteTwoChildSpec w).withCost fun x _ =>
      deleteTwoChildCost (ctxRootHeight (Tree.node x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1).height x.1))) :
    Meets w p f ((deleteFoundSpec w).withCost fun x _ =>
      deleteFoundCost (ctxRootHeight (Tree.node x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1).height x.1)) :=
  meets_iff_omeets_none.mpr (deleteFound_omeets hw hp
    (meets_iff_omeets_none.mp hpf) (meets_iff_omeets_none.mp hrebUp)
    (meets_iff_omeets_none.mp hdtc))

end VizingDet.BST
