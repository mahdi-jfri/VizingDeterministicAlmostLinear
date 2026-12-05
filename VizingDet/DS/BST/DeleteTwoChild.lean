module

public import VizingDet.DS.BST.PoolFree
public import VizingDet.DS.BST.RebalanceUp

/-!
# Two-child deletion helper (`deleteTwoChild`)

Given a found node `x` with both children non-empty, pushes `x` and the left spine of `x.right`
onto the scratch path array until reaching the minimum node `s` of `x.right`, copies `(s.key,
s.val)` into `x`, releases `s` back to the pool via `poolFree`, and rebalances bottom-up via
`rebalanceUp`. Returns the new root address.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace VizingDet.BST

/-- Delete a 2-child node `x` by swapping with the leftmost node of its right subtree, freeing
that successor node to `pool`, and rebalancing up `pathBase[0 .. top - 1]`. -/
wram_def deleteTwoChild (poolFree rebalanceUp : ℕ) (pool, pathBase, top, x) {
  mem[pathBase + top] := x
  top := top + 1
  s := mem[x + 3]
  sl := mem[s + 2]
  while sl {
    mem[pathBase + top] := s
    top := top + 1
    s := sl
    sl := mem[s + 2]
  }
  mem[x] := mem[s]
  mem[x + 1] := mem[s + 1]
  sr := mem[s + 3]
  d := poolFree(pool, s)
  res := rebalanceUp(pathBase, top, s, sr)
  return res
}

/-- Parameters of `deleteTwoChild`:
`(ctxAbove, kx, vx, lt, rt, hx, avail, pathBuf, root)`. -/
abbrev DeleteTwoArg := List Frame × ℕ × ℕ × Tree × Tree × ℕ × ℕ × List ℕ × ℕ

/-- Per-step cost while descending the left spine of `x.right`. -/
def delTwoStepCost : ℕ := 45

/-- Total explicit cost of `deleteTwoChild` when the whole tree has height `H` (note the total
path depth pushed onto `pathBuf`, including `ctxAbove`, `x`, and the left spine, is at most `H`). -/
def deleteTwoChildCost (H : ℕ) : ℕ :=
  delTwoStepCost * H + poolFreeCost + rebalanceUpCost H + 120

/-- Specification of `deleteTwoChild`: deletes key `kx` at the 2-child node `x` in
`t0 = plug ctxAbove (.node kx vx lt rt hx)`, frees one node to `poolCore`, and produces
`treeAssn ret (Function.update t0.toMap kx none) (t0.size - 1)`. -/
def deleteTwoChildSpec (w : ℕ) : Spec DeleteTwoArg where
  pre := fun (ctxAbove, kx, vx, lt, rt, hx, avail, pathBuf, root) args =>
    ⨆ (pool : ℕ) (pathBase : ℕ) (x : ℕ),
      let cur := Tree.node kx vx lt rt hx
      let t0 := plug ctxAbove cur
      ⌜args = [pool, pathBase, ctxAbove.length, x] ∧
        cur.IsBalanced ∧ rt ≠ .nil ∧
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

theorem deleteTwoChild_omeets {w : ℕ} {p : Program} {f pf rebUp : ℕ} {isPriv : ℕ → Bool}
    (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some (deleteTwoChild pf rebUp))
    (hpf : OMeets (Oracle.priv isPriv) w p pf ((poolFreeCoreSpec.withCost fun _ _ => poolFreeCost).toOSpec Unit))
    (hrebUp : OMeets (Oracle.priv isPriv) w p rebUp (((rebalanceUpSpec w).withCost fun x _ => rebalanceUpCost x.1.length).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((deleteTwoChildSpec w).withCost fun x _ =>
      deleteTwoChildCost (ctxRootHeight (Tree.node x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1).height x.1)).toOSpec Unit) := by
  sep_enter ⟨ctxAbove, kx, vx, lt, rt, hx, avail, pathBuf, root⟩
    with hcur_bal hrt_ne hcv_ab hbst0 hrh_w hrh_len hpm_ab
  set cur := Tree.node kx vx lt rt hx
  set t0 := plug ctxAbove cur
  set H := ctxRootHeight cur.height ctxAbove
  obtain ⟨hbal_l, hbal_r, hhx_eq, hlr_b, hrl_b⟩ := hcur_bal
  have hcur_ht : cur.height = hx := hhx_eq.symm
  have hlen_ab_lt : ctxAbove.length < pathBuf.length := by
    have := ctxValid_length_add_le hcv_ab
    have hpos : 1 ≤ cur.height := by simp [cur, Tree.height]
    omega
  have hlen_ab_w : ctxAbove.length + 1 < 2 ^ w := by
    have := ctxValid_length_add_le hcv_ab
    have hpos : 1 ≤ cur.height := by simp [cur, Tree.height]
    omega
  sep_apply treeRep_node x kx vx lt rt hx
  cases rt with
  | nil => exact absurd rfl hrt_ne
  | node rk rv rlt rrt rh =>
    sep_apply treeRep_node rp rk rv rlt rrt rh
    iterate 4 sep_step
    let fx : Frame := ⟨.right, x, kx, vx, lt, lp, hx⟩
    have hfx_cv : CtxValid (Tree.node rk rv rlt rrt rh).height (fx :: ctxAbove) := by
      refine ⟨hbal_l, hlr_b, hrl_b, ?_, ?_⟩
      · simp only [fx, hhx_eq]
      · simpa [fx, cur, Tree.height_node, hhx_eq] using hcv_ab
    have hfx_rh : ctxRootHeight (Tree.node rk rv rlt rrt rh).height (fx :: ctxAbove) = H := by
      simp [ctxRootHeight, fx, H, cur, Tree.height_node, hhx_eq]
    have hpm_fx : PathMatches (pathBuf.set ctxAbove.length x) (fx :: ctxAbove) :=
      pathMatches_push fx hpm_ab hlen_ab_lt
    -- Loop state: `(sk, sv, slT, srT, sh, sAddr, slAddr, srAddr, ctxBelow, buf)`
    -- Registers: `[pool, pathBase, top, x, s, sl, sr, d, res]`
    sep_while
      (fun (st : ℕ × ℕ × Tree × Tree × ℕ × ℕ × ℕ × ℕ × List Frame × List ℕ) =>
        let sk := st.1
        let sv := st.2.1
        let slT := st.2.2.1
        let srT := st.2.2.2.1
        let sh := st.2.2.2.2.1
        let sAddr := st.2.2.2.2.2.1
        let slAddr := st.2.2.2.2.2.2.1
        let srAddr := st.2.2.2.2.2.2.2.1
        let ctxBelow := st.2.2.2.2.2.2.2.2.1
        let buf := st.2.2.2.2.2.2.2.2.2
        let sNode := Tree.node sk sv slT srT sh
        (⟨[pool, pathBase, ctxBelow.length + (ctxAbove.length + 1), x, sAddr, slAddr, 0, 0, 0], (),
          sAddr ≠ 0 ∧ sNode.IsBalanced ∧ AllLeft ctxBelow ∧
          CtxValid sNode.height ctxBelow ∧
          plug ctxBelow sNode = Tree.node rk rv rlt rrt rh ∧
          ctxRootHeight sNode.height ctxBelow = (Tree.node rk rv rlt rrt rh).height ∧
          buf.length = pathBuf.length ∧
          PathMatches buf (ctxBelow ++ fx :: ctxAbove),
          (delTwoStepCost * sNode.height + poolFreeCost + rebalanceUpCost H + 70 : ℕ),
          [poolCore pool avail, Assn.list pathBase buf,
            ctxRep root x ctxAbove,
            x ↦ kx, x + 1 ↦ vx, x + 2 ↦ lp, x + 3 ↦ rp, x + 4 ↦ hx, treeRep lp lt,
            ctxRep rp sAddr ctxBelow,
            sAddr ↦ sk, sAddr + 1 ↦ sv, sAddr + 2 ↦ slAddr, sAddr + 3 ↦ srAddr, sAddr + 4 ↦ sh,
            treeRep slAddr slT, treeRep srAddr srT]⟩ : OSInv Unit))
      (fun st => (Tree.node st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1).height)
      from (rk, rv, rlt, rrt, rh, rp, lp_1, rp_1, [], pathBuf.set ctxAbove.length x)
      with ⟨sk, sv, slT, srT, sh, sAddr, slAddr, srAddr, ctxBelow, buf⟩
    · -- Loop body: `slAddr ≠ 0`, descend left!
      obtain ⟨hbal_sl, hbal_sr, hsh_eq, hsl_sr, hsr_sl⟩ := hinv_1
      cases slT with
      | nil =>
        sep_apply treeRep_nil_contra hcond
        exact False.elim h_2
      | node slk slv sll slr slh =>
        have hcv_all : CtxValid (Tree.node sk sv (.node slk slv sll slr slh) srT sh).height
            (ctxBelow ++ fx :: ctxAbove) := by
          apply ctxValid_append_rootHeight hinv_3
          rw [hinv_5]; exact hfx_cv
        have hrh_all : ctxRootHeight (Tree.node sk sv (.node slk slv sll slr slh) srT sh).height
            (ctxBelow ++ fx :: ctxAbove) = H := by
          have : ∀ (c1 c2 : List Frame) (h1 : ℕ),
              ctxRootHeight h1 (c1 ++ c2) = ctxRootHeight (ctxRootHeight h1 c1) c2 := by
            intro c1; induction c1 with
            | nil => intro _ _; rfl
            | cons _ _ ih => intro c2 _; exact ih c2 _
          rw [this, hinv_5, hfx_rh]
        have htop_lt : ctxBelow.length + (ctxAbove.length + 1) < buf.length := by
          have := ctxValid_length_add_le hcv_all
          rw [hrh_all, List.length_append, List.length_cons] at this
          have hpos : 1 ≤ (Tree.node sk sv (.node slk slv sll slr slh) srT sh).height := by
            simp [Tree.height]
          omega
        have htop_w : ctxBelow.length + (ctxAbove.length + 1) + 1 < 2 ^ w := by
          have := ctxValid_length_add_le hcv_all
          rw [hrh_all, List.length_append, List.length_cons] at this
          have hpos : 1 ≤ (Tree.node sk sv (.node slk slv sll slr slh) srT sh).height := by
            simp [Tree.height]
          omega
        sep_apply treeRep_node slAddr slk slv sll slr slh
        iterate 4 sep_step
        let fs_fr : Frame := ⟨.left, sAddr, sk, sv, srT, srAddr, sh⟩
        have hfr : (sAddr ↦ sk) * (sAddr + 1 ↦ sv) * (sAddr + 2 ↦ slAddr) *
            (sAddr + 3 ↦ srAddr) * (sAddr + 4 ↦ sh) * treeRep srAddr srT *
            ctxRep rp sAddr ctxBelow ≤ ctxRep rp slAddr (fs_fr :: ctxBelow) := by
          simp only [ctxRep_cons, Frame.rep, fs_fr]
          rw [Assn.pure_of_holds hinv, one_mul]
        sep_apply hfr
        sep_exists (slk, slv, sll, slr, slh, slAddr, lp_2, rp_2, fs_fr :: ctxBelow,
          buf.set (ctxBelow.length + (ctxAbove.length + 1)) sAddr)
        · simp [delTwoStepCost, Tree.height_node, Nat.mul_add]; omega
        · simp [Tree.height_node]
        · exact ⟨rfl, hinv_2⟩
        · refine ⟨hbal_sr, hsr_sl, hsl_sr, ?_, ?_⟩
          · simp only [fs_fr, hsh_eq, max_comm]
          · simpa [fs_fr, Tree.height_node, hsh_eq] using hinv_3
        · simpa [ctxRootHeight, fs_fr, Tree.height_node, hsh_eq] using hinv_5
        · have hlen_eq : (ctxBelow ++ fx :: ctxAbove).length = ctxBelow.length + (ctxAbove.length + 1) := by
            simp
          rw [← hlen_eq]
          exact pathMatches_push fs_fr hinv_7 (by omega)
    · -- Loop exit: `slAddr = 0`, `sAddr` is the leftmost successor node!
      obtain ⟨hbal_sl, hbal_sr, hsh_eq, hsl_sr, hsr_sl⟩ := hinv_1
      sep_apply treeRep_zero_le
      subst h_2
      -- Update `mem[x] := mem[s]`, `mem[x + 1] := mem[s + 1]`, `sr := mem[s + 3]`
      iterate 3 sep_step
      let fx' : Frame := ⟨.right, x, sk, sv, lt, lp, hx⟩
      have hfx'_rep : (x ↦ sk) * (x + 1 ↦ sv) * (x + 2 ↦ lp) * (x + 3 ↦ rp) * (x + 4 ↦ hx) *
          treeRep lp lt ≤ fx'.rep rp := by
        simp only [Frame.rep, fx']
        rw [Assn.pure_of_holds h, one_mul]
      sep_apply hfx'_rep
      sep_apply (ctxRep_cons root rp fx' ctxAbove).symm
      sep_apply ctxRep_append root rp sAddr ctxBelow (fx' :: ctxAbove)
      sep_apply pointsTo_star_ctxRep_topSibNe sAddr sk root sAddr (ctxBelow ++ fx' :: ctxAbove)
      have htop_ne : TopSibNe sAddr (ctxBelow ++ fx' :: ctxAbove) := h_2 hinv
      sep_apply pointsTo5_le_block5 sAddr sk sv 0 srAddr sh
      -- Call `poolFree(pool, s)`
      sep_step
      -- Prepare preconditions for `rebalanceUp(pathBase, top, s, sr)`
      have hfx'_cv : CtxValid (Tree.node rk rv rlt rrt rh).height (fx' :: ctxAbove) :=
        ctxValid_update_kv sk sv hfx_cv
      have hcv_all : CtxValid (Tree.node sk sv .nil srT sh).height (ctxBelow ++ fx' :: ctxAbove) := by
        apply ctxValid_append_rootHeight hinv_3
        rw [hinv_5]; exact hfx'_cv
      have hrh_all : ctxRootHeight (Tree.node sk sv .nil srT sh).height (ctxBelow ++ fx' :: ctxAbove) = H := by
        have : ∀ (c1 c2 : List Frame) (h1 : ℕ),
            ctxRootHeight h1 (c1 ++ c2) = ctxRootHeight (ctxRootHeight h1 c1) c2 := by
          intro c1; induction c1 with
          | nil => intro _ _; rfl
          | cons _ _ ih => intro c2 _; exact ih c2 _
        rw [this, hinv_5]
        simpa [ctxRootHeight, fx', fx] using hfx_rh
      have hlen_all : (ctxBelow ++ fx' :: ctxAbove).length = ctxBelow.length + (ctxAbove.length + 1) := by
        simp
      have hlen_all_le : (ctxBelow ++ fx' :: ctxAbove).length ≤ H := by
        have := ctxValid_length_add_le hcv_all
        omega
      have hpm_all : PathMatches buf (ctxBelow ++ fx' :: ctxAbove) := by
        intro i hi
        have hpm := hinv_7 i (by simpa using hi)
        rw [hpm]
        congr 1
        have hmap_eq : (ctxBelow ++ fx' :: ctxAbove).reverse.map Frame.addr =
            (ctxBelow ++ fx :: ctxAbove).reverse.map Frame.addr := by
          simp [fx', fx]
        have h1 := congrArg (fun l => l[i]?) hmap_eq
        rw [List.getElem?_map, List.getElem?_map,
          List.getElem?_eq_getElem (by simp at hi ⊢; omega),
          List.getElem?_eq_getElem (by simp at hi ⊢; omega)] at h1
        exact (Option.some.inj h1).symm
      have hsr_h1 : srT.height ≤ (Tree.node sk sv .nil srT sh).height + 1 := by
        simp [Tree.height]; omega
      have hsr_h2 : (Tree.node sk sv .nil srT sh).height ≤ srT.height + 1 := by
        simp [Tree.height]
      -- Call `rebalanceUp(pathBase, top, s, sr)`
      rw [← hlen_all]
      sep_step from (ctxBelow ++ fx' :: ctxAbove, srT, (Tree.node sk sv .nil srT sh).height, buf, root)
      sep_run
      -- Assemble final AVL tree
      have hfinal_bal := rebalanceUpTree_isBalanced hcv_all hbal_sr hsr_h1 hsr_h2
      have hfinal_ino : (rebalanceUpTree (ctxBelow ++ fx' :: ctxAbove) srT).inorder =
          (plug (ctxBelow ++ fx' :: ctxAbove) srT).inorder :=
        inorder_rebalanceUpTree _ _
      have hbst_orig' : (plug ctxAbove (.node kx vx lt (plug ctxBelow (.node sk sv .nil srT sh)) hx)).IsBST := by
        rw [hinv_4]; exact hbst0
      obtain ⟨hbst_del, _, hmap_del, hsz_del⟩ :=
        plug_delete_two_child (a := x) (lp := lp) hinv_2 hbst_orig'
      have hfinal_avl : (rebalanceUpTree (ctxBelow ++ fx' :: ctxAbove) srT).IsAVL :=
        ⟨hfinal_bal.1, (Tree.isBST_iff_of_inorder_eq hfinal_ino).mpr hbst_del⟩
      have hfinal_map : (rebalanceUpTree (ctxBelow ++ fx' :: ctxAbove) srT).toMap =
          Function.update t0.toMap kx none := by
        rw [Tree.toMap_eq_of_inorder_eq hfinal_ino, hmap_del, hinv_4]
      have hfinal_sz : (rebalanceUpTree (ctxBelow ++ fx' :: ctxAbove) srT).size = t0.size - 1 := by
        rw [Tree.size_eq_of_inorder_eq hfinal_ino, hsz_del, hinv_4]
      sep_apply treeAssn_intro hfinal_avl hfinal_map hfinal_sz
      sep_apply Assn.list_le_block hinv_6
      sep_entail
      simp only [rebalanceUpCost]
      have hle_c : rebalanceUpStepCost * (ctxBelow ++ fx' :: ctxAbove).length ≤ rebalanceUpStepCost * H :=
        Nat.mul_le_mul_left _ hlen_all_le
      omega
    · rw [ctxRep_nil]; sep_entail
      have hr_le_H : (Tree.node rk rv rlt rrt rh).height ≤ H := by
        have := ctxValid_length_add_le hfx_cv
        omega
      have hle_d : delTwoStepCost * (Tree.node rk rv rlt rrt rh).height ≤ delTwoStepCost * H :=
        Nat.mul_le_mul_left _ hr_le_H
      simp only [deleteTwoChildCost]
      omega

theorem deleteTwoChild_meets {w : ℕ} {p : Program} {f pf rebUp : ℕ} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some (deleteTwoChild pf rebUp))
    (hpf : Meets w p pf (poolFreeCoreSpec.withCost fun _ _ => poolFreeCost))
    (hrebUp : Meets w p rebUp ((rebalanceUpSpec w).withCost fun x _ => rebalanceUpCost x.1.length)) :
    Meets w p f ((deleteTwoChildSpec w).withCost fun x _ =>
      deleteTwoChildCost (ctxRootHeight (Tree.node x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1).height x.1)) :=
  meets_iff_omeets_none.mpr (deleteTwoChild_omeets hw hp
    (meets_iff_omeets_none.mp hpf) (meets_iff_omeets_none.mp hrebUp))

end VizingDet.BST
