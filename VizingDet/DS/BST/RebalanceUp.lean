module

public import VizingDet.DS.BST.Rebalance

/-!
# Bottom-up AVL rebalancing along a zipper (`rebalanceUp`)

Walks back up the ancestor path recorded in the scratch array `pathBase[0 .. top - 1]`, updating
each parent's child pointer (`mem[p + 2] == oldChild` identifies left vs right using heap
disjointness `TopSibNe`) and invoking `rebalance(p)` at each level. Shared by both `bstInsert`
and `bstDelete`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace VizingDet.BST

/-- Walk up `top` ancestors stored in `mem[pathBase .. pathBase + top - 1]`, linking `newChild`
in place of `oldChild` and locally rebalancing each ancestor. Returns the new root address. -/
wram_def rebalanceUp (rebalance : ℕ) (pathBase, top, oldChild, newChild) {
  while top {
    top := top - 1
    p := mem[pathBase + top]
    if mem[p + 2] == oldChild {
      mem[p + 2] := newChild
    } else {
      mem[p + 3] := newChild
    }
    oldChild := p
    newChild := rebalance(p)
  }
  return newChild
}

/-- Parameters of `rebalanceUp`: `(ctx, newT, oldH, pathBuf, root)`. -/
abbrev RebalanceUpArg := List Frame × Tree × ℕ × List ℕ × ℕ

/-- Cost per ancestor level in `rebalanceUp`. -/
def rebalanceUpStepCost : ℕ := rebalanceCost + 55

/-- Constant overhead of `rebalanceUp`. -/
def rebalanceUpBaseCost : ℕ := 20

/-- Total explicit cost of `rebalanceUp` for a zipper of length `d`. -/
def rebalanceUpCost (d : ℕ) : ℕ := rebalanceUpStepCost * d + rebalanceUpBaseCost

/-- Specification of `rebalanceUp`: folds `rebalance` upward along `ctx`, matching
`rebalanceUpTree ctx newT` in `rebalanceUpCost ctx.length` steps. -/
def rebalanceUpSpec (w : ℕ) : Spec RebalanceUpArg where
  pre := fun (ctx, newT, oldH, pathBuf, root) args =>
    ⨆ (pathBase : ℕ) (oldChild : ℕ) (newChild : ℕ),
      ⌜args = [pathBase, ctx.length, oldChild, newChild] ∧
        oldChild ≠ 0 ∧ TopSibNe oldChild ctx ∧
        CtxValid oldH ctx ∧
        newT.IsBalanced ∧ newT.height ≤ oldH + 1 ∧ oldH ≤ newT.height + 1 ∧
        ctxRootHeight oldH ctx + 2 < 2 ^ w ∧
        ctx.length ≤ pathBuf.length ∧ PathMatches pathBuf ctx⌝ *
      Assn.list pathBase pathBuf * ctxRep root oldChild ctx * treeRep newChild newT
  post := fun (ctx, newT, _, pathBuf, _) args ret =>
    ⨆ (pathBase : ℕ) (oldChild : ℕ) (newChild : ℕ),
      ⌜args = [pathBase, ctx.length, oldChild, newChild]⌝ *
      Assn.list pathBase pathBuf * treeRep ret (rebalanceUpTree ctx newT)

theorem rebalanceUp_omeets {w : ℕ} {p : Program} {f reb : ℕ} {isPriv : ℕ → Bool} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some (rebalanceUp reb))
    (hreb : OMeets (Oracle.priv isPriv) w p reb (((rebalanceSpec w).withCost fun _ _ => rebalanceCost).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((rebalanceUpSpec w).withCost fun x _ => rebalanceUpCost x.1.length).toOSpec Unit) := by
  sep_enter ⟨ctx0, newT0, oldH0, pathBuf, root⟩
    with hold0 htop0 hcv0 hbn0 h1_0 h2_0 hrh0 hlen0 hpm0
  -- Loop state: `(ctx, newT, oldH, oldChild, newChild, pReg)`
  sep_while
    (fun (st : List Frame × Tree × ℕ × ℕ × ℕ × ℕ) =>
      (⟨[pathBase, st.1.length, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2], (),
        st.2.2.2.1 ≠ 0 ∧ TopSibNe st.2.2.2.1 st.1 ∧
        CtxValid st.2.2.1 st.1 ∧
        st.2.1.IsBalanced ∧ st.2.1.height ≤ st.2.2.1 + 1 ∧ st.2.2.1 ≤ st.2.1.height + 1 ∧
        ctxRootHeight st.2.2.1 st.1 ≤ ctxRootHeight oldH0 ctx0 ∧
        st.1.length ≤ pathBuf.length ∧ PathMatches pathBuf st.1 ∧
        rebalanceUpTree st.1 st.2.1 = rebalanceUpTree ctx0 newT0,
        (rebalanceUpStepCost * st.1.length + 10 : ℕ),
        [Assn.list pathBase pathBuf, ctxRep root st.2.2.2.1 st.1,
          treeRep st.2.2.2.2.1 st.2.1]⟩ : OSInv Unit))
    (fun st => st.1.length)
    from (ctx0, newT0, oldH0, oldChild, newChild, 0)
    with ⟨ctx, newT, oldH, oc, nc, pReg⟩
  · -- Loop body: `ctx.length ≠ 0`, so `ctx = f :: fs`
    cases ctx with
    | nil => simp at hcond
    | cons fr fs =>
      obtain ⟨hsib, hs1, hs2, hfht, hcv_fs⟩ := hinv_2
      have hcap : fs.length < pathBuf.length := by simp at hinv_7; omega
      obtain ⟨hbuf_eq, hpm_fs⟩ := pathMatches_pop hinv_8 hcap
      sep_apply ctxRep_cons root oc fr fs
      sep_apply frameRep_star_ctxRep_topSibNe root oc fr fs
      -- `h` is `TopSibNe fr.addr fs`
      have hfr_ht_le : fr.ht ≤ ctxRootHeight oldH0 ctx0 := by
        have hle := ctxValid_length_add_le hcv_fs
        simp only [ctxRootHeight] at hinv_6
        omega
      have hmax_lt : max newT.height fr.sib.height + 2 < 2 ^ w := by omega
      have hmax_lt' : max fr.sib.height newT.height + 2 < 2 ^ w := by omega
      cases hdir : fr.dir with
      | left =>
        simp only [Frame.rep, hdir]
        sep_step
        sep_step
        have hp_eq : p_1 = fr.addr := hp_1.trans hbuf_eq
        subst hp_eq
        sep_step
        sep_step
        sep_step
        sep_apply treeRep_node_intro (r := fr.addr) (k := fr.key) (v := fr.val)
          (lp := nc) (rp := fr.sibAddr) (h := fr.ht) (l := newT) (rt := fr.sib) h_1
        have hreb_res := rebalanceTree_height_diff_le_one (k := fr.key) (v := fr.val) (h := fr.ht)
          hinv_3 hsib (Or.inl ⟨hinv_4, hinv_5, rfl⟩) ⟨hs1, hs2⟩ hfht
        sep_step
        sep_exists (fs, rebalanceTree (Tree.node fr.key fr.val newT fr.sib fr.ht), fr.ht, fr.addr, newChild_1, fr.addr)
        · simp only [rebalanceUpStepCost, Nat.mul_add, Nat.mul_one]; push_cast; omega
        · exact hreb_res.1
        · rw [← hinv_9, rebalanceUpTree_cons, Frame.plug, hdir]
      | right =>
        simp only [Frame.rep, hdir]
        have hne_sib : fr.sibAddr ≠ oc := hinv_1 hdir
        sep_step
        sep_step
        have hp_eq : p_1 = fr.addr := hp_1.trans hbuf_eq
        subst hp_eq
        sep_step
        sep_step
        sep_step
        sep_apply treeRep_node_intro (r := fr.addr) (k := fr.key) (v := fr.val)
          (lp := fr.sibAddr) (rp := nc) (h := fr.ht) (l := fr.sib) (rt := newT) h_1
        have hreb_res := rebalanceTree_height_diff_le_one (k := fr.key) (v := fr.val) (h := fr.ht)
          hsib hinv_3 (Or.inr ⟨hinv_4, hinv_5, rfl⟩) ⟨hs1, hs2⟩ hfht
        sep_step
        sep_exists (fs, rebalanceTree (Tree.node fr.key fr.val fr.sib newT fr.ht), fr.ht, fr.addr, newChild_1, fr.addr)
        · simp only [rebalanceUpStepCost, Nat.mul_add, Nat.mul_one]; push_cast; omega
        · exact hreb_res.1
        · rw [← hinv_9, rebalanceUpTree_cons, Frame.plug, hdir]
  · -- Loop exit: `ctx.length = 0`, so `ctx = []`
    cases ctx with
    | nil =>
      rw [rebalanceUpTree_nil] at hinv_9
      rw [hinv_9]
      sep_run
    | cons _ _ => simp at hcond
  · simp [rebalanceUpCost, rebalanceUpBaseCost]

theorem rebalanceUp_meets {w : ℕ} {p : Program} {f reb : ℕ} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some (rebalanceUp reb))
    (hreb : Meets w p reb ((rebalanceSpec w).withCost fun _ _ => rebalanceCost)) :
    Meets w p f ((rebalanceUpSpec w).withCost fun x _ => rebalanceUpCost x.1.length) :=
  meets_iff_omeets_none.mpr (rebalanceUp_omeets hw hp (meets_iff_omeets_none.mp hreb))

end VizingDet.BST
