module

public import VizingDet.DS.BST.DeleteFound

/-!
# Deletion from an AVL search tree (`delete`)

Removes key `k` from the tree rooted at `root` (leaving the tree unchanged if `k` is not present,
else releasing one node back to `pool` and rebalancing bottom-up via `deleteFound`). Returns the
new root address in `deleteConst * (Nat.log 2 (s + 1) + 1)` steps, with no recursion.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace VizingDet.BST

/-- Delete key `k` from the AVL tree rooted at `root`, releasing any removed node to `pool`;
returns the new root address. -/
wram_def delete (deleteFound : ℕ) (pool, root, k) {
  if root == 0 {
    return 0
  } else {
    pathBase := pool + 2
    top := 0
    cur := root
    while cur {
      ck := mem[cur]
      if k == ck {
        res := deleteFound(pool, pathBase, top, cur)
        return res
      } else {
        mem[pathBase + top] := cur
        top := top + 1
        if k < ck {
          cur := mem[cur + 2]
        } else {
          cur := mem[cur + 3]
        }
      }
    }
    return root
  }
}

/-- Parameters of `delete`: `(m, s, avail, stackCap)`. -/
abbrev DeleteArg := (ℕ → Option ℕ) × ℕ × ℕ × ℕ

/-- Specification of `delete`: removes `k` from `(m, s)` (no-op if absent), returns the new root
address, and increments `avail` by `1` iff `k` was present. Requires scratch capacity
`2 * Nat.log 2 (s + 1) ≤ stackCap`. -/
def deleteSpec : Spec DeleteArg where
  pre := fun (m, s, avail, stackCap) args =>
    ⨆ (pool : ℕ) (root : ℕ) (k : ℕ),
      ⌜args = [pool, root, k] ∧ 2 * Nat.log 2 (s + 1) ≤ stackCap⌝ *
      poolAssn pool avail stackCap * treeAssn root m s
  post := fun (m, s, avail, stackCap) args ret =>
    ⨆ (pool : ℕ) (root : ℕ) (k : ℕ),
      ⌜args = [pool, root, k]⌝ *
      poolAssn pool (if (m k).isSome then avail + 1 else avail) stackCap *
      treeAssn ret (Function.update m k none) (if (m k).isSome then s - 1 else s)

/-- Per-level search credit budget of `delete`. -/
def deleteDownStepCost : ℕ := 50

/-- Explicit multiplicative constant `A` in `deleteCost s = A * (Nat.log 2 (s + 1) + 1)`. -/
def deleteConst : ℕ :=
  2 * (deleteDownStepCost + delTwoStepCost + rebalanceUpStepCost) +
    poolFreeCost + rebalanceUpBaseCost + 240

/-- Explicit cost of `delete`: `deleteConst * (Nat.log 2 (s + 1) + 1)`. -/
def deleteCost (s : ℕ) : ℕ := deleteConst * (Nat.log 2 (s + 1) + 1)

theorem delete_omeets {w : ℕ} {p : Program} {f df : ℕ} {isPriv : ℕ → Bool} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some (delete df))
    (hdf : OMeets (Oracle.priv isPriv) w p df (((deleteFoundSpec w).withCost fun x _ =>
      deleteFoundCost (ctxRootHeight (Tree.node x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1).height x.1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f ((deleteSpec.withCost fun x _ => deleteCost x.2.1).toOSpec Unit) := by
  sep_enter ⟨m, s, avail, stackCap⟩ with hscap
  sep_apply poolAssn_eq pool avail stackCap
  sep_apply treeAssn_eq root m s
  obtain ⟨hbal0, hbst0⟩ := h
  sep_words
  have h5s : 5 * t.size ≤ 2 ^ w := hwords_2_1
  have hht_log : t.height ≤ 2 * Nat.log 2 (s + 1) := h_2 ▸ hbal0.height_le_two_log
  have hht_sc : t.height ≤ stackCap := le_trans hht_log hscap
  have hht_w : t.height + 3 < 2 ^ w := hbal0.height_add_three_lt hw h5s
  sep_step
  · -- Empty tree (`root = 0`): nothing to delete
    subst hcond
    sep_apply treeRep_zero_le
    subst h
    have hm_nil : m = fun _ => none := h_1.symm
    have hs_nil : s = 0 := h_2.symm
    have hnone_b : (m k).isSome = false := by simp [hm_nil]
    have hupd : Function.update m k none = m := by
      funext q; by_cases hq : q = k
      · subst hq; simp [hm_nil]
      · simp [Function.update_of_ne hq]
    sep_run
    rw [hupd, poolAssn_eq]
    simp only [hnone_b, Bool.false_eq_true, ↓reduceIte]
    rw [hm_nil, hs_nil, treeAssn_empty, mul_one]
    sep_entail
    simp [deleteCost, deleteConst]; omega
  · -- Non-empty tree (`root ≠ 0`)
    sep_apply treeRep_ne_zero_height_pos hcond
    have ht_pos : 1 ≤ t.height := h
    have hsc_pos : 0 < stackCap := by omega
    have hpb_end : pool + 2 + stackCap ≤ 2 ^ w := hwords_1 hsc_pos
    have hpb_lt : pool + 2 < 2 ^ w := by omega
    sep_apply block_open_list (pool + 2) stackCap
    iterate 3 sep_step
    -- Search loop state: `(curT, curAddr, ctx, pathBuf, ckReg)`
    -- Registers: `[pool, root, k, pathBase, top, cur, ck, res]`
    sep_while
      (fun (st : Tree × ℕ × List Frame × List ℕ × ℕ) =>
        (⟨[pool, root, k, pool + 2, st.2.2.1.length, st.2.1, st.2.2.2.2, 0], (),
          st.1.IsAVL ∧ CtxValid st.1.height st.2.2.1 ∧ CtxBounds k st.2.2.1 ∧
          plug st.2.2.1 st.1 = t ∧ ctxRootHeight st.1.height st.2.2.1 = t.height ∧
          st.2.2.2.1.length = stackCap ∧ PathMatches st.2.2.2.1 st.2.2.1,
          (deleteDownStepCost * st.1.height + deleteFoundCost t.height + 30 : ℕ),
          [poolCore pool avail, Assn.list (pool + 2) st.2.2.2.1,
            ctxRep root st.2.1 st.2.2.1, treeRep st.2.1 st.1]⟩ : OSInv Unit))
      (fun st => st.1.height)
      from (t, root, [], l, 0)
      with ⟨curT, curAddr, ctx, pathBuf, ckReg⟩
    · -- Loop body: `curAddr ≠ 0`
      cases curT with
      | nil =>
        sep_apply treeRep_nil_contra hcond_1
        exact False.elim h_4
      | node ck cv lt rt ht =>
        obtain ⟨hbal_cur, hbst_cur⟩ := hinv
        obtain ⟨hbal_l, hbal_r, hht_eq, hlr_b, hrl_b⟩ := hbal_cur
        obtain ⟨hbst_l, hbst_r, hlt_l, hgt_r⟩ := Tree.isBST_node_iff.mp hbst_cur
        have hlen_le : ctx.length + (Tree.node ck cv lt rt ht).height ≤ t.height := by
          have := ctxValid_length_add_le hinv_1
          omega
        have hctx_lt_sc : ctx.length < stackCap := by simp [Tree.height] at hlen_le; omega
        sep_apply treeRep_node curAddr ck cv lt rt ht
        sep_step
        sep_step
        · -- Found key `k == ck`: delegate to `deleteFound` and return `res`!
          subst hcond_2
          sep_apply treeRep_node_intro (r := curAddr) (k := k) (v := cv) (lp := lp) (rp := rp)
            (h := ht) (l := lt) (rt := rt) h_4
          have hbst_orig : (plug ctx (.node k cv lt rt ht)).IsBST := hinv_3.symm ▸ hbst0
          have hsome_m : (m k).isSome = true := by
            rw [← h_1, ← hinv_3]
            exact (plug_update_existing (v := cv) hbst_orig).2.2.2
          have hcur_bal' : (Tree.node k cv lt rt ht).IsBalanced :=
            ⟨hbal_l, hbal_r, hht_eq, hlr_b, hrl_b⟩
          sep_step from (ctx, k, cv, lt, rt, ht, avail, pathBuf, root)
          sep_run
          rw [hinv_3, h_1, h_2, hinv_5, poolAssn_eq]
          simp only [hsome_m, ↓reduceIte]
          sep_entail
          rw [hinv_4]
          simp only [deleteDownStepCost]; omega
        · -- Not equal: push `curAddr` and descend left or right
          sep_step
          sep_step
          sep_step
          · -- Go left (`k < ck`)
            sep_step
            let fr : Frame := ⟨.left, curAddr, ck, cv, rt, rp, ht⟩
            have hfr : (curAddr ↦ ck) * (curAddr + 1 ↦ cv) * (curAddr + 2 ↦ lp) *
                (curAddr + 3 ↦ rp) * (curAddr + 4 ↦ ht) * treeRep rp rt * ctxRep root curAddr ctx ≤
                ctxRep root lp (fr :: ctx) := by
              simp only [ctxRep_cons, Frame.rep, fr]
              rw [Assn.pure_of_holds h_4, one_mul]
            sep_apply hfr
            sep_exists (lt, lp, fr :: ctx, pathBuf.set ctx.length curAddr, ck)
            · simp [deleteDownStepCost, Tree.height_node, Nat.mul_add]; omega
            · simp [Tree.height_node]
            · refine ⟨hbal_r, hrl_b, hlr_b, ?_, ?_⟩
              · simp only [fr, hht_eq, max_comm]
              · simpa [fr, Tree.height_node, hht_eq] using hinv_1
            · exact ctxBounds_cons_left hinv_2 hbst_cur hcond_3
            · simpa [ctxRootHeight, fr, Tree.height_node, hht_eq] using hinv_4
            · exact pathMatches_push fr hinv_6 (by omega)
          · -- Go right (`ck < k`)
            have hgt : ck < k := by omega
            sep_step
            let fr : Frame := ⟨.right, curAddr, ck, cv, lt, lp, ht⟩
            have hfr : (curAddr ↦ ck) * (curAddr + 1 ↦ cv) * (curAddr + 2 ↦ lp) *
                (curAddr + 3 ↦ rp) * (curAddr + 4 ↦ ht) * treeRep lp lt * ctxRep root curAddr ctx ≤
                ctxRep root rp (fr :: ctx) := by
              simp only [ctxRep_cons, Frame.rep, fr]
              rw [Assn.pure_of_holds h_4, one_mul]
            sep_apply hfr
            sep_exists (rt, rp, fr :: ctx, pathBuf.set ctx.length curAddr, ck)
            · simp [deleteDownStepCost, Tree.height_node, Nat.mul_add]; omega
            · simp [Tree.height_node]
            · refine ⟨hbal_l, hlr_b, hrl_b, ?_, ?_⟩
              · simp only [fr, hht_eq]
              · simpa [fr, Tree.height_node, hht_eq] using hinv_1
            · exact ctxBounds_cons_right hinv_2 hbst_cur hgt
            · simpa [ctxRootHeight, fr, Tree.height_node, hht_eq] using hinv_4
            · exact pathMatches_push fr hinv_6 (by omega)
    · -- Loop exit: `curAddr = 0`, key `k` not in tree; return `root` unchanged
      sep_apply treeRep_zero_le
      subst h_4
      have hbst_orig : (plug ctx .nil).IsBST := hinv_3.symm ▸ hbst0
      have hnone_t : (plug ctx .nil).toMap k = none := toMap_eq_none_of_plug_nil hbst_orig hinv_2
      have hnone_m : m k = none := by rw [← h_1, ← hinv_3]; exact hnone_t
      have hnone_b : (m k).isSome = false := by simp [hnone_m]
      have hupd : Function.update m k none = m := by
        funext q; by_cases hq : q = k
        · subst hq; simp [hnone_m]
        · simp [Function.update_of_ne hq]
      sep_run
      have hnil : (1 : Assn) ≤ treeRep 0 .nil := by simp [treeRep_nil, Assn.pure_of_holds]
      have hplug : ctxRep root 0 ctx ≤ treeRep root (plug ctx .nil) := by
        calc ctxRep root 0 ctx = ctxRep root 0 ctx * 1 := (mul_one _).symm
          _ ≤ ctxRep root 0 ctx * treeRep 0 .nil := Assn.mul_le_mul_of_le le_rfl hnil
          _ ≤ treeRep root (plug ctx .nil) := ctxRep_plug root 0 ctx .nil
      sep_apply hplug
      rw [hinv_3]
      sep_apply treeAssn_intro ⟨hbal0, hbst0⟩ h_1 h_2
      sep_apply Assn.list_le_block hinv_5
      rw [hupd, poolAssn_eq]
      simp only [hnone_b, Bool.false_eq_true, ↓reduceIte]
      sep_entail
    · rw [ctxRep_nil]; sep_entail
      have h1 : (deleteDownStepCost + delTwoStepCost + rebalanceUpStepCost) * t.height ≤
          deleteConst * Nat.log 2 (s + 1) := by
        calc (deleteDownStepCost + delTwoStepCost + rebalanceUpStepCost) * t.height
            ≤ (deleteDownStepCost + delTwoStepCost + rebalanceUpStepCost) * (2 * Nat.log 2 (s + 1)) :=
              Nat.mul_le_mul_left _ hht_log
          _ = (2 * (deleteDownStepCost + delTwoStepCost + rebalanceUpStepCost)) * Nat.log 2 (s + 1) := by ring
          _ ≤ deleteConst * Nat.log 2 (s + 1) :=
              Nat.mul_le_mul_right _ (by simp [deleteConst]; omega)
      have h2 : deleteDownStepCost * t.height + delTwoStepCost * t.height + rebalanceUpStepCost * t.height =
          (deleteDownStepCost + delTwoStepCost + rebalanceUpStepCost) * t.height := by ring
      have h3 : deleteCost s = deleteConst * Nat.log 2 (s + 1) + deleteConst := by
        simp [deleteCost, Nat.mul_add]
      have h4 : deleteFoundCost t.height =
          delTwoStepCost * t.height + rebalanceUpStepCost * t.height +
            (poolFreeCost + rebalanceUpBaseCost + 180) := by
        simp only [deleteFoundCost, deleteTwoChildCost, rebalanceUpCost]; omega
      have h5 : poolFreeCost + rebalanceUpBaseCost + 240 ≤ deleteConst := by
        simp [deleteConst]
      rw [h3, h4]
      push_cast at h1 h2 h5 ⊢
      omega
    · exact ctxBounds_nil k

theorem delete_meets {w : ℕ} {p : Program} {f df : ℕ} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some (delete df))
    (hdf : Meets w p df ((deleteFoundSpec w).withCost fun x _ =>
      deleteFoundCost (ctxRootHeight (Tree.node x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1).height x.1))) :
    Meets w p f (deleteSpec.withCost fun x _ => deleteCost x.2.1) :=
  meets_iff_omeets_none.mpr (delete_omeets hw hp (meets_iff_omeets_none.mp hdf))

theorem delete_meetsO {w : ℕ} {p : Program} {f df : ℕ} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some (delete df))
    (hdf : Meets w p df ((deleteFoundSpec w).withCost fun x _ =>
      deleteFoundCost (ctxRootHeight (Tree.node x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1).height x.1))) :
    MeetsO w p f deleteSpec fun x _ => Nat.log 2 (x.2.1 + 1) + 1 :=
  MeetsO.of_meets (delete_meets hw hp hdf) ⟨deleteConst, fun _ => le_rfl⟩

end VizingDet.BST
