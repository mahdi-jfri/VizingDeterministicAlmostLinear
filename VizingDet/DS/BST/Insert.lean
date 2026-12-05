module

public import VizingDet.DS.BST.AllocLeaf
public import VizingDet.DS.BST.RebalanceUp

/-!
# Insertion into an AVL search tree (`insert`)

Maps key `k` to value `v` in the tree rooted at `root` (replacing the value in place if `k` is
already present, or allocating one node from `pool` and rebalancing bottom-up via `rebalance` and
`rebalanceUp` if `k` is fresh). Returns the new root address in
`insertConst * (Nat.log 2 (s + 1) + 1)` steps, with no recursion.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace VizingDet.BST

/-- Map key `k` to value `v` in the AVL tree at `root` using node pool `pool`; returns the new
root address. -/
wram_def insert (allocLeaf rebalance rebalanceUp : ℕ) (pool, root, k, v) {
  if root == 0 {
    n := allocLeaf(pool, k, v)
    return n
  } else {
    pathBase := pool + 2
    top := 0
    cur := root
    while cur {
      ck := mem[cur]
      if k == ck {
        mem[cur + 1] := v
        return root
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
    n := allocLeaf(pool, k, v)
    top := top - 1
    p := mem[pathBase + top]
    if k < mem[p] {
      mem[p + 2] := n
    } else {
      mem[p + 3] := n
    }
    newChild := rebalance(p)
    res := rebalanceUp(pathBase, top, p, newChild)
    return res
  }
}

/-- Parameters of `insert`: `(m, s, avail, stackCap)`. -/
abbrev InsertArg := (ℕ → Option ℕ) × ℕ × ℕ × ℕ

/-- Specification of `insert`: maps `k` to `v` in `(m, s)` and returns the new root address.
Requires `1 ≤ avail` only when `k` is not already in `m`, and scratch capacity
`2 * Nat.log 2 (s + 1) ≤ stackCap`. -/
def insertSpec : Spec InsertArg where
  pre := fun (m, s, avail, stackCap) args =>
    ⨆ (pool : ℕ) (root : ℕ) (k : ℕ) (v : ℕ),
      ⌜args = [pool, root, k, v] ∧ (m k = none → 1 ≤ avail) ∧
        2 * Nat.log 2 (s + 1) ≤ stackCap⌝ *
      poolAssn pool avail stackCap * treeAssn root m s
  post := fun (m, s, avail, stackCap) args ret =>
    ⨆ (pool : ℕ) (root : ℕ) (k : ℕ) (v : ℕ),
      ⌜args = [pool, root, k, v]⌝ *
      poolAssn pool (if (m k).isSome then avail else avail - 1) stackCap *
      treeAssn ret (Function.update m k (some v)) (if (m k).isSome then s else s + 1)

/-- Per-level descent credit budget of `insert`. -/
def insertDownStepCost : ℕ := 50

/-- Post-descent credit budget of `insert` for a tree of height `h`. -/
def insertAfterCost (h : ℕ) : ℕ :=
  allocLeafCost + rebalanceCost + rebalanceUpCost h + 100

/-- Explicit multiplicative constant `A` in `insertCost s = A * (Nat.log 2 (s + 1) + 1)`. -/
def insertConst : ℕ :=
  2 * (insertDownStepCost + rebalanceUpStepCost) +
    allocLeafCost + rebalanceCost + rebalanceUpBaseCost + 140

/-- Explicit cost of `insert`: `insertConst * (Nat.log 2 (s + 1) + 1)`. -/
def insertCost (s : ℕ) : ℕ := insertConst * (Nat.log 2 (s + 1) + 1)

theorem insert_omeets {w : ℕ} {p : Program} {f al reb rebUp : ℕ} {isPriv : ℕ → Bool}
    (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some (insert al reb rebUp))
    (hal : OMeets (Oracle.priv isPriv) w p al ((allocLeafSpec.withCost fun _ _ => allocLeafCost).toOSpec Unit))
    (hreb : OMeets (Oracle.priv isPriv) w p reb (((rebalanceSpec w).withCost fun _ _ => rebalanceCost).toOSpec Unit))
    (hrebUp : OMeets (Oracle.priv isPriv) w p rebUp (((rebalanceUpSpec w).withCost fun x _ => rebalanceUpCost x.1.length).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f ((insertSpec.withCost fun x _ => insertCost x.2.1).toOSpec Unit) := by
  sep_enter ⟨m, s, avail, stackCap⟩ with hav_req hscap
  sep_apply poolAssn_eq pool avail stackCap
  sep_apply treeAssn_eq root m s
  obtain ⟨hbal0, hbst0⟩ := h
  sep_words
  have h5s : 5 * t.size ≤ 2 ^ w := hwords_2_1
  have hht_log : t.height ≤ 2 * Nat.log 2 (s + 1) := h_2 ▸ hbal0.height_le_two_log
  have hht_sc : t.height ≤ stackCap := le_trans hht_log hscap
  have hht_w : t.height + 3 < 2 ^ w := hbal0.height_add_three_lt hw h5s
  sep_step
  · -- Empty tree (`root = 0`)
    subst hcond
    sep_apply treeRep_zero_le
    subst h
    have hm_nil : m = fun _ => none := h_1.symm
    have hs_nil : s = 0 := h_2.symm
    have hav1 : 1 ≤ avail := hav_req (by simp [hm_nil])
    sep_run
    have hleaf_avl : (Tree.node k v .nil .nil 1).IsAVL := by
      refine ⟨⟨trivial, trivial, rfl, by omega, by omega⟩, ?_⟩
      simp [Tree.IsBST]
    have hleaf_map : (Tree.node k v .nil .nil 1).toMap = Function.update m k (some v) := by
      funext q; simp only [Tree.toMap, Tree.inorder_node, Tree.inorder_nil, List.nil_append,
        Tree.listMap_cons, Tree.listMap_nil, hm_nil]
      by_cases hqk : q = k
      · subst hqk; simp
      · simp [hqk]
    sep_apply treeAssn_intro (s := 1) hleaf_avl hleaf_map rfl
    rw [poolAssn_eq]
    have hnone : (m k).isSome = false := by simp [hm_nil]
    simp only [hnone, hs_nil, Bool.false_eq_true, ↓reduceIte, zero_add]
    sep_entail
    simp [insertCost, insertConst]; omega
  · -- Non-empty tree (`root ≠ 0`)
    sep_apply treeRep_ne_zero_height_pos hcond
    have ht_pos : 1 ≤ t.height := h
    have hsc_pos : 0 < stackCap := by omega
    have hpb_end : pool + 2 + stackCap ≤ 2 ^ w := hwords_1 hsc_pos
    have hpb_lt : pool + 2 < 2 ^ w := by omega
    sep_apply block_open_list (pool + 2) stackCap
    iterate 3 sep_step
    -- Descent loop state: `(curT, curAddr, ctx, pathBuf, ckReg)`
    -- Registers: `[pool, root, k, v, n, pathBase, top, cur, ck, p, newChild, res]`
    sep_while
      (fun (st : Tree × ℕ × List Frame × List ℕ × ℕ) =>
        (⟨[pool, root, k, v, 0, pool + 2, st.2.2.1.length, st.2.1, st.2.2.2.2, 0, 0, 0], (),
          st.1.IsAVL ∧ CtxValid st.1.height st.2.2.1 ∧ CtxBounds k st.2.2.1 ∧
          plug st.2.2.1 st.1 = t ∧ ctxRootHeight st.1.height st.2.2.1 = t.height ∧
          st.2.2.2.1.length = stackCap ∧ PathMatches st.2.2.2.1 st.2.2.1,
          (insertDownStepCost * st.1.height + insertAfterCost t.height : ℕ),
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
        · -- Found existing key (`k == ck`): update value in place and return `root`
          subst hcond_2
          sep_run
          sep_apply treeRep_node_intro (r := curAddr) (k := k) (v := v) (lp := lp) (rp := rp)
            (h := ht) (l := lt) (rt := rt) h_4
          sep_apply ctxRep_plug root curAddr ctx (.node k v lt rt ht)
          have hbst_orig : (plug ctx (.node k cv lt rt ht)).IsBST := hinv_3.symm ▸ hbst0
          obtain ⟨hbst_new, hmap_new, hsz_new, hsome⟩ := plug_update_existing (v := v) hbst_orig
          have hbal_new : (plug ctx (.node k v lt rt ht)).IsBalanced :=
            plug_isBalanced_of_ctxValid hinv_1 ⟨hbal_l, hbal_r, hht_eq, hlr_b, hrl_b⟩
          have hmap_eq : (plug ctx (.node k v lt rt ht)).toMap = Function.update m k (some v) := by
            rw [hmap_new, hinv_3, h_1]
          have hsz_eq : (plug ctx (.node k v lt rt ht)).size = s := by
            rw [hsz_new, hinv_3, h_2]
          have hsome_m : (m k).isSome = true := by rw [← h_1, ← hinv_3]; exact hsome
          sep_apply treeAssn_intro ⟨hbal_new, hbst_new⟩ hmap_eq hsz_eq
          sep_apply Assn.list_le_block hinv_5
          rw [poolAssn_eq]
          simp only [hsome_m, ↓reduceIte]
          sep_entail
          simp only [insertDownStepCost, insertAfterCost]; omega
        · -- Not equal: push `curAddr` to `pathBuf[ctx.length]` and descend left or right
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
            · simp [insertDownStepCost, Tree.height_node, Nat.mul_add]; omega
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
            · simp [insertDownStepCost, Tree.height_node, Nat.mul_add]; omega
            · simp [Tree.height_node]
            · refine ⟨hbal_l, hlr_b, hrl_b, ?_, ?_⟩
              · simp only [fr, hht_eq]
              · simpa [fr, Tree.height_node, hht_eq] using hinv_1
            · exact ctxBounds_cons_right hinv_2 hbst_cur hgt
            · simpa [ctxRootHeight, fr, Tree.height_node, hht_eq] using hinv_4
            · exact pathMatches_push fr hinv_6 (by omega)
    · -- Loop exit: `curAddr = 0`, key `k` is fresh; allocate leaf, attach, rebalance!
      sep_apply treeRep_zero_le
      subst h_4
      have hbst_orig : (plug ctx .nil).IsBST := hinv_3.symm ▸ hbst0
      obtain ⟨hbst_ins, hnone_t, hmap_ins, hsz_ins⟩ := plug_insert_fresh (v := v) hbst_orig hinv_2
      have hnone_m : m k = none := by rw [← h_1, ← hinv_3]; exact hnone_t
      have hav1 : 1 ≤ avail := hav_req hnone_m
      cases ctx with
      | nil =>
        simp only [plug_nil] at hinv_3
        subst hinv_3
        simp [Tree.height] at ht_pos
      | cons fr fs =>
        have hctx_le : (fr :: fs).length ≤ t.height := by
          have := ctxValid_length_add_le hinv_1
          simp only [Tree.height_nil, add_zero] at this hinv_4
          omega
        obtain ⟨hsib, hs1, hs2, hfht, hcv_fs⟩ := hinv_1
        simp only [Tree.height_nil, zero_add] at hs1 hs2
        have hfs_lt : fs.length < pathBuf.length := by simp at hctx_le; omega
        obtain ⟨hbuf_eq, hpm_fs⟩ := pathMatches_pop hinv_6 hfs_lt
        -- Allocate new leaf node `n`
        sep_step
        -- `top := top - 1`, `p := mem[pathBase + top]`
        sep_step
        sep_step
        have hp_eq : p_1 = fr.addr := hp_1.trans hbuf_eq
        subst hp_eq
        sep_apply ctxRep_cons root 0 fr fs
        sep_apply frameRep_star_ctxRep_topSibNe root 0 fr fs
        -- `h_5` is `TopSibNe fr.addr fs`
        have hfr_ht_le : fr.ht ≤ t.height := by
          have := ctxValid_length_add_le hcv_fs
          simp only [ctxRootHeight] at hinv_4
          omega
        have hleaf_bal : (Tree.node k v .nil .nil 1).IsBalanced :=
          ⟨trivial, trivial, rfl, by omega, by omega⟩
        have hleaf_ht : (Tree.node k v .nil .nil 1).height = 1 := rfl
        have hreb_res : (rebalanceTree (fr.plug (.node k v .nil .nil 1))).IsBalanced ∧
            (rebalanceTree (fr.plug (.node k v .nil .nil 1))).height ≤ fr.ht + 1 ∧
            fr.ht ≤ (rebalanceTree (fr.plug (.node k v .nil .nil 1))).height + 1 := by
          cases hdir : fr.dir with
          | left =>
            simp only [Frame.plug, hdir]
            exact rebalanceTree_height_diff_le_one (oldChildH := 0) (sibH := fr.sib.height)
              hleaf_bal hsib (Or.inl ⟨by simp, by simp, rfl⟩) ⟨by omega, by omega⟩ hfht
          | right =>
            simp only [Frame.plug, hdir]
            exact rebalanceTree_height_diff_le_one (oldChildH := 0) (sibH := fr.sib.height)
              hsib hleaf_bal (Or.inr ⟨by simp, by simp, rfl⟩) ⟨by omega, by omega⟩ hfht
        have hfinal_bal := rebalanceUpTree_isBalanced hcv_fs hreb_res.1 hreb_res.2.1 hreb_res.2.2
        have hfinal_ino : (rebalanceUpTree fs (rebalanceTree (fr.plug (.node k v .nil .nil 1)))).inorder =
            (plug (fr :: fs) (.node k v .nil .nil 1)).inorder := by
          rw [← rebalanceUpTree_cons, inorder_rebalanceUpTree]
        have hfinal_avl : (rebalanceUpTree fs (rebalanceTree (fr.plug (.node k v .nil .nil 1)))).IsAVL :=
          ⟨hfinal_bal.1, (Tree.isBST_iff_of_inorder_eq hfinal_ino).mpr hbst_ins⟩
        have hfinal_map : (rebalanceUpTree fs (rebalanceTree (fr.plug (.node k v .nil .nil 1)))).toMap =
            Function.update m k (some v) := by
          rw [Tree.toMap_eq_of_inorder_eq hfinal_ino, hmap_ins, hinv_3, h_1]
        have hfinal_sz : (rebalanceUpTree fs (rebalanceTree (fr.plug (.node k v .nil .nil 1)))).size = s + 1 := by
          rw [Tree.size_eq_of_inorder_eq hfinal_ino, hsz_ins, hinv_3, h_2]
        have hrh_fs : ctxRootHeight fr.ht fs + 2 < 2 ^ w := by
          simp only [ctxRootHeight] at hinv_4; omega
        cases hdir : fr.dir with
        | left =>
          simp only [Frame.rep, hdir]
          simp only [Frame.plug, hdir] at hreb_res
          have hreb_bal := hreb_res.1
          have hreb_h1 := hreb_res.2.1
          have hreb_h2 := hreb_res.2.2
          have hk_lt : k < fr.key := hinv_2.2 (fr.key, fr.val) (by simp [ctxRight, hdir])
          sep_step
          sep_step
          sep_apply treeRep_node_intro (r := fr.addr) (k := fr.key) (v := fr.val)
            (lp := n) (rp := fr.sibAddr) (h := fr.ht)
            (l := .node k v .nil .nil 1) (rt := fr.sib) h_6
          have hmax_lt : max (Tree.node k v .nil .nil 1).height fr.sib.height + 2 < 2 ^ w := by
            simp [Tree.height]; omega
          sep_step
          sep_step
          sep_run
          sep_apply treeAssn_intro (r := res)
            (by simpa [Frame.plug, hdir] using hfinal_avl)
            (by simpa [Frame.plug, hdir] using hfinal_map)
            (by simpa [Frame.plug, hdir] using hfinal_sz)
          sep_apply Assn.list_le_block hinv_5
          rw [poolAssn_eq]
          have hnone_b : (m k).isSome = false := by simp [hnone_m]
          simp only [hnone_b, Bool.false_eq_true, ↓reduceIte]
          sep_entail
          simp only [insertAfterCost, rebalanceUpCost]
          have hle_c : rebalanceUpStepCost * fs.length ≤ rebalanceUpStepCost * t.height :=
            Nat.mul_le_mul_left _ (by simp at hctx_le; omega)
          omega
        | right =>
          simp only [Frame.rep, hdir]
          simp only [Frame.plug, hdir] at hreb_res
          have hreb_bal := hreb_res.1
          have hreb_h1 := hreb_res.2.1
          have hreb_h2 := hreb_res.2.2
          have hk_gt : fr.key < k := hinv_2.1 (fr.key, fr.val) (by simp [ctxLeft, hdir])
          sep_step
          sep_step
          sep_apply treeRep_node_intro (r := fr.addr) (k := fr.key) (v := fr.val)
            (lp := fr.sibAddr) (rp := n) (h := fr.ht)
            (l := fr.sib) (rt := .node k v .nil .nil 1) h_6
          have hmax_lt : max fr.sib.height (Tree.node k v .nil .nil 1).height + 2 < 2 ^ w := by
            simp [Tree.height]; omega
          sep_step
          sep_step
          sep_run
          sep_apply treeAssn_intro (r := res)
            (by simpa [Frame.plug, hdir] using hfinal_avl)
            (by simpa [Frame.plug, hdir] using hfinal_map)
            (by simpa [Frame.plug, hdir] using hfinal_sz)
          sep_apply Assn.list_le_block hinv_5
          rw [poolAssn_eq]
          have hnone_b : (m k).isSome = false := by simp [hnone_m]
          simp only [hnone_b, Bool.false_eq_true, ↓reduceIte]
          sep_entail
          simp only [insertAfterCost, rebalanceUpCost]
          have hle_c : rebalanceUpStepCost * fs.length ≤ rebalanceUpStepCost * t.height :=
            Nat.mul_le_mul_left _ (by simp at hctx_le; omega)
          omega
    · rw [ctxRep_nil]; sep_entail
      have h1 : (insertDownStepCost + rebalanceUpStepCost) * t.height ≤
          insertConst * Nat.log 2 (s + 1) := by
        calc (insertDownStepCost + rebalanceUpStepCost) * t.height
            ≤ (insertDownStepCost + rebalanceUpStepCost) * (2 * Nat.log 2 (s + 1)) :=
              Nat.mul_le_mul_left _ hht_log
          _ = (2 * (insertDownStepCost + rebalanceUpStepCost)) * Nat.log 2 (s + 1) := by ring
          _ ≤ insertConst * Nat.log 2 (s + 1) :=
              Nat.mul_le_mul_right _ (by simp [insertConst]; omega)
      have h2 : insertDownStepCost * t.height + rebalanceUpStepCost * t.height =
          (insertDownStepCost + rebalanceUpStepCost) * t.height := by ring
      have h3 : insertCost s = insertConst * Nat.log 2 (s + 1) + insertConst := by
        simp [insertCost, Nat.mul_add]
      have h4 : insertAfterCost t.height =
          rebalanceUpStepCost * t.height +
            (allocLeafCost + rebalanceCost + rebalanceUpBaseCost + 100) := by
        simp only [insertAfterCost, rebalanceUpCost]; omega
      have h5 : allocLeafCost + rebalanceCost + rebalanceUpBaseCost + 140 ≤ insertConst := by
        simp [insertConst]
      rw [h3, h4]
      push_cast at h1 h2 h5 ⊢
      omega
    · exact ctxBounds_nil k

theorem insert_meets {w : ℕ} {p : Program} {f al reb rebUp : ℕ} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some (insert al reb rebUp))
    (hal : Meets w p al (allocLeafSpec.withCost fun _ _ => allocLeafCost))
    (hreb : Meets w p reb ((rebalanceSpec w).withCost fun _ _ => rebalanceCost))
    (hrebUp : Meets w p rebUp ((rebalanceUpSpec w).withCost fun x _ => rebalanceUpCost x.1.length)) :
    Meets w p f (insertSpec.withCost fun x _ => insertCost x.2.1) :=
  meets_iff_omeets_none.mpr (insert_omeets hw hp
    (meets_iff_omeets_none.mp hal) (meets_iff_omeets_none.mp hreb)
    (meets_iff_omeets_none.mp hrebUp))

theorem insert_meetsO {w : ℕ} {p : Program} {f al reb rebUp : ℕ} (hw : 5 < 2 ^ w)
    (hp : p.procs[f]? = some (insert al reb rebUp))
    (hal : Meets w p al (allocLeafSpec.withCost fun _ _ => allocLeafCost))
    (hreb : Meets w p reb ((rebalanceSpec w).withCost fun _ _ => rebalanceCost))
    (hrebUp : Meets w p rebUp ((rebalanceUpSpec w).withCost fun x _ => rebalanceUpCost x.1.length)) :
    MeetsO w p f insertSpec fun x _ => Nat.log 2 (x.2.1 + 1) + 1 :=
  MeetsO.of_meets (insert_meets hw hp hal hreb hrebUp) ⟨insertConst, fun _ => le_rfl⟩

end VizingDet.BST
