module

public import VizingDet.Sec8.SubColoringOps
public import VizingDet.Sec8.UFan3InsertCore

/-!
# Section 8 `Insert_𝒰(f)` for 3-color u-fans (`u3CheckValid`, `u3Insert`)

Implements and verifies `Insert_𝒰(f)` (`prelim.tex`, Section 3.5; `ds.tex`, Section 8.1) on
`SubColoringDS * UFan3DS` in `O(1)` oracle time (≤ 9 dictionary calls):

* `u3CheckValid (fCheckEnds fColGet fEdgeOfColor) (cH, u, v, wv, e1, e2, cu, cv, cw)`: checks
  whether `f = ⟨u, v, wv, e1, e2, cu, cv, cw⟩` is a valid (possibly damaged) u-fan
  (`IsDamagedUFan G cCfg.μ χ f`) in `540` oracle steps (≤ 3 dictionary lookups).
* `u3Insert (fCheckValid fReadOwner fSlotMatch fFindUFan fInsertCommit)`: adds `f` to `𝒰` iff
  `IsSeparable G cCfg.μ χ (insert f 𝒰)` and returns `0` (`fail`) otherwise, proving
  `IsInsertResult G cCfg.μ χ U f` (`VizingDet/Coloring/Queries.lean`) in `1350` oracle steps
  (≤ 9 dictionary calls).

Departure from the paper: `ds.tex:58` claims that at most 3 queries to `ψ_u` suffice to check if
`𝒰 ∪ {f}` is separable, omitting Condition 1 of Definition 3.2 (edge-disjointness). `u3Insert`
also checks and maintains the edge-indexed array `edgeOwner` to enforce edge-disjointness in
`O(1)` time. See `corrections/paper.md`, "`Insert_𝒰`, the check of separability".
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9

namespace VizingDet.Sec8

/-! ### `u3CheckValid`: check `IsDamagedUFan G cfg.μ χ f` in `O(1)` oracle time -/

/-- Check whether `f = ⟨u, v, wv, e1, e2, cu, cv, cw⟩` satisfies `IsDamagedUFan G cfg.μ χ f` in
`O(1)` oracle time (≤ 3 dictionary lookups). Returns `1` if valid, `0` otherwise. -/
wram_def u3CheckValid (fCheckEnds fColGet fEdgeOfColor : ℕ) (cH, u, v, wv, e1, e2, cu, cv, cw) {
  if u == v { return 0 }
  if u == wv { return 0 }
  if v == wv { return 0 }
  n := mem[cH]
  m := mem[cH + 1]
  mu := mem[cH + 2]
  if u < n { skip } else { return 0 }
  if v < n { skip } else { return 0 }
  if wv < n { skip } else { return 0 }
  if e1 < m { skip } else { return 0 }
  if e2 < m { skip } else { return 0 }
  if 0 < cu { skip } else { return 0 }
  if mu < cu { return 0 }
  if 0 < cv { skip } else { return 0 }
  if mu < cv { return 0 }
  if 0 < cw { skip } else { return 0 }
  if mu < cw { return 0 }
  ok := fCheckEnds(cH, e1, u, v)
  if ok == 0 { return 0 }
  ok := fCheckEnds(cH, e2, u, wv)
  if ok == 0 { return 0 }
  c := fColGet(cH, e1)
  if 0 < c { return 0 }
  c := fColGet(cH, e2)
  if 0 < c { return 0 }
  r := fEdgeOfColor(cH, u, cu)
  if 0 < r { return 0 }
  r := fEdgeOfColor(cH, v, cv)
  if 0 < r { return 0 }
  r := fEdgeOfColor(cH, wv, cw)
  if 0 < r { return 0 }
  return 1
}

/-- Specification of `u3CheckValid`. -/
def u3CheckValidSpec (w : ℕ) :
    OSpec DictState (SubColCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ)) where
  pre := fun (cfg, G, χ) args ds =>
    ⨆ (cH : ℕ) (u : ℕ) (v : ℕ) (wv : ℕ) (e1 : ℕ) (e2 : ℕ)
      (cu : ℕ) (cv : ℕ) (cw : ℕ),
    ⌜args = [cH, u, v, wv, e1, e2, cu, cv, cw]⌝ *
    subColoringDS w cH cfg G χ ds
  post := fun (cfg, G, χ) args ds r ds' =>
    ⨆ (cH : ℕ) (u : ℕ) (v : ℕ) (wv : ℕ) (e1 : ℕ) (e2 : ℕ)
      (cu : ℕ) (cv : ℕ) (cw : ℕ),
    let f : UFan3 ℕ ℕ := ⟨u, v, wv, e1, e2, cu, cv, cw⟩
    ⌜args = [cH, u, v, wv, e1, e2, cu, cv, cw] ∧ ds' = ds ∧
      (r = 1 ↔ IsDamagedUFan G cfg.μ χ f) ∧ (r = 0 ∨ r = 1)⌝ *
    subColoringDS w cH cfg G χ ds

/-- Tail helper for `u3CheckValid` after the pure arithmetic bounds checks succeed. -/
private theorem u3CheckValid_tail {w : ℕ} {dp : RDictProcs}
    {p : Program} {fCheckEnds fColGet fEdgeOfColor : ℕ}
    (isPriv : ℕ → Bool)
    (hCheckEnds : OMeets (rdictOracle w dp isPriv) w p fCheckEnds
      (((subColCheckEndsSpec w).withCost fun _ _ => 65).toOSpec DictState))
    (hColGet : OMeets (rdictOracle w dp isPriv) w p fColGet
      (((subColGetSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hEdgeOfColor : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((subColEdgeOfColorSpec w).withCost fun _ _ => 45))
    {cfg : SubColCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ} {ds : DictState}
    {cH u v wv e1 e2 cu cv cw : ℕ}
    (hE : G.edges = Finset.range cfg.m)
    (huv : u ≠ v) (huw : u ≠ wv) (hvw : v ≠ wv)
    (hu : u < cfg.n) (hv : v < cfg.n) (hwv : wv < cfg.n)
    (he1 : e1 < cfg.m) (he2 : e2 < cfg.m)
    (hcu1 : 1 ≤ cu) (hcu2 : cu ≤ cfg.μ) (hcv1 : 1 ≤ cv) (hcv2 : cv ≤ cfg.μ)
    (hcw1 : 1 ≤ cw) (hcw2 : cw ≤ cfg.μ)
    {z : ℤ} (hz : (410 : ℤ) ≤ z)
    (_hregs : ∀ x ∈ [cH, u, v, wv, e1, e2, cu, cv, cw, cfg.n, cfg.m, cfg.μ, 0, 0, 0], x < 2 ^ w) :
    let sTail : Stmt :=
      Stmt.call 12 fCheckEnds [Expr.reg 0, Expr.reg 4, Expr.reg 1, Expr.reg 2] ;;
      Stmt.cond (Expr.bin BinOp.eq (Expr.reg 12) (Expr.const 0)) (Stmt.ret (Expr.const 0)) Stmt.nop ;;
      Stmt.call 12 fCheckEnds [Expr.reg 0, Expr.reg 5, Expr.reg 1, Expr.reg 3] ;;
      Stmt.cond (Expr.bin BinOp.eq (Expr.reg 12) (Expr.const 0)) (Stmt.ret (Expr.const 0)) Stmt.nop ;;
      Stmt.call 13 fColGet [Expr.reg 0, Expr.reg 4] ;;
      Stmt.cond (Expr.bin BinOp.lt (Expr.const 0) (Expr.reg 13)) (Stmt.ret (Expr.const 0)) Stmt.nop ;;
      Stmt.call 13 fColGet [Expr.reg 0, Expr.reg 5] ;;
      Stmt.cond (Expr.bin BinOp.lt (Expr.const 0) (Expr.reg 13)) (Stmt.ret (Expr.const 0)) Stmt.nop ;;
      Stmt.call 14 fEdgeOfColor [Expr.reg 0, Expr.reg 1, Expr.reg 6] ;;
      Stmt.cond (Expr.bin BinOp.lt (Expr.const 0) (Expr.reg 14)) (Stmt.ret (Expr.const 0)) Stmt.nop ;;
      Stmt.call 14 fEdgeOfColor [Expr.reg 0, Expr.reg 2, Expr.reg 7] ;;
      Stmt.cond (Expr.bin BinOp.lt (Expr.const 0) (Expr.reg 14)) (Stmt.ret (Expr.const 0)) Stmt.nop ;;
      Stmt.call 14 fEdgeOfColor [Expr.reg 0, Expr.reg 3, Expr.reg 8] ;;
      Stmt.cond (Expr.bin BinOp.lt (Expr.const 0) (Expr.reg 14)) (Stmt.ret (Expr.const 0)) Stmt.nop ;;
      Stmt.ret (Expr.const 1)
    WordRAM.OSE (rdictOracle w dp isPriv) w p
      ["cH", "u", "v", "wv", "e1", "e2", "cu", "cv", "cw", "n", "m", "mu", "ok", "c", "r"]
      [cH, u, v, wv, e1, e2, cu, cv, cw, cfg.n, cfg.m, cfg.μ, 0, 0, 0] ds z
      [subColoringDS w cH cfg G χ ds]
      sTail
      (fun o _ ds' =>
        ⨆ (cH_1 : ℕ) (u_1 : ℕ) (v_1 : ℕ) (wv_1 : ℕ) (e1_1 : ℕ) (e2_1 : ℕ)
          (cu_1 : ℕ) (cv_1 : ℕ) (cw_1 : ℕ),
        let f : UFan3 ℕ ℕ := ⟨u_1, v_1, wv_1, e1_1, e2_1, cu_1, cv_1, cw_1⟩
        ⌜[cH, u, v, wv, e1, e2, cu, cv, cw] = [cH_1, u_1, v_1, wv_1, e1_1, e2_1, cu_1, cv_1, cw_1] ∧
          ds' = ds ∧ (o.value = 1 ↔ IsDamagedUFan G cfg.μ χ f) ∧ (o.value = 0 ∨ o.value = 1)⌝ *
        subColoringDS w cH_1 cfg G χ ds) := by
  intro sTail
  sep_step from (cfg, G, χ, ds) with he1_iff he1_01
  sep_step
  · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd
    have := he1_iff.mpr hd.ends_edge₁; omega
  sep_step
  have hends1 : G.ends e1 = s(u, v) := he1_iff.mp (by omega)
  sep_step from (cfg, G, χ, ds) with he2_iff he2_01
  sep_step
  · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd
    have := he2_iff.mpr hd.ends_edge₂; omega
  sep_step
  have hends2 : G.ends e2 = s(u, wv) := he2_iff.mp (by omega)
  sep_step from (cfg, G, χ, ds) with hc1_0 _
  sep_step
  · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd
    have := hc1_0.mpr hd.uncolored_edge₁; omega
  sep_step
  have hunc1 : χ e1 = none := hc1_0.mp (by omega)
  sep_step from (cfg, G, χ, ds) with hc2_0 _
  sep_step
  · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd
    have := hc2_0.mpr hd.uncolored_edge₂; omega
  sep_step
  have hunc2 : χ e2 = none := hc2_0.mp (by omega)
  sep_step from (cfg, G, χ) with hmu_0 _
  sep_step
  · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd
    have := hmu_0.mpr hd.colorCenter_miss; omega
  sep_step
  have hmu : cu ∈ G.miss cfg.μ χ u := hmu_0.mp (by omega)
  sep_step from (cfg, G, χ) with hmv_0 _
  sep_step
  · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd
    have := hmv_0.mpr hd.colorLeaf₁_miss; omega
  sep_step
  have hmv : cv ∈ G.miss cfg.μ χ v := hmv_0.mp (by omega)
  sep_step from (cfg, G, χ) with hmw_0 _
  sep_step
  · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd
    have := hmw_0.mpr hd.colorLeaf₂_miss; omega
  sep_step
  have hmw : cw ∈ G.miss cfg.μ χ wv := hmw_0.mp (by omega)
  sep_run
  simp only [true_iff]
  exact ⟨huv, huw, hvw, hE ▸ Finset.mem_range.mpr he1, hends1, hunc1,
    hE ▸ Finset.mem_range.mpr he2, hends2, hunc2, hmu, hmv, hmw⟩

theorem u3CheckValid_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fCheckEnds fColGet fEdgeOfColor : ℕ}
    (hw : 6 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (u3CheckValid fCheckEnds fColGet fEdgeOfColor))
    (isPriv : ℕ → Bool)
    (hCheckEnds : OMeets (rdictOracle w dp isPriv) w p fCheckEnds
      (((subColCheckEndsSpec w).withCost fun _ _ => 65).toOSpec DictState))
    (hColGet : OMeets (rdictOracle w dp isPriv) w p fColGet
      (((subColGetSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hEdgeOfColor : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((subColEdgeOfColorSpec w).withCost fun _ _ => 45)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((u3CheckValidSpec w).withCost fun _ _ => 540) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, G, χ⟩
  sep_words
  have hE : G.edges = Finset.range cfg.m := by assumption
  have hends_lt : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cfg.n := by assumption
  sep_step
  · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd; exact hd.center_ne_leaf₁ hcond
  sep_step; sep_step
  · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd; exact hd.center_ne_leaf₂ hcond_1
  sep_step; sep_step
  · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd; exact hd.leaf₁_ne_leaf₂ hcond_2
  sep_step
  sep_apply subColoringDS_eq w cH cfg G χ ds
  sep_step; dsimp [SubColCfg.header] at hn; subst hn
  sep_step; dsimp [SubColCfg.header] at hm; subst hm
  sep_step; dsimp [SubColCfg.header] at hmu; subst hmu
  sep_apply subColoringDS_intro h h_1 h_2
  have hn_w : cfg.n < 2 ^ w := by have := h_2.key_lt; omega
  have hm_w : cfg.m < 2 ^ w := by have := h_2.m_lt; omega
  have hμ_w : cfg.μ < 2 ^ w := by have := h_2.μ_lt; omega
  sep_step
  · sep_step; sep_step
    · sep_step; sep_step
      · sep_step; sep_step
        · sep_step; sep_step
          · sep_step; sep_step
            · sep_step; sep_step
              · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd
                have := (EdgeGraph.mem_miss.mp hd.colorCenter_miss).1.2; dsimp at this; omega
              sep_step; sep_step
              · sep_step; sep_step
                · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd
                  have := (EdgeGraph.mem_miss.mp hd.colorLeaf₁_miss).1.2; dsimp at this; omega
                sep_step; sep_step
                · sep_step; sep_step
                  · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd
                    have := (EdgeGraph.mem_miss.mp hd.colorLeaf₂_miss).1.2; dsimp at this; omega
                  sep_step
                  refine u3CheckValid_tail isPriv hCheckEnds hColGet hEdgeOfColor hE
                    hcond hcond_1 hcond_2 hcond_3 hcond_4 hcond_5 hcond_6 hcond_7
                    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_
                  · omega
                  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                      first | assumption | omega
                · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd
                  have := (EdgeGraph.mem_miss.mp hd.colorLeaf₂_miss).1.1; dsimp at this; omega
              · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd
                have := (EdgeGraph.mem_miss.mp hd.colorLeaf₁_miss).1.1; dsimp at this; omega
            · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd
              have := (EdgeGraph.mem_miss.mp hd.colorCenter_miss).1.1; dsimp at this; omega
          · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd
            have := Finset.mem_range.mp (hE ▸ hd.edge₂_mem); dsimp at this; omega
        · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd
          have := Finset.mem_range.mp (hE ▸ hd.edge₁_mem); dsimp at this; omega
      · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd
        have := hends_lt e2 hd.edge₂_mem wv (hd.ends_edge₂ ▸ Sym2.mem_mk_right _ _); omega
    · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd
      have := hends_lt e1 hd.edge₁_mem v (hd.ends_edge₁ ▸ Sym2.mem_mk_right _ _); omega
  · sep_run; simp only [Nat.zero_ne_one, false_iff]; intro hd
    have := hends_lt e1 hd.edge₁_mem u (hd.ends_edge₁ ▸ Sym2.mem_mk_left _ _); omega

/-! ### `u3Insert`: `Insert_𝒰(f)` (Section 3.5 / Section 8.1) -/

/-- Insert a 3-color u-fan `f = ⟨u, v, wv, e1, e2, cu, cv, cw⟩` into `𝒰` iff `𝒰 ∪ {f}` is
separable (`IsSeparable`), returning `id + 1` on success and `0` (`fail`) otherwise, in `O(1)`
oracle time (≤ 9 dictionary calls).

Departure from the paper: `ds.tex:58` claims at most 3 queries to `ψ_u` suffice to check
separability of `𝒰 ∪ {f}`, omitting Condition 1 of Definition 3.2 (edge-disjointness). This
procedure also checks `edgeOwner[e1]` and `edgeOwner[e2]`, repairing the gap in `O(1)` time.
See `corrections/paper.md`, "`Insert_𝒰`, the check of separability". -/
wram_def u3Insert (fCheckValid fReadOwner fSlotMatch fFindUFan fInsertCommit : ℕ)
    (cH, uH, u, v, wv, e1, e2, cu, cv, cw) {
  ok := fCheckValid(cH, u, v, wv, e1, e2, cu, cv, cw)
  if ok == 0 { return 0 }
  o1 := fReadOwner(uH, e1)
  if 0 < o1 {
    m := fSlotMatch(uH, o1 - 1, u, v, wv, e1, e2, cu, cv, cw)
    if m == 1 {
      return o1
    } else {
      return 0
    }
  }
  o2 := fReadOwner(uH, e2)
  if 0 < o2 { return 0 }
  p1 := fFindUFan(uH, u, cu)
  if 0 < p1 { return 0 }
  p2 := fFindUFan(uH, v, cv)
  if 0 < p2 { return 0 }
  p3 := fFindUFan(uH, wv, cw)
  if 0 < p3 { return 0 }
  res := fInsertCommit(uH, u, v, wv, e1, e2, cu, cv, cw)
  return res
}

/-- Specification of `u3Insert`: given `IsSeparable G cCfg.μ χ U`, proves
`IsInsertResult G cCfg.μ χ U f (if res = 0 then none else some U')` (`VizingDet/Coloring/Queries.lean`),
preserving `subColoringDS` and all non-tag-`1` dictionary keys. -/
def u3InsertSpec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (u : ℕ) (v : ℕ) (wv : ℕ) (e1 : ℕ) (e2 : ℕ)
      (cu : ℕ) (cv : ℕ) (cw : ℕ),
    ⌜args = [cH, uH, u, v, wv, e1, e2, cu, cv, cw] ∧
      uCfg.n = cCfg.n ∧ uCfg.m = cCfg.m ∧ uCfg.μ = cCfg.μ ∧
      uCfg.dictH = cCfg.dictH ∧ uCfg.dictK = cCfg.dictK ∧
      IsSeparable G cCfg.μ χ U⌝ *
    subColoringDS w cH cCfg G χ ds * ufan3DS w uH uCfg G U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, _) args ds res ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (u : ℕ) (v : ℕ) (wv : ℕ) (e1 : ℕ) (e2 : ℕ)
      (cu : ℕ) (cv : ℕ) (cw : ℕ) (U' : Finset (UFan3 ℕ ℕ)) (idMap' : ℕ → Option (UFan3 ℕ ℕ)),
    let f : UFan3 ℕ ℕ := ⟨u, v, wv, e1, e2, cu, cv, cw⟩
    ⌜args = [cH, uH, u, v, wv, e1, e2, cu, cv, cw] ∧
      DictPreservesNonPsi ds ds' ∧
      IsInsertResult G cCfg.μ χ U f (if res = 0 then none else some U') ∧
      (res = 0 → U' = U) ∧
      (0 < res → res - 1 < uCfg.m ∧ idMap' (res - 1) = some f)⌝ *
    subColoringDS w cH cCfg G χ ds' * ufan3DS w uH uCfg G U' idMap' ds'

theorem u3Insert_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fCheckValid fReadOwner fSlotMatch fFindUFan fInsertCommit : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (u3Insert fCheckValid fReadOwner fSlotMatch fFindUFan fInsertCommit))
    (isPriv : ℕ → Bool)
    (hCheckValid : OMeets (rdictOracle w dp isPriv) w p fCheckValid
      ((u3CheckValidSpec w).withCost fun _ _ => 540))
    (hReadOwner : OMeets (rdictOracle w dp isPriv) w p fReadOwner
      (((u3ReadOwnerSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hSlotMatch : OMeets (rdictOracle w dp isPriv) w p fSlotMatch
      (((u3SlotMatchSpec w).withCost fun _ _ => 185).toOSpec DictState))
    (hFindUFan : OMeets (rdictOracle w dp isPriv) w p fFindUFan
      ((u3FindUFanSpec w).withCost fun _ _ => 55))
    (hCommit : OMeets (rdictOracle w dp isPriv) w p fInsertCommit
      ((u3InsertCommitSpec w).withCost fun _ _ => 390)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((u3InsertSpec w).withCost fun _ _ => 1350) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap⟩ with hnEq hmEq hμEq hDEq hKEq hSep
  sep_words
  let f0 : UFan3 ℕ ℕ := ⟨u, v, wv, e1, e2, cu, cv, cw⟩
  have hE : G.edges = Finset.range cCfg.m := by assumption
  have hends_lt : ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cCfg.n := by assumption
  have hstruct : IsStructurallySeparable3 G uCfg.μ U := by assumption
  have hid_mem : ∀ id f, idMap id = some f → f ∈ U := by assumption
  have hid_surj : ∀ f ∈ U, ∃ id < uCfg.m, idMap id = some f := by assumption
  have hid_inj : ∀ id1 id2 f, idMap id1 = some f → idMap id2 = some f → id1 = id2 := by assumption
  -- Step 1: check `IsDamagedUFan`
  sep_step from (cCfg, G, χ) with hval_iff hval_01
  sep_step
  · -- `ok == 0`: `¬ IsDamagedUFan`, so `insert f0 U` is not separable
    have hnot_d : ¬ IsDamagedUFan G cCfg.μ χ f0 := fun hd => by
      have := hval_iff.mpr hd; omega
    have hnot_sep : ¬ IsSeparable G cCfg.μ χ (insert f0 U) := fun hs =>
      hnot_d (hs.mem_damaged f0 (Finset.mem_insert_self _ _))
    sep_run
    exact ⟨fun hs => absurd hs hnot_sep, fun _ => rfl⟩
  sep_step
  have hd : IsDamagedUFan G cCfg.μ χ f0 := hval_iff.mp (by omega)
  have hvf : IsStructurallyValid3 G uCfg.μ f0 := hμEq ▸ IsStructurallyValid3.of_isDamagedUFan hd
  have he1_lt : e1 < uCfg.m := hmEq ▸ Finset.mem_range.mp (hE ▸ hd.edge₁_mem)
  have he2_lt : e2 < uCfg.m := hmEq ▸ Finset.mem_range.mp (hE ▸ hd.edge₂_mem)
  have hu_lt : u < uCfg.n := hnEq ▸ hends_lt e1 hd.edge₁_mem u (hd.ends_edge₁ ▸ Sym2.mem_mk_left _ _)
  have hv_lt : v < uCfg.n := hnEq ▸ hends_lt e1 hd.edge₁_mem v (hd.ends_edge₁ ▸ Sym2.mem_mk_right _ _)
  have hw_lt : wv < uCfg.n := hnEq ▸ hends_lt e2 hd.edge₂_mem wv (hd.ends_edge₂ ▸ Sym2.mem_mk_right _ _)
  -- Step 2: check `edgeOwner[e1]`
  sep_step from (uCfg, G, U, idMap, ds) with ho1_0 ho1_pos
  sep_step
  · -- `0 < o1`: `e1` is owned by slot `o1 - 1`
    obtain ⟨g, hg_slot, he1_g⟩ := (ho1_pos (o1 - 1)).mp (by omega)
    have hgU : g ∈ U := hid_mem (o1 - 1) g hg_slot
    have ho1_id_lt : o1 - 1 < uCfg.m := by
      obtain ⟨id', hid', hslot'⟩ := hid_surj g hgU
      have heq := hid_inj (o1 - 1) id' g hg_slot hslot'
      omega
    sep_step; sep_step from (uCfg, G, U, idMap, ds) with hm_iff hm_01
    sep_step
    · -- `m == 1`: slot `o1 - 1` equals `f0`, so `f0 ∈ U` and `insert f0 U = U`!
      have hf_slot : idMap (o1 - 1) = some f0 := hm_iff.mp hcond_2
      have hfU : f0 ∈ U := hid_mem (o1 - 1) f0 hf_slot
      have hins_eq : insert f0 U = U := Finset.insert_eq_of_mem hfU
      sep_run
      · rw [IsInsertResult]; simp only [show o1 ≠ 0 by omega, ↓reduceIte]
        exact ⟨fun _ => congrArg some hins_eq.symm, fun hnot => absurd (hins_eq.symm ▸ hSep) hnot⟩
      · exact fun _ => ⟨ho1_id_lt, hf_slot⟩
    · -- `m == 0`: slot `o1 - 1` is `g ≠ f0` sharing edge `e1`, so `insert f0 U` is NOT separable!
      have hne_fg : f0 ≠ g := fun heq => by
        rw [← heq] at hg_slot
        have h1 := hm_iff.mpr hg_slot; omega
      have hnot_sep : ¬ IsSeparable G cCfg.μ χ (insert f0 U) := fun hs =>
        Finset.disjoint_left.mp
          (hs.edge_disjoint f0 (Finset.mem_insert_self _ _) g (Finset.mem_insert_of_mem hgU) hne_fg)
          (Finset.mem_insert_self _ _) he1_g
      sep_run
      exact ⟨fun hs => absurd hs hnot_sep, fun _ => rfl⟩
  -- `o1 = 0`: `e1` is free
  sep_step
  have he1_free : ∀ id g, idMap id = some g → e1 ∉ g.edges := ho1_0.mp (by omega)
  -- Step 3: check `edgeOwner[e2]`
  sep_step from (uCfg, G, U, idMap, ds) with ho2_0 ho2_pos
  sep_step
  · -- `0 < o2`: `e2` is owned by some `g ∈ U`, and since `e1 ∉ g.edges`, `f0 ≠ g`!
    obtain ⟨g, hg_slot, he2_g⟩ := (ho2_pos (o2 - 1)).mp (by omega)
    have hgU : g ∈ U := hid_mem (o2 - 1) g hg_slot
    have hne_fg : f0 ≠ g := fun heq => he1_free (o2 - 1) g hg_slot (heq ▸ Finset.mem_insert_self _ _)
    have hnot_sep : ¬ IsSeparable G cCfg.μ χ (insert f0 U) := fun hs =>
      Finset.disjoint_left.mp
        (hs.edge_disjoint f0 (Finset.mem_insert_self _ _) g (Finset.mem_insert_of_mem hgU) hne_fg)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) he2_g
    sep_run
    exact ⟨fun hs => absurd hs hnot_sep, fun _ => rfl⟩
  sep_step
  have he2_free : ∀ id g, idMap id = some g → e2 ∉ g.edges := ho2_0.mp (by omega)
  have hed : ∀ g ∈ U, Disjoint f0.edges g.edges := by
    intro g hgU
    obtain ⟨id', _, hslot'⟩ := hid_surj g hgU
    rw [Finset.disjoint_left]
    intro e he
    simp only [f0, UFan3.edges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact he1_free id' g hslot'
    · exact he2_free id' g hslot'
  have hf_not_mem : f0 ∉ U := fun hm =>
    Finset.disjoint_left.mp (hed f0 hm) (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  -- Step 4: 3 queries to `ψ` (`u3FindUFan`)
  sep_step from (uCfg, G, U, idMap) with _ hp1_0 hp1_pos
  sep_step
  · obtain ⟨_, g, hg_slot, hgc⟩ := (hp1_pos (p1 - 1)).mp (by omega)
    have hgU : g ∈ U := hid_mem (p1 - 1) g hg_slot
    have hnot_sep : ¬ IsSeparable G cCfg.μ χ (insert f0 U) := fun hs =>
      hf_not_mem ((hs.color_inj u f0 (Finset.mem_insert_self _ _) g (Finset.mem_insert_of_mem hgU)
        cu (UFan3.colorAt_center f0) hgc) ▸ hgU)
    sep_run
    exact ⟨fun hs => absurd hs hnot_sep, fun _ => rfl⟩
  sep_step
  have hcol_u : ∀ g ∈ U, g.colorAt u ≠ some cu := hp1_0.mp (by omega)
  sep_step from (uCfg, G, U, idMap) with _ hp2_0 hp2_pos
  sep_step
  · obtain ⟨_, g, hg_slot, hgc⟩ := (hp2_pos (p2 - 1)).mp (by omega)
    have hgU : g ∈ U := hid_mem (p2 - 1) g hg_slot
    have hnot_sep : ¬ IsSeparable G cCfg.μ χ (insert f0 U) := fun hs =>
      hf_not_mem ((hs.color_inj v f0 (Finset.mem_insert_self _ _) g (Finset.mem_insert_of_mem hgU)
        cv (UFan3.colorAt_leaf₁ hd.center_ne_leaf₁) hgc) ▸ hgU)
    sep_run
    exact ⟨fun hs => absurd hs hnot_sep, fun _ => rfl⟩
  sep_step
  have hcol_v : ∀ g ∈ U, g.colorAt v ≠ some cv := hp2_0.mp (by omega)
  sep_step from (uCfg, G, U, idMap) with _ hp3_0 hp3_pos
  sep_step
  · obtain ⟨_, g, hg_slot, hgc⟩ := (hp3_pos (p3 - 1)).mp (by omega)
    have hgU : g ∈ U := hid_mem (p3 - 1) g hg_slot
    have hnot_sep : ¬ IsSeparable G cCfg.μ χ (insert f0 U) := fun hs =>
      hf_not_mem ((hs.color_inj wv f0 (Finset.mem_insert_self _ _) g (Finset.mem_insert_of_mem hgU)
        cw (UFan3.colorAt_leaf₂ hd.center_ne_leaf₂ hd.leaf₁_ne_leaf₂) hgc) ▸ hgU)
    sep_run
    exact ⟨fun hs => absurd hs hnot_sep, fun _ => rfl⟩
  sep_step
  have hcol_w : ∀ g ∈ U, g.colorAt wv ≠ some cw := hp3_0.mp (by omega)
  -- Step 5: commit insertion!
  have hcol_all : ∀ g ∈ U, g.colorAt u ≠ some cu ∧ g.colorAt v ≠ some cv ∧ g.colorAt wv ≠ some cw :=
    fun g hg => ⟨hcol_u g hg, hcol_v g hg, hcol_w g hg⟩
  have hsep_ins : IsSeparable G cCfg.μ χ (insert f0 U) := by
    rw [isSeparable_iff_structurally3]
    refine ⟨?_, fun g hg => ?_⟩
    · have hS' := u3Insert_structSep hstruct hvf hed hcol_all
      rwa [hμEq] at hS'
    · rcases Finset.mem_insert.mp hg with rfl | hgU
      · exact hd
      · exact hSep.mem_damaged g hgU
  sep_step from (uCfg, G, U, idMap) with hid_lt hid_none hpres
  sep_apply subColoringDS_of_preservesNonPsi hpres
  sep_run
  · rw [IsInsertResult]; simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact ⟨fun _ => trivial, fun hnot => absurd hsep_ins hnot⟩
  · simp [hid_lt]

end VizingDet.Sec8
