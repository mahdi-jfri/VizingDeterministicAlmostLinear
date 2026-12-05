module

public import VizingDet.Sec8.SubColoringOps
public import Vizing.DS9.AltPathProg

/-!
# Section 8 alternating-path walking and traversal on `SubColoringDS`

Implements and verifies maximal `{a, b}`-alternating path walking and edge-recording traversal on
top of `SubColoringDS` (`ds.tex`, Section 8), reusing the pure path lemmas and `altPathTraverse`
procedure body from `Vizing.DS9.AltPathProg`:

* `subAltPathWalk (fEdgeOfColor fOtherEnd) (cH, x0, a, b, outBuf)`: walks the maximal
  `{a, b}`-alternating path `P = G.maxAltPath cfg.μ χ a b x0` with zero scratch buffer, writes
  `(G.maxAltPathEnd cfg.μ χ a b x0, P.length)` into `outBuf[0..1]`, and returns the far endpoint
  `G.maxAltPathEnd cfg.μ χ a b x0` in `150 * |P| + 180` oracle steps (`O(|P| + 1)`).
* `subAltPathTraverse_omeets`: proves that `Vizing.DS9.altPathTraverse` (bound-capped traversal
  recording edges into `buf` and far vertex into `endOut`) meets `subAltPathTraverseSpec` on
  `SubColoringDS` in `160 * min |P| cap + 200` oracle steps (`O(min(|P|, cap) + 1)`).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9

namespace VizingDet.Sec8

/-! ### `subAltPathWalk`: zero-scratch walk returning `(endV, len)` -/

/-- Walk the maximal `{a, b}`-alternating path starting at `x0` with zero scratch memory, writing
`(endV, len)` to `outBuf[0..1]` and returning `endV` in `O(|P| + 1)` oracle time. -/
wram_def subAltPathWalk (fEdgeOfColor fOtherEnd : ℕ) (cH, x0, a, b, outBuf) {
  r := fEdgeOfColor(cH, x0, a)
  if 0 < r {
    curCol := a
    otherCol := b
  } else {
    r := fEdgeOfColor(cH, x0, b)
    curCol := b
    otherCol := a
  }
  x := x0
  len := 0
  while 0 < r {
    e := r - 1
    x := fOtherEnd(cH, e, x)
    len := len + 1
    tmp := curCol
    curCol := otherCol
    otherCol := tmp
    r := fEdgeOfColor(cH, x, curCol)
  }
  mem[outBuf] := x
  mem[outBuf + 1] := len
  return x
}

/-- Specification of `subAltPathWalk`: writes `(G.maxAltPathEnd cfg.μ χ a b x0, P.length)` into
`outBuf[0..1]` and returns `G.maxAltPathEnd cfg.μ χ a b x0`, leaving `subColoringDS` and `ds`
unchanged, in `O(|P| + 1)` oracle time. -/
def subAltPathWalkSpec (w : ℕ) :
    OSpec DictState (SubColCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, χ, x0, a, b, v0, v1) args ds =>
    ⨆ (cH : ℕ) (outBuf : ℕ),
      ⌜args = [cH, x0, a, b, outBuf] ∧
        x0 < cfg.n ∧ 1 ≤ a ∧ a ≤ cfg.μ ∧ 1 ≤ b ∧ b ≤ cfg.μ ∧ a ≠ b ∧
        (a ∈ G.miss cfg.μ χ x0 ∨ b ∈ G.miss cfg.μ χ x0)⌝ *
      subColoringDS w cH cfg G χ ds * (outBuf ↦ v0) * (outBuf + 1 ↦ v1)
  post := fun (cfg, G, χ, x0, a, b, _, _) args ds endV ds' =>
    ⨆ (cH : ℕ) (outBuf : ℕ),
      let P := G.maxAltPath cfg.μ χ a b x0
      ⌜args = [cH, x0, a, b, outBuf] ∧ ds' = ds ∧
        endV = G.maxAltPathEnd cfg.μ χ a b x0 ∧
        endV < cfg.n⌝ *
      subColoringDS w cH cfg G χ ds * (outBuf ↦ endV) * (outBuf + 1 ↦ P.length)

private structure WalkLoopInv (cfg : SubColCfg) (P vs : List ℕ)
    (c₁ c₂ k cur oth xv rv : ℕ) : Prop where
  k_le : k ≤ P.length
  xv_eq : xv = vs.getD k 0
  xv_lt : xv < cfg.n
  cur_eq : cur = if k % 2 = 0 then c₁ else c₂
  oth_eq : oth = if k % 2 = 0 then c₂ else c₁
  rv_eq : rv = if k < P.length then P.getD k 0 + 1 else 0

private theorem subAltPathWalk_tail {w : ℕ} {dp : RDictProcs}
    {p : Program} {fEdgeOfColor fOtherEnd : ℕ}
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((subColEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((subColOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    {cfg : SubColCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {cH x0 a b outBuf v0 v1 r0 c₁ c₂ : ℕ} {ds : DictState} {P vs : List ℕ}
    (hproper : G.IsPartialColoring cfg.μ χ) (hW : SubColWordOk w cfg)
    (hE : G.edges = Finset.range cfg.m)
    (hx0 : x0 < cfg.n) (ha1 : 1 ≤ a) (ha2 : a ≤ cfg.μ) (hb1 : 1 ≤ b) (hb2 : b ≤ cfg.μ) (hab : a ≠ b)
    (hP_eq : P = G.maxAltPath cfg.μ χ a b x0)
    (hP_spec : G.IsMaxAltPathFrom cfg.μ χ a b x0 (G.maxAltPathEnd cfg.μ χ a b x0) P)
    (hwalk : G.WalkVertices P vs) (hhead : vs.head? = some x0)
    (hlast : vs.getLast? = some (G.maxAltPathEnd cfg.μ χ a b x0))
    (hc12 : (c₁ = a ∧ c₂ = b) ∨ (c₁ = b ∧ c₂ = a))
    (halt : EdgeGraph.AltColors χ c₁ c₂ P)
    (hr0 : r0 = if 0 < P.length then P.getD 0 0 + 1 else 0)
    {z : ℤ} (hz : (150 * P.length + 50 : ℤ) ≤ z)
    (hregs : ∀ v ∈ [cH, x0, a, b, outBuf, r0, c₁, c₂, 0, 0, 0, 0], v < 2 ^ w) :
    let sTail : Stmt :=
      Stmt.assign 8 (Expr.reg 1) ;;
      Stmt.assign 9 (Expr.const 0) ;;
      Stmt.loop (Expr.bin BinOp.lt (Expr.const 0) (Expr.reg 5))
        (Stmt.assign 10 (Expr.bin BinOp.sub (Expr.reg 5) (Expr.const 1)) ;;
         Stmt.call 8 fOtherEnd [Expr.reg 0, Expr.reg 10, Expr.reg 8] ;;
         Stmt.assign 9 (Expr.bin BinOp.add (Expr.reg 9) (Expr.const 1)) ;;
         Stmt.assign 11 (Expr.reg 6) ;;
         Stmt.assign 6 (Expr.reg 7) ;;
         Stmt.assign 7 (Expr.reg 11) ;;
         Stmt.call 5 fEdgeOfColor [Expr.reg 0, Expr.reg 8, Expr.reg 6]) ;;
      Stmt.store (Expr.reg 4) (Expr.reg 8) ;;
      Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 1)) (Expr.reg 9) ;;
      Stmt.ret (Expr.reg 8)
    WordRAM.OSE (rdictOracle w dp isPriv) w p
      ["cH", "x0", "a", "b", "outBuf", "r", "curCol", "otherCol", "x", "len", "e", "tmp"]
      [cH, x0, a, b, outBuf, r0, c₁, c₂, 0, 0, 0, 0] ds z
      [outBuf ↦ v0, outBuf + 1 ↦ v1, subColoringDS w cH cfg G χ ds]
      sTail
      (fun o _ ds' =>
        ⨆ (cH_1 : ℕ) (outBuf_1 : ℕ),
          ⌜[cH, x0, a, b, outBuf] = [cH_1, x0, a, b, outBuf_1] ∧ ds' = ds ∧
            o.value = G.maxAltPathEnd cfg.μ χ a b x0 ∧ o.value < cfg.n⌝ *
          subColoringDS w cH_1 cfg G χ ds *
          (outBuf_1 ↦ o.value) * (outBuf_1 + 1 ↦ P.length)) := by
  intro sTail
  have hP_len_le : P.length ≤ cfg.m := isPathFrom_length_le hE hP_spec.1.1
  have hm_lt : cfg.m + 1 < 2 ^ w := hW.m_lt
  have hvs0 : vs.getD 0 0 = x0 := by
    cases vs with | nil => simp at hhead | cons v t => simp at hhead; simp [hhead]
  have hc1_b : 1 ≤ c₁ ∧ c₁ ≤ cfg.μ := by rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hc2_b : 1 ≤ c₂ ∧ c₂ ≤ cfg.μ := by rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  sep_step; sep_step
  sep_while
    (fun (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let (k, cur, oth, xv, rv, ev, tv) := s
      ⟨[cH, x0, a, b, outBuf, rv, cur, oth, xv, k, ev, tv], ds,
       WalkLoopInv cfg P vs c₁ c₂ k cur oth xv rv,
       150 * (P.length - k) + 30,
       [outBuf ↦ v0, outBuf + 1 ↦ v1, subColoringDS w cH cfg G χ ds]⟩)
    (fun s => P.length - s.1)
    from (0, c₁, c₂, x0, r0, 0, 0)
    with ⟨k, cur, oth, xv, rv, ev, tv⟩
  · -- Loop body: `0 < rv` implies `k < P.length`
    have hk_le := hinv.k_le
    have hk_lt : k < P.length := by
      by_contra hge; have := hinv.rv_eq; simp only [hge, ↓reduceIte] at this; omega
    have hP_ne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hrv_eq : rv = P[k]'hk_lt + 1 := by
      have := hinv.rv_eq; simp only [hk_lt, ↓reduceIte] at this
      rwa [List.getD_eq_getElem P 0 hk_lt] at this
    have hxv_eq : xv = vs[k]'(by rw [hwalk.length_eq]; omega) := by
      have := hinv.xv_eq; rwa [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)] at this
    have hek_lt : P[k]'hk_lt < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step k hk_lt).1)
    have hxk_mem : xv ∈ G.ends P[k] := by
      rw [hxv_eq]; exact (hwalk.step k hk_lt).2 ▸ Sym2.mem_mk_left _ _
    have hoth1 : 1 ≤ oth := by rw [hinv.oth_eq]; split_ifs <;> omega
    have hoth2 : oth ≤ cfg.μ := by rw [hinv.oth_eq]; split_ifs <;> omega
    sep_step; rw [hrv_eq]; simp only [Nat.add_sub_cancel]
    sep_step from (cfg, G, χ, ds) with hend_k hx_next_lt hx_next_ne
    have hx_next_eq : x = vs[k + 1]'(by rw [hwalk.length_eq]; omega) := by
      have hs := (hwalk.step k hk_lt).2
      rw [hxv_eq] at hend_k; rw [hend_k] at hs
      exact Sym2.congr_right.mp hs
    have hx_next_getD : x = vs.getD (k + 1) 0 := by
      rw [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)]; exact hx_next_eq
    sep_step; sep_step; sep_step; sep_step
    sep_step from (cfg, G, χ)
    have hr'_0 : r = 0 ↔ oth ∈ G.miss cfg.μ χ x := by assumption
    have hr'_some : ∀ e, r = e + 1 ↔ e ∈ G.edges ∧ x ∈ G.ends e ∧ χ e = some oth := by assumption
    have hoth_eq : oth = if (k + 1) % 2 = 0 then c₁ else c₂ := by
      rw [hinv.oth_eq]
      by_cases hp : k % 2 = 0
      · have hp1 : (k + 1) % 2 = 1 := by omega
        simp only [hp, hp1, one_ne_zero, ↓reduceIte]
      · have hp1 : (k + 1) % 2 = 0 := by omega
        simp only [hp, hp1, ↓reduceIte]
    have hcur_eq : cur = if (k + 1) % 2 = 0 then c₂ else c₁ := by
      rw [hinv.cur_eq]
      by_cases hp : k % 2 = 0
      · have hp1 : (k + 1) % 2 = 1 := by omega
        simp only [hp, hp1, one_ne_zero, ↓reduceIte]
      · have hp1 : (k + 1) % 2 = 0 := by omega
        simp only [hp, hp1, ↓reduceIte]
    have hr'_eq : r = (if k + 1 < P.length then P.getD (k + 1) 0 + 1 else 0) := by
      by_cases hk1 : k + 1 < P.length
      · simp only [hk1, ↓reduceIte, List.getD_eq_getElem P 0 hk1]
        have hstep1 := altPath_edge_at_k hproper hwalk halt hk1
        exact (hr'_some P[k + 1]).mpr ⟨hstep1.1, hx_next_eq ▸ hstep1.2.1, hoth_eq ▸ hstep1.2.2.1⟩
      · simp only [hk1, ↓reduceIte]
        have hk1_eq : k + 1 = P.length := by omega
        have hy_eq : vs[k + 1]'(by rw [hwalk.length_eq]; omega) = G.maxAltPathEnd cfg.μ χ a b x0 := by
          have := walkVertices_last hwalk hlast; simpa [hk1_eq] using this
        have hmiss_end := altPath_end_missing hP_spec hP_ne hab hc12 hwalk hlast halt
        exact hr'_0.mpr (by rw [hx_next_eq, hy_eq, hoth_eq, hk1_eq]; exact hmiss_end)
    exact ⟨by omega, hx_next_getD, hx_next_lt, hoth_eq, hcur_eq, hr'_eq⟩
  · -- After loop (`rv = 0` → `k = P.length`)
    have hk_eq : k = P.length := by
      by_contra hne
      have hk_lt : k < P.length := by have := hinv.k_le; omega
      have := hinv.rv_eq; simp only [hk_lt, ↓reduceIte] at this; omega
    have hxv_end : xv = G.maxAltPathEnd cfg.μ χ a b x0 := by
      rw [hinv.xv_eq, hk_eq, List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)]
      exact walkVertices_last hwalk hlast
    have hxv_lt := hinv.xv_lt
    subst hk_eq
    sep_run
  · exact ⟨Nat.zero_le _, hvs0.symm, hx0, by simp, by simp, hr0⟩

theorem subAltPathWalk_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fEdgeOfColor fOtherEnd : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (subAltPathWalk fEdgeOfColor fOtherEnd))
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((subColEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((subColOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((subAltPathWalkSpec w).withCost fun x _ =>
        let (cfg, G, χ, x0, a, b, _, _) := x
        150 * (G.maxAltPath cfg.μ χ a b x0).length + 180) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, G, χ, x0, a, b, v0, v1⟩ with hx0 ha1 ha2 hb1 hb2 hab hmiss
  sep_words
  have hproper : G.IsPartialColoring cfg.μ χ := hwords_1
  have hW : SubColWordOk w cfg := hwords_2
  have hE : G.edges = Finset.range cfg.m := hwords
  set P := G.maxAltPath cfg.μ χ a b x0 with hP_def
  set y := G.maxAltPathEnd cfg.μ χ a b x0 with hy_def
  have hP_spec : G.IsMaxAltPathFrom cfg.μ χ a b x0 y P :=
    G.maxAltPath_spec hproper (Finset.mem_Icc.mpr ⟨ha1, ha2⟩) (Finset.mem_Icc.mpr ⟨hb1, hb2⟩) hmiss
  obtain ⟨vs, hwalk, hhead, hlast, _⟩ := hP_spec.1.1
  have hvs0 : vs[0]'(by rw [hwalk.length_eq]; omega) = x0 := by
    cases vs with | nil => simp at hhead | cons v t => simp at hhead; exact hhead
  sep_step from (cfg, G, χ) with hr1_0 hr1_some
  sep_step
  · -- `0 < r`: first edge has color `a`
    have ha_not : a ∉ G.miss cfg.μ χ x0 := fun hm => by have := hr1_0.mpr hm; omega
    have hP_ne : P ≠ [] := fun hnil => ha_not (hP_spec.2.1 hnil).1
    have hP_pos : 0 < P.length := List.length_pos_iff.mpr hP_ne
    obtain ⟨c₁, c₂, hc12, halt, hc2_miss⟩ := isMaxAltPathFrom_start_colors hP_spec hP_ne
    have hc1_a : c₁ = a ∧ c₂ = b := by
      rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd hc2_miss ha_not
    rw [hc1_a.1, hc1_a.2] at halt
    have hr_eq : r = if 0 < P.length then P.getD 0 0 + 1 else 0 := by
      simp only [hP_pos, ↓reduceIte, List.getD_eq_getElem P 0 hP_pos]
      exact (hr1_some P[0]).mpr ⟨(hwalk.step 0 hP_pos).1,
        by have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _,
        by simpa using halt 0 hP_pos⟩
    sep_step; sep_step; sep_step
    have hr_lt : r < 2 ^ w := by
      have he0 : P[0]'hP_pos < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step 0 hP_pos).1)
      have := hW.m_lt
      rw [hr_eq]; simp only [hP_pos, ↓reduceIte, List.getD_eq_getElem P 0 hP_pos]; omega
    refine subAltPathWalk_tail isPriv hEdge hOther hproper hW hE hx0 ha1 ha2 hb1 hb2 hab
      hP_def hP_spec hwalk hhead hlast (Or.inl ⟨rfl, rfl⟩) halt hr_eq ?_ ?_
    · omega
    · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | omega
  · -- `r = 0`: `a` is missing at `x0`, probe `b`
    have ha_miss : a ∈ G.miss cfg.μ χ x0 := hr1_0.mp (by omega)
    sep_step; sep_step from (cfg, G, χ) with hr2_0 hr2_some
    have hcase : EdgeGraph.AltColors χ b a P ∧
        r_1 = if 0 < P.length then P.getD 0 0 + 1 else 0 := by
      by_cases hnil : P = []
      · refine ⟨fun _ hi => by rw [hnil] at hi; simp at hi, ?_⟩
        simp only [hnil, List.length_nil, lt_self_iff_false, ↓reduceIte]
        exact hr2_0.mpr (hP_spec.2.1 hnil).2
      · have hP_pos : 0 < P.length := List.length_pos_iff.mpr hnil
        obtain ⟨c₁, c₂, hc12, halt, _⟩ := isMaxAltPathFrom_start_colors hP_spec hnil
        have hc1_b : c₁ = b ∧ c₂ = a := by
          rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exfalso
            have hc0 := halt 0 hP_pos; simp at hc0
            have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs
            exact (EdgeGraph.mem_miss.mp ha_miss).2 P[0] (hwalk.step 0 hP_pos).1
              (hs ▸ Sym2.mem_mk_left _ _) hc0
          · exact ⟨rfl, rfl⟩
        rw [hc1_b.1, hc1_b.2] at halt
        refine ⟨halt, ?_⟩
        simp only [hP_pos, ↓reduceIte, List.getD_eq_getElem P 0 hP_pos]
        exact (hr2_some P[0]).mpr ⟨(hwalk.step 0 hP_pos).1,
          by have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _,
          by simpa using halt 0 hP_pos⟩
    have hr1_lt : r_1 < 2 ^ w := by
      rw [hcase.2]; split_ifs with hp
      · have he0 : P[0]'hp < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step 0 hp).1)
        have := hW.m_lt; rw [List.getD_eq_getElem P 0 hp]; omega
      · omega
    sep_step; sep_step; sep_step
    refine subAltPathWalk_tail isPriv hEdge hOther hproper hW hE hx0 ha1 ha2 hb1 hb2 hab
      hP_def hP_spec hwalk hhead hlast (Or.inr ⟨rfl, rfl⟩) hcase.1 hcase.2 ?_ ?_
    · omega
    · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | omega

/-! ### `subAltPathTraverse`: reuse `Vizing.DS9.altPathTraverse` on `SubColoringDS` -/

/-- Specification of `Vizing.DS9.altPathTraverse` on `SubColoringDS`: writes the first
`min |P| cap` edges of `P = G.maxAltPath cfg.μ χ a b x0` into `buf[0 .. len - 1]`, writes the
reached vertex into `mem[endOut]` (equal to `G.maxAltPathEnd cfg.μ χ a b x0` whenever
`|P| ≤ cap`), and returns `len = min |P| cap`, leaving `subColoringDS` and `ds` unchanged. -/
def subAltPathTraverseSpec (w : ℕ) :
    OSpec DictState (SubColCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (cfg, G, χ, x0, a, b, cap, bufL, endVal) args ds =>
    ⨆ (cH : ℕ) (buf : ℕ) (endOut : ℕ),
      ⌜args = [cH, x0, a, b, cap, buf, endOut] ∧
        x0 < cfg.n ∧ 1 ≤ a ∧ a ≤ cfg.μ ∧ 1 ≤ b ∧ b ≤ cfg.μ ∧ a ≠ b ∧
        (a ∈ G.miss cfg.μ χ x0 ∨ b ∈ G.miss cfg.μ χ x0) ∧
        cap ≤ bufL.length ∧ cap < 2 ^ w⌝ *
      subColoringDS w cH cfg G χ ds * Assn.list buf bufL * (endOut ↦ endVal)
  post := fun (cfg, G, χ, x0, a, b, cap, bufL, _) args ds len ds' =>
    ⨆ (cH : ℕ) (buf : ℕ) (endOut : ℕ) (bufL' : List ℕ) (endV : ℕ),
      let P := G.maxAltPath cfg.μ χ a b x0
      ⌜args = [cH, x0, a, b, cap, buf, endOut] ∧ ds' = ds ∧
        len = min P.length cap ∧
        bufL'.length = bufL.length ∧
        bufL'.take len = P.take len ∧
        (P.length ≤ cap → endV = G.maxAltPathEnd cfg.μ χ a b x0) ∧
        endV < cfg.n ∧
        G.IsPathFrom x0 endV (P.take len)⌝ *
      subColoringDS w cH cfg G χ ds * Assn.list buf bufL' * (endOut ↦ endV)

private structure SubTraverseLoopInv (cfg : SubColCfg) (P vs bufL : List ℕ)
    (L c₁ c₂ k : ℕ) (bL : List ℕ) (cur oth xv rv : ℕ) : Prop where
  k_le : k ≤ L
  len_eq : bL.length = bufL.length
  take_eq : bL.take k = P.take k
  xv_eq : xv = vs.getD k 0
  xv_lt : xv < cfg.n
  cur_eq : cur = if k % 2 = 0 then c₁ else c₂
  oth_eq : oth = if k % 2 = 0 then c₂ else c₁
  rv_eq : rv = if k < L then P.getD k 0 + 1 else 0

private theorem walkVertices_take_isPathFrom {G : EdgeGraph ℕ ℕ} {P vs : List ℕ} {x0 : ℕ}
    (hwalk : G.WalkVertices P vs) (hhead : vs.head? = some x0) (hvs_nd : vs.Nodup)
    {L : ℕ} (hL : L ≤ P.length) :
    G.IsPathFrom x0 (vs.getD L 0) (P.take L) := by
  refine ⟨vs.take (L + 1), ?_, ?_, ?_, hvs_nd.take⟩
  · refine ⟨by simp [hwalk.length_eq], fun i hi => ?_⟩
    simp only [List.length_take] at hi
    have hiP : i < P.length := by omega
    have hs := hwalk.step i hiP
    simpa [List.getElem_take] using hs
  · cases vs with
    | nil => simp at hhead
    | cons v t => simp at hhead; simp [hhead]
  · have hlen_vs := hwalk.length_eq
    have hlt : L < vs.length := by omega
    rw [List.getD_eq_getElem vs 0 hlt]
    have hne : vs.take (L + 1) ≠ [] := by
      intro h0; have := congrArg List.length h0; simp only [List.length_take, List.length_nil] at this; omega
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    simp [List.getElem_take, show min (L + 1) vs.length - 1 = L by omega]

private theorem subAltPathTraverse_tail {w : ℕ} {dp : RDictProcs}
    {p : Program} {fEdgeOfColor fOtherEnd : ℕ}
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((subColEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((subColOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    {cfg : SubColCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {cH x0 a b cap buf endOut endVal r0 c₁ c₂ : ℕ} {bufL : List ℕ} {ds : DictState} {P vs : List ℕ}
    (hproper : G.IsPartialColoring cfg.μ χ) (hW : SubColWordOk w cfg)
    (hE : G.edges = Finset.range cfg.m)
    (hx0 : x0 < cfg.n) (ha1 : 1 ≤ a) (ha2 : a ≤ cfg.μ) (hb1 : 1 ≤ b) (hb2 : b ≤ cfg.μ) (hab : a ≠ b)
    (hcap_buf : cap ≤ bufL.length)
    (hP_eq : P = G.maxAltPath cfg.μ χ a b x0)
    (hP_spec : G.IsMaxAltPathFrom cfg.μ χ a b x0 (G.maxAltPathEnd cfg.μ χ a b x0) P)
    (hwalk : G.WalkVertices P vs) (hhead : vs.head? = some x0)
    (hlast : vs.getLast? = some (G.maxAltPathEnd cfg.μ χ a b x0)) (hvs_nd : vs.Nodup)
    (hc12 : (c₁ = a ∧ c₂ = b) ∨ (c₁ = b ∧ c₂ = a))
    (halt : EdgeGraph.AltColors χ c₁ c₂ P)
    (hr0 : r0 = if 0 < P.length then P.getD 0 0 + 1 else 0)
    {z : ℤ} (hz : (160 * min P.length cap + 65 : ℤ) ≤ z)
    (hregs : ∀ v ∈ [cH, x0, a, b, cap, buf, endOut, r0, c₁, c₂, 0, 0, 0, 0], v < 2 ^ w) :
    let sTail : Stmt :=
      Stmt.cond (Expr.bin BinOp.eq (Expr.reg 4) (Expr.const 0)) (Stmt.assign 7 (Expr.const 0)) Stmt.nop ;;
      Stmt.assign 10 (Expr.reg 1) ;;
      Stmt.assign 11 (Expr.const 0) ;;
      Stmt.loop (Expr.bin BinOp.lt (Expr.const 0) (Expr.reg 7))
        (Stmt.assign 12 (Expr.bin BinOp.sub (Expr.reg 7) (Expr.const 1)) ;;
         Stmt.store (Expr.bin BinOp.add (Expr.reg 5) (Expr.reg 11)) (Expr.reg 12) ;;
         Stmt.call 10 fOtherEnd [Expr.reg 0, Expr.reg 12, Expr.reg 10] ;;
         Stmt.assign 11 (Expr.bin BinOp.add (Expr.reg 11) (Expr.const 1)) ;;
         Stmt.assign 13 (Expr.reg 8) ;;
         Stmt.assign 8 (Expr.reg 9) ;;
         Stmt.assign 9 (Expr.reg 13) ;;
         Stmt.cond (Expr.bin BinOp.lt (Expr.reg 11) (Expr.reg 4))
           (Stmt.call 7 fEdgeOfColor [Expr.reg 0, Expr.reg 10, Expr.reg 8])
           (Stmt.assign 7 (Expr.const 0))) ;;
      Stmt.store (Expr.reg 6) (Expr.reg 10) ;;
      Stmt.ret (Expr.reg 11)
    WordRAM.OSE (rdictOracle w dp isPriv) w p
      ["cH", "x0", "a", "b", "cap", "buf", "endOut", "r", "curCol", "otherCol", "x", "len", "e", "tmp"]
      [cH, x0, a, b, cap, buf, endOut, r0, c₁, c₂, 0, 0, 0, 0] ds z
      [Assn.list buf bufL, endOut ↦ endVal, subColoringDS w cH cfg G χ ds]
      sTail
      (fun o _ ds' =>
        ⨆ (cH_1 : ℕ) (buf_1 : ℕ) (endOut_1 : ℕ) (bufL' : List ℕ) (endV : ℕ),
          ⌜[cH, x0, a, b, cap, buf, endOut] = [cH_1, x0, a, b, cap, buf_1, endOut_1] ∧
            ds' = ds ∧ o.value = min P.length cap ∧
            bufL'.length = bufL.length ∧
            bufL'.take o.value = P.take o.value ∧
            (P.length ≤ cap → endV = G.maxAltPathEnd cfg.μ χ a b x0) ∧
            endV < cfg.n ∧ G.IsPathFrom x0 endV (P.take o.value)⌝ *
          subColoringDS w cH_1 cfg G χ ds * Assn.list buf_1 bufL' * (endOut_1 ↦ endV)) := by
  intro sTail
  have hP_len_le : P.length ≤ cfg.m := isPathFrom_length_le hE hP_spec.1.1
  have hm_lt : cfg.m + 1 < 2 ^ w := hW.m_lt
  have hvs0 : vs.getD 0 0 = x0 := by
    cases vs with | nil => simp at hhead | cons v t => simp at hhead; simp [hhead]
  have hc1_b : 1 ≤ c₁ ∧ c₁ ≤ cfg.μ := by rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hc2_b : 1 ≤ c₂ ∧ c₂ ≤ cfg.μ := by rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  set L := min P.length cap with hL_def
  sep_step
  · -- `cap == 0`: `L = 0`, loop runs 0 times
    sep_step; sep_step; sep_step
    sep_while (fun _ : Unit =>
      ⟨[cH, x0, a, b, cap, buf, endOut, 0, c₁, c₂, x0, 0, 0, 0], ds, True, 20,
       [Assn.list buf bufL, endOut ↦ endVal, subColoringDS w cH cfg G χ ds]⟩)
      (fun _ => 0) from ()
    sep_run
    · intro hle
      have hnil : P = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hnil] at hP_spec
      exact hP_spec.1.1.eq_of_nil
    · exact ⟨[x0], EdgeGraph.WalkVertices.nil x0, rfl, rfl, by simp⟩
  · -- `0 < cap`: `0 < L ↔ 0 < P.length`
    sep_step; sep_step; sep_step
    have hr0_L : r0 = if 0 < L then P.getD 0 0 + 1 else 0 := by
      rw [hr0]; simp only [hL_def]; by_cases hp : 0 < P.length <;> simp [hp, show 0 < cap by omega]
    sep_while
      (fun (s : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
        let (k, bL, cur, oth, xv, rv, ev, tv) := s
        ⟨[cH, x0, a, b, cap, buf, endOut, rv, cur, oth, xv, k, ev, tv], ds,
         SubTraverseLoopInv cfg P vs bufL L c₁ c₂ k bL cur oth xv rv,
         160 * (L - k) + 25,
         [subColoringDS w cH cfg G χ ds, Assn.list buf bL, endOut ↦ endVal]⟩)
      (fun s => L - s.1)
      from (0, bufL, c₁, c₂, x0, r0, 0, 0)
      with ⟨k, bL, cur, oth, xv, rv, ev, tv⟩
    · -- While body: `0 < rv` implies `k < L`
      have hk_le := hinv.k_le
      have hbl := hinv.len_eq
      have hk_lt : k < L := by
        by_contra hge; have := hinv.rv_eq; simp only [hge, ↓reduceIte] at this; omega
      have hk_P : k < P.length := by omega
      have hP_ne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hrv_eq : rv = P[k]'hk_P + 1 := by
        have := hinv.rv_eq; simp only [hk_lt, ↓reduceIte] at this
        rwa [List.getD_eq_getElem P 0 hk_P] at this
      have hxv_eq : xv = vs[k]'(by rw [hwalk.length_eq]; omega) := by
        have := hinv.xv_eq; rwa [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)] at this
      have hek_lt : P[k]'hk_P < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step k hk_P).1)
      have hxk_mem : xv ∈ G.ends P[k] := by
        rw [hxv_eq]; exact (hwalk.step k hk_P).2 ▸ Sym2.mem_mk_left _ _
      have hbtake : (bL.set k P[k]).take (k + 1) = P.take (k + 1) := by
        rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem (by simp [hbl]; omega),
          List.getElem?_eq_getElem hk_P, List.getElem_set_self, List.take_set_of_le (le_refl k),
          hinv.take_eq]
      sep_step; rw [hrv_eq]; simp only [Nat.add_sub_cancel]
      sep_step
      sep_step from (cfg, G, χ, ds) with hend_k hx_next_lt hx_next_ne
      have hx_next_eq : x = vs[k + 1]'(by rw [hwalk.length_eq]; omega) := by
        have hs := (hwalk.step k hk_P).2
        rw [hxv_eq] at hend_k; rw [hend_k] at hs
        exact Sym2.congr_right.mp hs
      have hx_next_getD : x = vs.getD (k + 1) 0 := by
        rw [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)]; exact hx_next_eq
      have hoth_eq : oth = if (k + 1) % 2 = 0 then c₁ else c₂ := by
        rw [hinv.oth_eq]
        by_cases hp : k % 2 = 0
        · have hp1 : (k + 1) % 2 = 1 := by omega
          simp only [hp, hp1, one_ne_zero, ↓reduceIte]
        · have hp1 : (k + 1) % 2 = 0 := by omega
          simp only [hp, hp1, ↓reduceIte]
      have hcur_eq : cur = if (k + 1) % 2 = 0 then c₂ else c₁ := by
        rw [hinv.cur_eq]
        by_cases hp : k % 2 = 0
        · have hp1 : (k + 1) % 2 = 1 := by omega
          simp only [hp, hp1, one_ne_zero, ↓reduceIte]
        · have hp1 : (k + 1) % 2 = 0 := by omega
          simp only [hp, hp1, ↓reduceIte]
      sep_step; sep_step; sep_step; sep_step
      sep_step
      · -- `k + 1 < cap`
        have hoth1 : 1 ≤ oth := by rw [hinv.oth_eq]; split_ifs <;> omega
        have hoth2 : oth ≤ cfg.μ := by rw [hinv.oth_eq]; split_ifs <;> omega
        sep_step from (cfg, G, χ)
        have hr'_0 : r = 0 ↔ oth ∈ G.miss cfg.μ χ x := by assumption
        have hr'_some : ∀ e, r = e + 1 ↔ e ∈ G.edges ∧ x ∈ G.ends e ∧ χ e = some oth := by assumption
        have hr'_eq : r = (if k + 1 < L then P.getD (k + 1) 0 + 1 else 0) := by
          by_cases hk1 : k + 1 < L
          · simp only [hk1, ↓reduceIte]
            have hk1_P : k + 1 < P.length := by omega
            rw [List.getD_eq_getElem P 0 hk1_P]
            have hstep1 := altPath_edge_at_k hproper hwalk halt hk1_P
            exact (hr'_some P[k + 1]).mpr ⟨hstep1.1, hx_next_eq ▸ hstep1.2.1, hoth_eq ▸ hstep1.2.2.1⟩
          · simp only [hk1, ↓reduceIte]
            have hk1_eq : k + 1 = P.length := by omega
            have hy_eq : vs[k + 1]'(by rw [hwalk.length_eq]; omega) = G.maxAltPathEnd cfg.μ χ a b x0 := by
              have := walkVertices_last hwalk hlast; simpa [hk1_eq] using this
            have hmiss_end := altPath_end_missing hP_spec hP_ne hab hc12 hwalk hlast halt
            exact hr'_0.mpr (by rw [hx_next_eq, hy_eq, hoth_eq, hk1_eq]; exact hmiss_end)
        exact ⟨by omega, by simp [hbl], hbtake, hx_next_getD, hx_next_lt, hoth_eq, hcur_eq, hr'_eq⟩
      · -- `k + 1 ≥ cap`, so `k + 1 = L`
        sep_step
        exact ⟨by omega, by simp [hbl], hbtake, hx_next_getD, hx_next_lt, hoth_eq, hcur_eq,
          by simp [show ¬(k + 1 < L) by omega]⟩
    · -- After loop (`rv = 0` → `k = L`)
      have hk_eq : k = L := by
        by_contra hne
        have hk_lt : k < L := by have := hinv.k_le; omega
        have := hinv.rv_eq; simp only [hk_lt, ↓reduceIte] at this; omega
      have hbl := hinv.len_eq
      have hbtake := hinv.take_eq
      have hxv_eq := hinv.xv_eq
      have hxv_lt := hinv.xv_lt
      subst hk_eq
      sep_run
      · intro hle
        have hLP : L = P.length := by omega
        rw [hxv_eq, hLP, List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)]
        exact walkVertices_last hwalk hlast
      · rw [hxv_eq]; exact walkVertices_take_isPathFrom hwalk hhead hvs_nd (by omega)
    · exact ⟨Nat.zero_le _, rfl, by simp, hvs0.symm, hx0, by simp, by simp, hr0_L⟩

theorem subAltPathTraverse_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fEdgeOfColor fOtherEnd : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (altPathTraverse fEdgeOfColor fOtherEnd))
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((subColEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((subColOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((subAltPathTraverseSpec w).withCost fun x _ =>
        let (cfg, G, χ, x0, a, b, cap, _, _) := x
        160 * min (G.maxAltPath cfg.μ χ a b x0).length cap + 200) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, G, χ, x0, a, b, cap, bufL, endVal⟩ with
    hx0 ha1 ha2 hb1 hb2 hab hmiss hcap_buf hcap_w
  sep_words
  have hproper : G.IsPartialColoring cfg.μ χ := hwords_1
  have hW : SubColWordOk w cfg := hwords_2
  have hE : G.edges = Finset.range cfg.m := hwords
  set P := G.maxAltPath cfg.μ χ a b x0 with hP_def
  set y := G.maxAltPathEnd cfg.μ χ a b x0 with hy_def
  have hP_spec : G.IsMaxAltPathFrom cfg.μ χ a b x0 y P :=
    G.maxAltPath_spec hproper (Finset.mem_Icc.mpr ⟨ha1, ha2⟩) (Finset.mem_Icc.mpr ⟨hb1, hb2⟩) hmiss
  obtain ⟨vs, hwalk, hhead, hlast, hvs_nd⟩ := hP_spec.1.1
  have hvs0 : vs[0]'(by rw [hwalk.length_eq]; omega) = x0 := by
    cases vs with | nil => simp at hhead | cons v t => simp at hhead; exact hhead
  sep_step from (cfg, G, χ) with hr1_0 hr1_some
  sep_step
  · -- `0 < r`: first edge has color `a`
    have ha_not : a ∉ G.miss cfg.μ χ x0 := fun hm => by have := hr1_0.mpr hm; omega
    have hP_ne : P ≠ [] := fun hnil => ha_not (hP_spec.2.1 hnil).1
    have hP_pos : 0 < P.length := List.length_pos_iff.mpr hP_ne
    obtain ⟨c₁, c₂, hc12, halt, hc2_miss⟩ := isMaxAltPathFrom_start_colors hP_spec hP_ne
    have hc1_a : c₁ = a ∧ c₂ = b := by
      rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd hc2_miss ha_not
    rw [hc1_a.1, hc1_a.2] at halt
    have hr_eq : r = if 0 < P.length then P.getD 0 0 + 1 else 0 := by
      simp only [hP_pos, ↓reduceIte, List.getD_eq_getElem P 0 hP_pos]
      exact (hr1_some P[0]).mpr ⟨(hwalk.step 0 hP_pos).1,
        by have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _,
        by simpa using halt 0 hP_pos⟩
    sep_step; sep_step; sep_step
    have hr_lt : r < 2 ^ w := by
      have he0 : P[0]'hP_pos < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step 0 hP_pos).1)
      have := hW.m_lt
      rw [hr_eq]; simp only [hP_pos, ↓reduceIte, List.getD_eq_getElem P 0 hP_pos]; omega
    refine subAltPathTraverse_tail isPriv hEdge hOther hproper hW hE hx0 ha1 ha2 hb1 hb2 hab
      hcap_buf hP_def hP_spec hwalk hhead hlast hvs_nd (Or.inl ⟨rfl, rfl⟩) halt hr_eq ?_ ?_
    · omega
    · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | omega
  · -- `r = 0`: `a` is missing at `x0`, probe `b`
    have ha_miss : a ∈ G.miss cfg.μ χ x0 := hr1_0.mp (by omega)
    sep_step; sep_step from (cfg, G, χ) with hr2_0 hr2_some
    have hcase : EdgeGraph.AltColors χ b a P ∧
        r_1 = if 0 < P.length then P.getD 0 0 + 1 else 0 := by
      by_cases hnil : P = []
      · refine ⟨fun _ hi => by rw [hnil] at hi; simp at hi, ?_⟩
        simp only [hnil, List.length_nil, lt_self_iff_false, ↓reduceIte]
        exact hr2_0.mpr (hP_spec.2.1 hnil).2
      · have hP_pos : 0 < P.length := List.length_pos_iff.mpr hnil
        obtain ⟨c₁, c₂, hc12, halt, _⟩ := isMaxAltPathFrom_start_colors hP_spec hnil
        have hc1_b : c₁ = b ∧ c₂ = a := by
          rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exfalso
            have hc0 := halt 0 hP_pos; simp at hc0
            have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs
            exact (EdgeGraph.mem_miss.mp ha_miss).2 P[0] (hwalk.step 0 hP_pos).1
              (hs ▸ Sym2.mem_mk_left _ _) hc0
          · exact ⟨rfl, rfl⟩
        rw [hc1_b.1, hc1_b.2] at halt
        refine ⟨halt, ?_⟩
        simp only [hP_pos, ↓reduceIte, List.getD_eq_getElem P 0 hP_pos]
        exact (hr2_some P[0]).mpr ⟨(hwalk.step 0 hP_pos).1,
          by have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _,
          by simpa using halt 0 hP_pos⟩
    have hr1_lt : r_1 < 2 ^ w := by
      rw [hcase.2]; split_ifs with hp
      · have he0 : P[0]'hp < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step 0 hp).1)
        have := hW.m_lt; rw [List.getD_eq_getElem P 0 hp]; omega
      · omega
    sep_step; sep_step; sep_step
    refine subAltPathTraverse_tail isPriv hEdge hOther hproper hW hE hx0 ha1 ha2 hb1 hb2 hab
      hcap_buf hP_def hP_spec hwalk hhead hlast hvs_nd (Or.inr ⟨rfl, rfl⟩) hcase.1 hcase.2 ?_ ?_
    · omega
    · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | omega

end VizingDet.Sec8
