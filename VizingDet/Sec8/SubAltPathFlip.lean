module

public import VizingDet.Sec8.SubAltPathWalk

/-!
# Section 8 alternating-path flipping on `SubColoringDS`

Proves `OMeets` specifications on `SubColoringDS` for the two alternating-path flip procedures
reused from `Vizing.DS9.AltPathProg`:

* `subAltPathFlip_omeets` (for `Vizing.DS9.altPathFlip`): flips `P = G.maxAltPath cfg.μ χ a b x0`
  in a single pass with zero scratch memory in `950 * |P| + 650` oracle steps (`O(|P| + 1)`),
  updating `subColoringDS` to `flipPath χ a b P`, preserving all non-`φ'` dictionary keys, writing
  `(G.maxAltPathEnd cfg.μ χ a b x0, P.length)` into `outBuf[0..1]`, and returning
  `G.maxAltPathEnd cfg.μ χ a b x0`.
* `subAltPathFlipBuf_omeets` (for `Vizing.DS9.altPathFlipBuf`): flips a pre-traversed maximal
  `{a, b}`-alternating path `P` stored in `buf[0 .. len - 1]` in two passes in
  `950 * |P| + 180` oracle steps (`O(|P| + 1)`).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9

namespace VizingDet.Sec8

/-! ### `subAltPathFlip`: 1-pass zero-scratch flip on `SubColoringDS` -/

/-- Specification of `Vizing.DS9.altPathFlip` on `SubColoringDS`: updates `subColoringDS` from
`χ` to `flipPath χ a b P` (where `P = G.maxAltPath cfg.μ χ a b x0`), preserves non-`φ'`
dictionary keys, writes `(G.maxAltPathEnd cfg.μ χ a b x0, P.length)` into `outBuf[0..1]`, and
returns `G.maxAltPathEnd cfg.μ χ a b x0` (with `endV < cfg.n`), in `O(|P| + 1)` oracle time. -/
def subAltPathFlipSpec (w : ℕ) :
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
      ⌜args = [cH, x0, a, b, outBuf] ∧
        endV = G.maxAltPathEnd cfg.μ χ a b x0 ∧
        endV < cfg.n ∧
        DictPreservesNonPhi ds ds'⌝ *
      subColoringDS w cH cfg G (flipPath χ a b P) ds' *
      (outBuf ↦ endV) * (outBuf + 1 ↦ P.length)

private structure SubFlipLoopInv (cfg : SubColCfg) (P vs : List ℕ) (ds0 : DictState)
    (c₁ c₂ k prevE xv prevCol curCol rv : ℕ) (dsCur : DictState) : Prop where
  k_ge : 1 ≤ k
  k_le : k ≤ P.length
  prevE_eq : prevE = P.getD (k - 1) 0
  x_eq : xv = vs.getD k 0
  x_lt : xv < cfg.n
  prevCol_eq : prevCol = if (k - 1) % 2 = 0 then c₁ else c₂
  curCol_eq : curCol = if k % 2 = 0 then c₁ else c₂
  rv_eq : rv = if k < P.length then P.getD k 0 + 1 else 0
  pres : DictPreservesNonPhi ds0 dsCur

private theorem subAltPathFlip_nonempty_body {w : ℕ} {dp : RDictProcs}
    {p : Program} {fEdgeOfColor fOtherEnd fColSet : ℕ}
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((subColEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((subColOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hSet : OMeets (rdictOracle w dp isPriv) w p fColSet
      ((subColSetSpec w).withCost fun _ _ => 400))
    {cfg : SubColCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {cH x0 a b outBuf v0 v1 c₁ c₂ : ℕ} {ds : DictState} {P vs : List ℕ}
    (hproper : G.IsPartialColoring cfg.μ χ) (hW : SubColWordOk w cfg)
    (hE : G.edges = Finset.range cfg.m)
    (ha1 : 1 ≤ a) (ha2 : a ≤ cfg.μ) (hb1 : 1 ≤ b) (hb2 : b ≤ cfg.μ) (hab : a ≠ b)
    (hP_eq : P = G.maxAltPath cfg.μ χ a b x0)
    (hP_spec : G.IsMaxAltPathFrom cfg.μ χ a b x0 (G.maxAltPathEnd cfg.μ χ a b x0) P)
    (hwalk : G.WalkVertices P vs) (hhead : vs.head? = some x0)
    (hlast : vs.getLast? = some (G.maxAltPathEnd cfg.μ χ a b x0)) (hvs_nd : vs.Nodup)
    (hP_ne : P ≠ []) (hc12 : (c₁ = a ∧ c₂ = b) ∨ (c₁ = b ∧ c₂ = a))
    (halt : EdgeGraph.AltColors χ c₁ c₂ P)
    {z : ℤ} (hz : (950 * P.length + 520 : ℤ) ≤ z)
    (hregs : ∀ v ∈ [cH, x0, a, b, outBuf, P[0]'(List.length_pos_iff.mpr hP_ne) + 1,
      c₁, c₂, 0, 0, 0, 0, 0, 0, 0], v < 2 ^ w) :
    let hP_pos : 0 < P.length := List.length_pos_iff.mpr hP_ne
    let sTail : Stmt :=
      (Stmt.cond (Expr.bin BinOp.eq (Expr.reg 5) (Expr.const 0))
        (Stmt.store (Expr.reg 4) (Expr.reg 1) ;;
         Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 1)) (Expr.const 0) ;;
         Stmt.ret (Expr.reg 1)) Stmt.nop) ;;
      Stmt.assign 8 (Expr.bin BinOp.sub (Expr.reg 5) (Expr.const 1)) ;;
      Stmt.call 9 fOtherEnd [Expr.reg 0, Expr.reg 8, Expr.reg 1] ;;
      Stmt.call 10 fColSet [Expr.reg 0, Expr.reg 8, Expr.const 0] ;;
      Stmt.assign 11 (Expr.const 1) ;;
      Stmt.call 5 fEdgeOfColor [Expr.reg 0, Expr.reg 9, Expr.reg 7] ;;
      Stmt.loop (Expr.bin BinOp.lt (Expr.const 0) (Expr.reg 5))
        (Stmt.assign 12 (Expr.bin BinOp.sub (Expr.reg 5) (Expr.const 1)) ;;
         Stmt.call 13 fOtherEnd [Expr.reg 0, Expr.reg 12, Expr.reg 9] ;;
         Stmt.call 10 fColSet [Expr.reg 0, Expr.reg 12, Expr.const 0] ;;
         Stmt.call 10 fColSet [Expr.reg 0, Expr.reg 8, Expr.reg 7] ;;
         Stmt.assign 8 (Expr.reg 12) ;;
         Stmt.assign 9 (Expr.reg 13) ;;
         Stmt.assign 14 (Expr.reg 6) ;;
         Stmt.assign 6 (Expr.reg 7) ;;
         Stmt.assign 7 (Expr.reg 14) ;;
         Stmt.assign 11 (Expr.bin BinOp.add (Expr.reg 11) (Expr.const 1)) ;;
         Stmt.call 5 fEdgeOfColor [Expr.reg 0, Expr.reg 9, Expr.reg 7]) ;;
      Stmt.call 10 fColSet [Expr.reg 0, Expr.reg 8, Expr.reg 7] ;;
      Stmt.store (Expr.reg 4) (Expr.reg 9) ;;
      Stmt.store (Expr.bin BinOp.add (Expr.reg 4) (Expr.const 1)) (Expr.reg 11) ;;
      Stmt.ret (Expr.reg 9)
    WordRAM.OSE (rdictOracle w dp isPriv) w p
      ["cH", "x0", "a", "b", "outBuf", "r", "prevCol", "curCol", "prevE", "x", "dummy", "len",
        "eNext", "xNext", "tmp"]
      [cH, x0, a, b, outBuf, P[0]'hP_pos + 1, c₁, c₂, 0, 0, 0, 0, 0, 0, 0] ds z
      [outBuf ↦ v0, outBuf + 1 ↦ v1, subColoringDS w cH cfg G χ ds]
      sTail
      (fun o _ ds' =>
        ⨆ (cH_1 : ℕ) (outBuf_1 : ℕ),
          ⌜[cH, x0, a, b, outBuf] = [cH_1, x0, a, b, outBuf_1] ∧
            o.value = G.maxAltPathEnd cfg.μ χ a b x0 ∧ o.value < cfg.n ∧
            DictPreservesNonPhi ds ds'⌝ *
          subColoringDS w cH_1 cfg G (flipPath χ a b P) ds' *
          (outBuf_1 ↦ o.value) * (outBuf_1 + 1 ↦ P.length)) := by
  intro hP_pos sTail
  have hnd : P.Nodup := hP_spec.1.1.nodup
  have hP_len_le : P.length ≤ cfg.m := isPathFrom_length_le hE hP_spec.1.1
  have hm_lt : cfg.m + 1 < 2 ^ w := hW.m_lt
  have hvs0 : vs[0]'(by rw [hwalk.length_eq]; omega) = x0 := by
    cases vs with | nil => simp at hhead | cons v t => simp at hhead; exact hhead
  have he0_lt : P[0]'hP_pos < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step 0 hP_pos).1)
  have hx0_mem : x0 ∈ G.ends P[0] := by
    have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _
  have hc1_bounds : 1 ≤ c₁ ∧ c₁ ≤ cfg.μ := by rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hc2_bounds : 1 ≤ c₂ ∧ c₂ ≤ cfg.μ := by rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  sep_step
  sep_step; sep_step
  sep_step from (cfg, G, χ, ds) with hend0 hx1_lt hx1_ne
  have hx1_eq : x = vs[1]'(by rw [hwalk.length_eq]; omega) := by
    have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; rw [hend0] at hs
    exact Sym2.congr_right.mp hs
  have hx1_getD : x = vs.getD 1 0 := by
    rw [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)]; exact hx1_eq
  sep_step from (cfg, G, χ)
  have hpres1 : DictPreservesNonPhi ds ds_1 := by assumption
  simp only [↓reduceIte, ← altFlipState_one (a := a) (b := b) (by omega : 1 ≤ P.length)]
  sep_step
  have hc2_1 : 1 ≤ c₂ := hc2_bounds.1; have hc2_2 : c₂ ≤ cfg.μ := hc2_bounds.2
  sep_step from (cfg, G, altFlipState χ a b P 1) with hr1_0 hr1_some
  have hq1 := altFlipState_query_at_k hproper hP_spec hab hc12 hwalk hlast hvs_nd halt
    (k := 1) le_rfl (by omega)
  have hr1_eq : r = (if 1 < P.length then P.getD 1 0 + 1 else 0) := by
    by_cases h1 : 1 < P.length
    · simp only [h1, ↓reduceIte, List.getD_eq_getElem P 0 h1]
      have hq := hq1.1 h1
      simp only [Nat.one_mod, one_ne_zero, ↓reduceIte] at hq
      exact (hr1_some P[1]).mpr ⟨hq.1, hx1_eq ▸ hq.2.1, hq.2.2⟩
    · simp only [h1, ↓reduceIte]
      have h1_eq : 1 = P.length := by omega
      have hq := hq1.2 h1_eq
      simp only [Nat.one_mod, one_ne_zero, ↓reduceIte] at hq
      exact hr1_0.mpr (hx1_eq ▸ hq)
  sep_while
    (fun (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × DictState × ℕ × ℕ × ℕ × ℕ) =>
      let k := s.1; let prevE := s.2.1; let xv := s.2.2.1
      let prevCol := s.2.2.2.1; let curCol := s.2.2.2.2.1; let rv := s.2.2.2.2.2.1
      let dsCur := s.2.2.2.2.2.2.1
      let dtmp := s.2.2.2.2.2.2.2.1; let eN := s.2.2.2.2.2.2.2.2.1
      let xN := s.2.2.2.2.2.2.2.2.2.1; let tv := s.2.2.2.2.2.2.2.2.2.2
      ⟨[cH, x0, a, b, outBuf, rv, prevCol, curCol, prevE, xv, dtmp, k, eN, xN, tv],
        dsCur,
        SubFlipLoopInv cfg P vs ds c₁ c₂ k prevE xv prevCol curCol rv dsCur,
        950 * (P.length - k) + 460,
        [subColoringDS w cH cfg G (altFlipState χ a b P k) dsCur, outBuf ↦ v0, outBuf + 1 ↦ v1]⟩)
    (fun s => P.length - s.1)
    from (1, P[0]'hP_pos, x, c₁, c₂, r, ds_1, dummy, 0, 0, 0)
    with ⟨k, prevE, xv, prevCol, curCol, rv, dsCur, dtmp, eN, xN, tv⟩
  · -- Loop body: `0 < rv` implies `k < P.length`
    have hk1 := hinv.k_ge; have hk2 := hinv.k_le
    have hk_lt : k < P.length := by
      by_contra hge; have := hinv.rv_eq; simp only [hge, ↓reduceIte] at this; omega
    have hrv_eq : rv = P[k]'hk_lt + 1 := by
      have := hinv.rv_eq; simp only [hk_lt, ↓reduceIte] at this
      rwa [List.getD_eq_getElem P 0 hk_lt] at this
    have hprevE_eq : prevE = P[k - 1]'(by omega) := by
      have := hinv.prevE_eq; rwa [List.getD_eq_getElem P 0 (by omega)] at this
    have hxv_eq : xv = vs[k]'(by rw [hwalk.length_eq]; omega) := by
      have := hinv.x_eq; rwa [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)] at this
    have hek_lt : P[k]'hk_lt < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step k hk_lt).1)
    have heprev_lt : P[k - 1]'(by omega) < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step (k - 1) (by omega)).1)
    have hxk_mem : xv ∈ G.ends P[k] := by
      rw [hxv_eq]; exact (hwalk.step k hk_lt).2 ▸ Sym2.mem_mk_left _ _
    have hcur1 : 1 ≤ curCol := by rw [hinv.curCol_eq]; split_ifs <;> omega
    have hcur2 : curCol ≤ cfg.μ := by rw [hinv.curCol_eq]; split_ifs <;> omega
    have hprev1 : 1 ≤ prevCol := by rw [hinv.prevCol_eq]; split_ifs <;> omega
    have hprev2 : prevCol ≤ cfg.μ := by rw [hinv.prevCol_eq]; split_ifs <;> omega
    sep_step; rw [hrv_eq]; simp only [Nat.add_sub_cancel]
    sep_step from (cfg, G, altFlipState χ a b P k, dsCur) with hend_k hxN_lt hxN_ne
    have hxN_eq : xNext = vs[k + 1]'(by rw [hwalk.length_eq]; omega) := by
      have hs := (hwalk.step k hk_lt).2; rw [hxv_eq] at hend_k; rw [hend_k] at hs
      exact Sym2.congr_right.mp hs
    have hxN_getD : xNext = vs.getD (k + 1) 0 := by
      rw [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)]; exact hxN_eq
    sep_step from (cfg, G, altFlipState χ a b P k)
    have hpres_u : DictPreservesNonPhi dsCur ds_2 := by assumption
    simp only [↓reduceIte]
    have hstep_eq : Function.update (Function.update (altFlipState χ a b P k) P[k] none)
          prevE (some curCol) = altFlipState χ a b P (k + 1) := by
      rw [hprevE_eq, hinv.curCol_eq]; exact altFlipState_step hnd hc12 halt hk1 hk_lt
    have hnone_prev : Function.update (altFlipState χ a b P k) P[k] none prevE = none := by
      have hne_pk : prevE ≠ P[k] := by
        rw [hprevE_eq]; intro heq
        have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨k - 1, by omega⟩) (a₂ := ⟨k, hk_lt⟩) heq)
        dsimp at this; omega
      rw [Function.update_of_ne hne_pk, hprevE_eq]
      have hc_k : 1 ≤ k ∧ k ≤ P.length := ⟨hk1, hk2⟩
      simp only [altFlipState, hc_k, and_self, ↓reduceDIte, Function.update_self]
    have hproper_k1 : G.IsPartialColoring cfg.μ (altFlipState χ a b P (k + 1)) :=
      altFlipState_proper hproper hP_spec hab (Finset.mem_Icc.mpr ⟨ha1, ha2⟩)
        (Finset.mem_Icc.mpr ⟨hb1, hb2⟩) (by omega) (by omega)
    have hmiss_prev : 1 ≤ curCol →
        Function.update (altFlipState χ a b P k) P[k] none prevE ≠ some curCol →
        ∀ z ∈ G.ends prevE, curCol ∈ G.miss cfg.μ (Function.update (altFlipState χ a b P k) P[k] none) z :=
      fun _ _ => miss_of_update_some_proper (hstep_eq.symm ▸ hproper_k1)
        (hprevE_eq ▸ (hwalk.step (k - 1) (by omega)).1) hnone_prev
    have hprevE_lt : prevE < cfg.m := hprevE_eq ▸ heprev_lt
    sep_step from (cfg, G, Function.update (altFlipState χ a b P k) P[k] none)
    have hpres_c : DictPreservesNonPhi ds_2 ds_3 := by assumption
    simp only [show curCol ≠ 0 by omega, ↓reduceIte, hstep_eq]
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step from (cfg, G, altFlipState χ a b P (k + 1))
    have hr2_0 : r_1 = 0 ↔ prevCol ∈ G.miss cfg.μ (altFlipState χ a b P (k + 1)) xNext := by assumption
    have hr2_some : ∀ e, r_1 = e + 1 ↔ e ∈ G.edges ∧ xNext ∈ G.ends e ∧
        altFlipState χ a b P (k + 1) e = some prevCol := by assumption
    have hcur_next : curCol = if k % 2 = 0 then c₁ else c₂ := hinv.curCol_eq
    have hprev_next : prevCol = if (k + 1) % 2 = 0 then c₁ else c₂ := by
      rw [hinv.prevCol_eq]
      have hmod : (k - 1) % 2 = (k + 1) % 2 := by omega
      rw [hmod]
    have hq_next := altFlipState_query_at_k hproper hP_spec hab hc12 hwalk hlast hvs_nd halt
      (k := k + 1) (by omega) (by omega)
    have hr2_eq : r_1 = (if k + 1 < P.length then P.getD (k + 1) 0 + 1 else 0) := by
      by_cases hk1_lt : k + 1 < P.length
      · simp only [hk1_lt, ↓reduceIte, List.getD_eq_getElem P 0 hk1_lt]
        have hq := hq_next.1 hk1_lt
        exact (hr2_some P[k + 1]).mpr ⟨hq.1, hxN_eq ▸ hq.2.1, hprev_next ▸ hq.2.2⟩
      · simp only [hk1_lt, ↓reduceIte]
        have hk1_eq : k + 1 = P.length := by omega
        have hq := hq_next.2 hk1_eq
        exact hr2_0.mpr (by rw [hxN_eq, hprev_next]; exact hq)
    exact ⟨by omega, by omega,
      by simp [List.getElem?_eq_getElem hk_lt], hxN_getD, hxN_lt,
      by simpa using hcur_next, hprev_next, hr2_eq,
      (hinv.pres.trans hpres_u).trans hpres_c⟩
  · -- After while (`rv = 0` → `k = P.length`): recolor last edge `prevE = P[P.length - 1]`
    have hk_eq : k = P.length := by
      by_contra hne
      have hk_lt : k < P.length := by have := hinv.k_le; omega
      have := hinv.rv_eq; simp only [hk_lt, ↓reduceIte] at this; omega
    have hprevE_eq : prevE = P[P.length - 1]'(Nat.sub_lt hP_pos Nat.one_pos) := by
      have := hinv.prevE_eq; rw [hk_eq, List.getD_eq_getElem P 0 (Nat.sub_lt hP_pos Nat.one_pos)] at this; exact this
    have hxv_eq : xv = G.maxAltPathEnd cfg.μ χ a b x0 := by
      have := hinv.x_eq
      rw [hk_eq, List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)] at this
      exact this.trans (walkVertices_last hwalk hlast)
    have hxv_lt := hinv.x_lt
    have hcur1 : 1 ≤ curCol := by rw [hinv.curCol_eq]; split_ifs <;> omega
    have hcur2 : curCol ≤ cfg.μ := by rw [hinv.curCol_eq]; split_ifs <;> omega
    have hprevE_lt : prevE < cfg.m :=
      hprevE_eq ▸ Finset.mem_range.mp (hE ▸ (hwalk.step (P.length - 1) (by omega)).1)
    have hend_eq : Function.update (altFlipState χ a b P k) prevE (some curCol) =
        flipPath χ a b P := by
      have hcur_P : curCol = if P.length % 2 = 0 then c₁ else c₂ := hk_eq ▸ hinv.curCol_eq
      rw [hprevE_eq, hcur_P, hk_eq]
      exact altFlipState_finish hc12 halt hP_pos
    have hnone_last : altFlipState χ a b P k prevE = none := by
      rw [hk_eq, hprevE_eq]
      have hc : 1 ≤ P.length ∧ P.length ≤ P.length := ⟨hP_pos, le_rfl⟩
      simp only [altFlipState, hc, and_self, ↓reduceDIte, Function.update_self]
    have hflip_proper : G.IsPartialColoring cfg.μ (flipPath χ a b P) :=
      hP_spec.flipPath_isPartialColoring hproper (Finset.mem_Icc.mpr ⟨ha1, ha2⟩)
        (Finset.mem_Icc.mpr ⟨hb1, hb2⟩)
    have hmiss_last : 1 ≤ curCol → altFlipState χ a b P k prevE ≠ some curCol →
        ∀ z ∈ G.ends prevE, curCol ∈ G.miss cfg.μ (altFlipState χ a b P k) z :=
      fun _ _ => miss_of_update_some_proper (hend_eq.symm ▸ hflip_proper)
        (hprevE_eq ▸ (hwalk.step (P.length - 1) (by omega)).1) hnone_last
    have hpres_k := hinv.pres
    sep_step from (cfg, G, altFlipState χ a b P k)
    have hpres_last : DictPreservesNonPhi dsCur ds_2 := by assumption
    simp only [show curCol ≠ 0 by omega, ↓reduceIte, hend_eq]
    subst hk_eq
    sep_run
    exact hpres_k.trans hpres_last
  · exact ⟨le_rfl, hP_pos, by simp [List.getElem?_eq_getElem hP_pos], hx1_getD, hx1_lt,
      by simp, by simp, hr1_eq, hpres1⟩

theorem subAltPathFlip_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fEdgeOfColor fOtherEnd fColSet : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (altPathFlip fEdgeOfColor fOtherEnd fColSet))
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((subColEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((subColOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hSet : OMeets (rdictOracle w dp isPriv) w p fColSet
      ((subColSetSpec w).withCost fun _ _ => 400)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((subAltPathFlipSpec w).withCost fun x _ =>
        let (cfg, G, χ, x0, a, b, _, _) := x
        950 * (G.maxAltPath cfg.μ χ a b x0).length + 650) := by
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
  obtain ⟨vs, hwalk, hhead, hlast, hvs_nd⟩ := hP_spec.1.1
  have hvs0 : vs[0]'(by rw [hwalk.length_eq]; omega) = x0 := by
    cases vs with | nil => simp at hhead | cons v t => simp at hhead; exact hhead
  sep_step from (cfg, G, χ) with hr1_0 hr1_some
  sep_step
  · -- `0 < r`: `P ≠ []` starting with color `a`
    have ha_not : a ∉ G.miss cfg.μ χ x0 := fun hm => by have := hr1_0.mpr hm; omega
    have hP_ne : P ≠ [] := fun hnil => ha_not (hP_spec.2.1 hnil).1
    have hP_pos : 0 < P.length := List.length_pos_iff.mpr hP_ne
    obtain ⟨c₁, c₂, hc12, halt, hc2_miss⟩ := isMaxAltPathFrom_start_colors hP_spec hP_ne
    have hc1_a : c₁ = a ∧ c₂ = b := by
      rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd hc2_miss ha_not
    rw [hc1_a.1, hc1_a.2] at halt
    have hr_eq : r = P[0]'hP_pos + 1 :=
      (hr1_some P[0]).mpr ⟨(hwalk.step 0 hP_pos).1,
        by have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _,
        by simpa using halt 0 hP_pos⟩
    have hr_lt : P[0]'hP_pos + 1 < 2 ^ w := by
      have he0 : P[0]'hP_pos < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step 0 hP_pos).1)
      have := hW.m_lt; omega
    sep_step; sep_step; sep_step
    rw [hr_eq]
    refine subAltPathFlip_nonempty_body isPriv hEdge hOther hSet hproper hW hE
      ha1 ha2 hb1 hb2 hab hP_def hP_spec hwalk hhead hlast hvs_nd hP_ne
      (Or.inl ⟨rfl, rfl⟩) halt ?_ ?_
    · omega
    · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | assumption | omega
  · -- `r = 0`: `a` is missing at `x0`, probe `b`
    have ha_miss : a ∈ G.miss cfg.μ χ x0 := hr1_0.mp (by omega)
    sep_step; sep_step from (cfg, G, χ) with hr2_0 hr2_some
    sep_step; sep_step; sep_step
    by_cases hP_nil : P = []
    · -- `P = []`: `b` is also missing at `x0`, so `r_1 = 0`
      have hr2_eq0 : r_1 = 0 := hr2_0.mpr (hP_spec.2.1 hP_nil).2
      have hy_eq_x0 : x0 = y := by
        rw [hP_nil] at hP_spec; exact hP_spec.1.1.eq_of_nil
      rw [hr2_eq0]
      sep_apply (show subColoringDS w cH cfg G χ ds =
          subColoringDS w cH cfg G (flipPath χ a b P) ds by rw [hP_nil, flipPath_nil])
      sep_run
      rw [hP_nil]; simp; sep_entail
    · -- `P ≠ []`: starts with color `b`
      have hP_pos : 0 < P.length := List.length_pos_iff.mpr hP_nil
      obtain ⟨c₁, c₂, hc12, halt, _⟩ := isMaxAltPathFrom_start_colors hP_spec hP_nil
      have hc1_b : c₁ = b ∧ c₂ = a := by
        rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exfalso
          have hc0 := halt 0 hP_pos; simp at hc0
          have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs
          exact (EdgeGraph.mem_miss.mp ha_miss).2 P[0] (hwalk.step 0 hP_pos).1
            (hs ▸ Sym2.mem_mk_left _ _) hc0
        · exact ⟨rfl, rfl⟩
      rw [hc1_b.1, hc1_b.2] at halt
      have hr2_eq : r_1 = P[0]'hP_pos + 1 :=
        (hr2_some P[0]).mpr ⟨(hwalk.step 0 hP_pos).1,
          by have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _,
          by simpa using halt 0 hP_pos⟩
      have hr2_lt : P[0]'hP_pos + 1 < 2 ^ w := by
        have he0 : P[0]'hP_pos < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step 0 hP_pos).1)
        have := hW.m_lt; omega
      rw [hr2_eq]
      refine subAltPathFlip_nonempty_body isPriv hEdge hOther hSet hproper hW hE
        ha1 ha2 hb1 hb2 hab hP_def hP_spec hwalk hhead hlast hvs_nd hP_nil
        (Or.inr ⟨rfl, rfl⟩) halt ?_ ?_
      · omega
      · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | assumption | omega

/-! ### `subAltPathFlipBuf`: 2-pass flip of a pre-traversed maximal alternating path -/

/-- Specification of `Vizing.DS9.altPathFlipBuf` on `SubColoringDS`: flips any maximal
`{a, b}`-alternating path `P` stored in `buf[0 .. len - 1]` (`len = P.length`) in `O(|P| + 1)`
oracle time, preserving non-`φ'` dictionary keys. -/
def subAltPathFlipBufSpec (w : ℕ) :
    OSpec DictState (SubColCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, χ, bufL, P, a, b) args ds =>
    ⨆ (cH : ℕ) (buf : ℕ),
      ⌜args = [cH, buf, P.length, a, b] ∧
        1 ≤ a ∧ a ≤ cfg.μ ∧ 1 ≤ b ∧ b ≤ cfg.μ ∧ a ≠ b ∧
        G.IsMaxAltPath cfg.μ χ a b P ∧
        P.length ≤ bufL.length ∧ bufL.take P.length = P⌝ *
      subColoringDS w cH cfg G χ ds * Assn.list buf bufL
  post := fun (cfg, G, χ, bufL, P, a, b) args ds v ds' =>
    ⨆ (cH : ℕ) (buf : ℕ),
      ⌜args = [cH, buf, P.length, a, b] ∧ v = 0 ∧ DictPreservesNonPhi ds ds'⌝ *
      subColoringDS w cH cfg G (flipPath χ a b P) ds' * Assn.list buf bufL

private theorem subAltPathFlipBuf_loops {w : ℕ} {dp : RDictProcs}
    {p : Program} {fColSet : ℕ}
    (isPriv : ℕ → Bool)
    (hSet : OMeets (rdictOracle w dp isPriv) w p fColSet
      ((subColSetSpec w).withCost fun _ _ => 400))
    {cfg : SubColCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {cH buf a b c₁ c₂ : ℕ} {bufL P vs : List ℕ} {ds : DictState}
    (hE : G.edges = Finset.range cfg.m)
    (ha1 : 1 ≤ a) (ha2 : a ≤ cfg.μ) (hb1 : 1 ≤ b) (hb2 : b ≤ cfg.μ)
    (hwalk : G.WalkVertices P vs)
    (hflip_proper : G.IsPartialColoring cfg.μ (flipPath χ a b P))
    (hP_pos : 0 < P.length) (hP_nd : P.Nodup) (hlen_buf : P.length ≤ bufL.length)
    (hbuf_eq : ∀ (k : ℕ) (hk : k < P.length), bufL[k]'(by omega) = P[k]'hk)
    (hc12 : (c₁ = a ∧ c₂ = b) ∨ (c₁ = b ∧ c₂ = a))
    (halt : EdgeGraph.AltColors χ c₁ c₂ P)
    {z : ℤ} (hz : (950 * P.length + 100 : ℤ) ≤ z)
    (hregs : ∀ v ∈ [cH, buf, P.length, a, b, P[0]'hP_pos, c₁, c₂, 0, 0, 0, 0, 0, 0, 0], v < 2 ^ w) :
    let sTail : Stmt :=
      forRange 8 (Expr.const 0) (Expr.reg 2)
        (Stmt.assign 9 (Expr.bin BinOp.add (Expr.reg 1) (Expr.reg 8)).load ;;
         Stmt.call 10 fColSet [Expr.reg 0, Expr.reg 9, Expr.const 0]) ;;
      Stmt.assign 11 (Expr.reg 7) ;;
      Stmt.assign 12 (Expr.reg 6) ;;
      forRange 13 (Expr.const 0) (Expr.reg 2)
        (Stmt.assign 9 (Expr.bin BinOp.add (Expr.reg 1) (Expr.reg 13)).load ;;
         Stmt.call 10 fColSet [Expr.reg 0, Expr.reg 9, Expr.reg 11] ;;
         Stmt.assign 14 (Expr.reg 11) ;;
         Stmt.assign 11 (Expr.reg 12) ;;
         Stmt.assign 12 (Expr.reg 14)) ;;
      Stmt.ret (Expr.const 0)
    WordRAM.OSE (rdictOracle w dp isPriv) w p
      ["cH", "buf", "len", "a", "b", "e0", "c0", "c1", "i", "e", "r", "cur", "nxt", "j", "tmp"]
      [cH, buf, P.length, a, b, P[0]'hP_pos, c₁, c₂, 0, 0, 0, 0, 0, 0, 0] ds z
      [Assn.list buf bufL, subColoringDS w cH cfg G χ ds]
      sTail
      (fun o _ ds' =>
        ⨆ (cH_1 : ℕ) (buf_1 : ℕ),
          ⌜[cH, buf, P.length, a, b] = [cH_1, buf_1, P.length, a, b] ∧
            o.value = 0 ∧ DictPreservesNonPhi ds ds'⌝ *
          subColoringDS w cH_1 cfg G (flipPath χ a b P) ds' * Assn.list buf_1 bufL) := by
  intro sTail
  have hc1_b : 1 ≤ c₁ ∧ c₁ ≤ cfg.μ := by rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hc2_b : 1 ≤ c₂ ∧ c₂ ≤ cfg.μ := by rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hbuf0 : χ = bufUncolState χ P 0 := by funext e; simp [bufUncolState]
  sep_apply (show subColoringDS w cH cfg G χ ds = subColoringDS w cH cfg G (bufUncolState χ P 0) ds by
    rw [← hbuf0])
  sep_for
    (fun i (s : DictState × ℕ × ℕ) =>
      ⟨[cH, buf, P.length, a, b, P[0]'hP_pos, c₁, c₂, i, s.2.1, s.2.2, 0, 0, 0, 0],
        s.1,
        i ≤ P.length ∧ DictPreservesNonPhi ds s.1,
        450 * (P.length - i) + 480 * P.length + 50,
        [subColoringDS w cH cfg G (bufUncolState χ P i) s.1, Assn.list buf bufL]⟩)
    with ⟨ds1, etmp, rtmp⟩
  · -- Pass 1 body: uncolor `P[i]`
    have hei_eq : ∀ h, bufL[i]'h = P[i]'hhi := fun _ => hbuf_eq i hhi
    have hei_lt : P[i]'hhi < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step i hhi).1)
    sep_step; simp only [hei_eq]
    sep_step from (cfg, G, bufUncolState χ P i)
    simp only [↓reduceIte, bufUncolState_step hhi]
    exact hinv_1.trans (by assumption)
  · -- Pass 2: recolor `P[0 .. len - 1]`
    have hpres_p1 : DictPreservesNonPhi ds ds1 := hinv_1
    sep_apply (show subColoringDS w cH cfg G (bufUncolState χ P P.length) ds1 =
        subColoringDS w cH cfg G (bufRecolState χ a b P 0) ds1 by
      congr 1; funext e; simp [bufUncolState, bufRecolState])
    sep_step; sep_step
    sep_for
      (fun j (s : DictState × ℕ × ℕ × ℕ × ℕ × ℕ) =>
        ⟨[cH, buf, P.length, a, b, P[0]'hP_pos, c₁, c₂, P.length, s.2.1, s.2.2.1,
          s.2.2.2.1, s.2.2.2.2.1, j, s.2.2.2.2.2],
          s.1,
          j ≤ P.length ∧ DictPreservesNonPhi ds s.1 ∧
            s.2.2.2.1 = (if j % 2 = 0 then c₂ else c₁) ∧
            s.2.2.2.2.1 = (if j % 2 = 0 then c₁ else c₂),
          465 * (P.length - j) + 20,
          [subColoringDS w cH cfg G (bufRecolState χ a b P j) s.1, Assn.list buf bufL]⟩)
      with ⟨ds2, etmp2, rtmp2, curv, nxtv, tmpv⟩
    · -- Pass 2 body: color `P[j]` with `curv`
      have hcur_eq : curv = if j % 2 = 0 then c₂ else c₁ := hinv_2_2
      have hnxt_eq : nxtv = if j % 2 = 0 then c₁ else c₂ := hinv_2_3
      have hcur1 : 1 ≤ curv := by rw [hcur_eq]; split_ifs <;> omega
      have hcur2 : curv ≤ cfg.μ := by rw [hcur_eq]; split_ifs <;> omega
      have hej_eq : ∀ h, bufL[j]'h = P[j]'hhi := fun _ => hbuf_eq j hhi
      have hej_lt : P[j]'hhi < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step j hhi).1)
      have hstep_r : Function.update (bufRecolState χ a b P j) P[j] (some curv) =
          bufRecolState χ a b P (j + 1) := by
        rw [hcur_eq]; exact bufRecolState_step hc12 halt hhi
      have hnone_j : bufRecolState χ a b P j P[j] = none := by
        have hnot_take : P[j] ∉ P.take j := by
          intro hm
          obtain ⟨i, hi_t, hi_eq⟩ := List.getElem_of_mem hm
          have hi_lt : i < j := by simp only [List.length_take] at hi_t; omega
          have heq : P[i]'(by omega) = P[j]'hhi := by simpa [List.getElem_take] using hi_eq
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hP_nd)
            (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, hhi⟩) heq)
          dsimp at this; omega
        simp [bufRecolState, hnot_take, List.getElem_mem hhi]
      have hmiss_j : 1 ≤ curv → bufRecolState χ a b P j P[j] ≠ some curv →
          ∀ z ∈ G.ends P[j], curv ∈ G.miss cfg.μ (bufRecolState χ a b P j) z :=
        fun _ _ => miss_of_update_some_proper (hstep_r.symm ▸ bufRecolState_proper hflip_proper (j + 1))
          (hwalk.step j hhi).1 hnone_j
      sep_step; simp only [hej_eq]
      sep_step from (cfg, G, bufRecolState χ a b P j) with hpres_step
      simp only [show curv ≠ 0 by omega, ↓reduceIte, hstep_r]
      sep_run
      · rw [hnxt_eq]; by_cases hp : j % 2 = 0 <;> simp [hp, show (j + 1) % 2 = 0 ↔ j % 2 ≠ 0 by omega]
      · rw [hcur_eq]; by_cases hp : j % 2 = 0 <;> simp [hp, show (j + 1) % 2 = 0 ↔ j % 2 ≠ 0 by omega]
      · exact hinv_2_1.trans hpres_step
    · -- After Pass 2: `bufRecolState χ a b P P.length = flipPath χ a b P`
      sep_apply (show subColoringDS w cH cfg G (bufRecolState χ a b P P.length) ds2 =
          subColoringDS w cH cfg G (flipPath χ a b P) ds2 by
        congr 1; funext e
        simp only [bufRecolState, List.take_length]
        split_ifs with hm
        · rfl
        · exact (flipPath_of_not_mem χ a b hm).symm)
      sep_run

theorem subAltPathFlipBuf_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fGet fColSet : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (altPathFlipBuf fGet fColSet))
    (isPriv : ℕ → Bool)
    (hGet : OMeets (rdictOracle w dp isPriv) w p fGet
      (((subColGetSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hSet : OMeets (rdictOracle w dp isPriv) w p fColSet
      ((subColSetSpec w).withCost fun _ _ => 400)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((subAltPathFlipBufSpec w).withCost fun x _ => 950 * x.2.2.2.2.1.length + 180) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, G, χ, bufL, P, a, b⟩ with ha1 ha2 hb1 hb2 hab hP hlen_buf htake_buf
  sep_words
  have hproper : G.IsPartialColoring cfg.μ χ := hwords_1
  have hE : G.edges = Finset.range cfg.m := hwords
  obtain ⟨x0, y, hP_from⟩ := hP
  have hnd : P.Nodup := hP_from.1.1.nodup
  obtain ⟨vs, hwalk, _, _, _⟩ := hP_from.1.1
  have hflip_proper : G.IsPartialColoring cfg.μ (flipPath χ a b P) :=
    hP_from.flipPath_isPartialColoring hproper (Finset.mem_Icc.mpr ⟨ha1, ha2⟩)
      (Finset.mem_Icc.mpr ⟨hb1, hb2⟩)
  have hbuf_eq : ∀ (k : ℕ) (hk : k < P.length), bufL[k]'(by omega) = P[k]'hk := by
    intro k hk
    have h1 : (bufL.take P.length)[k]'(by simp; omega) = P[k]'hk := by simp [htake_buf]
    simpa [List.getElem_take] using h1
  sep_step
  · -- `P.length == 0`
    have hnil : P = [] := List.eq_nil_of_length_eq_zero hcond
    sep_apply (show subColoringDS w cH cfg G χ ds =
        subColoringDS w cH cfg G (flipPath χ a b P) ds by rw [hnil, flipPath_nil])
    sep_run
  · -- `0 < P.length`
    have hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hpos : 0 < P.length := by omega
    obtain ⟨c₁, c₂, hc12, halt, _⟩ := isMaxAltPathFrom_start_colors hP_from hne
    have he0_eq : ∀ h, bufL[0]'h = P[0]'hpos := fun _ => hbuf_eq 0 hpos
    have he0_lt : P[0]'hpos < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step 0 hpos).1)
    have hc0_eq : χ P[0] = some c₁ := by simpa using halt 0 hpos
    have hc0_getD : (χ P[0]).getD 0 = c₁ := by simp [hc0_eq]
    have he0_w : P[0]'hpos < 2 ^ w := by have := hwords_2.m_lt; omega
    sep_step; sep_step; simp only [he0_eq]
    sep_step from (cfg, G, χ, ds) with _ _ hc0_val
    rw [hc0_getD] at hc0_val
    rcases hc0_val.symm with rfl
    sep_step
    · -- `c₁ == a`
      have hcb : c₂ = b := by
        rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd hcond_1.symm hab
      sep_step
      refine subAltPathFlipBuf_loops isPriv hSet hE ha1 ha2 hb1 hb2 hwalk hflip_proper
        hpos hnd hlen_buf hbuf_eq (hcb ▸ hc12) (hcb ▸ halt) ?_ ?_
      · omega
      · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | assumption | omega
    · -- `c₁ ≠ a`, so `c₁ = b, c₂ = a`
      have hca : c₂ = a := by
        rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hcond_1
        · rfl
      sep_step
      refine subAltPathFlipBuf_loops isPriv hSet hE ha1 ha2 hb1 hb2 hwalk hflip_proper
        hpos hnd hlen_buf hbuf_eq (hca ▸ hc12) (hca ▸ halt) ?_ ?_
      · omega
      · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | assumption | omega

end VizingDet.Sec8
