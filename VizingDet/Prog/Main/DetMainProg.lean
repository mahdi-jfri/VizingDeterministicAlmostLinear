module

public import VizingDet.Prog.Main.DetEulerTop
public import VizingDet.DS.Dict.Module
public import Vizing.Sec10Prog.MainSetup
public import Vizing.Pipeline.Input
public import Vizing.Pipeline.Output
public import Vizing.Prob.OracleGlue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Top-level deterministic Theorem 1.1 WordRAM procedure (`detVizingMainProg`)

Assembles the deterministic almost-linear time edge-coloring algorithm (Section 4 of
arXiv:2510.12619v2) as procedure `0` of a WordRAM program using one shared deterministic dynamic
dictionary (`VizingDet/DS/Dict/Module.lean`) opened once for the entire run:

1. Read `n := mem[0]` and `m := mem[1]` from `encodeGraph n es` at address `0`.
   If `m = 0`, return `0` immediately in `O(1)` time without opening any dictionary.
2. Compute `dictH := algSpace n m`, `cap := 16 * m + 4 * n + capConst` (with `capConst ≥ 2`),
   and `bWord := (log2Word(2 * m + max n m + 4) + 1 + cProg) / 2 = w / 2`.
3. Call `rdictInit(dictH, cap, bWord)` ONCE to open the single shared deterministic dictionary
   (never calling `rdictClear`).
4. Initialize `sub[0..m-1] := 0..m-1` via `initRangeProg`.
5. Call `detEulerColorProg` (`VizingDet/Prog/Main/DetEulerColorProg.lean`) with `dictH` to compute
   a **full** `(Δ + 1)`-edge coloring of `G` directly in
   `O(m · 2^{(E_exp + 1) · ⌊√⌊log₂ Δ⌋⌋} · ⌊log₂ n⌋ + 1)` oracle steps (no probabilistic wrap-up
   phase is needed).
6. Call `writeOutput` (`Vizing/Pipeline/Output.lean`) to copy the `m` colors to `mem[0..m-1]` and
   return `m`.

Main exports:
* `DetMainCfg` and linear-space layout (`algSpace`, `dictCap`, `dictMemSize`, `totalSpace`,
  `detMainIsPriv`, `wordBound`, `detMainLinearWordC`, `detMainLinearWordC_bounds`).
* `detVizingMainProg`, `detVizingMainProg_noRand`, `detMainAlgConst`,
  `detVizingMainProg_omeets_entry`, `detVizingMainProg_isGuarded`, `detVizingMainMod`,
  `detVizingMainMod_noRand`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.DS9 VizingDet VizingDet.Dict

namespace VizingDet.Prog

/-! ### 1. Linear-space configuration (`DetMainCfg`) -/

/-- Top-level linear-space configuration for `detVizingMainProg`, parameterized by the
Corollary 4.4 configuration `corCfg : Cor44ProgCfg`. -/
structure DetMainCfg where
  corCfg : Cor44ProgCfg

def DetMainCfg.vertArrays (mCfg : DetMainCfg) : ℕ :=
  mCfg.corCfg.vertArrays

/-- Linear slope of the Euler recursion pool arena at `poolP`. -/
def DetMainCfg.poolSlope (mCfg : DetMainCfg) : ℕ :=
  3 * detEulerPoolB mCfg.corCfg

/-- Constant offset of the Euler recursion pool arena at `poolP`. -/
def DetMainCfg.poolConst (mCfg : DetMainCfg) : ℕ :=
  detEulerPoolC0 mCfg.corCfg

/-- Size of the zeroed Euler recursion pool arena at `poolP`. -/
def DetMainCfg.poolCap (mCfg : DetMainCfg) (m : ℕ) : ℕ :=
  mCfg.poolSlope * m + mCfg.poolConst

/-- Dictionary capacity constant (at least `2 = detDictKMin`). -/
def DetMainCfg.dictCapConst (mCfg : DetMainCfg) : ℕ :=
  max mCfg.corCfg.dictCapConst 2

/-- Dictionary capacity opened by `detVizingMainProg` when `m ≥ 1`:
`16 * m + 4 * n + dictCapConst`, simultaneously satisfying `2 ≤ cap`, `4 * n ≤ cap`, and
`16 * m + corCfg.dictCapConst ≤ cap`. -/
def DetMainCfg.dictCap (mCfg : DetMainCfg) (n m : ℕ) : ℕ :=
  16 * m + 4 * n + mCfg.dictCapConst

/-- Private memory footprint (in words) of the single shared deterministic dictionary. -/
def DetMainCfg.dictMemSize (mCfg : DetMainCfg) (n m : ℕ) : ℕ :=
  detDictMemSize (mCfg.dictCap n m)

/-- Non-private workspace size of `detVizingMainProg` on an `n`-vertex, `m`-edge graph:
`2*m + 2` (input) `+ m` (`sub`) `+ m` (`col`) `+ (n + 1)` (`head`) `+ n` (`deg`)
`+ vertArrays * n` (`vScr`) `+ poolCap m` (`pool`) `= O(n + m)`. -/
def DetMainCfg.algSpace (mCfg : DetMainCfg) (n m : ℕ) : ℕ :=
  4 * m + 2 * n + 3 + mCfg.vertArrays * n + mCfg.poolCap m

/-- Total address space (algorithm workspace + dictionary private region) on an `(n, m)` graph. -/
def DetMainCfg.totalSpace (mCfg : DetMainCfg) (n m : ℕ) : ℕ :=
  mCfg.algSpace n m + mCfg.dictMemSize n m

/-- Private memory indicator for the single shared deterministic dictionary of `detVizingMainProg`:
empty (`fun _ => false`) when `m = 0`, and `[algSpace n m, totalSpace n m)` when `m ≥ 1`. -/
def DetMainCfg.detMainIsPriv (mCfg : DetMainCfg) (n m : ℕ) : ℕ → Bool :=
  if m = 0 then fun _ => false
  else fun a => decide (mCfg.algSpace n m ≤ a ∧ a < mCfg.totalSpace n m)

theorem DetMainCfg.detMainIsPriv_alg (mCfg : DetMainCfg) (n m : ℕ) :
    ∀ a < mCfg.algSpace n m, mCfg.detMainIsPriv n m a = false := by
  intro a ha
  unfold DetMainCfg.detMainIsPriv
  split_ifs
  · rfl
  · simp; omega

theorem DetMainCfg.detMainIsPriv_dict (mCfg : DetMainCfg) {n m : ℕ} (hm : 1 ≤ m) :
    ∀ a, mCfg.algSpace n m ≤ a → a < mCfg.totalSpace n m →
      mCfg.detMainIsPriv n m a = true := by
  intro a h1 h2
  unfold DetMainCfg.detMainIsPriv
  have hm0 : m ≠ 0 := by omega
  simp [hm0, h1, h2]

/-- Combined word-size lower bound covering `detVizingMainProg`, `rdictInit`, and
`detEulerColorProg`. -/
def DetMainCfg.wordBound (mCfg : DetMainCfg) (n m : ℕ) : ℕ :=
  max (max (mCfg.totalSpace n m + 2) 4096) (detEulerWordBound mCfg.corCfg n m)

/-- Fixed linear-word-size constant `c` (depending only on `mCfg`) ensuring
`mCfg.wordBound n es.length < 2 ^ linearWordSize c (encodeGraph n es)` for every graph `(n, es)`. -/
def DetMainCfg.detMainLinearWordC (mCfg : DetMainCfg) : ℕ :=
  let K_n := mCfg.vertArrays + 2 + 24 + mCfg.corCfg.wordN + 10
  let K_m := 4 + mCfg.poolSlope + 96 + mCfg.corCfg.wordM + 10
  let K_c := mCfg.poolConst + 6 * mCfg.dictCapConst + 20 + mCfg.corCfg.wordConst + 4200
  let K := max K_n (max K_m K_c)
  Nat.log 2 (K + 1) + 1

/-- Every word size `linearWordSize c (encodeGraph n es)` with `mCfg.detMainLinearWordC ≤ c`
strictly dominates `mCfg.wordBound n es.length`. -/
theorem DetMainCfg.detMainLinearWordC_bounds (mCfg : DetMainCfg) {c : ℕ}
    (hc : mCfg.detMainLinearWordC ≤ c) (n : ℕ) (es : List (Fin n × Fin n)) :
    mCfg.wordBound n es.length < 2 ^ linearWordSize c (encodeGraph n es) := by
  set m := es.length
  set K_n := mCfg.vertArrays + 2 + 24 + mCfg.corCfg.wordN + 10
  set K_m := 4 + mCfg.poolSlope + 96 + mCfg.corCfg.wordM + 10
  set K_c := mCfg.poolConst + 6 * mCfg.dictCapConst + 20 + mCfg.corCfg.wordConst + 4200
  set K := max K_n (max K_m K_c)
  have h2c : K + 1 ≤ 2 ^ c := by
    have hlt : K + 1 < 2 ^ mCfg.detMainLinearWordC :=
      Nat.lt_pow_succ_log_self (by norm_num) (K + 1)
    have hpow : 2 ^ mCfg.detMainLinearWordC ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) hc
    omega
  have hprod : (K + 1) * (n + 2 * m + 5) ≤ 2 ^ linearWordSize c (encodeGraph n es) :=
    le_trans (Nat.mul_le_mul_right _ h2c) (two_pow_linearWordSize_encodeGraph c n es)
  have hKn : K_n ≤ K := le_max_left _ _
  have hKm : K_m ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKc : K_c ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have htot_le : mCfg.totalSpace n m + 2 ≤ K * n + K * m + K := by
    unfold DetMainCfg.totalSpace DetMainCfg.algSpace DetMainCfg.poolCap DetMainCfg.dictMemSize
      DetMainCfg.dictCap
    rw [detDictMemSize_eq]
    have hdiv : (16 * m + 4 * n + mCfg.dictCapConst) / 2 ≤ 16 * m + 4 * n + mCfg.dictCapConst :=
      Nat.div_le_self _ 2
    have h1 : (mCfg.vertArrays + 26) * n ≤ K * n := Nat.mul_le_mul_right n (by omega)
    have h2 : (100 + mCfg.poolSlope) * m ≤ K * m := Nat.mul_le_mul_right m (by omega)
    have h1' : (mCfg.vertArrays + 26) * n = 2 * n + mCfg.vertArrays * n + 24 * n := by ring
    have h2' : (100 + mCfg.poolSlope) * m = 4 * m + mCfg.poolSlope * m + 96 * m := by ring
    have hKc' : mCfg.poolConst + 6 * mCfg.dictCapConst + 20 ≤ K := by
      dsimp only [K_c] at hKc; omega
    have hdict : 4 + 3 * (16 * m + 4 * n + mCfg.dictCapConst) +
        5 * ((16 * m + 4 * n + mCfg.dictCapConst) / 2) ≤
        96 * m + 24 * n + 6 * mCfg.dictCapConst + 4 := by omega
    linarith
  have heul_le : detEulerWordBound mCfg.corCfg n m ≤ K * n + K * m + K := by
    unfold detEulerWordBound Cor44ProgCfg.wordBound
    have h1 : mCfg.corCfg.wordN * n ≤ K * n := Nat.mul_le_mul_right n (by omega)
    have h2 : mCfg.corCfg.wordM * m ≤ K * m := Nat.mul_le_mul_right m (by omega)
    have h3 : 6 * m ≤ K * m := Nat.mul_le_mul_right m (by omega)
    have h4 : mCfg.corCfg.wordConst + 100 ≤ K := by dsimp only [K_c] at hKc; omega
    omega
  have h4096_le : 4096 ≤ K := by dsimp only [K_c] at hKc; omega
  have hwb_le : mCfg.wordBound n m ≤ K * n + K * m + K := by
    unfold DetMainCfg.wordBound
    exact max_le (max_le htot_le (le_trans h4096_le (Nat.le_add_left _ _))) heul_le
  have hexp : (K + 1) * (n + 2 * m + 5) = K * n + 2 * (K * m) + 5 * K + n + 2 * m + 5 := by ring
  have hlt_exp : K * n + K * m + K < (K + 1) * (n + 2 * m + 5) := by rw [hexp]; omega
  exact lt_of_le_of_lt hwb_le (lt_of_lt_of_le hlt_exp hprod)

/-! ### 2. Top-level deterministic procedure `detVizingMainProg` -/

/-- **Main deterministic Theorem 1.1 WordRAM procedure (`detVizingMainProg`)**:
reads `encodeGraph n es` at address `0`, handles `m = 0` in `O(1)` time without touching the
dictionary, opens the single shared deterministic dictionary once via `rdictInitP(dictH, cap, w/2)`
(never closing it), initializes `sub`, calls `eulerP` (`detEulerColorProg`) to obtain a full
`(Δ + 1)`-edge coloring, copies the `m` edge colors to `mem[0..m-1]` via `writeOutP`, and returns
`m`. -/
wram_def detVizingMainProg (vArrays pSlope pConst capConst cProg
    log2P rdictInitP initRangeP eulerP writeOutP : ℕ) (len) {
  n := mem[0]
  m := mem[1]
  if m == 0 {
    return 0
  }
  dictH := 4 * m + 2 * n + 3 + vArrays * n + pSlope * m + pConst
  cap := 16 * m + 4 * n + capConst
  mx := n
  if mx < m {
    mx := m
  }
  lg := log2P(2 * m + mx + 4)
  rInit := rdictInitP(dictH, cap, (lg + 1 + cProg) / 2)
  r0 := initRangeP(2 * m + 2, m)
  kCol := eulerP(2 * m + 1, 2, n, m, 2 * m + 2, m, 3 * m + 2, 4 * m + 2,
    4 * m + n + 3, 4 * m + 2 * n + 3, 4 * m + 2 * n + 3 + vArrays * n, dictH)
  outLen := writeOutP(3 * m + 2, m)
  return outLen
}

theorem detVizingMainProg_noRand (vArrays pSlope pConst capConst cProg
    log2P rdictInitP initRangeP eulerP writeOutP : ℕ) :
    (detVizingMainProg vArrays pSlope pConst capConst cProg
      log2P rdictInitP initRangeP eulerP writeOutP).NoRand := by
  unfold detVizingMainProg; simp [Stmt.NoRand]

/-- Combined oracle step-budget constant for `detVizingMainProg`. -/
def detMainAlgConst (mCfg : DetMainCfg) : ℕ :=
  detEulerTopConst mCfg.corCfg + 500

/-- Split `Assn.free (2 * m + 2) (algSpace - (2 * m + 2))` into the six contiguous zeroed
workspace arrays of `detVizingMainProg`. -/
private theorem detMain_workspace_split (mCfg : DetMainCfg) (n m : ℕ) :
    Assn.free (2 * m + 2) (mCfg.algSpace n m - (2 * m + 2)) =
      Assn.list (2 * m + 2) (List.replicate m 0) *
      Assn.list (3 * m + 2) (List.replicate m 0) *
      Assn.list (4 * m + 2) (List.replicate (n + 1) 0) *
      Assn.list (4 * m + n + 3) (List.replicate n 0) *
      Assn.list (4 * m + 2 * n + 3) (List.replicate (mCfg.vertArrays * n) 0) *
      Assn.list (4 * m + 2 * n + 3 + mCfg.vertArrays * n) (List.replicate (mCfg.poolCap m) 0) := by
  have hsum : mCfg.algSpace n m - (2 * m + 2) =
      m + (m + ((n + 1) + (n + (mCfg.vertArrays * n + mCfg.poolCap m)))) := by
    unfold DetMainCfg.algSpace; omega
  rw [Assn.free, hsum]
  simp only [List.replicate_add, Assn.list_append, List.length_append, List.length_replicate]
  have ha1 : 2 * m + 2 + m = 3 * m + 2 := by omega
  have ha2 : 3 * m + 2 + m = 4 * m + 2 := by omega
  have ha3 : 4 * m + 2 + (n + 1) = 4 * m + n + 3 := by omega
  have ha4 : 4 * m + n + 3 + n = 4 * m + 2 * n + 3 := by omega
  rw [ha1, ha2, ha3, ha4]
  ac_rfl

private theorem list_replicate_split_le_det (base : ℕ) {a b : ℕ} (h : a ≤ b) :
    Assn.list base (List.replicate b 0) =
      Assn.list base (List.replicate a 0) * Assn.list (base + a) (List.replicate (b - a) 0) := by
  have hsum : b = a + (b - a) := by omega
  conv_lhs => rw [hsum]
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

/-- Tail `OSE` for the five straight-line calls of `detVizingMainProg` after `mx = max n m` is
computed (for `m ≥ 1`). -/
private theorem detVizingMain_tail_ose {mCfg : DetMainCfg}
    {dp : RDictProcs} {isPriv : ℕ → Bool} {w : ℕ} {p : Program}
    {cProg log2P initRangeP eulerP writeOutP : ℕ}
    (x : SimpleGraphInput) (ds₀ : DictState) (cRem : ℤ)
    (hlog2 : MeetsPriv w p log2P ((log2WordSpec w).withCost fun y _ => log2WordCost y))
    (hlog2_no : p.NoOracle (rdictOracle w dp isPriv) log2P)
    (hinit : MeetsPriv w p initRangeP ((initRangeSpec w).withCost fun buf _ => initRangeCost buf.length))
    (hinit_no : p.NoOracle (rdictOracle w dp isPriv) initRangeP)
    (hwo : MeetsPriv w p writeOutP ((writeOutputSpec w).withCost fun y _ => 17 * y.1.length + 12))
    (hwo_no : p.NoOracle (rdictOracle w dp isPriv) writeOutP)
    (heuler : OMeets (rdictOracle w dp isPriv) w p eulerP
      ((detEulerTopOSpec mCfg.corCfg (mCfg.dictCap x.n x.es.length) dp.colorBound dp.keyBound w).withCost
        fun y _ => detEulerTopCost mCfg.corCfg y))
    (hm1 : 1 ≤ x.es.length)
    (hclosed : ds₀ (3, 0) = none)
    (hw_eq : w = linearWordSize cProg x.enc)
    (hwb : mCfg.wordBound x.n x.es.length < 2 ^ w)
    (hdpKMin : dp.kMin = 2)
    (hdpMem : dp.memSize (mCfg.dictCap x.n x.es.length) = mCfg.dictMemSize x.n x.es.length)
    (hColB : ColorBoundGe dp.colorBound (x.G.maxDegree + 1))
    (hKeyB : KeyBoundGe dp.keyBound (4 * x.n))
    (hKeyFits : dp.KeyBoundFits (mCfg.dictCap x.n x.es.length))
    (hpriv_dict : ∀ a, mCfg.algSpace x.n x.es.length ≤ a →
      a < mCfg.totalSpace x.n x.es.length → isPriv a = true)
    (hcRem : ((log2WordCost (2 * x.es.length + max x.n x.es.length + 4) +
        initRangeCost x.es.length +
        detEulerTopCost mCfg.corCfg ⟨x.n, x.es, EdgeGraph.isLoopless_of_isEdgeList x.hes⟩ +
        (17 * x.es.length + 12) + 120 : ℕ) : ℤ) ≤ cRem) :
    let m := x.es.length
    let dictH := mCfg.algSpace x.n m
    let cap := mCfg.dictCap x.n m
    let mx := max x.n m
    OSE (rdictOracle w dp isPriv) w p [] [x.enc.length, x.n, m, dictH, cap, mx] ds₀ cRem
      [0 ↦ x.n, 1 ↦ m,
       Assn.list 2 (edgeCells (toNatEdges x.es)),
       Assn.list (2 * m + 2) (List.replicate m 0),
       Assn.list (3 * m + 2) (List.replicate m 0),
       Assn.list (4 * m + 2) (List.replicate (x.n + 1) 0),
       Assn.list (4 * m + x.n + 3) (List.replicate x.n 0),
       Assn.list (4 * m + 2 * x.n + 3) (List.replicate (mCfg.vertArrays * x.n) 0),
       Assn.list (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n) (List.replicate (mCfg.poolCap m) 0)]
      (Stmt.seq (.call 6 log2P [.bin .add (.bin .add (.bin .mul (.const 2) (.reg 2)) (.reg 5)) (.const 4)])
        (Stmt.seq (.call 7 dp.fInit [.reg 3, .reg 4,
            .bin .div (.bin .add (.bin .add (.reg 6) (.const 1)) (.const cProg)) (.const 2)])
          (Stmt.seq (.call 8 initRangeP [.bin .add (.bin .mul (.const 2) (.reg 2)) (.const 2), .reg 2])
            (Stmt.seq (.call 9 eulerP
                [.bin .add (.bin .mul (.const 2) (.reg 2)) (.const 1),
                 .const 2, .reg 1, .reg 2,
                 .bin .add (.bin .mul (.const 2) (.reg 2)) (.const 2),
                 .reg 2,
                 .bin .add (.bin .mul (.const 3) (.reg 2)) (.const 2),
                 .bin .add (.bin .mul (.const 4) (.reg 2)) (.const 2),
                 .bin .add (.bin .add (.bin .mul (.const 4) (.reg 2)) (.reg 1)) (.const 3),
                 .bin .add (.bin .add (.bin .mul (.const 4) (.reg 2)) (.bin .mul (.const 2) (.reg 1))) (.const 3),
                 .bin .add
                   (.bin .add (.bin .add (.bin .mul (.const 4) (.reg 2)) (.bin .mul (.const 2) (.reg 1))) (.const 3))
                   (.bin .mul (.const mCfg.vertArrays) (.reg 1)),
                 .reg 3])
              (Stmt.seq (.call 10 writeOutP [.bin .add (.bin .mul (.const 3) (.reg 2)) (.const 2), .reg 2])
                (.ret (.reg 10)))))))
      (fun o _ _ => ⨆ out : List ℕ,
        ⌜o.value = out.length ∧ x.IsValidColoring out⌝ * Assn.list 0 out) := by
  intro m dictH cap mx
  set O := rdictOracle w dp isPriv
  have hlog2O := hlog2.toOracle hlog2_no
  have hinitO := hinit.toOracle hinit_no
  have hwoO := hwo.toOracle hwo_no
  have hrinitO := rdictInit_omeets (w := w) (dp := dp) (p := p) isPriv
  have hloop := EdgeGraph.isLoopless_of_isEdgeList x.hes
  let xTop : EulerTopInput := ⟨x.n, x.es, hloop⟩
  set G := EdgeGraph.ofEdgeList x.es hloop
  set Δ := G.maxDeg
  have hΔ_eq : Δ = x.G.maxDegree := EdgeGraph.maxDeg_ofSimpleGraph x.hes
  have hsimp : G.IsSimple := EdgeGraph.isSimple_ofSimpleGraph x.hes
  have hΔm : Δ ≤ m := simple_maxDeg_le_card
  have hn2 : 2 ≤ x.n := two_le_n_of_edges_pos x hm1
  have htot_lt : mCfg.totalSpace x.n m + 2 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hwb
  have h4096 : 4096 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hwb
  have heulWb : detEulerWordBound mCfg.corCfg x.n m < 2 ^ w :=
    lt_of_le_of_lt (le_max_right _ _) hwb
  have halg_lt : dictH + 2 < 2 ^ w := by
    dsimp only [dictH]; unfold DetMainCfg.totalSpace at htot_lt; omega
  have hcap_ge2 : 2 ≤ cap := by
    dsimp only [cap, DetMainCfg.dictCap, DetMainCfg.dictCapConst]; omega
  have hcap_ge16 : 16 * m + mCfg.corCfg.dictCapConst ≤ cap := by
    dsimp only [cap, DetMainCfg.dictCap, DetMainCfg.dictCapConst]; omega
  have hmem_lt : dp.memSize cap < 2 ^ w := by
    dsimp only [cap, m] at htot_lt ⊢
    rw [hdpMem]; unfold DetMainCfg.totalSpace at htot_lt; omega
  have hcap_lt : cap < 2 ^ w := by
    have hdm : mCfg.dictMemSize x.n m < 2 ^ w := by unfold DetMainCfg.totalSpace at htot_lt; omega
    unfold DetMainCfg.dictMemSize at hdm
    rw [detDictMemSize_eq] at hdm; omega
  have hbound : dictH + dp.memSize cap ≤ 2 ^ w := by
    dsimp only [dictH, cap, m] at htot_lt ⊢
    rw [hdpMem]; unfold DetMainCfg.totalSpace at htot_lt; omega
  have hInitOk : RDictInitOk w dp isPriv dictH cap (w / 2) :=
    rdictInitOk_halfWord hcap_ge2 (by omega) h4096 (by omega) hcap_lt hmem_lt hbound
      (by rw [hdpMem]; exact hpriv_dict)
  have hw_formula : Nat.log 2 (2 * m + mx + 4) + 1 + cProg = w := by
    rw [hw_eq, SimpleGraphInput.enc, linearWordSize_encodeGraph_eq]
  have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
  have hN_lt : 2 * m + mx + 4 < 2 ^ w := by
    dsimp only [dictH] at halg_lt; unfold DetMainCfg.algSpace at halg_lt; dsimp only [mx]; omega
  have hL_le : eulerPoolSize (detEulerPoolB mCfg.corCfg) (detEulerPoolC0 mCfg.corCfg) m
      (eulerExactDepth Δ) ≤ mCfg.poolCap m :=
    eulerPoolSize_linear_le (le_trans (eulerExactDepth_le_self_main Δ) hΔm)
  have hpool_split := list_replicate_split_le_det (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n) hL_le
  have hColB' : ColorBoundGe dp.colorBound (Δ + 1) := hΔ_eq ▸ hColB
  have hvA_le : mCfg.vertArrays ≤ mCfg.vertArrays * x.n := Nat.le_mul_of_pos_right _ (by omega)
  have h3m2_lt : 3 * m + 2 < 2 ^ w := by
    dsimp only [dictH] at halg_lt; unfold DetMainCfg.algSpace at halg_lt; omega
  have h4m2n_lt : 4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n < 2 ^ w := by
    dsimp only [dictH] at halg_lt; unfold DetMainCfg.algSpace at halg_lt; omega
  -- Call 1: `log2Word(2 * m + mx + 4)`
  sep_step from (2 * m + mx + 4)
  -- Call 2: `rdictInit(dictH, cap, w / 2)`
  sep_step from (dictH, cap, w / 2)
  have hclean1 : detDictCleanInv dictH cap dp.colorBound dp.keyBound
      (dictSeedKeys dp.keyBound (dictSeed dp.colorBound (dictOpenState dictH cap (w / 2)))) :=
    detDictCleanInv.of_seed dictH cap (w / 2) dp.colorBound dp.keyBound
  -- Call 3: `initRange(2 * m + 2, m)`
  sep_step from (List.replicate m 0)
  -- Split pool for `detEulerColorProg`
  sep_apply hpool_split
  -- Call 4: `detEulerColorProg(...)`
  sep_step from xTop with hclean2 hcol'_len hfull
  -- Reassemble `encodeGraph` prefix for `writeOutput`
  have henc_re : (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) =
      Assn.list 0 (x.enc.take m) * Assn.list m (x.enc.drop m) := by
    have h1 : Assn.list 0 x.enc = (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) := by
      simp only [SimpleGraphInput.enc, encodeGraph_eq, Assn.list, mul_assoc, m, Nat.zero_add]
    rw [← h1]
    exact list_encodeGraph_split_output x.n x.es
  have htake_len : (x.enc.take m).length = m := by
    rw [List.length_take, SimpleGraphInput.enc, length_encodeGraph]; omega
  sep_apply henc_re
  -- Call 5: `writeOutput(3 * m + 2, m)`
  sep_step from (col', x.enc.take m)
  sep_run
  · simp only [List.length_replicate, hcol'_len]
    dsimp only [xTop, m, mx] at hcRem ⊢
    omega
  · exact isValidColoring_of_fullColoring hcol'_len hfull
  · exact hcol'_len.symm
  · rw [htake_len, hcol'_len]
  · simp [xTop, m]

/-- Non-empty (`m ≥ 1`) `OSE` for `detVizingMainProg`: computes `dictH`, `cap`, `mx = max n m`,
and dispatches into `detVizingMain_tail_ose`. -/
private theorem detVizingMain_pos_ose {mCfg : DetMainCfg}
    {dp : RDictProcs} {isPriv : ℕ → Bool} {w : ℕ} {p : Program}
    {cProg log2P initRangeP eulerP writeOutP : ℕ}
    (x : SimpleGraphInput) (ds₀ : DictState) (T_tot : ℕ)
    (hlog2 : MeetsPriv w p log2P ((log2WordSpec w).withCost fun y _ => log2WordCost y))
    (hlog2_no : p.NoOracle (rdictOracle w dp isPriv) log2P)
    (hinit : MeetsPriv w p initRangeP ((initRangeSpec w).withCost fun buf _ => initRangeCost buf.length))
    (hinit_no : p.NoOracle (rdictOracle w dp isPriv) initRangeP)
    (hwo : MeetsPriv w p writeOutP ((writeOutputSpec w).withCost fun y _ => 17 * y.1.length + 12))
    (hwo_no : p.NoOracle (rdictOracle w dp isPriv) writeOutP)
    (heuler : OMeets (rdictOracle w dp isPriv) w p eulerP
      ((detEulerTopOSpec mCfg.corCfg (mCfg.dictCap x.n x.es.length) dp.colorBound dp.keyBound w).withCost
        fun y _ => detEulerTopCost mCfg.corCfg y))
    (hm1 : 1 ≤ x.es.length)
    (hclosed : ds₀ (3, 0) = none)
    (hw_eq : w = linearWordSize cProg x.enc)
    (hwb : mCfg.wordBound x.n x.es.length < 2 ^ w)
    (hdpKMin : dp.kMin = 2)
    (hdpMem : dp.memSize (mCfg.dictCap x.n x.es.length) = mCfg.dictMemSize x.n x.es.length)
    (hColB : ColorBoundGe dp.colorBound (x.G.maxDegree + 1))
    (hKeyB : KeyBoundGe dp.keyBound (4 * x.n))
    (hKeyFits : dp.KeyBoundFits (mCfg.dictCap x.n x.es.length))
    (hpriv_dict : ∀ a, mCfg.algSpace x.n x.es.length ≤ a →
      a < mCfg.totalSpace x.n x.es.length → isPriv a = true)
    (hT_suff : log2WordCost (2 * x.es.length + max x.n x.es.length + 4) +
        initRangeCost x.es.length +
        detEulerTopCost mCfg.corCfg ⟨x.n, x.es, EdgeGraph.isLoopless_of_isEdgeList x.hes⟩ +
        (17 * x.es.length + 12) + 200 ≤ T_tot) :
    let m := x.es.length
    OSE (rdictOracle w dp isPriv) w p [] [x.enc.length] ds₀ (T_tot : ℤ)
      [0 ↦ x.n, 1 ↦ m,
       Assn.list 2 (edgeCells (toNatEdges x.es)),
       Assn.list (2 * m + 2) (List.replicate m 0),
       Assn.list (3 * m + 2) (List.replicate m 0),
       Assn.list (4 * m + 2) (List.replicate (x.n + 1) 0),
       Assn.list (4 * m + x.n + 3) (List.replicate x.n 0),
       Assn.list (4 * m + 2 * x.n + 3) (List.replicate (mCfg.vertArrays * x.n) 0),
       Assn.list (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n) (List.replicate (mCfg.poolCap m) 0)]
      (detVizingMainProg mCfg.vertArrays mCfg.poolSlope mCfg.poolConst mCfg.dictCapConst cProg
        log2P dp.fInit initRangeP eulerP writeOutP)
      (fun o _ _ => ⨆ out : List ℕ,
        ⌜o.value = out.length ∧ x.IsValidColoring out⌝ * Assn.list 0 out) := by
  intro m
  have hn2 : 2 ≤ x.n := two_le_n_of_edges_pos x hm1
  have htot_lt : mCfg.totalSpace x.n m + 2 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hwb
  have h4096 : 4096 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hwb
  have halg_lt : mCfg.algSpace x.n m + 2 < 2 ^ w := by
    unfold DetMainCfg.totalSpace at htot_lt; omega
  set dictH := mCfg.algSpace x.n m
  set cap := mCfg.dictCap x.n m
  set mx := max x.n m
  have hdictH_eq : 4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n + mCfg.poolSlope * m +
      mCfg.poolConst = dictH := by
    dsimp only [dictH]; unfold DetMainCfg.algSpace DetMainCfg.poolCap; omega
  have hcap_lt : 16 * m + 4 * x.n + mCfg.dictCapConst < 2 ^ w := by
    have hdm : mCfg.dictMemSize x.n m < 2 ^ w := by unfold DetMainCfg.totalSpace at htot_lt; omega
    unfold DetMainCfg.dictMemSize DetMainCfg.dictCap at hdm
    rw [detDictMemSize_eq] at hdm; omega
  have h4m_lt : 4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n + mCfg.poolSlope * m +
      mCfg.poolConst < 2 ^ w := by rw [hdictH_eq]; omega
  have hpSlope_lt : mCfg.poolSlope < 2 ^ w := by
    have := Nat.le_mul_of_pos_right mCfg.poolSlope (by omega : 1 ≤ m); omega
  have hvA_lt : mCfg.vertArrays < 2 ^ w := by
    have := Nat.le_mul_of_pos_right mCfg.vertArrays (by omega : 1 ≤ x.n); omega
  unfold detVizingMainProg
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  · sep_step
    have hregs_eq : [x.enc.length, x.n, m, x_1, x_2, m] = [x.enc.length, x.n, m, dictH, cap, mx] := by
      have hx1 : x_1 = dictH := hx_1.trans hdictH_eq
      have hx2 : x_2 = cap := hx_2
      have hmx : m = mx := by dsimp only [mx]; omega
      rw [hx1, hx2, hmx]
    rw [hregs_eq]
    exact detVizingMain_tail_ose x ds₀ _ hlog2 hlog2_no hinit hinit_no hwo hwo_no heuler
      hm1 hclosed hw_eq hwb hdpKMin hdpMem hColB hKeyB hKeyFits hpriv_dict
      (by dsimp only [mx, m] at hT_suff ⊢; omega)
  · sep_step
    have hregs_eq : [x.enc.length, x.n, m, x_1, x_2, x.n] = [x.enc.length, x.n, m, dictH, cap, mx] := by
      have hx1 : x_1 = dictH := hx_1.trans hdictH_eq
      have hx2 : x_2 = cap := hx_2
      have hmx : x.n = mx := by dsimp only [mx]; omega
      rw [hx1, hx2, hmx]
    rw [hregs_eq]
    exact detVizingMain_tail_ose x ds₀ _ hlog2 hlog2_no hinit hinit_no hwo hwo_no heuler
      hm1 hclosed hw_eq hwb hdpKMin hdpMem hColB hKeyB hKeyFits hpriv_dict
      (by dsimp only [mx, m] at hT_suff ⊢; omega)

/-- **Main deterministic Theorem 1.1 oracle entry specification (`OMeets` on procedure `0`)**:
under `rdictOracle w dp isPriv`, procedure `0` (`detVizingMainProg`) opens the single shared
deterministic dictionary once (skipped when `m = 0`, never closed) and produces a valid
`(Δ + 1)`-edge coloring within
`detMainAlgConst mCfg * (m * 2 ^ ((corCfg.E_exp + 1) * Nat.sqrt (Nat.log 2 Δ)) * Nat.log 2 n + 1)`
oracle steps. -/
theorem detVizingMainProg_omeets_entry {mCfg : DetMainCfg}
    {dp : RDictProcs} {isPriv : ℕ → Bool} {w : ℕ} {p : Program}
    {cProg log2P initRangeP eulerP writeOutP : ℕ}
    (hO0 : (rdictOracle w dp isPriv).call 0 = none)
    (hp0 : p.procs[0]? = some (detVizingMainProg mCfg.vertArrays mCfg.poolSlope mCfg.poolConst
      mCfg.dictCapConst cProg log2P dp.fInit initRangeP eulerP writeOutP))
    (hlog2 : MeetsPriv w p log2P ((log2WordSpec w).withCost fun y _ => log2WordCost y))
    (hlog2_no : p.NoOracle (rdictOracle w dp isPriv) log2P)
    (hinit : MeetsPriv w p initRangeP ((initRangeSpec w).withCost fun buf _ => initRangeCost buf.length))
    (hinit_no : p.NoOracle (rdictOracle w dp isPriv) initRangeP)
    (hwo : MeetsPriv w p writeOutP ((writeOutputSpec w).withCost fun y _ => 17 * y.1.length + 12))
    (hwo_no : p.NoOracle (rdictOracle w dp isPriv) writeOutP)
    (heuler : ∀ K, OMeets (rdictOracle w dp isPriv) w p eulerP
      ((detEulerTopOSpec mCfg.corCfg K dp.colorBound dp.keyBound w).withCost fun y _ =>
        detEulerTopCost mCfg.corCfg y)) :
    OMeets (rdictOracle w dp isPriv) w p 0
      (entryOSpecFor (rdictOracle w dp isPriv) w SimpleGraphInput.enc
        (fun x ds =>
          ds (3, 0) = none ∧
          w = linearWordSize cProg x.enc ∧
          mCfg.wordBound x.n x.es.length < 2 ^ w ∧
          (∀ a < mCfg.algSpace x.n x.es.length, isPriv a = false) ∧
          (1 ≤ x.es.length →
            dp.kMin = 2 ∧
            dp.memSize (mCfg.dictCap x.n x.es.length) = mCfg.dictMemSize x.n x.es.length ∧
            ColorBoundGe dp.colorBound (x.G.maxDegree + 1) ∧
            KeyBoundGe dp.keyBound (4 * x.n) ∧
            dp.KeyBoundFits (mCfg.dictCap x.n x.es.length) ∧
            ∀ a, mCfg.algSpace x.n x.es.length ≤ a →
              a < mCfg.totalSpace x.n x.es.length → isPriv a = true))
        (fun x => detMainAlgConst mCfg *
          (x.es.length * 2 ^ ((mCfg.corCfg.E_exp + 1) * Nat.sqrt (Nat.log 2 x.G.maxDegree)) *
            Nat.log 2 x.n + 1))
        (fun x _ out _ => x.IsValidColoring out)) := by
  set O := rdictOracle w dp isPriv
  simp only [OMeets, hO0]
  refine ⟨_, hp0, fun x args ds₀ => ?_⟩
  set m := x.es.length
  set T_tot := detMainAlgConst mCfg *
    (m * 2 ^ ((mCfg.corCfg.E_exp + 1) * Nat.sqrt (Nat.log 2 x.G.maxDegree)) * Nat.log 2 x.n + 1)
  refine (OTri.pure_pre
    (φ := args = [x.enc.length] ∧ ds₀ (3, 0) = none ∧ w = linearWordSize cProg x.enc ∧
      mCfg.wordBound x.n m < 2 ^ w ∧
      (∀ a < mCfg.algSpace x.n m, isPriv a = false) ∧
      (1 ≤ m → dp.kMin = 2 ∧
        dp.memSize (mCfg.dictCap x.n m) = mCfg.dictMemSize x.n m ∧
        ColorBoundGe dp.colorBound (x.G.maxDegree + 1) ∧
        KeyBoundGe dp.keyBound (4 * x.n) ∧
        dp.KeyBoundFits (mCfg.dictCap x.n m) ∧
        ∀ a, mCfg.algSpace x.n m ≤ a → a < mCfg.totalSpace x.n m → isPriv a = true))
    (P := fun ρ ds => ⌜ρ = argRegs [x.enc.length] ∧ ds = ds₀⌝ * $ (T_tot : ℤ) *
      (Assn.list 0 x.enc *
        Assn.cells {a | x.enc.length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false} (fun _ => 0)))
    fun ⟨_, hclosed, hw_eq, hwb, hpriv_alg, hdict_cond⟩ => ?_).mono_pre fun ρ ds => by
      dsimp only [entryOSpecFor, T_tot, m]
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨hρ, hds⟩ => Assn.pure_mul_le.mpr fun ⟨ha, hvalid⟩ => ?_
      refine Assn.le_pure_mul ⟨ha, hvalid⟩ (Assn.le_pure_mul ⟨by rw [hρ, ha], hds⟩ ?_)
      exact le_rfl
  by_cases hm0 : m = 0
  · -- Empty graph (`m = 0`): early return `0` in `≤ 30` steps without opening dictionary
    have h1w : 1 < 2 ^ w := by
      have : 4096 < 2 ^ w := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hwb
      omega
    have hT30 : 30 ≤ T_tot := by
      have h1 : 500 ≤ detMainAlgConst mCfg := by unfold detMainAlgConst; omega
      have h2 : 1 ≤ m * 2 ^ ((mCfg.corCfg.E_exp + 1) * Nat.sqrt (Nat.log 2 x.G.maxDegree)) *
          Nat.log 2 x.n + 1 := by omega
      exact le_trans (by omega) (Nat.mul_le_mul h1 h2)
    have hlist_enc : Assn.list 0 x.enc = (0 ↦ x.n) * (1 ↦ 0) := by
      have hes_nil : x.es = [] := List.eq_nil_of_length_eq_zero hm0
      simp [SimpleGraphInput.enc, encodeGraph, hes_nil, Assn.list]
    have hcells_nd : Assn.NoDebt
        (Assn.cells {a | x.enc.length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false} (fun _ => 0)) :=
      fun _ _ h => le_of_eq h.2.symm
    have hdrop : OSE O w p [] [x.enc.length] ds₀ 30 [0 ↦ x.n, 1 ↦ 0]
        (detVizingMainProg mCfg.vertArrays mCfg.poolSlope mCfg.poolConst mCfg.dictCapConst cProg
          log2P dp.fInit initRangeP eulerP writeOutP)
        (fun o _ _ => ⨆ out : List ℕ,
          ⌜o.value = out.length ∧ x.IsValidColoring out⌝ * Assn.list 0 out) := by
      unfold detVizingMainProg
      sep_step
      sep_step
      sep_step
      · sep_step
        refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of [] le_rfl) le_rfl)
        simp only [Assn.list, mul_one, List.length_nil]
        have hnd : ($ (15 : ℤ) * [0 ↦ x.n, 1 ↦ 0].prod : Assn) ≤ Assn.gc := by
          simp only [List.prod_cons, List.prod_nil, mul_one]
          exact noDebt_mul_main (Assn.noDebt_credits (by norm_num))
            (noDebt_mul_main (Assn.noDebt_pointsTo _ _) (Assn.noDebt_pointsTo _ _))
        have h1 : ($ (15 : ℤ) * [0 ↦ x.n, 1 ↦ 0].prod : Assn) ≤ 1 * Assn.gc := by
          simpa only [one_mul] using hnd
        have hp : True ∧ x.IsValidColoring [] := ⟨trivial, isValidColoring_nil hm0⟩
        have hpure1 : (1 : Assn) ≤ ⌜True ∧ x.IsValidColoring []⌝ := by
          simpa only [mul_one] using Assn.le_pure_mul hp (le_rfl : (1 : Assn) ≤ 1)
        exact le_trans h1 (Assn.mul_le_mul_of_le hpure1 le_rfl)
    have hdrop' : OTri O w p
        (fun ρ ds => ⌜ρ = argRegs [x.enc.length] ∧ ds = ds₀⌝ * $ (30 : ℤ) * ((0 ↦ x.n) * (1 ↦ 0)))
        (detVizingMainProg mCfg.vertArrays mCfg.poolSlope mCfg.poolConst mCfg.dictCapConst cProg
          log2P dp.fInit initRangeP eulerP writeOutP)
        (fun o _ _ => ⨆ out : List ℕ,
          ⌜o.value = out.length ∧ x.IsValidColoring out⌝ * Assn.list 0 out) :=
      hdrop.mono_pre fun ρ ds => by simp only [List.prod_cons, List.prod_nil, mul_one]; exact le_rfl
    have hcred : ($ (T_tot : ℤ) : Assn) ≤ $ (30 : ℤ) * Assn.gc := by
      rw [show (T_tot : ℤ) = 30 + ((T_tot - 30 : ℕ) : ℤ) by omega, Assn.credits_add]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (Nat.cast_nonneg _))
    exact ((hdrop'.gc_pre).frame (Assn.cells {a | x.enc.length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false}
        (fun _ => 0))).conseq
      (fun ρ ds => by
        rw [hlist_enc]
        calc ⌜ρ = argRegs [x.enc.length] ∧ ds = ds₀⌝ * $ (T_tot : ℤ) * _
            ≤ ⌜ρ = argRegs [x.enc.length] ∧ ds = ds₀⌝ * ($ (30 : ℤ) * Assn.gc) * _ :=
              Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hcred) le_rfl
          _ ≤ ⌜ρ = argRegs [x.enc.length] ∧ ds = ds₀⌝ * ($ (30 : ℤ) * Assn.gc) * _ * Assn.gc :=
              Assn.le_mul_gc _
          _ = _ := by ac_rfl)
      (fun o _ ds' => Assn.mul_le_mul_of_le le_rfl hcells_nd)
  · -- Non-empty graph (`m ≥ 1`): carve workspace, run `detVizingMainProg`
    have hm1 : 1 ≤ m := by omega
    obtain ⟨hdpKMin, hdpMem, hColB, hKeyB, hKeyFits, hpriv_dict⟩ := hdict_cond hm1
    have hn2 : 2 ≤ x.n := two_le_n_of_edges_pos x hm1
    have hlog1 : 1 ≤ Nat.log 2 x.n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have htot_lt : mCfg.totalSpace x.n m + 2 < 2 ^ w :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hwb
    have halg_lt : mCfg.algSpace x.n m + 2 < 2 ^ w := by
      unfold DetMainCfg.totalSpace at htot_lt; omega
    have hlen_enc : x.enc.length = 2 * m + 2 := length_encodeGraph x.n x.es
    have halg_ge : 2 * m + 2 ≤ mCfg.algSpace x.n m := by unfold DetMainCfg.algSpace; omega
    have hT_suff : log2WordCost (2 * m + max x.n m + 4) + initRangeCost m +
        detEulerTopCost mCfg.corCfg ⟨x.n, x.es, EdgeGraph.isLoopless_of_isEdgeList x.hes⟩ +
        (17 * m + 12) + 200 ≤ T_tot := by
      have hΔ_eq : (EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).maxDeg =
          x.G.maxDegree := EdgeGraph.maxDeg_ofSimpleGraph x.hes
      have hpow1 : 1 ≤ 2 ^ ((mCfg.corCfg.E_exp + 1) * Nat.sqrt (Nat.log 2 x.G.maxDegree)) :=
        Nat.one_le_pow _ _ (by omega)
      have hm_le : m ≤ m * 2 ^ ((mCfg.corCfg.E_exp + 1) * Nat.sqrt (Nat.log 2 x.G.maxDegree)) *
          Nat.log 2 x.n := by
        have h1 : m ≤ m * 2 ^ ((mCfg.corCfg.E_exp + 1) * Nat.sqrt (Nat.log 2 x.G.maxDegree)) :=
          Nat.le_mul_of_pos_right m hpow1
        exact le_trans h1 (Nat.le_mul_of_pos_right _ hlog1)
      have hlog_le : Nat.log 2 x.n ≤
          m * 2 ^ ((mCfg.corCfg.E_exp + 1) * Nat.sqrt (Nat.log 2 x.G.maxDegree)) * Nat.log 2 x.n := by
        have h1 : 1 ≤ m * 2 ^ ((mCfg.corCfg.E_exp + 1) * Nat.sqrt (Nat.log 2 x.G.maxDegree)) :=
          Nat.mul_pos hm1 hpow1
        exact Nat.le_mul_of_pos_left _ h1
      have hlg_le : Nat.log 2 (2 * m + max x.n m + 4) ≤ 2 * Nat.log 2 x.n + 5 :=
        log2_encN_le_of_simple x hm1
      dsimp only [T_tot, detMainAlgConst, detEulerTopCost, log2WordCost, initRangeCost]
      rw [hΔ_eq]
      set U := m * 2 ^ ((mCfg.corCfg.E_exp + 1) * Nat.sqrt (Nat.log 2 x.G.maxDegree)) *
        Nat.log 2 x.n + 1
      have hdist : (detEulerTopConst mCfg.corCfg + 500) * U =
          detEulerTopConst mCfg.corCfg * U + 500 * U := by ring
      omega
    have hose := detVizingMain_pos_ose (mCfg := mCfg) (dp := dp) (isPriv := isPriv)
      (cProg := cProg) (log2P := log2P) (initRangeP := initRangeP) (eulerP := eulerP)
      (writeOutP := writeOutP) x ds₀ T_tot hlog2 hlog2_no hinit hinit_no hwo hwo_no
      (heuler (mCfg.dictCap x.n m)) hm1 hclosed hw_eq hwb hdpKMin hdpMem hColB hKeyB hKeyFits
      hpriv_dict hT_suff
    have hcarve : Assn.cells {a | x.enc.length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false} (fun _ => 0) ≤
        Assn.free (2 * m + 2) (mCfg.algSpace x.n m - (2 * m + 2)) * Assn.gc := by
      rw [hlen_enc]
      exact cells_nonPriv_le_free_gc (by omega) (fun a _ ha => by
        show isPriv a = false; exact hpriv_alg a (by omega))
    have henc_split : Assn.list 0 x.enc =
        (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) := by
      simp only [SimpleGraphInput.enc, encodeGraph_eq, Assn.list, mul_assoc, m, Nat.zero_add]
    exact hose.gc_pre.mono_pre fun ρ ds => by
      simp only [List.prod_cons, List.prod_nil, mul_one]
      calc ⌜ρ = argRegs [x.enc.length] ∧ ds = ds₀⌝ * $ (T_tot : ℤ) *
              (Assn.list 0 x.enc *
                Assn.cells {a | x.enc.length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false} (fun _ => 0))
          ≤ ⌜ρ = argRegs [x.enc.length] ∧ ds = ds₀⌝ * $ (T_tot : ℤ) *
              (Assn.list 0 x.enc *
                (Assn.free (2 * m + 2) (mCfg.algSpace x.n m - (2 * m + 2)) * Assn.gc)) :=
            Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl hcarve)
        _ = _ := by
            rw [henc_split, detMain_workspace_split mCfg x.n m]
            dsimp only [m]
            ac_rfl

/-! ### 3. `Program.IsGuarded` and WordRAM module for `detVizingMainProg` -/

private theorem detVizingMainProg_calls_mem (vArrays pSlope pConst capConst cProg
    log2P rdictInitP initRangeP eulerP writeOutP g : ℕ)
    (hg : (detVizingMainProg vArrays pSlope pConst capConst cProg
      log2P rdictInitP initRangeP eulerP writeOutP).Calls g) :
    g = log2P ∨ g = rdictInitP ∨ g = initRangeP ∨ g = eulerP ∨ g = writeOutP := by
  unfold detVizingMainProg at hg
  simp only [Stmt.Calls] at hg
  tauto

/-- **Guardedness of the full deterministic Theorem 1.1 program (`Program.IsGuarded`, ready for
`derec_linear_det_explicit`):** if procedure `0` is `detVizingMainProg`, `eulerP` is
`detEulerColorProg` with all its callees at indices `> eulerP`, and every other procedure
`f ≠ 0, eulerP` only calls indices `> f`, then `p.IsGuarded`. -/
theorem detVizingMainProg_isGuarded {p : Program}
    {vArrays pSlope pConst capConst cProg
      log2P rdictInitP initRangeP eulerP writeOutP
      degP baseP prepP postP cor44P : ℕ}
    (hp0 : p.procs[0]? = some (detVizingMainProg vArrays pSlope pConst capConst cProg
      log2P rdictInitP initRangeP eulerP writeOutP))
    (h0_log2 : 0 < log2P) (h0_rinit : 0 < rdictInitP)
    (h0_init : 0 < initRangeP) (h0_eul : 0 < eulerP) (h0_wo : 0 < writeOutP)
    (heul : p.procs[eulerP]? = some (detEulerColorProg degP baseP prepP postP cor44P eulerP))
    (hdeg : eulerP < degP) (hbase : eulerP < baseP) (hprep : eulerP < prepP)
    (hpost : eulerP < postP) (hcor44 : eulerP < cor44P)
    (hother : ∀ f s, f ≠ 0 → f ≠ eulerP → p.procs[f]? = some s → ∀ g, s.Calls g → f < g) :
    p.IsGuarded := by
  refine detEulerColor_isGuarded heul hdeg hbase hprep hpost hcor44 fun f s hne hs g hg => ?_
  by_cases hf0 : f = 0
  · subst hf0
    rw [hp0] at hs; cases hs
    rcases detVizingMainProg_calls_mem vArrays pSlope pConst capConst cProg
      log2P rdictInitP initRangeP eulerP writeOutP g hg with
      rfl | rfl | rfl | rfl | rfl
    · exact h0_log2
    · exact h0_rinit
    · exact h0_init
    · exact h0_eul
    · exact h0_wo
  · exact hother f s hf0 hne hs g hg

/-- Top-level deterministic WordRAM module providing `detVizingMainProg`. -/
def detVizingMainMod (mCfg : DetMainCfg) (cProg : ℕ) (rdictInitName : String := "rdictInit") :
    Module String := ⟨[
  ("detVizingMain", fun idx =>
    detVizingMainProg mCfg.vertArrays mCfg.poolSlope mCfg.poolConst mCfg.dictCapConst
      cProg (idx "log2Word") (idx rdictInitName) (idx "initRange") (idx "detEulerColor")
      (idx "writeOutput"))
]⟩

theorem detVizingMainMod_noRand (mCfg : DetMainCfg) (cProg : ℕ)
    (rdictInitName : String := "rdictInit") :
    (detVizingMainMod mCfg cProg rdictInitName).NoRand := by
  intro ⟨name, f⟩ hmem idx
  simp only [detVizingMainMod, List.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨_, rfl⟩
  exact detVizingMainProg_noRand ..

end VizingDet.Prog
