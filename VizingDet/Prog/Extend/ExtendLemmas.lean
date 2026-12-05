module

public import VizingDet.Prog.Extend.HeavyPhases
public import VizingDet.Prog.Extend.LightPhases

/-!
# Configuration, Cost, Pool, and Combination Helpers for `extendProg`

Pure arithmetic, list-slicing, pool-splitting, and subproblem-combination lemmas used by
`VizingDet/Prog/Extend/ExtendProg.lean`:

* `extendProgCfgOf`: builds an `ExtendProgCfg` from callee configs `(spCfg, csCfg)`.
* Scratch-size and word-size inequalities for `Color-Small`, `Sparsify-Types`, light children
  (`2 * mSub ≤ m`), and the heavy child (`r = m - mStar`).
* `extendProg_cost_sub_le` & `extendProg_cost_rec`: exact recursive-case oracle-step cost bound
  matching `extendCostBound`.
* `lightKsPrefix_take_eq`, `lightMeta_getD_of_lt`: exact indexing of `lightMetaL` and prefix sums
  `eOff`/`fOff` during the light-child loop.
* `list_split3`, `pool_split_49m`, `etaScr_split_5`: clean separation-logic splits and merges.
* `renumSubFanList_congr`: congruence of `renumSubFanList` on `subEdges G sp k`.
* `combine_light_heavy_eq`: bridges the updated `parentPhi` + heavy child returned colors to
  `combineColorings G sp (fun k => (rAll k).coloring)`.
-/

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

@[expose] public section

/-! ### 1. `extendProgCfgOf` and scratch/word-size inequalities -/

/-- Build the concrete `ExtendProgCfg` for `extendProg` from the callee configurations
`spCfg` (`Sparsify-Types`) and `csCfg` (`Color-Small`). -/
def extendProgCfgOf (spCfg : SparsifyProgCfg) (csCfg : ColorSmallProgCfg) : ExtendProgCfg where
  poolSlope := max (max spCfg.eSlope csCfg.eSlope) 100
  poolConst := max (max spCfg.eConst csCfg.eConst) 16
  vSlope := csCfg.vSlope
  etaSlope := max (max spCfg.etaSlope (121 * csCfg.muSlope)) 1
  etaConst := max (max spCfg.etaConst csCfg.muConst) 16
  K₁ := spCfg.K₁
  K₂ := csCfg.K₂
  C_empty := 200
  C_base := 200
  C_ov := 25

theorem extendProgCfgOf_poolSlope_ge_100 (spCfg : SparsifyProgCfg) (csCfg : ColorSmallProgCfg) :
    100 ≤ (extendProgCfgOf spCfg csCfg).poolSlope := le_max_right _ _

theorem extendProgCfgOf_poolConst_ge_16 (spCfg : SparsifyProgCfg) (csCfg : ColorSmallProgCfg) :
    16 ≤ (extendProgCfgOf spCfg csCfg).poolConst := le_max_right _ _

theorem extendProgCfgOf_sp_eSize_le (spCfg : SparsifyProgCfg) (csCfg : ColorSmallProgCfg) (m : ℕ) :
    spCfg.eSize m ≤ (extendProgCfgOf spCfg csCfg).poolSize m := by
  dsimp [SparsifyProgCfg.eSize, ExtendProgCfg.poolSize, extendProgCfgOf]
  have h1 : spCfg.eSlope ≤ max (max spCfg.eSlope csCfg.eSlope) 100 :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : spCfg.eConst ≤ max (max spCfg.eConst csCfg.eConst) 16 :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  exact Nat.add_le_add (Nat.mul_le_mul_right m h1) h2

theorem extendProgCfgOf_sp_etaSize_le (spCfg : SparsifyProgCfg) (csCfg : ColorSmallProgCfg) (η : ℕ) :
    spCfg.etaSize η ≤ (extendProgCfgOf spCfg csCfg).etaSize η := by
  dsimp [SparsifyProgCfg.etaSize, ExtendProgCfg.etaSize, extendProgCfgOf]
  have h1 : spCfg.etaSlope ≤ max (max spCfg.etaSlope (121 * csCfg.muSlope)) 1 :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : spCfg.etaConst ≤ max (max spCfg.etaConst csCfg.muConst) 16 :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h1) h2

theorem extendProgCfgOf_cs_eSize_le (spCfg : SparsifyProgCfg) (csCfg : ColorSmallProgCfg) (m : ℕ) :
    csCfg.eSize m ≤ (extendProgCfgOf spCfg csCfg).poolSize m := by
  dsimp [ColorSmallProgCfg.eSize, ExtendProgCfg.poolSize, extendProgCfgOf]
  have h1 : csCfg.eSlope ≤ max (max spCfg.eSlope csCfg.eSlope) 100 :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have h2 : csCfg.eConst ≤ max (max spCfg.eConst csCfg.eConst) 16 :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  exact Nat.add_le_add (Nat.mul_le_mul_right m h1) h2

theorem extendProgCfgOf_cs_muSize_le (spCfg : SparsifyProgCfg) (csCfg : ColorSmallProgCfg)
    {μ η : ℕ} (hη : 10 ≤ η) (hμ : μ ≤ 10 * η) :
    csCfg.muSize μ ≤ (extendProgCfgOf spCfg csCfg).etaSize η := by
  dsimp [ColorSmallProgCfg.muSize, ExtendProgCfg.etaSize, extendProgCfgOf]
  have hsq : (μ + 1) ^ 2 ≤ 121 * η ^ 2 := by nlinarith
  have hmul : csCfg.muSlope * (μ + 1) ^ 2 ≤ (121 * csCfg.muSlope) * η ^ 2 := by
    calc csCfg.muSlope * (μ + 1) ^ 2
        ≤ csCfg.muSlope * (121 * η ^ 2) := Nat.mul_le_mul_left _ hsq
      _ = (121 * csCfg.muSlope) * η ^ 2 := by ring
  have h1 : 121 * csCfg.muSlope ≤ max (max spCfg.etaSlope (121 * csCfg.muSlope)) 1 :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have h2 : csCfg.muConst ≤ max (max spCfg.etaConst csCfg.muConst) 16 :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  exact Nat.add_le_add (le_trans hmul (Nat.mul_le_mul_right _ h1)) h2

theorem extendProgCfgOf_49m_le (spCfg : SparsifyProgCfg) (csCfg : ColorSmallProgCfg) (m : ℕ) :
    49 * m ≤ (extendProgCfgOf spCfg csCfg).poolSize m := by
  dsimp [ExtendProgCfg.poolSize]
  have h1 := extendProgCfgOf_poolSlope_ge_100 spCfg csCfg
  have h2 : 49 * m ≤ (extendProgCfgOf spCfg csCfg).poolSlope * m :=
    Nat.mul_le_mul_right m (by omega)
  omega

theorem extendProgCfgOf_5eta_le (spCfg : SparsifyProgCfg) (csCfg : ColorSmallProgCfg)
    {η : ℕ} (hη : 10 ≤ η) :
    5 * η ≤ (extendProgCfgOf spCfg csCfg).etaSize η := by
  dsimp [ExtendProgCfg.etaSize, extendProgCfgOf]
  have h1 : 1 ≤ max (max spCfg.etaSlope (121 * csCfg.muSlope)) 1 := le_max_right _ _
  have h2 : 5 * η ≤ 1 * η ^ 2 := by nlinarith
  have h3 : 1 * η ^ 2 ≤ max (max spCfg.etaSlope (121 * csCfg.muSlope)) 1 * η ^ 2 :=
    Nat.mul_le_mul_right _ h1
  omega

theorem extendProgCfgOf_light_pool_le (spCfg : SparsifyProgCfg) (csCfg : ColorSmallProgCfg)
    {m mSub : ℕ} (h2 : 2 * mSub ≤ m) :
    49 * m + (extendProgCfgOf spCfg csCfg).poolSize mSub ≤
      (extendProgCfgOf spCfg csCfg).poolSize m := by
  dsimp [ExtendProgCfg.poolSize]
  have h1 := extendProgCfgOf_poolSlope_ge_100 spCfg csCfg
  have hdiff : mSub + (m - mSub) = m := by omega
  have hmul : 49 * m ≤ (extendProgCfgOf spCfg csCfg).poolSlope * (m - mSub) := by
    have ha : 49 * m ≤ 100 * (m - mSub) := by omega
    exact le_trans ha (Nat.mul_le_mul_right (m - mSub) h1)
  have hdist : (extendProgCfgOf spCfg csCfg).poolSlope * m =
      (extendProgCfgOf spCfg csCfg).poolSlope * mSub +
        (extendProgCfgOf spCfg csCfg).poolSlope * (m - mSub) := by
    rw [← Nat.mul_add, hdiff]
  omega

theorem extendProgCfgOf_heavy_pool_le (spCfg : SparsifyProgCfg) (csCfg : ColorSmallProgCfg)
    {m mStar : ℕ} (hle : mStar ≤ m) :
    6 * (m - mStar) + (extendProgCfgOf spCfg csCfg).poolSize mStar ≤
      (extendProgCfgOf spCfg csCfg).poolSize m := by
  dsimp [ExtendProgCfg.poolSize]
  have h1 := extendProgCfgOf_poolSlope_ge_100 spCfg csCfg
  have hdiff : mStar + (m - mStar) = m := by omega
  have hmul : 6 * (m - mStar) ≤ (extendProgCfgOf spCfg csCfg).poolSlope * (m - mStar) :=
    Nat.mul_le_mul_right (m - mStar) (by omega)
  have hdist : (extendProgCfgOf spCfg csCfg).poolSlope * m =
      (extendProgCfgOf spCfg csCfg).poolSlope * mStar +
        (extendProgCfgOf spCfg csCfg).poolSlope * (m - mStar) := by
    rw [← Nat.mul_add, hdiff]
  omega

theorem extendProgCfgOf_heavy_finish_le (spCfg : SparsifyProgCfg) (csCfg : ColorSmallProgCfg)
    {m mStar : ℕ} (hle : mStar ≤ m) :
    6 * (m - mStar) + (3 * m + 11) ≤ (extendProgCfgOf spCfg csCfg).poolSize m := by
  dsimp [ExtendProgCfg.poolSize]
  have h1 := extendProgCfgOf_poolSlope_ge_100 spCfg csCfg
  have h2 := extendProgCfgOf_poolConst_ge_16 spCfg csCfg
  have h3 : 9 * m ≤ (extendProgCfgOf spCfg csCfg).poolSlope * m :=
    Nat.mul_le_mul_right m (by omega)
  omega

theorem extendWordOk_to_colorSmall {w : ℕ} {spCfg : SparsifyProgCfg} {csCfg : ColorSmallProgCfg}
    {n m μ η ctr pool vScr etaScr : ℕ}
    (hW : ExtendWordOk w (extendProgCfgOf spCfg csCfg) n m η ctr pool vScr etaScr)
    (hη : 10 ≤ η) (hμ : μ ≤ 10 * η) :
    ColorSmallWordOk w csCfg n m μ pool vScr etaScr where
  m_bound := hW.m_bound
  mu_bound := by have := hW.eta_bound; nlinarith
  eScr_bound := lt_of_le_of_lt (Nat.add_le_add_left (extendProgCfgOf_cs_eSize_le spCfg csCfg m) _)
    hW.pool_bound
  vScr_bound := hW.vScr_bound
  cScr_bound := lt_of_le_of_lt
    (Nat.add_le_add_left (extendProgCfgOf_cs_muSize_le spCfg csCfg hη hμ) _) hW.etaScr_bound

theorem extendWordOk_to_sparsify {w : ℕ} {spCfg : SparsifyProgCfg} {csCfg : ColorSmallProgCfg}
    {n m η ctr pool vScr etaScr : ℕ}
    (hW : ExtendWordOk w (extendProgCfgOf spCfg csCfg) n m η ctr pool vScr etaScr) :
    SparsifyWordOk w spCfg m η pool etaScr where
  m_bound := hW.m_bound
  eta_bound := by have := hW.eta_bound; nlinarith
  eScr_bound := lt_of_le_of_lt (Nat.add_le_add_left (extendProgCfgOf_sp_eSize_le spCfg csCfg m) _)
    hW.pool_bound
  etaScr_bound := lt_of_le_of_lt
    (Nat.add_le_add_left (extendProgCfgOf_sp_etaSize_le spCfg csCfg η) _) hW.etaScr_bound

theorem extendWordOk_light {w : ℕ} {spCfg : SparsifyProgCfg} {csCfg : ColorSmallProgCfg}
    {n m mSub η ctr pool vScr etaScr : ℕ}
    (hW : ExtendWordOk w (extendProgCfgOf spCfg csCfg) n m η ctr pool vScr etaScr)
    (h2 : 2 * mSub ≤ m) :
    ExtendWordOk w (extendProgCfgOf spCfg csCfg) n mSub η (ctr >>> 1) (pool + 49 * m) vScr etaScr where
  ctr_lt := by
    have := hW.ctr_lt
    rw [Nat.shiftRight_eq_div_pow]; omega
  m_bound := by have := hW.m_bound; omega
  eta_bound := hW.eta_bound
  pool_bound := by
    have h1 := extendProgCfgOf_light_pool_le spCfg csCfg h2
    have h2' := hW.pool_bound
    omega
  vScr_bound := hW.vScr_bound
  etaScr_bound := hW.etaScr_bound

theorem extendWordOk_heavy {w : ℕ} {spCfg : SparsifyProgCfg} {csCfg : ColorSmallProgCfg}
    {n m mStar η ctr pool vScr etaScr : ℕ}
    (hW : ExtendWordOk w (extendProgCfgOf spCfg csCfg) n m η ctr pool vScr etaScr)
    (hle : mStar ≤ m) :
    ExtendWordOk w (extendProgCfgOf spCfg csCfg) n mStar η (ctr >>> 1)
      (pool + 6 * (m - mStar)) vScr etaScr where
  ctr_lt := by
    have := hW.ctr_lt
    rw [Nat.shiftRight_eq_div_pow]; omega
  m_bound := by have := hW.m_bound; omega
  eta_bound := hW.eta_bound
  pool_bound := by
    have h1 := extendProgCfgOf_heavy_pool_le spCfg csCfg hle
    have h2' := hW.pool_bound
    omega
  vScr_bound := hW.vScr_bound
  etaScr_bound := hW.etaScr_bound

theorem ctr_halved_ge_pow_depth {μ η ctr : ℕ} (hη : 10 ≤ η) (hμ : 10 * η < μ)
    (hctr : 2 ^ extendDepth μ η ≤ ctr) :
    2 ^ extendDepth (2 * blockSize μ η) η ≤ ctr >>> 1 := by
  have htwoR_le : 2 * blockSize μ η ≤ μ / η := by
    have h1 := activeColors_le μ η
    rw [activeColors_eq_mul_twoR] at h1
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h1)
  have hd_pos : 1 ≤ extendDepth μ η := extendDepth_pos_of_gt (by omega) hμ
  have hd_sub : extendDepth (2 * blockSize μ η) η ≤ extendDepth μ η - 1 :=
    extendDepth_le_pred_of_le_div (by omega) hμ htwoR_le
  have hpow : 2 ^ (extendDepth (2 * blockSize μ η) η + 1) ≤ 2 ^ extendDepth μ η :=
    Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.pow_succ] at hpow
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
  omega

/-! ### 2. Recursive-case cost arithmetic (`extendCostBound`) -/

/-- Remaining light-loop cost for light subproblems `ks.drop t` (each charging `1850 * m_k + 1800`
plus its recursive `extendCostBound`). -/
noncomputable def lightLoopCostRem (extCfg : ExtendProgCfg) (twoR η : ℕ)
    (edgeCntL : List ℕ) (ks : List ℕ) (t : ℕ) : ℕ :=
  ((ks.drop t).map fun k =>
    1850 * edgeCntL.getD k 0 + 1800 +
      extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
        (edgeCntL.getD k 0) twoR η false).sum

theorem lightLoopCostRem_of_le {extCfg : ExtendProgCfg} {twoR η : ℕ}
    {edgeCntL ks : List ℕ} {t : ℕ} (ht : ks.length ≤ t) :
    lightLoopCostRem extCfg twoR η edgeCntL ks t = 0 := by
  simp [lightLoopCostRem, List.drop_eq_nil_of_le ht]

theorem lightLoopCostRem_step {extCfg : ExtendProgCfg} {twoR η : ℕ}
    {edgeCntL ks : List ℕ} {t : ℕ} (ht : t < ks.length) :
    lightLoopCostRem extCfg twoR η edgeCntL ks t =
      1850 * edgeCntL.getD (ks.getD t 0) 0 + 1800 +
      extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
        (edgeCntL.getD (ks.getD t 0) 0) twoR η false +
      lightLoopCostRem extCfg twoR η edgeCntL ks (t + 1) := by
  unfold lightLoopCostRem
  rw [List.drop_eq_getElem_cons ht, List.map_cons, List.sum_cons, List.getD_eq_getElem _ _ ht]

theorem extendCostBound_sub_le {extCfg : ExtendProgCfg} {m_k μ η : ℕ}
    (hη : 10 ≤ η) (hμ : 10 * η < μ) (hm_k : 1 ≤ m_k) :
    let twoR := 2 * blockSize μ η
    let C := max (2 * extCfg.K₁ + extCfg.C_ov) (2 * extCfg.K₂ + extCfg.C_base)
    extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
      m_k twoR η false ≤ C * m_k * η ^ 4 * extendDepth μ η := by
  intro twoR C
  have hd_pos : 1 ≤ extendDepth μ η := extendDepth_pos_of_gt (by omega) hμ
  have htwoR_le : twoR ≤ μ / η := by
    have h1 := activeColors_le μ η
    rw [activeColors_eq_mul_twoR] at h1
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h1)
  have hd_sub : extendDepth twoR η ≤ extendDepth μ η - 1 :=
    extendDepth_le_pred_of_le_div (by omega) hμ htwoR_le
  unfold extendCostBound
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hbase : twoR ≤ 10 * η
  · simp only [hbase, ↓reduceIte]
    have hη2 : 100 ≤ η ^ 2 := by nlinarith
    have h2r_sq : twoR ^ 2 ≤ η ^ 4 := by
      calc twoR ^ 2 ≤ (10 * η) ^ 2 := Nat.pow_le_pow_left hbase 2
        _ = 100 * η ^ 2 := by ring
        _ ≤ η ^ 2 * η ^ 2 := Nat.mul_le_mul_right _ hη2
        _ = η ^ 4 := by ring
    have hη4_pos : 1 ≤ η ^ 4 := Nat.one_le_pow 4 η (by omega)
    have hmη4 : 1 ≤ m_k * η ^ 4 := Nat.mul_le_mul hm_k hη4_pos
    have hC2 : 2 * extCfg.K₂ + extCfg.C_base ≤ C := le_max_right _ _
    have h1 : extCfg.C_base + extCfg.K₂ * (m_k * twoR ^ 2 + 1) ≤
        (2 * extCfg.K₂ + extCfg.C_base) * (m_k * η ^ 4) := by
      have ha : m_k * twoR ^ 2 ≤ m_k * η ^ 4 := Nat.mul_le_mul_left m_k h2r_sq
      have hb : extCfg.C_base ≤ extCfg.C_base * (m_k * η ^ 4) := by
        simpa using Nat.mul_le_mul_left extCfg.C_base hmη4
      have hc : extCfg.K₂ * (m_k * twoR ^ 2 + 1) ≤ extCfg.K₂ * (2 * (m_k * η ^ 4)) :=
        Nat.mul_le_mul_left extCfg.K₂ (by omega)
      calc extCfg.C_base + extCfg.K₂ * (m_k * twoR ^ 2 + 1)
          ≤ extCfg.C_base * (m_k * η ^ 4) + extCfg.K₂ * (2 * (m_k * η ^ 4)) := Nat.add_le_add hb hc
        _ = (2 * extCfg.K₂ + extCfg.C_base) * (m_k * η ^ 4) := by ring
    calc extCfg.C_base + extCfg.K₂ * (m_k * twoR ^ 2 + 1)
        ≤ (2 * extCfg.K₂ + extCfg.C_base) * (m_k * η ^ 4) := h1
      _ ≤ C * (m_k * η ^ 4) := Nat.mul_le_mul_right _ hC2
      _ = C * m_k * η ^ 4 * 1 := by ring
      _ ≤ C * m_k * η ^ 4 * extendDepth μ η := Nat.mul_le_mul_left _ hd_pos
  · simp only [hbase, ↓reduceIte]
    have hle : extendDepth twoR η + 1 ≤ extendDepth μ η := by omega
    exact Nat.mul_le_mul_left _ hle

/-- Master recursive-case cost inequality for `extendProg`: the sum of `Sparsify-Types`,
all split/light/heavy overhead, the light-loop costs, and the heavy child's recursive cost
is bounded by `extendCostBound`. -/
theorem extendProg_cost_rec {spCfg : SparsifyProgCfg} {csCfg : ColorSmallProgCfg}
    {m μ η kStar : ℕ} {fanCntL edgeCntL : List ℕ}
    (hη : 10 ≤ η) (hμ : 10 * η < μ) (hm2 : 2 ≤ m)
    (hfL : fanCntL.length = η) (heL : edgeCntL.length = η)
    (heSum : edgeCntL.sum ≤ m) (hfSum : 2 * fanCntL.sum ≤ m)
    (hkStar : kStar < η) (huStar : 0 < fanCntL.getD kStar 0)
    (hmPos : ∀ k < η, 0 < fanCntL.getD k 0 → 1 ≤ edgeCntL.getD k 0) :
    let extCfg := extendProgCfgOf spCfg csCfg
    let twoR := 2 * blockSize μ η
    let ks := lightKsPrefix fanCntL kStar η
    let mStar := edgeCntL.getD kStar 0
    spCfg.K₁ * (m * η ^ 4 + 1) +
      (6500 * m + 500 * η + 7000) +
      lightLoopCostRem extCfg twoR η edgeCntL ks 0 +
      extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
        mStar twoR η false ≤
    extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
      m μ η false := by
  intro extCfg twoR ks mStar
  set C := max (2 * extCfg.K₁ + extCfg.C_ov) (2 * extCfg.K₂ + extCfg.C_base)
  have hnotBase : ¬ μ ≤ 10 * η := by omega
  have hRHS : extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
      m μ η false = C * m * η ^ 4 * (extendDepth μ η + 1) := by
    unfold extendCostBound; simp [hnotBase, C]
  rw [hRHS]
  -- Bound `lightLoopCostRem ... 0`
  have hks_mem : ∀ k ∈ ks, k < η ∧ k ≠ kStar ∧ 0 < fanCntL.getD k 0 :=
    fun k hk => mem_lightKsPrefix.mp hk
  have hlight_sum : lightLoopCostRem extCfg twoR η edgeCntL ks 0 ≤
      1850 * (ks.map (edgeCntL.getD · 0)).sum + 1800 * ks.length +
      C * (ks.map (edgeCntL.getD · 0)).sum * η ^ 4 * extendDepth μ η := by
    unfold lightLoopCostRem; rw [List.drop_zero]
    have hgen : ∀ (l : List ℕ), (∀ k ∈ l, k < η ∧ 0 < fanCntL.getD k 0) →
        (l.map fun k =>
          1850 * edgeCntL.getD k 0 + 1800 +
          extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
            (edgeCntL.getD k 0) twoR η false).sum ≤
        1850 * (l.map (edgeCntL.getD · 0)).sum + 1800 * l.length +
        C * (l.map (edgeCntL.getD · 0)).sum * η ^ 4 * extendDepth μ η := by
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        have ha := hl a (by simp)
        have htl := ih (fun k hk => hl k (by simp [hk]))
        have hsub : extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
            (edgeCntL.getD a 0) twoR η false ≤ C * edgeCntL.getD a 0 * η ^ 4 * extendDepth μ η :=
          extendCostBound_sub_le (extCfg := extCfg) hη hμ (hmPos a ha.1 ha.2)
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hdist1 : 1850 * (edgeCntL.getD a 0 + (tl.map (edgeCntL.getD · 0)).sum) =
            1850 * edgeCntL.getD a 0 + 1850 * (tl.map (edgeCntL.getD · 0)).sum := by ring
        have hdist2 : 1800 * (tl.length + 1) = 1800 + 1800 * tl.length := by ring
        have hdist3 : C * (edgeCntL.getD a 0 + (tl.map (edgeCntL.getD · 0)).sum) * η ^ 4 * extendDepth μ η =
            C * edgeCntL.getD a 0 * η ^ 4 * extendDepth μ η +
            C * (tl.map (edgeCntL.getD · 0)).sum * η ^ 4 * extendDepth μ η := by ring
        rw [hdist1, hdist2, hdist3]
        omega
    exact hgen ks (fun k hk => ⟨(hks_mem k hk).1, (hks_mem k hk).2.2⟩)
  -- Sum of edges over `ks ++ [kStar]` is `≤ m`
  have hedge_sum_all : (ks.map (edgeCntL.getD · 0)).sum + mStar ≤ m := by
    have hlight_add : lightEdgeSumPrefix fanCntL edgeCntL kStar η + edgeCntL.getD kStar 0 ≤
        edgeCntL.sum := by
      have hsub_fin : (ks.toFinset ∪ {kStar}) ⊆ Finset.range η := by
        intro k hk
        simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton] at hk
        rcases hk with h1 | rfl
        · exact Finset.mem_range.mpr (hks_mem k h1).1
        · exact Finset.mem_range.mpr hkStar
      have hkStar_not : kStar ∉ ks := fun h => (hks_mem kStar h).2.1 rfl
      have hsum_ks : (ks.map (edgeCntL.getD · 0)).sum = ∑ k ∈ ks.toFinset, edgeCntL.getD k 0 := by
        rw [List.sum_toFinset _ (lightKsPrefix_nodup fanCntL kStar η)]
      have hdisj : Disjoint ks.toFinset {kStar} := by
        simp [hkStar_not]
      have hsum_range : ∑ k ∈ Finset.range η, edgeCntL.getD k 0 = edgeCntL.sum := by
        rw [list_sum_eq_fin_sum heL, ← Fin.sum_univ_eq_sum_range (fun k => edgeCntL.getD k 0) η]
      calc lightEdgeSumPrefix fanCntL edgeCntL kStar η + edgeCntL.getD kStar 0
          = (ks.map (edgeCntL.getD · 0)).sum + edgeCntL.getD kStar 0 := rfl
        _ = (∑ k ∈ ks.toFinset, edgeCntL.getD k 0) + ∑ k ∈ ({kStar} : Finset ℕ), edgeCntL.getD k 0 := by
            rw [hsum_ks, Finset.sum_singleton]
        _ = ∑ k ∈ ks.toFinset ∪ {kStar}, edgeCntL.getD k 0 := (Finset.sum_union hdisj).symm
        _ ≤ ∑ k ∈ Finset.range η, edgeCntL.getD k 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_fin (fun _ _ _ => Nat.zero_le _)
        _ = edgeCntL.sum := hsum_range
    exact le_trans hlight_add heSum
  -- `2 * ks.length ≤ m`
  have hks_len : 2 * ks.length ≤ m := by
    have h1 : ks.length ≤ lightFanSumPrefix fanCntL kStar η :=
      lightKsPrefix_length_le_fanSum fanCntL kStar η
    have h2 := lightFanSumPrefix_le_sum fanCntL kStar η (by omega)
    omega
  -- Heavy child cost bound
  have hheavy_le : extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
      mStar twoR η false ≤ C * mStar * η ^ 4 * extendDepth μ η :=
    extendCostBound_sub_le (extCfg := extCfg) hη hμ (hmPos kStar hkStar huStar)
  -- Sum of all recursive child costs `≤ C * m * η ^ 4 * extendDepth μ η`
  have hrec_sum :
      C * (ks.map (edgeCntL.getD · 0)).sum * η ^ 4 * extendDepth μ η +
      C * mStar * η ^ 4 * extendDepth μ η ≤
      C * m * η ^ 4 * extendDepth μ η := by
    have h1 : C * (ks.map (edgeCntL.getD · 0)).sum * η ^ 4 * extendDepth μ η +
        C * mStar * η ^ 4 * extendDepth μ η =
        C * ((ks.map (edgeCntL.getD · 0)).sum + mStar) * η ^ 4 * extendDepth μ η := by ring
    rw [h1]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hedge_sum_all))
  -- Non-recursive overhead bound `≤ C * m * η ^ 4`
  have hη4_ge : 10000 ≤ η ^ 4 := by
    have h2 : 100 ≤ η ^ 2 := Nat.mul_le_mul hη hη |> fun h => by simpa [sq] using h
    have h4 : 100 * 100 ≤ η ^ 2 * η ^ 2 := Nat.mul_le_mul h2 h2
    have hpow : η ^ 4 = η ^ 2 * η ^ 2 := by ring
    omega
  have hmη4_ge : 1 ≤ m * η ^ 4 := Nat.mul_le_mul (by omega : 1 ≤ m) (by omega : 1 ≤ η ^ 4)
  have hsp_le : spCfg.K₁ * (m * η ^ 4 + 1) ≤ 2 * extCfg.K₁ * (m * η ^ 4) := by
    have hK1 : extCfg.K₁ = spCfg.K₁ := rfl
    rw [hK1]
    calc spCfg.K₁ * (m * η ^ 4 + 1)
        ≤ spCfg.K₁ * (m * η ^ 4 + m * η ^ 4) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * spCfg.K₁ * (m * η ^ 4) := by ring
  have hov_le : (6500 * m + 500 * η + 7000) + 1850 * (ks.map (edgeCntL.getD · 0)).sum +
      1800 * ks.length ≤ extCfg.C_ov * (m * η ^ 4) := by
    have hCov : extCfg.C_ov = 25 := rfl
    rw [hCov]
    have hks_m : (ks.map (edgeCntL.getD · 0)).sum ≤ m := by omega
    have h500η : 500 * η ≤ m * η ^ 4 := by
      have hη2 : 100 ≤ η ^ 2 := Nat.mul_le_mul hη hη |> fun h => by simpa [sq] using h
      have hη3 : 1000 ≤ η ^ 3 := by
        have := Nat.mul_le_mul hη hη2
        have hpow : η ^ 3 = η * η ^ 2 := by ring
        omega
      have hmη3 : 500 ≤ m * η ^ 3 := by
        have := Nat.mul_le_mul (by omega : 1 ≤ m) hη3; omega
      have hmul := Nat.mul_le_mul_right η hmη3
      have hpow : m * η ^ 4 = (m * η ^ 3) * η := by ring
      omega
    have h7000 : 7000 ≤ m * η ^ 4 := by
      have := Nat.mul_le_mul (by omega : 1 ≤ m) hη4_ge; omega
    have hm10 : 10000 * m ≤ m * η ^ 4 := by
      have := Nat.mul_le_mul_left m hη4_ge; omega
    have hks_len_m : 1800 * ks.length ≤ 900 * m := by omega
    have hsum_m : 1850 * (ks.map (edgeCntL.getD · 0)).sum ≤ 1850 * m :=
      Nat.mul_le_mul_left 1850 hks_m
    omega
  have hC1 : 2 * extCfg.K₁ + extCfg.C_ov ≤ C := le_max_left _ _
  have htop : spCfg.K₁ * (m * η ^ 4 + 1) + (6500 * m + 500 * η + 7000) +
      1850 * (ks.map (edgeCntL.getD · 0)).sum + 1800 * ks.length ≤ C * m * η ^ 4 := by
    calc spCfg.K₁ * (m * η ^ 4 + 1) + (6500 * m + 500 * η + 7000) +
          1850 * (ks.map (edgeCntL.getD · 0)).sum + 1800 * ks.length
        = spCfg.K₁ * (m * η ^ 4 + 1) +
          ((6500 * m + 500 * η + 7000) + 1850 * (ks.map (edgeCntL.getD · 0)).sum +
            1800 * ks.length) := by ring
      _ ≤ 2 * extCfg.K₁ * (m * η ^ 4) + extCfg.C_ov * (m * η ^ 4) :=
          Nat.add_le_add hsp_le hov_le
      _ = (2 * extCfg.K₁ + extCfg.C_ov) * (m * η ^ 4) := by ring
      _ ≤ C * (m * η ^ 4) := Nat.mul_le_mul_right _ hC1
      _ = C * m * η ^ 4 := by ring
  have hRHS_split : C * m * η ^ 4 * (extendDepth μ η + 1) =
      C * m * η ^ 4 + C * m * η ^ 4 * extendDepth μ η := by ring
  rw [hRHS_split]
  calc spCfg.K₁ * (m * η ^ 4 + 1) + (6500 * m + 500 * η + 7000) +
        lightLoopCostRem extCfg twoR η edgeCntL ks 0 +
        extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
          mStar twoR η false
      ≤ spCfg.K₁ * (m * η ^ 4 + 1) + (6500 * m + 500 * η + 7000) +
        (1850 * (ks.map (edgeCntL.getD · 0)).sum + 1800 * ks.length +
          C * (ks.map (edgeCntL.getD · 0)).sum * η ^ 4 * extendDepth μ η) +
        C * mStar * η ^ 4 * extendDepth μ η :=
        Nat.add_le_add (Nat.add_le_add_left hlight_sum _) hheavy_le
    _ = (spCfg.K₁ * (m * η ^ 4 + 1) + (6500 * m + 500 * η + 7000) +
          1850 * (ks.map (edgeCntL.getD · 0)).sum + 1800 * ks.length) +
        (C * (ks.map (edgeCntL.getD · 0)).sum * η ^ 4 * extendDepth μ η +
          C * mStar * η ^ 4 * extendDepth μ η) := by ring
    _ ≤ C * m * η ^ 4 + C * m * η ^ 4 * extendDepth μ η :=
        Nat.add_le_add htop hrec_sum

/-! ### 3. Light-child prefix indexing lemmas -/

/-- `lightKsPrefix` is strictly increasing. -/
theorem lightKsPrefix_pairwise_lt (fanCntL : List ℕ) (kStar n : ℕ) :
    (lightKsPrefix fanCntL kStar n).Pairwise (· < ·) :=
  List.Pairwise.filter _ (List.pairwise_lt_range)

/-- For `t < (lightKsPrefix fanCntL kStar η).length` with `kSub = ks[t]`, taking the first `t`
elements of `lightKsPrefix ... η` gives `lightKsPrefix ... kSub`. -/
theorem lightKsPrefix_take_eq (fanCntL : List ℕ) (kStar η : ℕ)
    {t : ℕ} (ht : t < (lightKsPrefix fanCntL kStar η).length) :
    (lightKsPrefix fanCntL kStar η).take t =
      lightKsPrefix fanCntL kStar ((lightKsPrefix fanCntL kStar η).getD t 0) := by
  set ks := lightKsPrefix fanCntL kStar η
  set kSub := ks.getD t 0
  have hkSub_eq : ks[t]'ht = kSub := (List.getD_eq_getElem ks 0 ht).symm
  have hkSub_mem : kSub ∈ ks := hkSub_eq ▸ List.getElem_mem ht
  have hkSub_props := mem_lightKsPrefix.mp hkSub_mem
  have hsplit_range : List.range η = List.range kSub ++ [kSub] ++
      (List.range (η - kSub - 1)).map (fun j => kSub + 1 + j) := by
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
    rw [List.getElem_range]
    by_cases h1 : i < kSub
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_range]
    · by_cases h2 : i = kSub
      · subst h2
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_range, List.length_singleton,
          List.getElem_map, List.getElem_range]
        omega
  have hks_split : ks = lightKsPrefix fanCntL kStar kSub ++ [kSub] ++
      ((List.range (η - kSub - 1)).map (fun j => kSub + 1 + j)).filter
        (isLightNonEmpty fanCntL kStar) := by
    change (List.range η).filter (isLightNonEmpty fanCntL kStar) = _
    rw [hsplit_range, List.filter_append, List.filter_append]
    have hfilt1 : [kSub].filter (isLightNonEmpty fanCntL kStar) = [kSub] := by
      have hcond : kSub ≠ kStar ∧ 0 < fanCntL.getD kSub 0 := ⟨hkSub_props.2.1, hkSub_props.2.2⟩
      simp only [List.filter_cons, List.filter_nil, isLightNonEmpty, decide_eq_true_eq,
        eq_true hcond, ↓reduceIte]
    rw [hfilt1]; rfl
  have ht_eq : t = (lightKsPrefix fanCntL kStar kSub).length := by
    set a := (lightKsPrefix fanCntL kStar kSub).length
    have ha_lt : a < ks.length := by
      rw [hks_split]; simp; omega
    have hget_a : ks[a]'ha_lt = kSub := by
      have : (lightKsPrefix fanCntL kStar kSub ++ [kSub] ++
          ((List.range (η - kSub - 1)).map (fun j => kSub + 1 + j)).filter
            (isLightNonEmpty fanCntL kStar))[a]'(by simp [a]) = kSub := by
        rw [List.getElem_append_left (by simp [a]), List.getElem_append_right (by simp [a])]
        simp [a]
      simpa [hks_split] using this
    exact ((List.Nodup.getElem_inj_iff (lightKsPrefix_nodup fanCntL kStar η)).mp
      (hkSub_eq.trans hget_a.symm))
  rw [ht_eq, hks_split, List.append_assoc, List.take_left]

/-- Exact 3-word lookup in `lightMetaL` when `lightMetaL.take (3 * ks.length) = lightMetaPrefix ...`. -/
theorem lightMeta_getD_of_lt {fanCntL edgeCntL lightMetaL : List ℕ} {kStar η t : ℕ}
    (hpre : lightMetaL.take (3 * (lightKsPrefix fanCntL kStar η).length) =
      lightMetaPrefix fanCntL edgeCntL kStar η)
    (ht : t < (lightKsPrefix fanCntL kStar η).length) :
    let kSub := (lightKsPrefix fanCntL kStar η).getD t 0
    lightMetaL.getD (3 * t) 0 = kSub ∧
    lightMetaL.getD (3 * t + 1) 0 = edgeCntL.getD kSub 0 ∧
    lightMetaL.getD (3 * t + 2) 0 = fanCntL.getD kSub 0 := by
  intro kSub
  have hpreLen : (lightMetaL.take (3 * (lightKsPrefix fanCntL kStar η).length)).length =
      3 * (lightKsPrefix fanCntL kStar η).length := by
    rw [hpre, lightMetaPrefix_length]
  have hlmLen : 3 * (lightKsPrefix fanCntL kStar η).length ≤ lightMetaL.length := by
    rw [List.length_take] at hpreLen; omega
  have hget : ∀ j < 3, lightMetaL.getD (3 * t + j) 0 =
      (lightMetaPrefix fanCntL edgeCntL kStar η).getD (3 * t + j) 0 := by
    intro j hj
    rw [← hpre, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by rw [hpreLen]; omega),
      List.getElem_take]
  have hflat : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length),
      let a := l[i]'hi
      (l.flatMap (fun k => [k, edgeCntL.getD k 0, fanCntL.getD k 0])).getD (3 * i) 0 = a ∧
      (l.flatMap (fun k => [k, edgeCntL.getD k 0, fanCntL.getD k 0])).getD (3 * i + 1) 0 =
        edgeCntL.getD a 0 ∧
      (l.flatMap (fun k => [k, edgeCntL.getD k 0, fanCntL.getD k 0])).getD (3 * i + 2) 0 =
        fanCntL.getD a 0 := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons hd tl ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ i =>
        have hi' : i < tl.length := by simpa using hi
        have h1 := ih i hi'
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
        have heq0 : 3 * (i + 1) = (3 * i) + 3 := by omega
        rw [heq0, show 3 * i + 3 + 1 = (3 * i + 1) + 3 by omega,
            show 3 * i + 3 + 2 = (3 * i + 2) + 3 by omega]
        simpa [List.getD_cons_succ] using h1
  have hres := hflat (lightKsPrefix fanCntL kStar η) t ht
  rw [← List.getD_eq_getElem _ _ ht] at hres
  exact ⟨by rw [← Nat.add_zero (3 * t), hget 0 (by omega)]; exact hres.1,
         by rw [hget 1 (by omega)]; exact hres.2.1,
         by rw [hget 2 (by omega)]; exact hres.2.2⟩

/-! ### 4. Separation-logic list/pool split helpers -/

/-- Split `Assn.list base xs` into three contiguous slices `[0, off)`, `[off, off + len)`, and
`[off + len, xs.length)`. -/
theorem list_split3 (base : ℕ) (xs : List ℕ) {off len : ℕ} (h : off + len ≤ xs.length) :
    Assn.list base xs =
      Assn.list base (xs.take off) *
      Assn.list (base + off) ((xs.drop off).take len) *
      Assn.list (base + (off + len)) (xs.drop (off + len)) := by
  have h1 : xs = xs.take off ++ (xs.drop off).take len ++ xs.drop (off + len) := by
    conv_lhs => rw [← List.take_append_drop off xs]
    rw [List.append_assoc]
    congr 1
    conv_lhs => rw [← List.take_append_drop len (xs.drop off)]
    rw [List.drop_drop]
  have hlen1 : (xs.take off).length = off := by simp; omega
  have hlen2 : ((xs.drop off).take len).length = len := by simp; omega
  conv_lhs => rw [h1]
  rw [Assn.list_append, Assn.list_append, List.length_append, hlen1, hlen2]

/-- Split `Assn.free pool (49 * m)` (`2 ≤ m`) into the exact 17 disjoint regions used by
`extSplitA..C2` and the light/heavy phases. -/
theorem pool_split_49m (pool : ℕ) {m : ℕ} (hm2 : 2 ≤ m) :
    Assn.free pool (49 * m) =
      Assn.free pool (6 * m) *
      Assn.free (pool + 6 * m) m *
      Assn.free (pool + 7 * m) m *
      Assn.free (pool + 8 * m) m *
      Assn.free (pool + 9 * m) (4 * m) *
      Assn.free (pool + 13 * m) m *
      Assn.free (pool + 14 * m) m *
      Assn.free (pool + 15 * m) (3 * m) *
      Assn.free (pool + 18 * m) (4 * m) *
      Assn.free (pool + 22 * m) (4 * m) *
      Assn.free (pool + 26 * m) (4 * m) *
      Assn.free (pool + 30 * m) m *
      Assn.free (pool + 31 * m) (2 * m) *
      Assn.free (pool + 33 * m) 11 *
      Assn.free (pool + 33 * m + 11) 4 *
      Assn.free (pool + 33 * m + 15) 1 *
      Assn.free (pool + 33 * m + 16) 9 *
      Assn.free (pool + 33 * m + 25) (16 * m - 25) := by
  have hA : Assn.free pool (49 * m) =
      Assn.free pool (13 * m) * Assn.free (pool + 13 * m) (17 * m) *
      Assn.free (pool + 30 * m) (19 * m) := by
    rw [show 49 * m = 13 * m + (17 * m + 19 * m) by omega, free_split_exact, free_split_exact,
        show pool + 13 * m + 17 * m = pool + 30 * m by omega, mul_assoc]
  have h1 : Assn.free pool (13 * m) =
      Assn.free pool (6 * m) * Assn.free (pool + 6 * m) m *
      Assn.free (pool + 7 * m) m * Assn.free (pool + 8 * m) m *
      Assn.free (pool + 9 * m) (4 * m) := by
    rw [show 13 * m = 6 * m + (m + (m + (m + 4 * m))) by omega,
        free_split_exact, free_split_exact, free_split_exact, free_split_exact,
        show pool + 6 * m + m = pool + 7 * m by omega,
        show pool + 7 * m + m = pool + 8 * m by omega,
        show pool + 8 * m + m = pool + 9 * m by omega]
    ac_rfl
  have h2 : Assn.free (pool + 13 * m) (17 * m) =
      Assn.free (pool + 13 * m) m * Assn.free (pool + 14 * m) m *
      Assn.free (pool + 15 * m) (3 * m) * Assn.free (pool + 18 * m) (4 * m) *
      Assn.free (pool + 22 * m) (4 * m) * Assn.free (pool + 26 * m) (4 * m) := by
    rw [show 17 * m = m + (m + (3 * m + (4 * m + (4 * m + 4 * m)))) by omega,
        free_split_exact, free_split_exact, free_split_exact, free_split_exact, free_split_exact,
        show pool + 13 * m + m = pool + 14 * m by omega,
        show pool + 14 * m + m = pool + 15 * m by omega,
        show pool + 15 * m + 3 * m = pool + 18 * m by omega,
        show pool + 18 * m + 4 * m = pool + 22 * m by omega,
        show pool + 22 * m + 4 * m = pool + 26 * m by omega]
    ac_rfl
  have h3 : Assn.free (pool + 30 * m) (19 * m) =
      Assn.free (pool + 30 * m) m * Assn.free (pool + 31 * m) (2 * m) *
      Assn.free (pool + 33 * m) 11 * Assn.free (pool + 33 * m + 11) 4 *
      Assn.free (pool + 33 * m + 15) 1 * Assn.free (pool + 33 * m + 16) 9 *
      Assn.free (pool + 33 * m + 25) (16 * m - 25) := by
    rw [show 19 * m = m + (2 * m + (11 + (4 + (1 + (9 + (16 * m - 25)))))) by omega,
        free_split_exact, free_split_exact, free_split_exact, free_split_exact,
        free_split_exact, free_split_exact,
        show pool + 30 * m + m = pool + 31 * m by omega,
        show pool + 31 * m + 2 * m = pool + 33 * m by omega,
        show pool + 33 * m + 11 + 4 = pool + 33 * m + 15 by omega,
        show pool + 33 * m + 15 + 1 = pool + 33 * m + 16 by omega,
        show pool + 33 * m + 16 + 9 = pool + 33 * m + 25 by omega]
    ac_rfl
  rw [hA, h1, h2, h3]; ac_rfl

/-- Split `Assn.free etaScr (5 * η)` into five `η`-word arrays for `extSplitA..C2`. -/
theorem etaScr_split_5 (etaScr η : ℕ) :
    Assn.free etaScr (5 * η) =
      Assn.free etaScr η *
      Assn.free (etaScr + η) η *
      Assn.free (etaScr + 2 * η) η *
      Assn.free (etaScr + 3 * η) η *
      Assn.free (etaScr + 4 * η) η := by
  rw [show 5 * η = η + (η + (η + (η + η))) by omega,
      free_split_exact, free_split_exact, free_split_exact, free_split_exact,
      show etaScr + η + η = etaScr + 2 * η by omega,
      show etaScr + 2 * η + η = etaScr + 3 * η by omega,
      show etaScr + 3 * η + η = etaScr + 4 * η by omega]
  ac_rfl

/-! ### 5. Renumbered u-fan list congruence & final coloring combination -/

/-- If two edge maps `g₁, g₂` agree on `subEdges G sp k`, then `renumSubFanList` produces the same
list for both. -/
theorem renumSubFanList_congr {G : EdgeGraph ℕ ℕ} {η : ℕ}
    {fanList : List (UFan3 ℕ ℕ)} {sp : SparsifyResult ℕ ℕ η} {k : Fin η}
    (hfin : fanList.toFinset = sp.ufans)
    {g₁ g₂ : ℕ → ℕ} (hagree : ∀ e ∈ subEdges G sp k, g₁ e = g₂ e) :
    renumSubFanList g₁ fanList sp k = renumSubFanList g₂ fanList sp k := by
  unfold renumSubFanList
  refine List.map_congr_left fun f hf => ?_
  have hf_raw : f ∈ subUFansRaw sp k :=
    subFanList_toFinset hfin k ▸ List.mem_toFinset.mpr hf
  have he1 : f.edge₁ ∈ subEdges G sp k :=
    mem_subEdges.mpr (Or.inr ⟨f, hf_raw, by simp [UFan3.edges]⟩)
  have he2 : f.edge₂ ∈ subEdges G sp k :=
    mem_subEdges.mpr (Or.inr ⟨f, hf_raw, by simp [UFan3.edges]⟩)
  unfold renumSubUFan mapUFanEdges UFan3.mapColors
  dsimp only
  rw [hagree f.edge₁ he1, hagree f.edge₂ he2]

/-- After all light subproblems have updated `pPhiRef` and the heavy subproblem `kStarFin` returns
`χStar'`, the reconstructed coloring agrees with `combineColorings G sp (fun k => (rAll k).coloring)`
on both `subEdges G sp kStarFin` (via `phiStarL`) and `Finset.range m \ subEdges G sp kStarFin`
(via `pPhiRef`). -/
theorem combine_light_heavy_eq {G : EdgeGraph ℕ ℕ} {m μ η : ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UFan3 ℕ ℕ)} {sp : SparsifyResult ℕ ℕ η} {K₁ : ℕ}
    (hcs : sp.colorSets = fun k : Fin η => colorPairBlock μ η (k.val + 1))
    (hsp : SparsifyPost G μ χ U η sp K₁)
    (kStarFin : Fin η) (BStar : EdgeBij (subEdges G sp kStarFin) (subEdges G sp kStarFin).card)
    (χ_sub : Fin η → ℕ → Option ℕ)
    (hsub_empty : ∀ k : Fin η, subUFansRaw sp k = ∅ → χ_sub k = subColoring sp k)
    (pPhiRef : List ℕ)
    (hlight_eq : ∀ k : Fin η, k ≠ kStarFin → (subUFansRaw sp k).Nonempty →
      ∀ e ∈ subEdges G sp k, pPhiRef.getD e 0 = decodeOptColor μ η k.val (χ_sub k e))
    (hother_eq : ∀ e < m,
      (∀ k : Fin η, k ≠ kStarFin → (subUFansRaw sp k).Nonempty → e ∉ subEdges G sp k) →
      pPhiRef.getD e 0 = (sp.coloring e).getD 0)
    (phiStarL : List ℕ)
    (hstar_eq : ∀ e ∈ subEdges G sp kStarFin,
      phiStarL.getD (BStar.toLocal e) 0 = (χ_sub kStarFin e).getD 0)
    (hstar_col : ∀ e ∈ subEdges G sp kStarFin, ∀ c, χ_sub kStarFin e = some c →
      1 ≤ c ∧ c ≤ 2 * blockSize μ η) :
    let twoR := 2 * blockSize μ η
    let χComb := combineColorings G sp χ_sub
    (∀ e ∈ subEdges G sp kStarFin,
      (if 0 < phiStarL.getD (BStar.toLocal e) 0
        then kStarFin.val * twoR + phiStarL.getD (BStar.toLocal e) 0 else 0) =
      (χComb e).getD 0) ∧
    (∀ e < m, e ∉ subEdges G sp kStarFin → pPhiRef.getD e 0 = (χComb e).getD 0) := by
  intro twoR χComb
  have hdisj := pairwise_disjoint_subEdges hsp.2.2.1 hsp.2.2.2.2.1
  constructor
  · intro e he
    rw [show χComb e = combineColorings G sp χ_sub e from rfl,
        combineColorings_of_mem hdisj χ_sub he, hstar_eq e he]
    rcases Option.eq_none_or_eq_some (χ_sub kStarFin e) with h0 | ⟨d, hd⟩
    · simp [h0]
    · obtain ⟨hd1, hd2⟩ := hstar_col e he d hd
      have hdec := decodeColor_colorPairBlock (μ := μ) (η := η) (k := kStarFin.val) hd1 hd2
      simp only [hd, Option.getD_some, Option.map_some, hcs, show 0 < d by omega, ↓reduceIte, hdec]
      rfl
  · intro e he hnotStar
    by_cases hex : ∃ k : Fin η, e ∈ subEdges G sp k
    · obtain ⟨k, hek⟩ := hex
      have hne_star : k ≠ kStarFin := fun heq => hnotStar (heq ▸ hek)
      rw [show χComb e = combineColorings G sp χ_sub e from rfl,
          combineColorings_of_mem hdisj χ_sub hek]
      by_cases hne : (subUFansRaw sp k).Nonempty
      · rw [hlight_eq k hne_star hne e hek]
        rcases Option.eq_none_or_eq_some (χ_sub k e) with h0 | ⟨d, hd⟩
        · simp [decodeOptColor, h0]
        · simp [decodeOptColor, hd, hcs]
      · have hemp : subUFansRaw sp k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hnot_any : ∀ k' : Fin η, k' ≠ kStarFin → (subUFansRaw sp k').Nonempty →
            e ∉ subEdges G sp k' := by
          intro k' _ hne' hek'
          have hkk : k' = k := by
            by_contra hneq
            exact Finset.disjoint_left.mp (hdisj hneq) hek' hek
          subst hkk; exact hne hne'
        rw [hother_eq e he hnot_any, hsub_empty k hemp]
        rcases Option.eq_none_or_eq_some (sp.coloring e) with h0 | ⟨c, hc⟩
        · simp [subColoring, h0]
        · have hcmem := color_mem_colorSets_of_mem_subEdges hsp.2.2.1 hek hc
          simp [subColoring, hc, decodeColor_encodeColor hcmem]
    · push Not at hex
      rw [show χComb e = combineColorings G sp χ_sub e from rfl,
          combineColorings_of_notMem χ_sub hex]
      exact hother_eq e he (fun k _ _ => hex k)

/-! ### 6. Bundled subproblem & heavy-combination helpers for `extendProg_omeets` -/

theorem renumSubFanList_length {η : ℕ} {fanList : List (UFan3 ℕ ℕ)} {sp : SparsifyResult ℕ ℕ η}
    (hnd : fanList.Nodup) (hfin : fanList.toFinset = sp.ufans) (toLocal : ℕ → ℕ) (k : Fin η) :
    (renumSubFanList toLocal fanList sp k).length = (subUFansRaw sp k).card := by
  unfold renumSubFanList
  rw [List.length_map, subFanList_length_eq_card hnd hfin k]

/-- Bundled validity properties of a non-empty renumbered subproblem `kFin` (used for both light
children and the heavy child in `extendProg_omeets`). -/
theorem subproblem_renum_bundle {G : EdgeGraph ℕ ℕ} {μ η m_k K₁ : ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UFan3 ℕ ℕ)} {sp : SparsifyResult ℕ ℕ η}
    {fanList : List (UFan3 ℕ ℕ)} {kFin : Fin η}
    (hη : 10 ≤ η) (hμ : 10 * η < μ)
    (hcs : sp.colorSets = fun k : Fin η => colorPairBlock μ η (k.val + 1))
    (hsp : SparsifyPost G μ χ U η sp K₁)
    (hnd : fanList.Nodup) (hfin : fanList.toFinset = sp.ufans)
    (B : EdgeBij (subEdges G sp kFin) m_k)
    (hpos : 0 < (subUFansRaw sp kFin).card) :
    let hE := subEdges_subset_edges hsp.2.2.1 kFin
    let twoR := 2 * blockSize μ η
    let GSub := renumGraph G hE B
    let χSub := renumColoring (subColoring sp kFin) B.toOrig
    let USub := renumUFans (subUFans sp kFin) B.toLocal
    let fanListSub := renumSubFanList B.toLocal fanList sp kFin
    (sp.colorSets kFin).card = twoR ∧
    IsSeparableUFans (subGraph G sp kFin hE) twoR (subColoring sp kFin) (subUFans sp kFin) ∧
    GSub.IsPartialColoring twoR χSub ∧
    IsSeparableUFans GSub twoR χSub USub ∧
    USub ≠ ∅ ∧
    fanListSub.length = (subUFansRaw sp kFin).card ∧
    fanListSub.Nodup ∧
    fanListSub.toFinset = USub ∧
    2 * fanListSub.length ≤ m_k := by
  intro hE twoR GSub χSub USub fanListSub
  have hcard_cs : (sp.colorSets kFin).card = twoR := by
    rw [hcs, card_colorPairBlock (Nat.succ_pos _)]
  obtain ⟨hχk_raw, hUk_raw, _, _⟩ := hsp.subproblem_valid hη hμ kFin
  have hχk_twoR : (subGraph G sp kFin hE).IsPartialColoring twoR (subColoring sp kFin) :=
    hcard_cs ▸ hχk_raw
  have hUk_twoR : IsSeparableUFans (subGraph G sp kFin hE) twoR
      (subColoring sp kFin) (subUFans sp kFin) := hcard_cs ▸ hUk_raw
  have hGSub_col : GSub.IsPartialColoring twoR χSub := renum_isPartialColoring hE B hχk_twoR
  have hUSub_sep : IsSeparableUFans GSub twoR χSub USub := renum_isSeparableUFans hE B hUk_twoR
  have hUSub_ne : USub ≠ ∅ := by
    obtain ⟨f0, hf0⟩ := Finset.card_pos.mp hpos
    exact Finset.nonempty_iff_ne_empty.mp
      ⟨mapUFanEdges B.toLocal (UFan3.mapColors (encodeColor (sp.colorSets kFin)) f0),
        Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨f0, hf0, rfl⟩, rfl⟩⟩
  have hlen : fanListSub.length = (subUFansRaw sp kFin).card :=
    renumSubFanList_length hnd hfin B.toLocal kFin
  have hfan_nd : fanListSub.Nodup :=
    renumSubFanList_nodup hnd hfin hsp.2.2.1 (fun _ h1 _ h2 heq => B.toLocal_injOn h1 h2 heq)
  have hfan_fin : fanListSub.toFinset = USub := renumSubFanList_toFinset hfin B.toLocal kFin
  have h2u : 2 * fanListSub.length ≤ m_k := by
    have h1 := two_mul_ufans_le_m (renumGraph_edges G hE B) hUSub_sep
    rw [← hfan_fin, List.toFinset_card_of_nodup hfan_nd] at h1
    exact h1
  exact ⟨hcard_cs, hUk_twoR, hGSub_col, hUSub_sep, hUSub_ne, hlen, hfan_nd, hfan_fin, h2u⟩

/-- Bundled heavy-phase combination helper: combines all `η` subproblem `ExtendDepthPost` results
into `χComb` satisfying `∃ s, ExtendDepthPost G μ χ U η ⟨χComb, s⟩ K₁ K₂`, and constructs the
orientation-aligned reference endpoint lists `(uRefComb, vRefComb)` together with all pure
preconditions needed by `extFinishHeavyB`. -/
theorem heavy_combine_bundle {cCfg : SubColCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UFan3 ℕ ℕ)} {η K₁ K₂ mStar : ℕ}
    {sp : SparsifyResult ℕ ℕ η} {kStarFin : Fin η}
    {swA swB edgeSubL fanCntL uL vL phiF savedOut uStarL vStarL phiStarL : List ℕ}
    {χStar' : ℕ → Option ℕ} {resLF : Fin η → ColorExtendResult ℕ}
    (hU : IsSeparableUFans G cCfg.μ χ U) (hη : 10 ≤ η) (hUne : U ≠ ∅) (hμ : 10 * η < cCfg.μ)
    (hcs : sp.colorSets = fun k : Fin η => colorPairBlock cCfg.μ η (k.val + 1))
    (hsp : SparsifyPost G cCfg.μ χ U η sp K₁)
    (hGOutA : SubColGraphInv cCfg G uL vL)
    (hfCntEq : ∀ k : Fin η, fanCntL.getD k.val 0 = (subUFansRaw sp k).card)
    (hiffE : ∀ e < cCfg.m, ∀ k : Fin η, edgeSubL.getD e 0 = k.val + 1 ↔ e ∈ subEdges G sp k)
    (huStarPos : 0 < fanCntL.getD kStarFin.val 0)
    (hswSpec : SwapSpec cCfg.m mStar (subEdges G sp kStarFin) swA swB)
    (hDoneAll : ∀ j < (lightKsPrefix fanCntL kStarFin.val η).length,
      ∀ hk : (lightKsPrefix fanCntL kStarFin.val η).getD j 0 < η,
        let kFin : Fin η := ⟨(lightKsPrefix fanCntL kStarFin.val η).getD j 0, hk⟩
        ExtendDepthPost (subGraph G sp kFin (subEdges_subset_edges hsp.2.2.1 kFin))
          (sp.colorSets kFin).card (subColoring sp kFin) (subUFans sp kFin) η (resLF kFin) K₁ K₂ ∧
        (∀ e ∈ subEdges G sp kFin,
          phiF.getD e 0 = decodeOptColor cCfg.μ η kFin.val ((resLF kFin).coloring e)))
    (hUntouchedAll : ∀ e < cCfg.m,
      (∀ j < (lightKsPrefix fanCntL kStarFin.val η).length,
        ∀ hk : (lightKsPrefix fanCntL kStarFin.val η).getD j 0 < η,
          e ∉ subEdges G sp ⟨(lightKsPrefix fanCntL kStarFin.val η).getD j 0, hk⟩) →
      phiF.getD e 0 = (sp.coloring e).getD 0)
    (hGStarOut : SubColGraphInv (subColCfgShrink cCfg mStar (2 * blockSize cCfg.μ η))
      (renumGraph G (subEdges_subset_edges hsp.2.2.1 kStarFin) hswSpec.toEdgeBij) uStarL vStarL)
    (hphiStarEq : ∀ i < mStar, phiStarL.getD i 0 = (χStar' i).getD 0)
    (hEDPStarEx : ∃ sStar,
      ExtendDepthPost
        (renumGraph G (subEdges_subset_edges hsp.2.2.1 kStarFin) hswSpec.toEdgeBij)
        (2 * blockSize cCfg.μ η)
        (renumColoring (subColoring sp kStarFin) hswSpec.toEdgeBij.toOrig)
        (renumUFans (subUFans sp kStarFin) hswSpec.toEdgeBij.toLocal) η ⟨χStar', sStar⟩ K₁ K₂)
    (hsavedEq : ∀ idx < cCfg.m - mStar,
      let orig := (nonStarList edgeSubL kStarFin.val cCfg.m).getD idx 0
      savedOut.getD (4 * idx) 0 = orig ∧
      savedOut.getD (4 * idx + 1) 0 = uL.getD orig 0 ∧
      savedOut.getD (4 * idx + 2) 0 = vL.getD orig 0 ∧
      savedOut.getD (4 * idx + 3) 0 = phiF.getD orig 0) :
    let m := cCfg.m
    let twoR := 2 * blockSize cCfg.μ η
    let rGap := m - mStar
    let S := subEdges G sp kStarFin
    let origL := nonStarList edgeSubL kStarFin.val m
    ∃ (χComb : ℕ → Option ℕ) (uRefComb vRefComb : List ℕ),
      (∃ s, ExtendDepthPost G cCfg.μ χ U η ⟨χComb, s⟩ K₁ K₂) ∧
      G.IsPartialColoring cCfg.μ χComb ∧
      origL.length = rGap ∧ origL.Nodup ∧ origL.toFinset = Finset.range m \ S ∧
      (∀ idx < rGap,
        let orig := origL.getD idx 0
        savedOut.getD (4 * idx) 0 = orig ∧
        savedOut.getD (4 * idx + 1) 0 = uRefComb.getD orig 0 ∧
        savedOut.getD (4 * idx + 2) 0 = vRefComb.getD orig 0 ∧
        savedOut.getD (4 * idx + 3) 0 = phiF.getD orig 0) ∧
      (∀ i < mStar, phiStarL.getD i 0 ≤ twoR) ∧
      (∀ e < m, uRefComb.getD e 0 < cCfg.n ∧ vRefComb.getD e 0 < cCfg.n ∧
        G.ends e = s(uRefComb.getD e 0, vRefComb.getD e 0)) ∧
      (∀ e ∈ S,
        uStarL.getD (swapInv swA swB e) 0 = uRefComb.getD e 0 ∧
        vStarL.getD (swapInv swA swB e) 0 = vRefComb.getD e 0 ∧
        (if 0 < phiStarL.getD (swapInv swA swB e) 0
          then kStarFin.val * twoR + phiStarL.getD (swapInv swA swB e) 0 else 0) =
          (χComb e).getD 0) ∧
      (∀ e < m, e ∉ S → phiF.getD e 0 = (χComb e).getD 0) := by
  intro m twoR rGap S origL
  set ks := lightKsPrefix fanCntL kStarFin.val η
  have hE_star_sub : S ⊆ G.edges := subEdges_subset_edges hsp.2.2.1 kStarFin
  have hE_star_range : S ⊆ Finset.range m := hGOutA.edges_eq ▸ hE_star_sub
  let BStar : EdgeBij S mStar := hswSpec.toEdgeBij
  have hcard_csStar : (sp.colorSets kStarFin).card = twoR := by
    rw [hcs, card_colorPairBlock (Nat.succ_pos _)]
  obtain ⟨_, hUStar_raw, _, _⟩ := hsp.subproblem_valid hη hμ kStarFin
  have hUStar_twoR : IsSeparableUFans (subGraph G sp kStarFin hE_star_sub) twoR
      (subColoring sp kStarFin) (subUFans sp kStarFin) := hcard_csStar ▸ hUStar_raw
  obtain ⟨sStar, hEDPStar⟩ := hEDPStarEx
  have hEDP_star_pull : ExtendDepthPost (subGraph G sp kStarFin hE_star_sub)
      (sp.colorSets kStarFin).card (subColoring sp kStarFin) (subUFans sp kStarFin) η
      ⟨pullbackColoring χStar' BStar.toLocal, sStar⟩ K₁ K₂ := by
    rw [hcard_csStar]
    exact pullback_extendDepthPost hE_star_sub BStar hUStar_twoR hEDPStar
  let rAll : Fin η → ColorExtendResult ℕ := fun k =>
    if k = kStarFin then ⟨pullbackColoring χStar' BStar.toLocal, sStar⟩
    else if 0 < fanCntL.getD k.val 0 then resLF k
    else ⟨subColoring sp k, 1⟩
  have hrAll_valid : ∀ k : Fin η,
      ExtendDepthPost (subGraph G sp k (subEdges_subset_edges hsp.2.2.1 k))
        (sp.colorSets k).card (subColoring sp k) (subUFans sp k) η (rAll k) K₁ K₂ := by
    intro k
    by_cases hks : k = kStarFin
    · subst hks; simpa [rAll] using hEDP_star_pull
    · by_cases hpos : 0 < fanCntL.getD k.val 0
      · have hk_mem : k.val ∈ ks :=
          mem_lightKsPrefix.mpr ⟨k.isLt, fun h => hks (Fin.ext h), hpos⟩
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hk_mem
        have hget : ks.getD j 0 = k.val := by rw [List.getD_eq_getElem _ _ hj]; exact hjeq
        have hkf : (⟨ks.getD j 0, by rw [hget]; exact k.isLt⟩ : Fin η) = k := Fin.ext hget
        have h1 := (hDoneAll j hj (by rw [hget]; exact k.isLt)).1
        rw [hkf] at h1
        simp only [rAll, hks, hpos, ↓reduceIte]
        exact h1
      · have hemp_raw : subUFansRaw sp k = ∅ := by
          have := hfCntEq k; exact Finset.card_eq_zero.mp (by omega)
        have hemp_sub : subUFans sp k = ∅ := by simp [subUFans, hemp_raw]
        have hχk := (hsp.subproblem_valid hη hμ k).1
        simp only [rAll, hks, hpos, ↓reduceIte, hemp_sub]
        exact extendDepthPost_empty hχk
  have hEDP_final := extendDepthPost_rec hU hη hUne hμ hsp hrAll_valid
  let χComb := combineColorings G sp (fun k => (rAll k).coloring)
  have hGComb_col : G.IsPartialColoring cCfg.μ χComb := by
    obtain ⟨⟨_, _, hExt, _⟩, _⟩ := hEDP_final; exact hExt.1
  have hstar_col_bounds : ∀ e ∈ S, ∀ c, (rAll kStarFin).coloring e = some c → 1 ≤ c ∧ c ≤ twoR := by
    intro e he c hc
    have h1 : (subGraph G sp kStarFin hE_star_sub).IsPartialColoring (sp.colorSets kStarFin).card
        (rAll kStarFin).coloring := by
      obtain ⟨⟨_, _, hExt, _⟩, _⟩ := hrAll_valid kStarFin; exact hExt.1
    have hb := h1.color_bounds he hc
    rw [hcard_csStar] at hb; exact hb
  have hcomb_eq := combine_light_heavy_eq hcs hsp kStarFin
    (hswSpec.card_eq.symm ▸ BStar) (fun k => (rAll k).coloring)
    (fun k hemp => by
      have hk_notStar : k ≠ kStarFin := by
        intro h; rw [h] at hemp; rw [hfCntEq kStarFin, hemp, Finset.card_empty] at huStarPos; omega
      have h0 : ¬ 0 < fanCntL.getD k.val 0 := by rw [hfCntEq k, hemp]; simp
      simp only [rAll, hk_notStar, ↓reduceIte, h0])
    phiF
    (fun k hne hne_raw e he => by
      have hpos : 0 < fanCntL.getD k.val 0 := by rw [hfCntEq k]; exact Finset.card_pos.mpr hne_raw
      have hk_mem : k.val ∈ ks :=
        mem_lightKsPrefix.mpr ⟨k.isLt, fun h => hne (Fin.ext h), hpos⟩
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hk_mem
      have hget : ks.getD j 0 = k.val := by rw [List.getD_eq_getElem _ _ hj]; exact hjeq
      have hkf : (⟨ks.getD j 0, by rw [hget]; exact k.isLt⟩ : Fin η) = k := Fin.ext hget
      have h2 := (hDoneAll j hj (by rw [hget]; exact k.isLt)).2
      rw [hkf] at h2
      simp only [rAll, hne, hpos, ↓reduceIte]
      exact h2 e he)
    (fun e he hnotLight => by
      refine hUntouchedAll e he fun j hj hkj hej => ?_
      have hmem_j : ks.getD j 0 ∈ ks := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      have hprops := mem_lightKsPrefix.mp hmem_j
      have hne_fin : (⟨ks.getD j 0, hkj⟩ : Fin η) ≠ kStarFin :=
        fun h => hprops.2.1 (congrArg Fin.val h)
      have hne_raw : (subUFansRaw sp ⟨ks.getD j 0, hkj⟩).Nonempty :=
        Finset.card_pos.mp (by rw [← hfCntEq ⟨ks.getD j 0, hkj⟩]; exact hprops.2.2)
      exact hnotLight ⟨ks.getD j 0, hkj⟩ hne_fin hne_raw hej)
    phiStarL
    (fun e he => by
      have hloc_lt : BStar.toLocal e < mStar := BStar.toLocal_lt e he
      have hcast : (hswSpec.card_eq.symm ▸ BStar : EdgeBij S S.card).toLocal e = BStar.toLocal e := by
        have hceq := hswSpec.card_eq; subst hceq; rfl
      rw [hcast, hphiStarEq (BStar.toLocal e) hloc_lt]
      simp [rAll, pullbackColoring])
    hstar_col_bounds
  have hphiStar_le_twoR : ∀ i < mStar, phiStarL.getD i 0 ≤ twoR := by
    intro i hi
    rw [hphiStarEq i hi]
    rcases Option.eq_none_or_eq_some (χStar' i) with h0 | ⟨c, hc⟩
    · simp [h0]
    · simp only [hc, Option.getD_some]
      have hcol : (renumGraph G hE_star_sub BStar).IsPartialColoring twoR χStar' := by
        obtain ⟨⟨_, _, hExt, _⟩, _⟩ := hEDPStar; exact hExt.1
      exact (hcol.color_bounds (Finset.mem_range.mpr hi) hc).2
  let uRefComb : List ℕ := (List.range m).map fun e =>
    if e ∈ S then uStarL.getD (swapInv swA swB e) 0 else uL.getD e 0
  let vRefComb : List ℕ := (List.range m).map fun e =>
    if e ∈ S then vStarL.getD (swapInv swA swB e) 0 else vL.getD e 0
  have huRefComb_get : ∀ e < m, uRefComb.getD e 0 =
      if e ∈ S then uStarL.getD (swapInv swA swB e) 0 else uL.getD e 0 := by
    intro e he
    rw [List.getD_eq_getElem _ _ (by simp [uRefComb]; exact he)]; simp [uRefComb]
  have hvRefComb_get : ∀ e < m, vRefComb.getD e 0 =
      if e ∈ S then vStarL.getD (swapInv swA swB e) 0 else vL.getD e 0 := by
    intro e he
    rw [List.getD_eq_getElem _ _ (by simp [vRefComb]; exact he)]; simp [vRefComb]
  have horigL_nd : origL.Nodup := nonStarList_nodup edgeSubL kStarFin.val m
  have horigL_fin : origL.toFinset = Finset.range m \ S :=
    nonStarList_toFinset (fun e he => hiffE e he kStarFin)
  have horigL_len : origL.length = rGap :=
    nonStarList_length_eq hE_star_range hswSpec.card_eq (fun e he => hiffE e he kStarFin)
  refine ⟨χComb, uRefComb, vRefComb, ⟨_, hEDP_final⟩, hGComb_col,
    horigL_len, horigL_nd, horigL_fin, ?_, hphiStar_le_twoR, ?_, ?_, hcomb_eq.2⟩
  · intro idx hidx
    have hmem : origL.getD idx 0 ∈ origL := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    have hdiff : origL.getD idx 0 ∈ Finset.range m \ S :=
      horigL_fin ▸ List.mem_toFinset.mpr hmem
    have horig_lt : origL.getD idx 0 < m := Finset.mem_range.mp (Finset.mem_sdiff.mp hdiff).1
    have horig_notS : origL.getD idx 0 ∉ S := (Finset.mem_sdiff.mp hdiff).2
    obtain ⟨h0, h1, h2, h3⟩ := hsavedEq idx hidx
    dsimp only
    rw [huRefComb_get _ horig_lt, hvRefComb_get _ horig_lt]; simp only [horig_notS, ↓reduceIte]
    exact ⟨h0, h1, h2, h3⟩
  · intro e he
    rw [huRefComb_get e he, hvRefComb_get e he]
    by_cases heS : e ∈ S
    · simp only [heS, ↓reduceIte]
      have hloc_lt : swapInv swA swB e < mStar := BStar.toLocal_lt e heS
      have horig_eq : BStar.toOrig (swapInv swA swB e) = e := BStar.toOrig_toLocal e heS
      obtain ⟨hu1, hv1, hend1⟩ := hGStarOut.ends_eq _ hloc_lt
      have hend : G.ends e = s(uStarL.getD (swapInv swA swB e) 0, vStarL.getD (swapInv swA swB e) 0) := by
        conv_lhs => rw [← horig_eq, ← renumGraph_ends_of_lt G hE_star_sub BStar hloc_lt]
        exact hend1
      exact ⟨hu1, hv1, hend⟩
    · simp only [heS, ↓reduceIte]
      exact hGOutA.ends_eq e he
  · intro e he
    have he_lt : e < m := Finset.mem_range.mp (hE_star_range he)
    rw [huRefComb_get e he_lt, hvRefComb_get e he_lt]
    have hcast : (hswSpec.card_eq.symm ▸ BStar : EdgeBij S S.card).toLocal e =
        swapInv swA swB e := by
      have hceq := hswSpec.card_eq; subst hceq; rfl
    have h1 := hcomb_eq.1 e he; rw [hcast] at h1
    simp only [he, ↓reduceIte]
    exact ⟨trivial, trivial, h1⟩

end

end VizingDet.Prog
