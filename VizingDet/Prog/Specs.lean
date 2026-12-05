module

public import VizingDet.Amplify.Defs
public import VizingDet.Main.Extend
public import VizingDet.Sec8.UFan3Def
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared WordRAM oracle specifications for Section 4 procedures (`Sparsify-Types`, `Color-Small`, `Extend-Coloring`)

This file fixes the WordRAM `OSpec` interfaces for the three Section 4 procedures under the shared
dictionary oracle `Vizing.DS9.rdictOracle w dp isPriv`, uniformly for every `dp : RDictProcs`
(including any optional color bound `dp.colorBound` and key bound `dp.keyBound`; see `README.md`,
"The dictionary") and
every private-memory predicate `isPriv : ℕ → Bool`:

* **`sparsifyProgOSpec`** (`Sparsify-Types`, Lemma 4.1, Section 5):
  - Arguments (5 words): `[cH, uH, eta, eScr, etaScr]`.
  - Owned before and after: `subColoringDS w cH cCfg G χ ds`, `ufan3DS w uH uCfg G U idMap ds`,
    zeroed edge-indexed scratch `Assn.free eScr (spCfg.eSize cCfg.m)`, and zeroed `η²`-indexed
    scratch `Assn.free etaScr (spCfg.etaSize η)`.
  - Dictionary keys before and after: only the tag-`0` (`φ'`) keys of `subColoringDS` and the
    tag-`1` (`ψ`) keys of `ufan3DS` exist among caller tags `{0, 1, 2}` (`DictTag2Empty`); all
    tag-`3` metadata keys are preserved (`DictPreservesMeta`).
  - Postcondition: `SparsifyPost G cCfg.μ χ U η ⟨χ', U', fun k => colorPairBlock cCfg.μ η (k.val + 1), s⟩ spCfg.K₁`
    with `s = spCfg.K₁ * (cCfg.m * η ^ 4 + 1)`.
  - Cost (`withCost`): `spCfg.K₁ * (cCfg.m * η ^ 4 + 1)` oracle steps.

* **`colorSmallProgOSpec`** (`Color-Small`, Lemma 4.2, Section 6):
  - Arguments (5 words): `[cH, uH, eScr, vScr, cScr]`.
  - Owned before and after: `subColoringDS`, `ufan3DS`, zeroed edge-indexed scratch
    `Assn.free eScr (csCfg.eSize cCfg.m)`, zeroed vertex-indexed scratch
    `Assn.free vScr (csCfg.vSize cCfg.n)` (touched only at incident vertices, `O(m)` work), and
    zeroed `μ²`-indexed scratch `Assn.free cScr (csCfg.muSize cCfg.μ)`.
  - Dictionary keys before and after: only tag-`0` and tag-`1` keys of the two structures
    (`DictTag2Empty`, `DictPreservesMeta`); after the call `U' = ∅` so no tag-`1` keys remain.
  - Postcondition: `ColorSmallPost G cCfg.μ χ U ⟨χ', s⟩ csCfg.K₂` with
    `s = csCfg.K₂ * (cCfg.m * cCfg.μ ^ 2 + 1)`.
  - Cost (`withCost`): `csCfg.K₂ * (cCfg.m * cCfg.μ ^ 2 + 1)` oracle steps.

* **`extendProgOSpec`** (`Extend-Coloring`, Lemma 4.3, Section 7):
  - Arguments (7 words): `[ctr, cH, uH, eta, pool, vScr, etaScr]`, with guard counter `ctr` at
    register `0` (`2 ^ extendDepth cCfg.μ η ≤ ctr`).
  - Owned before and after: `subColoringDS`, `ufan3DS`, zeroed edge-indexed pool
    `Assn.free pool (extCfg.poolSize cCfg.m)` (`O(m)` independent of recursion depth), zeroed
    vertex-indexed scratch `Assn.free vScr (extCfg.vSize cCfg.n)`, and zeroed `η²`-indexed
    scratch `Assn.free etaScr (extCfg.etaSize η)`.
  - Dictionary keys before and after: only tag-`0` and tag-`1` keys of the two structures
    (`DictTag2Empty`, `DictPreservesMeta`); after the call `U' = ∅` so no tag-`1` keys remain.
  - Postcondition: `∃ s, ExtendDepthPost G cCfg.μ χ U η ⟨χ', s⟩ extCfg.K₁ extCfg.K₂`.
  - Cost (`withCost`): `extendCostBound`, proved in `extendCostBound_le_real` to satisfy Lemma 4.3's
    `O(m * η ^ 4 * (Real.log μ / Real.log η) + 1)` oracle-step bound.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Shared structural and dictionary predicates -/

/-- Agreement between the paired `SubColoringDS` and `UFan3DS` configurations on graph dimensions,
palette size, and shared dictionary handle and capacity. -/
def CfgMatch (cCfg : SubColCfg) (uCfg : UFan3Cfg) : Prop :=
  uCfg.n = cCfg.n ∧ uCfg.m = cCfg.m ∧ uCfg.μ = cCfg.μ ∧
  uCfg.dictH = cCfg.dictH ∧ uCfg.dictK = cCfg.dictK

/-- No caller keys of tag `2` (`k.1 % 4 = 2`) are live in the shared dictionary. Combined with
`subColoringDS` (`PhiDictInv`, tag `0`) and `ufan3DS` (`Psi3DictInv`, tag `1`), this states that
only the keys of the two structures exist among caller tags `{0, 1, 2}`. -/
def DictTag2Empty (ds : DictState) : Prop :=
  ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k = none

/-- All tag-`3` dictionary metadata keys (handle, capacity, `bWord`, optional color bound, and any
optional key bound) are unchanged between `ds` and `ds'`. -/
def DictPreservesMeta (ds ds' : DictState) : Prop :=
  ∀ k : ℕ × ℕ, k.1 % 4 = 3 → ds' k = ds k

theorem DictPreservesMeta.refl (ds : DictState) : DictPreservesMeta ds ds :=
  fun _ _ => rfl

theorem DictPreservesMeta.trans {ds₁ ds₂ ds₃ : DictState}
    (h1 : DictPreservesMeta ds₁ ds₂) (h2 : DictPreservesMeta ds₂ ds₃) :
    DictPreservesMeta ds₁ ds₃ :=
  fun k hk => (h2 k hk).trans (h1 k hk)

theorem DictPreservesMeta.of_preservesNonPhi {ds ds' : DictState}
    (h : DictPreservesNonPhi ds ds') : DictPreservesMeta ds ds' :=
  fun k hk => h k (by omega)

theorem DictPreservesMeta.of_preservesNonPsi {ds ds' : DictState}
    (h : DictPreservesNonPsi ds ds') : DictPreservesMeta ds ds' :=
  fun k hk => (h k (by omega)).symm

theorem DictTag2Empty.of_preservesNonPhi {ds ds' : DictState}
    (h : DictPreservesNonPhi ds ds') (h2 : DictTag2Empty ds) : DictTag2Empty ds' :=
  fun k hk => (h k (by omega)).trans (h2 k hk)

theorem DictTag2Empty.of_preservesNonPsi {ds ds' : DictState}
    (h : DictPreservesNonPsi ds ds') (h2 : DictTag2Empty ds) : DictTag2Empty ds' :=
  fun k hk => (h k (by omega)).symm.trans (h2 k hk)

theorem DictPreservesMeta.eq_open {ds ds' : DictState} (h : DictPreservesMeta ds ds') :
    ds' (3, 0) = ds (3, 0) := h (3, 0) (by decide)

theorem DictPreservesMeta.eq_cap {ds ds' : DictState} (h : DictPreservesMeta ds ds') :
    ds' (3, 1) = ds (3, 1) := h (3, 1) (by decide)

theorem DictPreservesMeta.eq_colors {ds ds' : DictState} (h : DictPreservesMeta ds ds') :
    ds' keyDictColors = ds keyDictColors := h keyDictColors (by decide)

/-! ### Configuration structures for the three Section 4 programs -/

/-- Configuration constants for a verified WordRAM implementation of `Sparsify-Types`
(Lemma 4.1, Section 5). All fields are absolute constants independent of `n`, `m`, `μ`, and `η`. -/
structure SparsifyProgCfg where
  /-- Edge-indexed scratch slope (`eSize m = eSlope * m + eConst`). -/
  eSlope : ℕ
  /-- Edge-indexed scratch constant term. -/
  eConst : ℕ
  /-- `η²`-indexed scratch slope (`etaSize η = etaSlope * η ^ 2 + etaConst`). -/
  etaSlope : ℕ
  /-- `η²`-indexed scratch constant term. -/
  etaConst : ℕ
  /-- Oracle-step constant in `K₁ * (m * η ^ 4 + 1)`. -/
  K₁ : ℕ

/-- Size of the zeroed edge-indexed scratch block `eScr` required by `Sparsify-Types`. -/
def SparsifyProgCfg.eSize (cfg : SparsifyProgCfg) (m : ℕ) : ℕ :=
  cfg.eSlope * m + cfg.eConst

/-- Size of the zeroed `η²`-indexed scratch block `etaScr` required by `Sparsify-Types`. -/
def SparsifyProgCfg.etaSize (cfg : SparsifyProgCfg) (η : ℕ) : ℕ :=
  cfg.etaSlope * η ^ 2 + cfg.etaConst

/-- Configuration constants for a verified WordRAM implementation of `Color-Small`
(Lemma 4.2, Section 6). All fields are absolute constants independent of `n`, `m`, and `μ`. -/
structure ColorSmallProgCfg where
  /-- Edge-indexed scratch slope (`eSize m = eSlope * m + eConst`). -/
  eSlope : ℕ
  /-- Edge-indexed scratch constant term. -/
  eConst : ℕ
  /-- Vertex-indexed scratch slope (`vSize n = vSlope * n`). -/
  vSlope : ℕ
  /-- `μ²`-indexed scratch slope (`muSize μ = muSlope * (μ + 1) ^ 2 + muConst`). -/
  muSlope : ℕ
  /-- `μ²`-indexed scratch constant term. -/
  muConst : ℕ
  /-- Oracle-step constant in `K₂ * (m * μ ^ 2 + 1)`. -/
  K₂ : ℕ

/-- Size of the zeroed edge-indexed scratch block `eScr` required by `Color-Small`. -/
def ColorSmallProgCfg.eSize (cfg : ColorSmallProgCfg) (m : ℕ) : ℕ :=
  cfg.eSlope * m + cfg.eConst

/-- Size of the zeroed vertex-indexed scratch block `vScr` required by `Color-Small`. -/
def ColorSmallProgCfg.vSize (cfg : ColorSmallProgCfg) (n : ℕ) : ℕ :=
  cfg.vSlope * n

/-- Size of the zeroed `μ²`-indexed scratch block `cScr` required by `Color-Small`. -/
def ColorSmallProgCfg.muSize (cfg : ColorSmallProgCfg) (μ : ℕ) : ℕ :=
  cfg.muSlope * (μ + 1) ^ 2 + cfg.muConst

/-- Configuration constants for the recursive WordRAM implementation of `Extend-Coloring`
(Lemma 4.3, Section 7). All fields are absolute constants independent of `n`, `m`, `μ`, and `η`. -/
structure ExtendProgCfg where
  /-- Linear pool slope (`poolSize m = poolSlope * m + poolConst`, independent of depth). -/
  poolSlope : ℕ
  /-- Linear pool constant term. -/
  poolConst : ℕ
  /-- Vertex-indexed scratch slope (`vSize n = vSlope * n`, passed through to `Color-Small`). -/
  vSlope : ℕ
  /-- `η²`-indexed scratch slope (`etaSize η = etaSlope * η ^ 2 + etaConst`). -/
  etaSlope : ℕ
  /-- `η²`-indexed scratch constant term. -/
  etaConst : ℕ
  /-- `Sparsify-Types` step constant `K₁`. -/
  K₁ : ℕ
  /-- `Color-Small` step constant `K₂`. -/
  K₂ : ℕ
  /-- Oracle-step constant for the empty-collection (`U = ∅`) early return. -/
  C_empty : ℕ
  /-- Oracle-step overhead constant for the base case (`U ≠ ∅`, `μ ≤ 10 * η`). -/
  C_base : ℕ
  /-- Oracle-step overhead constant absorbed into `m * η ^ 4` in the recursive case. -/
  C_ov : ℕ

/-- Size of the zeroed edge-indexed scratch pool `pool` required by `Extend-Coloring`. -/
def ExtendProgCfg.poolSize (cfg : ExtendProgCfg) (m : ℕ) : ℕ :=
  cfg.poolSlope * m + cfg.poolConst

/-- Size of the zeroed vertex-indexed scratch block `vScr` required by `Extend-Coloring`. -/
def ExtendProgCfg.vSize (cfg : ExtendProgCfg) (n : ℕ) : ℕ :=
  cfg.vSlope * n

/-- Size of the zeroed `η²`-indexed scratch block `etaScr` required by `Extend-Coloring`. -/
def ExtendProgCfg.etaSize (cfg : ExtendProgCfg) (η : ℕ) : ℕ :=
  cfg.etaSlope * η ^ 2 + cfg.etaConst

/-! ### Word-size precondition predicates -/

/-- Word-size bounds required by `Sparsify-Types` beyond `SubColWordOk` and `UFan3WordOk`. -/
structure SparsifyWordOk (w : ℕ) (spCfg : SparsifyProgCfg) (m η eScr etaScr : ℕ) : Prop where
  m_bound : 100 * m + 100 < 2 ^ w
  eta_bound : 10 * η ^ 2 + 100 < 2 ^ w
  eScr_bound : eScr + spCfg.eSize m < 2 ^ w
  etaScr_bound : etaScr + spCfg.etaSize η < 2 ^ w

/-- Word-size bounds required by `Color-Small` beyond `SubColWordOk` and `UFan3WordOk`. -/
structure ColorSmallWordOk (w : ℕ) (csCfg : ColorSmallProgCfg)
    (n m μ eScr vScr cScr : ℕ) : Prop where
  m_bound : 100 * m + 100 < 2 ^ w
  mu_bound : (μ + 1) ^ 2 + 100 < 2 ^ w
  eScr_bound : eScr + csCfg.eSize m < 2 ^ w
  vScr_bound : vScr + csCfg.vSize n < 2 ^ w
  cScr_bound : cScr + csCfg.muSize μ < 2 ^ w

/-- Word-size bounds required by `Extend-Coloring` beyond `SubColWordOk` and `UFan3WordOk`. -/
structure ExtendWordOk (w : ℕ) (extCfg : ExtendProgCfg)
    (n m η ctr pool vScr etaScr : ℕ) : Prop where
  ctr_lt : ctr < 2 ^ w
  m_bound : 100 * m + 100 < 2 ^ w
  eta_bound : (10 * η + 1) ^ 2 + 100 < 2 ^ w
  pool_bound : pool + extCfg.poolSize m < 2 ^ w
  vScr_bound : vScr + extCfg.vSize n < 2 ^ w
  etaScr_bound : etaScr + extCfg.etaSize η < 2 ^ w

/-! ### Logical input bundles -/

/-- Logical input bundle for `sparsifyProgOSpec`. -/
structure SparsifyProgInput where
  cCfg : SubColCfg
  uCfg : UFan3Cfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  U : Finset (UFan3 ℕ ℕ)
  idMap : ℕ → Option (UFan3 ℕ ℕ)
  η : ℕ

/-- Logical input bundle for `colorSmallProgOSpec`. -/
structure ColorSmallProgInput where
  cCfg : SubColCfg
  uCfg : UFan3Cfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  U : Finset (UFan3 ℕ ℕ)
  idMap : ℕ → Option (UFan3 ℕ ℕ)

/-- Logical input bundle for `extendProgOSpec`. -/
structure ExtendProgInput where
  cCfg : SubColCfg
  uCfg : UFan3Cfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  U : Finset (UFan3 ℕ ℕ)
  idMap : ℕ → Option (UFan3 ℕ ℕ)
  η : ℕ

/-! ### Cost bound for `Extend-Coloring` and bridge to Lemma 4.3's real-log bound -/

/-- Depth-indexed oracle-step cost bound of `Extend-Coloring` matching `ExtendDepthPost`:
* `C_empty` when `U = ∅`;
* `C_base + K₂ * (m * μ ^ 2 + 1)` when `U ≠ ∅` and `μ ≤ 10 * η`;
* `max (2 * K₁ + C_ov) (2 * K₂ + C_base) * m * η ^ 4 * (Depth(μ, η) + 1)` when `U ≠ ∅` and
  `μ > 10 * η`. -/
noncomputable def extendCostBound (C_empty C_base C_ov K₁ K₂ m μ η : ℕ) (uEmpty : Bool) : ℕ :=
  if uEmpty then C_empty
  else if μ ≤ 10 * η then C_base + K₂ * (m * μ ^ 2 + 1)
  else max (2 * K₁ + C_ov) (2 * K₂ + C_base) * m * η ^ 4 * (extendDepth μ η + 1)

private theorem log_two_ge_half_prog : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

/-- Bridge from `extendCostBound` to Lemma 4.3's asymptotic oracle-step bound
`C_real * (m * η ^ 4 * (Real.log μ / Real.log η) + 1)`, valid for every separable u-fan collection
`U` and every `η ≥ 10`. -/
theorem extendCostBound_le_real {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {μ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan3 V E)} {η : ℕ}
    {C_empty C_base C_ov K₁ K₂ : ℕ}
    (hU : IsSeparableUFans G μ χ U) (hη : 10 ≤ η) :
    (extendCostBound C_empty C_base C_ov K₁ K₂ G.edges.card μ η (decide (U = ∅)) : ℝ) ≤
      ((max C_empty (max (2 * max (2 * K₁ + C_ov) (2 * K₂ + C_base))
        (20 * K₂ + C_base + 1)) : ℕ) : ℝ) *
        ((G.edges.card : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) + 1) := by
  set K : ℕ := max C_empty (max (2 * max (2 * K₁ + C_ov) (2 * K₂ + C_base))
    (20 * K₂ + C_base + 1))
  have hlogη_pos : 0 < Real.log (η : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < η))
  have hlogμ_nonneg : 0 ≤ Real.log (μ : ℝ) := by
    rcases eq_or_ne μ 0 with rfl | hμ0
    · simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hμ0)
  have hterm_nonneg :
      0 ≤ (G.edges.card : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) := by
    have hq : 0 ≤ Real.log (μ : ℝ) / Real.log (η : ℝ) :=
      div_nonneg hlogμ_nonneg (le_of_lt hlogη_pos)
    positivity
  unfold extendCostBound
  by_cases hUempty : U = ∅
  · simp only [hUempty, decide_true, ↓reduceIte]
    have hCK : (C_empty : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_left C_empty _
    have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    nlinarith
  · simp only [hUempty, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hμ : μ ≤ 10 * η
    · simp only [hμ, ↓reduceIte]
      have hμ2 : 2 ≤ μ := by
        obtain ⟨f, hfU⟩ := Finset.nonempty_iff_ne_empty.mpr hUempty
        have huf := hU.mem_ufan f hfU
        have hc := (EdgeGraph.mem_miss.mp huf.colorCenter_miss).1
        have hl := (EdgeGraph.mem_miss.mp huf.colorLeaf₁_miss).1
        have hne := huf.colorCenter_ne_leaf₁
        omega
      have hη_pos : (0 : ℝ) < (η : ℝ) := by positivity
      have hlogη_le : Real.log (η : ℝ) ≤ (η : ℝ) := by
        have := Real.log_le_sub_one_of_pos hη_pos; linarith
      have hlogμ_ge : (1 : ℝ) / 2 ≤ Real.log (μ : ℝ) :=
        le_trans log_two_ge_half_prog (Real.log_le_log (by norm_num) (by exact_mod_cast hμ2))
      have hquot_ge : (1 / 2 : ℝ) / (η : ℝ) ≤ Real.log (μ : ℝ) / Real.log (η : ℝ) :=
        le_trans (div_le_div_of_nonneg_left (by norm_num) hlogη_pos hlogη_le)
          (div_le_div_of_nonneg_right hlogμ_ge (le_of_lt hlogη_pos))
      have hη_ge10 : (10 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη
      have hμ_le : (μ : ℝ) ≤ 10 * (η : ℝ) := by exact_mod_cast hμ
      have hμ2_le : (μ : ℝ) ^ 2 ≤ 20 * ((η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ))) := by
        have h1 : (μ : ℝ) ^ 2 ≤ 100 * (η : ℝ) ^ 2 := by nlinarith
        have h2 : 100 * (η : ℝ) ^ 2 ≤ 20 * ((η : ℝ) ^ 4 * ((1 / 2 : ℝ) / (η : ℝ))) := by
          have hne : (η : ℝ) ≠ 0 := ne_of_gt hη_pos
          have hsimp : 20 * ((η : ℝ) ^ 4 * ((1 / 2 : ℝ) / (η : ℝ))) = 10 * (η : ℝ) ^ 3 := by
            field_simp [hne]; ring
          rw [hsimp]; nlinarith
        have h3 : 20 * ((η : ℝ) ^ 4 * ((1 / 2 : ℝ) / (η : ℝ))) ≤
            20 * ((η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ))) := by gcongr
        linarith
      have hmμ2 : (G.edges.card : ℝ) * (μ : ℝ) ^ 2 ≤
          20 * ((G.edges.card : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ))) := by
        calc (G.edges.card : ℝ) * (μ : ℝ) ^ 2
            ≤ (G.edges.card : ℝ) * (20 * ((η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)))) :=
              mul_le_mul_of_nonneg_left hμ2_le (Nat.cast_nonneg _)
          _ = 20 * ((G.edges.card : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ))) := by
              ring
      have hK_ge : ((20 * K₂ + C_base + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) (le_max_right C_empty _)
      have hK₂_nonneg : (0 : ℝ) ≤ (K₂ : ℝ) := Nat.cast_nonneg K₂
      have hCb_nonneg : (0 : ℝ) ≤ (C_base : ℝ) := Nat.cast_nonneg C_base
      push_cast at hK_ge ⊢
      nlinarith
    · simp only [hμ, ↓reduceIte]
      push Not at hμ
      have h1_lt : (1 : ℝ) < Real.log (μ : ℝ) / Real.log (η : ℝ) := by
        rw [one_lt_div hlogη_pos]
        exact Real.log_lt_log (by positivity) (by exact_mod_cast (by omega : η < μ))
      have hd_le : (extendDepth μ η : ℝ) + 1 ≤ 2 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) := by
        have := extendDepth_le_log_div (μ := μ) (by omega : 2 ≤ η)
        linarith
      set C := max (2 * K₁ + C_ov) (2 * K₂ + C_base)
      have h2C_le : ((2 * C : ℕ) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_max_right C_empty _)
      have hnonneg : 0 ≤ (C : ℝ) * (G.edges.card : ℝ) * (η : ℝ) ^ 4 := by positivity
      push_cast at h2C_le ⊢
      calc (C : ℝ) * (G.edges.card : ℝ) * (η : ℝ) ^ 4 * ((extendDepth μ η : ℝ) + 1)
          ≤ (C : ℝ) * (G.edges.card : ℝ) * (η : ℝ) ^ 4 *
              (2 * (Real.log (μ : ℝ) / Real.log (η : ℝ))) :=
            mul_le_mul_of_nonneg_left hd_le hnonneg
        _ = (2 * (C : ℝ)) *
              ((G.edges.card : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ))) := by ring
        _ ≤ (K : ℝ) *
              ((G.edges.card : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ))) :=
            mul_le_mul_of_nonneg_right h2C_le hterm_nonneg
        _ ≤ (K : ℝ) *
              ((G.edges.card : ℝ) * (η : ℝ) ^ 4 * (Real.log (μ : ℝ) / Real.log (η : ℝ)) + 1) := by
            have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
            nlinarith

/-! ### 1. Specification of `Sparsify-Types` (Lemma 4.1, Section 5) -/

/-- Uncosted oracle specification of `Sparsify-Types` (`sparsifyProgOSpec` adds the cost bound). -/
def sparsifyProgRawOSpec (w : ℕ) (spCfg : SparsifyProgCfg) :
    OSpec DictState SparsifyProgInput where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (eScr : ℕ) (etaScr : ℕ),
      ⌜args = [cH, uH, x.η, eScr, etaScr] ∧
        CfgMatch x.cCfg x.uCfg ∧
        IsSeparableUFans x.G x.cCfg.μ x.χ x.U ∧
        10 ≤ x.η ∧ 10 * x.η ≤ x.cCfg.μ ∧
        DictTag2Empty ds ∧
        SparsifyWordOk w spCfg x.cCfg.m x.η eScr etaScr⌝ *
      subColoringDS w cH x.cCfg x.G x.χ ds *
      ufan3DS w uH x.uCfg x.G x.U x.idMap ds *
      Assn.free eScr (spCfg.eSize x.cCfg.m) *
      Assn.free etaScr (spCfg.etaSize x.η)
  post := fun x args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (eScr : ℕ) (etaScr : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UFan3 ℕ ℕ)) (idMap' : ℕ → Option (UFan3 ℕ ℕ)),
      ⌜args = [cH, uH, x.η, eScr, etaScr] ∧
        r = 0 ∧
        DictTag2Empty ds' ∧
        DictPreservesMeta ds ds' ∧
        SparsifyPost x.G x.cCfg.μ x.χ x.U x.η
          ⟨χ', U', fun k => colorPairBlock x.cCfg.μ x.η (k.val + 1),
            spCfg.K₁ * (x.cCfg.m * x.η ^ 4 + 1)⟩ spCfg.K₁⌝ *
      subColoringDS w cH x.cCfg x.G χ' ds' *
      ufan3DS w uH x.uCfg x.G U' idMap' ds' *
      Assn.free eScr (spCfg.eSize x.cCfg.m) *
      Assn.free etaScr (spCfg.etaSize x.η)

/-- **Oracle specification of `Sparsify-Types` (Lemma 4.1, Section 5)** against
`Vizing.DS9.rdictOracle w dp isPriv` (for any `dp : RDictProcs` and `isPriv`).

* **Arguments (5 words)**: `[cH, uH, eta, eScr, etaScr]`.
* **Owned before**: `subColoringDS` (holding `G, χ`), `ufan3DS` (holding `G, U`), zeroed edge
  scratch `Assn.free eScr (spCfg.eSize m)`, and zeroed `η²` scratch
  `Assn.free etaScr (spCfg.etaSize η)`.
* **Owned after**: `subColoringDS` (holding `G, χ'`), `ufan3DS` (holding `G, U'`), and both scratch
  blocks restored to all zeros (`Assn.free`).
* **Dictionary keys**: before and after, only tag-`0` (`subColoringDS`) and tag-`1` (`ufan3DS`)
  keys exist among caller tags `{0, 1, 2}` (`DictTag2Empty`), and all tag-`3` metadata keys are
  preserved (`DictPreservesMeta`).
* **Postcondition & cost**: `SparsifyPost` with color sets `fun k => colorPairBlock μ η (k + 1)`
  and step/oracle cost `spCfg.K₁ * (m * η ^ 4 + 1)`. -/
def sparsifyProgOSpec (w : ℕ) (spCfg : SparsifyProgCfg) :
    OSpec DictState SparsifyProgInput :=
  (sparsifyProgRawOSpec w spCfg).withCost fun x _ => spCfg.K₁ * (x.cCfg.m * x.η ^ 4 + 1)

/-! ### 2. Specification of `Color-Small` (Lemma 4.2, Section 6) -/

/-- Uncosted oracle specification of `Color-Small` (`colorSmallProgOSpec` adds the cost bound). -/
def colorSmallProgRawOSpec (w : ℕ) (csCfg : ColorSmallProgCfg) :
    OSpec DictState ColorSmallProgInput where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (eScr : ℕ) (vScr : ℕ) (cScr : ℕ),
      ⌜args = [cH, uH, eScr, vScr, cScr] ∧
        CfgMatch x.cCfg x.uCfg ∧
        IsSeparableUFans x.G x.cCfg.μ x.χ x.U ∧
        DictTag2Empty ds ∧
        ColorSmallWordOk w csCfg x.cCfg.n x.cCfg.m x.cCfg.μ eScr vScr cScr⌝ *
      subColoringDS w cH x.cCfg x.G x.χ ds *
      ufan3DS w uH x.uCfg x.G x.U x.idMap ds *
      Assn.free eScr (csCfg.eSize x.cCfg.m) *
      Assn.free vScr (csCfg.vSize x.cCfg.n) *
      Assn.free cScr (csCfg.muSize x.cCfg.μ)
  post := fun x args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (eScr : ℕ) (vScr : ℕ) (cScr : ℕ)
      (χ' : ℕ → Option ℕ) (idMap' : ℕ → Option (UFan3 ℕ ℕ)),
      ⌜args = [cH, uH, eScr, vScr, cScr] ∧
        r = 0 ∧
        DictTag2Empty ds' ∧
        DictPreservesMeta ds ds' ∧
        ColorSmallPost x.G x.cCfg.μ x.χ x.U
          ⟨χ', csCfg.K₂ * (x.cCfg.m * x.cCfg.μ ^ 2 + 1)⟩ csCfg.K₂⌝ *
      subColoringDS w cH x.cCfg x.G χ' ds' *
      ufan3DS w uH x.uCfg x.G ∅ idMap' ds' *
      Assn.free eScr (csCfg.eSize x.cCfg.m) *
      Assn.free vScr (csCfg.vSize x.cCfg.n) *
      Assn.free cScr (csCfg.muSize x.cCfg.μ)

/-- **Oracle specification of `Color-Small` (Lemma 4.2, Section 6)** against
`Vizing.DS9.rdictOracle w dp isPriv` (for any `dp : RDictProcs` and `isPriv`).

* **Arguments (5 words)**: `[cH, uH, eScr, vScr, cScr]`.
* **Owned before**: `subColoringDS` (holding `G, χ`), `ufan3DS` (holding `G, U`), zeroed edge
  scratch `Assn.free eScr (csCfg.eSize m)`, zeroed vertex scratch
  `Assn.free vScr (csCfg.vSize n)`, and zeroed `μ²` scratch `Assn.free cScr (csCfg.muSize μ)`.
* **Owned after**: `subColoringDS` (holding `G, χ'`), `ufan3DS` (now empty: `U' = ∅`), and all
  three scratch blocks restored to all zeros (`Assn.free`).
* **Dictionary keys**: before, only tag-`0` and tag-`1` keys of the two structures exist among
  caller tags `{0, 1, 2}` (`DictTag2Empty`); after, `U' = ∅` so only tag-`0` keys of `subColoringDS`
  remain (`DictTag2Empty`), and all tag-`3` metadata keys are preserved (`DictPreservesMeta`).
* **Postcondition & cost**: `ColorSmallPost` and oracle cost `csCfg.K₂ * (m * μ ^ 2 + 1)`. -/
def colorSmallProgOSpec (w : ℕ) (csCfg : ColorSmallProgCfg) :
    OSpec DictState ColorSmallProgInput :=
  (colorSmallProgRawOSpec w csCfg).withCost fun x _ => csCfg.K₂ * (x.cCfg.m * x.cCfg.μ ^ 2 + 1)

/-! ### 3. Specification of `Extend-Coloring` (Lemma 4.3, Section 7) -/

/-- Uncosted oracle specification of `Extend-Coloring` (`extendProgOSpec` adds the cost bound). -/
def extendProgRawOSpec (w : ℕ) (extCfg : ExtendProgCfg) :
    OSpec DictState ExtendProgInput where
  pre := fun x args ds =>
    ⨆ (ctr : ℕ) (cH : ℕ) (uH : ℕ) (pool : ℕ) (vScr : ℕ) (etaScr : ℕ),
      ⌜args = [ctr, cH, uH, x.η, pool, vScr, etaScr] ∧
        CfgMatch x.cCfg x.uCfg ∧
        IsSeparableUFans x.G x.cCfg.μ x.χ x.U ∧
        10 ≤ x.η ∧
        2 ^ extendDepth x.cCfg.μ x.η ≤ ctr ∧
        DictTag2Empty ds ∧
        ExtendWordOk w extCfg x.cCfg.n x.cCfg.m x.η ctr pool vScr etaScr⌝ *
      subColoringDS w cH x.cCfg x.G x.χ ds *
      ufan3DS w uH x.uCfg x.G x.U x.idMap ds *
      Assn.free pool (extCfg.poolSize x.cCfg.m) *
      Assn.free vScr (extCfg.vSize x.cCfg.n) *
      Assn.free etaScr (extCfg.etaSize x.η)
  post := fun x args ds r ds' =>
    ⨆ (ctr : ℕ) (cH : ℕ) (uH : ℕ) (pool : ℕ) (vScr : ℕ) (etaScr : ℕ)
      (χ' : ℕ → Option ℕ) (idMap' : ℕ → Option (UFan3 ℕ ℕ)),
      ⌜args = [ctr, cH, uH, x.η, pool, vScr, etaScr] ∧
        r = 0 ∧
        DictTag2Empty ds' ∧
        DictPreservesMeta ds ds' ∧
        ∃ s, ExtendDepthPost x.G x.cCfg.μ x.χ x.U x.η ⟨χ', s⟩ extCfg.K₁ extCfg.K₂⌝ *
      subColoringDS w cH x.cCfg x.G χ' ds' *
      ufan3DS w uH x.uCfg x.G ∅ idMap' ds' *
      Assn.free pool (extCfg.poolSize x.cCfg.m) *
      Assn.free vScr (extCfg.vSize x.cCfg.n) *
      Assn.free etaScr (extCfg.etaSize x.η)

/-- **Oracle specification of `Extend-Coloring` (Lemma 4.3, Section 7)** against
`Vizing.DS9.rdictOracle w dp isPriv` (for any `dp : RDictProcs` and `isPriv`).

* **Arguments (7 words)**: `[ctr, cH, uH, eta, pool, vScr, etaScr]`, where `ctr` (register `0`) is
  the guarded-recursion counter satisfying `2 ^ extendDepth μ η ≤ ctr`.
* **Owned before**: `subColoringDS` (holding `G, χ`), `ufan3DS` (holding `G, U`), zeroed linear
  pool `Assn.free pool (extCfg.poolSize m)`, zeroed vertex scratch
  `Assn.free vScr (extCfg.vSize n)`, and zeroed `η²` scratch
  `Assn.free etaScr (extCfg.etaSize η)`.
* **Owned after**: `subColoringDS` (holding `G, χ'`), `ufan3DS` (now empty: `U' = ∅`), and all
  three scratch blocks restored to all zeros (`Assn.free`).
* **Dictionary keys**: before, only tag-`0` and tag-`1` keys of the two structures exist among
  caller tags `{0, 1, 2}` (`DictTag2Empty`); after, `U' = ∅` so only tag-`0` keys of `subColoringDS`
  remain (`DictTag2Empty`), and all tag-`3` metadata keys are preserved (`DictPreservesMeta`).
* **Postcondition & cost**: `∃ s, ExtendDepthPost` and oracle cost `extendCostBound`, bounded by
  `O(m * η ^ 4 * (Real.log μ / Real.log η) + 1)` via `extendCostBound_le_real`. -/
noncomputable def extendProgOSpec (w : ℕ) (extCfg : ExtendProgCfg) :
    OSpec DictState ExtendProgInput :=
  (extendProgRawOSpec w extCfg).withCost fun x _ =>
    extendCostBound extCfg.C_empty extCfg.C_base extCfg.C_ov extCfg.K₁ extCfg.K₂
      x.cCfg.m x.cCfg.μ x.η (decide (x.U = ∅))

end VizingDet.Prog
