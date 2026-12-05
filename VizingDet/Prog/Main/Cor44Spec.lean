module

public import Vizing.DS9.DictKeys
public import Vizing.DS9.ColoringDef
public import Vizing.Sec10Prog.ExtendToSpec
public import Vizing.Sec10Prog.SubgraphColor
public import VizingDet.Main.Theorem11Rel

/-!
# Shared bounded-dictionary invariant and Corollary 4.4 program interface

Defines the shared-dictionary invariant between phases of the deterministic Vizing algorithm and
the separation-logic interface (`cor44ProgOSpec`, `Cor44ProgMeets`) between the Euler recursion
(`DetEulerColorProg.lean`) and the Corollary 4.4 program (`Cor44LoopProg.lean`):

* **`detDictCleanInv dictH K colorBound keyBound ds`**: the single shared dictionary is open at
  handle `dictH` with capacity `K`, holds no live caller keys (`k.1 % 4 < 3`), and retains its
  configured color bound `ds keyDictColors = colorBound` and key bound `ds keyDictKeys = keyBound`.
  Unlike `Vizing.dictCleanInv` in the package `VizingNearLinear` (which requires both bounds to be
  `none`), this invariant supports `colorBound = some κ` and `keyBound = some B` (see `README.md`,
  "The dictionary"), bridges directly to
  `DS9.dictReadyState .simple`, `DS9.DictColorsFit .simple`, and `DS9.DictKeysFit .simple`, and
  is restored directly by `ds9ClearSpec`.
* **`ColorBoundGe`** and **`KeyBoundGe`**: monotone predicates expressing that any active
  dictionary bound covers a subproblem's palette `κ` or vertex range `4 * n`.
* **`Cor44ProgCfg`**, **`cor44ProgOSpec`**, and **`Cor44ProgMeets`**: deterministic `OMeets`
  specification of Corollary 4.4 on the global-coloring representation (`Vizing.ExtendToInput`),
  extending any partial `(ΔH + 1)`-edge coloring with `1 ≤ λ` and `ΔH * λ ≤ 3 * m'` to a **full**
  `(ΔH + 1)`-edge coloring in at most
  `cfg.C_cor * m' * 2 ^ (cfg.E_exp * Nat.sqrt (Nat.log 2 ΔH)) * Nat.log 2 n` oracle steps
  (matching `VizingDet.detEulerCor44BudgetNat` and `VizingDet.detEulerNodeBudgetNat_step`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.DS9

namespace VizingDet.Prog

/-! ### Bounded shared-dictionary invariant (`detDictCleanInv`) -/

/-- Monotone compatibility of an optional dictionary color bound with palette size `κ`. -/
def ColorBoundGe (colorBound : Option ℕ) (κ : ℕ) : Prop :=
  ∀ κB, colorBound = some κB → κ ≤ κB

/-- Monotone compatibility of an optional dictionary key bound with first-key limit `b`
(typically `4 * n`). -/
def KeyBoundGe (keyBound : Option ℕ) (b : ℕ) : Prop :=
  ∀ B, keyBound = some B → b ≤ B

theorem ColorBoundGe.mono {colorBound : Option ℕ} {κ₁ κ₂ : ℕ} (hle : κ₁ ≤ κ₂)
    (h : ColorBoundGe colorBound κ₂) : ColorBoundGe colorBound κ₁ :=
  fun κB hκB => le_trans hle (h κB hκB)

theorem ColorBoundGe.none (κ : ℕ) : ColorBoundGe none κ :=
  fun _ h => by cases h

theorem ColorBoundGe.some_iff {κB κ : ℕ} : ColorBoundGe (some κB) κ ↔ κ ≤ κB :=
  ⟨fun h => h κB rfl, fun h _ h' => (Option.some.inj h') ▸ h⟩

theorem KeyBoundGe.mono {keyBound : Option ℕ} {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂)
    (h : KeyBoundGe keyBound b₂) : KeyBoundGe keyBound b₁ :=
  fun B hB => le_trans hle (h B hB)

theorem KeyBoundGe.none (b : ℕ) : KeyBoundGe none b :=
  fun _ h => by cases h

theorem KeyBoundGe.some_iff {B b : ℕ} : KeyBoundGe (some B) b ↔ b ≤ B :=
  ⟨fun h => h B rfl, fun h _ h' => (Option.some.inj h') ▸ h⟩

/-- Static shared-dictionary invariant between phases of the deterministic algorithm:
the single dictionary for the run is open at handle `dictH` with capacity `K`, holds no live
caller keys of tags `0`, `1`, or `2`, and has its two bound cells set to `colorBound` and
`keyBound`. -/
def detDictCleanInv (dictH K : ℕ) (colorBound keyBound : Option ℕ) (ds : DS9.DictState) : Prop :=
  ds (3, 0) = some dictH ∧
  ds (3, 1) = some K ∧
  (∀ k : ℕ × ℕ, k.1 % 4 < 3 → ds k = none) ∧
  ds DS9.keyDictColors = colorBound ∧
  ds DS9.keyDictKeys = keyBound

namespace detDictCleanInv

theorem open_eq {dictH K : ℕ} {cb kb : Option ℕ} {ds : DS9.DictState}
    (h : detDictCleanInv dictH K cb kb ds) : ds (3, 0) = some dictH := h.1

theorem cap_eq {dictH K : ℕ} {cb kb : Option ℕ} {ds : DS9.DictState}
    (h : detDictCleanInv dictH K cb kb ds) : ds (3, 1) = some K := h.2.1

theorem caller_empty {dictH K : ℕ} {cb kb : Option ℕ} {ds : DS9.DictState}
    (h : detDictCleanInv dictH K cb kb ds) :
    ∀ k : ℕ × ℕ, k.1 % 4 < 3 → ds k = none := h.2.2.1

theorem colors_eq {dictH K : ℕ} {cb kb : Option ℕ} {ds : DS9.DictState}
    (h : detDictCleanInv dictH K cb kb ds) : ds DS9.keyDictColors = cb := h.2.2.2.1

theorem keys_eq {dictH K : ℕ} {cb kb : Option ℕ} {ds : DS9.DictState}
    (h : detDictCleanInv dictH K cb kb ds) : ds DS9.keyDictKeys = kb := h.2.2.2.2

theorem tag0_empty {dictH K : ℕ} {cb kb : Option ℕ} {ds : DS9.DictState}
    (h : detDictCleanInv dictH K cb kb ds) :
    ∀ k : ℕ × ℕ, k.1 % 4 = 0 → ds k = none :=
  fun k hk => h.caller_empty k (by omega)

theorem tag1_empty {dictH K : ℕ} {cb kb : Option ℕ} {ds : DS9.DictState}
    (h : detDictCleanInv dictH K cb kb ds) :
    ∀ k : ℕ × ℕ, k.1 % 4 = 1 → ds k = none :=
  fun k hk => h.caller_empty k (by omega)

theorem tag2_empty {dictH K : ℕ} {cb kb : Option ℕ} {ds : DS9.DictState}
    (h : detDictCleanInv dictH K cb kb ds) :
    ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k = none :=
  fun k hk => h.caller_empty k (by omega)

/-- Every `detDictCleanInv` state satisfies `DS9.dictReadyState .simple`. -/
theorem to_dictReadyState {dictH K : ℕ} {cb kb : Option ℕ} {ds : DS9.DictState}
    (h : detDictCleanInv dictH K cb kb ds) :
    DS9.dictReadyState .simple dictH K ds :=
  ⟨h.open_eq, h.cap_eq, h.tag0_empty, h.tag1_empty, fun _ => h.tag2_empty⟩

/-- Compatibility with `DS9.DictColorsFit .simple` whenever `ColorBoundGe cb κ`. -/
theorem to_dictColorsFit {dictH K κ : ℕ} {cb kb : Option ℕ} {ds : DS9.DictState}
    (h : detDictCleanInv dictH K cb kb ds) (hκ : ColorBoundGe cb κ) :
    DS9.DictColorsFit .simple κ ds :=
  fun κB hκB => ⟨rfl, hκ κB (h.colors_eq.symm.trans hκB)⟩

/-- Compatibility with `DS9.DictKeysFit .simple` whenever `KeyBoundGe kb (4 * n)`. -/
theorem to_dictKeysFit {dictH K n : ℕ} {cb kb : Option ℕ} {ds : DS9.DictState}
    (h : detDictCleanInv dictH K cb kb ds) (hn : KeyBoundGe kb (4 * n)) :
    DS9.DictKeysFit .simple n ds :=
  fun B hB => ⟨rfl, hn B (h.keys_eq.symm.trans hB)⟩

/-- Immediately after `rdictInit(dictH, K, bWord)` with color bound `cb` and key bound `kb`,
the seeded open state satisfies `detDictCleanInv dictH K cb kb`. -/
theorem of_seed (dictH K bWord : ℕ) (cb kb : Option ℕ) :
    detDictCleanInv dictH K cb kb
      (DS9.dictSeedKeys kb (DS9.dictSeed cb (DS9.dictOpenState dictH K bWord))) :=
  ⟨DS9.dictSeedKeys_handle kb cb dictH K bWord,
   DS9.dictSeedKeys_cap kb cb dictH K bWord,
   fun _ hk => DS9.dictSeedKeys_of_tag_lt_three kb cb dictH K bWord hk,
   DS9.dictSeedKeys_colors kb cb dictH K bWord,
   DS9.dictSeedKeys_keys kb cb dictH K bWord⟩

/-- Reconstruct `detDictCleanInv` from `DS9.dictReadyState .simple` and the bound cells
(for example from `ds9ClearSpec.post`, which gives `dictReadyState` and preserves all keys of
tags other than `0` and `1`). -/
theorem of_dictReadyState {dictH K : ℕ} {cb kb : Option ℕ} {ds : DS9.DictState}
    (hready : DS9.dictReadyState .simple dictH K ds)
    (hcol : ds DS9.keyDictColors = cb)
    (hkeys : ds DS9.keyDictKeys = kb) :
    detDictCleanInv dictH K cb kb ds := by
  refine ⟨hready.1, hready.2.1, fun k hk => ?_, hcol, hkeys⟩
  interval_cases hm : k.1 % 4
  · exact hready.2.2.1 k hm
  · exact hready.2.2.2.1 k hm
  · exact hready.2.2.2.2 rfl k hm

/-- Reconstruct `detDictCleanInv` after `ds9ClearSpec`: from `dictReadyState .simple dictH K ds'`,
preservation of keys with tag `∉ {0, 1}`, and the previous bound cells of `ds`. -/
theorem of_ds9Clear {dictH K : ℕ} {cb kb : Option ℕ} {ds ds' : DS9.DictState}
    (hready : DS9.dictReadyState .simple dictH K ds')
    (hpres : ∀ k : ℕ × ℕ, k.1 % 4 ≠ 0 → k.1 % 4 ≠ 1 → ds' k = ds k)
    (hcol : ds DS9.keyDictColors = cb)
    (hkeys : ds DS9.keyDictKeys = kb) :
    detDictCleanInv dictH K cb kb ds' :=
  of_dictReadyState hready
    ((hpres DS9.keyDictColors (by decide) (by decide)).trans hcol)
    ((hpres DS9.keyDictKeys (by decide) (by decide)).trans hkeys)

end detDictCleanInv

/-! ### Configuration and specification of the Corollary 4.4 program -/

/-- Constant-parameter footprint, dictionary capacity slack, and discrete step-bound constants for
a deterministic Corollary 4.4 WordRAM procedure. All fields are fixed constants independent of
`n`, `m`, `Δ`, `η`. -/
structure Cor44ProgCfg where
  /-- Linear slope of edge-indexed zeroed scratch: `scratchSlope * m' + scratchConst` words. -/
  scratchSlope : ℕ
  /-- Constant term of edge-indexed zeroed scratch. -/
  scratchConst : ℕ
  /-- Number of reusable vertex-indexed zeroed scratch arrays (`vertArrays * n` words). -/
  vertArrays : ℕ
  /-- Additive dictionary capacity slack `c` required by `16 * m' + c ≤ K`. -/
  dictCapConst : ℕ
  /-- Multiplicative step constant `C_cor ≥ 1` in
  `C_cor * m' * 2 ^ (E_exp * Nat.sqrt (Nat.log 2 ΔH)) * Nat.log 2 n`. -/
  C_cor : ℕ
  hC_cor : 1 ≤ C_cor
  /-- Exponent multiplier `E_exp` (`12` under `rdictOracle`, before BST `O(log Δ)` overhead). -/
  E_exp : ℕ
  /-- Word-size headroom constants (`wordN * n + wordM * m + wordConst < 2 ^ w`). -/
  wordN : ℕ
  wordM : ℕ
  wordConst : ℕ

/-- Edge-indexed zeroed scratch words required by Corollary 4.4 on a subgraph with `m'` edges. -/
def Cor44ProgCfg.edgeScratchSize (cfg : Cor44ProgCfg) (m' : ℕ) : ℕ :=
  cfg.scratchSlope * m' + cfg.scratchConst

/-- Vertex-indexed zeroed scratch words required by Corollary 4.4 on an `n`-vertex graph. -/
def Cor44ProgCfg.vertScratchSize (cfg : Cor44ProgCfg) (n : ℕ) : ℕ :=
  cfg.vertArrays * n

/-- Word-size lower bound required by Corollary 4.4. -/
def Cor44ProgCfg.wordBound (cfg : Cor44ProgCfg) (n m : ℕ) : ℕ :=
  cfg.wordN * n + cfg.wordM * m + cfg.wordConst

/-- Pure-`ℕ` step bound of Corollary 4.4 on input `x : ExtendToInput` under configuration `cfg`,
matching `VizingDet.detEulerCor44BudgetNat` and `VizingDet.detEulerNodeBudgetNat_step`. -/
def Cor44ProgCfg.stepBound (cfg : Cor44ProgCfg) (x : ExtendToInput) : ℕ :=
  cfg.C_cor * x.sub.length * 2 ^ (cfg.E_exp * Nat.sqrt (Nat.log 2 x.graph.maxDeg)) * Nat.log 2 x.n

/-- Separation-logic `OSpec` for the deterministic Corollary 4.4 program on the global-coloring
representation (`Vizing.ExtendToInput`), under the bounded shared-dictionary invariant
`detDictCleanInv dictH K colorBound keyBound`.

**Calling convention (10 arguments):**
`cor44P(edges, n, m, sub, m', DeltaH, col, vScr, eScr, dictH)`.

**Precondition:** `H := x.graph` is simple with `3 ≤ ΔH = H.maxDeg`, `col` holds a proper partial
`(ΔH + 1)`-edge coloring of `H` with `1 ≤ |uncolored(H, χ)|` and `ΔH * |uncolored(H, χ)| ≤ 3 * m'`,
the dictionary satisfies `detDictCleanInv dictH K colorBound keyBound ds` with
`16 * m' + cfg.dictCapConst ≤ K`, `ColorBoundGe colorBound (ΔH + 1)`, and
`KeyBoundGe keyBound (4 * n)`, and `vScr`/`eScr` are zeroed scratch arrays of sizes
`cfg.vertScratchSize n` and `cfg.edgeScratchSize m'`.

**Postcondition:** `edges` and `sub` are unchanged; `vScr` and `eScr` are returned zeroed;
`detDictCleanInv dictH K colorBound keyBound ds'` holds; `col'` agrees with `col` outside `sub`
(`AgreeOutsideSub x.sub x.col col'`); and `colOfList x.es.length col'` is a **full**
`(ΔH + 1)`-edge coloring of `H`. -/
def cor44ProgOSpec (cfg : Cor44ProgCfg) (K : ℕ) (colorBound keyBound : Option ℕ) (w : ℕ) :
    OSpec DS9.DictState ExtendToInput where
  pre := fun x args ds =>
    let H := x.graph
    let ΔH := H.maxDeg
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, ΔH, cP, vScrP, eScrP, dictH] ∧
        detDictCleanInv dictH K colorBound keyBound ds ∧
        ColorBoundGe colorBound (ΔH + 1) ∧
        KeyBoundGe keyBound (4 * x.n) ∧
        16 * x.sub.length + cfg.dictCapConst ≤ K ∧
        x.sub.Nodup ∧
        (∀ e ∈ x.sub, e < x.es.length) ∧
        x.col.length = x.es.length ∧
        H.IsSimple ∧
        3 ≤ ΔH ∧
        H.IsPartialColoring (ΔH + 1) (colOfList x.es.length x.col) ∧
        1 ≤ (H.uncolored (colOfList x.es.length x.col)).card ∧
        ΔH * (H.uncolored (colOfList x.es.length x.col)).card ≤ 3 * x.sub.length ∧
        cfg.wordBound x.n x.es.length < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.edgeScratchSize x.sub.length) 0)
  post := fun x args _ _ ds' =>
    let H := x.graph
    let ΔH := H.maxDeg
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, ΔH, cP, vScrP, eScrP, dictH] ∧
        detDictCleanInv dictH K colorBound keyBound ds' ∧
        AgreeOutsideSub x.sub x.col col' ∧
        H.IsFullColoring (ΔH + 1) (colOfList x.es.length col')⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.edgeScratchSize x.sub.length) 0)

/-- Full deterministic oracle specification required of a Corollary 4.4 procedure `cor44P`:
meets `cor44ProgOSpec` within `cfg.stepBound x` steps under oracle `O`. -/
def Cor44ProgMeets (cfg : Cor44ProgCfg) (K : ℕ) (colorBound keyBound : Option ℕ)
    (O : Oracle DS9.DictState) (w : ℕ) (p : Program) (cor44P : ℕ) : Prop :=
  OMeets O w p cor44P
    ((cor44ProgOSpec cfg K colorBound keyBound w).withCost fun x _ => cfg.stepBound x)

/-! ### Preservation of configured dictionary bounds under `rdictOracle` -/

/-- Whenever the shared dictionary is open (`ds (3, 0) ≠ none`), its `keyDictColors` and
`keyDictKeys` cells match `dp.colorBound` and `dp.keyBound`. Preserved by every accepted step of
`rdictModel w dp isPriv`, so any `OMeets` judgment under `rdictOracle w dp isPriv` (including
`Vizing/Sec7Prog/`'s `constructUFansExtend` in `VizingNearLinear`) automatically preserves it. -/
def DictBoundsMatch (dp : RDictProcs) (ds : DictState) : Prop :=
  ds (3, 0) ≠ none → ds keyDictColors = dp.colorBound ∧ ds keyDictKeys = dp.keyBound

theorem detDictCleanInv.boundsMatch {dictH K : ℕ} {dp : RDictProcs} {ds : DictState}
    (h : detDictCleanInv dictH K dp.colorBound dp.keyBound ds) : DictBoundsMatch dp ds :=
  fun _ => ⟨h.colors_eq, h.keys_eq⟩

theorem rdictModel_boundsMatch_preserved {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {ds ds' : DictState} {f : ℕ} {args : List ℕ} {u : ℕ}
    (hstep : rdictModel w dp isPriv ds f args = some (u, ds'))
    (hmatch : DictBoundsMatch dp ds) : DictBoundsMatch dp ds' := by
  unfold rdictModel at hstep
  split_ifs at hstep
  · match args with
    | [D, K, bWord] =>
      dsimp only at hstep
      split_ifs at hstep with hcond
      rcases Option.some.inj hstep with ⟨_, rfl⟩
      intro _
      exact ⟨dictSeedKeys_colors dp.keyBound dp.colorBound D K bWord,
             dictSeedKeys_keys dp.keyBound dp.colorBound D K bWord⟩
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hstep
  · match args with
    | [D, k1, k2] =>
      dsimp only at hstep
      split_ifs at hstep with hcond
      cases hval : ds (k1, k2) with
      | none =>
        rw [hval] at hstep
        rcases Option.some.inj hstep with ⟨_, rfl⟩
        exact hmatch
      | some v =>
        rw [hval] at hstep
        dsimp only at hstep
        split_ifs at hstep with hv
        rcases Option.some.inj hstep with ⟨_, rfl⟩
        exact hmatch
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hstep
  · match args with
    | [D, k1, k2, v] =>
      dsimp only at hstep
      cases hD : ds (3, 0) with
      | none => rw [hD] at hstep; cases hstep
      | some D' =>
        rw [hD] at hstep
        cases hK : ds (3, 1) with
        | none => rw [hK] at hstep; cases hstep
        | some K =>
          rw [hK] at hstep
          dsimp only at hstep
          split_ifs at hstep with hcond
          rcases Option.some.inj hstep with ⟨_, rfl⟩
          have htag : k1 % 4 < 3 := hcond.2.1
          have hneC : keyDictColors ≠ (k1, k2) := fun h => by
            have h1 := congrArg Prod.fst h; simp only [keyDictColors] at h1; omega
          have hneK : keyDictKeys ≠ (k1, k2) := fun h => by
            have h1 := congrArg Prod.fst h; simp only [keyDictKeys] at h1; omega
          have hopen : ds (3, 0) ≠ none := by rw [hD]; simp
          intro _
          rw [Function.update_of_ne hneC, Function.update_of_ne hneK]
          exact hmatch hopen
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hstep
  · match args with
    | [D, k1, k2] =>
      dsimp only at hstep
      split_ifs at hstep with hcond
      rcases Option.some.inj hstep with ⟨_, rfl⟩
      have htag : k1 % 4 < 3 := hcond.2.1
      have hneC : keyDictColors ≠ (k1, k2) := fun h => by
        have h1 := congrArg Prod.fst h; simp only [keyDictColors] at h1; omega
      have hneK : keyDictKeys ≠ (k1, k2) := fun h => by
        have h1 := congrArg Prod.fst h; simp only [keyDictKeys] at h1; omega
      have hopen : ds (3, 0) ≠ none := by rw [hcond.1]; simp
      intro _
      rw [Function.update_of_ne hneC, Function.update_of_ne hneK]
      exact hmatch hopen
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hstep
  · match args with
    | [D] =>
      dsimp only at hstep
      split_ifs at hstep with hcond
      rcases Option.some.inj hstep with ⟨_, rfl⟩
      intro hopen
      exact absurd rfl hopen
    | [] | _ :: _ :: _ => cases hstep

theorem rdictModel_runSeq_boundsMatch {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {ops : List (ℕ × List ℕ)} {ds ds' : DictState}
    (hseq : (rdictModel w dp isPriv).runSeq ds ops = some ds')
    (hmatch : DictBoundsMatch dp ds) : DictBoundsMatch dp ds' := by
  induction ops generalizing ds with
  | nil =>
    simp only [DictModel.runSeq, Option.some.injEq] at hseq
    subst hseq
    exact hmatch
  | cons op rest ih =>
    simp only [DictModel.runSeq] at hseq
    cases hstep : rdictModel w dp isPriv ds op.1 op.2 with
    | none => rw [hstep] at hseq; cases hseq
    | some res =>
      rw [hstep] at hseq
      exact ih hseq (rdictModel_boundsMatch_preserved hstep hmatch)

/-- Any `OMeets` judgment under `rdictOracle w dp isPriv` automatically preserves
`DictBoundsMatch dp`. -/
theorem OMeets.rdictOracle_preserves_bounds {α : Type*} {w : ℕ} {dp : RDictProcs}
    {isPriv : ℕ → Bool} {p : Program} {f : ℕ} {S : OSpec DictState α}
    (hM : OMeets (rdictOracle w dp isPriv) w p f S) :
    OMeets (rdictOracle w dp isPriv) w p f
      ⟨fun x args ds => ⌜DictBoundsMatch dp ds⌝ * S.pre x args ds,
       fun x args ds v ds' => ⌜DictBoundsMatch dp ds'⌝ * S.post x args ds v ds'⟩ := by
  unfold OMeets at hM ⊢
  cases hO : (rdictOracle w dp isPriv).call f with
  | some fn =>
    simp only [hO] at hM ⊢
    have hfn : fn = fun ds args => rdictModel w dp isPriv ds f args := by
      unfold rdictOracle Oracle.ofModel at hO
      dsimp only at hO
      split_ifs at hO
      exact (Option.some.inj hO).symm
    intro x args ds h hf c hpre hdisj hok mem hin hmem hargs
    obtain ⟨hm, hpre'⟩ := Assn.pure_mul_apply.mp hpre
    obtain ⟨u, ds', hstep, hu, h', c', hpost, hdisj', hin', hok', hc'⟩ :=
      hM x args ds h hf c hpre' hdisj hok mem hin hmem hargs
    have hm' : DictBoundsMatch dp ds' :=
      rdictModel_boundsMatch_preserved (hfn ▸ hstep) hm
    refine ⟨u, ds', hstep, hu, h', c', ?_, hdisj', hin', hok', hc'⟩
    rw [mul_assoc]
    exact Assn.pure_mul_apply.mpr ⟨hm', hpost⟩
  | none =>
    simp only [hO] at hM ⊢
    obtain ⟨body, hproc, htri⟩ := hM
    refine ⟨body, hproc, fun x args ds₀ st ds ω h hf c hpre hdisj hin hok hmem => ?_⟩
    obtain ⟨⟨hρ, hds⟩, hpre₁⟩ := Assn.pure_mul_apply.mp hpre
    subst hds
    obtain ⟨hm, hpre'⟩ := Assn.pure_mul_apply.mp hpre₁
    have hpre0 : (⌜st.regs = argRegs args ∧ ds = ds⌝ * S.pre x args ds) h c :=
      Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, hpre'⟩
    obtain ⟨o, st', ds', k, h', c', hrun, hpost, hdisj', hin', hok', hk⟩ :=
      htri x args ds st ds ω h hf c hpre0 hdisj hin hok hmem
    obtain ⟨ops, hacc, _⟩ := runsO_ofModel_to_withLog hrun []
    have hm' : DictBoundsMatch dp ds' := rdictModel_runSeq_boundsMatch hacc hm
    refine ⟨o, st', ds', k, h', c', hrun, ?_, hdisj', hin', hok', hk⟩
    rw [mul_assoc]
    exact Assn.pure_mul_apply.mpr ⟨hm', hpost⟩

end VizingDet.Prog
