module

public import VizingDet.Sec8.SubAltPathFlip
public import VizingDet.Sec8.UFan3Update

/-!
# Section 8 `Flip-Path` (Algorithm 1) on `SubColoringDS * UFan3DS`

Implements and verifies **Algorithm 1 (`Flip(P)`)** (`prelim.tex`, Section 3.4; `ds.tex`,
Section 8.1) on `SubColoringDS * UFan3DS` in `O(|P| + 1)` oracle steps and dictionary calls:

* `flipPath3 (fAltFlip fSwapColors) (cH, uH, x0, a, b, outBuf)`: flips the maximal
  `{a, b}`-alternating path `P = G.maxAltPath cCfg.μ χ a b x0` starting at `x0` (zero scratch
  memory) and updates `UFan3DS` at both endpoints `{x0, y}` — including the `|P| = 0` (`y = x0`)
  case where up to two u-fans at `x0` swap `a ↔ b` simultaneously — in `950 * |P| + 1680` oracle
  steps (`O(|P| + 1)` dictionary calls). Matches `VizingDet.flip` (`VizingDet/Coloring/Flip.lean`)
  verbatim.
* `flipPathBuf3 (fAltFlipBuf fSwapColors) (cH, uH, x0, y, buf, len, a, b)`: buffered variant for a
  pre-traversed maximal `{a, b}`-alternating path `P` with endpoints `x0, y` stored in
  `buf[0 .. len - 1]`, in `950 * |P| + 1200` oracle steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9

namespace VizingDet.Sec8

/-! ### Pure composition lemmas linking `u3SwapColorsAt` to `VizingDet.flipCollection` -/

private theorem flipCollection_eq_swap_self (a b x0 : ℕ) (U : Finset (UFan3 ℕ ℕ)) :
    flipCollection a b x0 x0 U = U.image (fun f => f.swapColorAt x0 a b) := by
  ext g; simp [flipCollection, flipUFan3]

private theorem flipCollection_eq_swap_two {a b x0 y : ℕ} (hne : y ≠ x0)
    (U : Finset (UFan3 ℕ ℕ)) :
    flipCollection a b x0 y U =
      (U.image (fun f => f.swapColorAt x0 a b)).image (fun f => f.swapColorAt y a b) := by
  rw [Finset.image_image]
  ext g
  simp [flipCollection, flipUFan3, hne.symm]

private theorem map_flipUFan3_self (a b x0 : ℕ) (idMap : ℕ → Option (UFan3 ℕ ℕ)) :
    (fun id => (idMap id).map (flipUFan3 a b x0 x0)) =
      (fun id => (idMap id).map (fun f => f.swapColorAt x0 a b)) := by
  funext id; cases idMap id <;> simp [flipUFan3]

private theorem map_flipUFan3_two {a b x0 y : ℕ} (hne : y ≠ x0)
    (idMap : ℕ → Option (UFan3 ℕ ℕ)) :
    (fun id => (idMap id).map (flipUFan3 a b x0 y)) =
      (fun id => ((idMap id).map (fun f => f.swapColorAt x0 a b)).map
        (fun f => f.swapColorAt y a b)) := by
  funext id
  cases idMap id <;> simp [flipUFan3, hne.symm]

/-! ### `flipPath3`: Algorithm 1 (`Flip`) with zero scratch memory -/

/-- **Algorithm 1 (`Flip`)** on `SubColoringDS * UFan3DS`: flips the maximal `{a, b}`-alternating
path `P` starting at `x0`, writes `(y, |P|)` to `outBuf[0..1]`, updates `UFan3DS` at `{x0, y}`,
and returns `y`, in `O(|P| + 1)` oracle time and dictionary calls. -/
wram_def flipPath3 (fAltFlip fSwapColors : ℕ) (cH, uH, x0, a, b, outBuf) {
  y := fAltFlip(cH, x0, a, b, outBuf)
  r := fSwapColors(uH, x0, a, b)
  if y == x0 {
    return y
  }
  r := fSwapColors(uH, y, a, b)
  return y
}

/-- Specification of `flipPath3`: updates `(subColoringDS, ufan3DS)` from `(χ, U)` to
`VizingDet.flip χ U a b x0 y P` where `P = G.maxAltPath cCfg.μ χ a b x0` and
`y = G.maxAltPathEnd cCfg.μ χ a b x0`, preserves all dictionary keys with tags outside `{0, 1}`,
writes `(y, |P|)` to `outBuf[0..1]`, and returns `y`. -/
def flipPath3Spec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, x0, a, b, v0, v1) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, x0, a, b, outBuf] ∧
        uCfg.n = cCfg.n ∧ uCfg.m = cCfg.m ∧ uCfg.μ = cCfg.μ ∧
        uCfg.dictH = cCfg.dictH ∧ uCfg.dictK = cCfg.dictK ∧
        x0 < cCfg.n ∧ 1 ≤ a ∧ a ≤ cCfg.μ ∧ 1 ≤ b ∧ b ≤ cCfg.μ ∧ a ≠ b ∧
        (a ∈ G.miss cCfg.μ χ x0 ∨ b ∈ G.miss cCfg.μ χ x0)⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      (outBuf ↦ v0) * (outBuf + 1 ↦ v1)
  post := fun (cCfg, uCfg, G, χ, U, idMap, x0, a, b, _, _) args ds y ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (outBuf : ℕ),
      let P := G.maxAltPath cCfg.μ χ a b x0
      let res := VizingDet.flip χ U a b x0 y P
      ⌜args = [cH, uH, x0, a, b, outBuf] ∧
        y = G.maxAltPathEnd cCfg.μ χ a b x0 ∧
        y < cCfg.n ∧
        (∀ k : ℕ × ℕ, k.1 % 4 ≠ 0 → k.1 % 4 ≠ 1 → ds' k = ds k)⌝ *
      subColoringDS w cH cCfg G res.1 ds' *
      ufan3DS w uH uCfg G res.2 (fun id => (idMap id).map (flipUFan3 a b x0 y)) ds' *
      (outBuf ↦ y) * (outBuf + 1 ↦ P.length)

theorem flipPath3_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fAltFlip fSwapColors : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (flipPath3 fAltFlip fSwapColors))
    (isPriv : ℕ → Bool)
    (hAltFlip : OMeets (rdictOracle w dp isPriv) w p fAltFlip
      ((subAltPathFlipSpec w).withCost fun x _ =>
        let (cfg, G, χ, x0, a, b, _, _) := x
        950 * (G.maxAltPath cfg.μ χ a b x0).length + 650))
    (hSwapColors : OMeets (rdictOracle w dp isPriv) w p fSwapColors
      ((u3SwapColorsAtSpec w).withCost fun _ _ => 480)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((flipPath3Spec w).withCost fun x _ =>
        let (cCfg, _, G, χ, _, _, x0, a, b, _, _) := x
        950 * (G.maxAltPath cCfg.μ χ a b x0).length + 1680) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, x0, a, b, v0, v1⟩ with
    hnEq hmEq hμEq hDEq hKEq hx0 ha1 ha2 hb1 hb2 hab hmiss
  sep_words
  -- Step 1: flip the maximal `{a, b}`-alternating path in `SubColoringDS`
  sep_step from (cCfg, G, χ, x0, a, b, v0, v1)
  have hy_eq : y = G.maxAltPathEnd cCfg.μ χ a b x0 := by assumption
  have hy_lt : y < cCfg.n := by
    have hlt : G.maxAltPathEnd cCfg.μ χ a b x0 < cCfg.n := by assumption
    omega
  have hpres_phi : DictPreservesNonPhi ds ds_1 := by assumption
  -- Lift `ufan3DS` across `DictPreservesNonPhi`
  sep_apply ufan3DS_of_preservesNonPhi hpres_phi
  -- Step 2: swap `a ↔ b` in `UFan3DS` at `x0`
  have hx0_u : x0 < uCfg.n := hnEq ▸ hx0
  have ha2_u : a ≤ uCfg.μ := hμEq ▸ ha2
  have hb2_u : b ≤ uCfg.μ := hμEq ▸ hb2
  sep_step from (uCfg, G, U, idMap) with hpres_psi1
  sep_step
  · -- `y == x0`: single endpoint!
    rcases hcond.symm with rfl
    sep_apply subColoringDS_of_preservesNonPsi hpres_psi1
    rw [← flipCollection_eq_swap_self a b x0 U, ← map_flipUFan3_self a b x0 idMap]
    sep_run
    intro k hk0 hk1
    rw [← hpres_psi1 k hk1, ← hpres_phi k hk0]
  · -- `y ≠ x0`: swap `a ↔ b` at `y` as well
    sep_step
    have hy_u : y < uCfg.n := hnEq ▸ hy_lt
    sep_step from (uCfg, G, U.image (·.swapColorAt x0 a b),
      fun id => (idMap id).map (·.swapColorAt x0 a b)) with hpres_psi2
    have hpres_psi : DictPreservesNonPsi ds_1 ds_3 := hpres_psi1.trans hpres_psi2
    sep_apply subColoringDS_of_preservesNonPsi hpres_psi
    rw [← flipCollection_eq_swap_two hcond U, ← map_flipUFan3_two hcond idMap]
    sep_run
    intro k hk0 hk1
    rw [← hpres_psi2 k hk1, ← hpres_psi1 k hk1, ← hpres_phi k hk0]

/-! ### `flipPathBuf3`: buffered Algorithm 1 for a pre-traversed path `P` -/

/-- Buffered **Algorithm 1 (`Flip`)** on `SubColoringDS * UFan3DS`: flips a pre-traversed maximal
`{a, b}`-alternating path `P` with endpoints `x0, y` stored in `buf[0 .. len - 1]`, and updates
`UFan3DS` at `{x0, y}`, in `O(|P| + 1)` oracle time and dictionary calls. -/
wram_def flipPathBuf3 (fAltFlipBuf fSwapColors : ℕ) (cH, uH, x0, y, buf, len, a, b) {
  r := fAltFlipBuf(cH, buf, len, a, b)
  r := fSwapColors(uH, x0, a, b)
  if y == x0 {
    return 0
  }
  r := fSwapColors(uH, y, a, b)
  return 0
}

/-- Specification of `flipPathBuf3`: updates `(subColoringDS, ufan3DS)` from `(χ, U)` to
`VizingDet.flip χ U a b x0 y P` for a pre-traversed maximal `{a, b}`-alternating path `P` with
endpoints `x0, y`, preserving all dictionary keys with tags outside `{0, 1}`. -/
def flipPathBuf3Spec (w : ℕ) :
    OSpec DictState (SubColCfg × UFan3Cfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, bufL, P, x0, y, a, b) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (buf : ℕ),
      ⌜args = [cH, uH, x0, y, buf, P.length, a, b] ∧
        uCfg.n = cCfg.n ∧ uCfg.m = cCfg.m ∧ uCfg.μ = cCfg.μ ∧
        uCfg.dictH = cCfg.dictH ∧ uCfg.dictK = cCfg.dictK ∧
        x0 < cCfg.n ∧ y < cCfg.n ∧
        1 ≤ a ∧ a ≤ cCfg.μ ∧ 1 ≤ b ∧ b ≤ cCfg.μ ∧ a ≠ b ∧
        G.IsMaxAltPathFrom cCfg.μ χ a b x0 y P ∧
        P.length ≤ bufL.length ∧ bufL.take P.length = P⌝ *
      subColoringDS w cH cCfg G χ ds *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list buf bufL
  post := fun (cCfg, uCfg, G, χ, U, idMap, bufL, P, x0, y, a, b) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (buf : ℕ),
      let res := VizingDet.flip χ U a b x0 y P
      ⌜args = [cH, uH, x0, y, buf, P.length, a, b] ∧
        r = 0 ∧
        (∀ k : ℕ × ℕ, k.1 % 4 ≠ 0 → k.1 % 4 ≠ 1 → ds' k = ds k)⌝ *
      subColoringDS w cH cCfg G res.1 ds' *
      ufan3DS w uH uCfg G res.2 (fun id => (idMap id).map (flipUFan3 a b x0 y)) ds' *
      Assn.list buf bufL

theorem flipPathBuf3_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fAltFlipBuf fSwapColors : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (flipPathBuf3 fAltFlipBuf fSwapColors))
    (isPriv : ℕ → Bool)
    (hAltFlipBuf : OMeets (rdictOracle w dp isPriv) w p fAltFlipBuf
      ((subAltPathFlipBufSpec w).withCost fun x _ => 950 * x.2.2.2.2.1.length + 180))
    (hSwapColors : OMeets (rdictOracle w dp isPriv) w p fSwapColors
      ((u3SwapColorsAtSpec w).withCost fun _ _ => 480)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((flipPathBuf3Spec w).withCost fun x _ => 950 * x.2.2.2.2.2.2.2.1.length + 1200) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, bufL, P, x0, y, a, b⟩ with
    hnEq hmEq hμEq hDEq hKEq hx0 hy ha1 ha2 hb1 hb2 hab hP hlen htake
  sep_words
  have hP_max : G.IsMaxAltPath cCfg.μ χ a b P := ⟨x0, y, hP⟩
  sep_step from (cCfg, G, χ, bufL, P, a, b) with hpres_phi
  sep_apply ufan3DS_of_preservesNonPhi hpres_phi
  have hx0_u : x0 < uCfg.n := hnEq ▸ hx0
  have ha2_u : a ≤ uCfg.μ := hμEq ▸ ha2
  have hb2_u : b ≤ uCfg.μ := hμEq ▸ hb2
  sep_step from (uCfg, G, U, idMap) with hpres_psi1
  sep_step
  · rcases hcond.symm with rfl
    sep_apply subColoringDS_of_preservesNonPsi hpres_psi1
    rw [← flipCollection_eq_swap_self a b x0 U, ← map_flipUFan3_self a b x0 idMap]
    sep_run
    intro k hk0 hk1
    rw [← hpres_psi1 k hk1, ← hpres_phi k hk0]
  · sep_step
    have hy_u : y < uCfg.n := hnEq ▸ hy
    sep_step from (uCfg, G, U.image (·.swapColorAt x0 a b),
      fun id => (idMap id).map (·.swapColorAt x0 a b)) with hpres_psi2
    have hpres_psi : DictPreservesNonPsi ds_1 ds_3 := hpres_psi1.trans hpres_psi2
    sep_apply subColoringDS_of_preservesNonPsi hpres_psi
    rw [← flipCollection_eq_swap_two hcond U, ← map_flipUFan3_two hcond idMap]
    sep_run
    intro k hk0 hk1
    rw [← hpres_psi2 k hk1, ← hpres_psi1 k hk1, ← hpres_phi k hk0]

end VizingDet.Sec8
