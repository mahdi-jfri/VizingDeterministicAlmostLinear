module

public import VizingDet.Prog.ColorSmall.Loop
public import VizingDet.Prog.Specs

/-!
# Adapter connecting `Color-Small` to `colorSmallProgOSpec` (`VizingDet/Prog/Specs.lean`)

Fixes the concrete configuration `colorSmallProgCfg : ColorSmallProgCfg` matching the scratch
requirements of `colorSmallCore` (`eSize m = 3m + 13`, `vSize n = n`, `muSize μ = (μ + 1)²`,
`K₂ = 6020`) and proves that the thin entry wrapper `colorSmallEntry` meets
`colorSmallProgOSpec w colorSmallProgCfg` against `rdictOracle w dp isPriv` for every
`dp : RDictProcs` (any optional color bound and key bound) and every `isPriv : ℕ → Bool`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Concrete `ColorSmallProgCfg` configuration -/

/-- Concrete `Color-Small` configuration matching `colorSmallCore`:
* `eSize m = 3 * m + 13 = colorSmallLocalScratch m` (`idBuf[m] + phiH[2m+2] + recBuf[9] + outBuf[2]`);
* `vSize n = n` (`inPhi[n]`);
* `muSize μ = (μ + 1) ^ 2 ≥ μ * μ` (`cntBuf[μ²]`, plus `2μ + 1` unused zeroed tail words);
* `K₂ = colorSmallCoreCost + 20 = 6020`. -/
def colorSmallProgCfg : ColorSmallProgCfg where
  eSlope := 3
  eConst := 13
  vSlope := 1
  muSlope := 1
  muConst := 0
  K₂ := colorSmallCoreCost + 20

private theorem colorSmallProgCfg_eSize (m : ℕ) :
    colorSmallProgCfg.eSize m = colorSmallLocalScratch m := rfl

private theorem colorSmallProgCfg_vSize (n : ℕ) :
    colorSmallProgCfg.vSize n = n := by
  simp [ColorSmallProgCfg.vSize, colorSmallProgCfg]

private theorem free_split_colorSmallMu (cScr μ : ℕ) :
    Assn.free cScr (colorSmallProgCfg.muSize μ) =
      Assn.free cScr (μ * μ) * Assn.free (cScr + μ * μ) (2 * μ + 1) := by
  have hlen : colorSmallProgCfg.muSize μ = μ * μ + (2 * μ + 1) := by
    simp only [ColorSmallProgCfg.muSize, colorSmallProgCfg]
    ring
  rw [hlen, Assn.free_add]
  rfl

/-! ### Entry procedure matching `colorSmallProgOSpec` -/

/-- Entry wrapper adapting `colorSmallCore`'s argument order `[cH, uH, inPhi, cntBuf, locBuf]` to
`colorSmallProgOSpec`'s argument order `[cH, uH, eScr, vScr, cScr]`. -/
wram_def colorSmallEntry (fCore : ℕ) (cH, uH, eScr, vScr, cScr) {
  d := fCore(cH, uH, vScr, cScr, eScr)
  return 0
}

/-- `colorSmallEntry` meets the shared oracle specification `colorSmallProgOSpec w colorSmallProgCfg`
against `rdictOracle w dp isPriv`, uniformly for every `dp : RDictProcs` and `isPriv : ℕ → Bool`. -/
theorem colorSmallEntry_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCore : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (colorSmallEntry fCore))
    (isPriv : ℕ → Bool)
    (hCore : OMeets (rdictOracle w dp isPriv) w p fCore
      ((colorSmallCoreSpec w).withCost fun x _ => colorSmallCoreCost * (x.1.m * x.1.μ ^ 2 + 1))) :
    OMeets (rdictOracle w dp isPriv) w p f (colorSmallProgOSpec w colorSmallProgCfg) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  dsimp only [colorSmallProgOSpec]
  sep_enter x with hCfg hU hTag2 hW
  sep_words
  obtain ⟨hnEq, hmEq, hμEq, hdh, hdk⟩ := hCfg
  have hχ : x.G.IsPartialColoring x.cCfg.μ x.χ := by assumption
  have hG_edges_card : x.G.edges.card = x.cCfg.m := by
    have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
    rw [hE, Finset.card_range]
  have hμsq_lt : x.cCfg.μ * x.cCfg.μ < 2 ^ w := by
    have hmu := hW.mu_bound
    wr_nlinarith
  -- Adapt scratch assertions to `colorSmallCoreSpec`
  sep_apply (show Assn.free eScr (colorSmallProgCfg.eSize x.cCfg.m) =
      Assn.free eScr (colorSmallLocalScratch x.cCfg.m) from
    congrArg (Assn.free eScr) (colorSmallProgCfg_eSize x.cCfg.m))
  sep_apply (show Assn.free vScr (colorSmallProgCfg.vSize x.cCfg.n) =
      Assn.free vScr x.cCfg.n from
    congrArg (Assn.free vScr) (colorSmallProgCfg_vSize x.cCfg.n))
  sep_apply (show Assn.free cScr (colorSmallProgCfg.muSize x.cCfg.μ) ≤
      Assn.free cScr (x.cCfg.μ * x.cCfg.μ) *
      Assn.free (cScr + x.cCfg.μ * x.cCfg.μ) (2 * x.cCfg.μ + 1) * Assn.gc from
    (free_split_colorSmallMu cScr x.cCfg.μ) ▸ Assn.le_mul_gc _)
  -- Call `colorSmallCore(cH, uH, vScr, cScr, eScr)`
  sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap) with hex20 _ _ hpres _
  -- Restore scratch assertions to `colorSmallProgOSpec`
  sep_apply (show Assn.free eScr (colorSmallLocalScratch x.cCfg.m) =
      Assn.free eScr (colorSmallProgCfg.eSize x.cCfg.m) from
    congrArg (Assn.free eScr) (colorSmallProgCfg_eSize x.cCfg.m).symm)
  sep_apply (show Assn.free vScr x.cCfg.n =
      Assn.free vScr (colorSmallProgCfg.vSize x.cCfg.n) from
    congrArg (Assn.free vScr) (colorSmallProgCfg_vSize x.cCfg.n).symm)
  sep_apply (show Assn.free cScr (x.cCfg.μ * x.cCfg.μ) *
      Assn.free (cScr + x.cCfg.μ * x.cCfg.μ) (2 * x.cCfg.μ + 1) ≤
      Assn.free cScr (colorSmallProgCfg.muSize x.cCfg.μ) * Assn.gc from
    (free_split_colorSmallMu cScr x.cCfg.μ).symm ▸ Assn.le_mul_gc _)
  -- Derive `DictTag2Empty ds'`, `DictPreservesMeta ds ds'`, `ColorSmallPost`, and credit slack
  have hTag2' : DictTag2Empty ds_1 := fun k hk =>
    (hpres k (by wr_omega)).trans (hTag2 k hk)
  have hMeta : DictPreservesMeta ds ds_1 := fun k hk =>
    hpres k (by wr_omega)
  have hPost : ColorSmallPost x.G x.cCfg.μ x.χ x.U
      ⟨χ', colorSmallProgCfg.K₂ * (x.cCfg.m * x.cCfg.μ ^ 2 + 1)⟩ colorSmallProgCfg.K₂ := by
    obtain ⟨S, hS_sub, hS_ext, hS20⟩ := hex20
    exact ⟨⟨S, hS_sub, hS_ext, by wr_omega⟩, by rw [hG_edges_card]⟩
  have hcr : colorSmallCoreCost * (x.cCfg.m * x.cCfg.μ ^ 2 + 1) + 20 ≤
      colorSmallProgCfg.K₂ * (x.cCfg.m * x.cCfg.μ ^ 2 + 1) := by
    dsimp only [colorSmallProgCfg]
    wr_nlinarith
  sep_step

end VizingDet.Prog
