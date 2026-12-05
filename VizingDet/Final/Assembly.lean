module

public import VizingDet.Final.Guarded

/-!
# Final assembly of Theorem 1.1 (`VizingDet.theorem_1_1 : DeterministicEdgeColoringStatement`)

Assembles the 22-module deterministic guarded recursive WordRAM program `detVizingProgram`
(`VizingDet/Final/Program.lean`) and its static guardedness / call-closure / placement certificates
(`VizingDet/Final/Guarded.lean`) into an unconditional proof of **Theorem 1.1**
(*Vizing's Theorem in Deterministic Almost-Linear Time*, S. Assadi, S. Behnezhad,
S. Bhattacharya, M. Costa, S. Solomon, and T. Zhang, arXiv:2510.12619v2):
there is a single deterministic (`Program.IsDeterministic`), non-recursive
(`Program.IsNonRecursive`) WordRAM program running at word size `linearWordSize c input`
(`O(n + m)` space) that computes a `(Δ + 1)`-edge coloring of every simple undirected graph on
`n` vertices with `m` edges and maximum degree `Δ` in
`O(m · 2 ^ (14 · ⌊√⌊log₂ Δ⌋⌋) · ⌊log₂ n⌋ + 1)` steps.

## Components and files
* **Top-level driver, Euler partition recursion, and derecursion (Section 4.1):**
  `VizingDet/Prog/Main/DetMainProg.lean`, `DetEulerColorProg.lean`, `DetEulerTop.lean`,
  `VizingDet/Final/DerecDet.lean`, `VizingDet/Final/Theorem11OfCallees.lean`
  (models in `VizingDet/Main/Theorem11Rel.lean`, `Theorem11.lean`, `Arith.lean`).
* **Corollary 4.4 loop:** `VizingDet/Prog/Main/Cor44LoopProg.lean`, `Cor44CufPhase.lean`,
  `Cor44ExtPhase.lean`, `EtaProg.lean` (models in `VizingDet/Main/Cor44Rel.lean`, `Cor44.lean`).
* **Lemma 4.3 (`Extend-Coloring`, Section 7):** `VizingDet/Prog/Extend/Module.lean` and
  `ExtendProg.lean` (models in `VizingDet/Main/Extend.lean`, `Subproblem.lean`, `Depth.lean`).
* **Lemma 4.1 (`Sparsify-Types`, Section 5):** `VizingDet/Prog/Sparsify/Bundle.lean` and
  `Main.lean` (models in `VizingDet/Amplify/Sparsify.lean`, `Batch.lean`, `Relabel.lean`).
* **Lemma 4.2 (`Color-Small`, Section 6):** `VizingDet/Prog/ColorSmall/Module.lean`,
  `Adapter.lean`, and `Loop.lean` (models in `VizingDet/ColorSmall/Main.lean`, `Model.lean`).
* **Lemma 3.3 (`Construct-U-Fans`):** `VizingDet/Prog/Main/DetSec7Bridge.lean` linking
  deterministic `Vizing/Sec7Prog/` and `Vizing/DS9/` (omitting randomized sampling modules).
* **Section 8 data structures & deterministic AVL dictionary:** `VizingDet/Sec8/Bundle.lean`,
  `VizingDet/DS/Dict/Module.lean`, `VizingDet/DS/BST/Module.lean`.

Main exports:
* `VizingDet.mkDetTheorem11Bundle`: polymorphic assembly of `DetTheorem11OfExtend`, keeping
  `detVizingProgram` and `detVizingIdx` unexpanded during elaboration and kernel checking.
* `VizingDet.detTheorem11Bundle`: complete `DetTheorem11OfExtend` bundle for `detVizingProgram`.
* `VizingDet.theorem_1_1 : DeterministicEdgeColoringStatement`: unconditional Theorem 1.1.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open Vizing Vizing.DS9 Vizing.Sec7Prog VizingDet VizingDet.Prog VizingDet.Sec8 VizingDet.Dict

namespace VizingDet

/-- Polymorphic assembly of `DetTheorem11OfExtend` over abstract `(cProg, p, idx)`, discharging
`hExtend` from `extendMod_omeets`, `sparsify_placed_ospec`, and `colorSmall_placed_ospec` without
unfolding `detVizingProgram`, `detVizingIdx`, or `detVizingCProg`. -/
def mkDetTheorem11Bundle (cProg : ℕ) (p : Program) (idx : String → ℕ)
    (hdet : p.IsDeterministic)
    (hguarded : p.IsGuarded)
    (hidx0 : idx "detVizingMain" = 0)
    (hmainMod : (detVizingMainMod detVizingMainCfg cProg "rdictInit").Placed p idx)
    (hlog2Mod : log2WordMod.Placed p idx)
    (hinitMod : initRangeMod.Placed p idx)
    (heulerMod : (detEulerColorMod "cor44Prog").Placed p idx)
    (hwoMod : writeOutputMod.Placed p idx)
    (hsec10Mod : sec10BaseMod.Placed p idx)
    (hgraphMod : graphMod.Placed p idx)
    (harrayMod : arrayMod.Placed p idx)
    (hcor44Mod : (cor44Mod detVizingExtCfg).Placed p idx)
    (hsec7 : DetSec7Placed p idx)
    (hsec8Mod : sec8Mod.Placed p idx)
    (hdictMod : detDictMod.Placed p idx)
    (hhash_nonDict : ∀ name ∈ detTheorem11NonDictNames, (rdictProcsOfIdx idx).isHash (idx name) = false)
    (hhash_cor44 : ∀ name ∈ cor44ModNames, (rdictProcsOfIdx idx).isHash (idx name) = false)
    (hhash_sec8 : ∀ name ∈ linkNames sec8CoreMods, (rdictProcsOfIdx idx).isHash (idx name) = false)
    (hNoClear : ∀ g, p.Reaches 0 g → g ≠ idx "rdictClear")
    (hcProg_lin : detVizingMainCfg.detMainLinearWordC ≤ cProg)
    (hcProg_derec : derecDetMinC p ≤ cProg)
    (hExtP : ∀ cb kb, ExtendPlaced (detDictRDictProcs idx cb kb) "sparsifyTypes" "colorSmallEntry" p idx)
    (hSpP : ∀ cb kb, SparsifyPlaced (detDictRDictProcs idx cb kb) p idx)
    (hCsP : ∀ cb kb, ColorSmallPlaced (detDictRDictProcs idx cb kb) p idx) :
    DetTheorem11OfExtend where
  extCfg := detVizingExtCfg
  cProg := cProg
  p := p
  idx := idx
  hdet := hdet
  hguarded := hguarded
  hidx0 := hidx0
  hmainMod := hmainMod
  hlog2Mod := hlog2Mod
  hinitMod := hinitMod
  heulerMod := heulerMod
  hwoMod := hwoMod
  hsec10Mod := hsec10Mod
  hgraphMod := hgraphMod
  harrayMod := harrayMod
  hcor44Mod := hcor44Mod
  hsec7 := hsec7
  hsec8Mod := hsec8Mod
  hdictMod := hdictMod
  hhash_nonDict := hhash_nonDict
  hhash_cor44 := hhash_cor44
  hhash_sec8 := hhash_sec8
  hNoClear := hNoClear
  hcProg_lin := hcProg_lin
  hcProg_derec := hcProg_derec
  hExtend := fun x => by
    have hwb : detVizingMainCfg.wordBound x.n x.es.length < 2 ^ linearWordSize cProg x.enc :=
      detVizingMainCfg.detMainLinearWordC_bounds hcProg_lin x.n x.es
    have hw : 15 < 2 ^ linearWordSize cProg x.enc := by
      have h4096 : 4096 ≤ detVizingMainCfg.wordBound x.n x.es.length := by
        unfold DetMainCfg.wordBound
        exact le_trans (le_max_right _ _) (le_max_left _ _)
      omega
    let cb := some (x.G.maxDegree + 1)
    let kb := some (4 * x.n)
    let isPriv := (⟨cor44ProgCfg sec7ConstructUFansProgCfg detVizingExtCfg⟩ : DetMainCfg).detMainIsPriv x.n x.es.length
    exact extendMod_omeets hw (hExtP cb kb) isPriv
      (sparsify_placed_ospec hw (hSpP cb kb) isPriv)
      (colorSmall_placed_ospec hw (hCsP cb kb) isPriv)

/-- Complete `DetTheorem11OfExtend` bundle for the 22-module deterministic program
`detVizingProgram` (`VizingDet/Final/Program.lean`, `VizingDet/Final/Guarded.lean`). -/
def detTheorem11Bundle : DetTheorem11OfExtend :=
  mkDetTheorem11Bundle detVizingCProg detVizingProgram detVizingIdx
    detVizingProgram_isDeterministic
    detVizingProgram_isGuarded
    detVizingProgram_idx0
    detVizingProgram_mainPlaced
    detVizingProgram_log2Placed
    detVizingProgram_initPlaced
    detVizingProgram_eulerPlaced
    detVizingProgram_woPlaced
    detVizingProgram_sec10Placed
    detVizingProgram_graphPlaced
    detVizingProgram_arrayPlaced
    detVizingProgram_cor44Placed
    detVizingProgram_sec7Placed
    detVizingProgram_sec8ModPlaced
    detVizingProgram_dictPlaced
    detVizingProgram_notHash_nonDict
    detVizingProgram_notHash_cor44
    detVizingProgram_notHash_sec8
    detVizingProgram_closed_and_noClear.2
    detVizingCProg_ge_lin
    detVizingCProg_ge_derec
    detVizingProgram_extendPlaced
    detVizingProgram_sparsifyPlaced
    detVizingProgram_colorSmallPlaced

/-- **Theorem 1.1** (*Vizing's Theorem in Deterministic Almost-Linear Time*, S. Assadi,
S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon, and T. Zhang, arXiv:2510.12619v2, Section 1):
there is a single deterministic (`Program.IsDeterministic`), non-recursive
(`Program.IsNonRecursive`) WordRAM program (`WordRAM.Derec.compileHost detVizingProgram`,
built from 22 deterministic modules in `VizingDet/Final/Program.lean`) running at word size
`linearWordSize (detVizingCProg + 1) input` (`O(n + m)` space) that, on every simple undirected
graph `G` on `n` vertices with `m` edges and maximum degree `Δ`, halts with a `(Δ + 1)`-edge
coloring of `G` within `K · (m · 2 ^ (14 · ⌊√⌊log₂ Δ⌋⌋) · ⌊log₂ n⌋ + 1)` steps.

Assembled via `theorem_1_1_of_extend` (`VizingDet/Final/Theorem11OfCallees.lean`) from:
* Euler partition & top-level driver (`VizingDet/Prog/Main/DetMainProg.lean`,
  `DetEulerColorProg.lean`, `DetEulerTop.lean`, `VizingDet/Final/DerecDet.lean`);
* Corollary 4.4 (`VizingDet/Prog/Main/Cor44LoopProg.lean`, `Cor44CufPhase.lean`,
  `Cor44ExtPhase.lean`, `EtaProg.lean`);
* Lemma 4.3 `Extend-Coloring` (`VizingDet/Prog/Extend/Module.lean`), Lemma 4.1 `Sparsify-Types`
  (`VizingDet/Prog/Sparsify/Bundle.lean`), Lemma 4.2 `Color-Small`
  (`VizingDet/Prog/ColorSmall/Module.lean`);
* Lemma 3.3 `Construct-U-Fans` (`VizingDet/Prog/Main/DetSec7Bridge.lean`), Section 8 data
  structures (`VizingDet/Sec8/Bundle.lean`), and deterministic AVL dictionary
  (`VizingDet/DS/Dict/Module.lean`, `VizingDet/DS/BST/Module.lean`). -/
theorem theorem_1_1 : DeterministicEdgeColoringStatement :=
  theorem_1_1_of_extend detTheorem11Bundle

end VizingDet
