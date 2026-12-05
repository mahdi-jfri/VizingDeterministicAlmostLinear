module

public import Vizing.DS9.ColoringDef
public import Vizing.DS9.ColoringSet
public import Vizing.DS9.UCompDef

/-!
# Section 8 subgraph edge-coloring data structure (`SubColoringDS`)

Defines the lean edge-coloring data structure for Sections 5 to 7 (`ds.tex`, "Implementing an Edge
Coloring"), without the sets `miss_χ(u) ∩ C[deg(u) + 1]` and `χ^{-1}(c)` that `Sparsify-Types`,
`Color-Small`, and `Extend-Coloring` never read:

* `SubColCfg`: fixed-size memory layout (7-word header `[n, m, μ, uArr, vArr, phiArr, dictH]`,
  length-`m` arrays `uArr`, `vArr`, `phiArr`, and shared dictionary handle `dictH` with ghost
  capacity `dictK ≥ 16 * m`). Uses `O(m)` space (zero `O(n)` or `O(μ)` arrays) and supports any
  edge count `m` and palette size `μ` without requiring `deg(u) + 1 ≤ μ`.
* `SubDictColorsFit μ ds`: compatibility with `RDictProcs.colorBound` (`∀ κB, ds keyDictColors =
  some κB → μ ≤ κB`), working uniformly for any `dp.colorBound` (`none` or `some κB`).
* `SubDictKeysFit n ds`: compatibility with `RDictProcs.keyBound` (`∀ B, ds keyDictKeys =
  some B → 4 * n ≤ B`), working uniformly for any `dp.keyBound` (`none` or `some B`).
* `SubColGraphInv`, `SubColStateInv`, `SubColWordOk`, and `SubColRaw`.
* `subColoringDS w cH cfg G χ ds`: single-`iSup` separation-logic assertion owning the header and
  edge arrays, with `Affine`, `AtomWords`, `subColoringDS_eq`, `subColoringDS_intro`, and
  `subColoringDS_of_preservesNonPsi`.
* `SubColCfg.ofScratch` and `free_split_subCol`: contiguous `3 * m + 7`-word layout.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9

namespace VizingDet.Sec8

/-! ### Configuration, header, and compatibility predicates -/

/-- Memory layout configuration of `SubColoringDS` for a subgraph with `m` edges numbered
`0, …, m - 1`, vertices `< n`, and colors `1, …, μ`. -/
structure SubColCfg where
  n : ℕ
  m : ℕ
  μ : ℕ
  uArr : ℕ
  vArr : ℕ
  phiArr : ℕ
  dictH : ℕ
  /-- Capacity `K` of the shared dynamic dictionary (`ds (3, 1) = some dictK`, ghost field not
  stored in the 7-word RAM header). -/
  dictK : ℕ

/-- The 7-word header stored at `cH .. cH + 6`. -/
def SubColCfg.header (cfg : SubColCfg) : List ℕ :=
  [cfg.n, cfg.m, cfg.μ, cfg.uArr, cfg.vArr, cfg.phiArr, cfg.dictH]

@[simp, sep_len] theorem SubColCfg.header_length (cfg : SubColCfg) :
    cfg.header.length = 7 := rfl

/-- Contiguous `3 * m + 7`-word layout starting at `base` (`cH = base`). -/
def SubColCfg.ofScratch (n m μ dictH dictK base : ℕ) : SubColCfg where
  n := n
  m := m
  μ := μ
  uArr := base + 7
  vArr := base + 7 + m
  phiArr := base + 7 + 2 * m
  dictH := dictH
  dictK := dictK

/-- Split a contiguous `3 * m + 7`-word zeroed block at `base` into the header and the three
edge arrays of `SubColCfg.ofScratch`. -/
theorem free_split_subCol (n m μ dictH dictK base : ℕ) :
    let cfg := SubColCfg.ofScratch n m μ dictH dictK base
    Assn.free base (3 * m + 7) =
      Assn.free base 7 * Assn.free cfg.uArr m * Assn.free cfg.vArr m * Assn.free cfg.phiArr m := by
  dsimp only [SubColCfg.ofScratch]
  have h1 : 3 * m + 7 = 7 + (m + (m + m)) := by omega
  rw [h1, Assn.free_add, Assn.free_add, Assn.free_add]
  have ha1 : base + 7 + m + m = base + 7 + 2 * m := by omega
  rw [ha1]
  simp only [Assn.free, mul_assoc]

/-- Compatibility of the optional dictionary color bound `keyDictColors` with palette size `μ`:
whenever the dictionary enforces a color bound `κB`, every color in `1, …, μ` fits (`μ ≤ κB`). -/
def SubDictColorsFit (μ : ℕ) (ds : DictState) : Prop :=
  ∀ κB, ds keyDictColors = some κB → μ ≤ κB

theorem subDictColorsFit_of_none {μ : ℕ} {ds : DictState}
    (h : ds keyDictColors = none) : SubDictColorsFit μ ds :=
  fun _ hsome => by rw [h] at hsome; cases hsome

theorem SubDictColorsFit.colorInRange_of_le {μ : ℕ} {ds : DictState}
    (h : SubDictColorsFit μ ds) {c : ℕ} (hc : c ≤ μ) : ColorInRange ds c :=
  fun κB hκB => le_trans hc (h κB hκB)

theorem SubDictColorsFit.of_eq_colors {μ : ℕ} {ds ds' : DictState}
    (heq : ds' keyDictColors = ds keyDictColors) (h : SubDictColorsFit μ ds) :
    SubDictColorsFit μ ds' :=
  fun κB hκB => h κB (heq ▸ hκB)

theorem SubDictColorsFit.update_of_tag_lt_three {μ : ℕ} {ds : DictState}
    (h : SubDictColorsFit μ ds) {k : ℕ × ℕ} (hk : k.1 % 4 < 3) (v : Option ℕ) :
    SubDictColorsFit μ (Function.update ds k v) := by
  have hne : keyDictColors ≠ k := fun heq => by subst heq; simp [keyDictColors] at hk
  exact h.of_eq_colors (Function.update_of_ne hne v ds)

theorem SubDictColorsFit.of_preservesNonPhi {μ : ℕ} {ds ds' : DictState}
    (hpres : DictPreservesNonPhi ds ds') (h : SubDictColorsFit μ ds) :
    SubDictColorsFit μ ds' :=
  h.of_eq_colors hpres.eq_dictColors

theorem SubDictColorsFit.of_preservesNonPsi {μ : ℕ} {ds ds' : DictState}
    (hpres : DictPreservesNonPsi ds ds') (h : SubDictColorsFit μ ds) :
    SubDictColorsFit μ ds' :=
  h.of_eq_colors (hpres keyDictColors (by decide)).symm

/-- Compatibility of the optional dictionary key bound `keyDictKeys` with vertex count `n`:
whenever the dictionary enforces a strict upper bound `B` on the first key part `k1`, every key
`4 * u + t` with `u < n` and `t < 4` fits (`4 * n ≤ B`). -/
def SubDictKeysFit (n : ℕ) (ds : DictState) : Prop :=
  ∀ B, ds keyDictKeys = some B → 4 * n ≤ B

theorem subDictKeysFit_of_none {n : ℕ} {ds : DictState}
    (h : ds keyDictKeys = none) : SubDictKeysFit n ds :=
  fun _ hsome => by rw [h] at hsome; cases hsome

theorem subDictKeysFit_of_clean {n D K : ℕ} {ds : DictState}
    (h : dictCleanState D K ds) : SubDictKeysFit n ds :=
  subDictKeysFit_of_none h.keys_none

theorem subDictKeysFit_of_dictKeysFit {mode : PaletteMode} {n : ℕ} {ds : DictState}
    (h : DictKeysFit mode n ds) : SubDictKeysFit n ds :=
  fun B hB => (h B hB).2

theorem SubDictKeysFit.keyInRange_of_lt {n : ℕ} {ds : DictState}
    (h : SubDictKeysFit n ds) {u t : ℕ} (hu : u < n) (ht : t < 4) :
    KeyInRange ds (4 * u + t) :=
  fun B hB => by have := h B hB; omega

theorem SubDictKeysFit.keyInRange_four_mul {n : ℕ} {ds : DictState}
    (h : SubDictKeysFit n ds) {u : ℕ} (hu : u < n) :
    KeyInRange ds (4 * u) :=
  h.keyInRange_of_lt hu (t := 0) (by omega)

theorem SubDictKeysFit.keyInRange_psi {n : ℕ} {ds : DictState}
    (h : SubDictKeysFit n ds) {u : ℕ} (hu : u < n) :
    KeyInRange ds (4 * u + 1) :=
  h.keyInRange_of_lt hu (t := 1) (by omega)

theorem SubDictKeysFit.of_eq_keys {n : ℕ} {ds ds' : DictState}
    (heq : ds' keyDictKeys = ds keyDictKeys) (h : SubDictKeysFit n ds) :
    SubDictKeysFit n ds' :=
  fun B hB => h B (heq ▸ hB)

theorem SubDictKeysFit.update_of_tag_lt_three {n : ℕ} {ds : DictState}
    (h : SubDictKeysFit n ds) {k : ℕ × ℕ} (hk : k.1 % 4 < 3) (v : Option ℕ) :
    SubDictKeysFit n (Function.update ds k v) := by
  have hne : keyDictKeys ≠ k := fun heq => by subst heq; simp [keyDictKeys] at hk
  exact h.of_eq_keys (Function.update_of_ne hne v ds)

theorem SubDictKeysFit.of_preservesNonPhi {n : ℕ} {ds ds' : DictState}
    (hpres : DictPreservesNonPhi ds ds') (h : SubDictKeysFit n ds) :
    SubDictKeysFit n ds' :=
  h.of_eq_keys hpres.eq_dictKeys

theorem SubDictKeysFit.of_preservesNonPsi {n : ℕ} {ds ds' : DictState}
    (hpres : DictPreservesNonPsi ds ds') (h : SubDictKeysFit n ds) :
    SubDictKeysFit n ds' :=
  h.of_eq_keys (hpres keyDictKeys (by decide)).symm

/-- Dictionary precondition/postcondition for `subColInit` / `subColClear`: open at `(D, K)` with
no live tag-`0` (`φ'`) keys. -/
def subColReadyState (D K : ℕ) (ds : DictState) : Prop :=
  ds (3, 0) = some D ∧ ds (3, 1) = some K ∧ ∀ k : ℕ × ℕ, k.1 % 4 = 0 → ds k = none

/-! ### Graph, state, and word-size invariants -/

/-- Graph-part invariant of `SubColoringDS` (unchanged by edge recolorings). -/
structure SubColGraphInv (cfg : SubColCfg) (G : EdgeGraph ℕ ℕ) (uL vL : List ℕ) : Prop where
  edges_eq : G.edges = Finset.range cfg.m
  uL_len : uL.length = cfg.m
  vL_len : vL.length = cfg.m
  ends_eq : ∀ e < cfg.m,
    uL.getD e 0 < cfg.n ∧ vL.getD e 0 < cfg.n ∧ G.ends e = s(uL.getD e 0, vL.getD e 0)

theorem SubColGraphInv.ends_lt {cfg : SubColCfg} {G : EdgeGraph ℕ ℕ} {uL vL : List ℕ}
    (hG : SubColGraphInv cfg G uL vL) :
    ∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cfg.n := by
  intro e he x hx
  have he_lt : e < cfg.m := Finset.mem_range.mp (hG.edges_eq ▸ he)
  obtain ⟨hu, hv, hend⟩ := hG.ends_eq e he_lt
  rw [hend, Sym2.mem_iff] at hx
  rcases hx with rfl | rfl <;> assumption

/-- Coloring-part invariant of `SubColoringDS` (updated by edge recolorings). -/
structure SubColStateInv (cfg : SubColCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (phiL : List ℕ) (ds : DictState) : Prop where
  proper : G.IsPartialColoring cfg.μ χ
  phiL_len : phiL.length = cfg.m
  phiL_eq : ∀ e < cfg.m, phiL.getD e 0 = (χ e).getD 0
  phiDict : PhiDictInv G χ ds
  dictOpen : ds (3, 0) = some cfg.dictH
  dictCap : ds (3, 1) = some cfg.dictK
  dictCap_ge : 16 * cfg.m ≤ cfg.dictK
  dictColorsFit : SubDictColorsFit cfg.μ ds
  dictKeysFit : SubDictKeysFit cfg.n ds

/-- Word-size bounds for `SubColoringDS`: ensures every vertex key `4 * u + 1`, edge index `e + 1`,
color `c ≤ μ`, dictionary handle, and array address fits in `w`-bit machine words. -/
structure SubColWordOk (w : ℕ) (cfg : SubColCfg) : Prop where
  key_lt : 4 * cfg.n + 1 < 2 ^ w
  m_lt : cfg.m + 1 < 2 ^ w
  μ_lt : cfg.μ + 1 < 2 ^ w
  dictH_lt : cfg.dictH < 2 ^ w
  uArr_bound : cfg.uArr + cfg.m ≤ 2 ^ w
  vArr_bound : cfg.vArr + cfg.m ≤ 2 ^ w
  phiArr_bound : cfg.phiArr + cfg.m ≤ 2 ^ w

/-! ### Separation-logic assertion `subColoringDS` -/

/-- Bundled existential lists for `subColoringDS`, avoiding nested `iSup` blowups in `sep`
tactics. -/
structure SubColRaw where
  uL : List ℕ
  vL : List ℕ
  phiL : List ℕ

/-- Separation-logic assertion owning the header and edge arrays of `SubColoringDS` at `cH`,
representing the partial `μ`-coloring `χ` of subgraph `G` against shared dictionary state `ds`. -/
def subColoringDS (w cH : ℕ) (cfg : SubColCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (ds : DictState) : Assn :=
  ⨆ (raw : SubColRaw),
    ⌜SubColGraphInv cfg G raw.uL raw.vL ∧
      SubColStateInv cfg G χ raw.phiL ds ∧
      SubColWordOk w cfg⌝ *
    Assn.list cH cfg.header *
    Assn.list cfg.uArr raw.uL *
    Assn.list cfg.vArr raw.vL *
    Assn.list cfg.phiArr raw.phiL

/-- Expanded form of `subColoringDS` exposing the three arrays `uL`, `vL`, `phiL`. -/
theorem subColoringDS_eq (w cH : ℕ) (cfg : SubColCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (ds : DictState) :
    subColoringDS w cH cfg G χ ds =
      ⨆ (uL : List ℕ) (vL : List ℕ) (phiL : List ℕ),
        ⌜SubColGraphInv cfg G uL vL ∧
          SubColStateInv cfg G χ phiL ds ∧
          SubColWordOk w cfg⌝ *
        Assn.list cH cfg.header *
        Assn.list cfg.uArr uL *
        Assn.list cfg.vArr vL *
        Assn.list cfg.phiArr phiL := by
  apply le_antisymm
  · unfold subColoringDS
    refine Assn.iSup_le_iff'.mpr fun raw => ?_
    exact Assn.le_iSup_of raw.uL (Assn.le_iSup_of raw.vL (Assn.le_iSup_of raw.phiL le_rfl))
  · refine Assn.iSup_le_iff'.mpr fun uL => Assn.iSup_le_iff'.mpr fun vL =>
      Assn.iSup_le_iff'.mpr fun phiL => ?_
    exact Assn.le_iSup_of ⟨uL, vL, phiL⟩ le_rfl

/-- Introduce `subColoringDS` from its header, arrays, and invariants. -/
theorem subColoringDS_intro {w cH : ℕ} {cfg : SubColCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds : DictState} {uL vL phiL : List ℕ}
    (hG : SubColGraphInv cfg G uL vL) (hS : SubColStateInv cfg G χ phiL ds)
    (hW : SubColWordOk w cfg) :
    Assn.list cH cfg.header *
      Assn.list cfg.uArr uL *
      Assn.list cfg.vArr vL *
      Assn.list cfg.phiArr phiL ≤
    subColoringDS w cH cfg G χ ds * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of ⟨uL, vL, phiL⟩ le_rfl)
  rw [Assn.pure_of_holds ⟨hG, hS, hW⟩, one_mul]

theorem noDebt_subColoringDS (w cH : ℕ) (cfg : SubColCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (ds : DictState) : Assn.NoDebt (subColoringDS w cH cfg G χ ds) :=
  Assn.noDebt_iSup fun _ =>
    ((((Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)

instance Affine.subColoringDS {w cH : ℕ} {cfg : SubColCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds : DictState} : Affine (subColoringDS w cH cfg G χ ds) :=
  ⟨noDebt_subColoringDS w cH cfg G χ ds⟩

theorem WordFact.subColoringDS {w cH : ℕ} {cfg : SubColCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds : DictState} :
    WordFact w (subColoringDS w cH cfg G χ ds)
      (G.edges = Finset.range cfg.m ∧
       G.IsPartialColoring cfg.μ χ ∧
       SubColWordOk w cfg ∧
       PhiDictInv G χ ds ∧
       ds (3, 0) = some cfg.dictH ∧
       ds (3, 1) = some cfg.dictK ∧
       16 * cfg.m ≤ cfg.dictK ∧
       SubDictColorsFit cfg.μ ds ∧
       SubDictKeysFit cfg.n ds ∧
       (∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cfg.n) ∧
       cH + 7 ≤ 2 ^ w) := by
  refine WordFact.iSup fun raw => ?_
  have hwf :=
    ((((WordFact.pure (w := w)
        (SubColGraphInv cfg G raw.uL raw.vL ∧
         SubColStateInv cfg G χ raw.phiL ds ∧
         SubColWordOk w cfg)).mul
      (WordFact.list cH cfg.header)).mul
      (WordFact.list cfg.uArr raw.uL)).mul
      (WordFact.list cfg.vArr raw.vL)).mul
      (WordFact.list cfg.phiArr raw.phiL)
  refine hwf.mono ?_
  rintro ⟨⟨⟨⟨⟨hG, hS, hW⟩, hHdrEnd, _⟩, -⟩, -⟩, -⟩
  have h7 : cH + 7 ≤ 2 ^ w := hHdrEnd (by simp [SubColCfg.header])
  exact ⟨hG.edges_eq, hS.proper, hW, hS.phiDict, hS.dictOpen, hS.dictCap,
    hS.dictCap_ge, hS.dictColorsFit, hS.dictKeysFit, hG.ends_lt, h7⟩

instance AtomWords.subColoringDS {w cH : ℕ} {cfg : SubColCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds : DictState} :
    AtomWords w (subColoringDS w cH cfg G χ ds)
      (G.edges = Finset.range cfg.m ∧
       G.IsPartialColoring cfg.μ χ ∧
       SubColWordOk w cfg ∧
       PhiDictInv G χ ds ∧
       ds (3, 0) = some cfg.dictH ∧
       ds (3, 1) = some cfg.dictK ∧
       16 * cfg.m ≤ cfg.dictK ∧
       SubDictColorsFit cfg.μ ds ∧
       SubDictKeysFit cfg.n ds ∧
       (∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < cfg.n) ∧
       cH + 7 ≤ 2 ^ w) :=
  ⟨WordFact.subColoringDS⟩

/-- Updating dictionary keys outside `tag = 0` (`φ'`) (in particular, `ψ` keys of tag `1`)
preserves `subColoringDS`. -/
theorem subColoringDS_of_preservesNonPsi {w cH : ℕ} {cfg : SubColCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {ds ds' : DictState} (hpres : DictPreservesNonPsi ds ds') :
    subColoringDS w cH cfg G χ ds ≤ subColoringDS w cH cfg G χ ds' * Assn.gc := by
  rw [subColoringDS_eq]
  refine Assn.iSup_le_iff'.mpr fun uL => Assn.iSup_le_iff'.mpr fun vL =>
    Assn.iSup_le_iff'.mpr fun phiL => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨hG, hS, hW⟩ => ?_
  have hS' : SubColStateInv cfg G χ phiL ds' :=
    { hS with
      phiDict := hpres.preserves_phiDict hS.phiDict
      dictOpen := (hpres (3, 0) (by decide)).symm.trans hS.dictOpen
      dictCap := (hpres (3, 1) (by decide)).symm.trans hS.dictCap
      dictColorsFit := hS.dictColorsFit.of_preservesNonPsi hpres
      dictKeysFit := hS.dictKeysFit.of_preservesNonPsi hpres }
  simpa only [mul_assoc] using subColoringDS_intro (w := w) (cH := cH) hG hS' hW

/-! ### Live tag-0 bound for `SubColoringDS` -/

/-- Any dictionary state whose live tag-`0` keys all come from endpoints of edges `e < m` colored
under `χTarget` has at most `2 * m ≤ dictK / 8` live tag-`0` keys after inserting `(keyPhi x c, e)`
when `e < m`, `x ∈ G.ends e`, and `χTarget e = some c`. -/
theorem subCol_liveTag0_after_insert {cfg : SubColCfg} {G : EdgeGraph ℕ ℕ}
    {χTarget : ℕ → Option ℕ} {uL vL : List ℕ} {ds : DictState}
    (hG : SubColGraphInv cfg G uL vL) (hCap : 16 * cfg.m ≤ cfg.dictK)
    {e x c : ℕ} (he : e < cfg.m) (hx : x ∈ G.ends e) (hχe : χTarget e = some c)
    (hdom : ∀ u c', ds (keyPhi u c') ≠ none →
      ∃ e' < cfg.m, u ∈ G.ends e' ∧ χTarget e' = some c') :
    LiveTagCardLe (Function.update ds (keyPhi x c) (some e)) 0 (cfg.dictK / 8) := by
  have h2m : 2 * cfg.m ≤ cfg.dictK / 8 := by omega
  refine liveTagCardLe_mono h2m ?_
  refine liveTagCardLe_tag0_of_edges (G := G) (m := cfg.m) (uL := uL) (vL := vL) (χ := χTarget)
    (fun j hj => (hG.ends_eq j hj).2.2) fun u c' hne => ?_
  by_cases hk : keyPhi u c' = keyPhi x c
  · obtain ⟨rfl, rfl⟩ := keyPhi_inj hk
    exact ⟨e, he, hx, hχe⟩
  · rw [Function.update_of_ne hk] at hne
    exact hdom u c' hne

end VizingDet.Sec8
