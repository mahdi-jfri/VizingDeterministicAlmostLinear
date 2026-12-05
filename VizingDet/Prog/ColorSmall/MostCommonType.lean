module

public import VizingDet.ColorSmall.Basic
public import VizingDet.Sec8.UFan3Ops
import Mathlib.Tactic.Ring

/-!
# Finding a most common u-fan type in `O(|U| + 1)` time (Item 1 of `Color-Small`)

Implements and verifies the deterministic most-common-type subroutine of `Color-Small` (Section 6,
`colorsmall.tex:15`) on `UFan3DS` in `O(|U| + 1)` time (no `Θ(μ)`, `Θ(μ²)`, or `Θ(n)` scans), using
a pre-zeroed `μ * μ`-word counter array `cntBuf` that is zeroed back on touched entries after use:

* `canonPair`, `typeCode`, `slotCode`, `prefixTypeCnt`: canonical encoding of unordered color pairs
  `{cu, cv} ⊆ [1, μ]` into `[0, μ * μ)` and prefix counts over a duplicate-free list `l` of live
  slot IDs (`l.toFinset = ufan3IdSet uCfg.m idMap`).
* `csTypeCode (cu, cv, mu)` (`MeetsPriv`, cost `30`): computes `typeCode mu cu cv`.
* `csCountTypes (fReadRec fTypeCode) (uH, idBuf, sz, cntBuf, mu, recBuf, outBuf)` (`MeetsPriv`,
  cost `260 * |U| + 60`): scans `idBuf[0 .. sz - 1]`, tallies type counts in `cntBuf`, writes a
  most common pair `(bestA, bestB)` into `outBuf[0..1]`, and returns its count.
* `csZeroTypeCounts (fReadRec fTypeCode) (uH, idBuf, sz, cntBuf, mu, recBuf)` (`MeetsPriv`,
  cost `230 * |U| + 40`): scans `idBuf[0 .. sz - 1]` and resets every touched entry of `cntBuf` to
  `0`, returning `Assn.free cntBuf (μ * μ)`.
* `csMostCommonType (fCountTypes fZeroCounts) (uH, idBuf, sz, cntBuf, mu, recBuf, outBuf)`
  (`MeetsPriv`, cost `490 * |U| + 140`): combines the two passes, returning `IsMostCommonType U bestA bestB`
  with `Assn.free cntBuf (μ * μ)` restored.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9 VizingDet.Sec8

namespace VizingDet.Prog

/-! ### Canonical pair encoding and prefix count lemmas -/

/-- Canonical ordered representation of a pair of colors `(cu, cv)`. -/
def canonPair (cu cv : ℕ) : ℕ × ℕ :=
  if cu ≤ cv then (cu, cv) else (cv, cu)

/-- Row-major index in `[0, μ * μ)` for the unordered color pair `{cu, cv} ⊆ [1, μ]`. -/
def typeCode (μ cu cv : ℕ) : ℕ :=
  let p := canonPair cu cv
  (p.1 - 1) * μ + (p.2 - 1)

theorem typeCode_lt {μ cu cv : ℕ} (h1 : 1 ≤ cu) (h2 : cu ≤ μ) (h3 : 1 ≤ cv) (h4 : cv ≤ μ) :
    typeCode μ cu cv < μ * μ := by
  have hbound : ∀ a b, 1 ≤ a → a ≤ μ → 1 ≤ b → b ≤ μ → (a - 1) * μ + (b - 1) < μ * μ := by
    intro a b ha1 ha2 hb1 hb2
    have hmul : (a - 1) * μ ≤ (μ - 1) * μ := Nat.mul_le_mul_right μ (by omega)
    have hμ : (μ - 1) * μ + μ = μ * μ := by
      cases μ with
      | zero => omega
      | succ k => simp [Nat.add_mul, Nat.mul_add]
    omega
  unfold typeCode canonPair
  dsimp only
  split_ifs
  · exact hbound cu cv h1 h2 h3 h4
  · exact hbound cv cu h3 h4 h1 h2

theorem typeCode_mul_lt {μ cu cv : ℕ} (h1 : 1 ≤ cu) (h2 : cu ≤ μ) (h3 : 1 ≤ cv) (h4 : cv ≤ μ) :
    ((canonPair cu cv).1 - 1) * μ < μ * μ := by
  have h := typeCode_lt h1 h2 h3 h4
  unfold typeCode at h
  dsimp only at h
  omega

theorem typeCode_comm (μ a b : ℕ) : typeCode μ a b = typeCode μ b a := by
  unfold typeCode canonPair
  dsimp only
  split_ifs with h1 h2 h2
  · have : a = b := by omega
    subst this; rfl
  · rfl
  · rfl
  · omega

theorem typeCode_eq_iff_pair_eq {μ a₁ b₁ a₂ b₂ : ℕ}
    (ha₁1 : 1 ≤ a₁) (ha₁2 : a₁ ≤ μ) (hb₁1 : 1 ≤ b₁) (hb₁2 : b₁ ≤ μ)
    (ha₂1 : 1 ≤ a₂) (ha₂2 : a₂ ≤ μ) (hb₂1 : 1 ≤ b₂) (hb₂2 : b₂ ≤ μ) :
    typeCode μ a₁ b₁ = typeCode μ a₂ b₂ ↔ ({a₁, b₁} : Finset ℕ) = {a₂, b₂} := by
  have hμpos : 0 < μ := by omega
  have hinj : ∀ x₁ y₁ x₂ y₂, 1 ≤ x₁ → x₁ ≤ μ → 1 ≤ y₁ → y₁ ≤ μ →
      1 ≤ x₂ → x₂ ≤ μ → 1 ≤ y₂ → y₂ ≤ μ →
      (x₁ - 1) * μ + (y₁ - 1) = (x₂ - 1) * μ + (y₂ - 1) → x₁ = x₂ ∧ y₁ = y₂ := by
    intro x₁ y₁ x₂ y₂ hx₁1 hx₁2 hy₁1 hy₁2 hx₂1 hx₂2 hy₂1 hy₂2 heq
    have hdiv := congrArg (· / μ) heq
    have hmod := congrArg (· % μ) heq
    rw [Nat.mul_comm (x₁ - 1) μ, Nat.mul_comm (x₂ - 1) μ] at hdiv hmod
    rw [Nat.mul_add_div hμpos, Nat.mul_add_div hμpos,
        Nat.div_eq_of_lt (by omega : y₁ - 1 < μ), Nat.div_eq_of_lt (by omega : y₂ - 1 < μ)] at hdiv
    rw [Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega : y₁ - 1 < μ), Nat.mod_eq_of_lt (by omega : y₂ - 1 < μ)] at hmod
    omega
  constructor
  · intro heq
    unfold typeCode canonPair at heq
    dsimp only at heq
    split_ifs at heq with h1 h2 h2
    · obtain ⟨rfl, rfl⟩ := hinj a₁ b₁ a₂ b₂ ha₁1 ha₁2 hb₁1 hb₁2 ha₂1 ha₂2 hb₂1 hb₂2 heq; rfl
    · obtain ⟨rfl, rfl⟩ := hinj a₁ b₁ b₂ a₂ ha₁1 ha₁2 hb₁1 hb₁2 hb₂1 hb₂2 ha₂1 ha₂2 heq
      exact Finset.pair_comm _ _
    · obtain ⟨rfl, rfl⟩ := hinj b₁ a₁ a₂ b₂ hb₁1 hb₁2 ha₁1 ha₁2 ha₂1 ha₂2 hb₂1 hb₂2 heq
      exact Finset.pair_comm _ _
    · obtain ⟨rfl, rfl⟩ := hinj b₁ a₁ b₂ a₂ hb₁1 hb₁2 ha₁1 ha₁2 hb₂1 hb₂2 ha₂1 ha₂2 heq; rfl
  · intro hpair
    have h1 : a₁ = a₂ ∨ a₁ = b₂ := by
      have : a₁ ∈ ({a₂, b₂} : Finset ℕ) := by rw [← hpair]; simp
      simpa using this
    have h2 : b₁ = a₂ ∨ b₁ = b₂ := by
      have : b₁ ∈ ({a₂, b₂} : Finset ℕ) := by rw [← hpair]; simp
      simpa using this
    have h3 : a₂ = a₁ ∨ a₂ = b₁ := by
      have : a₂ ∈ ({a₁, b₁} : Finset ℕ) := by rw [hpair]; simp
      simpa using this
    have h4 : b₂ = a₁ ∨ b₂ = b₁ := by
      have : b₂ ∈ ({a₁, b₁} : Finset ℕ) := by rw [hpair]; simp
      simpa using this
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · rcases h4 with rfl | rfl <;> rfl
    · rfl
    · exact typeCode_comm μ _ _
    · rcases h3 with rfl | rfl <;> rfl

/-- Optional type code of slot `id` under `idMap`. -/
def slotCode (idMap : ℕ → Option (UFan3 ℕ ℕ)) (μ id : ℕ) : Option ℕ :=
  (idMap id).map fun f => typeCode μ f.colorCenter f.colorLeaf₁

/-- Number of slot IDs in the first `i` entries of `l` whose u-fan has type code `code`. -/
def prefixTypeCnt (idMap : ℕ → Option (UFan3 ℕ ℕ)) (μ : ℕ) (l : List ℕ) (i code : ℕ) : ℕ :=
  ((l.take i).filter fun id => slotCode idMap μ id == some code).length

@[simp] theorem prefixTypeCnt_zero (idMap : ℕ → Option (UFan3 ℕ ℕ)) (μ : ℕ) (l : List ℕ) (code : ℕ) :
    prefixTypeCnt idMap μ l 0 code = 0 := rfl

theorem prefixTypeCnt_succ {idMap : ℕ → Option (UFan3 ℕ ℕ)} {μ : ℕ} {l : List ℕ}
    {i code : ℕ} (hi : i < l.length) {f : UFan3 ℕ ℕ} (hslot : idMap l[i] = some f) :
    prefixTypeCnt idMap μ l (i + 1) code =
      prefixTypeCnt idMap μ l i code + (if typeCode μ f.colorCenter f.colorLeaf₁ = code then 1 else 0) := by
  unfold prefixTypeCnt
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil, slotCode, hslot, Option.map_some, beq_iff_eq,
    Option.some.injEq]
  split_ifs <;> simp

theorem prefixTypeCnt_le_i (idMap : ℕ → Option (UFan3 ℕ ℕ)) (μ : ℕ) (l : List ℕ) (i code : ℕ) :
    prefixTypeCnt idMap μ l i code ≤ i := by
  unfold prefixTypeCnt
  exact (List.length_filter_le _ _).trans (by simp [List.length_take])

theorem prefixTypeCnt_full_eq_card {uCfg : UFan3Cfg}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {l : List ℕ}
    (hvalid : ∀ f ∈ U, f.colorCenter ≠ f.colorLeaf₁ ∧ f.colorLeaf₁ = f.colorLeaf₂ ∧
      1 ≤ f.colorCenter ∧ f.colorCenter ≤ uCfg.μ ∧ 1 ≤ f.colorLeaf₁ ∧ f.colorLeaf₁ ≤ uCfg.μ)
    (hid_mem : ∀ id f, idMap id = some f → f ∈ U)
    (hU_mem : ∀ f ∈ U, ∃ id < uCfg.m, idMap id = some f)
    (hid_inj : ∀ id₁ id₂ f, idMap id₁ = some f → idMap id₂ = some f → id₁ = id₂)
    (hnd : l.Nodup) (hfin : l.toFinset = ufan3IdSet uCfg.m idMap)
    {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ uCfg.μ) (hb1 : 1 ≤ b) (hb2 : b ≤ uCfg.μ) :
    prefixTypeCnt idMap uCfg.μ l l.length (typeCode uCfg.μ a b) = (ufansOfType U {a, b}).card := by
  classical
  unfold prefixTypeCnt
  rw [List.take_length]
  have hnd_f : (l.filter fun id => slotCode idMap uCfg.μ id == some (typeCode uCfg.μ a b)).Nodup :=
    hnd.filter _
  rw [← List.toFinset_card_of_nodup hnd_f]
  symm
  refine Finset.card_bij (fun f hf => (hU_mem f (Finset.mem_filter.mp hf).1).choose) ?_ ?_ ?_
  · intro f hf
    obtain ⟨hfU, hft⟩ := Finset.mem_filter.mp hf
    have hspec := (hU_mem f hfU).choose_spec
    have hv := hvalid f hfU
    have hid_l : (hU_mem f hfU).choose ∈ l := by
      rw [← List.mem_toFinset, hfin, mem_ufan3IdSet]
      exact ⟨hspec.1, f, hspec.2⟩
    have hcode : typeCode uCfg.μ f.colorCenter f.colorLeaf₁ = typeCode uCfg.μ a b := by
      rw [typeCode_eq_iff_pair_eq hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2 ha1 ha2 hb1 hb2]
      rw [← UFan3.type_eq_pair hv.2.1, hft]
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hid_l, by simp [slotCode, hspec.2, hcode]⟩)
  · intro f₁ hf₁ f₂ hf₂ heq
    have h1 := (hU_mem f₁ (Finset.mem_filter.mp hf₁).1).choose_spec.2
    have h2 := (hU_mem f₂ (Finset.mem_filter.mp hf₂).1).choose_spec.2
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  · intro id hid
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp hid)
    have hbeq := hmem.2
    simp only [slotCode, beq_iff_eq] at hbeq
    cases hslot : idMap id with
    | none => simp [hslot] at hbeq
    | some f =>
      simp only [hslot, Option.map_some, Option.some.injEq] at hbeq
      have hfU := hid_mem id f hslot
      have hv := hvalid f hfU
      have hf_mem : f ∈ ufansOfType U {a, b} := by
        refine Finset.mem_filter.mpr ⟨hfU, ?_⟩
        rw [UFan3.type_eq_pair hv.2.1]
        exact (typeCode_eq_iff_pair_eq hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2
          ha1 ha2 hb1 hb2).mp hbeq
      refine ⟨f, hf_mem, hid_inj _ id f (hU_mem f hfU).choose_spec.2 hslot⟩

/-- Pure soundness theorem: if `bestCnt = prefixTypeCnt ... (typeCode μ bestA bestB) > 0`
maximizes `prefixTypeCnt` over all `code < μ * μ`, then `IsMostCommonType U bestA bestB`. -/
theorem isMostCommonType_of_max_prefixTypeCnt {uCfg : UFan3Cfg}
    {U : Finset (UFan3 ℕ ℕ)} {idMap : ℕ → Option (UFan3 ℕ ℕ)} {l : List ℕ}
    (hvalid : ∀ f ∈ U, f.colorCenter ≠ f.colorLeaf₁ ∧ f.colorLeaf₁ = f.colorLeaf₂ ∧
      1 ≤ f.colorCenter ∧ f.colorCenter ≤ uCfg.μ ∧ 1 ≤ f.colorLeaf₁ ∧ f.colorLeaf₁ ≤ uCfg.μ)
    (hid_mem : ∀ id f, idMap id = some f → f ∈ U)
    (hU_mem : ∀ f ∈ U, ∃ id < uCfg.m, idMap id = some f)
    (hid_inj : ∀ id₁ id₂ f, idMap id₁ = some f → idMap id₂ = some f → id₁ = id₂)
    (hnd : l.Nodup) (hfin : l.toFinset = ufan3IdSet uCfg.m idMap)
    {bestCnt bestA bestB : ℕ}
    (hpos : 0 < bestCnt)
    (hA1 : 1 ≤ bestA) (hA2 : bestA ≤ uCfg.μ) (hB1 : 1 ≤ bestB) (hB2 : bestB ≤ uCfg.μ)
    (hAB : bestA ≠ bestB)
    (hbest_eq : prefixTypeCnt idMap uCfg.μ l l.length (typeCode uCfg.μ bestA bestB) = bestCnt)
    (hbest_max : ∀ code < uCfg.μ * uCfg.μ, prefixTypeCnt idMap uCfg.μ l l.length code ≤ bestCnt) :
    IsMostCommonType U bestA bestB := by
  have hcard_best : (ufansOfType U {bestA, bestB}).card = bestCnt := by
    rw [← prefixTypeCnt_full_eq_card hvalid hid_mem hU_mem hid_inj hnd hfin hA1 hA2 hB1 hB2,
      hbest_eq]
  refine ⟨hAB, Finset.card_pos.mp (by omega), fun t => ?_⟩
  by_cases hne : (ufansOfType U t).Nonempty
  · obtain ⟨g, hg⟩ := hne
    obtain ⟨hgU, hgt⟩ := Finset.mem_filter.mp hg
    have hv := hvalid g hgU
    have ht_eq : t = {g.colorCenter, g.colorLeaf₁} := by
      rw [← hgt, UFan3.type_eq_pair hv.2.1]
    rw [ht_eq, hcard_best,
      ← prefixTypeCnt_full_eq_card hvalid hid_mem hU_mem hid_inj hnd hfin
        hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2]
    exact hbest_max _ (typeCode_lt hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2)
  · have hemp : ufansOfType U t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

/-! ### `csTypeCode`: compute `typeCode mu cu cv` in `O(1)` time -/

/-- Compute the row-major type code `typeCode mu cu cv` in `O(1)` time. -/
wram_def csTypeCode (cu, cv, mu) {
  if cv < cu {
    return (cv - 1) * mu + (cu - 1)
  } else {
    return (cu - 1) * mu + (cv - 1)
  }
}

def csTypeCodeSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (cu, cv, mu) args =>
    ⌜args = [cu, cv, mu] ∧ 1 ≤ cu ∧ cu ≤ mu ∧ 1 ≤ cv ∧ cv ≤ mu ∧ mu * mu ≤ 2 ^ w⌝
  post := fun (cu, cv, mu) args r =>
    ⌜args = [cu, cv, mu] ∧ r = typeCode mu cu cv ∧ r < mu * mu⌝

theorem csTypeCode_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some csTypeCode) :
    MeetsPriv w p f ((csTypeCodeSpec w).withCost fun _ _ => 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cu, cv, mu⟩ with h1 h2 h3 h4 hsq
  have hlt := typeCode_lt h1 h2 h3 h4
  have hmlt := typeCode_mul_lt h1 h2 h3 h4
  sep_step
  · have hcode : (cv - 1) * mu + (cu - 1) = typeCode mu cu cv := by
      unfold typeCode canonPair; simp [show ¬ cu ≤ cv by omega]
    have hm : (cv - 1) * mu < mu * mu := by
      unfold canonPair at hmlt; simp [show ¬ cu ≤ cv by omega] at hmlt; exact hmlt
    sep_run
  · have hcode : (cu - 1) * mu + (cv - 1) = typeCode mu cu cv := by
      unfold typeCode canonPair; simp [show cu ≤ cv by omega]
    have hm : (cu - 1) * mu < mu * mu := by
      unfold canonPair at hmlt; simp [show cu ≤ cv by omega] at hmlt; exact hmlt
    sep_run

/-! ### `csCountTypes`: Pass 1 (tally type counts and find the maximum) -/

/-- Scan `idBuf[0 .. sz - 1]`, increment `cntBuf[typeCode(cu, cv, mu)]`, track a maximum-frequency
pair `(bestA, bestB)`, write `(bestA, bestB)` into `outBuf[0..1]`, and return `bestCnt`. -/
wram_def csCountTypes (fReadRec fTypeCode : ℕ) (uH, idBuf, sz, cntBuf, mu, recBuf, outBuf) {
  bestCnt := 0
  bestA := 0
  bestB := 0
  for i in 0 .. sz {
    id := mem[idBuf + i]
    d := fReadRec(uH, id, recBuf)
    cu := mem[recBuf + 6]
    cv := mem[recBuf + 7]
    code := fTypeCode(cu, cv, mu)
    c := mem[cntBuf + code] + 1
    mem[cntBuf + code] := c
    if bestCnt < c {
      bestCnt := c
      bestA := cu
      bestB := cv
    }
  }
  mem[outBuf] := bestA
  mem[outBuf + 1] := bestB
  return bestCnt
}

/-- Loop invariant for Pass 1 (`csCountTypes`). -/
private structure CountLoopInv (uCfg : UFan3Cfg) (idMap : ℕ → Option (UFan3 ℕ ℕ))
    (l cntL rLw : List ℕ) (i bestCnt bestA bestB : ℕ) : Prop where
  i_le : i ≤ l.length
  cnt_len : cntL.length = uCfg.μ * uCfg.μ
  rLw_len : rLw.length = 9
  cnt_eq : ∀ code < uCfg.μ * uCfg.μ, cntL.getD code 0 = prefixTypeCnt idMap uCfg.μ l i code
  best_max : ∀ code < uCfg.μ * uCfg.μ, prefixTypeCnt idMap uCfg.μ l i code ≤ bestCnt
  best_pos : 0 < i →
    0 < bestCnt ∧ 1 ≤ bestA ∧ bestA ≤ uCfg.μ ∧ 1 ≤ bestB ∧ bestB ≤ uCfg.μ ∧ bestA ≠ bestB ∧
    prefixTypeCnt idMap uCfg.μ l i (typeCode uCfg.μ bestA bestB) = bestCnt
  best_zero : i = 0 → bestCnt = 0

/-- Specification of `csCountTypes`: returns `bestCnt` and writes `(bestA, bestB)` satisfying
`IsMostCommonType U bestA bestB` into `outBuf[0..1]`, leaving `cntBuf` holding the exact
type-frequency histogram (`cntL[code] = prefixTypeCnt ... code`). -/
def csCountTypesSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) ×
      DictState × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (uCfg, G, U, idMap, ds, l, rL, v0, v1) args =>
    ⨆ (uH : ℕ) (idBuf : ℕ) (cntBuf : ℕ) (recBuf : ℕ) (outBuf : ℕ),
      ⌜args = [uH, idBuf, l.length, cntBuf, uCfg.μ, recBuf, outBuf] ∧
        U.Nonempty ∧
        (∀ f ∈ U, f.colorCenter ≠ f.colorLeaf₁ ∧ f.colorLeaf₁ = f.colorLeaf₂ ∧
          1 ≤ f.colorCenter ∧ f.colorCenter ≤ uCfg.μ ∧
          1 ≤ f.colorLeaf₁ ∧ f.colorLeaf₁ ≤ uCfg.μ) ∧
        l.Nodup ∧ l.toFinset = ufan3IdSet uCfg.m idMap ∧
        rL.length = 9 ∧ uCfg.μ * uCfg.μ ≤ 2 ^ w⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list idBuf l *
      Assn.free cntBuf (uCfg.μ * uCfg.μ) *
      Assn.list recBuf rL *
      (outBuf ↦ v0) * (outBuf + 1 ↦ v1)
  post := fun (uCfg, G, U, idMap, ds, l, _, _, _) args bestCnt =>
    ⨆ (uH : ℕ) (idBuf : ℕ) (cntBuf : ℕ) (recBuf : ℕ) (outBuf : ℕ)
      (cntL : List ℕ) (rL' : List ℕ) (bestA : ℕ) (bestB : ℕ),
      ⌜args = [uH, idBuf, l.length, cntBuf, uCfg.μ, recBuf, outBuf] ∧
        rL'.length = 9 ∧
        cntL.length = uCfg.μ * uCfg.μ ∧
        (∀ code < uCfg.μ * uCfg.μ, cntL.getD code 0 = prefixTypeCnt idMap uCfg.μ l l.length code) ∧
        0 < bestCnt ∧ 1 ≤ bestA ∧ bestA ≤ uCfg.μ ∧ 1 ≤ bestB ∧ bestB ≤ uCfg.μ ∧
        bestA ≠ bestB ∧ IsMostCommonType U bestA bestB⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list idBuf l *
      Assn.list cntBuf cntL *
      Assn.list recBuf rL' *
      (outBuf ↦ bestA) * (outBuf + 1 ↦ bestB)

theorem csCountTypes_meetsPriv {w : ℕ} {p : Program} {f fReadRec fTypeCode : ℕ}
    (hw : 9 < 2 ^ w)
    (hp : p.procs[f]? = some (csCountTypes fReadRec fTypeCode))
    (hReadRec : MeetsPriv w p fReadRec ((u3ReadRecSpec w).withCost fun _ _ => 135))
    (hTypeCode : MeetsPriv w p fTypeCode ((csTypeCodeSpec w).withCost fun _ _ => 30)) :
    MeetsPriv w p f ((csCountTypesSpec w).withCost fun x _ => 260 * x.2.2.2.2.2.1.length + 60) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hReadRec' := hReadRec isPriv
  have hTypeCode' := hTypeCode isPriv
  sep_enter ⟨uCfg, G, U, idMap, ds, l, rL, v0, v1⟩ with hUne hvalid hnd hfin hrL hμsq
  sep_words
  have hWu : UFan3WordOk w uCfg := by assumption
  have hcard_id : (ufan3IdSet uCfg.m idMap).card = U.card := by assumption
  have hid_mem : ∀ id f, idMap id = some f → f ∈ U := by assumption
  have hU_mem : ∀ f ∈ U, ∃ id < uCfg.m, idMap id = some f := by assumption
  have hid_inj : ∀ id₁ id₂ f, idMap id₁ = some f → idMap id₂ = some f → id₁ = id₂ := by assumption
  have hlen_eq : l.length = U.card := by
    rw [← List.toFinset_card_of_nodup hnd, hfin, hcard_id]
  have hU_le_m : U.card ≤ uCfg.m := by
    have h := (hwords_1 : IsStructurallySeparable3 G uCfg.μ U).two_mul_card_le_edges
    rw [hwords, Finset.card_range] at h; omega
  have hlen_lt_w : l.length < 2 ^ w := by have := hWu.rec_lt; omega
  have hμ_pos : 0 < uCfg.μ := by
    obtain ⟨f0, hf0⟩ := hUne; have := hvalid f0 hf0; omega
  have hμsq_pos : 0 < uCfg.μ * uCfg.μ := Nat.mul_pos hμ_pos hμ_pos
  rw [Assn.free]
  sep_words
  have hcnt_bound : cntBuf + uCfg.μ * uCfg.μ ≤ 2 ^ w := by
    have hne : (List.replicate (uCfg.μ * uCfg.μ) 0) ≠ [] :=
      List.ne_nil_of_length_pos (by simp [hμsq_pos])
    have hwf : (List.replicate (uCfg.μ * uCfg.μ) 0) ≠ [] →
        cntBuf + (List.replicate (uCfg.μ * uCfg.μ) 0).length ≤ 2 ^ w := by assumption
    simpa [List.length_replicate] using hwf hne
  sep_step; sep_step; sep_step
  sep_for (fun i (s : ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let (bestCnt, bestA, bestB, cntL, rLw, idv, dv, cuv, cvv, codev, cntv) := s
    ⟨[uH, idBuf, l.length, cntBuf, uCfg.μ, recBuf, outBuf,
      bestCnt, bestA, bestB, i, idv, dv, cuv, cvv, codev, cntv],
     (),
     CountLoopInv uCfg idMap l cntL rLw i bestCnt bestA bestB,
     250 * (l.length - i) + 30,
     [ufan3DS w uH uCfg G U idMap ds,
      Assn.list idBuf l,
      Assn.list cntBuf cntL,
      Assn.list recBuf rLw,
      outBuf ↦ v0, outBuf + 1 ↦ v1]⟩)
    with ⟨bestCnt, bestA, bestB, cntL, rLw, idv, dv, cuv, cvv, codev, cntv⟩
  · -- Loop body at `i < l.length`
    have hrLw : rLw.length = 9 := hinv.rLw_len
    have hid_in : l[i] ∈ ufan3IdSet uCfg.m idMap := by
      rw [← hfin, List.mem_toFinset]; exact List.getElem_mem hhi
    obtain ⟨hid_lt, fan, hslot⟩ := mem_ufan3IdSet.mp hid_in
    have hfanU : fan ∈ U := hid_mem l[i] fan hslot
    have hfv := hvalid fan hfanU
    have hcnt_len : cntL.length = uCfg.μ * uCfg.μ := hinv.cnt_len
    sep_step
    sep_step from (uCfg, G, U, idMap, ds, rLw) with _ _
    have hrec6 : ∀ hb, (ufan3Record (idMap (l[i]'hhi)))[6]'hb = fan.colorCenter := fun _ => by
      simp only [hslot]; rfl
    have hrec7 : ∀ hb, (ufan3Record (idMap (l[i]'hhi)))[7]'hb = fan.colorLeaf₁ := fun _ => by
      simp only [hslot]; rfl
    sep_step; simp only [hrec6] at hcu ⊢; subst hcu
    sep_step; simp only [hrec7] at hcv ⊢; subst hcv
    sep_step from (fan.colorCenter, fan.colorLeaf₁, uCfg.μ) with hcode_lt
    subst hcode
    have hcnt_at : cntL[typeCode uCfg.μ fan.colorCenter fan.colorLeaf₁]'(by omega) =
        prefixTypeCnt idMap uCfg.μ l i (typeCode uCfg.μ fan.colorCenter fan.colorLeaf₁) := by
      have := hinv.cnt_eq (typeCode uCfg.μ fan.colorCenter fan.colorLeaf₁) hcode_lt
      rwa [List.getD_eq_getElem _ _ (by omega)] at this
    have hc_le : cntL[typeCode uCfg.μ fan.colorCenter fan.colorLeaf₁]'(by omega) + 1 ≤ l.length := by
      rw [hcnt_at]; have := prefixTypeCnt_le_i idMap uCfg.μ l i (typeCode uCfg.μ fan.colorCenter fan.colorLeaf₁); omega
    have hc_lt_w : cntL[typeCode uCfg.μ fan.colorCenter fan.colorLeaf₁]'(by omega) + 1 < 2 ^ w := by omega
    sep_step; subst hc
    sep_step
    have hcnt_eq' : ∀ code' < uCfg.μ * uCfg.μ,
        (cntL.set (typeCode uCfg.μ fan.colorCenter fan.colorLeaf₁)
          (cntL[typeCode uCfg.μ fan.colorCenter fan.colorLeaf₁]'(by omega) + 1)).getD code' 0 =
          prefixTypeCnt idMap uCfg.μ l (i + 1) code' := by
      intro code' hcode'
      rw [list_getD_set, prefixTypeCnt_succ hhi hslot]
      have hcode_len : typeCode uCfg.μ fan.colorCenter fan.colorLeaf₁ < cntL.length := by omega
      by_cases heq : code' = typeCode uCfg.μ fan.colorCenter fan.colorLeaf₁
      · subst heq
        simp only [hcode_len, and_self, ↓reduceIte, hcnt_at]
      · have hne_sym : typeCode uCfg.μ fan.colorCenter fan.colorLeaf₁ ≠ code' := Ne.symm heq
        simp only [heq, false_and, ↓reduceIte, hne_sym, Nat.add_zero]
        exact hinv.cnt_eq code' hcode'
    have hrec_len' : (ufan3Record (idMap l[i])).length = 9 := ufan3Record_length _
    sep_step
    · -- `bestCnt < c`: update `(bestCnt, bestA, bestB)` to `(c, fan.colorCenter, fan.colorLeaf₁)`
      sep_step; sep_step; sep_step
      refine ⟨by omega, by simp [hcnt_len], hrec_len', hcnt_eq', ?_, ?_, fun h0 => by omega⟩
      · intro code' hcode'
        rw [prefixTypeCnt_succ hhi hslot]
        by_cases heq : typeCode uCfg.μ fan.colorCenter fan.colorLeaf₁ = code'
        · subst heq; simp only [↓reduceIte]; omega
        · simp only [heq, ↓reduceIte, Nat.add_zero]
          have := hinv.best_max code' hcode'; omega
      · intro _
        refine ⟨by omega, hfv.2.2.1, hfv.2.2.2.1, hfv.2.2.2.2.1, hfv.2.2.2.2.2, hfv.1, ?_⟩
        rw [prefixTypeCnt_succ hhi hslot]; simp only [↓reduceIte]; omega
    · -- `c ≤ bestCnt`: keep `(bestCnt, bestA, bestB)`
      have hi_pos : 0 < i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        have hb0 := hinv.best_zero hi0
        omega
      obtain ⟨hb_pos, hA1, hA2, hB1, hB2, hAB, hbest_eq⟩ := hinv.best_pos hi_pos
      have hne_code : typeCode uCfg.μ fan.colorCenter fan.colorLeaf₁ ≠ typeCode uCfg.μ bestA bestB := by
        intro heq; rw [← heq] at hbest_eq; omega
      sep_step
      refine ⟨by omega, by simp [hcnt_len], hrec_len', hcnt_eq', ?_, ?_, fun h0 => by omega⟩
      · intro code' hcode'
        rw [prefixTypeCnt_succ hhi hslot]
        by_cases heq : typeCode uCfg.μ fan.colorCenter fan.colorLeaf₁ = code'
        · subst heq; simp only [↓reduceIte]; omega
        · simp only [heq, ↓reduceIte, Nat.add_zero]; exact hinv.best_max code' hcode'
      · intro _
        refine ⟨hb_pos, hA1, hA2, hB1, hB2, hAB, ?_⟩
        rw [prefixTypeCnt_succ hhi hslot]
        simp only [hne_code, ↓reduceIte, Nat.add_zero, hbest_eq]
  · -- After loop (`i = l.length`)
    have hrLw : rLw.length = 9 := hinv.rLw_len
    have hl_pos : 0 < l.length := by rw [hlen_eq]; exact Finset.card_pos.mpr hUne
    obtain ⟨hb_pos, hA1, hA2, hB1, hB2, hAB, hbest_eq⟩ := hinv.best_pos hl_pos
    have hmc : IsMostCommonType U bestA bestB :=
      isMostCommonType_of_max_prefixTypeCnt hvalid hid_mem hU_mem hid_inj hnd hfin
        hb_pos hA1 hA2 hB1 hB2 hAB hbest_eq hinv.best_max
    have hcnt_len := hinv.cnt_len
    have hcnt_eq := hinv.cnt_eq
    sep_run
  · -- Entry invariant at `i = 0`
    refine ⟨Nat.zero_le _, List.length_replicate, hrL, ?_, fun _ _ => Nat.zero_le _,
      fun h0 => absurd h0 (Nat.lt_irrefl 0), fun _ => rfl⟩
    intro code hcode
    rw [List.getD_eq_getElem _ _ (by simp [hcode]), List.getElem_replicate, prefixTypeCnt_zero]

/-! ### `csZeroTypeCounts`: Pass 2 (reset touched entries of `cntBuf` to `0` in `O(|U|)` time) -/

/-- Reset every entry of `cntBuf` touched by `idBuf[0 .. sz - 1]` back to `0`, restoring
`Assn.free cntBuf (μ * μ)` in `O(|U| + 1)` time without scanning `0 .. μ * μ`. -/
wram_def csZeroTypeCounts (fReadRec fTypeCode : ℕ) (uH, idBuf, sz, cntBuf, mu, recBuf) {
  for i in 0 .. sz {
    id := mem[idBuf + i]
    d := fReadRec(uH, id, recBuf)
    cu := mem[recBuf + 6]
    cv := mem[recBuf + 7]
    code := fTypeCode(cu, cv, mu)
    mem[cntBuf + code] := 0
  }
  return 0
}

/-- Specification of `csZeroTypeCounts`: restores `Assn.free cntBuf (uCfg.μ * uCfg.μ)` in
`230 * |U| + 40` steps whenever every non-zero entry of `cntBuf` corresponds to some slot in `l`. -/
def csZeroTypeCountsSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) ×
      DictState × List ℕ × List ℕ × List ℕ) where
  pre := fun (uCfg, G, U, idMap, ds, l, cntL, rL) args =>
    ⨆ (uH : ℕ) (idBuf : ℕ) (cntBuf : ℕ) (recBuf : ℕ),
      ⌜args = [uH, idBuf, l.length, cntBuf, uCfg.μ, recBuf] ∧
        (∀ f ∈ U, 1 ≤ f.colorCenter ∧ f.colorCenter ≤ uCfg.μ ∧
          1 ≤ f.colorLeaf₁ ∧ f.colorLeaf₁ ≤ uCfg.μ) ∧
        l.toFinset = ufan3IdSet uCfg.m idMap ∧
        cntL.length = uCfg.μ * uCfg.μ ∧
        (∀ code < uCfg.μ * uCfg.μ,
          (∀ j (hj : j < l.length), slotCode idMap uCfg.μ l[j] ≠ some code) →
          cntL.getD code 0 = 0) ∧
        rL.length = 9 ∧ uCfg.μ * uCfg.μ ≤ 2 ^ w⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list idBuf l *
      Assn.list cntBuf cntL *
      Assn.list recBuf rL
  post := fun (uCfg, G, U, idMap, ds, l, _, _) args r =>
    ⨆ (uH : ℕ) (idBuf : ℕ) (cntBuf : ℕ) (recBuf : ℕ) (rL' : List ℕ),
      ⌜args = [uH, idBuf, l.length, cntBuf, uCfg.μ, recBuf] ∧ r = 0 ∧ rL'.length = 9⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list idBuf l *
      Assn.free cntBuf (uCfg.μ * uCfg.μ) *
      Assn.list recBuf rL'

/-- Loop invariant for Pass 2 (`csZeroTypeCounts`). -/
private structure ZeroLoopInv (uCfg : UFan3Cfg) (idMap : ℕ → Option (UFan3 ℕ ℕ))
    (l cntL rLw : List ℕ) (i : ℕ) : Prop where
  i_le : i ≤ l.length
  cnt_len : cntL.length = uCfg.μ * uCfg.μ
  rLw_len : rLw.length = 9
  zero_outside : ∀ code < uCfg.μ * uCfg.μ,
    (∀ j (hj : j < l.length), i ≤ j → slotCode idMap uCfg.μ l[j] ≠ some code) →
    cntL.getD code 0 = 0

theorem csZeroTypeCounts_meetsPriv {w : ℕ} {p : Program} {f fReadRec fTypeCode : ℕ}
    (hw : 9 < 2 ^ w)
    (hp : p.procs[f]? = some (csZeroTypeCounts fReadRec fTypeCode))
    (hReadRec : MeetsPriv w p fReadRec ((u3ReadRecSpec w).withCost fun _ _ => 135))
    (hTypeCode : MeetsPriv w p fTypeCode ((csTypeCodeSpec w).withCost fun _ _ => 30)) :
    MeetsPriv w p f ((csZeroTypeCountsSpec w).withCost fun x _ => 230 * x.2.2.2.2.2.1.length + 40) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hReadRec' := hReadRec isPriv
  have hTypeCode' := hTypeCode isPriv
  sep_enter ⟨uCfg, G, U, idMap, ds, l, cntL0, rL0⟩ with hvalid hfin hcnt0_len hcnt0_zero hrL0 hμsq
  sep_words
  have hWu : UFan3WordOk w uCfg := by assumption
  have hid_mem : ∀ id f, idMap id = some f → f ∈ U := by assumption
  sep_for (fun i (s : List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let (cntL, rLw, idv, dv, cuv, cvv, codev) := s
    ⟨[uH, idBuf, l.length, cntBuf, uCfg.μ, recBuf, i, idv, dv, cuv, cvv, codev],
     (),
     ZeroLoopInv uCfg idMap l cntL rLw i,
     220 * (l.length - i) + 20,
     [ufan3DS w uH uCfg G U idMap ds,
      Assn.list idBuf l,
      Assn.list cntBuf cntL,
      Assn.list recBuf rLw]⟩)
    with ⟨cntL, rLw, idv, dv, cuv, cvv, codev⟩
  · -- Loop body at `i < l.length`
    have hcnt_len : cntL.length = uCfg.μ * uCfg.μ := hinv.cnt_len
    have hrLw : rLw.length = 9 := hinv.rLw_len
    have hid_in : l[i] ∈ ufan3IdSet uCfg.m idMap := by
      rw [← hfin, List.mem_toFinset]; exact List.getElem_mem hhi
    obtain ⟨hid_lt, fan, hslot⟩ := mem_ufan3IdSet.mp hid_in
    have hfv := hvalid fan (hid_mem l[i] fan hslot)
    sep_step
    sep_step from (uCfg, G, U, idMap, ds, rLw) with _ _
    have hrec6 : ∀ hb, (ufan3Record (idMap (l[i]'hhi)))[6]'hb = fan.colorCenter := fun _ => by
      simp only [hslot]; rfl
    have hrec7 : ∀ hb, (ufan3Record (idMap (l[i]'hhi)))[7]'hb = fan.colorLeaf₁ := fun _ => by
      simp only [hslot]; rfl
    sep_step; simp only [hrec6] at hcu ⊢; subst hcu
    sep_step; simp only [hrec7] at hcv ⊢; subst hcv
    sep_step from (fan.colorCenter, fan.colorLeaf₁, uCfg.μ) with hcode_lt
    subst hcode
    sep_step
    refine ⟨by omega, by simp [hcnt_len], ufan3Record_length _, fun code' hcode' hall => ?_⟩
    rw [list_getD_set, hcnt_len]
    by_cases heq : code' = typeCode uCfg.μ fan.colorCenter fan.colorLeaf₁
    · simp only [heq, hcode_lt, and_self, ↓reduceIte]
    · simp only [heq, false_and, ↓reduceIte]
      refine hinv.zero_outside code' hcode' fun j hj hij => ?_
      by_cases hji : j = i
      · subst hji; simp [slotCode, hslot, Ne.symm heq]
      · exact hall j hj (by omega)
  · -- After loop (`i = l.length`): every entry of `cntL` is `0`
    have hcnt_len : cntL.length = uCfg.μ * uCfg.μ := hinv.cnt_len
    have hrLw : rLw.length = 9 := hinv.rLw_len
    have hrep : cntL = List.replicate (uCfg.μ * uCfg.μ) 0 := by
      refine List.ext_getElem (by simp [hcnt_len]) fun code hc1 _ => ?_
      have hc_lt : code < uCfg.μ * uCfg.μ := by omega
      have h0 := hinv.zero_outside code hc_lt (fun j hj hge => by omega)
      rw [List.getD_eq_getElem _ _ hc1] at h0
      simpa using h0
    rw [hrep]
    change OSE _ _ _ _ _ _ _
      [ufan3DS w uH uCfg G U idMap ds, Assn.list idBuf l,
       Assn.free cntBuf (uCfg.μ * uCfg.μ), Assn.list recBuf rLw] _ _
    sep_run
  · exact ⟨Nat.zero_le _, hcnt0_len, hrL0, fun code hc hall =>
      hcnt0_zero code hc (fun j hj => hall j hj (Nat.zero_le j))⟩

/-! ### `csMostCommonType`: combined two-pass most-common-type finder -/

/-- Find a most common type `(bestA, bestB)` among the u-fans listed in `idBuf[0 .. sz - 1]`,
writing `(bestA, bestB)` into `outBuf[0..1]` and restoring `cntBuf` to all zeros in `O(|U| + 1)`
time (`MeetsPriv`, zero dictionary calls). -/
wram_def csMostCommonType (fCountTypes fZeroCounts : ℕ)
    (uH, idBuf, sz, cntBuf, mu, recBuf, outBuf) {
  bestCnt := fCountTypes(uH, idBuf, sz, cntBuf, mu, recBuf, outBuf)
  d := fZeroCounts(uH, idBuf, sz, cntBuf, mu, recBuf)
  return bestCnt
}

def csMostCommonTypeSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) × (ℕ → Option (UFan3 ℕ ℕ)) ×
      DictState × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (uCfg, G, U, idMap, ds, l, rL, v0, v1) args =>
    ⨆ (uH : ℕ) (idBuf : ℕ) (cntBuf : ℕ) (recBuf : ℕ) (outBuf : ℕ),
      ⌜args = [uH, idBuf, l.length, cntBuf, uCfg.μ, recBuf, outBuf] ∧
        U.Nonempty ∧
        (∀ f ∈ U, f.colorCenter ≠ f.colorLeaf₁ ∧ f.colorLeaf₁ = f.colorLeaf₂ ∧
          1 ≤ f.colorCenter ∧ f.colorCenter ≤ uCfg.μ ∧
          1 ≤ f.colorLeaf₁ ∧ f.colorLeaf₁ ≤ uCfg.μ) ∧
        l.Nodup ∧ l.toFinset = ufan3IdSet uCfg.m idMap ∧
        rL.length = 9 ∧ uCfg.μ * uCfg.μ ≤ 2 ^ w⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list idBuf l *
      Assn.free cntBuf (uCfg.μ * uCfg.μ) *
      Assn.list recBuf rL *
      (outBuf ↦ v0) * (outBuf + 1 ↦ v1)
  post := fun (uCfg, G, U, idMap, ds, l, _, _, _) args bestCnt =>
    ⨆ (uH : ℕ) (idBuf : ℕ) (cntBuf : ℕ) (recBuf : ℕ) (outBuf : ℕ)
      (rL' : List ℕ) (bestA : ℕ) (bestB : ℕ),
      ⌜args = [uH, idBuf, l.length, cntBuf, uCfg.μ, recBuf, outBuf] ∧
        rL'.length = 9 ∧
        0 < bestCnt ∧ 1 ≤ bestA ∧ bestA ≤ uCfg.μ ∧ 1 ≤ bestB ∧ bestB ≤ uCfg.μ ∧
        bestA ≠ bestB ∧ IsMostCommonType U bestA bestB⌝ *
      ufan3DS w uH uCfg G U idMap ds *
      Assn.list idBuf l *
      Assn.free cntBuf (uCfg.μ * uCfg.μ) *
      Assn.list recBuf rL' *
      (outBuf ↦ bestA) * (outBuf + 1 ↦ bestB)

theorem csMostCommonType_meetsPriv {w : ℕ} {p : Program} {f fCountTypes fZeroCounts : ℕ}
    (hp : p.procs[f]? = some (csMostCommonType fCountTypes fZeroCounts))
    (hCount : MeetsPriv w p fCountTypes
      ((csCountTypesSpec w).withCost fun x _ => 260 * x.2.2.2.2.2.1.length + 60))
    (hZero : MeetsPriv w p fZeroCounts
      ((csZeroTypeCountsSpec w).withCost fun x _ => 230 * x.2.2.2.2.2.1.length + 40)) :
    MeetsPriv w p f
      ((csMostCommonTypeSpec w).withCost fun x _ => 490 * x.2.2.2.2.2.1.length + 140) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hCount' := hCount isPriv
  have hZero' := hZero isPriv
  sep_enter ⟨uCfg, G, U, idMap, ds, l, rL, v0, v1⟩ with hUne hvalid hnd hfin hrL hμsq
  sep_words
  sep_step from (uCfg, G, U, idMap, ds, l, rL, v0, v1) with
    hrL1 hcnt_len hcnt_eq hpos hA1 hA2 hB1 hB2 hAB hmc
  have hcnt_zero : ∀ code < uCfg.μ * uCfg.μ,
      (∀ j (hj : j < l.length), slotCode idMap uCfg.μ l[j] ≠ some code) →
      cntL.getD code 0 = 0 := by
    intro code hcode hall
    rw [hcnt_eq code hcode]
    unfold prefixTypeCnt
    rw [List.take_length, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro id hid
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hid
    simp only [beq_iff_eq]
    exact hall j hj
  have hvalid4 : ∀ f ∈ U, 1 ≤ f.colorCenter ∧ f.colorCenter ≤ uCfg.μ ∧
      1 ≤ f.colorLeaf₁ ∧ f.colorLeaf₁ ≤ uCfg.μ := fun f hf =>
    let hv := hvalid f hf; ⟨hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  sep_step from (uCfg, G, U, idMap, ds, l, cntL, rL') with hrL2
  sep_run

end VizingDet.Prog
