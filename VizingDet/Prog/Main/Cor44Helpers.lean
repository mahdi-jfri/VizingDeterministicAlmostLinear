module

public import Vizing.ExtendProg.SetupTeardown
public import VizingDet.Coloring.ConstructUFans
public import VizingDet.Prog.Main.Cor44Spec
import Mathlib.Tactic.Linarith

/-!
# Flat `UFan3` buffer, `extractUFans3`, and `countSubUncol` helpers for Corollary 4.4

Provides the deterministic leaf WordRAM procedures and pure bridge lemmas used between phases of
Corollary 4.4:

* **`ufan3FlatRec` / `ufan3Buf`**: flat `8 * m'`-word handoff buffer holding `UFan3` records
  `[center, leaf₁, leaf₂, edge₁, edge₂, colorCenter, colorLeaf₁, colorLeaf₂]` followed by zeros.
* **`extractUFans3`** / **`extractUFans3Spec`** / **`extractUFans3_meetsPriv`**: scans `uCompDS`
  in `O(m')` steps (zero dictionary calls) and writes every u-fan into `outBuf`, returning the
  number of extracted u-fans (`fans.Nodup`, `fans.toFinset = ofUComponents U`).
* **`countSubUncol`** / **`countSubUncolSpec`** / **`countSubUncol_meetsPriv`**: counts uncolored
  edges of `x.graph` in `cP` along `sP` in `O(m')` steps.
* **`coloringDS_dictOpen`**: one-line separation-logic extraction of `ds (3, 0) = some cCfg.dictH`
  from `coloringDS` without unfolding it inside callers.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.DS9 Vizing.ExtendProg VizingDet

namespace VizingDet.Prog

/-! ### 1. Pure separation-logic extraction of `dictOpen` from `coloringDS` -/

/-- Extract `ds (3, 0) = some cCfg.dictH` from `coloringDS` without leaving it unfolded. -/
theorem coloringDS_dictOpen (w cH : ℕ) (cCfg : ColoringCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (ds : DictState) :
    coloringDS w cH cCfg G χ ds ≤
      ⌜ds (3, 0) = some cCfg.dictH⌝ * coloringDS w cH cCfg G χ ds := by
  rw [coloringDS_eq]
  refine iSup_le fun uL => iSup_le fun vL => iSup_le fun degL => iSup_le fun actL =>
    iSup_le fun phiL => iSup_le fun actLen => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨hG, hS, hW⟩ => ?_
  refine Assn.le_pure_mul hS.dictOpen ?_
  refine Assn.le_iSup_of uL (Assn.le_iSup_of vL (Assn.le_iSup_of degL
    (Assn.le_iSup_of actL (Assn.le_iSup_of phiL (Assn.le_iSup_of actLen ?_)))))
  exact Assn.le_pure_mul ⟨hG, hS, hW⟩ le_rfl

/-! ### 2. Flat 8-word `UFan3` buffer representation and `extractUFans3` -/

/-- Flat 8-word encoding of a `UFan3 ℕ ℕ` record in the handoff buffer between DS9 and Section 8. -/
def ufan3FlatRec (f : UFan3 ℕ ℕ) : List ℕ :=
  [f.center, f.leaf₁, f.leaf₂, f.edge₁, f.edge₂, f.colorCenter, f.colorLeaf₁, f.colorLeaf₂]

@[simp, sep_len] theorem ufan3FlatRec_length (f : UFan3 ℕ ℕ) :
    (ufan3FlatRec f).length = 8 := rfl

/-- Flat `8 * m'`-word handoff buffer holding `fans` followed by zero padding. -/
def ufan3Buf (m' : ℕ) (fans : List (UFan3 ℕ ℕ)) : List ℕ :=
  fans.flatMap ufan3FlatRec ++ List.replicate (8 * (m' - fans.length)) 0

theorem flatMap_ufan3FlatRec_length (fans : List (UFan3 ℕ ℕ)) :
    (fans.flatMap ufan3FlatRec).length = 8 * fans.length := by
  induction fans with
  | nil => simp
  | cons f rest ih => simp [List.flatMap_cons, ih]; omega

@[simp, sep_len] theorem ufan3Buf_length {m' : ℕ} {fans : List (UFan3 ℕ ℕ)}
    (hlen : fans.length ≤ m') :
    (ufan3Buf m' fans).length = 8 * m' := by
  simp only [ufan3Buf, List.length_append, flatMap_ufan3FlatRec_length, List.length_replicate]
  omega

theorem ufan3Buf_nil (m' : ℕ) : ufan3Buf m' [] = List.replicate (8 * m') 0 := by
  simp [ufan3Buf]

theorem ufan3Buf_getD_rec {m' : ℕ} {fans : List (UFan3 ℕ ℕ)} {i j : ℕ}
    (hi : i < fans.length) (hj : j < 8) :
    (ufan3Buf m' fans).getD (8 * i + j) 0 = (ufan3FlatRec (fans[i]'hi)).getD j 0 := by
  unfold ufan3Buf
  have hlt : 8 * i + j < (fans.flatMap ufan3FlatRec).length := by
    rw [flatMap_ufan3FlatRec_length]; omega
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt]
  have hrec : ∀ (l : List (UFan3 ℕ ℕ)) (k : ℕ) (hk : k < l.length),
      (l.flatMap ufan3FlatRec)[8 * k + j]'(by rw [flatMap_ufan3FlatRec_length]; omega) =
        (ufan3FlatRec (l[k]'hk))[j]'(by simp [hj]) := by
    intro l
    induction l with
    | nil => intro k hk; simp at hk
    | cons hd tl ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
        exact List.getElem_append_left (by simp [hj])
      | succ k' =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp; omega)]
        convert ih k' (by simpa using hk) using 2
        simp; omega
  rw [hrec fans i hi, List.getD_eq_getElem _ _ (by simp [hj])]

private theorem list_set_append_eight {xs : List ℕ} {r : ℕ} (hr : 1 ≤ r) (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) :
    let L := xs ++ List.replicate (8 * r) 0
    let p := xs.length
    (((((((L.set p a0).set (p + 1) a1).set (p + 2) a2).set (p + 3) a3).set
      (p + 4) a4).set (p + 5) a5).set (p + 6) a6).set (p + 7) a7 =
    xs ++ [a0, a1, a2, a3, a4, a5, a6, a7] ++ List.replicate (8 * (r - 1)) 0 := by
  intro L p
  have hrep : List.replicate (8 * r) 0 =
      [0, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate (8 * (r - 1)) 0 := by
    rw [show 8 * r = 8 + 8 * (r - 1) by omega, List.replicate_add]
    rfl
  change (((((((((xs ++ List.replicate (8 * r) 0).set xs.length a0).set (xs.length + 1) a1).set
    (xs.length + 2) a2).set (xs.length + 3) a3).set (xs.length + 4) a4).set
    (xs.length + 5) a5).set (xs.length + 6) a6).set (xs.length + 7) a7) = _
  rw [hrep, ← List.append_assoc]
  have hset : ∀ (as bs cs : List ℕ) (i : ℕ) (v : ℕ), i < bs.length →
      (as ++ bs ++ cs).set (as.length + i) v = as ++ bs.set i v ++ cs := by
    intro as bs cs i v hi
    rw [List.append_assoc, List.set_append, List.set_append]
    simp [hi, show ¬ (as.length + i < as.length) by omega]
  have h0 := hset xs [0, 0, 0, 0, 0, 0, 0, 0] (List.replicate (8 * (r - 1)) 0) 0 a0 (by simp)
  simp only [Nat.add_zero] at h0
  rw [h0]
  rw [hset _ _ _ 1 a1 (by simp)]
  rw [hset _ _ _ 2 a2 (by simp)]
  rw [hset _ _ _ 3 a3 (by simp)]
  rw [hset _ _ _ 4 a4 (by simp)]
  rw [hset _ _ _ 5 a5 (by simp)]
  rw [hset _ _ _ 6 a6 (by simp)]
  rw [hset _ _ _ 7 a7 (by simp)]
  rfl

theorem ufan3Buf_append_set {m' : ℕ} {fans : List (UFan3 ℕ ℕ)} (f : UFan3 ℕ ℕ)
    (hlt : fans.length < m') :
    let L := ufan3Buf m' fans
    let p := 8 * fans.length
    (((((((L.set p f.center).set (p + 1) f.leaf₁).set (p + 2) f.leaf₂).set
      (p + 3) f.edge₁).set (p + 4) f.edge₂).set (p + 5) f.colorCenter).set
      (p + 6) f.colorLeaf₁).set (p + 7) f.colorLeaf₂ =
    ufan3Buf m' (fans ++ [f]) := by
  dsimp only [ufan3Buf]
  have hp : 8 * fans.length = (fans.flatMap ufan3FlatRec).length :=
    (flatMap_ufan3FlatRec_length fans).symm
  rw [hp, list_set_append_eight (by omega : 1 ≤ m' - fans.length)]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, List.length_singleton, ufan3FlatRec]
  have hsub : m' - fans.length - 1 = m' - (fans.length + 1) := by omega
  rw [hsub]

/-- Pure prefix extraction of `UFan3.ofUFan f` from `idMap` over IDs `0 .. k - 1`. -/
def extractUFans3Prefix (idMap : ℕ → Option (UComponent ℕ ℕ)) : ℕ → List (UFan3 ℕ ℕ)
  | 0 => []
  | k + 1 =>
    extractUFans3Prefix idMap k ++
      match idMap k with
      | some (.fan f) => [UFan3.ofUFan f]
      | _ => []

theorem extractUFans3Prefix_length_le (idMap : ℕ → Option (UComponent ℕ ℕ)) (k : ℕ) :
    (extractUFans3Prefix idMap k).length ≤ k := by
  induction k with
  | zero => simp [extractUFans3Prefix]
  | succ k ih =>
    simp only [extractUFans3Prefix, List.length_append]
    cases idMap k with
    | none => simp; omega
    | some g => cases g <;> simp <;> omega

theorem mem_extractUFans3Prefix {idMap : ℕ → Option (UComponent ℕ ℕ)} {k : ℕ} {f : UFan3 ℕ ℕ} :
    f ∈ extractUFans3Prefix idMap k ↔ ∃ id < k, ∃ f₀, idMap id = some (.fan f₀) ∧ f = UFan3.ofUFan f₀ := by
  induction k with
  | zero => simp [extractUFans3Prefix]
  | succ k ih =>
    simp only [extractUFans3Prefix, List.mem_append, ih]
    constructor
    · rintro (⟨id, hid, f₀, hmap, rfl⟩ | hlast)
      · exact ⟨id, by omega, f₀, hmap, rfl⟩
      · cases hm : idMap k with
        | none => rw [hm] at hlast; simp at hlast
        | some g =>
          rw [hm] at hlast
          cases g with
          | edge e => simp at hlast
          | fan f₀ =>
            simp only [List.mem_singleton] at hlast
            exact ⟨k, by omega, f₀, hm, hlast⟩
    · rintro ⟨id, hid, f₀, hmap, rfl⟩
      by_cases hlt : id < k
      · exact Or.inl ⟨id, hlt, f₀, hmap, rfl⟩
      · have heq : id = k := by omega
        subst heq
        right
        simp [hmap]

private theorem ufan3_ofUFan_inj {f₁ f₂ : UFan ℕ ℕ} (h : UFan3.ofUFan f₁ = UFan3.ofUFan f₂) :
    f₁ = f₂ := by
  cases f₁; cases f₂
  simp only [UFan3.ofUFan, UFan3.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := h
  rfl

theorem extractUFans3Prefix_nodup {idMap : ℕ → Option (UComponent ℕ ℕ)}
    (hinj : ∀ id₁ id₂ g, idMap id₁ = some g → idMap id₂ = some g → id₁ = id₂) (k : ℕ) :
    (extractUFans3Prefix idMap k).Nodup := by
  induction k with
  | zero => simp [extractUFans3Prefix]
  | succ k ih =>
    simp only [extractUFans3Prefix]
    cases hm : idMap k with
    | none => simpa using ih
    | some g =>
      cases g with
      | edge e => simpa using ih
      | fan f₀ =>
        rw [List.nodup_append]
        refine ⟨ih, List.nodup_singleton _, ?_⟩
        intro a ha b hb heq
        simp only [List.mem_singleton] at hb
        subst hb; subst heq
        obtain ⟨id, hid, f₁, hmap, huf⟩ := mem_extractUFans3Prefix.mp ha
        have hf : f₀ = f₁ := ufan3_ofUFan_inj huf
        subst hf
        have := hinj id k (.fan f₀) hmap hm
        omega

theorem extractUFans3Prefix_toFinset {cCfg : ColoringCfg} {uCfg : UCompCfg}
    {G : EdgeGraph ℕ ℕ} {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)}
    {ds : DictState} {freshId freeTop : ℕ} {compRecL freeL ownerL : List ℕ}
    (hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL) :
    (extractUFans3Prefix idMap cCfg.m).toFinset = ofUComponents U := by
  ext f
  simp only [List.mem_toFinset, mem_extractUFans3Prefix, mem_ofUComponents]
  constructor
  · rintro ⟨id, _, f₀, hmap, rfl⟩
    exact ⟨f₀, hI.id_mem_U id (.fan f₀) hmap, rfl⟩
  · rintro ⟨f₀, hf₀U, rfl⟩
    obtain ⟨id, hid, hmap⟩ := hI.U_mem_id (.fan f₀) hf₀U
    exact ⟨id, lt_of_lt_of_le hid hI.fresh_le, f₀, hmap, rfl⟩

/-- Leaf WordRAM procedure extracting all u-fans from `uCompDS` into flat 8-word `UFan3` records
in `outBuf[0 .. 8 * m' - 1]`, returning the number of extracted u-fans. -/
wram_def extractUFans3 (uH, m', outBuf) {
  compRec := mem[uH + 2]
  cnt := 0
  id := 0
  while id < m' {
    base := 8 * id
    kind := mem[compRec + base]
    if kind == 2 {
      dst := 8 * cnt
      v := mem[compRec + base + 1]
      mem[outBuf + dst] := v
      v := mem[compRec + base + 2]
      mem[outBuf + dst + 1] := v
      v := mem[compRec + base + 3]
      mem[outBuf + dst + 2] := v
      v := mem[compRec + base + 4]
      mem[outBuf + dst + 3] := v
      v := mem[compRec + base + 5]
      mem[outBuf + dst + 4] := v
      v := mem[compRec + base + 6]
      mem[outBuf + dst + 5] := v
      v := mem[compRec + base + 7]
      mem[outBuf + dst + 6] := v
      mem[outBuf + dst + 7] := v
      cnt := cnt + 1
    }
    id := id + 1
  }
  return cnt
}

theorem extractUFans3_noCalls (g : ℕ) : ¬ extractUFans3.DirectCalls g := by
  unfold extractUFans3; simp [Stmt.DirectCalls]

theorem extractUFans3_noRand : extractUFans3.NoRand := by
  unfold extractUFans3; simp [Stmt.NoRand]

/-- Specification of `extractUFans3`: leaves `uCompDS` unchanged and fills `outBuf[0 .. 8 * m' - 1]`
with `ufan3Buf cCfg.m fans`, where `fans.Nodup` and `fans.toFinset = ofUComponents U`. -/
def extractUFans3Spec (w : ℕ) :
    Spec (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × DictState) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, ds) args =>
    ⨆ (uH : ℕ) (outBuf : ℕ),
      ⌜args = [uH, cCfg.m, outBuf] ∧
        uH + 13 ≤ 2 ^ w ∧
        uCfg.compRec + 8 * cCfg.m ≤ 2 ^ w ∧
        outBuf + 8 * cCfg.m ≤ 2 ^ w ∧
        8 * cCfg.m + 16 < 2 ^ w⌝ *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.free outBuf (8 * cCfg.m)
  post := fun (cCfg, uCfg, G, χ, U, idMap, ds) args r =>
    ⨆ (uH : ℕ) (outBuf : ℕ),
      let fans := extractUFans3Prefix idMap cCfg.m
      ⌜args = [uH, cCfg.m, outBuf] ∧
        r = fans.length ∧
        fans.length ≤ cCfg.m ∧
        fans.Nodup ∧
        fans.toFinset = ofUComponents U⌝ *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.list outBuf (ufan3Buf cCfg.m fans)

/-- Explicit step bound for `extractUFans3`. -/
def extractUFans3Cost (m' : ℕ) : ℕ := 180 * m' + 40

theorem extractUFans3_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some extractUFans3) :
    MeetsPriv w p f ((extractUFans3Spec w).withCost fun x _ => extractUFans3Cost x.1.m) := by
  intro isPriv
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, ds⟩ with huH_fit hcomp_fit hout_fit h8m
  sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
  have hI := h; have hW := h_1
  have hm_eq : uCfg.m = cCfg.m := hI.m_eq
  have hcomp_len : compRecL.length = 8 * cCfg.m := hI.compRecL_len
  have hbuf0 : Assn.free outBuf (8 * cCfg.m) = Assn.list outBuf (ufan3Buf cCfg.m []) := by
    rw [ufan3Buf_nil]; rfl
  sep_apply hbuf0
  sep_words
  sep_step; simp only [UCompCfg.header, List.getElem_cons_succ, List.getElem_cons_zero] at hcompRec; subst hcompRec
  sep_step; sep_step
  have hnd_final := extractUFans3Prefix_nodup hI.id_inj cCfg.m
  have hfin_final := extractUFans3Prefix_toFinset hI
  have hlen_final := extractUFans3Prefix_length_le idMap cCfg.m
  sep_while (fun q : ℕ × ℕ × ℕ × ℕ × ℕ =>
    let id := q.1
    let fans := extractUFans3Prefix idMap id
    ⟨[uH, cCfg.m, outBuf, uCfg.compRec, fans.length, id, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2], (),
      id ≤ cCfg.m,
      180 * (cCfg.m - id) + 20,
      [Assn.list uH (uCfg.header freshId freeTop),
       Assn.list uCfg.compRec compRecL,
       Assn.list uCfg.freeId freeL,
       Assn.list uCfg.edgeOwner ownerL,
       idxSet uCfg.activeFans uCfg.m (fanIdSet uCfg.m idMap),
       dllBuckets uCfg.ueHead uCfg.uePrev uCfg.ueNext (uCfg.κ + 1) uCfg.m (ueBucket uCfg.m idMap),
       vsets uCfg.cbarH (uCfg.cbarVSetCfg cCfg.n) (cbarVSetState cCfg G χ U),
       Assn.list outBuf (ufan3Buf cCfg.m fans)]⟩)
    (fun q => cCfg.m - q.1) from (0, 0, 0, 0, 0) with ⟨id, b0, k0, d0, v0⟩
  · have hfans_le : (extractUFans3Prefix idMap id).length ≤ id :=
      extractUFans3Prefix_length_le idMap id
    have hfans_lt : (extractUFans3Prefix idMap id).length < cCfg.m := by omega
    have hk_eq : compRecL[8 * id]'(by omega) = (compRecord (idMap id)).getD 0 0 := by
      have := hI.compRecL_eq id (by omega) 0 (by omega)
      rw [Nat.add_zero, List.getD_eq_getElem _ _ (by omega)] at this
      exact this
    sep_step
    sep_step
    sep_step
    · cases hmap : idMap id with
      | none =>
        rw [hmap] at hk_eq
        simp [compRecord] at hk_eq
        omega
      | some g =>
        cases g with
        | edge e =>
          rw [hmap] at hk_eq
          simp [compRecord] at hk_eq
          omega
        | fan fn =>
          have hget : ∀ j (hj : j < 8), compRecL[8 * id + j]'(by omega) =
              (compRecord (some (.fan fn))).getD j 0 := fun j hj => by
            have := hI.compRecL_eq id (by omega) j hj
            rw [hmap, List.getD_eq_getElem _ _ (by omega)] at this
            exact this
          have h1 : compRecL[8 * id + 1]'(by omega) = fn.center := by simpa [compRecord] using hget 1 (by omega)
          have h2 : compRecL[8 * id + 2]'(by omega) = fn.leaf₁ := by simpa [compRecord] using hget 2 (by omega)
          have h3 : compRecL[8 * id + 3]'(by omega) = fn.leaf₂ := by simpa [compRecord] using hget 3 (by omega)
          have h4 : compRecL[8 * id + 4]'(by omega) = fn.edge₁ := by simpa [compRecord] using hget 4 (by omega)
          have h5 : compRecL[8 * id + 5]'(by omega) = fn.edge₂ := by simpa [compRecord] using hget 5 (by omega)
          have h6 : compRecL[8 * id + 6]'(by omega) = fn.alpha := by simpa [compRecord] using hget 6 (by omega)
          have h7 : compRecL[8 * id + 7]'(by omega) = fn.beta := by simpa [compRecord] using hget 7 (by omega)
          have hpref : extractUFans3Prefix idMap (id + 1) =
              extractUFans3Prefix idMap id ++ [UFan3.ofUFan fn] := by
            simp [extractUFans3Prefix, hmap]
          have hset8 := ufan3Buf_append_set (m' := cCfg.m)
            (fans := extractUFans3Prefix idMap id) (UFan3.ofUFan fn) hfans_lt
          have hbuf_len : (ufan3Buf cCfg.m (extractUFans3Prefix idMap id)).length = 8 * cCfg.m :=
            ufan3Buf_length (by omega)
          sep_run
          rw [hpref, ← hset8]; simp only [UFan3.ofUFan, h1, h2, h3, h4, h5, h6, h7, hdst, hv, hv_1, hv_2, hv_3, hv_4, hv_5, hv_6]
    · have hnotfan : match idMap id with | some (.fan _) => False | _ => True := by
        cases hmap : idMap id with
        | none => trivial
        | some g =>
          cases g with
          | edge _ => trivial
          | fan fn =>
            rw [hmap] at hk_eq
            simp [compRecord] at hk_eq
            omega
      have hpref : extractUFans3Prefix idMap (id + 1) = extractUFans3Prefix idMap id := by
        simp only [extractUFans3Prefix]
        cases hmap : idMap id with
        | none => simp
        | some g =>
          cases g with
          | edge _ => simp
          | fan _ => rw [hmap] at hnotfan; exact False.elim hnotfan
      sep_run
  · have hid_eq : id = cCfg.m := by omega
    subst hid_eq
    sep_apply uCompDS_intro hI hW
    sep_run
  · unfold extractUFans3Cost; omega

/-! ### 3. `countSubUncol`: count uncolored edges of `x.graph` along `x.sub` in `O(m')` steps -/

/-- Pure prefix count of uncolored edges in `col` along the first `k` entries of `sub`. -/
def countSubUncolPrefix (sub col : List ℕ) (k : ℕ) : ℕ :=
  ((sub.take k).filter fun e => decide (col.getD e 0 = 0)).length

theorem countSubUncolPrefix_zero (sub col : List ℕ) :
    countSubUncolPrefix sub col 0 = 0 := rfl

theorem countSubUncolPrefix_succ {sub col : List ℕ} {k : ℕ} (hk : k < sub.length) :
    countSubUncolPrefix sub col (k + 1) =
      countSubUncolPrefix sub col k + (if col.getD (sub.getD k 0) 0 = 0 then 1 else 0) := by
  unfold countSubUncolPrefix
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.filter_append, List.filter_cons, List.filter_nil,
    List.length_append, List.getD_eq_getElem _ _ hk]
  split_ifs <;> simp_all

theorem countSubUncolPrefix_le (sub col : List ℕ) (k : ℕ) :
    countSubUncolPrefix sub col k ≤ k := by
  unfold countSubUncolPrefix
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem countSubUncolPrefix_full {x : ExtendToInput}
    (hnd : x.sub.Nodup) (hsub : ∀ e ∈ x.sub, e < x.es.length) :
    countSubUncolPrefix x.sub x.col x.sub.length =
      (x.graph.uncolored (colOfList x.es.length x.col)).card := by
  unfold countSubUncolPrefix
  rw [List.take_length]
  set filt := x.sub.filter fun e => decide (x.col.getD e 0 = 0)
  have hnd_f : filt.Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hnd_f]
  refine Finset.card_bij (fun e he => ⟨e, hsub e (List.mem_filter.mp (List.mem_toFinset.mp he)).1⟩)
    ?_ ?_ ?_
  · intro e he
    have hmem := List.mem_filter.mp (List.mem_toFinset.mp he)
    have hc : x.col.getD e 0 = 0 := of_decide_eq_true hmem.2
    rw [EdgeGraph.mem_uncolored]
    refine ⟨?_, by simp [colOfList, List.getD_eq_getElem?_getD] at hc ⊢; exact hc⟩
    change (⟨e, hsub e hmem.1⟩ : Fin x.es.length) ∈ subFinset x.es x.sub
    exact (mem_subFinset_iff x.es x.sub _).mpr hmem.1
  · intro e₁ _ e₂ _ h
    exact congrArg Fin.val h
  · intro e he
    rw [EdgeGraph.mem_uncolored] at he
    have hmem : e.val ∈ x.sub := (mem_subFinset_iff x.es x.sub e).mp he.1
    have hc : x.col.getD e.val 0 = 0 := by
      have h2 := he.2
      simp only [colOfList] at h2
      split_ifs at h2 with h0
      · exact h0
    exact ⟨e.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hmem, decide_eq_true hc⟩), rfl⟩

/-- Leaf WordRAM procedure counting uncolored edges of `x.graph` along `sP[0 .. m' - 1]` in `cP`. -/
wram_def countSubUncol (sP, m', cP) {
  cnt := 0
  i := 0
  while i < m' {
    e := mem[sP + i]
    c := mem[cP + e]
    if c == 0 {
      cnt := cnt + 1
    }
    i := i + 1
  }
  return cnt
}

theorem countSubUncol_noCalls (g : ℕ) : ¬ countSubUncol.DirectCalls g := by
  unfold countSubUncol; simp [Stmt.DirectCalls]

theorem countSubUncol_noRand : countSubUncol.NoRand := by
  unfold countSubUncol; simp [Stmt.NoRand]

/-- Specification of `countSubUncol`: returns `(x.graph.uncolored (colOfList x.es.length x.col)).card`. -/
def countSubUncolSpec (w : ℕ) : Spec ExtendToInput where
  pre x args :=
    ⨆ (sP : ℕ) (cP : ℕ),
      ⌜args = [sP, x.sub.length, cP] ∧
        x.sub.Nodup ∧
        (∀ e ∈ x.sub, e < x.es.length) ∧
        x.col.length = x.es.length ∧
        x.sub.length + 2 < 2 ^ w ∧
        sP + x.sub.length ≤ 2 ^ w ∧
        cP + x.es.length ≤ 2 ^ w⌝ *
      Assn.list sP x.sub *
      Assn.list cP x.col
  post x args r :=
    ⨆ (sP : ℕ) (cP : ℕ),
      ⌜args = [sP, x.sub.length, cP] ∧
        r = (x.graph.uncolored (colOfList x.es.length x.col)).card⌝ *
      Assn.list sP x.sub *
      Assn.list cP x.col

/-- Explicit step bound for `countSubUncol`. -/
def countSubUncolCost (m' : ℕ) : ℕ := 35 * m' + 25

theorem countSubUncol_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some countSubUncol) :
    MeetsPriv w p f ((countSubUncolSpec w).withCost fun x _ => countSubUncolCost x.sub.length) := by
  intro isPriv
  sep_enter x with hnd hsub hcol hm'_lt hsP_fit hcP_fit
  sep_words
  sep_step; sep_step
  sep_while (fun q : ℕ × ℕ × ℕ =>
    ⟨[sP, x.sub.length, cP, countSubUncolPrefix x.sub x.col q.1, q.1, q.2.1, q.2.2], (),
      q.1 ≤ x.sub.length,
      35 * (x.sub.length - q.1) + 15,
      [Assn.list sP x.sub, Assn.list cP x.col]⟩)
    (fun q => x.sub.length - q.1) from (0, 0, 0) with ⟨i, e0, c0⟩
  · have he_lt : x.sub[i]'(by omega) < x.col.length :=
      hcol.symm ▸ hsub _ (List.getElem_mem (by omega))
    have hcnt_le : countSubUncolPrefix x.sub x.col i ≤ i :=
      countSubUncolPrefix_le x.sub x.col i
    have hsub_i : x.sub.getD i 0 = x.sub[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hcol_i : x.col.getD (x.sub[i]'(by omega)) 0 = x.col[x.sub[i]'(by omega)]'he_lt :=
      List.getD_eq_getElem _ _ he_lt
    have hstep := countSubUncolPrefix_succ (col := x.col) (k := i) (by omega)
    rw [hsub_i, hcol_i] at hstep
    sep_run
    · subst he; subst hc; split_ifs at hstep <;> omega
    · subst he; subst hc; split_ifs at hstep <;> omega
  · have hi_eq : i = x.sub.length := by omega
    subst hi_eq
    have hfull := countSubUncolPrefix_full hnd hsub
    sep_run
  · unfold countSubUncolCost; omega

end VizingDet.Prog
