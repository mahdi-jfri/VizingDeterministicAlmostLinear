module

public import VizingDet.Sec8.UFan3Def
public import Vizing.DS.IdxSet
public import WordRAM.Syntax

/-!
# Section 8 `UFan3DS` initialization, read, scan, and `Find-U-Fan_𝒰` operations

Implements and verifies the `O(1)` empty initialization, `O(1)` read/match operations, `O(|𝒰|)`
scan/copy operation, and `O(1)`-oracle `Find-U-Fan_𝒰(x, c)` query on `UFan3DS`
(`prelim.tex`, Section 3.5; `ds.tex`, Section 8):

* `u3WriteHeader (uH, recBase, freeIdBase, edgeOwnerBase, activeFansBase, m, mu, D)`: writes the
  9-word header `[0, 0, recBase, freeIdBase, edgeOwnerBase, activeFansBase, m, mu, D]` from
  `Assn.free uH 9` in `O(1)` (`MeetsPriv`).
* `u3Init (fIdxInit) (uH)`: creates an empty `UFan3DS` (`U = ∅`, proving `IsInitializeResult ∅`)
  in `O(1)` (`MeetsPriv`, 0 dictionary calls).
* `u3Count (fIdxSize) (uH)`: returns `|𝒰|` in `O(1)` (`MeetsPriv`).
* `u3GetActiveId (fIdxGet) (uH, i)`: returns the `i`-th active slot ID in `O(1)` (`MeetsPriv`).
* `u3CopyActiveIds (fIdxCopy) (uH, dst)`: copies all `|𝒰|` active slot IDs to `dst` in
  `O(|𝒰| + 1)` (`MeetsPriv`), enabling `O(|𝒰|)` scans over the collection.
* `u3ReadRec (uH, id, outBuf)`: copies the 9-word record `[live, u, v, w, e1, e2, cu, cv, cw]`
  of slot `id` into `outBuf[0..8]` and returns `live` in `O(1)` (`MeetsPriv`).
* `u3ReadOwner (uH, e)`: reads `edgeOwner[e]` (`id + 1` or `0`) in `O(1)` (`MeetsPriv`).
* `u3SlotMatch (uH, id, u, v, wv, e1, e2, cu, cv, cw)`: returns `1` iff live slot `id` matches
  the 8-field u-fan tuple `⟨u, v, wv, e1, e2, cu, cv, cw⟩`, else `0`, in `O(1)` (`MeetsPriv`).
* `u3FindUFan (fLookup) (uH, x, c)`: implements `Find-U-Fan_𝒰(x, c)` via `rdictLookup(D, 4*x+1, c)`
  in `O(1)` oracle time (`OMeets`, 1 dictionary lookup), proving `IsFindUFanResult`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing Vizing.DS9

namespace VizingDet.Sec8

/-! ### `u3WriteHeader`: write 9-word header for empty collection -/

/-- Write the 9-word `UFan3Cfg` header `[0, 0, recBase, freeIdBase, edgeOwnerBase, activeFansBase,
m, mu, D]` at `uH .. uH + 8` in `O(1)` time. -/
wram_def u3WriteHeader (uH, recBase, freeIdBase, edgeOwnerBase, activeFansBase, m, mu, D) {
  mem[uH] := 0
  mem[uH + 1] := 0
  mem[uH + 2] := recBase
  mem[uH + 3] := freeIdBase
  mem[uH + 4] := edgeOwnerBase
  mem[uH + 5] := activeFansBase
  mem[uH + 6] := m
  mem[uH + 7] := mu
  mem[uH + 8] := D
  return 0
}

/-- Specification of `u3WriteHeader`: turns `Assn.free uH 9` into `Assn.list uH (uCfg.header 0 0)`. -/
def u3WriteHeaderSpec : Spec UFan3Cfg where
  pre := fun uCfg args => ⨆ (uH : ℕ),
    ⌜args = [uH, uCfg.recBase, uCfg.freeIdBase, uCfg.edgeOwnerBase, uCfg.activeFansBase,
      uCfg.m, uCfg.μ, uCfg.dictH]⌝ *
    Assn.free uH 9
  post := fun uCfg args r => ⨆ (uH : ℕ),
    ⌜args = [uH, uCfg.recBase, uCfg.freeIdBase, uCfg.edgeOwnerBase, uCfg.activeFansBase,
      uCfg.m, uCfg.μ, uCfg.dictH] ∧ r = 0⌝ *
    Assn.list uH (uCfg.header 0 0)

theorem u3WriteHeader_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 8 < 2 ^ w)
    (hp : p.procs[f]? = some u3WriteHeader) :
    MeetsPriv w p f (u3WriteHeaderSpec.withCost fun _ _ => 80) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter uCfg
  rw [Assn.free]
  sep_words
  sep_run

/-! ### `u3Init`: `O(1)` creation of an empty collection (`IsInitializeResult`) -/

/-- Initialize an empty `UFan3DS` (`U = ∅`) from zeroed backing memory and written header
`uCfg.header 0 0` in `O(1)` time (0 dictionary calls). -/
wram_def u3Init (fIdxInit : ℕ) (uH) {
  af := mem[uH + 5]
  m := mem[uH + 6]
  r := fIdxInit(af, m)
  return 0
}

/-- Specification of `u3Init`: builds `ufan3DS` for `U = ∅` (with `IsInitializeResult ∅`) in
`O(1)` time (`MeetsPriv`, zero dictionary calls). -/
def u3InitSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × DictState) where
  pre := fun (uCfg, G, ds) args => ⨆ (uH : ℕ),
    ⌜args = [uH] ∧
      G.edges = Finset.range uCfg.m ∧
      (∀ e ∈ G.edges, ∀ x ∈ G.ends e, x < uCfg.n) ∧
      ufan3ReadyState uCfg.dictH uCfg.dictK ds ∧
      16 * uCfg.m ≤ uCfg.dictK ∧
      SubDictColorsFit uCfg.μ ds ∧
      SubDictKeysFit uCfg.n ds ∧
      UFan3WordOk w uCfg⌝ *
    Assn.list uH (uCfg.header 0 0) *
    Assn.free uCfg.recBase (9 * uCfg.m) *
    Assn.free uCfg.freeIdBase uCfg.m *
    Assn.free uCfg.edgeOwnerBase uCfg.m *
    Assn.free uCfg.activeFansBase (2 * uCfg.m + 2)
  post := fun (uCfg, G, ds) args r => ⨆ (uH : ℕ),
    ⌜args = [uH] ∧ r = 0 ∧ IsInitializeResult (∅ : Finset (UFan3 ℕ ℕ))⌝ *
    ufan3DS w uH uCfg G ∅ (fun _ => none) ds

theorem u3Init_meetsPriv {w : ℕ} {p : Program} {f fIdxInit : ℕ} (hw : 8 < 2 ^ w)
    (hp : p.procs[f]? = some (u3Init fIdxInit))
    (hIdxInit : MeetsPriv w p fIdxInit (idxSetInitSpec.withCost fun _ _ => 12)) :
    MeetsPriv w p f ((u3InitSpec w).withCost fun _ _ => 45) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdx := hIdxInit isPriv
  sep_enter ⟨uCfg, G, ds⟩ with hE hends hready hcap hfit hkfit hW
  sep_words
  sep_step; dsimp [UFan3Cfg.header] at haf; subst haf
  sep_step; dsimp [UFan3Cfg.header] at hm; subst hm
  sep_step from uCfg.m
  rw [Assn.free, Assn.free, Assn.free]
  rw [← ufan3IdSet_none uCfg.m]
  have hI := UFan3Inv.empty hE hends hready hcap hfit hkfit
  sep_apply ufan3DS_intro hI hW
  sep_run

/-! ### `u3Count`, `u3GetActiveId`, `u3CopyActiveIds`: `O(1)` / `O(|𝒰|)` scan operations -/

/-- Return the number of live u-fans `|𝒰|` in `O(1)` time. -/
wram_def u3Count (fIdxSize : ℕ) (uH) {
  af := mem[uH + 5]
  sz := fIdxSize(af)
  return sz
}

/-- Specification of `u3Count`: returns `U.card`. -/
def u3CountSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × DictState) where
  pre := fun (uCfg, G, U, idMap, ds) args => ⨆ (uH : ℕ),
    ⌜args = [uH]⌝ * ufan3DS w uH uCfg G U idMap ds
  post := fun (uCfg, G, U, idMap, ds) args r => ⨆ (uH : ℕ),
    ⌜args = [uH] ∧ r = U.card⌝ * ufan3DS w uH uCfg G U idMap ds

theorem u3Count_meetsPriv {w : ℕ} {p : Program} {f fIdxSize : ℕ} (hw : 8 < 2 ^ w)
    (hp : p.procs[f]? = some (u3Count fIdxSize))
    (hIdxSize : MeetsPriv w p fIdxSize (idxSetSizeSpec.withCost fun _ _ => 10)) :
    MeetsPriv w p f ((u3CountSpec w).withCost fun _ _ => 35) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hSize := hIdxSize isPriv
  sep_enter ⟨uCfg, G, U, idMap, ds⟩
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  sep_step; dsimp [UFan3Cfg.header] at haf; subst haf
  sep_step from (uCfg.m, ufan3IdSet uCfg.m idMap)
  sep_apply ufan3DS_intro h h_1
  sep_run

/-- Return the `i`-th active u-fan slot ID (`0 ≤ i < |𝒰|`) in `O(1)` time. -/
wram_def u3GetActiveId (fIdxGet : ℕ) (uH, i) {
  af := mem[uH + 5]
  id := fIdxGet(af, i)
  return id
}

/-- Specification of `u3GetActiveId`: returns a live slot `id < uCfg.m` with `∃ f, idMap id = some f`. -/
def u3GetActiveIdSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × DictState) where
  pre := fun (uCfg, G, U, idMap, ds) args => ⨆ (uH : ℕ) (i : ℕ),
    ⌜args = [uH, i] ∧ i < U.card⌝ * ufan3DS w uH uCfg G U idMap ds
  post := fun (uCfg, G, U, idMap, ds) args id => ⨆ (uH : ℕ) (i : ℕ),
    ⌜args = [uH, i] ∧ id < uCfg.m ∧ ∃ f, idMap id = some f ∧ f ∈ U⌝ *
    ufan3DS w uH uCfg G U idMap ds

theorem u3GetActiveId_meetsPriv {w : ℕ} {p : Program} {f fIdxGet : ℕ} (hw : 8 < 2 ^ w)
    (hp : p.procs[f]? = some (u3GetActiveId fIdxGet))
    (hIdxGet : MeetsPriv w p fIdxGet (idxSetGetSpec.withCost fun _ _ => 14)) :
    MeetsPriv w p f ((u3GetActiveIdSpec w).withCost fun _ _ => 40) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hGet := hIdxGet isPriv
  sep_enter ⟨uCfg, G, U, idMap, ds⟩ with hi
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hcard : (ufan3IdSet uCfg.m idMap).card = U.card := h.card_idSet_eq
  sep_step; dsimp [UFan3Cfg.header] at haf; subst haf
  sep_step from (uCfg.m, ufan3IdSet uCfg.m idMap) with hid_mem
  obtain ⟨hid_lt, f, hf⟩ := mem_ufan3IdSet.mp hid_mem
  sep_apply ufan3DS_intro h h_1
  sep_run
  exact ⟨f, hf, h.id_mem_U id f hf⟩

/-- Copy all `|𝒰|` live u-fan slot IDs into `dst[0 .. |𝒰| - 1]` and return `|𝒰|`, in `O(|𝒰| + 1)`
time. Together with `u3ReadRec`, this lets callers scan the collection `𝒰` in `O(|𝒰|)` time. -/
wram_def u3CopyActiveIds (fIdxCopy : ℕ) (uH, dst) {
  af := mem[uH + 5]
  sz := fIdxCopy(af, dst)
  return sz
}

/-- Specification of `u3CopyActiveIds`: copies a duplicate-free list `l` of all live slot IDs
(`l.toFinset = ufan3IdSet uCfg.m idMap`) into `dst`, returning `U.card`, in `O(|𝒰| + 1)` time. -/
def u3CopyActiveIdsSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × DictState × List ℕ) where
  pre := fun (uCfg, G, U, idMap, ds, dstL) args => ⨆ (uH : ℕ) (dst : ℕ),
    ⌜args = [uH, dst] ∧ dstL.length = U.card⌝ *
    ufan3DS w uH uCfg G U idMap ds * Assn.list dst dstL
  post := fun (uCfg, G, U, idMap, ds, _) args sz => ⨆ (uH : ℕ) (dst : ℕ) (l : List ℕ),
    ⌜args = [uH, dst] ∧ sz = U.card ∧ l.Nodup ∧ l.toFinset = ufan3IdSet uCfg.m idMap⌝ *
    ufan3DS w uH uCfg G U idMap ds * Assn.list dst l

theorem u3CopyActiveIds_meetsPriv {w : ℕ} {p : Program} {f fIdxCopy : ℕ} (hw : 8 < 2 ^ w)
    (hp : p.procs[f]? = some (u3CopyActiveIds fIdxCopy))
    (hIdxCopy : MeetsPriv w p fIdxCopy (idxSetCopySpec.withCost fun x _ => 30 * x.2.1.card + 25)) :
    MeetsPriv w p f ((u3CopyActiveIdsSpec w).withCost fun x _ => 30 * x.2.2.1.card + 55) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hCopy := hIdxCopy isPriv
  sep_enter ⟨uCfg, G, U, idMap, ds, dstL⟩ with hlen
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hcard : (ufan3IdSet uCfg.m idMap).card = U.card := h.card_idSet_eq
  sep_step; dsimp [UFan3Cfg.header] at haf; subst haf
  sep_step from (uCfg.m, ufan3IdSet uCfg.m idMap, dstL) with hnd hfin
  sep_apply ufan3DS_intro h h_1
  sep_run

/-! ### `u3ReadRec`, `u3ReadOwner`, `u3SlotMatch`: `O(1)` slot and edge-owner reads -/

/-- Copy the 9-word record `[live, u, v, wv, e1, e2, cu, cv, cw]` of slot `id` into
`outBuf[0 .. 8]` and return `live` (`0` or `1`) in `O(1)` time. -/
wram_def u3ReadRec (uH, id, outBuf) {
  recBase := mem[uH + 2]
  base := recBase + 9 * id
  w0 := mem[base]
  mem[outBuf] := w0
  mem[outBuf + 1] := mem[base + 1]
  mem[outBuf + 2] := mem[base + 2]
  mem[outBuf + 3] := mem[base + 3]
  mem[outBuf + 4] := mem[base + 4]
  mem[outBuf + 5] := mem[base + 5]
  mem[outBuf + 6] := mem[base + 6]
  mem[outBuf + 7] := mem[base + 7]
  mem[outBuf + 8] := mem[base + 8]
  return w0
}

/-- Specification of `u3ReadRec`: writes `ufan3Record (idMap id)` into `outBuf[0..8]` and returns
`1` if `idMap id` is `some f` or `0` if `none`. -/
def u3ReadRecSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × DictState × List ℕ) where
  pre := fun (uCfg, G, U, idMap, ds, outL) args => ⨆ (uH : ℕ) (id : ℕ) (outBuf : ℕ),
    ⌜args = [uH, id, outBuf] ∧ id < uCfg.m ∧ outL.length = 9⌝ *
    ufan3DS w uH uCfg G U idMap ds * Assn.list outBuf outL
  post := fun (uCfg, G, U, idMap, ds, _) args live => ⨆ (uH : ℕ) (id : ℕ) (outBuf : ℕ),
    ⌜args = [uH, id, outBuf] ∧ live = (ufan3Record (idMap id)).getD 0 0 ∧
      (live = 0 ↔ idMap id = none) ∧ (live = 1 ↔ (idMap id).isSome)⌝ *
    ufan3DS w uH uCfg G U idMap ds * Assn.list outBuf (ufan3Record (idMap id))

theorem u3ReadRec_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 9 < 2 ^ w)
    (hp : p.procs[f]? = some u3ReadRec) :
    MeetsPriv w p f ((u3ReadRecSpec w).withCost fun _ _ => 135) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨uCfg, G, U, idMap, ds, outL⟩ with hid hout
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hrlen := h.recL_len
  have hbound : uCfg.recBase + 9 * uCfg.m ≤ 2 ^ w := h_1.rec_bound
  have h9id : 9 * id + 9 ≤ recL.length := by omega
  have hget : ∀ j (hj : j < 9), recL[9 * id + j]'(by omega) = (ufan3Record (idMap id)).getD j 0 := by
    intro j hj
    have := h.recL_eq id hid j hj
    rwa [List.getD_eq_getElem _ _ (by omega)] at this
  sep_step; dsimp [UFan3Cfg.header] at hrecBase; subst hrecBase
  sep_step; subst hbase
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  subst hw0
  have hlist_eq :
      (((((((((outL.set 0 recL[9 * id]).set 1 recL[9 * id + 1]).set 2 recL[9 * id + 2]).set
        3 recL[9 * id + 3]).set 4 recL[9 * id + 4]).set 5 recL[9 * id + 5]).set
        6 recL[9 * id + 6]).set 7 recL[9 * id + 7]).set 8 recL[9 * id + 8]) =
      ufan3Record (idMap id) := by
    refine List.ext_getElem (by simp [hout]) fun j hj1 hj2 => ?_
    have hj9 : j < 9 := by simp at hj2; exact hj2
    have hr := hget j hj9
    rw [List.getD_eq_getElem _ _ hj2] at hr
    rw [← hr]
    interval_cases j <;> simp [List.getElem_set_self, List.getElem_set_ne]
  sep_apply (show Assn.list outBuf
      (((((((((outL.set 0 recL[9 * id]).set 1 recL[9 * id + 1]).set 2 recL[9 * id + 2]).set
        3 recL[9 * id + 3]).set 4 recL[9 * id + 4]).set 5 recL[9 * id + 5]).set
        6 recL[9 * id + 6]).set 7 recL[9 * id + 7]).set 8 recL[9 * id + 8]) =
      Assn.list outBuf (ufan3Record (idMap id)) by rw [hlist_eq])
  have hget0 : recL[9 * id]'(by omega) = (ufan3Record (idMap id)).getD 0 0 := hget 0 (by omega)
  sep_apply ufan3DS_intro h h_1
  sep_run
  · rw [hget0]; cases idMap id <;> simp [ufan3Record]
  · rw [hget0]; cases idMap id <;> simp [ufan3Record]

/-- Read `edgeOwner[e]` (`id + 1` if owned by live u-fan `id`, `0` if free) in `O(1)` time. -/
wram_def u3ReadOwner (uH, e) {
  ownerBase := mem[uH + 4]
  return mem[ownerBase + e]
}

/-- Specification of `u3ReadOwner`. -/
def u3ReadOwnerSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × DictState) where
  pre := fun (uCfg, G, U, idMap, ds) args => ⨆ (uH : ℕ) (e : ℕ),
    ⌜args = [uH, e] ∧ e < uCfg.m⌝ * ufan3DS w uH uCfg G U idMap ds
  post := fun (uCfg, G, U, idMap, ds) args r => ⨆ (uH : ℕ) (e : ℕ),
    ⌜args = [uH, e] ∧
      (r = 0 ↔ ∀ id f, idMap id = some f → e ∉ f.edges) ∧
      (∀ id, r = id + 1 ↔ ∃ f, idMap id = some f ∧ e ∈ f.edges)⌝ *
    ufan3DS w uH uCfg G U idMap ds

theorem u3ReadOwner_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 8 < 2 ^ w)
    (hp : p.procs[f]? = some u3ReadOwner) :
    MeetsPriv w p f ((u3ReadOwnerSpec w).withCost fun _ _ => 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨uCfg, G, U, idMap, ds⟩ with he
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hol := h.ownerL_len
  have hoe : ownerL[e]'(by wr_omega) = ownerL.getD e 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  sep_step; dsimp [UFan3Cfg.header] at hownerBase; subst hownerBase
  sep_run
  sep_apply ufan3DS_intro h h_1
  sep_entail
  · rw [hoe]; exact h.ownerL_zero e he
  · intro id; rw [hoe]; exact h.ownerL_pos e he id

/-- Test whether live slot `id` equals `⟨u, v, wv, e1, e2, cu, cv, cw⟩`, returning `1` if so and
`0` otherwise, in `O(1)` time. -/
wram_def u3SlotMatch (uH, id, u, v, wv, e1, e2, cu, cv, cw) {
  recBase := mem[uH + 2]
  base := recBase + 9 * id
  x := mem[base]
  if x == 1 { skip } else { return 0 }
  x := mem[base + 1]
  if x == u { skip } else { return 0 }
  x := mem[base + 2]
  if x == v { skip } else { return 0 }
  x := mem[base + 3]
  if x == wv { skip } else { return 0 }
  x := mem[base + 4]
  if x == e1 { skip } else { return 0 }
  x := mem[base + 5]
  if x == e2 { skip } else { return 0 }
  x := mem[base + 6]
  if x == cu { skip } else { return 0 }
  x := mem[base + 7]
  if x == cv { skip } else { return 0 }
  x := mem[base + 8]
  if x == cw { return 1 } else { return 0 }
}

/-- Specification of `u3SlotMatch`. -/
def u3SlotMatchSpec (w : ℕ) :
    Spec (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ)) × DictState) where
  pre := fun (uCfg, G, U, idMap, ds) args =>
    ⨆ (uH : ℕ) (id : ℕ) (u : ℕ) (v : ℕ) (wv : ℕ) (e1 : ℕ) (e2 : ℕ)
      (cu : ℕ) (cv : ℕ) (cw : ℕ),
    ⌜args = [uH, id, u, v, wv, e1, e2, cu, cv, cw] ∧ id < uCfg.m⌝ *
    ufan3DS w uH uCfg G U idMap ds
  post := fun (uCfg, G, U, idMap, ds) args r =>
    ⨆ (uH : ℕ) (id : ℕ) (u : ℕ) (v : ℕ) (wv : ℕ) (e1 : ℕ) (e2 : ℕ)
      (cu : ℕ) (cv : ℕ) (cw : ℕ),
    ⌜args = [uH, id, u, v, wv, e1, e2, cu, cv, cw] ∧
      (r = 1 ↔ idMap id = some ⟨u, v, wv, e1, e2, cu, cv, cw⟩) ∧ (r = 0 ∨ r = 1)⌝ *
    ufan3DS w uH uCfg G U idMap ds

/-- Helper: pure characterization of the 9-word equality check on `ufan3Record`. -/
private theorem ufan3Record_eq_iff (x : Option (UFan3 ℕ ℕ)) (u v wv e1 e2 cu cv cw : ℕ) :
    ((ufan3Record x).getD 0 0 = 1 ∧ (ufan3Record x).getD 1 0 = u ∧
     (ufan3Record x).getD 2 0 = v ∧ (ufan3Record x).getD 3 0 = wv ∧
     (ufan3Record x).getD 4 0 = e1 ∧ (ufan3Record x).getD 5 0 = e2 ∧
     (ufan3Record x).getD 6 0 = cu ∧ (ufan3Record x).getD 7 0 = cv ∧
     (ufan3Record x).getD 8 0 = cw) ↔
    x = some ⟨u, v, wv, e1, e2, cu, cv, cw⟩ := by
  cases x with
  | none => simp [ufan3Record]
  | some f =>
    cases f
    simp [ufan3Record]

theorem u3SlotMatch_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 9 < 2 ^ w)
    (hp : p.procs[f]? = some u3SlotMatch) :
    MeetsPriv w p f ((u3SlotMatchSpec w).withCost fun _ _ => 185) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨uCfg, G, U, idMap, ds⟩ with hid
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hrlen := h.recL_len
  have hbound : uCfg.recBase + 9 * uCfg.m ≤ 2 ^ w := h_1.rec_bound
  have h9id : 9 * id + 9 ≤ recL.length := by omega
  have hget : ∀ j (hj : j < 9), recL[9 * id + j]'(by omega) = (ufan3Record (idMap id)).getD j 0 := by
    intro j hj
    have := h.recL_eq id hid j hj
    rwa [List.getD_eq_getElem _ _ (by omega)] at this
  have hiff := ufan3Record_eq_iff (idMap id) u v wv e1 e2 cu cv cw
  sep_step; dsimp [UFan3Cfg.header] at hrecBase; subst hrecBase
  sep_step; subst hbase
  sep_step; sep_step
  · sep_step; sep_step; sep_step
    · sep_step; sep_step; sep_step
      · sep_step; sep_step; sep_step
        · sep_step; sep_step; sep_step
          · sep_step; sep_step; sep_step
            · sep_step; sep_step; sep_step
              · sep_step; sep_step; sep_step
                · sep_step; sep_step; sep_step
                  · sep_apply ufan3DS_intro h h_1; sep_run
                    simp only [true_iff, ← hiff]
                    exact ⟨(hget 0 (by omega)).symm.trans (hx.symm.trans hcond),
                      (hget 1 (by omega)).symm.trans (hx_1.symm.trans hcond_1),
                      (hget 2 (by omega)).symm.trans (hx_2.symm.trans hcond_2),
                      (hget 3 (by omega)).symm.trans (hx_3.symm.trans hcond_3),
                      (hget 4 (by omega)).symm.trans (hx_4.symm.trans hcond_4),
                      (hget 5 (by omega)).symm.trans (hx_5.symm.trans hcond_5),
                      (hget 6 (by omega)).symm.trans (hx_6.symm.trans hcond_6),
                      (hget 7 (by omega)).symm.trans (hx_7.symm.trans hcond_7),
                      (hget 8 (by omega)).symm.trans (hx_8.symm.trans hcond_8)⟩
                  · sep_apply ufan3DS_intro h h_1; sep_run
                    simp only [Nat.zero_ne_one, false_iff, ← hiff]
                    intro ha; exact hcond_8 (hx_8.trans ((hget 8 (by omega)).trans ha.2.2.2.2.2.2.2.2))
                · sep_apply ufan3DS_intro h h_1; sep_run
                  simp only [Nat.zero_ne_one, false_iff, ← hiff]
                  intro ha; exact hcond_7 (hx_7.trans ((hget 7 (by omega)).trans ha.2.2.2.2.2.2.2.1))
              · sep_apply ufan3DS_intro h h_1; sep_run
                simp only [Nat.zero_ne_one, false_iff, ← hiff]
                intro ha; exact hcond_6 (hx_6.trans ((hget 6 (by omega)).trans ha.2.2.2.2.2.2.1))
            · sep_apply ufan3DS_intro h h_1; sep_run
              simp only [Nat.zero_ne_one, false_iff, ← hiff]
              intro ha; exact hcond_5 (hx_5.trans ((hget 5 (by omega)).trans ha.2.2.2.2.2.1))
          · sep_apply ufan3DS_intro h h_1; sep_run
            simp only [Nat.zero_ne_one, false_iff, ← hiff]
            intro ha; exact hcond_4 (hx_4.trans ((hget 4 (by omega)).trans ha.2.2.2.2.1))
        · sep_apply ufan3DS_intro h h_1; sep_run
          simp only [Nat.zero_ne_one, false_iff, ← hiff]
          intro ha; exact hcond_3 (hx_3.trans ((hget 3 (by omega)).trans ha.2.2.2.1))
      · sep_apply ufan3DS_intro h h_1; sep_run
        simp only [Nat.zero_ne_one, false_iff, ← hiff]
        intro ha; exact hcond_2 (hx_2.trans ((hget 2 (by omega)).trans ha.2.2.1))
    · sep_apply ufan3DS_intro h h_1; sep_run
      simp only [Nat.zero_ne_one, false_iff, ← hiff]
      intro ha; exact hcond_1 (hx_1.trans ((hget 1 (by omega)).trans ha.2.1))
  · sep_apply ufan3DS_intro h h_1; sep_run
    simp only [Nat.zero_ne_one, false_iff, ← hiff]
    intro ha; exact hcond (hx.trans ((hget 0 (by omega)).trans ha.1))

/-! ### `u3FindUFan`: `Find-U-Fan_𝒰(x, c)` (Section 3.5 / Section 8.1) -/

/-- Query `Find-U-Fan_𝒰(x, c)` (`prelim.tex`, Section 3.5; `ds.tex`, Section 8.1) via
`rdictLookup(D, 4 * x + 1, c)` in `O(1)` oracle time (1 dictionary lookup).
Returns `id + 1` if live u-fan `id` assigns `c` to `x`, or `0` (`fail`) otherwise. -/
wram_def u3FindUFan (fLookup : ℕ) (uH, x, c) {
  D := mem[uH + 8]
  k1 := 4 * x + 1
  r := fLookup(D, k1, c)
  return r
}

/-- Specification of `u3FindUFan`: proves `IsFindUFanResult U x c (if r = 0 then none else idMap (r - 1))`
of `VizingDet/Coloring/Queries.lean`. -/
def u3FindUFanSpec (w : ℕ) :
    OSpec DictState (UFan3Cfg × EdgeGraph ℕ ℕ × Finset (UFan3 ℕ ℕ) ×
      (ℕ → Option (UFan3 ℕ ℕ))) where
  pre := fun (uCfg, G, U, idMap) args ds => ⨆ (uH : ℕ) (x : ℕ) (c : ℕ),
    ⌜args = [uH, x, c] ∧ x < uCfg.n ∧ c < 2 ^ w⌝ * ufan3DS w uH uCfg G U idMap ds
  post := fun (uCfg, G, U, idMap) args ds r ds' => ⨆ (uH : ℕ) (x : ℕ) (c : ℕ),
    ⌜args = [uH, x, c] ∧ ds' = ds ∧
      IsFindUFanResult U x c (if r = 0 then none else idMap (r - 1)) ∧
      (r = 0 ↔ ∀ f ∈ U, f.colorAt x ≠ some c) ∧
      (∀ id, r = id + 1 ↔ id < uCfg.m ∧ ∃ f, idMap id = some f ∧ f.colorAt x = some c)⌝ *
    ufan3DS w uH uCfg G U idMap ds

theorem u3FindUFan_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f : ℕ} (hw : 8 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (u3FindUFan dp.fLookup)) :
    ∀ isPriv, OMeets (rdictOracle w dp isPriv) w p f
      ((u3FindUFanSpec w).withCost fun _ _ => 55) := by
  intro isPriv
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hLookup := rdictLookup_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨uCfg, G, U, idMap⟩ with hx hc
  sep_words
  sep_apply ufan3DS_eq w uH uCfg G U idMap ds
  have hk1_lt : 4 * x + 1 < 2 ^ w := by have := h_1.key_lt; wr_omega
  have htag1 : (4 * x + 1) % 4 < 3 := by omega
  have hopen : ds (3, 0) = some uCfg.dictH := h.dictOpen
  have hval_lt : ∀ id, ds (keyPsi x c) = some id → id + 1 < 2 ^ w := by
    intro id hid
    obtain ⟨f0, hslot, _⟩ := (h.psiDict x c).1 id hid
    have hid_lt : id < uCfg.m := by
      by_contra hge
      rw [h.id_ge_fresh id (by have := h.fresh_le; omega)] at hslot; cases hslot
    have := h_1.rec_lt; omega
  sep_step; dsimp [UFan3Cfg.header] at hD; subst hD
  sep_step
  sep_step from (uCfg.dictH, 4 * x + 1, c) with hr_none hr_some
  sep_apply ufan3DS_intro h h_1
  have hiff0 : r = 0 ↔ ∀ f ∈ U, f.colorAt x ≠ some c := by
    rw [hr_none]
    constructor
    · intro hnone f hfU
      obtain ⟨id, _, hslot⟩ := h.U_mem_id f hfU
      exact (h.psiDict x c).2 hnone id f hslot
    · intro hall
      cases hget : ds (keyPsi x c) with
      | none => exact hget
      | some id =>
        obtain ⟨f0, hslot, hfc⟩ := (h.psiDict x c).1 id hget
        exact absurd hfc (hall f0 (h.id_mem_U id f0 hslot))
  have hiff1 : ∀ id, r = id + 1 ↔ id < uCfg.m ∧ ∃ f, idMap id = some f ∧ f.colorAt x = some c := by
    intro id
    rw [hr_some id]
    constructor
    · intro hget
      obtain ⟨f0, hslot, hfc⟩ := (h.psiDict x c).1 id hget
      have hid_lt : id < uCfg.m := by
        by_contra hge
        rw [h.id_ge_fresh id (by have := h.fresh_le; omega)] at hslot; cases hslot
      exact ⟨hid_lt, f0, hslot, hfc⟩
    · rintro ⟨_, f0, hslot, hfc⟩
      cases hget : ds (keyPsi x c) with
      | none => exact absurd hfc ((h.psiDict x c).2 hget id f0 hslot)
      | some id' =>
        obtain ⟨f', hslot', hf'c⟩ := (h.psiDict x c).1 id' hget
        have hfeq : f' = f0 :=
          h.struct_sep.color_inj x f' (h.id_mem_U id' f' hslot') f0 (h.id_mem_U id f0 hslot) c hf'c hfc
        have hideq : id' = id := h.id_inj id' id f0 (hfeq ▸ hslot') hslot
        exact hideq ▸ hget
  have hfind : IsFindUFanResult U x c (if r = 0 then none else idMap (r - 1)) := by
    refine ⟨?_, ?_⟩
    · intro f0 hsome
      by_cases hr0 : r = 0
      · simp [hr0] at hsome
      · simp only [hr0, ↓reduceIte] at hsome
        have h1 := (hiff1 (r - 1)).mp (by omega)
        obtain ⟨_, f1, hslot1, hfc1⟩ := h1
        rw [hslot1, Option.some.injEq] at hsome
        subst hsome
        exact ⟨h.id_mem_U (r - 1) f1 hslot1, hfc1⟩
    · intro hnone f0 hfU
      by_cases hr0 : r = 0
      · exact hiff0.mp hr0 f0 hfU
      · simp only [hr0, ↓reduceIte] at hnone
        obtain ⟨_, f1, hslot1, _⟩ := (hiff1 (r - 1)).mp (by omega)
        rw [hnone] at hslot1; cases hslot1
  sep_run

end VizingDet.Sec8
