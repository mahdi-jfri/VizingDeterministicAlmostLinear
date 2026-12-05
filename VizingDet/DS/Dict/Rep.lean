module

public import VizingDet.DS.BST.Module
public import Vizing.DS9.DictKeys
import Mathlib.Tactic

/-!
# Deterministic dictionary: memory layout and representation invariant

Implements the private-memory representation of the deterministic dictionary (see `README.md`,
"The dictionary") built on top of our iterative AVL search trees (`VizingDet/DS/BST/`).

## Private memory layout `[D, D + detDictMemSize K)`

Given handle `D` and capacity `K ≥ 2`:

* `D` (`1` word): header storing `K`.
* `[D + 1, D + 1 + K)` (`K` words): root table indexed by `k1 < K`, where entry `k1` holds the
  root address (`0` for empty) of the AVL tree storing `fun k2 => dictCallerState ds (k1, k2)`.
  Memory starts at zero and the dictionary is opened once without clearing, so the root table is
  never zeroed by `detDictInit` (which runs in `O(1)` time).
* `[D + 1 + K, D + detDictMemSize K)` (`poolRegionSize (K / 2) (2 * K)` words): shared AVL node
  pool of capacity `detDictPoolCap K = K / 2` nodes (enough for all live keys across tags `0, 1, 2`
  by `liveCallerCardLe_of_tags`) and scratch path stack of `detDictStackCap K = 2 * K` words
  (at least `2 * (Nat.log 2 (K + 1) + 1)` for all `K ≥ 2`, computable in `O(1)` time).

Total size: `detDictMemSize K = 1 + K + poolRegionSize (K / 2) (2 * K) = 4 + 3 * K + 5 * (K / 2)`,
a pure linear function of `K` alone.

## Key bound isolation

Every lookup and delete with `k1 ≥ K` returns `0` immediately after one comparison with `K`. This
is sound because every stored caller key satisfies `DictKeysLt K ds` (`k1 < K`). At the sequence
level, this invariant enters in one place (`OpsKeysInCap`), and is discharged automatically by
`opsKeysInCap_of_modelAccepts` (`VizingDet/DS/Dict/ExecSeq.lean`) whenever
`RDictProcs.keyBound = some B`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 VizingDet.BST

namespace VizingDet.Dict

/-! ### Memory layout parameters -/

/-- Node capacity of the shared AVL pool for dictionary capacity `K`: `K / 2` nodes suffice for
all live caller keys across tags `0, 1, 2` (`3 * (K / 8) ≤ K / 2`). -/
def detDictPoolCap (K : ℕ) : ℕ := K / 2

/-- Scratch path-stack capacity of the shared AVL pool for dictionary capacity `K`: `2 * K` is
computable in `O(1)` time by `detDictInit` and satisfies `2 * (Nat.log 2 (K + 1) + 1) ≤ 2 * K`
for every `K ≥ 2`. -/
def detDictStackCap (K : ℕ) : ℕ := 2 * K

/-- Base address of the shared AVL node pool inside `[D, D + detDictMemSize K)`. -/
def detDictPoolBase (D K : ℕ) : ℕ := D + 1 + K

/-- Private memory size (in words) required by the deterministic dictionary of capacity `K`. -/
def detDictMemSize (K : ℕ) : ℕ :=
  1 + K + poolRegionSize (detDictPoolCap K) (detDictStackCap K)

theorem detDictMemSize_eq (K : ℕ) :
    detDictMemSize K = 4 + 3 * K + 5 * (K / 2) := by
  simp only [detDictMemSize, poolRegionSize, detDictPoolCap, detDictStackCap]
  omega

/-- For `K ≥ 2`, `Nat.log 2 (K + 1) + 1 ≤ K`, so `detDictStackCap K = 2 * K` holds a path stack
of at least `2 * (Nat.log 2 (K + 1) + 1)` words. -/
theorem log_succ_add_one_le_self {K : ℕ} (hK : 2 ≤ K) :
    Nat.log 2 (K + 1) + 1 ≤ K := by
  have hlt : K + 1 < 2 ^ K := by
    induction K, hK using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [Nat.pow_succ]
      omega
  have hlog : Nat.log 2 (K + 1) < K := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
  omega

theorem two_mul_log_le_detDictStackCap {K s : ℕ} (hK : 2 ≤ K) (hs : s ≤ detDictPoolCap K) :
    2 * Nat.log 2 (s + 1) ≤ detDictStackCap K := by
  have h1 : s + 1 ≤ K + 1 := by simp only [detDictPoolCap] at hs; omega
  have h2 : Nat.log 2 (s + 1) ≤ Nat.log 2 (K + 1) := Nat.log_mono_right h1
  have h3 := log_succ_add_one_le_self hK
  simp only [detDictStackCap]
  omega

/-- Relating `Nat.log 2 (s + 1) + 1` to `Nat.log 2 (κ + 1) + 1` whenever `s ≤ κ + 1`. -/
theorem log_succ_add_one_le_of_le_succ {s κ : ℕ} (hs : s ≤ κ + 1) :
    Nat.log 2 (s + 1) + 1 ≤ 2 * (Nat.log 2 (κ + 1) + 1) := by
  have h1 : s + 1 ≤ 2 * (κ + 1) := by omega
  have h2 : Nat.log 2 (s + 1) ≤ Nat.log 2 (2 * (κ + 1)) := Nat.log_mono_right h1
  have h3 : Nat.log 2 (2 * (κ + 1)) = Nat.log 2 (κ + 1) + 1 := by
    rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
  omega

/-! ### Key-bound predicates (single entry point for `RDictProcs.keyBound`) -/

/-- Every live caller key `(k1, k2)` (`k1 % 4 < 3`) in `ds` has first key `k1 < K`. -/
def DictKeysLt (K : ℕ) (ds : Vizing.DS9.DictState) : Prop :=
  ∀ k1 k2, k1 % 4 < 3 → ds (k1, k2) ≠ none → k1 < K

/-- Every `dp.fInsert` call in `ops` inserts a first key strictly below the capacity `K` opened by
any `dp.fInit` call in `ops`. When `RDictProcs.keyBound = some B`, this holds automatically for
every `ModelAccepts (rdictModel ...)` sequence (`opsKeysInCap_of_modelAccepts`). -/
def OpsKeysInCap (dp : RDictProcs) (ops : List (ℕ × List ℕ)) : Prop :=
  ∀ D K bWord, (dp.fInit, [D, K, bWord]) ∈ ops →
    ∀ D' k1 k2 v, (dp.fInsert, [D', k1, k2, v]) ∈ ops → k1 < K

theorem dictKeysLt_seed (cb : Option ℕ) (D K bWord : ℕ) :
    DictKeysLt K (dictSeed cb (dictOpenState D K bWord)) :=
  fun _ _ htag hne => absurd (dictSeed_of_tag_lt_three cb D K bWord htag) hne

theorem dictKeysLt_update_some {K k1 k2 v : ℕ} {ds : Vizing.DS9.DictState}
    (hkeys : DictKeysLt K ds) (hk1 : k1 < K) :
    DictKeysLt K (Function.update ds (k1, k2) (some v)) := by
  intro a b htag hne
  by_cases hab : (a, b) = (k1, k2)
  · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩; exact hk1
  · rw [Function.update_of_ne hab] at hne
    exact hkeys a b htag hne

theorem dictKeysLt_update_none {K k1 k2 : ℕ} {ds : Vizing.DS9.DictState}
    (hkeys : DictKeysLt K ds) :
    DictKeysLt K (Function.update ds (k1, k2) none) := by
  intro a b htag hne
  by_cases hab : (a, b) = (k1, k2)
  · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩; simp at hne
  · rw [Function.update_of_ne hab] at hne
    exact hkeys a b htag hne

theorem dictCallerState_eq_none_of_ge {K k1 k2 : ℕ} {ds : Vizing.DS9.DictState}
    (hkeys : DictKeysLt K ds) (hge : K ≤ k1) :
    dictCallerState ds (k1, k2) = none := by
  unfold dictCallerState
  split_ifs with htag
  · by_contra hne
    have hlt := hkeys k1 k2 htag hne
    omega
  · rfl

theorem dictCallerState_update_none_of_ge {K k1 k2 : ℕ} {ds : Vizing.DS9.DictState}
    (hkeys : DictKeysLt K ds) (hge : K ≤ k1) :
    dictCallerState (Function.update ds (k1, k2) none) = dictCallerState ds := by
  funext p
  by_cases hp : p = (k1, k2)
  · subst hp
    have h0 := dictCallerState_eq_none_of_ge (k2 := k2) hkeys hge
    unfold dictCallerState at h0 ⊢
    split_ifs with htag
    · simp only [htag, ↓reduceIte] at h0; simp [h0]
    · rfl
  · simp [dictCallerState, Function.update_of_ne hp]

/-! ### Row color bound and caller cardinality bound -/

/-- Every live key in row `k1` of `dictCallerState ds` has second coordinate `k2 ≤ κ`. -/
def DictRowBounded (ds : Vizing.DS9.DictState) (k1 κ : ℕ) : Prop :=
  ∀ k2, dictCallerState ds (k1, k2) ≠ none → k2 ≤ κ

theorem dictRowBounded_of_colorsBounded {ds : Vizing.DS9.DictState} {κ : ℕ}
    (hcb : DictColorsBounded ds) (hκ : ds keyDictColors = some κ) (k1 : ℕ) :
    DictRowBounded ds k1 κ := by
  intro k2 hne
  unfold dictCallerState at hne
  split_ifs at hne with htag
  · exact hcb κ hκ (k1, k2) htag hne
  · exact absurd rfl hne

/-- Total live caller keys in `ds` number at most `M` (matching the conclusion of
`Vizing.DS9.liveCallerCardLe_of_tags`). -/
def LiveCallerCardLe (ds : Vizing.DS9.DictState) (M : ℕ) : Prop :=
  ∃ keys : List (ℕ × ℕ), keys.Nodup ∧ keys.length ≤ M ∧
    ∀ k, dictCallerState ds k ≠ none → k ∈ keys

/-! ### Representation invariant `dictRep` -/

/-- Existential witness bundled into a single structure under one `⨆` binder in `dictRep`. -/
structure DictRaw where
  roots : ℕ → ℕ
  sizes : ℕ → ℕ

/-- Separating product of the `K` AVL trees, one for each first key `i < K`. -/
def dictTrees (K : ℕ) (roots sizes : ℕ → ℕ) (ds : Vizing.DS9.DictState) : Assn :=
  ∏ i ∈ Finset.range K, treeAssn (roots i) (fun k2 => dictCallerState ds (i, k2)) (sizes i)

/-- Total number of nodes currently stored across all `K` trees. -/
def dictTotalSize (K : ℕ) (sizes : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range K, sizes i

/-- Separation-logic representation invariant of the deterministic dictionary at private handle `D`
with capacity `K` and abstract state `ds`. Owns the header cell `D ↦ K`, the `K`-word table of
roots at `D + 1`, the shared AVL node pool at `D + 1 + K`, and all `K` AVL trees. -/
def dictRep (D K : ℕ) (ds : Vizing.DS9.DictState) : Assn :=
  ⨆ (raw : DictRaw),
    ⌜2 ≤ K ∧ DictKeysLt K ds ∧ dictTotalSize K raw.sizes ≤ detDictPoolCap K⌝ *
    (D ↦ K) *
    Assn.table (D + 1) K raw.roots *
    poolAssn (detDictPoolBase D K) (detDictPoolCap K - dictTotalSize K raw.sizes) (detDictStackCap K) *
    dictTrees K raw.roots raw.sizes ds

theorem dictRep_eq (D K : ℕ) (ds : Vizing.DS9.DictState) :
    dictRep D K ds =
      ⨆ (raw : DictRaw),
        ⌜2 ≤ K ∧ DictKeysLt K ds ∧ dictTotalSize K raw.sizes ≤ detDictPoolCap K⌝ *
        (D ↦ K) *
        Assn.table (D + 1) K raw.roots *
        poolAssn (detDictPoolBase D K) (detDictPoolCap K - dictTotalSize K raw.sizes) (detDictStackCap K) *
        dictTrees K raw.roots raw.sizes ds :=
  rfl

theorem dictRep_intro {D K : ℕ} {ds : Vizing.DS9.DictState} (raw : DictRaw)
    (hK : 2 ≤ K) (hkeys : DictKeysLt K ds)
    (hsz : dictTotalSize K raw.sizes ≤ detDictPoolCap K) :
    (D ↦ K) * Assn.table (D + 1) K raw.roots *
      poolAssn (detDictPoolBase D K) (detDictPoolCap K - dictTotalSize K raw.sizes) (detDictStackCap K) *
      dictTrees K raw.roots raw.sizes ds ≤ dictRep D K ds := by
  refine Assn.le_iSup_of raw ?_
  rw [Assn.pure_of_holds ⟨hK, hkeys, hsz⟩, one_mul]

/-- `dictRep` depends only on the caller-restricted dictionary state `dictCallerState ds`. -/
theorem dictRep_congr_caller {D K : ℕ} {ds₁ ds₂ : Vizing.DS9.DictState}
    (h : dictCallerState ds₁ = dictCallerState ds₂) :
    dictRep D K ds₁ = dictRep D K ds₂ := by
  have hkeys : DictKeysLt K ds₁ ↔ DictKeysLt K ds₂ := by
    constructor <;> intro hk k1 k2 htag hne
    · apply hk k1 k2 htag
      have heq := congrFun h (k1, k2)
      rw [dictCallerState_apply_of_lt htag, dictCallerState_apply_of_lt htag] at heq
      rwa [heq]
    · apply hk k1 k2 htag
      have heq := congrFun h (k1, k2)
      rw [dictCallerState_apply_of_lt htag, dictCallerState_apply_of_lt htag] at heq
      rwa [← heq]
  simp only [dictRep, dictTrees, h, hkeys]

/-! ### Zero-credit lemmas (for clean credit accounting in `ExecDictSeq`) -/

private theorem credits_zero_list (a : ℕ) (l : List ℕ) {h : Heap} {c : ℤ}
    (H : Assn.list a l h c) : c = 0 := by
  induction l generalizing a h c with
  | nil =>
    rw [Assn.list_nil] at H
    exact H.2
  | cons x xs ih =>
    rw [Assn.list_cons] at H
    obtain ⟨h₁, h₂, c₁, c₂, _, _, rfl, H1, H2⟩ := H
    have hc1 : c₁ = 0 := H1.2
    have hc2 : c₂ = 0 := ih (a + 1) H2
    omega

private theorem credits_zero_block (a n : ℕ) {h : Heap} {c : ℤ}
    (H : Assn.block a n h c) : c = 0 := by
  obtain ⟨l, H'⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨_, Hlist⟩ := Assn.pure_mul_apply.mp H'
  exact credits_zero_list a l Hlist

private theorem credits_zero_treeRep : ∀ {r : ℕ} {t : Tree} {h : Heap} {c : ℤ},
    treeRep r t h c → c = 0
  | _, .nil, _, _, H => by
    rw [treeRep_nil] at H; exact H.2.2
  | r, .node k v l rt ht, _, _, H => by
    rw [treeRep_node] at H
    obtain ⟨lp, H1⟩ := (Assn.iSup_apply _ _ _).mp H
    obtain ⟨rp, H2⟩ := (Assn.iSup_apply _ _ _).mp H1
    obtain ⟨h1, h2, c1, c2, _, _, rfl, H3, Hr⟩ := H2
    obtain ⟨h3, h4, c3, c4, _, _, rfl, H4, Hl⟩ := H3
    obtain ⟨h5, h6, c5, c6, _, _, rfl, H5, Hht⟩ := H4
    obtain ⟨h7, h8, c7, c8, _, _, rfl, H6, Hrp⟩ := H5
    obtain ⟨h9, h10, c9, c10, _, _, rfl, H7, Hlp⟩ := H6
    obtain ⟨h11, h12, c11, c12, _, _, rfl, H8, Hv⟩ := H7
    obtain ⟨_, Hk⟩ := Assn.pure_mul_apply.mp H8
    have := credits_zero_treeRep Hl
    have := credits_zero_treeRep Hr
    have := Hk.2; have := Hv.2; have := Hlp.2; have := Hrp.2; have := Hht.2
    omega

private theorem credits_zero_treeAssn {r : ℕ} {m : ℕ → Option ℕ} {s : ℕ} {h : Heap} {c : ℤ}
    (H : treeAssn r m s h c) : c = 0 := by
  obtain ⟨t, H1⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨_, H2⟩ := Assn.pure_mul_apply.mp H1
  exact credits_zero_treeRep H2

private theorem credits_zero_freeList : ∀ {head n : ℕ} {h : Heap} {c : ℤ},
    freeList head n h c → c = 0
  | _, 0, _, _, H => by
    simp only [freeList] at H; exact H.2.2
  | head, n + 1, _, _, H => by
    simp only [freeList] at H
    obtain ⟨nxt, H1⟩ := (Assn.iSup_apply _ _ _).mp H
    obtain ⟨h1, h2, c1, c2, _, _, rfl, H2, H3⟩ := H1
    obtain ⟨h3, h4, c3, c4, _, _, rfl, H4, Hblk⟩ := H2
    obtain ⟨_, Hpt⟩ := Assn.pure_mul_apply.mp H4
    have := Hpt.2
    have := credits_zero_block (head + 1) 4 Hblk
    have := credits_zero_freeList H3
    omega

private theorem credits_zero_poolAssn {p avail stackCap : ℕ} {h : Heap} {c : ℤ}
    (H : poolAssn p avail stackCap h c) : c = 0 := by
  rw [poolAssn_eq] at H
  obtain ⟨h1, h2, c1, c2, _, _, rfl, Hcore, Hstk⟩ := H
  have hcs := credits_zero_block (p + 2) stackCap Hstk
  rw [poolCore_eq] at Hcore
  obtain ⟨raw, H1⟩ := (Assn.iSup_apply _ _ _).mp Hcore
  obtain ⟨h3, h4, c3, c4, _, _, rfl, H2, Hbump⟩ := H1
  obtain ⟨h5, h6, c5, c6, _, _, rfl, H3, Hfl⟩ := H2
  obtain ⟨h7, h8, c7, c8, _, _, rfl, H4, Hp1⟩ := H3
  obtain ⟨_, Hp0⟩ := Assn.pure_mul_apply.mp H4
  have := Hp0.2; have := Hp1.2
  have := credits_zero_freeList Hfl
  have := credits_zero_block raw.bump (5 * raw.bumpLeft + 1) Hbump
  omega

private theorem credits_zero_prod {ι : Type*} [DecidableEq ι] {S : Finset ι} {P : ι → Assn}
    (hP : ∀ i ∈ S, ∀ h c, P i h c → c = 0) :
    ∀ {h : Heap} {c : ℤ}, (∏ i ∈ S, P i) h c → c = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro h c H
    rw [Finset.prod_empty] at H
    exact H.2
  | insert a s ha ih =>
    intro h c H
    rw [Finset.prod_insert ha] at H
    obtain ⟨h1, h2, c1, c2, _, _, rfl, H1, H2⟩ := H
    have hc1 := hP a (Finset.mem_insert_self a s) h1 c1 H1
    have hc2 := ih (fun i hi => hP i (Finset.mem_insert_of_mem hi)) H2
    omega

/-- `dictRep D K ds` holds only at zero credits (`c = 0`). -/
theorem dictRep_credits_zero {D K : ℕ} {ds : Vizing.DS9.DictState} {h : Heap} {c : ℤ}
    (H : dictRep D K ds h c) : c = 0 := by
  obtain ⟨raw, H1⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨h1, h2, c1, c2, _, _, rfl, H2, Htrees⟩ := H1
  obtain ⟨h3, h4, c3, c4, _, _, rfl, H3, Hpool⟩ := H2
  obtain ⟨h5, h6, c5, c6, _, _, rfl, H4, Htab⟩ := H3
  obtain ⟨_, Hhdr⟩ := Assn.pure_mul_apply.mp H4
  have hc_hdr : c5 = 0 := Hhdr.2
  have hc_tab : c6 = 0 := by
    rw [Assn.table_eq_list] at Htab
    exact credits_zero_list (D + 1) _ Htab
  have hc_pool : c4 = 0 := credits_zero_poolAssn Hpool
  have hc_trees : c2 = 0 := credits_zero_prod (fun _ _ _ _ ht => credits_zero_treeAssn ht) Htrees
  omega

theorem noDebt_dictRep (D K : ℕ) (ds : Vizing.DS9.DictState) : Assn.NoDebt (dictRep D K ds) :=
  fun _ _ H => by rw [dictRep_credits_zero H]

/-! ### Initialization split of `Assn.free D (detDictMemSize K)` -/

theorem free_split_detDict (D K bWord : ℕ) (cb : Option ℕ) :
    Assn.free D (detDictMemSize K) ≤
      (D ↦ 0) * Assn.table (D + 1) K (fun _ => 0) *
      Assn.block (detDictPoolBase D K) (poolRegionSize (detDictPoolCap K) (detDictStackCap K)) *
      dictTrees K (fun _ => 0) (fun _ => 0) (dictSeed cb (dictOpenState D K bWord)) := by
  have htrees : dictTrees K (fun _ => 0) (fun _ => 0) (dictSeed cb (dictOpenState D K bWord)) = 1 := by
    unfold dictTrees
    refine Finset.prod_eq_one fun i _ => ?_
    have hfun : (fun k2 => dictCallerState (dictSeed cb (dictOpenState D K bWord)) (i, k2)) =
        fun _ => none := by
      funext k2
      rw [dictCallerState_seed]
      rfl
    rw [hfun, treeAssn_empty]
  rw [htrees, mul_one, detDictMemSize, detDictPoolBase]
  have h1 : Assn.free D (1 + K + poolRegionSize (detDictPoolCap K) (detDictStackCap K)) =
      Assn.free D (1 + K) *
        Assn.free (D + (1 + K)) (poolRegionSize (detDictPoolCap K) (detDictStackCap K)) :=
    Assn.free_add D (1 + K) _
  have h2 : Assn.free D (1 + K) = (D ↦ 0) * Assn.free (D + 1) K := by
    rw [Assn.free_add D 1 K]
    simp [Assn.free, Assn.list_cons, Assn.list_nil]
  have h3 : Assn.free (D + 1) K = Assn.table (D + 1) K (fun _ => 0) := by
    rw [Assn.free, Assn.list_eq_prod, List.length_replicate, Assn.table]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < K := Finset.mem_range.mp hi
    rw [List.getD_eq_getElem _ _ (by simp [hi']), List.getElem_replicate]
  have h4 : D + (1 + K) = D + 1 + K := by omega
  rw [h1, h2, h3, h4]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.free_le_block _ _)

/-! ### Extracting and updating one tree `k1 < K` in `dictTrees` -/

/-- Remaining `K - 1` trees after removing index `k1`. -/
def dictTreesExcept (K : ℕ) (roots sizes : ℕ → ℕ) (ds : Vizing.DS9.DictState) (k1 : ℕ) : Assn :=
  ∏ i ∈ (Finset.range K).erase k1,
    treeAssn (roots i) (fun k2 => dictCallerState ds (i, k2)) (sizes i)

theorem dictTrees_extract {K k1 : ℕ} (hk1 : k1 < K) (roots sizes : ℕ → ℕ)
    (ds : Vizing.DS9.DictState) :
    dictTrees K roots sizes ds =
      treeAssn (roots k1) (fun k2 => dictCallerState ds (k1, k2)) (sizes k1) *
        dictTreesExcept K roots sizes ds k1 := by
  unfold dictTrees dictTreesExcept
  exact Assn.prod_eq_mul_erase (Finset.mem_range.mpr hk1) _

theorem dictTreesExcept_update {K k1 k2 : ℕ} (roots sizes : ℕ → ℕ) (ds : Vizing.DS9.DictState)
    (r' s' : ℕ) (ov : Option ℕ) :
    dictTreesExcept K (Function.update roots k1 r') (Function.update sizes k1 s')
        (Function.update ds (k1, k2) ov) k1 =
      dictTreesExcept K roots sizes ds k1 := by
  unfold dictTreesExcept
  refine Finset.prod_congr rfl fun i hi => ?_
  have hne : i ≠ k1 := (Finset.mem_erase.mp hi).1
  rw [Function.update_of_ne hne, Function.update_of_ne hne]
  congr 1
  funext q
  have hne_pair : (i, q) ≠ (k1, k2) := fun h => hne (congrArg Prod.fst h)
  simp [dictCallerState, Function.update_of_ne hne_pair]

theorem dictTrees_update {K k1 k2 : ℕ} (hk1 : k1 < K) (htag : k1 % 4 < 3)
    (roots sizes : ℕ → ℕ) (ds : Vizing.DS9.DictState) (r' s' : ℕ) (ov : Option ℕ) :
    treeAssn r' (Function.update (fun q => dictCallerState ds (k1, q)) k2 ov) s' *
      dictTreesExcept K roots sizes ds k1 =
      dictTrees K (Function.update roots k1 r') (Function.update sizes k1 s')
        (Function.update ds (k1, k2) ov) := by
  rw [dictTrees_extract hk1, dictTreesExcept_update, Function.update_self, Function.update_self]
  congr 2
  funext q
  by_cases hq : q = k2
  · subst hq; simp [dictCallerState, htag]
  · have hne : (k1, q) ≠ (k1, k2) := fun h => hq (congrArg Prod.snd h)
    simp [dictCallerState, Function.update_of_ne hne, Function.update_of_ne hq]

/-! ### `dictTotalSize` arithmetic under single-row updates -/

theorem dictTotalSize_get_le {K k1 : ℕ} (hk1 : k1 < K) (sizes : ℕ → ℕ) :
    sizes k1 ≤ dictTotalSize K sizes :=
  Finset.single_le_sum (f := sizes) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk1)

theorem dictTotalSize_update {K k1 : ℕ} (hk1 : k1 < K) (sizes : ℕ → ℕ) (s' : ℕ) :
    dictTotalSize K (Function.update sizes k1 s') + sizes k1 = dictTotalSize K sizes + s' := by
  unfold dictTotalSize
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk1),
      ← Finset.add_sum_erase _ sizes (Finset.mem_range.mpr hk1),
      Function.update_self]
  have hrest : ∑ i ∈ (Finset.range K).erase k1, Function.update sizes k1 s' i =
      ∑ i ∈ (Finset.range K).erase k1, sizes i :=
    Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
  rw [hrest]
  omega

theorem dictTotalSize_update_same {K k1 : ℕ} (hk1 : k1 < K) (sizes : ℕ → ℕ) :
    dictTotalSize K (Function.update sizes k1 (sizes k1)) = dictTotalSize K sizes := by
  have := dictTotalSize_update hk1 sizes (sizes k1); omega

theorem dictTotalSize_update_add_one {K k1 : ℕ} (hk1 : k1 < K) (sizes : ℕ → ℕ) :
    dictTotalSize K (Function.update sizes k1 (sizes k1 + 1)) = dictTotalSize K sizes + 1 := by
  have := dictTotalSize_update hk1 sizes (sizes k1 + 1); omega

theorem dictTotalSize_update_sub_one {K k1 : ℕ} (hk1 : k1 < K) (sizes : ℕ → ℕ)
    (hpos : 1 ≤ sizes k1) :
    dictTotalSize K (Function.update sizes k1 (sizes k1 - 1)) = dictTotalSize K sizes - 1 := by
  have h1 := dictTotalSize_update hk1 sizes (sizes k1 - 1)
  have h2 := dictTotalSize_get_le hk1 sizes
  omega

/-! ### Pure extractions: color-bounded tree size and live-key pool availability -/

private theorem exists_tree_of_treeAssn {r : ℕ} {m : ℕ → Option ℕ} {s : ℕ} {h : Heap} {c : ℤ}
    (H : treeAssn r m s h c) :
    ∃ t : Tree, t.IsAVL ∧ t.toMap = m ∧ t.size = s := by
  obtain ⟨t, H1⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨⟨havl, hmap, hsz⟩, _⟩ := Assn.pure_mul_apply.mp H1
  exact ⟨t, havl, hmap, hsz⟩

private theorem exists_trees_of_prod_treeAssn {S : Finset ℕ} {roots sizes : ℕ → ℕ}
    {ds : Vizing.DS9.DictState} :
    ∀ {h : Heap} {c : ℤ},
      (∏ i ∈ S, treeAssn (roots i) (fun k2 => dictCallerState ds (i, k2)) (sizes i)) h c →
      ∀ i ∈ S, ∃ t : Tree, t.IsAVL ∧ t.toMap = (fun k2 => dictCallerState ds (i, k2)) ∧ t.size = sizes i := by
  induction S using Finset.induction_on with
  | empty => intro _ _ _ _ hi; simp at hi
  | insert a s ha ih =>
    intro h c H i hi
    rw [Finset.prod_insert ha] at H
    obtain ⟨h1, h2, c1, c2, _, _, _, H1, H2⟩ := H
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact exists_tree_of_treeAssn H1
    · exact ih H2 i his

/-- Pure extraction: if every live key in row `m` is `≤ κ`, then any AVL tree representing `(m, s)`
has `s ≤ κ + 1`. -/
theorem treeAssn_size_le_of_rowBounded {r : ℕ} {m : ℕ → Option ℕ} {s κ : ℕ}
    (hb : ∀ k2, m k2 ≠ none → k2 ≤ κ) :
    treeAssn r m s ≤ ⌜s ≤ κ + 1⌝ * treeAssn r m s := by
  intro h c H
  obtain ⟨t, havl, hmap, hsz⟩ := exists_tree_of_treeAssn H
  obtain ⟨hcard, hmem⟩ := havl.2.support_card_eq_size
  have hsub : (t.inorder.map Prod.fst).toFinset ⊆ Finset.range (κ + 1) := by
    intro k2 hk2
    have his : (m k2).isSome := by rw [← hmap]; exact (hmem k2).mp hk2
    have hne : m k2 ≠ none := Option.isSome_iff_ne_none.mp his
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hb k2 hne))
  have hsle : s ≤ κ + 1 := by
    calc s = t.size := hsz.symm
      _ = (t.inorder.map Prod.fst).toFinset.card := hcard.symm
      _ ≤ (Finset.range (κ + 1)).card := Finset.card_le_card hsub
      _ = κ + 1 := Finset.card_range (κ + 1)
  exact Assn.pure_mul_apply.mpr ⟨hsle, H⟩

/-- Pure extraction: if `m k2 = some v`, then any AVL tree representing `(m, s)` has `1 ≤ s`. -/
theorem treeAssn_size_pos_of_isSome {r : ℕ} {m : ℕ → Option ℕ} {s k2 : ℕ}
    (hsome : (m k2).isSome = true) :
    treeAssn r m s ≤ ⌜1 ≤ s⌝ * treeAssn r m s := by
  intro h c H
  obtain ⟨t, havl, hmap, hsz⟩ := exists_tree_of_treeAssn H
  obtain ⟨hcard, hmem⟩ := havl.2.support_card_eq_size
  have hmemk : k2 ∈ (t.inorder.map Prod.fst).toFinset := (hmem k2).mpr (by rwa [hmap])
  have hpos : 1 ≤ s := by
    have := Finset.card_pos.mpr ⟨k2, hmemk⟩
    omega
  exact Assn.pure_mul_apply.mpr ⟨hpos, H⟩

/-- Pure extraction for `detDictInsert`: when inserting a fresh key `(k1, k2)` (`k1 % 4 < 3`,
`k1 < K`, `ds (k1, k2) = none`) keeps the total live caller keys at most `K / 2`, the total number
of nodes currently in `dictTrees` is strictly less than `detDictPoolCap K = K / 2`, so at least
one node is available in the pool. -/
theorem dictTrees_totalSize_lt_of_liveCallerCardLe {K k1 k2 v : ℕ}
    {roots sizes : ℕ → ℕ} {ds : Vizing.DS9.DictState}
    (htag : k1 % 4 < 3) (hnone : ds (k1, k2) = none)
    (hlive : LiveCallerCardLe (Function.update ds (k1, k2) (some v)) (K / 2)) :
    dictTrees K roots sizes ds ≤
      ⌜dictTotalSize K sizes < detDictPoolCap K⌝ * dictTrees K roots sizes ds := by
  intro h c H
  refine Assn.pure_mul_apply.mpr ⟨?_, H⟩
  classical
  have hall := exists_trees_of_prod_treeAssn H
  let rowSet : ℕ → Finset (ℕ × ℕ) := fun i =>
    if hi : i ∈ Finset.range K then
      let t := (hall i hi).choose
      (t.inorder.map Prod.fst).toFinset.image fun q => (i, q)
    else ∅
  have hrow_card : ∀ i ∈ Finset.range K, (rowSet i).card = sizes i := by
    intro i hi
    simp only [rowSet, hi, ↓reduceDIte]
    have hspec := (hall i hi).choose_spec
    have hinj : Function.Injective (fun q : ℕ => (i, q)) := fun _ _ h => (Prod.mk.inj h).2
    rw [Finset.card_image_of_injective _ hinj, hspec.1.2.support_card_eq_size.1, hspec.2.2]
  have hrow_mem : ∀ i ∈ Finset.range K, ∀ p ∈ rowSet i,
      p.1 = i ∧ dictCallerState ds p ≠ none := by
    intro i hi p hp
    simp only [rowSet, hi, ↓reduceDIte, Finset.mem_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hspec := (hall i hi).choose_spec
    have his : ((hall i hi).choose.toMap q).isSome :=
      (hspec.1.2.support_card_eq_size.2 q).mp hq
    rw [hspec.2.1] at his
    exact ⟨rfl, Option.isSome_iff_ne_none.mp his⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) rowSet := by
    intro i hi j hj hij
    change Disjoint (rowSet i) (rowSet j)
    rw [Finset.disjoint_left]
    intro p hpi hpj
    exact hij ((hrow_mem i hi p hpi).1.symm.trans (hrow_mem j hj p hpj).1)
  let T : Finset (ℕ × ℕ) := (Finset.range K).biUnion rowSet
  have hT_card : T.card = dictTotalSize K sizes := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl hrow_card
  have hnot_mem : (k1, k2) ∉ T := by
    intro hmem
    obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hmem
    have hne := (hrow_mem i hi (k1, k2) hp).2
    rw [dictCallerState_apply_of_lt htag] at hne
    exact hne hnone
  obtain ⟨keys, _, hlen, hkeys_mem⟩ := hlive
  have hsub : insert (k1, k2) T ⊆ keys.toFinset := by
    intro p hp
    rw [List.mem_toFinset]
    apply hkeys_mem p
    rcases Finset.mem_insert.mp hp with rfl | hpT
    · simp [dictCallerState, htag]
    · obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hpT
      have hne := (hrow_mem i hi p hpi).2
      have hne_pair : p ≠ (k1, k2) := fun heq => hnot_mem (heq ▸ hpT)
      have hupd : dictCallerState (Function.update ds (k1, k2) (some v)) p = dictCallerState ds p := by
        simp [dictCallerState, Function.update_of_ne hne_pair]
      rwa [hupd]
  have hcard_le : (insert (k1, k2) T).card ≤ K / 2 := by
    calc (insert (k1, k2) T).card
        ≤ keys.toFinset.card := Finset.card_le_card hsub
      _ ≤ keys.length := List.toFinset_card_le keys
      _ ≤ K / 2 := hlen
  rw [Finset.card_insert_of_notMem hnot_mem, hT_card] at hcard_le
  simp only [detDictPoolCap]
  omega

end VizingDet.Dict
