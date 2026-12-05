module

public import VizingDet.Statement.Main
import WordRAM.Derec.WordSize

/-!
# Checks of the statement on small examples

These examples test the definitions that `VizingDet/Statement/Main.lean` uses:

1. The triangle, the complete graph on three vertices, with its edges listed as
   `(0, 1), (1, 2), (0, 2)`: the list is an edge list (`IsEdgeList`) and the same list with an
   edge repeated in the other orientation is not; the input of the program is the number of
   vertices, the number of edges and the ends of the edges (`encodeGraph`); the maximum degree is
   `2`, three colors give a `3 = Δ + 1`-edge coloring (`IsEdgeColoring`), and no map with two
   colors is one, since any two edges of the triangle are adjacent. So the bound `Δ + 1` of
   Theorem 1.1 is reached.
2. The factor `2 ^ (C · ⌊√⌊log₂ Δ⌋⌋)` of the time bound: it is `1` for `Δ ≤ 1`, and it is
   `2 ^ (C · k)` when `Δ = 2 ^ (k²)`, that is, exactly `2 ^ (C · √(log₂ Δ))`.
3. Space: at the word size `linearWordSize c` of the encoded graph, a run reaches at most
   `2 ^ (c + 1) * (n + 3 m + 4)` memory cells, so the statement bounds the memory by `O(n + m)`.
-/

namespace VizingDet

open Vizing

/-! ### The triangle -/

/-- The edges of the triangle on `Fin 3`. -/
def triangleEdges : List (Fin 3 × Fin 3) := [(0, 1), (1, 2), (0, 2)]

example : IsEdgeList (⊤ : SimpleGraph (Fin 3)) triangleEdges := by
  refine ⟨by decide, fun x => ?_⟩
  induction x using Sym2.ind with
  | _ a b => revert a b; decide

example : ¬ IsEdgeList (⊤ : SimpleGraph (Fin 3)) (triangleEdges ++ [(1, 0)]) := by
  rintro ⟨hnd, -⟩
  revert hnd; decide

example : encodeGraph 3 triangleEdges = [3, 3, 0, 1, 1, 2, 0, 2] := by decide

example : (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 := by
  rw [SimpleGraph.maxDegree_top]; rfl

/-- A coloring of the triangle with the colors `1, 2, 3`. -/
def triangleColoring (e : Sym2 (Fin 3)) : ℕ :=
  if e = s(0, 1) then 1 else if e = s(1, 2) then 2 else 3

example : IsEdgeColoring (⊤ : SimpleGraph (Fin 3)) 3 triangleColoring := by
  unfold IsEdgeColoring triangleColoring; decide

example : triangleEdges.map (fun e => triangleColoring s(e.1, e.2)) = [1, 2, 3] := by decide

example (χ : Sym2 (Fin 3) → ℕ) : ¬ IsEdgeColoring (⊤ : SimpleGraph (Fin 3)) 2 χ := by
  rintro ⟨hrange, hprop⟩
  have h01 := hrange s(0, 1) (by decide)
  have h12 := hrange s(1, 2) (by decide)
  have h02 := hrange s(0, 2) (by decide)
  have a := hprop s(0, 1) (by decide) s(1, 2) (by decide) (by decide) ⟨1, by simp, by simp⟩
  have b := hprop s(0, 1) (by decide) s(0, 2) (by decide) (by decide) ⟨0, by simp, by simp⟩
  have c := hprop s(1, 2) (by decide) s(0, 2) (by decide) (by decide) ⟨2, by simp, by simp⟩
  omega

/-! ### The factor `2 ^ (C · ⌊√⌊log₂ Δ⌋⌋)` of the time bound -/

example (C : ℕ) : 2 ^ (C * Nat.sqrt (Nat.log 2 0)) = 1 := by simp

example (C : ℕ) : 2 ^ (C * Nat.sqrt (Nat.log 2 1)) = 1 := by simp

/-- When `log₂ Δ = k²`, the factor is `2 ^ (C · k) = 2 ^ (C · √(log₂ Δ))`. -/
example (C k : ℕ) : 2 ^ (C * Nat.sqrt (Nat.log 2 (2 ^ (k * k)))) = 2 ^ (C * k) := by
  rw [Nat.log_pow (by norm_num), Nat.sqrt_eq]

/-! ### The memory of a run is `O(n + m)` -/

/-- A list of numbers at most `B` has its maximum at most `B`. -/
theorem foldr_max_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp] at h ⊢
    exact max_le h.1 (ih h.2)

theorem length_flatMap_pair {n : ℕ} (es : List (Fin n × Fin n)) :
    (es.flatMap fun e => [(e.1 : ℕ), (e.2 : ℕ)]).length = 2 * es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem length_encodeGraph (n : ℕ) (es : List (Fin n × Fin n)) :
    (encodeGraph n es).length = 2 * es.length + 2 := by
  simp only [encodeGraph, List.length_cons, length_flatMap_pair]

theorem le_of_mem_encodeGraph {n : ℕ} {es : List (Fin n × Fin n)} {x : ℕ}
    (hx : x ∈ encodeGraph n es) : x ≤ n + es.length := by
  simp only [encodeGraph, List.mem_cons, List.mem_flatMap] at hx
  rcases hx with rfl | rfl | ⟨e, -, he⟩
  · omega
  · omega
  · simp only [List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> omega

open WordRAM in
/-- **Linear memory.** At the word size `linearWordSize c` of the encoded graph, every address is
less than `2 ^ (c + 1) * (n + 3 m + 4)`, so a run reaches only that many memory cells. -/
theorem two_pow_linearWordSize_encodeGraph_le (c n : ℕ) (es : List (Fin n × Fin n)) :
    2 ^ linearWordSize c (encodeGraph n es) ≤ 2 ^ (c + 1) * (n + 3 * es.length + 4) := by
  refine le_trans (two_pow_linearWordSize_le c _) (Nat.mul_le_mul_left _ ?_)
  have := foldr_max_le fun x hx => le_of_mem_encodeGraph (es := es) hx
  have := length_encodeGraph n es
  omega

end VizingDet
