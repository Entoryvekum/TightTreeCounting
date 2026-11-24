module

public import TightTreeCounting.CliqueUnion

/-! Exact interpolation sharpness for disjoint cliques of two adjacent orders. -/

@[expose] public section

namespace TightTreeCounting

open Finset

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

noncomputable def cliqueMass (a : I → ℕ) (n : ℕ) : ℕ := ∑ i, if a i = n then a i else 0

theorem adjacent_clique_mass (a : I → ℕ) (m : ℕ) (ha : ∀ i, a i = m + 1 ∨ a i = m + 2) :
    (∑ i, a i) = cliqueMass a (m + 1) + cliqueMass a (m + 2) := by
  classical
  unfold cliqueMass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rcases ha i with h | h <;> simp [h, show m + 1 ≠ m + 2 by omega, show m + 2 ≠ m + 1 by omega]

theorem adjacent_clique_sum (a : I → ℕ) (m t : ℕ) (ha : ∀ i, a i = m + 1 ∨ a i = m + 2) :
    (∑ i, a i * fall (a i - 1) t) =
      cliqueMass a (m + 1) * fall m t + cliqueMass a (m + 2) * fall (m + 1) t := by
  classical
  unfold cliqueMass
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rcases ha i with h | h
  · simp [h, show m + 1 ≠ m + 2 by omega]
  · simp [h, show m + 2 ≠ m + 1 by omega, show m + 2 - 1 = m + 1 by omega]

/-- Sharpness for every admissible finite mixture of
cliques of orders m+1 and m+2, including the integer endpoint cases. -/
theorem adjacent_cliques_interpolation_equality (T : Hypergraph V 2) (hT : IsTightTree T)
    (a : I → ℕ) (m : ℕ) (ha : ∀ i, a i = m + 1 ∨ a i = m + 2) (hn : 0 < ∑ i, a i) :
    (T.embeddingCount (cliqueUnion a 2) : ℝ) =
      (Fintype.card (Σ i, Fin (a i)) : ℝ) * interpolatedFall T.edges.card
        (((2 * (cliqueUnion a 2).edges.card : ℕ) : ℝ) / Fintype.card (Σ i, Fin (a i))) := by
  classical
  let N := ∑ i, a i
  let A := cliqueMass a (m + 1)
  let B := cliqueMass a (m + 2)
  have hN : N = A + B := adjacent_clique_mass a m ha
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hn
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hB : B ≤ N := by omega
  have hθ0 : 0 ≤ (B : ℝ) / N := div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hθ1 : (B : ℝ) / N ≤ 1 := (div_le_one hNpos).mpr (Nat.cast_le.mpr hB)
  have hEmb : T.embeddingCount (cliqueUnion a 2) = A * fall m T.edges.card + B * fall (m + 1) T.edges.card := by
    rw [cliqueUnion_tree_embeddingCount T hT a]
    exact adjacent_clique_sum a m T.edges.card ha
  have hEdges : 2 * (cliqueUnion a 2).edges.card = m * N + B := by
    have hh := cliqueUnion_tree_embeddingCount (oneEdge 2) (oneEdge_tight 2 (by omega)) a
    rw [oneEdge_embeddingCount] at hh
    have ht : (oneEdge 2).edges.card = 1 := by simp [oneEdge]
    rw [ht, adjacent_clique_sum a m 1 ha] at hh
    norm_num [fall] at hh
    change 2 * (cliqueUnion a 2).edges.card = _ at hh
    rw [hh, hN]
    dsimp only [A, B]
    ring
  have hdegree : (((2 * (cliqueUnion a 2).edges.card : ℕ) : ℝ) / N) = m + (B : ℝ) / N := by
    rw [hEdges, Nat.cast_add, Nat.cast_mul]
    field_simp
  rw [cliqueUnion_vertex_count]
  change (T.embeddingCount (cliqueUnion a 2) : ℝ) =
    (N : ℝ) * interpolatedFall T.edges.card (((2 * (cliqueUnion a 2).edges.card : ℕ) : ℝ) / N)
  rw [hdegree, interpolatedFall_eq T.edges.card m _ hθ0 hθ1, hEmb, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  have hNR : (N : ℝ) = (A : ℝ) + B := by exact_mod_cast hN
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * (fall m T.edges.card : ℝ)) hNR]

end TightTreeCounting
