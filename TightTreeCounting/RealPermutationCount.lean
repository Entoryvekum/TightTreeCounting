module

public import TightTreeCounting.RealProductAverage
public import TightTreeCounting.Permutations
public import TightTreeCounting.NormalizedQuantiles

/-! Total-mass identities for real homogeneous coefficient tables. -/

@[expose] public section

namespace TightTreeCounting.RealModel

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_perm_localValue (F : Coeff (V := V)) (a : V) :
    (∑ π : Perm V, localValue F (beforeSet π a)) =
      ∑ A : Finset V, (beforeCount A a : ℝ) * F A := by
  classical
  simp_rw [sum_powerset_eq_sum_ite]
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  unfold beforeCount
  simp only [card_eq_sum_ones, sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, sum_mul, ite_mul, one_mul, zero_mul]

/-- The exact permutation average for a homogeneous coefficient table. -/
theorem homogeneous_perm_count {k : ℕ} (F : Coeff (V := V)) (a : V)
    (hF : Homogeneous k F) (havoid : ∀ A, F A ≠ 0 → a ∉ A) :
    (k + 1 : ℝ) * (∑ π : Perm V, localValue F (beforeSet π a)) =
      (Fintype.card V).factorial * ∑ A : Finset V, F A := by
  rw [sum_perm_localValue, mul_sum, mul_sum]
  apply sum_congr rfl
  intro A hA
  by_cases hFA : F A = 0
  · simp [hFA]
  have hk : A.card = k := by
    by_contra hn
    exact hFA (hF A hn)
  have hh := congrArg (fun n : ℕ => (n : ℝ)) (beforeCount_identity (havoid A hFA))
  rw [hk] at hh
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hh
  rw [← mul_assoc, hh]

variable {R : Type*} [Fintype R]

theorem rooted_perm_count {k : ℕ} (F : R → Coeff (V := V)) (pivot : R → V)
    (hF : ∀ u, Homogeneous k (F u))
    (havoid : ∀ u A, F u A ≠ 0 → pivot u ∉ A) :
    (k + 1 : ℝ) * (∑ ω : R × Perm V, sampleValue F pivot ω) =
      (Fintype.card V).factorial * ∑ u, ∑ A : Finset V, F u A := by
  unfold sampleValue
  rw [Fintype.sum_prod_type, mul_sum, mul_sum]
  exact sum_congr rfl (fun u _ => homogeneous_perm_count (F u) (pivot u) (hF u) (havoid u))

/-- Total normalized integrated quantile is exactly 1/(k+1) of the coefficient mass. -/
theorem total_integrated_quantile {k : ℕ} (F : R → Coeff (V := V)) (pivot : R → V)
    (hF : ∀ u, Homogeneous k (F u))
    (havoid : ∀ u A, F u A ≠ 0 → pivot u ∉ A) :
    (k + 1 : ℝ) * normalizedLower (sampleValue F pivot) (Fintype.card V).factorial (Fintype.card R) =
      ∑ u, ∑ A : Finset V, F u A := by
  have hL : (Fintype.card V).factorial ≠ 0 := Nat.factorial_ne_zero _
  unfold normalizedLower
  have hmass : ((Fintype.card V).factorial : ℝ) * Fintype.card R =
      (Fintype.card (R × Perm V) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_perm, Nat.cast_mul, mul_comm]
  rw [hmass, integratedLower_nat, realLowerSum_full, ← mul_div_assoc,
    rooted_perm_count F pivot hF havoid]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hL)

end TightTreeCounting.RealModel
