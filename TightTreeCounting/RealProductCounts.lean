module

public import TightTreeCounting.RealCoefficients
public import TightTreeCounting.ProductCounts

/-! Expanding finite sums of coefficient evaluations into counts of support events. -/

@[expose] public section

namespace TightTreeCounting.RealModel

open Finset

section ProductCounts

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem localValue_insert_of_avoids (F : Coeff (V := V)) (a : V)
    (hF : ∀ S, a ∈ S → F S = 0) (P : Finset V) :
    localValue F (insert a P) = localValue F P := by
  rw [sum_powerset_eq_sum_ite, sum_powerset_eq_sum_ite]
  apply sum_congr rfl
  intro S hS
  by_cases ha : a ∈ S
  · simp [hF S ha]
  have he : S ⊆ insert a P ↔ S ⊆ P := by
    constructor
    · intro h v hv
      rcases mem_insert.mp (h hv) with rfl | hvP
      · exact (ha hv).elim
      · exact hvP
    · intro h
      exact subset_trans h (subset_insert a P)
  simp only [he]

theorem coeffProduct_avoids (F G : Coeff (V := V)) (a : V)
    (hF : ∀ S, a ∈ S → F S = 0) (hG : ∀ S, a ∈ S → G S = 0) :
    ∀ S, a ∈ S → coeffProduct F G S = 0 := by
  intro S ha
  unfold coeffProduct
  apply sum_eq_zero
  intro A hA
  apply sum_eq_zero
  intro B hB
  split_ifs with hd he
  · have hm : a ∈ A ∪ B := he ▸ ha
    rcases mem_union.mp hm with h | h
    · rw [hF A h, zero_mul]
    · rw [hG B h, mul_zero]
  · rfl
  · rfl

theorem localValue_product_univ (F G : Coeff (V := V)) (P : Finset V) :
    localValue (coeffProduct F G) P = ∑ A : Finset V, ∑ B : Finset V,
      if Disjoint A B then if A ⊆ P ∧ B ⊆ P then F A * G B else 0 else 0 := by
  rw [localValue_product]
  have hpow : P.powerset = univ.filter (fun S : Finset V => S ⊆ P) := by ext S; simp
  rw [hpow, sum_filter]
  apply sum_congr rfl
  intro A hA
  rw [sum_filter]
  by_cases hAP : A ⊆ P
  · simp only [hAP, ite_true, true_and]
    apply sum_congr rfl
    intro B hB
    by_cases hd : Disjoint A B <;> simp [hd]
  · simp [hAP]

variable {X : Type*} [DecidableEq X]

theorem sum_pair_localValue (E : Finset X) (P Q : X → Finset V) (F G : Coeff (V := V)) :
    (∑ x ∈ E, localValue F (P x) * localValue G (Q x)) =
      ∑ A : Finset V, ∑ B : Finset V, ((pairEvent E P Q A B).card : ℝ) * (F A * G B) := by
  classical
  simp only [sum_powerset_eq_sum_ite, sum_mul, mul_sum]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  rw [sum_comm]
  apply sum_congr rfl
  intro B hB
  simp only [pairEvent, card_eq_sum_ones, sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, sum_mul,
    ite_mul, mul_ite, zero_mul, mul_zero, one_mul, ite_and]
  apply sum_congr rfl
  intro x hx
  by_cases hp : A ⊆ P x <;> by_cases hq : B ⊆ Q x <;> simp [hp, hq]

theorem sum_convolution_localValue (E : Finset X) (P : X → Finset V) (F G : Coeff (V := V)) :
    (∑ x ∈ E, localValue (coeffProduct F G) (P x)) =
      ∑ A : Finset V, ∑ B : Finset V,
        if Disjoint A B then ((pairEvent E P P A B).card : ℝ) * (F A * G B) else 0 := by
  classical
  simp only [localValue_product_univ]
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  rw [sum_comm]
  apply sum_congr rfl
  intro B hB
  by_cases hd : Disjoint A B
  · simp only [hd, ite_true, pairEvent, card_eq_sum_ones, sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, sum_mul,
      ite_mul, one_mul, zero_mul]
  · simp [hd]

end ProductCounts

end TightTreeCounting.RealModel
