module

public import TightTreeCounting.RealCoefficients
public import TightTreeCounting.TransferAverage

/-! Exact root-transfer averages for real coefficient families. -/

@[expose] public section

namespace TightTreeCounting.RealModel

open Finset Equiv

section TransferAverage

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem localValue_transfer_univ (N : Finset V) (F : V → Coeff (V := V)) (P : Finset V) :
    localValue (coeffTransfer N F) P =
      ∑ b ∈ N, ∑ A : Finset V, if b ∈ P ∧ A ⊆ P.erase b then F b A else 0 := by
  have hinter : P ∩ N = N.filter (fun b => b ∈ P) := by ext b; simp only [mem_inter, mem_filter, and_comm]
  rw [localValue_transfer, hinter, sum_filter]
  apply sum_congr rfl
  intro b hb
  by_cases hbP : b ∈ P
  · simp only [hbP, true_and, ite_true]
    exact sum_powerset_eq_sum_ite (F b) (P.erase b)
  · simp [hbP]

theorem transfer_support_sum (allowed : Finset V → Prop) (a : V)
    (N : Finset V) (F : V → Coeff (V := V)) :
    (∑ π ∈ prefixEvent allowed a ∅, localValue (coeffTransfer N F) (beforeSet π a)) =
      ∑ b ∈ N, ∑ A : Finset V, ((transferSupportEvent allowed a b A).card : ℝ) * F b A := by
  classical
  simp_rw [localValue_transfer_univ]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  simp only [transferSupportEvent, card_eq_sum_ones, sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, sum_mul, ite_mul, one_mul, zero_mul]

theorem transfer_before_sum (allowed : Finset V → Prop) (a : V)
    (N : Finset V) (F : V → Coeff (V := V)) :
    (∑ π ∈ prefixEvent allowed a ∅,
      ∑ b ∈ N, if b ∈ beforeSet π a then localValue (F b) (beforeSet π b) else 0) =
      ∑ b ∈ N, ∑ A : Finset V, ((transferBeforeEvent allowed a b A).card : ℝ) * F b A := by
  classical
  have hp : ∀ π b,
      (if b ∈ beforeSet π a then localValue (F b) (beforeSet π b) else 0) =
      ∑ A : Finset V, if b ∈ beforeSet π a ∧ A ⊆ beforeSet π b then F b A else 0 := by
    intro π b
    by_cases hb : b ∈ beforeSet π a
    · simp only [hb, true_and, ite_true]
      exact sum_powerset_eq_sum_ite (F b) (beforeSet π b)
    · simp [hb]
  simp_rw [hp]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  simp only [transferBeforeEvent, card_eq_sum_ones, sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, sum_mul, ite_mul, one_mul, zero_mul]

/-- L-exact in one projection fibre and for a fixed current completion vertex.
The selection may be any event determined by the complete prefix set. -/
theorem transfer_average (allowed : Finset V → Prop) (a : V) (N : Finset V)
    (F : V → Coeff (V := V)) (k : ℕ) (hF : ∀ b ∈ N, Homogeneous k (F b)) :
    (∑ π ∈ prefixEvent allowed a ∅, localValue (coeffTransfer N F) (beforeSet π a)) =
      (k + 1 : ℝ) * (∑ π ∈ prefixEvent allowed a ∅,
        ∑ b ∈ N, if b ∈ beforeSet π a then localValue (F b) (beforeSet π b) else 0) := by
  rw [transfer_support_sum, transfer_before_sum, mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [mul_sum]
  apply sum_congr rfl
  intro A hA
  by_cases hFA : F b A = 0
  · simp [hFA]
  have hcard : A.card = k := by
    by_contra hn
    exact hFA (hF b hb A hn)
  have he := transfer_term_count allowed a b A
  rw [hcard] at he
  have heR := congrArg (fun n : ℕ => (n : ℝ)) he
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at heR
  rw [← heR]
  ring

end TransferAverage

end TightTreeCounting.RealModel
