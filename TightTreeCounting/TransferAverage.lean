module

public import TightTreeCounting.RestrictedPermutations

/-! The coefficient-by-coefficient relative-last identity behind L-exact. -/

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

section TransferAverage

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem beforeSet_trans {π : Perm V} {a b : V} {A : Finset V}
    (hb : b ∈ beforeSet π a) (hA : A ⊆ beforeSet π b) : A ⊆ beforeSet π a := by
  intro v hv
  apply mem_filter.mpr
  exact ⟨mem_univ _, lt_trans (mem_filter.mp (hA hv)).2 (mem_filter.mp hb).2⟩

theorem beforeSet_insert_last {π : Perm V} {a b : V} {A : Finset V} (hbA : b ∉ A) :
    (b ∈ beforeSet π a ∧ A ⊆ beforeSet π b) ↔
      (insert b A ⊆ beforeSet π a ∧ IsLast π (insert b A) b) := by
  constructor
  · rintro ⟨hb, hA⟩
    exact ⟨insert_subset hb (beforeSet_trans hb hA), (subset_before_iff hbA π).mp hA⟩
  · rintro ⟨hS, hlast⟩
    exact ⟨hS (mem_insert_self _ _), (subset_before_iff hbA π).mpr hlast⟩

noncomputable def transferBeforeEvent (allowed : Finset V → Prop) (a b : V) (A : Finset V) :
    Finset (Perm V) := by
  classical
  exact (prefixEvent allowed a ∅).filter
    (fun π => b ∈ beforeSet π a ∧ A ⊆ beforeSet π b)

noncomputable def transferSupportEvent (allowed : Finset V → Prop) (a b : V) (A : Finset V) :
    Finset (Perm V) := by
  classical
  exact (prefixEvent allowed a ∅).filter
    (fun π => b ∈ beforeSet π a ∧ A ⊆ (beforeSet π a).erase b)

/-- Each support contributes exactly `1/(|A|+1)` to the earlier-root sum, with no division. -/
theorem transfer_term_count (allowed : Finset V → Prop) (a b : V) (A : Finset V) :
    (A.card + 1) * (transferBeforeEvent allowed a b A).card =
      (transferSupportEvent allowed a b A).card := by
  classical
  by_cases hbA : b ∈ A
  · have hleft : transferBeforeEvent allowed a b A = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro π hπ hp
      have hh := (mem_filter.mp (hp.2 hbA)).2
      exact lt_irrefl _ hh
    have hright : transferSupportEvent allowed a b A = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro π hπ hp
      exact (mem_erase.mp (hp.2 hbA)).1 rfl
    simp [hleft, hright]
  have hleft : transferBeforeEvent allowed a b A =
      (prefixEvent allowed a (insert b A)).filter (fun π => IsLast π (insert b A) b) := by
    ext π
    simp only [transferBeforeEvent, prefixEvent, mem_filter, mem_univ, true_and,
      empty_subset, true_and, beforeSet_insert_last hbA]
    tauto
  have hright : transferSupportEvent allowed a b A = prefixEvent allowed a (insert b A) := by
    ext π
    simp only [transferSupportEvent, prefixEvent, mem_filter, mem_univ, true_and,
      empty_subset, true_and, subset_erase, insert_subset_iff]
    tauto
  rw [hleft, hright]
  have hh := prefixEvent_last_count allowed a (insert b A) (mem_insert_self b A)
  rw [card_insert_of_notMem hbA] at hh
  exact hh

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
      ∑ b ∈ N, ∑ A : Finset V, (transferSupportEvent allowed a b A).card * F b A := by
  classical
  simp_rw [localValue_transfer_univ]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  simp only [transferSupportEvent, card_eq_sum_ones, sum_filter, sum_mul, ite_mul, one_mul, zero_mul]

theorem transfer_before_sum (allowed : Finset V → Prop) (a : V)
    (N : Finset V) (F : V → Coeff (V := V)) :
    (∑ π ∈ prefixEvent allowed a ∅,
      ∑ b ∈ N, if b ∈ beforeSet π a then localValue (F b) (beforeSet π b) else 0) =
      ∑ b ∈ N, ∑ A : Finset V, (transferBeforeEvent allowed a b A).card * F b A := by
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
  simp only [transferBeforeEvent, card_eq_sum_ones, sum_filter, sum_mul, ite_mul, one_mul, zero_mul]

/-- L-exact in one projection fibre and for a fixed current completion vertex.
The selection may be any event determined by the complete prefix set. -/
theorem transfer_average (allowed : Finset V → Prop) (a : V) (N : Finset V)
    (F : V → Coeff (V := V)) (k : ℕ) (hF : ∀ b ∈ N, Homogeneous k (F b)) :
    (∑ π ∈ prefixEvent allowed a ∅, localValue (coeffTransfer N F) (beforeSet π a)) =
      (k + 1) * (∑ π ∈ prefixEvent allowed a ∅,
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
  rw [← he]
  ring

end TransferAverage

end TightTreeCounting
