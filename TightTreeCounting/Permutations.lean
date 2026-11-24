module

public import TightTreeCounting.Coefficients
public import Mathlib.Data.Fintype.Perm

/-! Exact finite counting of relative last elements in a uniform permutation.
Using permutations of the whole vertex set gives the common positive multiplier `n!`.
The root vertices that do not occur in a support are harmless additional elements.
-/

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

section Permutations

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def rank (π : Perm V) (v : V) : Fin (Fintype.card V) :=
  Fintype.equivFin V (π v)

omit [DecidableEq V] in
theorem rank_injective (π : Perm V) : Function.Injective (rank π) :=
  (Fintype.equivFin V).injective.comp π.injective

abbrev IsLast (π : Perm V) (S : Finset V) (a : V) : Prop :=
  ∀ b ∈ S, rank π b ≤ rank π a

noncomputable def lastCount (S : Finset V) (a : V) : ℕ :=
  #{π : Perm V | IsLast π S a}

omit [Fintype V] in
theorem swap_mem_iff {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) (x : V) :
    swap a b x ∈ S ↔ x ∈ S := by
  by_cases hxa : x = a
  · subst x
    simp [ha, hb]
  by_cases hxb : x = b
  · subst x
    simp [ha, hb]
  simp [swap_apply_of_ne_of_ne hxa hxb]

theorem isLast_mul_swap {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (π : Perm V) : IsLast (π * swap a b) S a ↔ IsLast π S b := by
  constructor
  · intro h x hx
    have hh := h (swap a b x) ((swap_mem_iff ha hb x).mpr hx)
    simpa [rank, Perm.mul_apply] using hh
  · intro h x hx
    have hh := h (swap a b x) ((swap_mem_iff ha hb x).mpr hx)
    simpa [rank, Perm.mul_apply] using hh

theorem lastCount_eq {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    lastCount S a = lastCount S b := by
  classical
  unfold lastCount
  simp only [card_eq_sum_ones, sum_filter]
  have he := Equiv.sum_comp (Equiv.mulRight (swap a b))
    (fun π : Perm V => if IsLast π S a then 1 else 0)
  have hpoint : ∀ π : Perm V,
      (if IsLast (π * swap a b) S a then 1 else 0) =
      (if IsLast π S b then 1 else 0) := by
    intro π
    simp only [isLast_mul_swap ha hb]
  change (∑ π : Perm V, if IsLast (π * swap a b) S a then 1 else 0) = _ at he
  simp_rw [hpoint] at he
  exact he.symm

theorem card_last_elements (π : Perm V) (S : Finset V) (hS : S.Nonempty) :
    (S.filter (IsLast π S)).card = 1 := by
  classical
  obtain ⟨a, ha, hmax⟩ := exists_max_image S (rank π) hS
  apply card_eq_one_iff_existsUnique.mpr
  refine ⟨a, mem_filter.mpr ⟨ha, hmax⟩, ?_⟩
  intro b hb
  apply rank_injective π
  exact le_antisymm (hmax b (mem_filter.mp hb).1) ((mem_filter.mp hb).2 a ha)

/-- All possible last elements of a fixed nonempty support occur equally often. -/
theorem card_mul_lastCount {S : Finset V} {a : V} (ha : a ∈ S) :
    S.card * lastCount S a = (Fintype.card V).factorial := by
  classical
  have hsum : (∑ b ∈ S, lastCount S b) = Fintype.card (Perm V) := by
    unfold lastCount
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    have hpoint : ∀ π : Perm V, (∑ b ∈ S, if IsLast π S b then 1 else 0) = 1 := by
      intro π
      simpa only [card_eq_sum_ones, sum_filter] using card_last_elements π S ⟨a, ha⟩
    simp_rw [hpoint]
    simp
  have he : (∑ b ∈ S, lastCount S b) = S.card * lastCount S a := by
    have hp : ∀ b ∈ S, lastCount S b = lastCount S a := fun b hb => lastCount_eq hb ha
    rw [sum_congr rfl hp]
    simp
  rw [he, Fintype.card_perm] at hsum
  exact hsum

noncomputable def beforeSet (π : Perm V) (a : V) : Finset V :=
  univ.filter (fun v => rank π v < rank π a)

theorem subset_before_iff {A : Finset V} {a : V} (ha : a ∉ A) (π : Perm V) :
    A ⊆ beforeSet π a ↔ IsLast π (insert a A) a := by
  classical
  constructor
  · intro h b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact le_refl _
    · exact (mem_filter.mp (h hb)).2.le
  · intro h b hb
    apply mem_filter.mpr
    refine ⟨mem_univ _, lt_of_le_of_ne (h b (mem_insert_of_mem hb)) ?_⟩
    intro he
    exact ha ((rank_injective π he) ▸ hb)

noncomputable def beforeCount (A : Finset V) (a : V) : ℕ :=
  #{π : Perm V | A ⊆ beforeSet π a}

theorem beforeCount_identity {A : Finset V} {a : V} (ha : a ∉ A) :
    (A.card + 1) * beforeCount A a = (Fintype.card V).factorial := by
  have he : beforeCount A a = lastCount (insert a A) a := by
    classical
    unfold beforeCount lastCount
    congr 1
    ext π
    simp [subset_before_iff ha]
  rw [he, ← card_insert_of_notMem ha]
  exact card_mul_lastCount (mem_insert_self _ _)

theorem sum_perm_localValue (F : Coeff (V := V)) (a : V) :
    (∑ π : Perm V, localValue F (beforeSet π a)) =
      ∑ A : Finset V, beforeCount A a * F A := by
  classical
  simp_rw [sum_powerset_eq_sum_ite]
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  unfold beforeCount
  rw [card_eq_sum_ones, sum_filter, sum_mul]
  simp only [ite_mul, one_mul, zero_mul]

/-- The exact permutation average used by Count, for any homogeneous coefficient table. -/
theorem homogeneous_perm_count {k : ℕ} (F : Coeff (V := V)) (a : V)
    (hF : Homogeneous k F) (havoid : ∀ A, F A ≠ 0 → a ∉ A) :
    (k + 1) * (∑ π : Perm V, localValue F (beforeSet π a)) =
      (Fintype.card V).factorial * ∑ A : Finset V, F A := by
  rw [sum_perm_localValue, mul_sum, mul_sum]
  apply sum_congr rfl
  intro A hA
  by_cases hFA : F A = 0
  · simp [hFA]
  have hk : A.card = k := by
    by_contra hn
    exact hFA (hF A hn)
  rw [← Nat.mul_assoc, ← hk, beforeCount_identity (havoid A hFA)]

section Rooted

variable {R : Type*} [Fintype R]

noncomputable def sampleValue (F : R → Coeff (V := V)) (pivot : R → V)
    (ω : R × Perm V) : ℕ := localValue (F ω.1) (beforeSet ω.2 (pivot ω.1))

theorem sample_card : Fintype.card (R × Perm V) =
    Fintype.card R * (Fintype.card V).factorial := by
  rw [Fintype.card_prod, Fintype.card_perm]

/-- The general coefficient-table form of Count, before relating coefficients to embeddings. -/
theorem rooted_perm_count {k : ℕ} (F : R → Coeff (V := V)) (pivot : R → V)
    (hF : ∀ u, Homogeneous k (F u))
    (havoid : ∀ u A, F u A ≠ 0 → pivot u ∉ A) :
    (k + 1) * (∑ ω : R × Perm V, sampleValue F pivot ω) =
      (Fintype.card V).factorial * ∑ u, ∑ A : Finset V, F u A := by
  unfold sampleValue
  rw [Fintype.sum_prod_type, mul_sum, mul_sum]
  apply sum_congr rfl
  intro u hu
  exact homogeneous_perm_count (F u) (pivot u) (hF u) (havoid u)

end Rooted

end Permutations

end TightTreeCounting
