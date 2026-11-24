module

public import TightTreeCounting.Permutations

/-! Relative-last counting inside an event invariant under relabelling a support. -/

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

section RestrictedPermutations

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def restrictedLastCount (E : Finset (Perm V)) (S : Finset V) (a : V) : ℕ :=
  (E.filter (fun π => IsLast π S a)).card

theorem restrictedLastCount_eq {E : Finset (Perm V)} {S : Finset V} {a b : V}
    (ha : a ∈ S) (hb : b ∈ S)
    (hinv : ∀ π : Perm V, π * swap a b ∈ E ↔ π ∈ E) :
    restrictedLastCount E S a = restrictedLastCount E S b := by
  classical
  unfold restrictedLastCount
  have hleft : (E.filter (fun π => IsLast π S a)).card =
      ∑ π : Perm V, if π ∈ E ∧ IsLast π S a then 1 else 0 := by
    have hf : E.filter (fun π => IsLast π S a) =
        univ.filter (fun π => π ∈ E ∧ IsLast π S a) := by
      ext π
      simp only [mem_filter, mem_univ, true_and]
    rw [hf, card_eq_sum_ones, sum_filter]
  have hright : (E.filter (fun π => IsLast π S b)).card =
      ∑ π : Perm V, if π ∈ E ∧ IsLast π S b then 1 else 0 := by
    have hf : E.filter (fun π => IsLast π S b) =
        univ.filter (fun π => π ∈ E ∧ IsLast π S b) := by
      ext π
      simp only [mem_filter, mem_univ, true_and]
    rw [hf, card_eq_sum_ones, sum_filter]
  rw [hleft, hright]
  have he := Equiv.sum_comp (Equiv.mulRight (swap a b))
    (fun π : Perm V => if π ∈ E ∧ IsLast π S a then 1 else 0)
  change (∑ π : Perm V, if π * swap a b ∈ E ∧ IsLast (π * swap a b) S a then 1 else 0) = _ at he
  simp only [hinv, isLast_mul_swap ha hb] at he
  exact he.symm

theorem card_mul_restrictedLastCount {E : Finset (Perm V)} {S : Finset V} {a : V}
    (ha : a ∈ S)
    (hinv : ∀ b ∈ S, ∀ c ∈ S, ∀ π : Perm V, π * swap b c ∈ E ↔ π ∈ E) :
    S.card * restrictedLastCount E S a = E.card := by
  have hsum : (∑ b ∈ S, restrictedLastCount E S b) = E.card := by
    unfold restrictedLastCount
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    have hp : ∀ π ∈ E, (∑ b ∈ S, if IsLast π S b then 1 else 0) = 1 := by
      intro π hπ
      simpa only [card_eq_sum_ones, sum_filter] using card_last_elements π S ⟨a, ha⟩
    simpa only [card_eq_sum_ones] using sum_congr rfl hp
  have he : (∑ b ∈ S, restrictedLastCount E S b) = S.card * restrictedLastCount E S a := by
    have hp : ∀ b ∈ S, restrictedLastCount E S b = restrictedLastCount E S a := by
      intro b hb
      exact restrictedLastCount_eq hb ha (hinv b hb a ha)
    rw [sum_congr rfl hp]
    simp
  rwa [he] at hsum

theorem beforeSet_mul_swap {π : Perm V} {a b c : V}
    (hb : b ∈ beforeSet π a) (hc : c ∈ beforeSet π a) :
    beforeSet (π * swap b c) a = beforeSet π a := by
  have hb' := (mem_filter.mp hb).2
  have hc' := (mem_filter.mp hc).2
  have hba : b ≠ a := by intro he; subst b; exact lt_irrefl _ hb'
  have hca : c ≠ a := by intro he; subst c; exact lt_irrefl _ hc'
  have hab : a ≠ b := hba.symm
  have hac : a ≠ c := hca.symm
  ext x
  simp only [beforeSet, mem_filter, mem_univ, true_and]
  by_cases hxb : x = b
  · subst x
    simpa only [rank, Perm.mul_apply, swap_apply_of_ne_of_ne hab hac, swap_apply_left] using
      (iff_of_true hc' hb')
  by_cases hxc : x = c
  · subst x
    simpa only [rank, Perm.mul_apply, swap_apply_of_ne_of_ne hab hac, swap_apply_right] using
      (iff_of_true hb' hc')
  simp only [rank, Perm.mul_apply, swap_apply_of_ne_of_ne hab hac,
    swap_apply_of_ne_of_ne hxb hxc]

noncomputable def prefixEvent (allowed : Finset V → Prop) (a : V) (S : Finset V) :
    Finset (Perm V) := by
  classical
  exact univ.filter (fun π => S ⊆ beforeSet π a ∧ allowed (beforeSet π a))

theorem prefixEvent_swap (allowed : Finset V → Prop) (a : V) (S : Finset V)
    {b c : V} (hb : b ∈ S) (hc : c ∈ S) (π : Perm V) :
    π * swap b c ∈ prefixEvent allowed a S ↔ π ∈ prefixEvent allowed a S := by
  classical
  have hforward : ∀ ρ : Perm V, ρ ∈ prefixEvent allowed a S →
      ρ * swap b c ∈ prefixEvent allowed a S := by
    intro ρ hρ
    simp only [prefixEvent, mem_filter, mem_univ, true_and] at hρ ⊢
    rw [beforeSet_mul_swap (hρ.1 hb) (hρ.1 hc)]
    exact hρ
  constructor
  · intro h
    simpa [mul_assoc] using hforward (π * swap b c) h
  · exact hforward π

/-- The integer `1/(k+1)` averaging statement on any complete prefix-set event. -/
theorem prefixEvent_last_count (allowed : Finset V → Prop) (a : V) (S : Finset V)
    {b : V} (hb : b ∈ S) :
    S.card * restrictedLastCount (prefixEvent allowed a S) S b =
      (prefixEvent allowed a S).card :=
  card_mul_restrictedLastCount hb (fun _ hc _ hd π => prefixEvent_swap allowed a S hc hd π)

end RestrictedPermutations

end TightTreeCounting
