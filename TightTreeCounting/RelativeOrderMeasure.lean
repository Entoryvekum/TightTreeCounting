module

public import TightTreeCounting.RelativeOrderCount
public import TightTreeCounting.RealProductCounts

/-! Full permutations and marked relative orders have identical normalized distributions. -/

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem relativeOrder_card (S : Finset V) :
    Fintype.card (Fin (Fintype.card S) ≃ S) = (Fintype.card S).factorial := by
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  calc
    _ = Fintype.card (Perm S) := Fintype.card_congr (Equiv.equivCongr e (Equiv.refl S))
    _ = _ := Fintype.card_perm

theorem relative_pattern_count_total (S : Finset V) (e : Fin (Fintype.card S) ≃ S) :
    (Fintype.card S).factorial * patternCount univ S e = (Fintype.card V).factorial := by
  classical
  have hh := relative_event_card univ S (by intros; simp) (fun _ => True) e
  simpa only [filter_true, card_univ, relativeOrder_card, Fintype.card_perm] using hh.symm

theorem relative_order_sum (S : Finset V) (g : (Fin (Fintype.card S) ≃ S) → ℝ)
    (e : Fin (Fintype.card S) ≃ S) :
    (∑ π : Perm V, g (relativeEnum π S)) = (patternCount univ S e : ℝ) * ∑ ρ, g ρ := by
  classical
  have hh := sum_fiberwise_of_maps_to (s := (univ : Finset (Perm V)))
    (t := (univ : Finset (Fin (Fintype.card S) ≃ S))) (g := fun π => relativeEnum π S)
    (fun _ _ => mem_univ _) (fun π => g (relativeEnum π S))
  have hf (ρ : Fin (Fintype.card S) ≃ S) :
      (∑ π ∈ univ.filter (fun π => relativeEnum π S = ρ), g (relativeEnum π S)) =
        (patternCount univ S e : ℝ) * g ρ := by
    calc
      _ = ∑ π ∈ univ.filter (fun π => relativeEnum π S = ρ), g ρ := by
        apply sum_congr rfl
        intro π hπ
        rw [(mem_filter.mp hπ).2]
      _ = (patternCount univ S ρ : ℝ) * g ρ := by simp [patternCount]
      _ = _ := by rw [patternCount_eq univ S (by intros; simp) ρ e]
  simpa only [hf, ← mul_sum] using hh.symm

/-- Equal normalized expectations for every function of the relative marked order.
Thus adding unrelated root vertices to the permutation does not alter its law. -/
theorem relative_order_normalized_sum (S : Finset V) (g : (Fin (Fintype.card S) ≃ S) → ℝ) :
    (∑ π : Perm V, g (relativeEnum π S)) / (Fintype.card V).factorial =
      (∑ ρ, g ρ) / (Fintype.card S).factorial := by
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  have htotal := congrArg (fun n : ℕ => (n : ℝ)) (relative_pattern_count_total S e)
  simp only [Nat.cast_mul] at htotal
  have hV : ((Fintype.card V).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hS : ((Fintype.card S).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [relative_order_sum S g e]
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * ∑ ρ, g ρ) htotal]


noncomputable def markedBefore (S : Finset V) (ρ : Fin (Fintype.card S) ≃ S) (a : S) : Finset V :=
  (univ.filter (fun v : S => ρ.symm v < ρ.symm a)).map ⟨Subtype.val, Subtype.val_injective⟩

theorem markedBefore_relativeEnum (S : Finset V) (π : Perm V) (a : S) :
    markedBefore S (relativeEnum π S) a = beforeSet π a.val ∩ S := by
  ext v
  constructor
  · intro hv
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
    have hr : rank π x.val < rank π a.val :=
      (relativeIndex_lt_iff π S x a).mp (mem_filter.mp hx).2
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hr⟩, x.property⟩
  · intro hv
    let x : S := ⟨v, (mem_inter.mp hv).2⟩
    apply mem_map.mpr
    refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    exact (relativeIndex_lt_iff π S x a).mpr (mem_filter.mp (mem_inter.mp hv).1).2

namespace RealModel

theorem localValue_inter_of_support (F : Coeff (V := V)) (S P : Finset V)
    (hF : ∀ A, F A ≠ 0 → A ⊆ S) : localValue F (P ∩ S) = localValue F P := by
  rw [sum_powerset_eq_sum_ite, sum_powerset_eq_sum_ite]
  apply sum_congr rfl
  intro A hA
  by_cases hFA : F A = 0
  · simp [hFA]
  have hs := hF A hFA
  simp only [subset_inter_iff, hs, and_true]

/-- Marked and full-permutation evaluations have the same normalized law
whenever the coefficients ignore the deleted vertices. -/
theorem marked_permutation_normalized_sum (F : Coeff (V := V)) (S : Finset V) (a : S)
    (hF : ∀ A, F A ≠ 0 → A ⊆ S) :
    (∑ π : Perm V, localValue F (beforeSet π a.val)) / (Fintype.card V).factorial =
      (∑ ρ : Fin (Fintype.card S) ≃ S, localValue F (markedBefore S ρ a)) / (Fintype.card S).factorial := by
  have hh := relative_order_normalized_sum S (fun ρ => localValue F (markedBefore S ρ a))
  simp_rw [markedBefore_relativeEnum, localValue_inter_of_support F S _ hF] at hh
  exact hh


/-- Equality of the complete pushforward laws, expressed for every real-valued test function. -/
theorem marked_permutation_law (F : Coeff (V := V)) (S : Finset V) (a : S)
    (hF : ∀ A, F A ≠ 0 → A ⊆ S) (φ : ℝ → ℝ) :
    (∑ π : Perm V, φ (localValue F (beforeSet π a.val))) / (Fintype.card V).factorial =
      (∑ ρ : Fin (Fintype.card S) ≃ S, φ (localValue F (markedBefore S ρ a))) / (Fintype.card S).factorial := by
  have hh := relative_order_normalized_sum S (fun ρ => φ (localValue F (markedBefore S ρ a)))
  simp_rw [markedBefore_relativeEnum, localValue_inter_of_support F S _ hF] at hh
  exact hh

end RealModel

noncomputable def markedCarrier {r : ℕ} (root : Fin r ↪ V) (i : Fin r) : Finset V :=
  insert (root i) (univ \ univ.map root)

theorem markedCarrier_card {r : ℕ} (root : Fin r ↪ V) (i : Fin r) :
    (markedCarrier root i).card = Fintype.card V - r + 1 := by
  have hn : root i ∉ univ \ univ.map root := by
    simp only [mem_sdiff, mem_univ, true_and, not_not]
    exact mem_map.mpr ⟨i, mem_univ _, rfl⟩
  rw [markedCarrier, card_insert_of_notMem hn, card_sdiff_of_subset (subset_univ _)]
  simp

namespace RealModel

theorem root_marked_permutation_law {r : ℕ} (F : Coeff (V := V))
    (root : Fin r ↪ V) (i : Fin r) (hF : ∀ j A, root j ∈ A → F A = 0) (φ : ℝ → ℝ) :
    (∑ π : Perm V, φ (localValue F (beforeSet π (root i)))) / (Fintype.card V).factorial =
      (∑ ρ : Fin (Fintype.card (markedCarrier root i)) ≃ markedCarrier root i,
        φ (localValue F (markedBefore (markedCarrier root i) ρ ⟨root i, mem_insert_self _ _⟩))) /
        (Fintype.card V - r + 1).factorial := by
  have hs : ∀ A, F A ≠ 0 → A ⊆ markedCarrier root i := by
    intro A hA v hv
    apply mem_insert_of_mem
    apply mem_sdiff.mpr
    refine ⟨mem_univ _, ?_⟩
    intro hroot
    obtain ⟨j, hj, hjv⟩ := mem_map.mp hroot
    exact hA (hF j A (hjv ▸ hv))
  have hh := marked_permutation_law F (markedCarrier root i) ⟨root i, mem_insert_self _ _⟩ hs φ
  simpa only [Fintype.card_coe, markedCarrier_card] using hh

end RealModel

end TightTreeCounting
