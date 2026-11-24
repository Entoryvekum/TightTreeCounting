module

public import TightTreeCounting.RealFiniteOrder

/-! The rearrangement estimate for two injectively selected marginals. -/

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

theorem sorted_pullback_le_real {Ω X : Type*} [Fintype Ω] [Fintype X] (f : Ω → ℝ)
    (e : X ↪ Ω) (h : Fin (Fintype.card X) ≃ X) (j : Fin (Fintype.card X)) :
    realOrderValue f j.val ≤ (fun i => f (e (h i))) (Tuple.sort (fun i => f (e (h i))) j) := by
  let x := fun i => f (e (h i))
  let ι : Fin (Fintype.card X) ↪ Fin (Fintype.card Ω) :=
    ⟨fun i => (realSortedEnum f).symm (e (h (Tuple.sort x i))),
      (realSortedEnum f).symm.injective.comp
        (e.injective.comp (h.injective.comp (Tuple.sort x).injective))⟩
  have he : ∀ i, (x ∘ Tuple.sort x) i = (f ∘ realSortedEnum f) (ι i) := by
    intro i
    change x (Tuple.sort x i) = f (realSortedEnum f ((realSortedEnum f).symm (e (h (Tuple.sort x i)))))
    rw [Equiv.apply_symm_apply]
  have hh := sorted_injection_le_real (f ∘ realSortedEnum f) (x ∘ Tuple.sort x)
    (realSortedEnum_monotone f) (Tuple.monotone_sort x) ι he j
  have hJ : Fintype.card X ≤ Fintype.card Ω := Fintype.card_le_of_injective e e.injective
  have hj : j.val < Fintype.card Ω := lt_of_lt_of_le j.isLt hJ
  simpa only [realOrderValue, dite_eq_left hj, Function.comp_apply] using hh

theorem sum_mul_lower_of_injections_real {Ω X : Type*} [Fintype Ω] [Fintype X]
    (f g : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω) (ef eg : X ↪ Ω) :
    (∑ j ∈ range (Fintype.card X), realOrderValue f j * realOrderValue g (Fintype.card X - 1 - j)) ≤
      ∑ x : X, f (ef x) * g (eg x) := by
  let h := (Fintype.equivFin X).symm
  let x := fun i => f (ef (h i))
  let y := fun i => g (eg (h i))
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ j : Fin (Fintype.card X), x (Tuple.sort x j) * y (Tuple.sort y (Fin.rev j)) := by
      apply sum_le_sum
      intro j hj
      apply mul_le_mul (sorted_pullback_le_real f ef h j)

      have hh := sorted_pullback_le_real g eg h (Fin.rev j)
      have hv : (Fin.rev j).val = Fintype.card X - 1 - j.val := by
        simp only [Fin.rev, Fin.val_mk]
        omega
      simpa only [hv] using hh
      · exact realOrderValue_nonneg g hg _
      · exact hf _
    _ ≤ ∑ j, x j * y j := reverse_rearrangement_real x y
    _ = _ := Equiv.sum_comp h (fun ω => f (ef ω) * g (eg ω))

end TightTreeCounting
