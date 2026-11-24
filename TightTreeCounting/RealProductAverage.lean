module

public import TightTreeCounting.RealProductCounts
public import TightTreeCounting.ProductAverage

/-! Exact product averages for arbitrary real coefficients. -/

@[expose] public section

namespace TightTreeCounting.RealModel

open Finset Equiv

section ProductAverage

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem fiber_product_average (allowed : Finset V → Prop) (h0 : allowed ∅)
    (hdown : ∀ P Q, P ⊆ Q → allowed Q → allowed P)
    (a : V) (S : Finset V) (ha : a ∈ S) (F G : Coeff (V := V)) (p q : ℕ)
    (hF : Homogeneous p F) (hG : Homogeneous q G)
    (hFa : ∀ A, a ∈ A → F A = 0) (hGa : ∀ B, a ∈ B → G B = 0) :
    (∑ π ∈ stopFiber allowed a S, localValue (coeffProduct F G) (beforeSet π a)) =
      ((p + q).choose p : ℝ) * (∑ π ∈ stopFiber allowed a S,
        localValue F (beforeSet π a) * localValue G (suffixSet π S a)) := by
  classical
  rw [sum_convolution_localValue, sum_pair_localValue, mul_sum]
  apply sum_congr rfl
  intro A hA
  rw [mul_sum]
  apply sum_congr rfl
  intro B hB
  by_cases hFA : F A = 0
  · simp [hFA]
  by_cases hGB : G B = 0
  · simp [hGB]
  have hAc : A.card = p := by by_contra h; exact hFA (hF A h)
  have hBc : B.card = q := by by_contra h; exact hGB (hG B h)
  have haA : a ∉ A := fun h => hFA (hFa A h)
  have haB : a ∉ B := fun h => hGB (hGa B h)
  have hh := fiber_pair_count allowed h0 hdown a S A B ha haA haB
  rw [hAc, hBc] at hh
  have hm := congrArg (fun n : ℕ => (n : ℝ) * (F A * G B)) hh
  simpa only [Nat.cast_ite, Nat.cast_zero, Nat.cast_mul, ite_mul, zero_mul, mul_assoc] using hm.symm

theorem stopFiber_sum (allowed : Finset V → Prop) (a : V) (f : Perm V → ℝ) :
    (∑ S : Finset V, ∑ π ∈ stopFiber allowed a S, f π) =
      ∑ π ∈ prefixEvent allowed a ∅, f π := by
  classical
  have he : ∀ S : Finset V, (prefixEvent allowed a ∅).filter (fun π => stopSet allowed π = S) =
      stopFiber allowed a S := by
    intro S
    ext π
    simp only [prefixEvent, stopFiber, mem_filter, mem_univ, empty_subset, true_and]
  have hh := sum_fiberwise_of_maps_to (s := prefixEvent allowed a ∅) (t := univ)
    (g := stopSet allowed) (fun _ _ => mem_univ _) f
  simpa only [he] using hh

theorem stopFiber_sum_dependent (allowed : Finset V → Prop) (a : V) (f : Finset V → Perm V → ℝ) :
    (∑ S : Finset V, ∑ π ∈ stopFiber allowed a S, f S π) =
      ∑ π ∈ prefixEvent allowed a ∅, f (stopSet allowed π) π := by
  classical
  calc
    _ = ∑ S : Finset V, ∑ π ∈ stopFiber allowed a S, f (stopSet allowed π) π := by
      apply sum_congr rfl
      intro S hS
      apply sum_congr rfl
      intro π hπ
      rw [(mem_filter.mp hπ).2.2]
    _ = _ := stopFiber_sum allowed a _

/-- P-exact for a single root, on any downward-closed complete prefix event. -/
theorem product_average (allowed : Finset V → Prop) (h0 : allowed ∅)
    (hdown : ∀ P Q, P ⊆ Q → allowed Q → allowed P) (a : V)
    (hins : ∀ P, allowed P → allowed (insert a P))
    (F G : Coeff (V := V)) (p q : ℕ) (hF : Homogeneous p F) (hG : Homogeneous q G)
    (hFa : ∀ A, a ∈ A → F A = 0) (hGa : ∀ B, a ∈ B → G B = 0) :
    (∑ π ∈ prefixEvent allowed a ∅, localValue (coeffProduct F G) (beforeSet π a)) =
      ((p + q).choose p : ℝ) * (∑ π ∈ prefixEvent allowed a ∅,
        localValue F (beforeSet π a) * localValue G (suffixSet π (stopSet allowed π) a)) := by
  classical
  rw [← stopFiber_sum allowed a]
  have havg : ∀ S : Finset V,
      (∑ π ∈ stopFiber allowed a S, localValue (coeffProduct F G) (beforeSet π a)) =
        ((p + q).choose p : ℝ) * (∑ π ∈ stopFiber allowed a S,
          localValue F (beforeSet π a) * localValue G (suffixSet π S a)) := by
    intro S
    by_cases ha : a ∈ S
    · exact fiber_product_average allowed h0 hdown a S ha F G p q hF hG hFa hGa
    · have hempty : stopFiber allowed a S = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro π hπ hp
        have hm := pivot_mem_stopSet allowed a π hins hp.1
        rw [hp.2] at hm
        exact ha hm
      simp [hempty]
  simp_rw [havg]
  rw [← mul_sum, stopFiber_sum_dependent]

end ProductAverage

end TightTreeCounting.RealModel
