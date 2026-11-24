module

public import TightTreeCounting.RealSublevels

@[expose] public section

namespace TightTreeCounting

open Finset MeasureTheory intervalIntegral

@[simp] theorem integratedLower_zero {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    integratedLower f 0 = 0 := by
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, integratedLower_nat]
  simp [realLowerSum, realPrefix]

theorem integratedLower_mono {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) : MonotoneOn (integratedLower f) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [integratedLower_eq_integral f hx, integratedLower_eq_integral f hy]
  exact integral_mono_interval le_rfl hx hxy
    (Filter.Eventually.of_forall (fun x => realOrderValue_nonneg f hf _))
    (step_intervalIntegrable _ (realOrderValue_monotone f) 0 y)

theorem convexOn_integratedLower_positivePart {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) (d : ℝ) :
    ConvexOn ℝ (Set.Ici 0) (fun s => integratedLower f (max (s - d) 0)) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy α β hα hβ hsum
  let X := max (x - d) 0
  let Y := max (y - d) 0
  have hX : 0 ≤ X := le_max_right _ _
  have hY : 0 ≤ Y := le_max_right _ _
  have hw : max (α * x + β * y - d) 0 ≤ α * X + β * Y := by
    apply max_le
    · have hxx : x - d ≤ X := le_max_left _ _
      have hyy : y - d ≤ Y := le_max_left _ _
      have hh := add_le_add (mul_le_mul_of_nonneg_left hxx hα) (mul_le_mul_of_nonneg_left hyy hβ)
      nlinarith [congrArg (fun z : ℝ => z * d) hsum]
    · exact add_nonneg (mul_nonneg hα hX) (mul_nonneg hβ hY)
  change integratedLower f (max (α * x + β * y - d) 0) ≤
    α * integratedLower f X + β * integratedLower f Y
  exact (integratedLower_mono f hf (le_max_right _ _)
    (add_nonneg (mul_nonneg hα hX) (mul_nonneg hβ hY)) hw).trans
    ((convexOn_integratedLower f).2 hX hY hα hβ hsum)

theorem integratedLower_nat_sub {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (J d : ℕ) :
    integratedLower f (max ((J : ℝ) - d) 0) = realLowerSum f (J - d) := by
  by_cases hd : d ≤ J
  · rw [max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr hd)), ← Nat.cast_sub hd, integratedLower_nat]
  · have hJd : J ≤ d := by omega
    rw [max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr hJd)), integratedLower_zero,
      Nat.sub_eq_zero_of_le hJd]
    simp [realLowerSum, realPrefix]

end TightTreeCounting
