module

public import TightTreeCounting.MarkedQuantileBridge

/-! The product inequality for inverse-CDF quantiles. -/

@[expose] public section

namespace TightTreeCounting

open Finset MeasureTheory intervalIntegral Equiv

theorem ae_avoid_nat_range (a : ℕ → ℝ) : ∀ᵐ x : ℝ, ∀ n : ℕ, x ≠ a n := by
  have hnull : volume (Set.range a) = 0 := (Set.countable_range a).measure_zero volume
  have hh : ∀ᵐ x : ℝ, x ∉ Set.range a := by
    rw [ae_iff]
    simp only [not_not]
    exact hnull
  filter_upwards [hh] with x hx
  intro n he
  exact hx ⟨n, he.symm⟩

theorem normalizedCdf_convolution {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) (hg : ∀ ω, 0 ≤ g ω)
    {L s : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hsK : L * s ≤ Fintype.card Ω) :
    (∫ x in (0 : ℝ)..s, normalizedCdfQuantile f L x * normalizedCdfQuantile g L (s - x)) =
      ∫ x in (0 : ℝ)..s, normalizedQuantile f L x * normalizedQuantile g L (s - x) := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_avoid_nat_range (fun n => (n : ℝ) / L),
    ae_avoid_nat_range (fun n => s - (n : ℝ) / L)] with x hx hy
  intro hxs
  have hxs' : 0 < x ∧ x ≤ s := by simpa only [Set.uIoc_of_le hs, Set.mem_Ioc] using hxs
  have hxN : ∀ n : ℕ, L * x ≠ n := by
    intro n hn
    exact hx n ((eq_div_iff hL.ne').mpr (by simpa only [mul_comm] using hn))
  have hyN : ∀ n : ℕ, L * (s - x) ≠ n := by
    intro n hn
    have hh : s - x = (n : ℝ) / L :=
      (eq_div_iff hL.ne').mpr (by simpa only [mul_comm] using hn)
    exact hy n (by linarith)
  have hxK : L * x < Fintype.card Ω :=
    lt_of_le_of_ne ((mul_le_mul_of_nonneg_left hxs'.2 hL.le).trans hsK) (hxN _)
  have hyK : L * (s - x) < Fintype.card Ω :=
    lt_of_le_of_ne ((mul_le_mul_of_nonneg_left (sub_le_self s hxs'.1.le) hL.le).trans hsK) (hyN _)
  rw [normalizedCdfQuantile_eq f hL, normalizedCdfQuantile_eq g hL,
    cdfQuantile_eq_realQuantile f hf (mul_nonneg hL.le hxs'.1.le) hxK hxN,
    cdfQuantile_eq_realQuantile g hg (mul_nonneg hL.le (sub_nonneg.mpr hxs'.2)) hyK hyN]
  rfl

namespace RealModel

variable {R V : Type*} [Fintype R] [Fintype V] [DecidableEq V]

/-- The inverse-CDF product inequality for nonnegative real coefficients. -/
theorem product_cdf_inequality (F G : R → Coeff (V := V)) (pivot : R → V) (p q : ℕ)
    (hF : ∀ u, Homogeneous p (F u)) (hG : ∀ u, Homogeneous q (G u))
    (hFa : ∀ u A, pivot u ∈ A → F u A = 0) (hGa : ∀ u A, pivot u ∈ A → G u A = 0)
    (hF0 : ∀ u S, 0 ≤ F u S) (hG0 : ∀ u S, 0 ≤ G u S)
    {L s : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hsK : L * s ≤ Fintype.card (R × Perm V)) :
    ((p + q).choose p : ℝ) *
      (∫ x in (0 : ℝ)..s, normalizedCdfQuantile (sampleValue F pivot) L x *
        normalizedCdfQuantile (sampleValue G pivot) L (s - x)) ≤
      normalizedLower (sampleValue (fun u => coeffProduct (F u) (G u)) pivot) L s := by
  rw [normalizedCdf_convolution (sampleValue F pivot) (sampleValue G pivot) (fun ω => localValue_nonneg _ (hF0 ω.1) _)
    (fun ω => localValue_nonneg _ (hG0 ω.1) _) hL hs hsK]
  exact product_inequality F G pivot p q hF hG hFa hGa hF0 hG0 hL hs hsK

end RealModel
end TightTreeCounting
