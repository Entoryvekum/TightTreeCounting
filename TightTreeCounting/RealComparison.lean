module

public import TightTreeCounting.RealConvolution
public import TightTreeCounting.BlockConvolution
public import TightTreeCounting.RealInterpolation

/-! Falling-factorial comparison quantiles and their integral identities. -/

@[expose] public section

namespace TightTreeCounting

open Finset MeasureTheory intervalIntegral

noncomputable def comparisonQuantile (C : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (fall ⌊x / C⌋₊ k : ℝ)

noncomputable def comparisonIntegral (C : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  C * stepPrimitive (fun m => (fall m k : ℝ)) (s / C)

theorem cast_fall_monotone (k : ℕ) : Monotone (fun m => (fall m k : ℝ)) := by
  intro i j hij
  change (fall i k : ℝ) ≤ fall j k
  exact Nat.cast_le.mpr (fall_mono k hij)

theorem comparisonQuantile_monotone {C : ℝ} (hC : 0 < C) (k : ℕ) : Monotone (comparisonQuantile C k) :=
  (cast_fall_monotone k).comp (Nat.floor_mono.comp (fun _ _ h => div_le_div_of_nonneg_right h hC.le))

theorem comparisonIntegral_eq_integral {C : ℝ} (hC : 0 < C) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    comparisonIntegral C k s = ∫ x in (0 : ℝ)..s, comparisonQuantile C k x := by
  unfold comparisonIntegral comparisonQuantile
  rw [← integral_step_eq_primitive _ (cast_fall_monotone k) (div_nonneg hs hC.le)]
  rw [integral_comp_div (fun x : ℝ => (fall ⌊x⌋₊ k : ℝ)) hC.ne']
  simp only [zero_div, smul_eq_mul]

theorem realPrefix_cast_fall (k n : ℕ) : realPrefix (fun m => (fall m k : ℝ)) n = (bound 1 k n : ℝ) := by
  simp [realPrefix, bound, weight, Nat.cast_sum]

theorem sequenceInterp_mul (a : ℕ → ℝ) (c x : ℝ) :
    sequenceInterp (fun n => c * a n) x = c * sequenceInterp a x := by
  unfold sequenceInterp sequencePiece
  ring

theorem comparison_convolution_knots (a b n : ℕ) :
    realPrefix (fun m => (fall m (a + b) : ℝ)) n =
      ((a + b).choose a : ℝ) * convolutionKnot (fun m => (fall m a : ℝ)) (fun m => (fall m b : ℝ)) n := by
  have hh := congrArg (fun z : ℕ => (z : ℝ)) (bound_convolution 1 a b n (by omega))
  simpa only [realPrefix, bound, weight, Nat.div_one, convolutionKnot,
    Nat.cast_mul, Nat.cast_sum] using hh

theorem comparison_convolution_primitive (a b : ℕ) (s : ℝ) :
    stepPrimitive (fun m => (fall m (a + b) : ℝ)) s = ((a + b).choose a : ℝ) *
      stepConvolution (fun m => (fall m a : ℝ)) (fun m => (fall m b : ℝ)) s := by
  unfold stepPrimitive stepConvolution
  have he : realPrefix (fun m => (fall m (a + b) : ℝ)) = fun n =>
      ((a + b).choose a : ℝ) * convolutionKnot (fun m => (fall m a : ℝ)) (fun m => (fall m b : ℝ)) n :=
    funext (comparison_convolution_knots a b)
  rw [he, sequenceInterp_mul]

/-- The comparison-quantile convolution identity for positive real normalization and nonnegative mass. -/
theorem comparison_product_identity {C : ℝ} (hC : 0 < C) (a b : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    comparisonIntegral C (a + b) s = ((a + b).choose a : ℝ) *
      (∫ x in (0 : ℝ)..s, comparisonQuantile C a x * comparisonQuantile C b (s - x)) := by
  let f := fun x : ℝ => (fall ⌊x⌋₊ a : ℝ) * (fall ⌊s / C - x⌋₊ b : ℝ)
  have hi : (∫ x in (0 : ℝ)..s, comparisonQuantile C a x * comparisonQuantile C b (s - x)) =
      C * ∫ x in (0 : ℝ)..(s / C), f x := by
    have he : (fun x => comparisonQuantile C a x * comparisonQuantile C b (s - x)) =
        fun x => f (x / C) := by
      funext x
      simp only [comparisonQuantile, f, sub_div]
    rw [he, integral_comp_div f hC.ne']
    simp only [zero_div, smul_eq_mul]
  rw [hi]
  unfold comparisonIntegral
  rw [comparison_convolution_primitive, stepConvolution_eq_integral _ _ (div_nonneg hs hC.le)]
  dsimp only [f]
  ring


theorem stepPrimitive_linear (a : ℕ → ℝ) (ha : Monotone a) (m : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    stepPrimitive a (m + θ) = (1 - θ) * stepPrimitive a m + θ * stepPrimitive a (m + 1 : ℕ) := by
  rw [stepPrimitive_piece a ha m (m + θ) (by linarith) (by linarith),
    stepPrimitive_nat, stepPrimitive_nat, realPrefix_succ]
  ring

theorem stepPrimitive_shift_linear (a : ℕ → ℝ) (ha : Monotone a) (m n : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    stepPrimitive a (max ((m : ℝ) + θ - n) 0) =
      (1 - θ) * stepPrimitive a (max ((m : ℝ) - n) 0) +
        θ * stepPrimitive a (max (((m + 1 : ℕ) : ℝ) - n) 0) := by
  by_cases hnm : n ≤ m
  · have hmnR : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
    have hd : ((m - n : ℕ) : ℝ) = (m : ℝ) - n := Nat.cast_sub hnm
    have h0 : max ((m : ℝ) - n) 0 = (m - n : ℕ) := by rw [← hd]; exact max_eq_left (Nat.cast_nonneg _)
    have h1 : max (((m + 1 : ℕ) : ℝ) - n) 0 = ((m - n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one, hd]
      rw [max_eq_left (by linarith : 0 ≤ (m : ℝ) + 1 - n)]
      ring
    have hθ' : max ((m : ℝ) + θ - n) 0 = ((m - n : ℕ) : ℝ) + θ := by
      rw [max_eq_left (by linarith [show (0 : ℝ) ≤ (m - n : ℕ) from Nat.cast_nonneg _] : 0 ≤ (m : ℝ) + θ - n), hd]
      ring
    rw [h0, h1, hθ', stepPrimitive_linear a ha (m - n) hθ hθ1]
  · have hmn : m + 1 ≤ n := by omega
    have hcast : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    have hzero : stepPrimitive a 0 = 0 := by simp [stepPrimitive, sequenceInterp, sequencePiece, realPrefix]
    rw [max_eq_right (by linarith : (m : ℝ) + θ - n ≤ 0),
      max_eq_right (by linarith : (m : ℝ) - n ≤ 0),
      max_eq_right (by push_cast; linarith : (((m + 1 : ℕ) : ℝ) - n) ≤ 0), hzero]
    ring

theorem stepPrimitive_nat_sub (a : ℕ → ℝ) (J d : ℕ) :
    stepPrimitive a (max ((J : ℝ) - d) 0) = realPrefix a (J - d) := by
  by_cases hd : d ≤ J
  · rw [max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr hd)), ← Nat.cast_sub hd, stepPrimitive_nat]
  · have hJd : J ≤ d := by omega
    rw [max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr hJd)), Nat.sub_eq_zero_of_le hJd]
    simp [stepPrimitive, sequenceInterp, sequencePiece, realPrefix]

theorem comparison_transfer_unit (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    stepPrimitive (fun m => (fall m (k + 1) : ℝ)) s = (k + 1 : ℝ) *
      (∑' q : ℕ, stepPrimitive (fun m => (fall m k : ℝ)) (max (s - (q + 1 : ℝ)) 0)) := by
  let m := ⌊s⌋₊
  let θ := s - m
  let N := m + 1
  have hθ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hs)
  have hθ1 : θ ≤ 1 := by have hh := Nat.lt_floor_add_one s; dsimp [θ, m]; linarith
  have harg : (m : ℝ) + θ = s := by dsimp [θ]; ring
  have hnat (J : ℕ) (hJN : J ≤ N) :
      stepPrimitive (fun n => (fall n (k + 1) : ℝ)) J = (k + 1 : ℝ) *
        (∑ q ∈ range N, stepPrimitive (fun n => (fall n k : ℝ)) (max ((J : ℝ) - (q + 1 : ℕ)) 0)) := by
    have hh := congrArg (fun z : ℕ => (z : ℝ)) (bound_raise_extended 1 k J N (by omega) hJN)
    simp only [Nat.cast_mul, Nat.cast_sum] at hh
    rw [show ((k + 1 : ℕ) : ℝ) = (k + 1 : ℝ) by push_cast; rfl] at hh
    simpa only [stepPrimitive_nat, stepPrimitive_nat_sub, realPrefix_cast_fall,
      Nat.mul_one, Nat.cast_mul, Nat.cast_sum] using hh
  have h0 := hnat m (by dsimp [N]; omega)
  have h1 := hnat (m + 1) le_rfl
  have hfinite : stepPrimitive (fun n => (fall n (k + 1) : ℝ)) s = (k + 1 : ℝ) *
      (∑ q ∈ range N, stepPrimitive (fun n => (fall n k : ℝ)) (max (s - (q + 1 : ℝ)) 0)) := by
    rw [← harg, stepPrimitive_linear _ (cast_fall_monotone (k + 1)) m hθ hθ1]
    simp_rw [show ∀ q : ℕ, (q + 1 : ℝ) = ((q + 1 : ℕ) : ℝ) from fun q => by push_cast; rfl,
      stepPrimitive_shift_linear _ (cast_fall_monotone k) m _ hθ hθ1]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    push_cast at h0 h1 ⊢
    linear_combination (1 - θ) * h0 + θ * h1
  have htail : ∀ q : ℕ, q ∉ range N →
      stepPrimitive (fun n => (fall n k : ℝ)) (max (s - (q + 1 : ℝ)) 0) = 0 := by
    intro q hq
    have hqN : N ≤ q := by simpa only [mem_range, not_lt] using hq
    have hqR : (m : ℝ) + 1 ≤ q := by exact_mod_cast hqN
    rw [max_eq_right (by linarith : s - (q + 1 : ℝ) ≤ 0)]
    simp [stepPrimitive, sequenceInterp, sequencePiece, realPrefix]
  rw [tsum_eq_sum htail]
  exact hfinite

/-- The root-transfer summation identity for every positive real normalization. -/
theorem comparison_transfer_identity {C : ℝ} (hC : 0 < C) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    comparisonIntegral C (k + 1) s = (k + 1 : ℝ) *
      (∑' q : ℕ, comparisonIntegral C k (max (s - (q + 1 : ℝ) * C) 0)) := by
  have harg (q : ℕ) : max (s - (q + 1 : ℝ) * C) 0 / C = max (s / C - (q + 1 : ℝ)) 0 := by
    rw [← max_div_div_right hC.le, zero_div, sub_div, mul_div_cancel_right₀ _ hC.ne']
  unfold comparisonIntegral
  simp_rw [harg]
  rw [comparison_transfer_unit k (div_nonneg hs hC.le), tsum_mul_left]
  ring


/-- The interpolation identity relating falling factorials to the integrated comparison quantile. -/
theorem interpolatedFall_eq_primitive (t : ℕ) (ht : 0 < t) (x : ℝ) :
    interpolatedFall t x = (t : ℝ) * stepPrimitive (fun m => (fall m (t - 1) : ℝ)) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  have he : (fun m => (fall m (k + 1) : ℝ)) =
      fun n => (k + 1 : ℝ) * realPrefix (fun m => (fall m k : ℝ)) n := by
    funext n
    have hh := congrArg (fun z : ℕ => (z : ℝ)) (mul_sum_fall n k)
    simpa only [realPrefix, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sum] using hh.symm
  unfold interpolatedFall stepPrimitive
  rw [he, sequenceInterp_mul]
  push_cast
  rfl

end TightTreeCounting
