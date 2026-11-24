module

public import TightTreeCounting.StepIntegral

/-! Actual interval integrals of convolutions of step quantiles, including fractional mass. -/

@[expose] public section

namespace TightTreeCounting

open Finset MeasureTheory intervalIntegral

noncomputable def convolutionKnot (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, a i * b (n - 1 - i)

noncomputable def stepConvolution (a b : ℕ → ℝ) (s : ℝ) : ℝ :=
  sequenceInterp (convolutionKnot a b) s

theorem convolution_unit (a b : ℕ → ℝ) {m j : ℕ} (hjm : j < m) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IntervalIntegrable (fun x : ℝ => a ⌊x⌋₊ * b ⌊(m : ℝ) + θ - x⌋₊) volume j (j + 1) ∧
    (∫ x in (j : ℝ)..(j + 1), a ⌊x⌋₊ * b ⌊(m : ℝ) + θ - x⌋₊) =
      θ * (a j * b (m - j)) + (1 - θ) * (a j * b (m - 1 - j)) := by
  have hmj : ((m - j : ℕ) : ℝ) = (m : ℝ) - j := Nat.cast_sub hjm.le
  have hmj' : ((m - 1 - j : ℕ) : ℝ) = (m : ℝ) - 1 - j := by
    rw [Nat.cast_sub (by omega : j ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hleft : Set.EqOn (fun x : ℝ => a ⌊x⌋₊ * b ⌊(m : ℝ) + θ - x⌋₊)
      (fun _ => a j * b (m - j)) (Set.Ioo (j : ℝ) (j + θ)) := by
    intro x hx
    have hx0 : 0 ≤ x := (Nat.cast_nonneg j).trans hx.1.le
    have hfx : ⌊x⌋₊ = j := (Nat.floor_eq_iff hx0).mpr ⟨hx.1.le, by linarith [hx.2]⟩
    have hy0 : 0 ≤ (m : ℝ) + θ - x := by linarith [hx.2, show (0 : ℝ) ≤ (m - j : ℕ) from Nat.cast_nonneg _]
    have hfy : ⌊(m : ℝ) + θ - x⌋₊ = m - j := (Nat.floor_eq_iff hy0).mpr
      ⟨by rw [hmj]; linarith [hx.2], by rw [hmj]; linarith [hx.1]⟩
    change a ⌊x⌋₊ * b ⌊(m : ℝ) + θ - x⌋₊ = _
    rw [hfx, hfy]
  have hright : Set.EqOn (fun x : ℝ => a ⌊x⌋₊ * b ⌊(m : ℝ) + θ - x⌋₊)
      (fun _ => a j * b (m - 1 - j)) (Set.Ioo ((j : ℝ) + θ) (j + 1)) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j, hx.1]
    have hfx : ⌊x⌋₊ = j := (Nat.floor_eq_iff hx0).mpr ⟨by linarith [hx.1], hx.2⟩
    have hy0 : 0 ≤ (m : ℝ) + θ - x := by linarith [hx.2, show (0 : ℝ) ≤ (m - 1 - j : ℕ) from Nat.cast_nonneg _]
    have hfy : ⌊(m : ℝ) + θ - x⌋₊ = m - 1 - j := (Nat.floor_eq_iff hy0).mpr
      ⟨by rw [hmj']; linarith [hx.2], by rw [hmj']; linarith [hx.1]⟩
    change a ⌊x⌋₊ * b ⌊(m : ℝ) + θ - x⌋₊ = _
    rw [hfx, hfy]
  have hl : IntervalIntegrable (fun x : ℝ => a ⌊x⌋₊ * b ⌊(m : ℝ) + θ - x⌋₊)
      volume j (j + θ) := by
    apply (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => a j * b (m - j)) volume j (j + θ)).congr_uIoo
    rw [Set.uIoo_of_le (by linarith : (j : ℝ) ≤ j + θ)]
    exact hleft.symm
  have hr : IntervalIntegrable (fun x : ℝ => a ⌊x⌋₊ * b ⌊(m : ℝ) + θ - x⌋₊)
      volume (j + θ) (j + 1) := by
    apply (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => a j * b (m - 1 - j)) volume (j + θ) (j + 1)).congr_uIoo
    rw [Set.uIoo_of_le (by linarith : (j : ℝ) + θ ≤ j + 1)]
    exact hright.symm
  refine ⟨hl.trans hr, ?_⟩
  rw [← integral_add_adjacent_intervals hl hr,
    integral_congr_Ioo_of_le (by linarith : (j : ℝ) ≤ j + θ) hleft,
    integral_congr_Ioo_of_le (by linarith : (j : ℝ) + θ ≤ j + 1) hright]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem convolution_last (a b : ℕ → ℝ) (m : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IntervalIntegrable (fun x : ℝ => a ⌊x⌋₊ * b ⌊(m : ℝ) + θ - x⌋₊) volume m (m + θ) ∧
    (∫ x in (m : ℝ)..(m + θ), a ⌊x⌋₊ * b ⌊(m : ℝ) + θ - x⌋₊) = θ * (a m * b 0) := by
  have he : Set.EqOn (fun x : ℝ => a ⌊x⌋₊ * b ⌊(m : ℝ) + θ - x⌋₊)
      (fun _ => a m * b 0) (Set.Ioo (m : ℝ) (m + θ)) := by
    intro x hx
    have hx0 : 0 ≤ x := (Nat.cast_nonneg m).trans hx.1.le
    have hfx : ⌊x⌋₊ = m := (Nat.floor_eq_iff hx0).mpr ⟨hx.1.le, by linarith [hx.2]⟩
    have hy0 : 0 ≤ (m : ℝ) + θ - x := by linarith [hx.2]
    have hfy : ⌊(m : ℝ) + θ - x⌋₊ = 0 := (Nat.floor_eq_iff hy0).mpr
      ⟨by simp only [Nat.cast_zero]; exact hy0, by simp only [Nat.cast_zero]; linarith [hx.1]⟩
    change a ⌊x⌋₊ * b ⌊(m : ℝ) + θ - x⌋₊ = _
    rw [hfx, hfy]
  refine ⟨?_, ?_⟩
  · apply (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => a m * b 0) volume m (m + θ)).congr_uIoo
    rw [Set.uIoo_of_le (by linarith : (m : ℝ) ≤ m + θ)]
    exact he.symm
  · rw [integral_congr_Ioo_of_le (by linarith : (m : ℝ) ≤ m + θ) he]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring


theorem convolution_integral_piece (a b : ℕ → ℝ) (m : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∫ x in (0 : ℝ)..(m + θ), a ⌊x⌋₊ * b ⌊(m : ℝ) + θ - x⌋₊) =
      (1 - θ) * convolutionKnot a b m + θ * convolutionKnot a b (m + 1) := by
  let f := fun x : ℝ => a ⌊x⌋₊ * b ⌊(m : ℝ) + θ - x⌋₊
  have hp : ∀ n : ℕ, n ≤ m → IntervalIntegrable f volume 0 n ∧
      (∫ x in (0 : ℝ)..n, f x) = ∑ j ∈ range n,
        (θ * (a j * b (m - j)) + (1 - θ) * (a j * b (m - 1 - j))) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hnm
      have hh := ih (by omega)
      have hu := convolution_unit a b (show n < m by omega) hθ hθ1
      rw [Nat.cast_add, Nat.cast_one]
      refine ⟨hh.1.trans hu.1, ?_⟩
      rw [← integral_add_adjacent_intervals hh.1 hu.1, hh.2, hu.2, sum_range_succ]
  have hh := hp m le_rfl
  have hl := convolution_last a b m hθ hθ1
  rw [← integral_add_adjacent_intervals hh.1 hl.1, hh.2, hl.2]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  unfold convolutionKnot
  rw [sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self]
  ring

/-- The step-quantile convolution equals the linear interpolation of its integer-mass values. -/
theorem stepConvolution_eq_integral (a b : ℕ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    stepConvolution a b s = ∫ x in (0 : ℝ)..s, a ⌊x⌋₊ * b ⌊s - x⌋₊ := by
  let m := ⌊s⌋₊
  let θ := s - m
  have hθ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hs)
  have hθ1 : θ ≤ 1 := by have hh := Nat.lt_floor_add_one s; dsimp [θ, m]; linarith
  have harg : (m : ℝ) + θ = s := by dsimp [θ]; ring
  have hh := convolution_integral_piece a b m hθ hθ1
  rw [harg] at hh
  rw [hh]
  unfold stepConvolution sequenceInterp sequencePiece
  dsimp only [θ, m]
  ring

theorem convolutionKnot_slope (a b : ℕ → ℝ) (n : ℕ) :
    convolutionKnot a b (n + 1) - convolutionKnot a b n =
      a 0 * b n + ∑ i ∈ range n, (a (i + 1) - a i) * b (n - 1 - i) := by
  have hs : convolutionKnot a b (n + 1) = a 0 * b n +
      ∑ i ∈ range n, a (i + 1) * b (n - 1 - i) := by
    unfold convolutionKnot
    rw [sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i hi
    have hn : n - (i + 1) = n - 1 - i := by omega
    rw [hn]
  rw [hs]
  unfold convolutionKnot
  simp only [sub_mul, sum_sub_distrib]
  ring

theorem convolutionKnot_slope_mono (a b : ℕ → ℝ) (ha : Monotone a) (hb : Monotone b)
    (ha0 : 0 ≤ a 0) (hb0 : 0 ≤ b 0) :
    Monotone (fun n => convolutionKnot a b (n + 1) - convolutionKnot a b n) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [convolutionKnot_slope, convolutionKnot_slope, sum_range_succ]
  have hfirst : a 0 * b n ≤ a 0 * b (n + 1) := mul_le_mul_of_nonneg_left (hb (by omega)) ha0
  have hsum : (∑ i ∈ range n, (a (i + 1) - a i) * b (n - 1 - i)) ≤
      ∑ i ∈ range n, (a (i + 1) - a i) * b (n + 1 - 1 - i) := by
    apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (hb (by omega)) (sub_nonneg.mpr (ha (by omega)))
  have hlast : 0 ≤ (a (n + 1) - a n) * b (n + 1 - 1 - n) :=
    mul_nonneg (sub_nonneg.mpr (ha (by omega))) (hb0.trans (hb (by omega)))
  linarith

theorem convexOn_stepConvolution (a b : ℕ → ℝ) (ha : Monotone a) (hb : Monotone b)
    (ha0 : 0 ≤ a 0) (hb0 : 0 ≤ b 0) :
    ConvexOn ℝ (Set.Ici 0) (stepConvolution a b) :=
  convexOn_sequenceInterp _ (convolutionKnot_slope_mono a b ha hb ha0 hb0)

end TightTreeCounting
