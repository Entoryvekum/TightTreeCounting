module

public import TightTreeCounting.FallingFactorial

@[expose] public section

namespace TightTreeCounting

open Finset

theorem sum_range_blocks (f : ℕ → ℕ) (D m h : ℕ) :
    (∑ j ∈ range (D * m + h), f j) =
      (∑ u ∈ range m, ∑ v ∈ range D, f (D * u + v)) +
        ∑ v ∈ range h, f (D * m + v) := by
  have hfull : ∀ m, (∑ j ∈ range (D * m), f j) =
      ∑ u ∈ range m, ∑ v ∈ range D, f (D * u + v) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]
  rw [sum_range_add, hfull]

theorem sum_range_two_values (D h x y : ℕ) (hh : h ≤ D) :
    (∑ v ∈ range D, if v < h then x else y) = h * x + (D - h) * y := by
  conv_lhs => rw [← Nat.add_sub_of_le hh]
  rw [sum_range_add]
  have hfirst : ∀ v ∈ range h, (if v < h then x else y) = x := by
    intro v hv
    exact ite_eq_left (mem_range.mp hv)
  have hlast : ∀ v ∈ range (D - h), (if h + v < h then x else y) = y := by
    intro v hv
    exact ite_eq_right (by omega)
  rw [sum_congr rfl hfirst, sum_congr rfl hlast]
  simp

theorem reverse_block_div_low (D m h u v : ℕ) (hD : 0 < D) (hh : h < D)
    (hv : v < h) :
    (D * m + h - 1 - (D * u + v)) / D = m - u := by
  rw [Nat.add_comm (D * u) v, Nat.sub_add_eq, Nat.sub_mul_div]
  have he : D * m + h - 1 - v = D * m + (h - 1 - v) := by omega
  rw [he, Nat.mul_add_div hD, Nat.div_eq_of_lt (by omega : h - 1 - v < D)]
  simp

theorem reverse_block_div_high (D m h u v : ℕ) (hD : 0 < D) (hh : h ≤ v)
    (hv : v < D) :
    (D * m + h - 1 - (D * u + v)) / D = m - 1 - u := by
  rw [Nat.add_comm (D * u) v, Nat.sub_add_eq, Nat.sub_mul_div]
  cases m with
  | zero => simp [show h - 1 - v = 0 by omega]
  | succ m =>
    have he : D * (m + 1) + h - 1 - v = D * m + (D + h - 1 - v) := by
      rw [Nat.mul_succ]
      omega
    rw [he, Nat.mul_add_div hD, Nat.div_eq_of_lt (by omega : D + h - 1 - v < D)]
    simp

theorem convolution_blocks (D a b m h : ℕ) (hD : 0 < D) (hh : h < D) :
    (∑ j ∈ range (D * m + h), weight D a j * weight D b (D * m + h - 1 - j)) =
      (D - h) * (∑ u ∈ range m, fall u a * fall (m - 1 - u) b) +
        h * (∑ u ∈ range (m + 1), fall u a * fall (m - u) b) := by
  rw [sum_range_blocks]
  have hfull : ∀ u ∈ range m,
      (∑ v ∈ range D, weight D a (D * u + v) *
        weight D b (D * m + h - 1 - (D * u + v))) =
      h * (fall u a * fall (m - u) b) +
        (D - h) * (fall u a * fall (m - 1 - u) b) := by
    intro u hu
    have he : ∀ v ∈ range D,
        weight D a (D * u + v) * weight D b (D * m + h - 1 - (D * u + v)) =
        if v < h then fall u a * fall (m - u) b
        else fall u a * fall (m - 1 - u) b := by
      intro v hv
      simp only [weight, Nat.mul_add_div hD, Nat.div_eq_of_lt (mem_range.mp hv),
        Nat.add_zero]
      split_ifs with hvh
      · rw [reverse_block_div_low D m h u v hD hh hvh]
      · rw [reverse_block_div_high D m h u v hD (by omega) (mem_range.mp hv)]
    rw [sum_congr rfl he, sum_range_two_values D h _ _ hh.le]
  have htail : (∑ v ∈ range h, weight D a (D * m + v) *
      weight D b (D * m + h - 1 - (D * m + v))) = h * (fall m a * fall 0 b) := by
    have he : ∀ v ∈ range h,
        weight D a (D * m + v) * weight D b (D * m + h - 1 - (D * m + v)) =
        fall m a * fall 0 b := by
      intro v hv
      unfold weight
      rw [Nat.mul_add_div hD, Nat.div_eq_of_lt (lt_trans (mem_range.mp hv) hh),
        Nat.add_zero, reverse_block_div_low D m h m v hD hh (mem_range.mp hv)]
      simp
    rw [sum_congr rfl he]
    simp
  rw [sum_congr rfl hfull, htail, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_range_succ]
  simp only [Nat.sub_self]
  ring

/-- A2: the exact convolution identity for the common block length. -/
theorem bound_convolution (D a b J : ℕ) (hD : 0 < D) :
    bound D (a + b) J =
      (a + b).choose a *
        ∑ j ∈ range J, weight D a j * weight D b (J - 1 - j) := by
  let m := J / D
  let h := J % D
  have hh : h < D := Nat.mod_lt J hD
  have hJ : D * m + h = J := Nat.div_add_mod J D
  rw [← hJ, convolution_blocks D a b m h hD hh, Nat.mul_add,
    Nat.mul_left_comm _ (D - h), fall_vandermonde]
  have hsecond : (∑ u ∈ range (m + 1), fall u a * fall (m - u) b) =
      ∑ u ∈ range (m + 1), fall u a * fall ((m + 1) - 1 - u) b := by simp
  rw [hsecond, Nat.mul_left_comm _ h, fall_vandermonde,
    bound_block D (a + b) m h hD hh, sum_fall,
    Nat.choose_succ_succ']
  have hsplit : D - h + h = D := Nat.sub_add_cancel hh.le
  have hfall : fall m (a + b) = (a + b).factorial * m.choose (a + b) := rfl
  rw [hfall]
  calc
    _ = (D - h + h) * ((a + b).factorial * m.choose (a + b + 1)) +
        h * ((a + b).factorial * m.choose (a + b)) := by rw [hsplit]
    _ = _ := by ring

end TightTreeCounting
