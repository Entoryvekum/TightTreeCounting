module

public import TightTreeCounting.LinearInterpolation
public import TightTreeCounting.FallingFactorial
public import Mathlib.Analysis.SpecialFunctions.Pochhammer
public import Mathlib.Algebra.Order.Floor.Semifield

/-! Piecewise-linear falling-factorial interpolation and comparison with the real polynomial. -/

@[expose] public section

namespace TightTreeCounting

open Finset

noncomputable def realFall (t : ℕ) (x : ℝ) : ℝ := (descPochhammer ℝ t).eval x

noncomputable def interpolatedFall (t : ℕ) (x : ℝ) : ℝ :=
  sequenceInterp (fun m => (fall m t : ℝ)) x

@[simp] theorem realFall_nat (t m : ℕ) : realFall t m = (fall m t : ℝ) := by
  rw [realFall, descPochhammer_eval_eq_descFactorial, fall_eq_descFactorial]

@[simp] theorem interpolatedFall_nat (t m : ℕ) : interpolatedFall t m = (fall m t : ℝ) :=
  sequenceInterp_nat _ _

theorem fall_slope_mono (t : ℕ) :
    Monotone (fun m => (fall (m + 1) t : ℝ) - fall m t) := by
  cases t with
  | zero => simp only [fall_zero, Nat.cast_one, sub_self]; exact monotone_const
  | succ k =>
    have hd (m : ℕ) : (fall (m + 1) (k + 1) : ℝ) - fall m (k + 1) =
        (k + 1 : ℝ) * fall m k := by
      rw [fall_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    simp_rw [hd]
    intro i j hij
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (fall_mono k hij)) (by positivity)

theorem convexOn_interpolatedFall (t : ℕ) : ConvexOn ℝ (Set.Ici 0) (interpolatedFall t) :=
  convexOn_sequenceInterp _ (fall_slope_mono t)

theorem interpolatedFall_eq (t m : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    interpolatedFall t (m + θ) = (1 - θ) * (fall m t : ℝ) + θ * fall (m + 1) t := by
  rw [interpolatedFall, sequenceInterp_eq_piece _ (fall_slope_mono t) m (m + θ)
    (by linarith) (by linarith)]
  unfold sequencePiece
  ring

@[simp] theorem interpolatedFall_zero (t : ℕ) (ht : 0 < t) : interpolatedFall t 0 = 0 := by
  rw [show (0 : ℝ) = (0 : ℕ) by simp, interpolatedFall_nat]
  simp [fall, Nat.choose_eq_zero_of_lt ht]

theorem interpolatedFall_nonneg (t : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ interpolatedFall t x := by
  let m := ⌊x⌋₊
  have hlo : 0 ≤ x - m := sub_nonneg.mpr (Nat.floor_le hx)
  have hhi : x - m ≤ 1 := by have hh := Nat.lt_floor_add_one x; dsimp [m]; linarith
  have he := interpolatedFall_eq t m (x - m) hlo hhi
  rw [add_sub_cancel] at he
  rw [he]
  positivity

theorem realFall_le_interpolatedFall (t : ℕ) (ht : 0 < t) {x : ℝ}
    (hx : (t : ℝ) - 1 ≤ x) : realFall t x ≤ interpolatedFall t x := by
  have ht1 : 1 ≤ t := ht
  have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht1]; norm_num
  have hx0 : 0 ≤ x := le_trans (by exact_mod_cast Nat.zero_le (t - 1)) (hcast ▸ hx)
  let m := ⌊x⌋₊
  let θ := x - m
  have hθ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hx0)
  have hθ1 : θ ≤ 1 := by have hh := Nat.lt_floor_add_one x; dsimp [θ, m]; linarith
  have hm : (t : ℝ) - 1 ≤ m := by
    have hh : t - 1 ≤ m := (Nat.le_floor_iff hx0).mpr (hcast ▸ hx)
    rw [← hcast]
    exact_mod_cast hh
  have hh := (convexOn_descPochhammer_eval t).2 hm (show (t : ℝ) - 1 ≤ m + 1 by linarith)
    (sub_nonneg.mpr hθ1) hθ (show (1 - θ) + θ = 1 by ring)
  have harg : (1 - θ) * (m : ℝ) + θ * (m + 1) = x := by dsimp [θ]; ring
  simp only [smul_eq_mul] at hh
  rw [harg] at hh
  change realFall t x ≤ _ at hh
  have hb : realFall t x ≤ (1 - θ) * (fall m t : ℝ) + θ * fall (m + 1) t := by
    change realFall t x ≤ (1 - θ) * realFall t m + θ * realFall t (m + 1 : ℝ) at hh
    rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by simp, realFall_nat, realFall_nat] at hh
    exact hh
  convert hb using 1
  rw [show x = (m : ℝ) + θ by dsimp [θ]; ring, interpolatedFall_eq t m θ hθ hθ1]

end TightTreeCounting
