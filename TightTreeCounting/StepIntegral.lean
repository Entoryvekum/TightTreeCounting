module

public import TightTreeCounting.LinearInterpolation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Exact integration of monotone step sequences, including fractional final intervals. -/

@[expose] public section

namespace TightTreeCounting

open Finset MeasureTheory intervalIntegral

noncomputable def realPrefix (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, a i

noncomputable def stepPrimitive (a : ℕ → ℝ) (s : ℝ) : ℝ :=
  sequenceInterp (realPrefix a) s

@[simp] theorem realPrefix_succ (a : ℕ → ℝ) (n : ℕ) :
    realPrefix a (n + 1) = realPrefix a n + a n := sum_range_succ _ _

theorem step_intervalIntegrable (a : ℕ → ℝ) (ha : Monotone a) (x y : ℝ) :
    IntervalIntegrable (fun u : ℝ => a ⌊u⌋₊) volume x y :=
  (ha.comp Nat.floor_mono).intervalIntegrable

theorem integral_step_piece (a : ℕ → ℝ) (n : ℕ) (s : ℝ)
    (hs : (n : ℝ) ≤ s) (hs' : s ≤ n + 1) :
    (∫ x in (n : ℝ)..s, a ⌊x⌋₊) = (s - n) * a n := by
  calc
    _ = ∫ _x in (n : ℝ)..s, a n := by
      apply integral_congr_Ioo_of_le hs
      intro x hx
      have hx0 : 0 ≤ x := (Nat.cast_nonneg n).trans hx.1.le
      have hfloor : ⌊x⌋₊ = n := (Nat.floor_eq_iff hx0).mpr ⟨hx.1.le, hx.2.trans_le hs'⟩
      change a ⌊x⌋₊ = a n
      rw [hfloor]
    _ = _ := by simp [intervalIntegral.integral_const, smul_eq_mul]

theorem integral_step_nat (a : ℕ → ℝ) (ha : Monotone a) (n : ℕ) :
    (∫ x in (0 : ℝ)..n, a ⌊x⌋₊) = realPrefix a n := by
  induction n with
  | zero => simp [realPrefix]
  | succ n ih =>
    have hn : (n + 1 : ℕ) = n + 1 := rfl
    rw [Nat.cast_add, Nat.cast_one,
      ← integral_add_adjacent_intervals (step_intervalIntegrable a ha 0 n)
        (step_intervalIntegrable a ha n (n + 1)), ih,
      integral_step_piece a n (n + 1) (by linarith) le_rfl, realPrefix_succ]
    ring

theorem integral_step_eq_primitive (a : ℕ → ℝ) (ha : Monotone a) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x in (0 : ℝ)..s, a ⌊x⌋₊) = stepPrimitive a s := by
  let n := ⌊s⌋₊
  have hn : (n : ℝ) ≤ s := Nat.floor_le hs
  have hn' : s ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one s).le
  rw [← integral_add_adjacent_intervals (step_intervalIntegrable a ha 0 n)
    (step_intervalIntegrable a ha n s), integral_step_nat a ha n, integral_step_piece a n s hn hn']
  unfold stepPrimitive sequenceInterp sequencePiece
  rw [realPrefix_succ]
  dsimp only [n]
  ring

theorem convexOn_stepPrimitive (a : ℕ → ℝ) (ha : Monotone a) :
    ConvexOn ℝ (Set.Ici 0) (stepPrimitive a) := by
  apply convexOn_sequenceInterp
  simpa only [realPrefix_succ, add_sub_cancel_left] using ha

@[simp] theorem stepPrimitive_nat (a : ℕ → ℝ) (n : ℕ) : stepPrimitive a n = realPrefix a n :=
  sequenceInterp_nat _ _

theorem stepPrimitive_piece (a : ℕ → ℝ) (ha : Monotone a) (n : ℕ) (s : ℝ)
    (hs : (n : ℝ) ≤ s) (hs' : s ≤ n + 1) :
    stepPrimitive a s = realPrefix a n + (s - n) * a n := by
  unfold stepPrimitive
  rw [sequenceInterp_eq_piece _ (by simpa only [realPrefix_succ, add_sub_cancel_left] using ha) n s hs hs']
  simp only [sequencePiece, realPrefix_succ, add_sub_cancel_left]

end TightTreeCounting
