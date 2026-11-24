module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic

/-! Linear interpolation of a sequence with nondecreasing successive slopes. -/

@[expose] public section

namespace TightTreeCounting

noncomputable def sequencePiece (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  a n + (x - n) * (a (n + 1) - a n)

noncomputable def sequenceInterp (a : ℕ → ℝ) (x : ℝ) : ℝ := sequencePiece a ⌊x⌋₊ x

@[simp] theorem sequenceInterp_nat (a : ℕ → ℝ) (n : ℕ) : sequenceInterp a n = a n := by
  simp [sequenceInterp, sequencePiece]

theorem sequencePiece_step (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    sequencePiece a (n + 1) x - sequencePiece a n x =
      (x - (n + 1)) * ((a (n + 2) - a (n + 1)) - (a (n + 1) - a n)) := by
  simp only [sequencePiece, Nat.cast_add, Nat.cast_one]
  rw [show n + 1 + 1 = n + 2 by omega]
  ring

theorem sequencePiece_le (a : ℕ → ℝ) (ha : Monotone (fun n => a (n + 1) - a n))
    (n m : ℕ) (x : ℝ) (hx : (n : ℝ) ≤ x) (hx' : x ≤ n + 1) :
    sequencePiece a m x ≤ sequencePiece a n x := by
  have hd (j : ℕ) : 0 ≤ (a (j + 2) - a (j + 1)) - (a (j + 1) - a j) :=
    sub_nonneg.mpr (ha (Nat.le_succ j))
  by_cases hmn : m ≤ n
  · have hh : ∀ k, m ≤ k → k ≤ n → sequencePiece a m x ≤ sequencePiece a k x := by
      intro k hmk
      induction k, hmk using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ k hmk ih =>
        intro hkn
        have hk : (k + 1 : ℝ) ≤ x := by
          have hkc : (k + 1 : ℝ) ≤ n := by exact_mod_cast hkn
          exact hkc.trans hx
        have hs : sequencePiece a k x ≤ sequencePiece a (k + 1) x := by
          have hp := mul_nonneg (sub_nonneg.mpr hk) (hd k)
          rw [← sequencePiece_step] at hp
          linarith
        exact (ih (by omega)).trans hs
    exact hh n hmn le_rfl
  · have hnm : n ≤ m := by omega
    have hh : ∀ k, n ≤ k → sequencePiece a k x ≤ sequencePiece a n x := by
      intro k hnk
      induction k, hnk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hnk ih =>
        have hk : x ≤ (k + 1 : ℝ) := by
          have hkc : (n : ℝ) + 1 ≤ k + 1 := by exact_mod_cast Nat.add_le_add_right hnk 1
          exact hx'.trans hkc
        have hs : sequencePiece a (k + 1) x ≤ sequencePiece a k x := by
          have hp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk) (hd k)
          rw [← sequencePiece_step] at hp
          linarith
        exact hs.trans ih
    exact hh m hnm

theorem sequenceInterp_eq_piece (a : ℕ → ℝ)
    (ha : Monotone (fun n => a (n + 1) - a n)) (n : ℕ) (x : ℝ)
    (hx : (n : ℝ) ≤ x) (hx' : x ≤ n + 1) : sequenceInterp a x = sequencePiece a n x := by
  have hx0 : 0 ≤ x := (Nat.cast_nonneg n).trans hx
  apply le_antisymm
  · exact sequencePiece_le a ha n ⌊x⌋₊ x hx hx'
  · exact sequencePiece_le a ha ⌊x⌋₊ n x (Nat.floor_le hx0) (Nat.lt_floor_add_one x).le

theorem sequencePiece_le_interp (a : ℕ → ℝ)
    (ha : Monotone (fun n => a (n + 1) - a n)) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    sequencePiece a m x ≤ sequenceInterp a x :=
  sequencePiece_le a ha ⌊x⌋₊ m x (Nat.floor_le hx) (Nat.lt_floor_add_one x).le

theorem convexOn_sequenceInterp (a : ℕ → ℝ)
    (ha : Monotone (fun n => a (n + 1) - a n)) :
    ConvexOn ℝ (Set.Ici 0) (sequenceInterp a) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy α β hα hβ hsum
  let z := α * x + β * y
  have hz : 0 ≤ z := add_nonneg (mul_nonneg hα hx) (mul_nonneg hβ hy)
  let n := ⌊z⌋₊
  have hnx := sequencePiece_le_interp a ha n hx
  have hny := sequencePiece_le_interp a ha n hy
  change sequenceInterp a z ≤ α * sequenceInterp a x + β * sequenceInterp a y
  calc
    sequenceInterp a z = α * sequencePiece a n x + β * sequencePiece a n y := by
      change sequencePiece a n z = _
      dsimp [sequencePiece, z]
      linear_combination -(a n - (n : ℝ) * (a (n + 1) - a n)) * hsum
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hnx hα) (mul_le_mul_of_nonneg_left hny hβ)

end TightTreeCounting
