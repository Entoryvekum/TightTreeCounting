module

public import TightTreeCounting.RealInvariantTransport

@[expose] public section

namespace TightTreeCounting

open Finset

theorem stepPrimitive_one (s : ℝ) : stepPrimitive (fun _ => (1 : ℝ)) s = s := by
  simp [stepPrimitive, sequenceInterp, sequencePiece, realPrefix]

theorem integratedLower_one {Ω : Type*} [Fintype Ω] {s : ℝ}
    (hs : 0 ≤ s) (hsK : s ≤ Fintype.card Ω) : integratedLower (fun _ : Ω => (1 : ℝ)) s = s := by
  by_cases hK : 0 < Fintype.card Ω
  · have he : realOrderValue (fun _ : Ω => (1 : ℝ)) = fun _ => (1 : ℝ) := by
      funext j
      unfold realOrderValue
      split_ifs <;> rfl
    change stepPrimitive (realOrderValue (fun _ : Ω => (1 : ℝ))) s = s
    rw [he, stepPrimitive_one]
  · have hs0 : s = 0 := by
      have hh : Fintype.card Ω = 0 := by omega
      rw [hh] at hsK
      norm_num at hsK
      linarith
    rw [hs0, integratedLower_zero]

theorem comparisonIntegral_degree_zero {C : ℝ} (hC : 0 < C) (s : ℝ) : comparisonIntegral C 0 s = s := by
  simp only [comparisonIntegral, fall_zero, Nat.cast_one, stepPrimitive_one]
  exact mul_div_cancel₀ s hC.ne'

theorem realInvariant_one {Ω : Type*} [Fintype Ω] {C : ℝ} (hC : 0 < C) :
    RealInvariant C 0 (fun _ : Ω => (1 : ℝ)) := by
  intro s hs hsK
  rw [comparisonIntegral_degree_zero hC, integratedLower_one hs hsK]

end TightTreeCounting
