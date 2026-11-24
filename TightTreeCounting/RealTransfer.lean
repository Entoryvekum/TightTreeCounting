module

public import TightTreeCounting.RealFiberTransfer
public import TightTreeCounting.RealLowerProperties

/-! The root-transfer inequality for all real masses and real normalizations. -/

@[expose] public section

namespace TightTreeCounting.RealModel

open Finset Equiv

section Transfer

variable {Q V : Type*} [Fintype Q] [Fintype V] [decQ : DecidableEq Q] [decV : DecidableEq V]

/-- The root-transfer inequality on a finite equal-atom space with the exact base-fibre count. -/
theorem transfer_integratedLower_base (N : Q → Finset V) (F : Q → V → Coeff (V := V)) (k : ℕ)
    (hF : ∀ c b, b ∈ N c → Homogeneous k (F c b)) (hF0 : ∀ c b S, 0 ≤ F c b S)
    {s : ℝ} (hs0 : 0 ≤ s) (hsK : s ≤ Fintype.card (FiberSample N)) :
    (k + 1 : ℝ) * (∑ q ∈ range (Fintype.card (FiberSample N)),
      integratedLower (fiberValue N F)
        (max (s - ((q + 1) * Fintype.card (Q × Perm V) : ℕ)) 0)) ≤
      integratedLower (transferValue N F) s := by
  classical
  let : DecidableEq V := decV
  let f := fiberValue N F
  let h := transferValue N F
  let K := Fintype.card (FiberSample N)
  let B := Fintype.card (Q × Perm V)
  let Z := fun x : ℝ => (k + 1 : ℝ) * (∑ q ∈ range K,
    integratedLower f (max (x - ((q + 1) * B : ℕ)) 0))
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => localValue_nonneg _ (hF0 _ _) _
  have hconv : ConvexOn ℝ (Set.Ici 0) Z := by
    have hsum : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => ∑ q ∈ range K,
        integratedLower f (max (x - ((q + 1) * B : ℕ)) 0)) := by
      refine ⟨convex_Ici 0, ?_⟩
      intro x hx y hy α β hα hβ hab
      simp only [smul_eq_mul, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro q hq
      exact (convexOn_integratedLower_positivePart f hf0 (((q + 1) * B : ℕ) : ℝ)).2
        hx hy hα hβ hab
    simpa only [Z, smul_eq_mul] using hsum.smul (show (0 : ℝ) ≤ k + 1 by positivity)
  have hz : Z 0 ≤ 0 := by
    have he (q : ℕ) : max ((0 : ℝ) - ((q + 1) * B : ℕ)) 0 = 0 := by
      exact max_eq_right (sub_nonpos.mpr (Nat.cast_nonneg _))
    simp only [Z, he, integratedLower_zero, sum_const_zero, mul_zero, le_refl]
  have hlevels : ∀ τ : ℝ, Z #{ω : FiberSample N | h ω ≤ τ} ≤
      ∑ ω ∈ univ.filter (fun ω => h ω ≤ τ), h ω := by
    intro τ
    have hh := fiber_transfer_sublevel N F k hF hF0 τ
    simpa only [Z, integratedLower_nat_sub] using hh
  exact integratedLower_lower_of_all_sublevels h Z hconv hz hlevels hs0 hsK

/-- The root-transfer inequality for a positive real normalization at least the base-fibre count. -/
theorem transfer_integratedLower (N : Q → Finset V) (F : Q → V → Coeff (V := V)) (k : ℕ)
    (hF : ∀ c b, b ∈ N c → Homogeneous k (F c b)) (hF0 : ∀ c b S, 0 ≤ F c b S)
    (C : ℝ) (hC : 0 < C) (hCB : (Fintype.card (Q × Perm V) : ℝ) ≤ C)
    {s : ℝ} (hs0 : 0 ≤ s) (hsK : s ≤ Fintype.card (FiberSample N)) :
    (k + 1 : ℝ) * (∑' q : ℕ,
      integratedLower (fiberValue N F) (max (s - (q + 1 : ℝ) * C) 0)) ≤
      integratedLower (transferValue N F) s := by
  classical
  let K := Fintype.card (FiberSample N)
  have hf0 : ∀ ω : FiberSample N, 0 ≤ fiberValue N F ω := fun ω => localValue_nonneg _ (hF0 _ _) _
  have htail : ∀ q : ℕ, q ∉ range K →
      integratedLower (fiberValue N F) (max (s - (q + 1 : ℝ) * C) 0) = 0 := by
    intro q hq
    have hqK : K ≤ q := by simpa only [mem_range, not_lt] using hq
    have hshift : s ≤ (q + 1 : ℝ) * C := by
      by_cases hK : 0 < K
      · obtain ⟨ω⟩ := Fintype.card_pos_iff.mp hK
        have hBpos : 0 < Fintype.card (Q × Perm V) := Fintype.card_pos_iff.mpr
          ⟨(ω.1, ω.2.2)⟩
        have hC1 : 1 ≤ C := (by exact_mod_cast hBpos : (1 : ℝ) ≤ Fintype.card (Q × Perm V)).trans hCB
        have hqR : (K : ℝ) ≤ q := by exact_mod_cast hqK
        nlinarith [hsK]
      · have hK0 : K = 0 := by omega
        have hs : s = 0 := by
          have hsK' : s ≤ (K : ℝ) := hsK
          rw [hK0] at hsK'
          norm_num at hsK'
          linarith
        rw [hs]
        positivity
    rw [max_eq_right (sub_nonpos.mpr hshift), integratedLower_zero]
  rw [tsum_eq_sum htail]
  apply le_trans _ (transfer_integratedLower_base N F k hF hF0 hs0 hsK)
  apply mul_le_mul_of_nonneg_left _ (show (0 : ℝ) ≤ k + 1 by positivity)
  apply sum_le_sum
  intro q hq
  apply integratedLower_mono (fiberValue N F) hf0 (le_max_right _ _) (le_max_right _ _)
  apply max_le_max_right
  have hh := mul_le_mul_of_nonneg_left hCB (show (0 : ℝ) ≤ q + 1 by positivity)
  push_cast
  linarith

end Transfer

end TightTreeCounting.RealModel
