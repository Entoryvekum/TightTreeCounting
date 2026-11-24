module

public import TightTreeCounting.RealProduct
public import TightTreeCounting.RealTransfer

/-! Rescaling integrated quantiles to normalized atom masses. -/

@[expose] public section

namespace TightTreeCounting

open Finset MeasureTheory intervalIntegral Equiv

noncomputable def normalizedQuantile {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (L x : ℝ) : ℝ :=
  realQuantile f (L * x)

noncomputable def normalizedLower {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (L s : ℝ) : ℝ :=
  integratedLower f (L * s) / L

theorem normalizedLower_eq_integral {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    {L s : ℝ} (hL : 0 < L) (hs : 0 ≤ s) :
    normalizedLower f L s = ∫ x in (0 : ℝ)..s, normalizedQuantile f L x := by
  unfold normalizedLower normalizedQuantile
  rw [integratedLower_eq_integral _ (mul_nonneg hL.le hs), integral_comp_mul_left _ hL.ne']
  simp only [mul_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem normalized_convolution {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ)
    {L s : ℝ} (hL : 0 < L) :
    (∫ x in (0 : ℝ)..s, normalizedQuantile f L x * normalizedQuantile g L (s - x)) =
      (∫ x in (0 : ℝ)..(L * s), realQuantile f x * realQuantile g (L * s - x)) / L := by
  let h := fun x : ℝ => realQuantile f x * realQuantile g (L * s - x)
  have he : (fun x => normalizedQuantile f L x * normalizedQuantile g L (s - x)) =
      fun x => h (L * x) := by
    funext x
    unfold normalizedQuantile h
    rw [mul_sub]
  rw [he, integral_comp_mul_left h hL.ne']
  simp only [mul_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rfl

namespace RealModel

variable {R V : Type*} [Fintype R] [Fintype V] [DecidableEq V]

/-- The product inequality with arbitrary positive atom normalization. -/
theorem product_inequality (F G : R → Coeff (V := V)) (pivot : R → V) (p q : ℕ)
    (hF : ∀ u, Homogeneous p (F u)) (hG : ∀ u, Homogeneous q (G u))
    (hFa : ∀ u A, pivot u ∈ A → F u A = 0) (hGa : ∀ u A, pivot u ∈ A → G u A = 0)
    (hF0 : ∀ u S, 0 ≤ F u S) (hG0 : ∀ u S, 0 ≤ G u S)
    {L s : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hsK : L * s ≤ Fintype.card (R × Perm V)) :
    ((p + q).choose p : ℝ) *
      (∫ x in (0 : ℝ)..s, normalizedQuantile (sampleValue F pivot) L x *
        normalizedQuantile (sampleValue G pivot) L (s - x)) ≤
      normalizedLower (sampleValue (fun u => coeffProduct (F u) (G u)) pivot) L s := by
  rw [normalized_convolution _ _ hL]
  unfold normalizedLower
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hL.le
  exact product_integratedLower F G pivot p q hF hG hFa hGa hF0 hG0 (mul_nonneg hL.le hs) hsK


/-- The root-transfer inequality with each unmarked permutation assigned mass 1/n!. -/
theorem transfer_inequality {Q : Type*} [Fintype Q] [DecidableEq Q]
    (N : Q → Finset V) (F : Q → V → Coeff (V := V)) (k : ℕ)
    (hF : ∀ c b, b ∈ N c → Homogeneous k (F c b)) (hF0 : ∀ c b S, 0 ≤ F c b S)
    (C : ℝ) (hC : 0 < C) (hCQ : (Fintype.card Q : ℝ) ≤ C)
    {s : ℝ} (hs : 0 ≤ s)
    (hsK : ((Fintype.card V).factorial : ℝ) * s ≤ Fintype.card (FiberSample N)) :
    (k + 1 : ℝ) * (∑' q : ℕ, normalizedLower (fiberValue N F)
      (Fintype.card V).factorial (max (s - (q + 1 : ℝ) * C) 0)) ≤
      normalizedLower (transferValue N F) (Fintype.card V).factorial s := by
  let L : ℝ := (Fintype.card V).factorial
  have hL : 0 < L := by
    change (0 : ℝ) < ((Fintype.card V).factorial : ℝ)
    exact Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hbase : (Fintype.card (Q × Perm V) : ℝ) ≤ L * C := by
    rw [Fintype.card_prod, Fintype.card_perm, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right hCQ hL.le).trans_eq (mul_comm C L)
  have hh := transfer_integratedLower N F k hF hF0 (L * C) (mul_pos hL hC) hbase
    (mul_nonneg hL.le hs) hsK
  have harg (q : ℕ) : max (L * s - (q + 1 : ℝ) * (L * C)) 0 =
      L * max (s - (q + 1 : ℝ) * C) 0 := by
    rw [mul_max_of_nonneg _ _ hL.le, mul_zero]
    congr 1
    ring
  simp_rw [harg] at hh
  have hd := div_le_div_of_nonneg_right hh hL.le
  unfold normalizedLower
  rw [tsum_div_const, ← mul_div_assoc]
  exact hd

end RealModel

end TightTreeCounting
