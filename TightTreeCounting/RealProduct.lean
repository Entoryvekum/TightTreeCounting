module

public import TightTreeCounting.RealProductSublevel
public import TightTreeCounting.RealSublevels
public import TightTreeCounting.RealConvolution

/-! The real lower-quantile product inequality, at every real mass. -/

@[expose] public section

namespace TightTreeCounting.RealModel

open Finset Equiv

variable {R V : Type*} [Fintype R] [Fintype V] [decV : DecidableEq V]

/-- The product inequality on a finite equal-atom permutation space. -/
theorem product_integratedLower (F G : R → Coeff (V := V)) (pivot : R → V) (p q : ℕ)
    (hF : ∀ u, Homogeneous p (F u)) (hG : ∀ u, Homogeneous q (G u))
    (hFa : ∀ u A, pivot u ∈ A → F u A = 0) (hGa : ∀ u A, pivot u ∈ A → G u A = 0)
    (hF0 : ∀ u S, 0 ≤ F u S) (hG0 : ∀ u S, 0 ≤ G u S)
    {s : ℝ} (hs0 : 0 ≤ s) (hsK : s ≤ Fintype.card (R × Perm V)) :
    ((p + q).choose p : ℝ) *
      (∫ x in (0 : ℝ)..s, realQuantile (sampleValue F pivot) x *
        realQuantile (sampleValue G pivot) (s - x)) ≤
      integratedLower (sampleValue (fun u => coeffProduct (F u) (G u)) pivot) s := by
  classical
  let : DecidableEq V := decV
  let f := sampleValue F pivot
  let g := sampleValue G pivot
  let h := sampleValue (fun u => coeffProduct (F u) (G u)) pivot
  let Z := fun x : ℝ => ((p + q).choose p : ℝ) *
    stepConvolution (realOrderValue f) (realOrderValue g) x
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => localValue_nonneg _ (hF0 ω.1) _
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => localValue_nonneg _ (hG0 ω.1) _
  have hconv : ConvexOn ℝ (Set.Ici 0) Z := by
    simpa only [Z, smul_eq_mul] using ConvexOn.smul (Nat.cast_nonneg ((p + q).choose p))
      (convexOn_stepConvolution _ _ (realOrderValue_monotone f) (realOrderValue_monotone g)
        (realOrderValue_nonneg f hf0 0) (realOrderValue_nonneg g hg0 0))
  have hz : Z 0 ≤ 0 := by
    dsimp only [Z, stepConvolution]
    rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, sequenceInterp_nat]
    simp [convolutionKnot]
  have hlevels : ∀ τ : ℝ, Z #{ω : R × Perm V | h ω ≤ τ} ≤
      ∑ ω ∈ univ.filter (fun ω => h ω ≤ τ), h ω := by
    intro τ
    have hE : prefixSelected (productAllowed F G τ) pivot =
        univ.filter (fun ω => h ω ≤ τ) := by
      ext ω
      simp only [prefixSelected, mem_filter, mem_univ, true_and]
      rfl
    rw [← hE]
    have hh := product_sublevel F G pivot p q τ hF hG hFa hGa hF0 hG0
    simpa only [Z, stepConvolution, sequenceInterp_nat, convolutionKnot] using hh
  have hh := integratedLower_lower_of_all_sublevels h Z hconv hz hlevels hs0 hsK
  change Z s ≤ integratedLower h s at hh
  rw [show Z s = ((p + q).choose p : ℝ) * stepConvolution (realOrderValue f) (realOrderValue g) s from rfl,
    stepConvolution_eq_integral _ _ hs0] at hh
  exact hh

end TightTreeCounting.RealModel
