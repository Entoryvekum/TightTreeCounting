module

public import TightTreeCounting.RealComparison
public import TightTreeCounting.IntegralOrder
public import TightTreeCounting.RealProduct
public import TightTreeCounting.RealTransfer

/-! Preservation of integrated-quantile comparison bounds under products and root transfer. -/

@[expose] public section

namespace TightTreeCounting

open Finset MeasureTheory intervalIntegral Equiv

/-- An integrated-quantile comparison bound on a finite equal-atom space. -/
def RealInvariant {Ω : Type*} [Fintype Ω] (C : ℝ) (k : ℕ) (f : Ω → ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s ≤ Fintype.card Ω → comparisonIntegral C k s ≤ integratedLower f s

theorem comparisonQuantile_nonneg (C : ℝ) (k : ℕ) (x : ℝ) : 0 ≤ comparisonQuantile C k x :=
  Nat.cast_nonneg _

lemma integral_reflect_product (f g : ℝ → ℝ) (s : ℝ) :
    (∫ x in (0 : ℝ)..s, f x * g (s - x)) = ∫ x in (0 : ℝ)..s, g x * f (s - x) := by
  have hh := integral_comp_sub_left (fun x => g x * f (s - x)) (a := 0) (b := s) s
  simp only [sub_self, sub_zero, sub_sub_cancel] at hh
  rw [← hh]
  apply integral_congr
  intro x hx
  simp only [sub_sub_cancel]
  ring

theorem real_convolution_comparison {Ω : Type*} [Fintype Ω]
    (f g : Ω → ℝ) (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω)
    (C : ℝ) (hC : 0 < C) (a b : ℕ) (hf : RealInvariant C a f) (hg : RealInvariant C b g)
    {s : ℝ} (hs : 0 ≤ s) (hsK : s ≤ Fintype.card Ω) :
    (∫ x in (0 : ℝ)..s, comparisonQuantile C a x * comparisonQuantile C b (s - x)) ≤
      ∫ x in (0 : ℝ)..s, realQuantile f x * realQuantile g (s - x) := by
  have hfi : IntervalIntegrable (realQuantile f) volume 0 s := (realQuantile_monotone f).intervalIntegrable
  have hgi : IntervalIntegrable (realQuantile g) volume 0 s := (realQuantile_monotone g).intervalIntegrable
  have hai : IntervalIntegrable (comparisonQuantile C a) volume 0 s :=
    (comparisonQuantile_monotone hC a).intervalIntegrable
  have hbi : IntervalIntegrable (comparisonQuantile C b) volume 0 s :=
    (comparisonQuantile_monotone hC b).intervalIntegrable
  have hfirst := integral_order_comparison hs hfi hai
    (show AntitoneOn (fun x => realQuantile g (s - x)) (Set.Icc 0 s) from
      fun x _ y _ hxy => realQuantile_monotone g (by linarith))
    (fun x _ => realOrderValue_nonneg g hg0 _)
    (by
      intro y hy
      rw [← comparisonIntegral_eq_integral hC a hy.1, ← integratedLower_eq_integral f hy.1]
      exact hf y hy.1 (hy.2.trans hsK))
  have hsecond := integral_order_comparison hs hgi hbi
    (show AntitoneOn (fun x => comparisonQuantile C a (s - x)) (Set.Icc 0 s) from
      fun x _ y _ hxy => comparisonQuantile_monotone hC a (by linarith))
    (fun x _ => comparisonQuantile_nonneg C a _)
    (by
      intro y hy
      rw [← comparisonIntegral_eq_integral hC b hy.1, ← integratedLower_eq_integral g hy.1]
      exact hg y hy.1 (hy.2.trans hsK))
  rw [integral_reflect_product (comparisonQuantile C b) (comparisonQuantile C a) s] at hsecond
  rw [integral_reflect_product (realQuantile g) (comparisonQuantile C a) s] at hsecond
  exact hsecond.trans hfirst

namespace RealModel

variable {R V : Type*} [Fintype R] [Fintype V] [DecidableEq V]

/-- Products preserve the comparison bound for every positive real normalization. -/
theorem product_realInvariant (F G : R → Coeff (V := V)) (pivot : R → V) (p q : ℕ)
    (hF : ∀ u, Homogeneous p (F u)) (hG : ∀ u, Homogeneous q (G u))
    (hFa : ∀ u A, pivot u ∈ A → F u A = 0) (hGa : ∀ u A, pivot u ∈ A → G u A = 0)
    (hF0 : ∀ u S, 0 ≤ F u S) (hG0 : ∀ u S, 0 ≤ G u S)
    (C : ℝ) (hC : 0 < C)
    (hInvF : RealInvariant C p (sampleValue F pivot)) (hInvG : RealInvariant C q (sampleValue G pivot)) :
    RealInvariant C (p + q) (sampleValue (fun u => coeffProduct (F u) (G u)) pivot) := by
  intro s hs hsK
  rw [comparison_product_identity hC p q hs]
  have hh := real_convolution_comparison (sampleValue F pivot) (sampleValue G pivot)
    (fun ω => localValue_nonneg _ (hF0 _) _) (fun ω => localValue_nonneg _ (hG0 _) _)
    C hC p q hInvF hInvG hs hsK
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans
    (product_integratedLower F G pivot p q hF hG hFa hGa hF0 hG0 hs hsK)


lemma shifted_primitive_tail (B : ℝ → ℝ) (hB : B 0 = 0) {C s : ℝ}
    (hC : 0 < C) (q : ℕ) (hq : q ∉ range (⌊s / C⌋₊ + 1)) :
    B (max (s - (q + 1 : ℝ) * C) 0) = 0 := by
  have hqN : ⌊s / C⌋₊ + 1 ≤ q := by simpa only [mem_range, not_lt] using hq
  have hh : s / C < (q : ℝ) := (Nat.lt_floor_add_one (s / C)).trans_le (by exact_mod_cast hqN)
  have hshift : s < (q + 1 : ℝ) * C := (div_lt_iff₀ hC).mp (by linarith)
  rw [max_eq_right (sub_nonpos.mpr hshift.le), hB]

/-- Root transfer preserves the comparison bound. -/
theorem transfer_realInvariant {Q : Type*} [Fintype Q] [DecidableEq Q]
    (N : Q → Finset V) (F : Q → V → Coeff (V := V)) (k : ℕ)
    (hF : ∀ c b, b ∈ N c → Homogeneous k (F c b)) (hF0 : ∀ c b S, 0 ≤ F c b S)
    (C : ℝ) (hC : 0 < C) (hCB : (Fintype.card (Q × Perm V) : ℝ) ≤ C)
    (hInv : RealInvariant C k (fiberValue N F)) :
    RealInvariant C (k + 1) (transferValue N F) := by
  intro s hs hsK
  have hh := transfer_integratedLower N F k hF hF0 C hC hCB hs hsK
  have hB0 : comparisonIntegral C k 0 = 0 := by
    simp [comparisonIntegral, stepPrimitive, sequenceInterp, sequencePiece, realPrefix]
  rw [tsum_eq_sum (shifted_primitive_tail (integratedLower (fiberValue N F))
    (integratedLower_zero _) hC)] at hh
  rw [comparison_transfer_identity hC k hs,
    tsum_eq_sum (shifted_primitive_tail (comparisonIntegral C k) hB0 hC)]
  apply le_trans _ hh
  apply mul_le_mul_of_nonneg_left _ (show (0 : ℝ) ≤ k + 1 by positivity)
  apply sum_le_sum
  intro q hq
  have hd : 0 ≤ (q + 1 : ℝ) * C := mul_nonneg (by positivity) hC.le
  apply hInv _ (le_max_right _ _)
  exact (max_le (sub_le_self s hd) hs).trans hsK

end RealModel

end TightTreeCounting
