module

public import TightTreeCounting.QuantileLaw
public import TightTreeCounting.QuantileCDF
public import TightTreeCounting.RelativeOrderMeasure

/-! Equivalence of normalized inverse-CDF quantiles and marked-permutation models. -/

@[expose] public section

namespace TightTreeCounting

open Finset MeasureTheory intervalIntegral Equiv

noncomputable def normalizedCdfQuantile {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (L x : ℝ) : ℝ := by
  classical
  exact sInf {y : ℝ | 0 ≤ y ∧ x ≤ (#{ω : Ω | f ω ≤ y} : ℝ) / L}

theorem normalizedCdfQuantile_eq {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) {L : ℝ} (hL : 0 < L) (x : ℝ) :
    normalizedCdfQuantile f L x = cdfQuantile f (L * x) := by
  classical
  unfold normalizedCdfQuantile cdfQuantile
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, le_div_iff₀ hL, mul_comm]

/-- Equality of normalized laws gives equality of the exact inverse-CDF functions. -/
theorem normalizedCdfQuantile_eq_of_law {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → ℝ) (g : Y → ℝ) (L K : ℝ)
    (h : ∀ φ : ℝ → ℝ, (∑ x, φ (f x)) / L = (∑ y, φ (g y)) / K) (x : ℝ) :
    normalizedCdfQuantile f L x = normalizedCdfQuantile g K x := by
  classical
  unfold normalizedCdfQuantile
  congr 1
  ext y
  have hh : (#{a : X | f a ≤ y} : ℝ) / L = (#{b : Y | g b ≤ y} : ℝ) / K := by
    simpa only [card_eq_sum_ones, sum_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero] using h (fun z => if z ≤ y then 1 else 0)
  simp only [Set.mem_ofPred_eq, hh]

theorem normalizedLower_eq_cdfIntegral {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) {L s : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hsK : L * s ≤ Fintype.card Ω) :
    normalizedLower f L s = ∫ x in (0 : ℝ)..s, normalizedCdfQuantile f L x := by
  simp_rw [normalizedCdfQuantile_eq f hL]
  unfold normalizedLower
  rw [integratedLower_eq_cdfIntegral f hf (mul_nonneg hL.le hs) hsK]
  have hh := integral_comp_mul_left (cdfQuantile f) hL.ne' (a := 0) (b := s)
  simpa only [mul_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using hh.symm

theorem marked_integratedLower_eq {V : Type*} [Fintype V] [DecidableEq V]
    (F : RealModel.Coeff (V := V)) (S : Finset V) (a : S)
    (hF : ∀ A, F A ≠ 0 → A ⊆ S) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    normalizedLower (fun π : Perm V => RealModel.localValue F (beforeSet π a.val)) (Fintype.card V).factorial s =
      normalizedLower (fun ρ : Fin (Fintype.card S) ≃ S => RealModel.localValue F (markedBefore S ρ a))
        (Fintype.card S).factorial s := by
  have hV : (0 : ℝ) < (Fintype.card V).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hS : (0 : ℝ) < (Fintype.card S).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply normalizedLower_eq_of_law _ _ hV hS hs
  · rw [Fintype.card_perm]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs1 hV.le
  · rw [relativeOrder_card]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs1 hS.le
  · intro c
    exact RealModel.marked_permutation_law F S a hF (fun x => max (c - x) 0)


abbrev markedFamilySample {R V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (root : R → Fin r ↪ V) (i : Fin r) :=
  Σ u : R, Fin (Fintype.card (markedCarrier (root u) i)) ≃ markedCarrier (root u) i

noncomputable def markedFamilyValue {R V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (F : R → RealModel.Coeff (V := V)) (root : R → Fin r ↪ V) (i : Fin r)
    (ω : markedFamilySample root i) : ℝ :=
  RealModel.localValue (F ω.1) (markedBefore (markedCarrier (root ω.1) i) ω.2
    ⟨root ω.1 i, mem_insert_self _ _⟩)

theorem markedFamilySample_card {R V : Type*} [Fintype R] [Fintype V] [DecidableEq V] {r : ℕ}
    (root : R → Fin r ↪ V) (i : Fin r) :
    Fintype.card (markedFamilySample root i) = Fintype.card R * (Fintype.card V - r + 1).factorial := by
  unfold markedFamilySample
  rw [Fintype.card_sigma]
  simp_rw [relativeOrder_card]
  simp only [Fintype.card_coe, markedCarrier_card, sum_const, card_univ, Nat.nsmul_eq_mul]

theorem markedFamily_law {R V : Type*} [Fintype R] [Fintype V] [DecidableEq V] {r : ℕ}
    (F : R → RealModel.Coeff (V := V)) (root : R → Fin r ↪ V) (i : Fin r)
    (hF : ∀ u j A, root u j ∈ A → F u A = 0) (φ : ℝ → ℝ) :
    (∑ ω : R × Perm V, φ (RealModel.sampleValue F (fun u => root u i) ω)) / (Fintype.card V).factorial =
      (∑ ω : markedFamilySample root i, φ (markedFamilyValue F root i ω)) / (Fintype.card V - r + 1).factorial := by
  classical
  rw [Fintype.sum_prod_type, Fintype.sum_sigma, sum_div, sum_div]
  apply sum_congr rfl
  intro u hu
  exact RealModel.root_marked_permutation_law (F u) (root u) i (hF u) φ

theorem markedFamily_cdfQuantile_eq {R V : Type*} [Fintype R] [Fintype V] [DecidableEq V] {r : ℕ}
    (F : R → RealModel.Coeff (V := V)) (root : R → Fin r ↪ V) (i : Fin r)
    (hF : ∀ u j A, root u j ∈ A → F u A = 0) (x : ℝ) :
    normalizedCdfQuantile (RealModel.sampleValue F (fun u => root u i)) (Fintype.card V).factorial x =
      normalizedCdfQuantile (markedFamilyValue F root i) (Fintype.card V - r + 1).factorial x :=
  normalizedCdfQuantile_eq_of_law _ _ _ _ (markedFamily_law F root i hF) x

/-- Equality of the entire normalized integrated quantile family in the original
marked-permutation model and the full-vertex permutation model. -/
theorem markedFamily_integratedLower_eq {R V : Type*} [Fintype R] [Fintype V] [DecidableEq V] {r : ℕ}
    (F : R → RealModel.Coeff (V := V)) (root : R → Fin r ↪ V) (i : Fin r)
    (hF : ∀ u j A, root u j ∈ A → F u A = 0) {s : ℝ} (hs : 0 ≤ s) (hsR : s ≤ Fintype.card R) :
    normalizedLower (RealModel.sampleValue F (fun u => root u i)) (Fintype.card V).factorial s =
      normalizedLower (markedFamilyValue F root i) (Fintype.card V - r + 1).factorial s := by
  have hV : (0 : ℝ) < (Fintype.card V).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hS : (0 : ℝ) < (Fintype.card V - r + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply normalizedLower_eq_of_law _ _ hV hS hs
  · rw [Fintype.card_prod, Fintype.card_perm, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hsR hV.le).trans_eq (mul_comm _ _)
  · rw [markedFamilySample_card, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hsR hS.le).trans_eq (mul_comm _ _)
  · intro c
    exact markedFamily_law F root i hF (fun x => max (c - x) 0)

end TightTreeCounting
