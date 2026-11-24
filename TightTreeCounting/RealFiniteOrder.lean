module

public import TightTreeCounting.StepIntegral
public import TightTreeCounting.FiniteOrder

/-! Real-valued finite quantiles, their actual integrals, and finite rearrangement. -/

@[expose] public section

namespace TightTreeCounting

open Finset

noncomputable def realSortedEnum {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    Fin (Fintype.card Ω) ≃ Ω :=
  (Tuple.sort (f ∘ (Fintype.equivFin Ω).symm)).trans (Fintype.equivFin Ω).symm

theorem realSortedEnum_monotone {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    Monotone (f ∘ realSortedEnum f) := by
  simpa only [realSortedEnum, Equiv.coe_trans, Function.comp_assoc] using
    Tuple.monotone_sort (f ∘ (Fintype.equivFin Ω).symm)

/-- The sorted sequence extends constantly after its last value. Its values beyond
its finite sample space are used only to make it globally monotone. -/
noncomputable def realOrderValue {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (j : ℕ) : ℝ :=
  if hj : j < Fintype.card Ω then f (realSortedEnum f ⟨j, hj⟩)
  else if hK : 0 < Fintype.card Ω then f (realSortedEnum f ⟨Fintype.card Ω - 1, by omega⟩) else 0

noncomputable def realLowerSum {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (J : ℕ) : ℝ :=
  realPrefix (realOrderValue f) J

noncomputable def realQuantile {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (x : ℝ) : ℝ :=
  realOrderValue f ⌊x⌋₊

/-- Integrated increasing quantile on the finite space of total mass card Ω. -/
noncomputable def integratedLower {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (s : ℝ) : ℝ :=
  stepPrimitive (realOrderValue f) s

theorem realOrderValue_monotone {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : Monotone (realOrderValue f) := by
  intro i j hij
  by_cases hj : j < Fintype.card Ω
  · have hi : i < Fintype.card Ω := lt_of_le_of_lt hij hj
    simp only [realOrderValue, dite_eq_left hi, dite_eq_left hj]
    exact realSortedEnum_monotone f hij
  · by_cases hi : i < Fintype.card Ω
    · have hK : 0 < Fintype.card Ω := by omega
      simp only [realOrderValue, dite_eq_left hi, dite_eq_right hj, dite_eq_left hK]
      apply realSortedEnum_monotone f
      change i ≤ Fintype.card Ω - 1
      omega
    · simp only [realOrderValue, dite_eq_right hi, dite_eq_right hj]
      exact le_rfl

theorem realQuantile_monotone {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : Monotone (realQuantile f) :=
  (realOrderValue_monotone f).comp Nat.floor_mono

theorem integratedLower_eq_integral {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    integratedLower f s = ∫ x in (0 : ℝ)..s, realQuantile f x :=
  (integral_step_eq_primitive _ (realOrderValue_monotone f) hs).symm

@[simp] theorem integratedLower_nat {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (n : ℕ) :
    integratedLower f n = realLowerSum f n := stepPrimitive_nat _ _

theorem convexOn_integratedLower {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    ConvexOn ℝ (Set.Ici 0) (integratedLower f) :=
  convexOn_stepPrimitive _ (realOrderValue_monotone f)

theorem realLowerSum_prefix {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) {J : ℕ}
    (hJ : J ≤ Fintype.card Ω) :
    realLowerSum f J = ∑ j : Fin J, f (realSortedEnum f (Fin.castLE hJ j)) := by
  unfold realLowerSum realPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j hj
  simp only [realOrderValue, dite_eq_left (lt_of_lt_of_le j.isLt hJ)]
  rfl

theorem sorted_injection_le_real {J K : ℕ} (x : Fin K → ℝ) (y : Fin J → ℝ)
    (hx : Monotone x) (hy : Monotone y) (e : Fin J ↪ Fin K)
    (he : ∀ j, y j = x (e j)) (j : Fin J) :
    x ⟨j.val, lt_of_lt_of_le j.isLt
      (by simpa using (Fintype.card_le_of_injective e e.injective))⟩ ≤ y j := by
  have hcard : #{i : Fin J | y i ≤ y j} ≤ #{i : Fin K | x i ≤ y j} := by
    apply card_le_card_of_injOn e
    · intro i hi
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hi ⊢
      simpa [← he i] using hi
    · exact fun _ _ _ _ h => e.injective h
  have hj := (Tuple.lt_card_le_iff_apply_le_of_monotone hy (j := j) (a := y j)).mpr (le_refl _)
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone hx).mp (lt_of_lt_of_le hj hcard)

theorem realLowerSum_le_sum {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (E : Finset Ω) :
    realLowerSum f E.card ≤ ∑ ω ∈ E, f ω := by
  classical
  let eE := realSortedEnum (fun ω : E => f ω.val)
  let e : Fin (Fintype.card E) ↪ Fin (Fintype.card Ω) :=
    ⟨fun j => (realSortedEnum f).symm (eE j).val,
      (realSortedEnum f).symm.injective.comp (Subtype.val_injective.comp eE.injective)⟩
  have he : ∀ j, f (eE j).val = (f ∘ realSortedEnum f) (e j) := by intro j; simp [e]
  have hp := sorted_injection_le_real (f ∘ realSortedEnum f)
    (fun j => f (eE j).val) (realSortedEnum_monotone f)
    (realSortedEnum_monotone (fun ω : E => f ω.val)) e he
  have hc : Fintype.card E ≤ Fintype.card Ω := by simpa using E.card_le_univ
  suffices hh : realLowerSum f (Fintype.card E) ≤ ∑ ω ∈ E, f ω by
    simpa only [Fintype.card_coe] using hh
  rw [realLowerSum_prefix f hc]
  calc
    _ ≤ ∑ j, f (eE j).val := sum_le_sum (fun j _ => hp j)
    _ = ∑ ω : E, f ω.val := eE.sum_comp (fun ω : E => f ω.val)
    _ = _ := (sum_subtype E (by simp) f).symm

theorem realLowerSum_full {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    realLowerSum f (Fintype.card Ω) = ∑ ω, f ω := by
  rw [realLowerSum_prefix f (le_refl _)]
  simpa using (realSortedEnum f).sum_comp f

theorem reverse_rearrangement_real {J : ℕ} (x y : Fin J → ℝ) :
    (∑ j, x (Tuple.sort x j) * y (Tuple.sort y (Fin.rev j))) ≤ ∑ j, x j * y j := by
  let sx := Tuple.sort x
  let sy := Tuple.sort y
  let v : Fin J → ℝ := fun j => y (sy (Fin.rev j))
  have hx : Monotone (fun j => x (sx j)) := Tuple.monotone_sort x
  have hv : Antitone v := (Tuple.monotone_sort y).comp_antitone Fin.rev_anti
  have hanti : Antivary (fun j => x (sx j)) v := by
    intro i j h
    apply hx
    by_contra hn
    have hh := hv (le_of_lt (lt_of_not_ge hn))
    exact (not_le_of_gt h) hh
  let σ : Equiv.Perm (Fin J) := sx.trans (sy.symm.trans Fin.revPerm)
  have h := hanti.sum_mul_le_sum_mul_comp_perm (σ := σ)
  have hvσ : ∀ j, v (σ j) = y (sx j) := by intro j; simp [v, σ]
  simp_rw [hvσ] at h
  exact h.trans_eq (Equiv.sum_comp sx (fun j => x j * y j))


theorem realOrderValue_nonneg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) (j : ℕ) : 0 ≤ realOrderValue f j := by
  unfold realOrderValue
  split_ifs
  · exact hf _
  · exact hf _
  · exact le_rfl

theorem realLowerSum_mono {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) : Monotone (realLowerSum f) := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun k _ _ => realOrderValue_nonneg f hf k)

end TightTreeCounting
