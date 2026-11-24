module

public import TightTreeCounting.NormalizedQuantiles
public import TightTreeCounting.RealVariational

/-! A dual formula proving that normalized lower quantiles depend only on the value law. -/

@[expose] public section

namespace TightTreeCounting

open Finset

theorem integratedLower_dual_le {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hsK : s ≤ Fintype.card Ω) (c : ℝ) :
    c * s - (∑ ω, max (c - f ω) 0) ≤ integratedLower f s := by
  obtain ⟨w, hw, hws, hwf⟩ := integratedLower_exists_minimizer f hs hsK
  have hpoint (ω : Ω) : c * w ω - max (c - f ω) 0 ≤ w ω * f ω := by
    by_cases hc : c ≤ f ω
    · rw [max_eq_right (sub_nonpos.mpr hc)]
      nlinarith [mul_nonneg (hw ω).1 (sub_nonneg.mpr hc)]
    · have hc' : 0 ≤ c - f ω := sub_nonneg.mpr (le_of_lt (lt_of_not_ge hc))
      rw [max_eq_left hc']
      nlinarith [mul_nonneg (sub_nonneg.mpr (hw ω).2) hc']
  have hh := sum_le_sum (fun ω (_ : ω ∈ (univ : Finset Ω)) => hpoint ω)
  simp only [sum_sub_distrib, ← mul_sum, hws, hwf] at hh
  exact hh

theorem integratedLower_dual_eq {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hsK : s ≤ Fintype.card Ω) :
    ∃ c : ℝ, integratedLower f s = c * s - ∑ ω, max (c - f ω) 0 := by
  let J := ⌊s⌋₊
  let a := realOrderValue f
  let c := a J
  have hJ : J ≤ Fintype.card Ω := by
    have hh : (J : ℝ) ≤ Fintype.card Ω := (Nat.floor_le hs).trans hsK
    exact_mod_cast hh
  have hpoint (i : Fin (Fintype.card Ω)) : max (c - a i.val) 0 =
      -(if i.val < J then a i.val - c else 0) := by
    by_cases hi : i.val < J
    · rw [ite_eq_left hi, max_eq_left (sub_nonneg.mpr (realOrderValue_monotone f hi.le))]
      ring
    · rw [ite_eq_right hi, max_eq_right (sub_nonpos.mpr (realOrderValue_monotone f (by omega : J ≤ i.val)))]
      ring
  have hsum : (∑ ω, max (c - f ω) 0) = (J : ℝ) * c - realPrefix a J := by
    rw [← (realSortedEnum f).sum_comp (fun ω => max (c - f ω) 0)]
    have he : (∑ i : Fin (Fintype.card Ω), max (c - f (realSortedEnum f i)) 0) =
        ∑ i : Fin (Fintype.card Ω), max (c - a i.val) 0 := by
      apply sum_congr rfl
      intro i hi
      simp only [a, realOrderValue, dite_eq_left i.isLt]
    rw [he]
    simp_rw [hpoint, sum_neg_distrib, sum_fin_prefix_sub a hJ c]
    ring
  refine ⟨c, ?_⟩
  rw [hsum]
  change stepPrimitive a s = _
  rw [stepPrimitive_piece a (realOrderValue_monotone f) J s (Nat.floor_le hs) (Nat.lt_floor_add_one s).le]
  dsimp only [c]
  ring

theorem normalizedLower_dual_eq {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    {L s : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hsK : L * s ≤ Fintype.card Ω) :
    ∃ c : ℝ, normalizedLower f L s = c * s - (∑ ω, max (c - f ω) 0) / L := by
  obtain ⟨c, hc⟩ := integratedLower_dual_eq f (mul_nonneg hL.le hs) hsK
  refine ⟨c, ?_⟩
  unfold normalizedLower
  rw [hc]
  field_simp

theorem normalizedLower_dual_le {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    {L s : ℝ} (hL : 0 < L) (hs : 0 ≤ s) (hsK : L * s ≤ Fintype.card Ω) (c : ℝ) :
    c * s - (∑ ω, max (c - f ω) 0) / L ≤ normalizedLower f L s := by
  have hh := div_le_div_of_nonneg_right (integratedLower_dual_le f (mul_nonneg hL.le hs) hsK c) hL.le
  unfold normalizedLower
  convert hh using 1 <;> field_simp

/-- Equality of normalized laws implies equality of the complete integrated lower quantile,
including fractional selections and atoms with multiplicity. -/
theorem normalizedLower_eq_of_law {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → ℝ) (g : Y → ℝ) {L M s : ℝ} (hL : 0 < L) (hM : 0 < M) (hs : 0 ≤ s)
    (hsX : L * s ≤ Fintype.card X) (hsY : M * s ≤ Fintype.card Y)
    (hlaw : ∀ c : ℝ, (∑ x, max (c - f x) 0) / L = (∑ y, max (c - g y) 0) / M) :
    normalizedLower f L s = normalizedLower g M s := by
  apply le_antisymm
  · obtain ⟨c, hc⟩ := normalizedLower_dual_eq f hL hs hsX
    rw [hc, hlaw]
    exact normalizedLower_dual_le g hM hs hsY c
  · obtain ⟨c, hc⟩ := normalizedLower_dual_eq g hM hs hsY
    rw [hc, ← hlaw]
    exact normalizedLower_dual_le f hL hs hsX c

end TightTreeCounting
