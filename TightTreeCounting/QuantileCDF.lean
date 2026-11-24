module

public import TightTreeCounting.RealSublevels

/-! Equivalence of sorted quantile integrals and inverse-CDF quantiles. -/

@[expose] public section

namespace TightTreeCounting

open Finset MeasureTheory intervalIntegral

noncomputable def cdfQuantile {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (x : ℝ) : ℝ := by
  classical
  exact sInf {y : ℝ | 0 ≤ y ∧ x ≤ #{ω : Ω | f ω ≤ y}}

theorem realQuantile_le_iff_cdf {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) {x : ℝ}
    (hx0 : 0 ≤ x) (hxK : x < Fintype.card Ω) (hxN : ∀ n : ℕ, x ≠ n) (c : ℝ) :
    realQuantile f x ≤ c ↔ x ≤ #{ω : Ω | f ω ≤ c} := by
  classical
  let J := ⌊x⌋₊
  have hJ : J < Fintype.card Ω := by
    have hh := (Nat.floor_le hx0).trans_lt hxK
    exact_mod_cast hh
  have hJx : (J : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx0) (Ne.symm (hxN J))
  let q := f ∘ realSortedEnum f
  have hcard : #{i : Fin (Fintype.card Ω) | q i ≤ c} = #{ω : Ω | f ω ≤ c} := by
    simp only [card_eq_sum_ones, sum_filter]
    exact (realSortedEnum f).sum_comp (fun ω => if f ω ≤ c then 1 else 0)
  have hindex := Tuple.lt_card_le_iff_apply_le_of_monotone (realSortedEnum_monotone f)
    (j := ⟨J, hJ⟩) (a := c)
  rw [hcard] at hindex
  have he : realQuantile f x = q ⟨J, hJ⟩ := by
    change realOrderValue f J = q ⟨J, hJ⟩
    rw [realOrderValue, dite_eq_left hJ]
    rfl
  rw [he, ← hindex]
  constructor
  · intro h
    have hh : (J : ℝ) + 1 ≤ #{ω : Ω | f ω ≤ c} := by exact_mod_cast h
    exact (Nat.lt_floor_add_one x).le.trans hh
  · intro h
    exact_mod_cast hJx.trans_le h

theorem cdfQuantile_eq_realQuantile {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) {x : ℝ} (hx0 : 0 ≤ x) (hxK : x < Fintype.card Ω)
    (hxN : ∀ n : ℕ, x ≠ n) : cdfQuantile f x = realQuantile f x := by
  classical
  have hq : 0 ≤ realQuantile f x := realOrderValue_nonneg f hf _
  have hqc := (realQuantile_le_iff_cdf f hx0 hxK hxN (realQuantile f x)).mp le_rfl
  unfold cdfQuantile
  apply le_antisymm
  · apply csInf_le (show BddBelow {y : ℝ | 0 ≤ y ∧ x ≤ #{ω : Ω | f ω ≤ y}} from
      ⟨0, fun y hy => hy.1⟩)
    exact ⟨hq, hqc⟩
  · apply le_csInf (show {y : ℝ | 0 ≤ y ∧ x ≤ #{ω : Ω | f ω ≤ y}}.Nonempty from
      ⟨realQuantile f x, hq, hqc⟩)
    intro c hc
    exact (realQuantile_le_iff_cdf f hx0 hxK hxN c).mpr hc.2

/-- The integrated lower quantile equals the inverse-CDF integral.
Endpoint conventions at the atom boundaries give the same integral. -/
theorem integratedLower_eq_cdfIntegral {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω) {s : ℝ} (hs : 0 ≤ s) (hsK : s ≤ Fintype.card Ω) :
    integratedLower f s = ∫ x in (0 : ℝ)..s, cdfQuantile f x := by
  classical
  have hnull : volume (Set.range (fun n : ℕ => (n : ℝ))) = 0 :=
    (Set.countable_range (fun n : ℕ => (n : ℝ))).measure_zero volume
  have hAE : ∀ᵐ x : ℝ, ∀ n : ℕ, x ≠ n := by
    have hh : ∀ᵐ x : ℝ, x ∉ Set.range (fun n : ℕ => (n : ℝ)) := by
      rw [ae_iff]
      simp only [not_not]
      exact hnull
    filter_upwards [hh] with x hx
    intro n he
    exact hx ⟨n, he.symm⟩
  rw [integratedLower_eq_integral f hs]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hAE] with x hxN
  intro hx
  have hxs : 0 < x ∧ x ≤ s := by simpa only [Set.uIoc_of_le hs, Set.mem_Ioc] using hx
  have hxK : x < Fintype.card Ω := lt_of_le_of_ne (hxs.2.trans hsK) (hxN _)
  exact (cdfQuantile_eq_realQuantile f hf hxs.1.le hxK hxN).symm

end TightTreeCounting
