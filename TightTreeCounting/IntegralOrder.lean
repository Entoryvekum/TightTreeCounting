module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

/-! Integral-order comparison with nonnegative decreasing weights. -/

@[expose] public section

namespace TightTreeCounting

open MeasureTheory intervalIntegral Set

lemma antitone_weight_mul_intervalIntegrable {f w : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hf : IntervalIntegrable f volume 0 s) (hw : AntitoneOn w (Icc 0 s))
    (hw0 : ∀ x ∈ Icc 0 s, 0 ≤ w x) : IntervalIntegrable (fun x => w x * f x) volume 0 s := by
  have hwI : IntervalIntegrable w volume 0 s := by
    apply AntitoneOn.intervalIntegrable
    simpa only [uIcc_of_le hs] using hw
  rw [intervalIntegrable_iff]
  apply hf.def'.bdd_mul hwI.def'.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  have hxI : x ∈ Icc 0 s := by
    have hh := uIoc_subset_uIcc hx
    simpa only [uIcc_of_le hs] using hh
  rw [Real.norm_eq_abs, abs_of_nonneg (hw0 x hxI)]
  exact hw ⟨le_rfl, hs⟩ hxI hxI.1

/-- Prefix-integral dominance implies dominance under a nonnegative antitone weight. -/
theorem integral_order_comparison {f g w : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hf : IntervalIntegrable f volume 0 s) (hg : IntervalIntegrable g volume 0 s)
    (hw : AntitoneOn w (Icc 0 s)) (hw0 : ∀ x ∈ Icc 0 s, 0 ≤ w x)
    (hprefix : ∀ y ∈ Icc 0 s, (∫ x in (0 : ℝ)..y, g x) ≤ ∫ x in (0 : ℝ)..y, f x) :
    (∫ x in (0 : ℝ)..s, g x * w x) ≤ ∫ x in (0 : ℝ)..s, f x * w x := by
  have hdiff : IntervalIntegrable (fun x => f x - g x) volume 0 s := hf.sub hg
  obtain ⟨ξ, hξ, he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    hs (hw0 s ⟨hs, le_rfl⟩) hw hdiff
  have hsub : uIcc (0 : ℝ) ξ ⊆ uIcc 0 s := by
    rw [uIcc_of_le hξ.1, uIcc_of_le hs]
    exact Icc_subset_Icc le_rfl hξ.2
  have hξ0 : 0 ≤ ∫ x in (0 : ℝ)..ξ, f x - g x := by
    rw [integral_sub (hf.mono_set hsub) (hg.mono_set hsub)]
    exact sub_nonneg.mpr (hprefix ξ hξ)
  have hh : 0 ≤ ∫ x in (0 : ℝ)..s, w x * (f x - g x) := by
    rw [he]
    exact mul_nonneg (hw0 0 ⟨le_rfl, hs⟩) hξ0
  simp_rw [mul_sub] at hh
  rw [integral_sub (antitone_weight_mul_intervalIntegrable hs hf hw hw0)
    (antitone_weight_mul_intervalIntegrable hs hg hw hw0)] at hh
  simpa only [mul_comm] using sub_nonneg.mp hh

end TightTreeCounting
