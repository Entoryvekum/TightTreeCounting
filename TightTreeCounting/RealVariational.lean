module

public import TightTreeCounting.RealFiniteOrder

/-! The variational lower-quantile inequality for fractional selections. -/

@[expose] public section

namespace TightTreeCounting

open Finset

theorem sum_fin_prefix_sub (a : ℕ → ℝ) {J K : ℕ} (hJK : J ≤ K) (c : ℝ) :
    (∑ i : Fin K, if i.val < J then a i.val - c else 0) = realPrefix a J - (J : ℝ) * c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < J then a i - c else 0) K]
  have hfilter : (range K).filter (fun i => i < J) = range J := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, hfilter, sum_sub_distrib]
  simp [realPrefix]

theorem stepPrimitive_le_weighted_sum (a : ℕ → ℝ) (ha : Monotone a) {K : ℕ}
    (w : Fin K → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) (hsK : s ≤ K) (hws : ∑ i, w i = s) :
    stepPrimitive a s ≤ ∑ i : Fin K, w i * a i.val := by
  let J := ⌊s⌋₊
  let c := a J
  have hJK : J ≤ K := by
    have hh := Nat.floor_le hs
    have hc : (J : ℝ) ≤ K := hh.trans hsK
    exact_mod_cast hc
  have hpoint (i : Fin K) : (if i.val < J then a i.val - c else 0) ≤ w i * (a i.val - c) := by
    by_cases hi : i.val < J
    · rw [ite_eq_left hi]
      have hai : a i.val ≤ c := ha hi.le
      nlinarith [mul_nonneg (sub_nonneg.mpr (hw1 i)) (sub_nonneg.mpr hai)]
    · rw [ite_eq_right hi]
      exact mul_nonneg (hw0 i) (sub_nonneg.mpr (ha (by omega : J ≤ i.val)))
  have hh := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin K))) => hpoint i)
  rw [sum_fin_prefix_sub a hJK c] at hh
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hws] at hh
  rw [stepPrimitive_piece a ha J s (Nat.floor_le hs) (Nat.lt_floor_add_one s).le]
  dsimp only [c] at hh
  nlinarith

/-- The integrated lower quantile bounds every fractional selection from below. -/
theorem integratedLower_le_weighted_sum {Ω : Type*} [Fintype Ω] (f w : Ω → ℝ)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∀ ω, w ω ≤ 1) {s : ℝ}
    (hs : 0 ≤ s) (hsK : s ≤ Fintype.card Ω) (hws : ∑ ω, w ω = s) :
    integratedLower f s ≤ ∑ ω, w ω * f ω := by
  let e := realSortedEnum f
  have hh := stepPrimitive_le_weighted_sum (realOrderValue f) (realOrderValue_monotone f)
    (w ∘ e) (fun i => hw0 _) (fun i => hw1 _) hs hsK (by
      simpa only [Function.comp_apply] using (e.sum_comp w).trans hws)
  change integratedLower f s ≤ _ at hh
  have he : (∑ i : Fin (Fintype.card Ω), (w ∘ e) i * realOrderValue f i.val) =
      ∑ ω, w ω * f ω := by
    simp only [realOrderValue, dite_eq_left (Fin.isLt _), Function.comp_apply]
    exact e.sum_comp (fun ω => w ω * f ω)
  rwa [he] at hh


noncomputable def fractionalPrefixWeight {K : ℕ} (s : ℝ) (i : Fin K) : ℝ :=
  if i.val < ⌊s⌋₊ then 1 else if i.val = ⌊s⌋₊ then s - ⌊s⌋₊ else 0

theorem fractionalPrefixWeight_bounds {K : ℕ} {s : ℝ} (hs : 0 ≤ s) (i : Fin K) :
    0 ≤ fractionalPrefixWeight s i ∧ fractionalPrefixWeight s i ≤ 1 := by
  unfold fractionalPrefixWeight
  split_ifs
  · norm_num
  · have hh := Nat.floor_le hs
    have hh' := Nat.lt_floor_add_one s
    constructor <;> linarith
  · norm_num

theorem sum_fractionalPrefixWeight_mul (a : ℕ → ℝ) {K : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (hsK : s ≤ K) :
    (∑ i : Fin K, fractionalPrefixWeight s i * a i.val) = stepPrimitive a s := by
  classical
  let J := ⌊s⌋₊
  have hJ : J ≤ K := by
    have hh : (J : ℝ) ≤ K := (Nat.floor_le hs).trans hsK
    exact_mod_cast hh
  have hsplit (i : Fin K) : fractionalPrefixWeight s i * a i.val =
      (if i.val < J then a i.val else 0) +
        (if i.val = J then (s - J) * a J else 0) := by
    by_cases hi : i.val < J
    · have hn : i.val ≠ J := by omega
      simp [fractionalPrefixWeight, J, hi, hn]
    · by_cases he : i.val = J
      · simp [fractionalPrefixWeight, J, hi, he]
      · simp [fractionalPrefixWeight, J, hi, he]
  simp_rw [hsplit]
  rw [sum_add_distrib]
  have hp : (∑ i : Fin K, if i.val < J then a i.val else 0) = realPrefix a J := by
    simpa using sum_fin_prefix_sub a hJ 0
  rw [hp]
  have he : (∑ i : Fin K, if i.val = J then (s - J) * a J else 0) = (s - J) * a J := by
    by_cases hJK : J < K
    · have hiff (i : Fin K) : i.val = J ↔ i = ⟨J, hJK⟩ := by simp only [Fin.ext_iff]
      simp only [hiff]
      simp
    · have hJK : J = K := by omega
      have hs' : s = J := le_antisymm (hJK ▸ hsK) (Nat.floor_le hs)
      simp [hs']
  rw [he]
  unfold stepPrimitive sequenceInterp sequencePiece
  rw [realPrefix_succ]
  dsimp only [J]
  ring

theorem sum_fractionalPrefixWeight {K : ℕ} {s : ℝ} (hs : 0 ≤ s) (hsK : s ≤ K) :
    (∑ i : Fin K, fractionalPrefixWeight s i) = s := by
  have hh := sum_fractionalPrefixWeight_mul (fun _ => (1 : ℝ)) hs hsK
  simpa [stepPrimitive, sequenceInterp, sequencePiece, realPrefix] using hh

/-- Existence of a fractional selection attaining the integrated lower quantile. -/
theorem integratedLower_exists_minimizer {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hsK : s ≤ Fintype.card Ω) :
    ∃ w : Ω → ℝ, (∀ ω, 0 ≤ w ω ∧ w ω ≤ 1) ∧ (∑ ω, w ω = s) ∧
      (∑ ω, w ω * f ω) = integratedLower f s := by
  let e := realSortedEnum f
  let w := fun ω => fractionalPrefixWeight s (e.symm ω)
  refine ⟨w, fun ω => fractionalPrefixWeight_bounds hs _, ?_, ?_⟩
  · rw [← e.sum_comp w]
    simpa only [w, Equiv.symm_apply_apply] using sum_fractionalPrefixWeight hs hsK
  · rw [← e.sum_comp (fun ω => w ω * f ω)]
    change (∑ i : Fin (Fintype.card Ω), w (e i) * f (e i)) = stepPrimitive (realOrderValue f) s
    have hh := sum_fractionalPrefixWeight_mul (realOrderValue f) hs hsK
    convert hh using 1
    apply sum_congr rfl
    intro i hi
    simp only [w, Equiv.symm_apply_apply, realOrderValue, dite_eq_left i.isLt]
    rfl

end TightTreeCounting
