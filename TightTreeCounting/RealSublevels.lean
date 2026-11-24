module

public import TightTreeCounting.RealVariational

/-! Extending complete real-valued sublevel estimates to every real mass. -/

@[expose] public section

namespace TightTreeCounting

open Finset

theorem realPrefix_between (a : ℕ → ℝ) {l J : ℕ} (hl : l ≤ J) :
    realPrefix a J = realPrefix a l + ∑ i ∈ range (J - l), a (l + i) := by
  unfold realPrefix
  conv_lhs => rw [← Nat.add_sub_of_le hl]
  rw [sum_range_add]

theorem realLowerSum_sublevel {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (c : ℝ) :
    realLowerSum f #{ω : Ω | f ω ≤ c} = ∑ ω ∈ univ.filter (fun ω => f ω ≤ c), f ω := by
  classical
  let q := f ∘ realSortedEnum f
  let m := #{i : Fin (Fintype.card Ω) | q i ≤ c}
  have hm : m ≤ Fintype.card Ω := by simpa [m] using (univ.filter (fun i => q i ≤ c)).card_le_univ
  have he : m = #{ω : Ω | f ω ≤ c} := by
    simp only [m, card_eq_sum_ones, sum_filter]
    exact (realSortedEnum f).sum_comp (fun ω => if f ω ≤ c then 1 else 0)
  rw [← he]
  have hp := sum_fin_prefix_sub (realOrderValue f) hm 0
  simp only [sub_zero, mul_zero] at hp
  change realPrefix (realOrderValue f) m = _
  rw [← hp]
  have hi (i : Fin (Fintype.card Ω)) : i.val < m ↔ q i ≤ c :=
    Tuple.lt_card_le_iff_apply_le_of_monotone (realSortedEnum_monotone f)
  simp_rw [hi]
  rw [sum_filter]
  have hs : (∑ i : Fin (Fintype.card Ω), if q i ≤ c then realOrderValue f i.val else 0) =
      ∑ i : Fin (Fintype.card Ω), if q i ≤ c then q i else 0 := by
    apply sum_congr rfl
    intro i hi
    simp only [realOrderValue, dite_eq_left i.isLt]
    rfl
  rw [hs]
  exact (realSortedEnum f).sum_comp (fun ω => if f ω ≤ c then f ω else 0)

theorem integratedLower_on_plateau {Ω : Type*} [Fintype Ω] (f : Ω → ℝ)
    {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ Fintype.card Ω) (c : ℝ)
    (hflat : ∀ i, l ≤ i → i < r → realOrderValue f i = c)
    {s : ℝ} (hl : (l : ℝ) ≤ s) (hs : s ≤ r) :
    integratedLower f s = realLowerSum f l + (s - l) * c := by
  have hp (j : ℕ) (hlj : l ≤ j) (hjr : j ≤ r) :
      realLowerSum f j = realLowerSum f l + ((j : ℝ) - l) * c := by
    unfold realLowerSum
    rw [realPrefix_between _ hlj]
    have he : ∀ i ∈ range (j - l), realOrderValue f (l + i) = c := by
      intro i hi
      apply hflat <;> have hh := mem_range.mp hi <;> omega
    rw [sum_congr rfl he]
    simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hlj]
  have hs0 : 0 ≤ s := (Nat.cast_nonneg l).trans hl
  by_cases hsr : s = r
  · rw [hsr, integratedLower_nat, hp r hlr le_rfl]
  · let J := ⌊s⌋₊
    have hJlo : l ≤ J := (Nat.le_floor_iff hs0).mpr hl
    have hJhi : J < r := by
      have hh : (J : ℝ) < r := (Nat.floor_le hs0).trans_lt (lt_of_le_of_ne hs hsr)
      exact_mod_cast hh
    rw [show integratedLower f s = stepPrimitive (realOrderValue f) s from rfl,
      stepPrimitive_piece _ (realOrderValue_monotone f) J s (Nat.floor_le hs0)
        (Nat.lt_floor_add_one s).le]
    change realLowerSum f J + (s - J) * realOrderValue f J = _
    rw [hp J hJlo hJhi.le, hflat J hJlo hJhi]
    ring

/-- Checking complete sublevels is sufficient for any convex comparison function,
including at nonintegral selected mass. -/
theorem integratedLower_lower_of_sublevels {Ω : Type*} [Fintype Ω]
    (f : Ω → ℝ) (g : ℝ → ℝ) (hg : ConvexOn ℝ (Set.Icc (0 : ℝ) (Fintype.card Ω : ℝ)) g)
    (hzero : g 0 ≤ 0) (hfull : g (Fintype.card Ω) ≤ realLowerSum f (Fintype.card Ω))
    (hlevel : ∀ c : ℝ, g #{ω : Ω | f ω ≤ c} ≤ ∑ ω ∈ univ.filter (fun ω => f ω ≤ c), f ω)
    {s : ℝ} (hs0 : 0 ≤ s) (hsK : s ≤ Fintype.card Ω) : g s ≤ integratedLower f s := by
  classical
  by_cases hs : s = Fintype.card Ω
  · rw [hs, integratedLower_nat]
    exact hfull
  have hslt : s < Fintype.card Ω := lt_of_le_of_ne hsK hs
  let J := ⌊s⌋₊
  have hJK : J < Fintype.card Ω := by
    have hh := (Nat.floor_le hs0).trans_lt hslt
    exact_mod_cast hh
  let q := f ∘ realSortedEnum f
  let c := q ⟨J, hJK⟩
  let l := #{i : Fin (Fintype.card Ω) | q i < c}
  let r := #{i : Fin (Fintype.card Ω) | q i ≤ c}
  have hq : Monotone q := realSortedEnum_monotone f
  have hlJ : l ≤ J := by
    have hh := Tuple.lt_card_lt_iff_apply_lt_of_monotone hq (j := ⟨J, hJK⟩) (a := c)
    change (J < l ↔ c < c) at hh
    have hn : ¬J < l := fun h => (lt_irrefl c) (hh.mp h)
    omega
  have hJr : J < r := (Tuple.lt_card_le_iff_apply_le_of_monotone hq).mpr (le_refl c)
  have hrK : r ≤ Fintype.card Ω := by simpa [r] using (univ.filter (fun i => q i ≤ c)).card_le_univ
  have hflat : ∀ i, l ≤ i → i < r → realOrderValue f i = c := by
    intro i hli hir
    have hiK : i < Fintype.card Ω := hir.trans_le hrK
    have hupper := (Tuple.lt_card_le_iff_apply_le_of_monotone hq (j := ⟨i, hiK⟩) (a := c)).mp hir
    have hh := Tuple.lt_card_lt_iff_apply_lt_of_monotone hq (j := ⟨i, hiK⟩) (a := c)
    have hlow : c ≤ q ⟨i, hiK⟩ := by
      by_contra hn
      have hbad : i < l := hh.mpr (lt_of_not_ge hn)
      omega
    change (if hi : i < Fintype.card Ω then f (realSortedEnum f ⟨i, hi⟩) else _) = c
    rw [dite_eq_left hiK]
    exact le_antisymm hupper hlow
  have hcard (a : ℝ) : #{i : Fin (Fintype.card Ω) | q i ≤ a} = #{ω : Ω | f ω ≤ a} := by
    simp only [card_eq_sum_ones, sum_filter]
    exact (realSortedEnum f).sum_comp (fun ω => if f ω ≤ a then 1 else 0)
  have hleft : g l ≤ realLowerSum f l := by
    by_cases hl : l = 0
    · simpa only [hl, Nat.cast_zero, realLowerSum, realPrefix, range_zero, sum_empty] using hzero
    · have hlpos : 0 < l := Nat.pos_of_ne_zero hl
      let i : Fin (Fintype.card Ω) := ⟨l - 1, by omega⟩
      have hic : q i < c := (Tuple.lt_card_lt_iff_apply_lt_of_monotone hq).mp (show i.val < l by dsimp [i]; omega)
      have he : #{j : Fin (Fintype.card Ω) | q j ≤ q i} = l := by
        have hset : univ.filter (fun j => q j ≤ q i) = univ.filter (fun j => q j < c) := by
          ext j
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · intro hj; exact hj.trans_lt hic
          · intro hj
            have hjl : j.val < l := (Tuple.lt_card_lt_iff_apply_lt_of_monotone hq).mpr hj
            apply hq
            change j.val ≤ l - 1
            omega
        exact congrArg Finset.card hset
      have hli : #{ω : Ω | f ω ≤ q i} = l := (hcard (q i)).symm.trans he
      have hh := hlevel (q i)
      rw [← realLowerSum_sublevel, hli] at hh
      exact hh
  have hright : g r ≤ realLowerSum f r := by
    have hh := hlevel c
    rw [← realLowerSum_sublevel, ← hcard c] at hh
    exact hh
  have hls : (l : ℝ) ≤ s := (by exact_mod_cast hlJ : (l : ℝ) ≤ J).trans (Nat.floor_le hs0)
  have hsr : s ≤ (r : ℝ) := by
    have hh : (J : ℝ) + 1 ≤ r := by exact_mod_cast hJr
    exact (Nat.lt_floor_add_one s).le.trans hh
  have hlr : l < r := by omega
  have hden : 0 < (r : ℝ) - l := sub_pos.mpr (by exact_mod_cast hlr)
  let θ := (s - l) / ((r : ℝ) - l)
  have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hls) hden.le
  have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by linarith)
  have harg : (1 - θ) * (l : ℝ) + θ * r = s := by dsimp [θ]; field_simp [ne_of_gt hden]; ring
  have hh := hg.2 (show (l : ℝ) ∈ Set.Icc (0 : ℝ) (Fintype.card Ω : ℝ) from
      ⟨Nat.cast_nonneg _, by exact_mod_cast hlr.le.trans hrK⟩)
    (show (r : ℝ) ∈ Set.Icc (0 : ℝ) (Fintype.card Ω : ℝ) from ⟨Nat.cast_nonneg _, by exact_mod_cast hrK⟩)
    (sub_nonneg.mpr hθ1) hθ (show (1 - θ) + θ = 1 by ring)
  simp only [smul_eq_mul, harg] at hh
  have hB := integratedLower_on_plateau f hlr.le hrK c hflat hls hsr
  have hBl := integratedLower_on_plateau f hlr.le hrK c hflat
    (s := (l : ℝ)) le_rfl (by exact_mod_cast hlr.le)
  have hBr := integratedLower_on_plateau f hlr.le hrK c hflat
    (s := (r : ℝ)) (by exact_mod_cast hlr.le) le_rfl
  rw [hB]
  calc
    g s ≤ (1 - θ) * g l + θ * g r := hh
    _ ≤ (1 - θ) * realLowerSum f l + θ * realLowerSum f r :=
      add_le_add (mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hθ1))
        (mul_le_mul_of_nonneg_left hright hθ)
    _ = realLowerSum f l + (s - l) * c := by
      rw [integratedLower_nat] at hBr
      rw [hBr]
      nlinarith [congrArg (fun x : ℝ => x * c) harg]


theorem integratedLower_lower_of_all_sublevels {Ω : Type*} [Fintype Ω]
    (f : Ω → ℝ) (g : ℝ → ℝ) (hg : ConvexOn ℝ (Set.Ici 0) g)
    (hzero : g 0 ≤ 0)
    (hlevel : ∀ c : ℝ, g #{ω : Ω | f ω ≤ c} ≤ ∑ ω ∈ univ.filter (fun ω => f ω ≤ c), f ω)
    {s : ℝ} (hs0 : 0 ≤ s) (hsK : s ≤ Fintype.card Ω) : g s ≤ integratedLower f s := by
  have hfull : g (Fintype.card Ω) ≤ realLowerSum f (Fintype.card Ω) := by
    classical
    by_cases hK : 0 < Fintype.card Ω
    · let c := f (realSortedEnum f ⟨Fintype.card Ω - 1, by omega⟩)
      have hall : ∀ ω, f ω ≤ c := by
        intro ω
        have hh := realSortedEnum_monotone f
          (show (realSortedEnum f).symm ω ≤ ⟨Fintype.card Ω - 1, by omega⟩ by
            change ((realSortedEnum f).symm ω).val ≤ Fintype.card Ω - 1
            omega)
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hh
      have he : univ.filter (fun ω => f ω ≤ c) = univ := by ext ω; simp [hall]
      have hh := hlevel c
      rw [he, card_univ] at hh
      rw [realLowerSum_full]
      exact hh
    · have hK0 : Fintype.card Ω = 0 := by omega
      simpa only [hK0, Nat.cast_zero, realLowerSum, realPrefix, range_zero, sum_empty] using hzero
  exact integratedLower_lower_of_sublevels f g
    (hg.subset (by intro x hx; exact hx.1) (convex_Icc _ _)) hzero hfull hlevel hs0 hsK

end TightTreeCounting
