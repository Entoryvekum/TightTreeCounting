module

public import TightTreeCounting.FallingFactorial
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Order.Rearrangement

/-! Finite sorting with multiplicities and comparison of weighted prefixSum sums. -/

@[expose] public section

namespace TightTreeCounting

open Finset

noncomputable def sortedEnum {Ω : Type*} [Fintype Ω] (f : Ω → ℕ) :
    Fin (Fintype.card Ω) ≃ Ω :=
  (Tuple.sort (f ∘ (Fintype.equivFin Ω).symm)).trans (Fintype.equivFin Ω).symm

theorem sortedEnum_monotone {Ω : Type*} [Fintype Ω] (f : Ω → ℕ) :
    Monotone (f ∘ sortedEnum f) :=
  by
    simpa only [sortedEnum, Equiv.coe_trans, Function.comp_assoc] using
      Tuple.monotone_sort (f ∘ (Fintype.equivFin Ω).symm)

def prefixSum (x : ℕ → ℕ) (J : ℕ) : ℕ := ∑ i ∈ range J, x i

def extend {K : ℕ} (x : Fin K → ℕ) (j : ℕ) : ℕ :=
  if hj : j < K then x ⟨j, hj⟩ else 0

noncomputable def quantile {Ω : Type*} [Fintype Ω] (f : Ω → ℕ) : ℕ → ℕ :=
  extend (f ∘ sortedEnum f)

noncomputable def lowerSum {Ω : Type*} [Fintype Ω] (f : Ω → ℕ) (J : ℕ) : ℕ :=
  prefixSum (quantile f) J

@[simp] theorem extend_val {K : ℕ} (x : Fin K → ℕ) (j : Fin K) :
    extend x j.val = x j := by simp [extend]

theorem prefix_succ (x : ℕ → ℕ) (J : ℕ) :
    prefixSum x (J + 1) = prefixSum x J + x J := sum_range_succ _ _

theorem prefix_mono (x : ℕ → ℕ) : Monotone (prefixSum x) := by
  intro i j hij
  exact sum_le_sum_of_subset (range_mono hij)

theorem prefix_extend {K J : ℕ} (x : Fin K → ℕ) (hJ : J ≤ K) :
    prefixSum (extend x) J = ∑ j : Fin J, x (Fin.castLE hJ j) := by
  unfold prefixSum
  rw [← Fin.sum_univ_eq_sum_range (extend x) J]
  apply sum_congr rfl
  intro j hj
  simp [extend, lt_of_lt_of_le j.isLt hJ]
  rfl

/-- Sorted values of a subcollection dominate the corresponding global values. -/
theorem sorted_injection_le {J K : ℕ} (x : Fin K → ℕ) (y : Fin J → ℕ)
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

/-- S1, expressed without removing repeated values from the sample space. -/
theorem lowerSum_le_sum {Ω : Type*} [Fintype Ω] (f : Ω → ℕ) (E : Finset Ω) :
    lowerSum f E.card ≤ ∑ ω ∈ E, f ω := by
  classical
  let eE := sortedEnum (fun ω : E => f ω.val)
  let e : Fin (Fintype.card E) ↪ Fin (Fintype.card Ω) :=
    ⟨fun j => (sortedEnum f).symm (eE j).val,
      (sortedEnum f).symm.injective.comp (Subtype.val_injective.comp eE.injective)⟩
  have he : ∀ j, f (eE j).val = (f ∘ sortedEnum f) (e j) := by
    intro j
    simp [e]
  have hpoint := sorted_injection_le (f ∘ sortedEnum f)
    (fun j => f (eE j).val) (sortedEnum_monotone f)
    (sortedEnum_monotone (fun ω : E => f ω.val)) e he
  have hc : Fintype.card E ≤ Fintype.card Ω := by simpa using E.card_le_univ
  suffices h : lowerSum f (Fintype.card E) ≤ ∑ ω ∈ E, f ω by
    simpa only [Fintype.card_coe] using h
  unfold lowerSum quantile
  rw [prefix_extend _ hc]
  calc
    _ ≤ ∑ j, f (eE j).val := by
      apply sum_le_sum
      intro j hj
      exact hpoint j
    _ = ∑ ω : E, f ω.val := eE.sum_comp (fun ω : E => f ω.val)
    _ = _ := (sum_subtype E (by simp) f).symm

theorem lowerSum_mono {Ω : Type*} [Fintype Ω] (f : Ω → ℕ) :
    Monotone (lowerSum f) := prefix_mono _

theorem lowerSum_full {Ω : Type*} [Fintype Ω] (f : Ω → ℕ) :
    lowerSum f (Fintype.card Ω) = ∑ ω, f ω := by
  unfold lowerSum quantile
  rw [prefix_extend _ (le_refl _)]
  simpa using (sortedEnum f).sum_comp f

/-- The finite Abel comparison W, entirely in natural numbers. -/
theorem weighted_prefix_le (x z y : ℕ → ℕ) (J : ℕ)
    (hp : ∀ l ≤ J, prefixSum z l ≤ prefixSum x l)
    (hy : ∀ i j, i ≤ j → j < J → y j ≤ y i) :
    (∑ i ∈ range J, z i * y i) ≤ ∑ i ∈ range J, x i * y i := by
  induction J generalizing y with
  | zero => simp
  | succ J ih =>
    have hp' : ∀ l ≤ J, prefixSum z l ≤ prefixSum x l := fun l hl => hp l (by omega)
    have hy' : ∀ i j, i ≤ j → j < J → y j - y J ≤ y i - y J := by
      intro i j hij hj
      exact Nat.sub_le_sub_right (hy i j hij (by omega)) _
    have hsmall := ih (fun i => y i - y J) hp' hy'
    have hdecomp (f : ℕ → ℕ) :
        (∑ i ∈ range (J + 1), f i * y i) =
        (∑ i ∈ range J, f i * (y i - y J)) + prefixSum f (J + 1) * y J := by
      rw [sum_range_succ]
      have he : ∀ i ∈ range J,
          f i * y i = f i * (y i - y J) + f i * y J := by
        intro i hi
        rw [← Nat.mul_add,
          Nat.sub_add_cancel (hy i J (le_of_lt (mem_range.mp hi)) (Nat.lt_succ_self J))]
      rw [sum_congr rfl he, sum_add_distrib, ← sum_mul, prefix_succ]
      unfold prefixSum
      ring
    rw [hdecomp z, hdecomp x]
    exact Nat.add_le_add hsmall (Nat.mul_le_mul_right _ (hp _ (le_refl _)))

/-- Reverse rearrangement R for finite tuples, with both sorts retaining their indices. -/
theorem reverse_rearrangement {J : ℕ} (x y : Fin J → ℕ) :
    (∑ j, x (Tuple.sort x j) * y (Tuple.sort y (Fin.rev j))) ≤ ∑ j, x j * y j := by
  let sx := Tuple.sort x
  let sy := Tuple.sort y
  let v : Fin J → ℕ := fun j => y (sy (Fin.rev j))
  have hx : Monotone (fun j => x (sx j)) := Tuple.monotone_sort x
  have hv : Antitone v := (Tuple.monotone_sort y).comp_antitone Fin.rev_anti
  have hanti : Antivary (fun j => x (sx j)) v := by
    intro i j h
    apply hx
    show j ≤ i
    by_contra hn
    have hcontra := hv (le_of_lt (lt_of_not_ge hn))
    omega
  let σ : Equiv.Perm (Fin J) := sx.trans (sy.symm.trans Fin.revPerm)
  have h := hanti.sum_mul_le_sum_mul_comp_perm (σ := σ)
  have hvσ : ∀ j, v (σ j) = y (sx j) := by
    intro j
    simp [v, σ]
  simp_rw [hvσ] at h
  exact h.trans_eq (Equiv.sum_comp sx (fun j => x j * y j))

theorem prefix_between (x : ℕ → ℕ) {l J : ℕ} (hl : l ≤ J) :
    prefixSum x J = prefixSum x l + ∑ i ∈ range (J - l), x (l + i) := by
  unfold prefixSum
  conv_lhs => rw [← Nat.add_sub_of_le hl]
  rw [sum_range_add]

/-- A convex prefix bound lies below a constant-slope segment if it does so at both ends.
This proves the extension step S3 without division or rational numbers. -/
theorem plateau_extension (x w : ℕ → ℕ) (hw : Monotone w) {l J r c : ℕ}
    (hlJ : l ≤ J) (hJr : J ≤ r)
    (hflat : ∀ i, l ≤ i → i < r → x i = c)
    (hl : prefixSum w l ≤ prefixSum x l) (hr : prefixSum w r ≤ prefixSum x r) :
    prefixSum w J ≤ prefixSum x J := by
  by_cases hcw : w J ≤ c
  · have hx : (∑ i ∈ range (J - l), x (l + i)) = (J - l) * c := by
      have he : ∀ i ∈ range (J - l), x (l + i) = c := by
        intro i hi
        apply hflat
        · omega
        · have := mem_range.mp hi
          omega
      rw [sum_congr rfl he]
      simp
    have hw' : (∑ i ∈ range (J - l), w (l + i)) ≤ (J - l) * c := by
      calc
        _ ≤ ∑ i ∈ range (J - l), c := by
          apply sum_le_sum
          intro i hi
          apply le_trans (hw (show l + i ≤ J by have := mem_range.mp hi; omega)) hcw
        _ = _ := by simp
    rw [prefix_between w hlJ, prefix_between x hlJ, hx]
    exact Nat.add_le_add hl hw'
  · have hx : (∑ i ∈ range (r - J), x (J + i)) = (r - J) * c := by
      have he : ∀ i ∈ range (r - J), x (J + i) = c := by
        intro i hi
        apply hflat
        · omega
        · have := mem_range.mp hi
          omega
      rw [sum_congr rfl he]
      simp
    have hw' : (r - J) * c ≤ ∑ i ∈ range (r - J), w (J + i) := by
      calc
        _ = ∑ i ∈ range (r - J), c := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro i hi
          exact le_trans (by omega : c ≤ w J) (hw (by omega : J ≤ J + i))
    rw [prefix_between w hJr, prefix_between x hJr, hx] at hr
    omega

/-- S3: it is enough to check the sizes of complete lower level sets. -/
theorem prefix_lower_of_sublevels {K : ℕ} (q : Fin K → ℕ) (hq : Monotone q)
    (w : ℕ → ℕ) (hw : Monotone w)
    (hfull : prefixSum w K ≤ prefixSum (extend q) K)
    (hlevel : ∀ c : ℕ, prefixSum w #{i : Fin K | q i ≤ c} ≤
      prefixSum (extend q) #{i : Fin K | q i ≤ c}) :
    ∀ J ≤ K, prefixSum w J ≤ prefixSum (extend q) J := by
  intro J hJK
  by_cases hJK' : J = K
  · simpa [hJK'] using hfull
  have hlt : J < K := by omega
  let c := q ⟨J, hlt⟩
  let l := #{i : Fin K | q i < c}
  let r := #{i : Fin K | q i ≤ c}
  have hl : l ≤ J := by
    have hiff := Tuple.lt_card_lt_iff_apply_lt_of_monotone hq (j := ⟨J, hlt⟩) (a := c)
    change (J < l ↔ c < c) at hiff
    omega
  have hr : J < r :=
    (Tuple.lt_card_le_iff_apply_le_of_monotone hq (j := ⟨J, hlt⟩) (a := c)).mpr (le_refl _)
  have hrK : r ≤ K := by
    simpa [r] using card_le_card (filter_subset (fun i => q i ≤ c) univ)
  have hleft : prefixSum w l ≤ prefixSum (extend q) l := by
    by_cases hc : c = 0
    · have hl0 : l = 0 := by simp [l, hc]
      simp [hl0, prefixSum]
    · have he : l = #{i : Fin K | q i ≤ c - 1} := by
        dsimp [l]
        congr 1
        ext i
        simp only [mem_filter, mem_univ, true_and]
        omega
      rw [he]
      exact hlevel _
  apply plateau_extension (extend q) w hw (c := c) hl hr.le _ hleft (hlevel c)
  intro i hli hir
  have hiK : i < K := lt_of_lt_of_le hir hrK
  have hupper := (Tuple.lt_card_le_iff_apply_le_of_monotone hq
    (j := ⟨i, hiK⟩) (a := c)).mp hir
  have hlower := Tuple.lt_card_lt_iff_apply_lt_of_monotone hq (j := ⟨i, hiK⟩) (a := c)
  rw [show extend q i = q ⟨i, hiK⟩ by simp [extend, hiK]]
  change (i < l ↔ q ⟨i, hiK⟩ < c) at hlower
  omega

theorem prefix_at_sublevel {K : ℕ} (q : Fin K → ℕ) (hq : Monotone q) (c : ℕ) :
    prefixSum (extend q) #{i : Fin K | q i ≤ c} =
      ∑ i : Fin K, if q i ≤ c then q i else 0 := by
  let m := #{i : Fin K | q i ≤ c}
  have hm : m ≤ K := by simpa [m] using card_le_card (filter_subset (fun i => q i ≤ c) univ)
  change prefixSum (extend q) m = _
  unfold prefixSum
  rw [← sum_range_ite_lt (extend q) hm, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i hi
  rw [extend_val]
  have he := Tuple.lt_card_le_iff_apply_le_of_monotone hq (j := i) (a := c)
  change (i.val < m ↔ q i ≤ c) at he
  simp only [he]

theorem sorted_sublevel_card {Ω : Type*} [Fintype Ω] (f : Ω → ℕ) (c : ℕ) :
    #{i : Fin (Fintype.card Ω) | f (sortedEnum f i) ≤ c} = #{ω : Ω | f ω ≤ c} := by
  classical
  simp only [card_eq_sum_ones, sum_filter]
  exact (sortedEnum f).sum_comp (fun ω => if f ω ≤ c then 1 else 0)

theorem lowerSum_sublevel {Ω : Type*} [Fintype Ω] (f : Ω → ℕ) (c : ℕ) :
    lowerSum f #{ω : Ω | f ω ≤ c} = ∑ ω ∈ univ.filter (fun ω => f ω ≤ c), f ω := by
  classical
  unfold lowerSum quantile
  rw [← sorted_sublevel_card f c]
  change prefixSum (extend (f ∘ sortedEnum f))
    #{i : Fin (Fintype.card Ω) | (f ∘ sortedEnum f) i ≤ c} = _
  rw [prefix_at_sublevel _ (sortedEnum_monotone f) c]
  rw [sum_filter]
  exact (sortedEnum f).sum_comp (fun ω => if f ω ≤ c then f ω else 0)

/-- Complete lower level sets suffice for a prefix bound with nondecreasing increments. -/
theorem lowerSum_lower_of_sublevels {Ω : Type*} [Fintype Ω] (f : Ω → ℕ)
    (w : ℕ → ℕ) (hw : Monotone w)
    (h : ∀ c : ℕ, prefixSum w #{ω : Ω | f ω ≤ c} ≤
      ∑ ω ∈ univ.filter (fun ω => f ω ≤ c), f ω) :
    ∀ J ≤ Fintype.card Ω, prefixSum w J ≤ lowerSum f J := by
  classical
  have hlevel : ∀ c : ℕ, prefixSum w #{ω : Ω | f ω ≤ c} ≤ lowerSum f #{ω : Ω | f ω ≤ c} := by
    intro c
    rw [lowerSum_sublevel]
    exact h c
  have hfull : prefixSum w (Fintype.card Ω) ≤ lowerSum f (Fintype.card Ω) := by
    have htop : univ.filter (fun ω : Ω => f ω ≤ univ.sup f) = univ := by
      ext ω
      simp only [mem_filter, mem_univ, true_and]
      exact iff_true_intro (le_sup (mem_univ ω))
    have hh := hlevel (univ.sup f)
    simpa only [htop, card_univ] using hh
  apply prefix_lower_of_sublevels (f ∘ sortedEnum f) (sortedEnum_monotone f) w hw hfull
  intro c
  simpa only [Function.comp_apply, sorted_sublevel_card, lowerSum, quantile] using hlevel c

def Invariant {Ω : Type*} [Fintype Ω] (D k : ℕ) (f : Ω → ℕ) : Prop :=
  ∀ J ≤ Fintype.card Ω, bound D k J ≤ lowerSum f J

theorem invariant_mono {Ω : Type*} [Fintype Ω] (f g : Ω → ℕ) (D k : ℕ)
    (hf : Invariant D k f) (hfg : ∀ ω, f ω ≤ g ω) : Invariant D k g := by
  classical
  change ∀ J ≤ Fintype.card Ω, prefixSum (weight D k) J ≤ lowerSum g J
  apply lowerSum_lower_of_sublevels g (weight D k) (weight_mono D k)
  intro c
  let E := univ.filter (fun ω => g ω ≤ c)
  change bound D k E.card ≤ ∑ ω ∈ E, g ω
  exact le_trans (hf E.card E.card_le_univ)
    (le_trans (lowerSum_le_sum f E) (sum_le_sum (fun ω _ => hfg ω)))

theorem invariant_one {Ω : Type*} [Fintype Ω] (D : ℕ) : Invariant D 0 (fun _ : Ω => 1) := by
  intro J hJ
  rw [bound_degree_zero]
  unfold lowerSum quantile
  rw [prefix_extend _ hJ]
  simp only [Function.comp_apply, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_one]
  exact le_refl J

end TightTreeCounting
