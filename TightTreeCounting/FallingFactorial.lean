module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

/-! Natural-number arithmetic for the finite tight-tree counting argument. -/

@[expose] public section

namespace TightTreeCounting

def fall (m k : ℕ) : ℕ := k.factorial * m.choose k

def weight (D k j : ℕ) : ℕ := fall (j / D) k

def bound (D k J : ℕ) : ℕ := ∑ j ∈ Finset.range J, weight D k j

@[simp] theorem fall_zero (m : ℕ) : fall m 0 = 1 := by simp [fall]

theorem fall_eq_descFactorial (m k : ℕ) : fall m k = m.descFactorial k :=
  (Nat.descFactorial_eq_factorial_mul_choose m k).symm

theorem fall_mono (k : ℕ) : Monotone (fun m => fall m k) := by
  intro m n h
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose k h)

theorem fall_succ (m k : ℕ) :
    fall (m + 1) (k + 1) = fall m (k + 1) + (k + 1) * fall m k := by
  simp only [fall, Nat.choose_succ_succ', Nat.factorial_succ]
  ring

theorem hockey_stick (m k : ℕ) :
    ∑ u ∈ Finset.range m, u.choose k = m.choose (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ']
    omega

theorem sum_fall (m k : ℕ) :
    ∑ u ∈ Finset.range m, fall u k = k.factorial * m.choose (k + 1) := by
  simp_rw [fall]
  rw [← Finset.mul_sum, hockey_stick]

theorem mul_sum_fall (m k : ℕ) :
    (k + 1) * ∑ u ∈ Finset.range m, fall u k = fall m (k + 1) := by
  rw [sum_fall, fall, Nat.factorial_succ]
  ring

@[simp] theorem weight_zero (D j : ℕ) : weight D 0 j = 1 := by simp [weight]

theorem weight_mono (D k : ℕ) : Monotone (weight D k) := by
  intro i j h
  exact fall_mono k (Nat.div_le_div_right h)

@[simp] theorem bound_zero (D k : ℕ) : bound D k 0 = 0 := by simp [bound]

@[simp] theorem bound_degree_zero (D J : ℕ) : bound D 0 J = J := by simp [bound]

theorem bound_succ (D k J : ℕ) :
    bound D k (J + 1) = bound D k J + weight D k J :=
  Finset.sum_range_succ _ _

theorem bound_mono (D k : ℕ) : Monotone (bound D k) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hij)

theorem bound_partial_block (D k m h : ℕ) (hD : 0 < D) (hh : h ≤ D) :
    bound D k (D * m + h) = bound D k (D * m) + h * fall m k := by
  unfold bound
  rw [Finset.sum_range_add]
  congr 1
  have hweight : ∀ j ∈ Finset.range h, weight D k (D * m + j) = fall m k := by
    intro j hj
    unfold weight
    rw [Nat.mul_add_div hD, Nat.div_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hh),
      Nat.add_zero]
  simp_rw [Finset.sum_congr rfl hweight]
  simp

theorem bound_full_blocks (D k m : ℕ) (hD : 0 < D) :
    bound D k (D * m) = D * (∑ u ∈ Finset.range m, fall u k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, bound_partial_block D k m D hD (le_refl D), ih,
      Finset.sum_range_succ, Nat.mul_add]

theorem bound_block (D k m h : ℕ) (hD : 0 < D) (hh : h < D) :
    bound D k (D * m + h) =
      D * (∑ u ∈ Finset.range m, fall u k) + h * fall m k := by
  rw [bound_partial_block D k m h hD hh.le, bound_full_blocks D k m hD]

theorem bound_div_mod (D k J : ℕ) (hD : 0 < D) :
    bound D k J = D * k.factorial * (J / D).choose (k + 1) +
      (J % D) * fall (J / D) k := by
  have h := bound_block D k (J / D) (J % D) hD (Nat.mod_lt J hD)
  rw [Nat.div_add_mod, sum_fall] at h
  simpa [Nat.mul_assoc] using h

theorem vandermonde_cut (z a b : ℕ) :
    ∑ u ∈ Finset.range z, u.choose a * (z - 1 - u).choose b =
      z.choose (a + b + 1) := by
  induction b generalizing z with
  | zero => simpa using hockey_stick z a
  | succ b ih =>
    induction z with
    | zero => simp
    | succ z iz =>
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_succ, Nat.mul_zero,
        Nat.add_zero]
      have hpas : ∀ u ∈ Finset.range z,
          u.choose a * (z - u).choose (b + 1) =
          u.choose a * (z - 1 - u).choose (b + 1) +
            u.choose a * (z - 1 - u).choose b := by
        intro u hu
        have he : z - u = z - 1 - u + 1 := by
          have := Finset.mem_range.mp hu
          omega
        rw [he, Nat.choose_succ_succ', Nat.mul_add, Nat.add_comm]
      rw [Finset.sum_congr rfl hpas, Finset.sum_add_distrib, iz, ih]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (Nat.choose_succ_succ' z (a + b + 1)).symm

theorem fall_vandermonde (z a b : ℕ) :
    (a + b).choose a *
      (∑ u ∈ Finset.range z, fall u a * fall (z - 1 - u) b) =
      (a + b).factorial * z.choose (a + b + 1) := by
  have hc : (a + b).choose a * a.factorial * b.factorial = (a + b).factorial := by
    simpa [Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
      Nat.add_choose_mul_factorial_mul_factorial b a
  simp only [fall]
  calc
    _ = ((a + b).choose a * a.factorial * b.factorial) *
        (∑ u ∈ Finset.range z, u.choose a * (z - 1 - u).choose b) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      ring
    _ = _ := by rw [hc, vandermonde_cut]

theorem sum_range_ite_lt (f : ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n) :
    (∑ i ∈ Finset.range n, if i < m then f i else 0) = ∑ i ∈ Finset.range m, f i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- A1, with a harmless larger summation limit. -/
theorem bound_raise (D k J : ℕ) (hD : 0 < D) :
    bound D (k + 1) J =
      (k + 1) * ∑ q ∈ Finset.range J, bound D k (J - (q + 1) * D) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hz : J + 1 - (J + 1) * D = 0 := by
      have := Nat.mul_le_mul_left (J + 1) hD
      omega
    have hstep : ∀ q ∈ Finset.range J,
        bound D k (J + 1 - (q + 1) * D) =
        bound D k (J - (q + 1) * D) +
          if q < J / D then fall (J / D - 1 - q) k else 0 := by
      intro q hq
      by_cases hqm : q < J / D
      · have hmul : (q + 1) * D ≤ J :=
          (Nat.le_div_iff_mul_le hD).mp (by omega)
        rw [ite_eq_left hqm, show J + 1 - (q + 1) * D = (J - (q + 1) * D) + 1 by omega,
          bound_succ]
        congr 1
        unfold weight
        rw [Nat.mul_comm (q + 1) D, Nat.sub_mul_div]
        congr 1
        omega
      · have hmul : J < (q + 1) * D := by
          by_contra hn
          have := (Nat.le_div_iff_mul_le hD).mpr (by omega : (q + 1) * D ≤ J)
          omega
        simp [ite_eq_right hqm, show J + 1 - (q + 1) * D = 0 by omega,
          show J - (q + 1) * D = 0 by omega]
    have hsum : (k + 1) *
        (∑ q ∈ Finset.range J, if q < J / D then fall (J / D - 1 - q) k else 0) =
        weight D (k + 1) J := by
      rw [sum_range_ite_lt _ (Nat.div_le_self J D),
        Finset.sum_range_reflect (fun q => fall q k) (J / D), mul_sum_fall]
      rfl
    rw [bound_succ, ih, Finset.sum_range_succ, hz, bound_zero, Nat.add_zero,
      Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    simp only [Nat.mul_add, Nat.add_zero]
    rw [hsum]

theorem bound_raise_extended (D k J N : ℕ) (hD : 0 < D) (hJN : J ≤ N) :
    bound D (k + 1) J =
      (k + 1) * ∑ q ∈ Finset.range N, bound D k (J - (q + 1) * D) := by
  rw [bound_raise D k J hD]
  congr 1
  apply Finset.sum_subset (Finset.range_mono hJN)
  intro q hq hqJ
  have hq' : J ≤ q := by simpa only [Finset.mem_range, not_lt] using hqJ
  have hmul : q + 1 ≤ (q + 1) * D := by simpa using Nat.mul_le_mul_left (q + 1) hD
  rw [show J - (q + 1) * D = 0 by omega, bound_zero]

/-- The block summation identity for falling-factorial interpolation. -/
theorem final_block_identity (C L m h t : ℕ) (hC : 0 < C) (hL : 0 < L)
    (hh : h < C) (ht : 0 < t) :
    t * bound (C * L) (t - 1) ((C * m + h) * L) =
      L * ((C - h) * fall m t + h * fall (m + 1) t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have hprod : L * h < C * L := by nlinarith
  have hindex : (C * m + h) * L = (C * L) * m + L * h := by ring
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
  rw [hindex, bound_block _ _ _ _ (Nat.mul_pos hC hL) hprod]
  have hs := mul_sum_fall m k
  rw [fall_succ]
  have hc : C - h + h = C := Nat.sub_add_cancel hh.le
  calc
    _ = L * (C * ((k + 1) * ∑ u ∈ Finset.range m, fall u k) +
        h * ((k + 1) * fall m k)) := by ring
    _ = L * (C * fall m (k + 1) + h * ((k + 1) * fall m k)) := by rw [hs]
    _ = L * ((C - h + h) * fall m (k + 1) + h * ((k + 1) * fall m k)) := by rw [hc]
    _ = _ := by ring

end TightTreeCounting
