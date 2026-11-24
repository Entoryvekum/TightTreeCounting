module

public import TightTreeCounting.RealFiniteOrder
public import TightTreeCounting.TransferPruning

@[expose] public section

namespace TightTreeCounting.RealModel

open Finset

section Pruning

variable {Ω B : Type*} [Fintype Ω] [Fintype B] [DecidableEq Ω] [DecidableEq B]
variable (fiber : Ω → B) (order : Ω → ℕ)

theorem sum_range_ite_lt_real (f : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    (∑ i ∈ range n, if i < m then f i else 0) = ∑ i ∈ range m, f i := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  omega

omit [Fintype B] [DecidableEq Ω] in
theorem trim_sum_identity (f : Ω → ℝ) (D : Finset Ω) :
    (∑ q ∈ range (Fintype.card Ω), ∑ ω ∈ trim fiber order D (q + 1), f ω) =
      ∑ ω ∈ D, ((laterSet fiber order D ω).card : ℝ) * f ω := by
  simp only [trim, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω hω
  have hc : (laterSet fiber order D ω).card ≤ Fintype.card Ω :=
    (laterSet fiber order D ω).card_le_univ
  have he : ∀ q : ℕ, q + 1 ≤ (laterSet fiber order D ω).card ↔
      q < (laterSet fiber order D ω).card := by intro q; omega
  simp only [he]
  rw [sum_range_ite_lt_real _ hc]
  simp

omit [Fintype Ω] [Fintype B] [DecidableEq Ω] in
theorem selected_pair_sum (f : Ω → ℝ) (D : Finset Ω) :
    (∑ ω ∈ D, ∑ v ∈ D.filter (fun v => fiber ω = fiber v ∧ order v < order ω), f v) =
      ∑ v ∈ D, ((laterSet fiber order D v).card : ℝ) * f v := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  simp only [laterSet, card_eq_sum_ones, sum_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul, ite_mul, one_mul, zero_mul]

/-- The estimate from deleting the last `q` selected positions in each fibre. -/
theorem pruning_lowerSum (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω) (D : Finset Ω)
    (horder : ∀ x y, fiber x = fiber y → order x = order y → x = y) :
    (∑ q ∈ range (Fintype.card Ω),
      realLowerSum f (D.card - (q + 1) * Fintype.card B)) ≤
      ∑ ω ∈ D, ∑ v ∈ univ.filter (fun v => fiber ω = fiber v ∧ order v < order ω), f v := by
  calc
    _ ≤ ∑ q ∈ range (Fintype.card Ω), ∑ ω ∈ trim fiber order D (q + 1), f ω := by
      apply sum_le_sum
      intro q hq
      exact le_trans (realLowerSum_mono f hf (trim_card_lower fiber order horder D (q + 1)))
        (realLowerSum_le_sum f _)
    _ = ∑ ω ∈ D, ((laterSet fiber order D ω).card : ℝ) * f ω := trim_sum_identity fiber order f D
    _ = ∑ ω ∈ D, ∑ v ∈ D.filter (fun v => fiber ω = fiber v ∧ order v < order ω), f v :=
      (selected_pair_sum fiber order f D).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro ω hω
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ D))
        (fun v _ _ => hf v)

end Pruning

end TightTreeCounting.RealModel
