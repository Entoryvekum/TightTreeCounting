module

public import TightTreeCounting.FiniteOrder

/-! The finite pruning argument of L.3. This module proves the estimate from a
fibrewise ordered sample space; the permutation averaging identity L-exact is separate. -/

@[expose] public section

namespace TightTreeCounting

open Finset

section Pruning

variable {Ω B : Type*} [Fintype Ω] [Fintype B] [DecidableEq Ω] [DecidableEq B]
variable (fiber : Ω → B) (order : Ω → ℕ)

def laterSet (D : Finset Ω) (ω : Ω) : Finset Ω :=
  D.filter (fun v => fiber v = fiber ω ∧ order ω < order v)

def trim (D : Finset Ω) (q : ℕ) : Finset Ω :=
  D.filter (fun ω => q ≤ (laterSet fiber order D ω).card)

omit [Fintype Ω] [Fintype B] [DecidableEq Ω] in
theorem later_card_strict {D : Finset Ω} {x y : Ω} (hy : y ∈ D)
    (hxy : fiber x = fiber y) (hord : order x < order y) :
    (laterSet fiber order D y).card < (laterSet fiber order D x).card := by
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  have hsub : laterSet fiber order D y ⊆ laterSet fiber order D x := by
    intro v hv
    simp only [laterSet, mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.1.trans hxy.symm, lt_trans hord hv.2.2⟩
  refine ⟨hsub, ?_⟩
  intro he
  have hym : y ∈ laterSet fiber order D x := by
    exact mem_filter.mpr ⟨hy, hxy.symm, hord⟩
  rw [← he] at hym
  have hh := (mem_filter.mp hym).2.2
  exact (lt_irrefl _ hh)

omit [Fintype Ω] [Fintype B] in
theorem later_card_injective
    (horder : ∀ x y, fiber x = fiber y → order x = order y → x = y)
    {D : Finset Ω} {x y : Ω} (hx : x ∈ D) (hy : y ∈ D)
    (hf : fiber x = fiber y)
    (hc : (laterSet fiber order D x).card = (laterSet fiber order D y).card) : x = y := by
  rcases lt_trichotomy (order x) (order y) with h | h | h
  · have := later_card_strict fiber order hy hf h
    omega
  · exact horder x y hf h
  · have := later_card_strict fiber order hx hf.symm h
    omega

omit [Fintype Ω] in
theorem trim_removed_le
    (horder : ∀ x y, fiber x = fiber y → order x = order y → x = y)
    (D : Finset Ω) (q : ℕ) :
    (D \ trim fiber order D q).card ≤ q * Fintype.card B := by
  have hbound : (D \ trim fiber order D q).card ≤
      ((univ : Finset B) ×ˢ range q).card := by
    apply card_le_card_of_injOn (fun ω => (fiber ω, (laterSet fiber order D ω).card))
    · intro ω hω
      have hωD := (mem_sdiff.mp hω).1
      have hn := (mem_sdiff.mp hω).2
      have hsmall : (laterSet fiber order D ω).card < q := by
        simp only [trim, mem_filter, hωD, true_and, not_le] at hn
        exact hn
      change (fiber ω, (laterSet fiber order D ω).card) ∈ (univ : Finset B) ×ˢ range q
      simp only [mem_product, mem_univ, mem_range, true_and]
      exact hsmall
    · intro x hx y hy he
      exact later_card_injective fiber order horder (mem_sdiff.mp hx).1
        (mem_sdiff.mp hy).1 (congrArg Prod.fst he) (congrArg Prod.snd he)
  simpa only [card_product, card_univ, card_range, Nat.mul_comm] using hbound

omit [Fintype Ω] in
theorem trim_card_lower
    (horder : ∀ x y, fiber x = fiber y → order x = order y → x = y)
    (D : Finset Ω) (q : ℕ) :
    D.card - q * Fintype.card B ≤ (trim fiber order D q).card := by
  have h := trim_removed_le fiber order horder D q
  have hsub : trim fiber order D q ⊆ D := filter_subset _ _
  rw [card_sdiff_of_subset hsub] at h
  omega

omit [Fintype B] [DecidableEq Ω] in
theorem trim_sum_identity (f : Ω → ℕ) (D : Finset Ω) :
    (∑ q ∈ range (Fintype.card Ω), ∑ ω ∈ trim fiber order D (q + 1), f ω) =
      ∑ ω ∈ D, (laterSet fiber order D ω).card * f ω := by
  simp only [trim, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω hω
  have hc : (laterSet fiber order D ω).card ≤ Fintype.card Ω :=
    (laterSet fiber order D ω).card_le_univ
  have he : ∀ q : ℕ, q + 1 ≤ (laterSet fiber order D ω).card ↔
      q < (laterSet fiber order D ω).card := by intro q; omega
  simp only [he]
  rw [sum_range_ite_lt _ hc]
  simp

omit [Fintype Ω] [Fintype B] [DecidableEq Ω] in
theorem selected_pair_sum (f : Ω → ℕ) (D : Finset Ω) :
    (∑ ω ∈ D, ∑ v ∈ D.filter (fun v => fiber ω = fiber v ∧ order v < order ω), f v) =
      ∑ v ∈ D, (laterSet fiber order D v).card * f v := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  simp only [laterSet, card_eq_sum_ones, sum_filter, sum_mul, ite_mul, one_mul, zero_mul]

/-- The estimate from deleting the last `q` selected positions in each fibre. -/
theorem pruning_lowerSum (f : Ω → ℕ) (D : Finset Ω)
    (horder : ∀ x y, fiber x = fiber y → order x = order y → x = y) :
    (∑ q ∈ range (Fintype.card Ω),
      lowerSum f (D.card - (q + 1) * Fintype.card B)) ≤
      ∑ ω ∈ D, ∑ v ∈ univ.filter (fun v => fiber ω = fiber v ∧ order v < order ω), f v := by
  calc
    _ ≤ ∑ q ∈ range (Fintype.card Ω), ∑ ω ∈ trim fiber order D (q + 1), f ω := by
      apply sum_le_sum
      intro q hq
      exact le_trans (lowerSum_mono f (trim_card_lower fiber order horder D (q + 1)))
        (lowerSum_le_sum f _)
    _ = ∑ ω ∈ D, (laterSet fiber order D ω).card * f ω := trim_sum_identity fiber order f D
    _ = ∑ ω ∈ D, ∑ v ∈ D.filter (fun v => fiber ω = fiber v ∧ order v < order ω), f v :=
      (selected_pair_sum fiber order f D).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro ω hω
      apply sum_le_sum_of_subset
      exact filter_subset_filter _ (subset_univ D)

end Pruning

end TightTreeCounting
