module

public import TightTreeCounting.Coefficients

/-! Disjoint coefficient convolution as the cardinality of compatible pairs of objects. -/

@[expose] public section

namespace TightTreeCounting

open Finset

section CoefficientFibers

variable {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y] [DecidableEq V]

noncomputable def fiberCoeff (p : X → Prop) (s : X → Finset V) (A : Finset V) : ℕ := by
  classical
  exact #{x : X | p x ∧ s x = A}

noncomputable def compatiblePairs (p : X → Prop) (q : Y → Prop)
    (s : X → Finset V) (t : Y → Finset V) (S : Finset V) : Finset (X × Y) := by
  classical
  exact univ.filter (fun xy => p xy.1 ∧ q xy.2 ∧ Disjoint (s xy.1) (t xy.2) ∧ s xy.1 ∪ t xy.2 = S)

theorem coeffProduct_fiberCoeff (p : X → Prop) (q : Y → Prop)
    (s : X → Finset V) (t : Y → Finset V) (S : Finset V) :
    coeffProduct (fiberCoeff p s) (fiberCoeff q t) S = (compatiblePairs p q s t S).card := by
  classical
  let K := (univ.filter p) ×ˢ (univ.filter q)
  let f := fun xy : X × Y => (s xy.1, t xy.2)
  let B := univ.filter (fun ab : Finset V × Finset V => Disjoint ab.1 ab.2 ∧ ab.1 ∪ ab.2 = S)
  have hcard : ∀ A B : Finset V, (K.filter (fun xy => f xy = (A, B))).card =
      fiberCoeff p s A * fiberCoeff q t B := by
    intro A B
    unfold fiberCoeff
    rw [← card_product]
    congr 1
    ext xy
    simp only [K, f, mem_filter, mem_product, mem_univ, true_and, Prod.mk.injEq]
    tauto
  calc
    _ = ∑ ab ∈ B, (K.filter (fun xy => f xy = ab)).card := by
      dsimp only [B]
      rw [sum_filter, Fintype.sum_prod_type]
      simp_rw [hcard]
      unfold coeffProduct
      apply sum_congr rfl
      intro A hA
      apply sum_congr rfl
      intro B hB
      by_cases hd : Disjoint A B <;> by_cases he : A ∪ B = S <;> simp [hd, he]
    _ = (K.filter (fun xy => f xy ∈ B)).card := sum_card_fiberwise_eq_card_filter K B f
    _ = _ := by
      congr 1
      ext xy
      simp only [K, B, f, compatiblePairs, mem_filter, mem_product, mem_univ, true_and]
      tauto

end CoefficientFibers

end TightTreeCounting
