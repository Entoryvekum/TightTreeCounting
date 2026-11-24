module

public import TightTreeCounting.Permutations

@[expose] public section

namespace TightTreeCounting

open Equiv

variable {V R : Type*} [Fintype V] [Fintype R] [DecidableEq V]

noncomputable def pivotSwap (p q : R → V) : Perm (R × Perm V) where
  toFun ω := (ω.1, ω.2 * swap (p ω.1) (q ω.1))
  invFun ω := (ω.1, ω.2 * swap (p ω.1) (q ω.1))
  left_inv := by rintro ⟨u, π⟩; simp only [mul_assoc, swap_mul_self, mul_one]
  right_inv := by rintro ⟨u, π⟩; simp only [mul_assoc, swap_mul_self, mul_one]

end TightTreeCounting
