module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic

/-! Gluing injections on overlapping finite domains. -/

@[expose] public section

namespace TightTreeCounting

open Finset

section FiniteEmbeddingGlue

variable {V W : Type*} [DecidableEq V]

def unionInjection (D E : Finset V) (f : D ↪ W) (g : E ↪ W)
    (hcross : ∀ x : D, ∀ y : E, f x = g y → x.val = y.val) : ↥(D ∪ E) ↪ W where
  toFun v := if hv : v.val ∈ D then f ⟨v.val, hv⟩ else
    g ⟨v.val, (mem_union.mp v.property).resolve_left hv⟩
  inj' := by
    intro x y h
    apply Subtype.ext
    by_cases hx : x.val ∈ D <;> by_cases hy : y.val ∈ D
    · simp only [dite_eq_left hx, dite_eq_left hy] at h
      exact congrArg (fun v : D => v.val) (f.injective h)
    · simp only [dite_eq_left hx, dite_eq_right hy] at h
      exact hcross _ _ h
    · simp only [dite_eq_right hx, dite_eq_left hy] at h
      exact (hcross _ _ h.symm).symm
    · simp only [dite_eq_right hx, dite_eq_right hy] at h
      exact congrArg (fun v : E => v.val) (g.injective h)

theorem unionInjection_left (D E : Finset V) (f : D ↪ W) (g : E ↪ W)
    (hcross : ∀ x : D, ∀ y : E, f x = g y → x.val = y.val) (v : D) :
    unionInjection D E f g hcross ⟨v.val, mem_union_left E v.property⟩ = f v := by
  change (if hv : v.val ∈ D then f ⟨v.val, hv⟩ else _) = f v
  rw [dite_eq_left v.property]

theorem unionInjection_right (D E : Finset V) (f : D ↪ W) (g : E ↪ W)
    (hcross : ∀ x : D, ∀ y : E, f x = g y → x.val = y.val)
    (hagree : ∀ x : D, ∀ y : E, x.val = y.val → f x = g y) (v : E) :
    unionInjection D E f g hcross ⟨v.val, mem_union_right D v.property⟩ = g v := by
  change (if hv : v.val ∈ D then f ⟨v.val, hv⟩ else _) = g v
  split_ifs with hv
  · exact hagree _ _ rfl
  · rfl

def restrictInjection {D E : Finset V} (hDE : D ⊆ E) (f : E ↪ W) : D ↪ W where
  toFun v := f ⟨v.val, hDE v.property⟩
  inj' := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun v : E => v.val) (f.injective h)

def addPointInjection (D : Finset V) (f : D ↪ W) (z : V) (a : W)
    (ha : ∀ v : D, f v ≠ a) : ↥(insert z D) ↪ W where
  toFun v := if hz : v.val = z then a else f ⟨v.val, (mem_insert.mp v.property).resolve_left hz⟩
  inj' := by
    intro x y h
    apply Subtype.ext
    by_cases hx : x.val = z <;> by_cases hy : y.val = z
    · exact hx.trans hy.symm
    · simp only [dite_eq_left hx, dite_eq_right hy] at h
      exact (ha _ h.symm).elim
    · simp only [dite_eq_right hx, dite_eq_left hy] at h
      exact (ha _ h).elim
    · simp only [dite_eq_right hx, dite_eq_right hy] at h
      exact congrArg (fun v : D => v.val) (f.injective h)

end FiniteEmbeddingGlue

end TightTreeCounting
