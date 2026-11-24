module

public import TightTreeCounting.FiniteOrder
public import TightTreeCounting.Permutations

/-! Relative orders induced on a finite subset by a permutation of the vertex set. -/

@[expose] public section

namespace TightTreeCounting

open Equiv Finset

theorem sortedEnum_comp_perm {X : Type*} [Fintype X] (f : X → ℕ)
    (hf : Function.Injective f) (σ : Perm X) (j : Fin (Fintype.card X)) :
    σ (sortedEnum (f ∘ σ) j) = sortedEnum f j := by
  let τ : Perm (Fin (Fintype.card X)) :=
    (sortedEnum (f ∘ σ)).trans (σ.trans (sortedEnum f).symm)
  have hm : Monotone ((f ∘ sortedEnum f) ∘ τ) := by
    simpa only [τ, Function.comp_def, Equiv.trans_apply, Equiv.apply_symm_apply] using
      sortedEnum_monotone (f ∘ σ)
  have hi : Monotone ((f ∘ sortedEnum f) ∘ Equiv.refl _) := by
    simpa using sortedEnum_monotone f
  have hh := congrFun (Tuple.unique_monotone hm hi) j
  apply hf
  simpa only [τ, Function.comp_def, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.refl_apply] using hh

section RelativeOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def relativeEnum (π : Perm V) (S : Finset V) :
    Fin (Fintype.card S) ≃ S := sortedEnum (fun x : S => (rank π x.val).val)

noncomputable def relativeIndex (π : Perm V) (S : Finset V) : S ≃ Fin (Fintype.card S) :=
  (relativeEnum π S).symm

omit [DecidableEq V] in
theorem relativeRank_injective (π : Perm V) (S : Finset V) :
    Function.Injective (fun x : S => (rank π x.val).val) :=
  Fin.val_injective.comp ((rank_injective π).comp Subtype.val_injective)

theorem relativeEnum_strictMono (π : Perm V) (S : Finset V) :
    StrictMono (fun j => (rank π (relativeEnum π S j).val).val) := by
  exact (sortedEnum_monotone (fun x : S => (rank π x.val).val)).strictMono_of_injective
    ((relativeRank_injective π S).comp (relativeEnum π S).injective)

theorem relativeIndex_lt_iff (π : Perm V) (S : Finset V) (x y : S) :
    relativeIndex π S x < relativeIndex π S y ↔ rank π x.val < rank π y.val := by
  have hh := (relativeEnum_strictMono π S).lt_iff_lt
    (a := relativeIndex π S x) (b := relativeIndex π S y)
  change relativeIndex π S x < relativeIndex π S y ↔ (rank π x.val).val < (rank π y.val).val
  simpa only [relativeIndex, Equiv.apply_symm_apply] using hh.symm

theorem relativeEnum_mul (π : Perm V) (S : Finset V) (σ : Perm S)
    (j : Fin (Fintype.card S)) :
    σ (relativeEnum (π * Perm.ofSubtype σ) S j) = relativeEnum π S j := by
  have he : (fun x : S => (rank (π * Perm.ofSubtype σ) x.val).val) =
      (fun x : S => (rank π x.val).val) ∘ σ := by
    funext x
    simp only [Function.comp_apply, rank, Perm.mul_apply, Perm.ofSubtype_apply_coe]
  unfold relativeEnum
  rw [he]
  exact sortedEnum_comp_perm _ (relativeRank_injective π S) σ j

theorem relativeIndex_mul (π : Perm V) (S : Finset V) (σ : Perm S) (x : S) :
    relativeIndex (π * Perm.ofSubtype σ) S x = relativeIndex π S (σ x) := by
  apply (relativeEnum π S).injective
  rw [show relativeEnum π S (relativeIndex (π * Perm.ofSubtype σ) S x) =
      σ (relativeEnum (π * Perm.ofSubtype σ) S (relativeIndex (π * Perm.ofSubtype σ) S x)) from
        (relativeEnum_mul π S σ _).symm]
  simp only [relativeIndex, Equiv.apply_symm_apply]

end RelativeOrder

end TightTreeCounting
