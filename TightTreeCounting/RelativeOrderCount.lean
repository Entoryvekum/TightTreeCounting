module

public import TightTreeCounting.RelativeOrder

/-! Every relative order has the same number of samples inside a relabelling-invariant event. -/

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

theorem card_filter_eq_sum_univ {X : Type*} [Fintype X] [DecidableEq X]
    (E : Finset X) (p : X → Prop) [DecidablePred p] :
    (E.filter p).card = ∑ x : X, if x ∈ E ∧ p x then 1 else 0 := by
  have he : E.filter p = univ.filter (fun x => x ∈ E ∧ p x) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
  rw [he, card_eq_sum_ones, sum_filter]

section RelativeOrderCount

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def patternCount (E : Finset (Perm V)) (S : Finset V)
    (e : Fin (Fintype.card S) ≃ S) : ℕ := by
  classical
  exact (E.filter (fun π => relativeEnum π S = e)).card

theorem patternCount_eq (E : Finset (Perm V)) (S : Finset V)
    (hinv : ∀ (σ : Perm S) (π : Perm V), π * Perm.ofSubtype σ ∈ E ↔ π ∈ E)
    (e e' : Fin (Fintype.card S) ≃ S) : patternCount E S e = patternCount E S e' := by
  classical
  let σ : Perm S := e'.symm.trans e
  have hp : ∀ π : Perm V,
      relativeEnum (π * Perm.ofSubtype σ) S = e' ↔ relativeEnum π S = e := by
    intro π
    constructor
    · intro h
      apply Equiv.ext
      intro j
      rw [← relativeEnum_mul π S σ j, h]
      simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply]
    · intro h
      apply Equiv.ext
      intro j
      apply σ.injective
      rw [relativeEnum_mul π S σ j, h]
      simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply]
  unfold patternCount
  rw [card_filter_eq_sum_univ, card_filter_eq_sum_univ]
  have hh := Equiv.sum_comp (Equiv.mulRight (Perm.ofSubtype σ))
    (fun π : Perm V => if π ∈ E ∧ relativeEnum π S = e' then 1 else 0)
  change (∑ π : Perm V, if π * Perm.ofSubtype σ ∈ E ∧
      relativeEnum (π * Perm.ofSubtype σ) S = e' then 1 else 0) = _ at hh
  simpa only [hinv, hp] using hh

theorem relative_event_card (E : Finset (Perm V)) (S : Finset V)
    (hinv : ∀ (σ : Perm S) (π : Perm V), π * Perm.ofSubtype σ ∈ E ↔ π ∈ E)
    (p : (Fin (Fintype.card S) ≃ S) → Prop) [DecidablePred p]
    (e₀ : Fin (Fintype.card S) ≃ S) :
    (E.filter (fun π => p (relativeEnum π S))).card =
      (univ.filter p).card * patternCount E S e₀ := by
  classical
  have hh := sum_card_fiberwise_eq_card_filter E (univ.filter p) (fun π => relativeEnum π S)
  have he : (E.filter (fun π => p (relativeEnum π S))).card =
      ∑ e ∈ univ.filter p, patternCount E S e := by
    simpa only [patternCount, mem_filter, mem_univ, true_and] using hh.symm
  rw [he]
  have hp : ∀ e ∈ univ.filter p, patternCount E S e = patternCount E S e₀ := by
    intro e he
    exact patternCount_eq E S hinv e e₀
  rw [sum_congr rfl hp]
  simp

end RelativeOrderCount

end TightTreeCounting
