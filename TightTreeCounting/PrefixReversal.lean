module

public import TightTreeCounting.StoppedPrefix

/-! The finite reversal involution used to pair the two complementary allowed prefixes. -/

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

section PrefixReversal

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def reverseLabels (π : Perm V) (S : Finset V) : Perm S :=
  (relativeIndex π S).trans (Fin.revPerm.trans (relativeEnum π S))

noncomputable def reverseWithin (π : Perm V) (S : Finset V) : Perm V :=
  π * Perm.ofSubtype (reverseLabels π S)

theorem index_reverseLabels (π : Perm V) (S : Finset V) (x : S) :
    relativeIndex π S (reverseLabels π S x) = Fin.rev (relativeIndex π S x) := by
  simp only [reverseLabels, Equiv.trans_apply, relativeIndex, Equiv.symm_apply_apply,
    Fin.revPerm_apply]

theorem reverseLabels_enum (π : Perm V) (S : Finset V) (j : Fin (Fintype.card S)) :
    reverseLabels π S (relativeEnum π S j) = relativeEnum π S (Fin.rev j) := by
  simp only [reverseLabels, Equiv.trans_apply, relativeIndex, Equiv.symm_apply_apply,
    Fin.revPerm_apply]

theorem reverseLabels_square (π : Perm V) (S : Finset V) :
    reverseLabels π S * reverseLabels π S = 1 := by
  apply Equiv.ext
  intro x
  apply (relativeIndex π S).injective
  simp only [Perm.mul_apply, index_reverseLabels, Fin.rev_rev, Perm.one_apply]

theorem index_reverseWithin (π : Perm V) (S : Finset V) (x : S) :
    relativeIndex (reverseWithin π S) S x = Fin.rev (relativeIndex π S x) := by
  rw [reverseWithin, relativeIndex_mul, index_reverseLabels]

theorem enum_reverseWithin (π : Perm V) (S : Finset V) (j : Fin (Fintype.card S)) :
    relativeEnum (reverseWithin π S) S j = relativeEnum π S (Fin.rev j) := by
  have hh := congrArg (reverseLabels π S) (relativeEnum_mul π S (reverseLabels π S) j)
  have hs : ∀ x : S, reverseLabels π S (reverseLabels π S x) = x := by
    intro x
    exact congrArg (fun ρ : Perm S => ρ x) (reverseLabels_square π S)
  simp only [hs, reverseLabels_enum] at hh
  convert hh using 1 <;> congr 1

theorem reverseLabels_reverseWithin (π : Perm V) (S : Finset V) :
    reverseLabels (reverseWithin π S) S = reverseLabels π S := by
  apply Equiv.ext
  intro x
  change relativeEnum (reverseWithin π S) S (Fin.rev (relativeIndex (reverseWithin π S) S x)) =
    relativeEnum π S (Fin.rev (relativeIndex π S x))
  rw [index_reverseWithin, enum_reverseWithin, Fin.rev_rev]

theorem reverseWithin_involutive (S : Finset V) : Function.Involutive (fun π : Perm V => reverseWithin π S) := by
  intro π
  change reverseWithin π S * Perm.ofSubtype (reverseLabels (reverseWithin π S) S) = π
  rw [reverseLabels_reverseWithin]
  change (π * Perm.ofSubtype (reverseLabels π S)) * Perm.ofSubtype (reverseLabels π S) = π
  rw [mul_assoc, ← map_mul, reverseLabels_square, map_one, mul_one]

theorem reverseWithin_lt (π : Perm V) (S : Finset V) (x y : S) :
    rank (reverseWithin π S) x.val < rank (reverseWithin π S) y.val ↔
      rank π y.val < rank π x.val := by
  rw [← relativeIndex_lt_iff, index_reverseWithin, index_reverseWithin, Fin.rev_lt_rev,
    relativeIndex_lt_iff]

theorem beforeSet_reverseWithin (π : Perm V) (S : Finset V) {s : ℕ}
    (hS : S = prefixSet π s) (a : V) (ha : a ∈ S) :
    beforeSet (reverseWithin π S) a = S \ insert a (beforeSet π a) := by
  have hp : prefixSet (reverseWithin π S) s = S :=
    (prefixSet_mul_ofSubtype π S (reverseLabels π S) hS (le_refl s)).trans hS.symm
  have ha' : a ∈ prefixSet (reverseWithin π S) s := by rwa [hp]
  have hsub : beforeSet (reverseWithin π S) a ⊆ S := by
    have hh := beforeSet_subset_prefix ha'
    rwa [hp] at hh
  ext v
  rw [mem_sdiff, mem_insert]
  constructor
  · intro hv
    have hvS := hsub hv
    have hh := (reverseWithin_lt π S ⟨v, hvS⟩ ⟨a, ha⟩).mp (mem_filter.mp hv).2
    refine ⟨hvS, ?_⟩
    rintro (rfl | hvold)
    · exact lt_irrefl _ hh
    · exact not_lt_of_ge hh.le (mem_filter.mp hvold).2
  · rintro ⟨hvS, hn⟩
    have hne : rank π v ≠ rank π a := fun h => (not_or.mp hn).1 (rank_injective π h)
    have hnot : ¬rank π v < rank π a := by
      intro h
      exact (not_or.mp hn).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hlt : rank π a < rank π v := lt_of_le_of_ne (le_of_not_gt hnot) hne.symm
    exact mem_filter.mpr ⟨mem_univ _, (reverseWithin_lt π S ⟨v, hvS⟩ ⟨a, ha⟩).mpr hlt⟩

noncomputable def stoppedReverse (allowed : Finset V → Prop) (π : Perm V) : Perm V :=
  reverseWithin π (stopSet allowed π)

theorem stopSet_stoppedReverse (allowed : Finset V → Prop) (h0 : allowed ∅) (π : Perm V) :
    stopSet allowed (stoppedReverse allowed π) = stopSet allowed π :=
  stopSet_mul_ofSubtype allowed h0 π _ rfl _

theorem stoppedReverse_involutive (allowed : Finset V → Prop) (h0 : allowed ∅) :
    Function.Involutive (stoppedReverse allowed) := by
  intro π
  change reverseWithin (stoppedReverse allowed π) (stopSet allowed (stoppedReverse allowed π)) = π
  rw [stopSet_stoppedReverse allowed h0 π]
  exact reverseWithin_involutive _ π

theorem stoppedReverse_allowed (allowed : Finset V → Prop) (h0 : allowed ∅)
    (hdown : ∀ P Q, P ⊆ Q → allowed Q → allowed P) (a : V)
    (hins : ∀ P, allowed P → allowed (insert a P)) (π : Perm V)
    (hπ : allowed (beforeSet π a)) : allowed (beforeSet (stoppedReverse allowed π) a) := by
  have ha := pivot_mem_stopSet allowed a π hins hπ
  have hh := beforeSet_reverseWithin π (stopSet allowed π) (s := stopIndex allowed π) rfl a ha
  rw [stoppedReverse, hh]
  exact hdown _ _ sdiff_subset (stopSet_allowed allowed h0 π)

end PrefixReversal

end TightTreeCounting
