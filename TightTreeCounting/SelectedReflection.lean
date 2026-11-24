module

public import TightTreeCounting.ProductAverage

/-! A finite equivalence pairing a selected prefix with its complementary allowed prefix. -/

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

section SelectedReflection

variable {R V : Type*} [Fintype R] [Fintype V] [DecidableEq V]

noncomputable def prefixSelected (allowed : R → Finset V → Prop) (pivot : R → V) :
    Finset (R × Perm V) := by
  classical
  exact univ.filter (fun ω => allowed ω.1 (beforeSet ω.2 (pivot ω.1)))

noncomputable def selectedReflection (allowed : R → Finset V → Prop) (pivot : R → V)
    (hdown : ∀ u P Q, P ⊆ Q → allowed u Q → allowed u P)
    (hins : ∀ u P, allowed u P → allowed u (insert (pivot u) P)) :
    prefixSelected allowed pivot ≃ prefixSelected allowed pivot := by
  classical
  let f : prefixSelected allowed pivot → prefixSelected allowed pivot := fun ω =>
    ⟨(ω.val.1, stoppedReverse (allowed ω.val.1) ω.val.2), by
      have hω := (mem_filter.mp ω.property).2
      have h0 := hdown ω.val.1 ∅ _ (empty_subset _) hω
      exact mem_filter.mpr ⟨mem_univ _,
        stoppedReverse_allowed (allowed ω.val.1) h0 (hdown ω.val.1) (pivot ω.val.1)
          (hins ω.val.1) ω.val.2 hω⟩⟩
  have hf : Function.Involutive f := by
    intro ω
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hω := (mem_filter.mp ω.property).2
      have h0 := hdown ω.val.1 ∅ _ (empty_subset _) hω
      exact stoppedReverse_involutive (allowed ω.val.1) h0 ω.val.2
  exact ⟨f, f, hf, hf⟩

theorem selectedReflection_root (allowed : R → Finset V → Prop) (pivot : R → V)
    (hdown : ∀ u P Q, P ⊆ Q → allowed u Q → allowed u P)
    (hins : ∀ u P, allowed u P → allowed u (insert (pivot u) P))
    (ω : prefixSelected allowed pivot) :
    (selectedReflection allowed pivot hdown hins ω).val.1 = ω.val.1 := rfl

theorem selectedReflection_before (allowed : R → Finset V → Prop) (pivot : R → V)
    (hdown : ∀ u P Q, P ⊆ Q → allowed u Q → allowed u P)
    (hins : ∀ u P, allowed u P → allowed u (insert (pivot u) P))
    (ω : prefixSelected allowed pivot) :
    beforeSet (selectedReflection allowed pivot hdown hins ω).val.2
        (pivot (selectedReflection allowed pivot hdown hins ω).val.1) =
      suffixSet ω.val.2 (stopSet (allowed ω.val.1) ω.val.2) (pivot ω.val.1) := by
  classical
  have hω := (mem_filter.mp ω.property).2
  have ha := pivot_mem_stopSet (allowed ω.val.1) (pivot ω.val.1) ω.val.2 (hins ω.val.1) hω
  change beforeSet (reverseWithin ω.val.2 (stopSet (allowed ω.val.1) ω.val.2)) (pivot ω.val.1) = _
  exact beforeSet_reverseWithin ω.val.2 _ (s := stopIndex (allowed ω.val.1) ω.val.2) rfl _ ha

theorem selectedReflection_value (allowed : R → Finset V → Prop) (pivot : R → V)
    (hdown : ∀ u P Q, P ⊆ Q → allowed u Q → allowed u P)
    (hins : ∀ u P, allowed u P → allowed u (insert (pivot u) P))
    (G : R → Coeff (V := V)) (ω : prefixSelected allowed pivot) :
    sampleValue G pivot (selectedReflection allowed pivot hdown hins ω).val =
      localValue (G ω.val.1) (suffixSet ω.val.2 (stopSet (allowed ω.val.1) ω.val.2) (pivot ω.val.1)) := by
  unfold sampleValue
  rw [selectedReflection_before, selectedReflection_root]

end SelectedReflection

end TightTreeCounting
