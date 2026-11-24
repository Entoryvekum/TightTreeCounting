module

public import TightTreeCounting.SelectedReflection
public import TightTreeCounting.RealProductOrder
public import TightTreeCounting.RealProductAverage

/-! P: disjoint convolution preserves the complete lower-prefix invariant. -/

@[expose] public section

namespace TightTreeCounting.RealModel

open Finset Equiv

section ProductInvariant

variable {R V : Type*} [Fintype R] [Fintype V] [decV : DecidableEq V]

noncomputable def sampleValue (F : R → Coeff (V := V)) (pivot : R → V) (ω : R × Perm V) : ℝ :=
  localValue (F ω.1) (beforeSet ω.2 (pivot ω.1))

theorem selectedReflection_value (allowed : R → Finset V → Prop) (pivot : R → V)
    (hdown : ∀ u P Q, P ⊆ Q → allowed u Q → allowed u P)
    (hins : ∀ u P, allowed u P → allowed u (insert (pivot u) P))
    (G : R → Coeff (V := V)) (ω : prefixSelected allowed pivot) :
    sampleValue G pivot (selectedReflection allowed pivot hdown hins ω).val =
      localValue (G ω.val.1) (suffixSet ω.val.2 (stopSet (allowed ω.val.1) ω.val.2) (pivot ω.val.1)) := by
  unfold sampleValue
  rw [TightTreeCounting.selectedReflection_before, TightTreeCounting.selectedReflection_root]

def productAllowed (F G : R → Coeff (V := V)) (τ : ℝ) (u : R) (P : Finset V) : Prop :=
  localValue (coeffProduct (F u) (G u)) P ≤ τ

theorem productAllowed_down (F G : R → Coeff (V := V)) (τ : ℝ) (hF0 : ∀ u S, 0 ≤ F u S) (hG0 : ∀ u S, 0 ≤ G u S) :
    ∀ u P Q, P ⊆ Q → productAllowed F G τ u Q → productAllowed F G τ u P := by
  intro u P Q hPQ hQ
  exact le_trans (localValue_mono _ (coeffProduct_nonneg _ _ (hF0 u) (hG0 u)) hPQ) hQ

theorem productAllowed_insert (F G : R → Coeff (V := V)) (pivot : R → V) (τ : ℝ)
    (hF : ∀ u A, pivot u ∈ A → F u A = 0) (hG : ∀ u A, pivot u ∈ A → G u A = 0) :
    ∀ u P, productAllowed F G τ u P → productAllowed F G τ u (insert (pivot u) P) := by
  intro u P hP
  unfold productAllowed at *
  rw [localValue_insert_of_avoids _ _ (coeffProduct_avoids (F u) (G u) (pivot u) (hF u) (hG u))]
  exact hP

theorem family_product_average (F G : R → Coeff (V := V)) (pivot : R → V) (p q : ℕ) (τ : ℝ)
    (hF : ∀ u, Homogeneous p (F u)) (hG : ∀ u, Homogeneous q (G u))
    (hFa : ∀ u A, pivot u ∈ A → F u A = 0) (hGa : ∀ u A, pivot u ∈ A → G u A = 0)
    (hF0 : ∀ u S, 0 ≤ F u S) (hG0 : ∀ u S, 0 ≤ G u S) :
    (∑ ω ∈ prefixSelected (productAllowed F G τ) pivot,
      sampleValue (fun u => coeffProduct (F u) (G u)) pivot ω) =
      ((p + q).choose p : ℝ) * (∑ ω ∈ prefixSelected (productAllowed F G τ) pivot,
        sampleValue F pivot ω * localValue (G ω.1)
          (suffixSet ω.2 (stopSet (productAllowed F G τ ω.1) ω.2) (pivot ω.1))) := by
  classical
  let : DecidableEq V := decV
  simp only [prefixSelected, sampleValue, sum_filter, Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [← mul_sum]
  by_cases h0 : productAllowed F G τ u ∅
  · have hh := product_average (productAllowed F G τ u) h0 (productAllowed_down F G τ hF0 hG0 u)
      (pivot u) (productAllowed_insert F G pivot τ hFa hGa u) (F u) (G u) p q
      (hF u) (hG u) (hFa u) (hGa u)
    simp only [prefixEvent, empty_subset, true_and, sum_filter] at hh
    convert hh using 1
  · have hn : ∀ π : Perm V, ¬productAllowed F G τ u (beforeSet π (pivot u)) := by
      intro π h
      exact h0 (productAllowed_down F G τ hF0 hG0 u ∅ _ (empty_subset _) h)
    simp only [hn, ite_false, sum_const_zero, mul_zero]

/-- The product estimate on a complete sublevel set for nonnegative real coefficients. -/
theorem product_sublevel (F G : R → Coeff (V := V)) (pivot : R → V) (p q : ℕ) (τ : ℝ)
    (hF : ∀ u, Homogeneous p (F u)) (hG : ∀ u, Homogeneous q (G u))
    (hFa : ∀ u A, pivot u ∈ A → F u A = 0) (hGa : ∀ u A, pivot u ∈ A → G u A = 0)
    (hF0 : ∀ u S, 0 ≤ F u S) (hG0 : ∀ u S, 0 ≤ G u S) :
    let E := prefixSelected (productAllowed F G τ) pivot
    ((p + q).choose p : ℝ) * (∑ j ∈ range E.card,
      realOrderValue (sampleValue F pivot) j * realOrderValue (sampleValue G pivot) (E.card - 1 - j)) ≤
      ∑ ω ∈ E, sampleValue (fun u => coeffProduct (F u) (G u)) pivot ω := by
  classical
  let : DecidableEq V := decV
  let f := sampleValue F pivot
  let g := sampleValue G pivot
  let A := productAllowed F G τ
  let E := prefixSelected A pivot
  let σ := selectedReflection A pivot (productAllowed_down F G τ hF0 hG0)
    (productAllowed_insert F G pivot τ hFa hGa)
  let ef : E ↪ (R × Perm V) := ⟨Subtype.val, Subtype.val_injective⟩
  let eg : E ↪ (R × Perm V) := ⟨fun ω => (σ ω).val, Subtype.val_injective.comp σ.injective⟩
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => localValue_nonneg _ (hF0 ω.1) _
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => localValue_nonneg _ (hG0 ω.1) _
  have horder := sum_mul_lower_of_injections_real f g hf0 hg0 ef eg
  have hsum : (∑ ω ∈ E, f ω * localValue (G ω.1)
      (suffixSet ω.2 (stopSet (A ω.1) ω.2) (pivot ω.1))) =
      ∑ ω : E, f ω.val * g (σ ω).val := by
    rw [sum_subtype E (fun _ => Iff.rfl) (fun ω => f ω * localValue (G ω.1)
      (suffixSet ω.2 (stopSet (A ω.1) ω.2) (pivot ω.1)))]
    apply sum_congr rfl
    intro ω hω
    apply congrArg (fun n : ℝ => f ω.val * n)
    exact (selectedReflection_value A pivot (productAllowed_down F G τ hF0 hG0)
      (productAllowed_insert F G pivot τ hFa hGa) G ω).symm
  have horder' : (∑ j ∈ range E.card, realOrderValue f j * realOrderValue g (E.card - 1 - j)) ≤
      ∑ ω ∈ E, f ω * localValue (G ω.1)
        (suffixSet ω.2 (stopSet (A ω.1) ω.2) (pivot ω.1)) := by
    rw [hsum]
    change (∑ j ∈ range (Fintype.card E), realOrderValue f j *
      realOrderValue g (Fintype.card E - 1 - j)) ≤ ∑ ω : E, f ω.val * g (σ ω).val at horder
    simpa only [Fintype.card_coe] using horder
  exact (mul_le_mul_of_nonneg_left horder' (Nat.cast_nonneg _)).trans_eq
    (family_product_average F G pivot p q τ hF hG hFa hGa hF0 hG0).symm

end ProductInvariant

end TightTreeCounting.RealModel
