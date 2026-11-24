module

public import TightTreeCounting.ProductCounts
public import TightTreeCounting.PrefixReversal
public import TightTreeCounting.SplitCount

/-! The exact product identity on complete lower level sets. -/

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

section ProductAverage

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def suffixSet (π : Perm V) (S : Finset V) (a : V) : Finset V :=
  S \ insert a (beforeSet π a)

theorem mem_suffixSet (π : Perm V) (S : Finset V) (a v : V) :
    v ∈ suffixSet π S a ↔ v ∈ S ∧ rank π a < rank π v := by
  rw [suffixSet, mem_sdiff, mem_insert]
  constructor
  · rintro ⟨hv, hn⟩
    have hne : rank π v ≠ rank π a := fun h => (not_or.mp hn).1 (rank_injective π h)
    have hnot : ¬rank π v < rank π a := fun h => (not_or.mp hn).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact ⟨hv, lt_of_le_of_ne (le_of_not_gt hnot) hne.symm⟩
  · rintro ⟨hv, hlt⟩
    refine ⟨hv, ?_⟩
    rintro (rfl | h)
    · exact lt_irrefl _ hlt
    · exact not_lt_of_ge hlt.le (mem_filter.mp h).2

theorem before_disjoint_suffix (π : Perm V) (S : Finset V) (a : V) :
    Disjoint (beforeSet π a) (suffixSet π S a) := by
  apply disjoint_left.mpr
  intro v hv hq
  exact (mem_sdiff.mp hq).2 (mem_insert_of_mem hv)

theorem fiber_prefix_subset (allowed : Finset V → Prop) (a : V) (S : Finset V)
    (ha : a ∈ S) (π : Perm V) (hπ : π ∈ stopFiber allowed a S) : beforeSet π a ⊆ S := by
  classical
  have hs := (mem_filter.mp hπ).2.2
  have ha' : a ∈ stopSet allowed π := by rwa [hs]
  have hh := beforeSet_subset_prefix ha'
  change beforeSet π a ⊆ stopSet allowed π at hh
  rwa [hs] at hh

theorem fiber_pair_count (allowed : Finset V → Prop) (h0 : allowed ∅)
    (hdown : ∀ P Q, P ⊆ Q → allowed Q → allowed P)
    (a : V) (S A B : Finset V) (ha : a ∈ S) (haA : a ∉ A) (haB : a ∉ B) :
    (A.card + B.card).choose A.card *
      (pairEvent (stopFiber allowed a S) (fun π => beforeSet π a) (fun π => suffixSet π S a) A B).card =
      if Disjoint A B then
        (pairEvent (stopFiber allowed a S) (fun π => beforeSet π a) (fun π => beforeSet π a) A B).card
      else 0 := by
  classical
  let E := stopFiber allowed a S
  have hp : ∀ π ∈ E, beforeSet π a ⊆ S := fiber_prefix_subset allowed a S ha
  have hq : ∀ π ∈ E, suffixSet π S a ⊆ S := fun _ _ => sdiff_subset
  by_cases hd : Disjoint A B
  · rw [ite_eq_left hd]
    by_cases hs : A ⊆ S ∧ B ⊆ S
    · have heQ : pairEvent E (fun π => beforeSet π a) (fun π => suffixSet π S a) A B =
          splitEvent E A B a := by
        ext π
        simp only [pairEvent, splitEvent, mem_filter]
        have hb : B ⊆ suffixSet π S a ↔ ∀ v ∈ B, rank π a < rank π v := by
          constructor
          · exact fun h v hv => (mem_suffixSet π S a v).mp (h hv) |>.2
          · exact fun h v hv => (mem_suffixSet π S a v).mpr ⟨hs.2 hv, h v hv⟩
        simp only [hb]
      have heP : pairEvent E (fun π => beforeSet π a) (fun π => beforeSet π a) A B =
          E.filter (fun π => IsLast π (insert a (A ∪ B)) a) := by
        ext π
        have haU : a ∉ A ∪ B := by simp [haA, haB]
        simp only [pairEvent, mem_filter, ← union_subset_iff, subset_before_iff haU]
      have hT : insert a (A ∪ B) ⊆ S := insert_subset ha (union_subset hs.1 hs.2)
      have hh := split_count A B a E hd haA haB
        (fun x hx y hy π => stopFiber_swap allowed h0 hdown a S ha (hT hx) (hT hy) π)
      rw [heQ, heP]
      exact hh
    · have heQ : pairEvent E (fun π => beforeSet π a) (fun π => suffixSet π S a) A B = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro π hπ hpair
        exact hs ⟨subset_trans hpair.1 (hp π hπ), subset_trans hpair.2 (hq π hπ)⟩
      have heP : pairEvent E (fun π => beforeSet π a) (fun π => beforeSet π a) A B = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro π hπ hpair
        exact hs ⟨subset_trans hpair.1 (hp π hπ), subset_trans hpair.2 (hp π hπ)⟩
      rw [heQ, heP, card_empty, mul_zero]
  · rw [ite_eq_right hd]
    have heQ : pairEvent E (fun π => beforeSet π a) (fun π => suffixSet π S a) A B = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro π hπ hpair
      exact hd ((before_disjoint_suffix π S a).mono hpair.1 hpair.2)
    rw [heQ, card_empty, mul_zero]

theorem fiber_product_average (allowed : Finset V → Prop) (h0 : allowed ∅)
    (hdown : ∀ P Q, P ⊆ Q → allowed Q → allowed P)
    (a : V) (S : Finset V) (ha : a ∈ S) (F G : Coeff (V := V)) (p q : ℕ)
    (hF : Homogeneous p F) (hG : Homogeneous q G)
    (hFa : ∀ A, a ∈ A → F A = 0) (hGa : ∀ B, a ∈ B → G B = 0) :
    (∑ π ∈ stopFiber allowed a S, localValue (coeffProduct F G) (beforeSet π a)) =
      (p + q).choose p * (∑ π ∈ stopFiber allowed a S,
        localValue F (beforeSet π a) * localValue G (suffixSet π S a)) := by
  classical
  rw [sum_convolution_localValue, sum_pair_localValue, mul_sum]
  apply sum_congr rfl
  intro A hA
  rw [mul_sum]
  apply sum_congr rfl
  intro B hB
  by_cases hFA : F A = 0
  · simp [hFA]
  by_cases hGB : G B = 0
  · simp [hGB]
  have hAc : A.card = p := by by_contra h; exact hFA (hF A h)
  have hBc : B.card = q := by by_contra h; exact hGB (hG B h)
  have haA : a ∉ A := fun h => hFA (hFa A h)
  have haB : a ∉ B := fun h => hGB (hGa B h)
  have hh := fiber_pair_count allowed h0 hdown a S A B ha haA haB
  rw [hAc, hBc] at hh
  have hm := congrArg (fun n : ℕ => n * (F A * G B)) hh
  simpa only [ite_mul, zero_mul, mul_assoc] using hm.symm

theorem stopFiber_sum (allowed : Finset V → Prop) (a : V) (f : Perm V → ℕ) :
    (∑ S : Finset V, ∑ π ∈ stopFiber allowed a S, f π) =
      ∑ π ∈ prefixEvent allowed a ∅, f π := by
  classical
  have he : ∀ S : Finset V, (prefixEvent allowed a ∅).filter (fun π => stopSet allowed π = S) =
      stopFiber allowed a S := by
    intro S
    ext π
    simp only [prefixEvent, stopFiber, mem_filter, mem_univ, empty_subset, true_and]
  have hh := sum_fiberwise_of_maps_to (s := prefixEvent allowed a ∅) (t := univ)
    (g := stopSet allowed) (fun _ _ => mem_univ _) f
  simpa only [he] using hh

theorem stopFiber_sum_dependent (allowed : Finset V → Prop) (a : V) (f : Finset V → Perm V → ℕ) :
    (∑ S : Finset V, ∑ π ∈ stopFiber allowed a S, f S π) =
      ∑ π ∈ prefixEvent allowed a ∅, f (stopSet allowed π) π := by
  classical
  calc
    _ = ∑ S : Finset V, ∑ π ∈ stopFiber allowed a S, f (stopSet allowed π) π := by
      apply sum_congr rfl
      intro S hS
      apply sum_congr rfl
      intro π hπ
      rw [(mem_filter.mp hπ).2.2]
    _ = _ := stopFiber_sum allowed a _

/-- P-exact for a single root, on any downward-closed complete prefix event. -/
theorem product_average (allowed : Finset V → Prop) (h0 : allowed ∅)
    (hdown : ∀ P Q, P ⊆ Q → allowed Q → allowed P) (a : V)
    (hins : ∀ P, allowed P → allowed (insert a P))
    (F G : Coeff (V := V)) (p q : ℕ) (hF : Homogeneous p F) (hG : Homogeneous q G)
    (hFa : ∀ A, a ∈ A → F A = 0) (hGa : ∀ B, a ∈ B → G B = 0) :
    (∑ π ∈ prefixEvent allowed a ∅, localValue (coeffProduct F G) (beforeSet π a)) =
      (p + q).choose p * (∑ π ∈ prefixEvent allowed a ∅,
        localValue F (beforeSet π a) * localValue G (suffixSet π (stopSet allowed π) a)) := by
  classical
  rw [← stopFiber_sum allowed a]
  have havg : ∀ S : Finset V,
      (∑ π ∈ stopFiber allowed a S, localValue (coeffProduct F G) (beforeSet π a)) =
        (p + q).choose p * (∑ π ∈ stopFiber allowed a S,
          localValue F (beforeSet π a) * localValue G (suffixSet π S a)) := by
    intro S
    by_cases ha : a ∈ S
    · exact fiber_product_average allowed h0 hdown a S ha F G p q hF hG hFa hGa
    · have hempty : stopFiber allowed a S = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro π hπ hp
        have hm := pivot_mem_stopSet allowed a π hins hp.1
        rw [hp.2] at hm
        exact ha hm
      simp [hempty]
  simp_rw [havg]
  rw [← mul_sum, stopFiber_sum_dependent]

end ProductAverage

end TightTreeCounting
