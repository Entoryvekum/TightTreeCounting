module

public import TightTreeCounting.RealStability
public import TightTreeCounting.RealVariational
public import TightTreeCounting.SampleEquivalence

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

theorem integratedLower_mono_values {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ)
    (hfg : ∀ ω, f ω ≤ g ω) {s : ℝ} (hs : 0 ≤ s) (hsK : s ≤ Fintype.card Ω) :
    integratedLower f s ≤ integratedLower g s := by
  obtain ⟨w, hw, hws, hwg⟩ := integratedLower_exists_minimizer g hs hsK
  calc
    _ ≤ ∑ ω, w ω * f ω := integratedLower_le_weighted_sum f w (fun ω => (hw ω).1)
      (fun ω => (hw ω).2) hs hsK hws
    _ ≤ ∑ ω, w ω * g ω := sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (hw ω).1)
    _ = _ := hwg

theorem integratedLower_equiv_le {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → ℝ) (g : Y → ℝ) (e : X ≃ Y) (he : ∀ x, f x = g (e x))
    {s : ℝ} (hs : 0 ≤ s) (hsX : s ≤ Fintype.card X) : integratedLower f s ≤ integratedLower g s := by
  have hsY : s ≤ Fintype.card Y := by rwa [← Fintype.card_congr e]
  obtain ⟨w, hw, hws, hwg⟩ := integratedLower_exists_minimizer g hs hsY
  calc
    _ ≤ ∑ x, w (e x) * f x := integratedLower_le_weighted_sum f (w ∘ e)
      (fun x => (hw _).1) (fun x => (hw _).2) hs hsX ((e.sum_comp w).trans hws)
    _ = ∑ y, w y * g y := by simp_rw [he]; exact e.sum_comp (fun y => w y * g y)
    _ = _ := hwg

theorem integratedLower_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → ℝ) (g : Y → ℝ) (e : X ≃ Y) (he : ∀ x, f x = g (e x))
    {s : ℝ} (hs : 0 ≤ s) (hsX : s ≤ Fintype.card X) : integratedLower f s = integratedLower g s := by
  apply le_antisymm (integratedLower_equiv_le f g e he hs hsX)
  apply integratedLower_equiv_le g f e.symm (fun y => by rw [he, Equiv.apply_symm_apply]) hs
  rwa [← Fintype.card_congr e]

theorem realInvariant_mono {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) (C : ℝ) (k : ℕ)
    (hf : RealInvariant C k f) (hfg : ∀ ω, f ω ≤ g ω) : RealInvariant C k g := by
  intro s hs hsK
  exact (hf s hs hsK).trans (integratedLower_mono_values f g hfg hs hsK)

theorem realInvariant_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → ℝ) (g : Y → ℝ) (e : X ≃ Y) (he : ∀ x, f x = g (e x)) (C : ℝ) (k : ℕ) :
    RealInvariant C k f ↔ RealInvariant C k g := by
  constructor
  · intro hf s hs hsY
    have hsX : s ≤ Fintype.card X := by rwa [Fintype.card_congr e]
    rw [← integratedLower_equiv f g e he hs hsX]
    exact hf s hs hsX
  · intro hg s hs hsX
    rw [integratedLower_equiv f g e he hs hsX]
    apply hg s hs
    rwa [← Fintype.card_congr e]

namespace RealModel

variable {V R : Type*} [Fintype V] [Fintype R] [DecidableEq V]

theorem localValue_before_swap (F : Coeff (V := V)) (a b : V)
    (hFa : ∀ A, a ∈ A → F A = 0) (hFb : ∀ A, b ∈ A → F A = 0) (π : Perm V) :
    localValue F (beforeSet (π * swap a b) a) = localValue F (beforeSet π b) := by
  rw [sum_powerset_eq_sum_ite, sum_powerset_eq_sum_ite]
  apply sum_congr rfl
  intro A hA
  by_cases hFA : F A = 0
  · simp [hFA]
  have haA : a ∉ A := fun h => hFA (hFa A h)
  have hbA : b ∉ A := fun h => hFA (hFb A h)
  have he : A ⊆ beforeSet (π * swap a b) a ↔ A ⊆ beforeSet π b := by
    have hp : ∀ v ∈ A, v ∈ beforeSet (π * swap a b) a ↔ v ∈ beforeSet π b := by
      intro v hv
      have hva : v ≠ a := fun h => haA (h ▸ hv)
      have hvb : v ≠ b := fun h => hbA (h ▸ hv)
      have hrv : rank (π * swap a b) v = rank π v := by
        simp only [rank, Perm.mul_apply, swap_apply_of_ne_of_ne hva hvb]
      have hra : rank (π * swap a b) a = rank π b := by
        simp only [rank, Perm.mul_apply, swap_apply_left]
      constructor
      · intro hm
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        have hh := (mem_filter.mp hm).2
        rwa [hrv, hra] at hh
      · intro hm
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        rw [hrv, hra]
        exact (mem_filter.mp hm).2
    exact ⟨fun h v hv => (hp v hv).mp (h hv), fun h v hv => (hp v hv).mpr (h hv)⟩
  simp only [he]


theorem realInvariant_change_pivot (F : R → Coeff (V := V)) (p q : R → V) (C : ℝ) (k : ℕ)
    (hp : ∀ u A, p u ∈ A → F u A = 0) (hq : ∀ u A, q u ∈ A → F u A = 0) :
    RealInvariant C k (sampleValue F p) ↔ RealInvariant C k (sampleValue F q) := by
  let e := pivotSwap p q
  have he : ∀ ω, sampleValue F q ω = sampleValue F p (e ω) := by
    intro ω
    exact (localValue_before_swap (F ω.1) (p ω.1) (q ω.1) (hp ω.1) (hq ω.1) ω.2).symm
  exact (realInvariant_equiv (sampleValue F q) (sampleValue F p) e he C k).symm

end RealModel

end TightTreeCounting
