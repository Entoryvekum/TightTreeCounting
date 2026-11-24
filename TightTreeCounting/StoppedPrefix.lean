module

public import TightTreeCounting.RelativeOrder
public import Mathlib.Data.Nat.Find

/-! Maximal allowed prefixes and invariance under all reorderings of that prefix. -/

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

section StoppedPrefix

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def prefixSet (π : Perm V) (m : ℕ) : Finset V :=
  univ.filter (fun v => (rank π v).val < m)

@[simp] theorem prefixSet_zero (π : Perm V) : prefixSet π 0 = ∅ := by
  ext v
  simp [prefixSet]

theorem prefixSet_mono (π : Perm V) : Monotone (prefixSet π) := by
  intro m n h v hv
  exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hv).2 h⟩

theorem beforeSet_eq_prefixSet (π : Perm V) (a : V) :
    beforeSet π a = prefixSet π (rank π a).val := rfl

theorem prefixSet_succ_rank (π : Perm V) (a : V) :
    prefixSet π ((rank π a).val + 1) = insert a (beforeSet π a) := by
  ext v
  simp only [prefixSet, beforeSet, mem_filter, mem_univ, true_and, mem_insert]
  constructor
  · intro h
    by_cases hv : (rank π v).val = (rank π a).val
    · exact Or.inl (rank_injective π (Fin.ext hv))
    · exact Or.inr (by change (rank π v).val < (rank π a).val; omega)
  · rintro (rfl | h)
    · omega
    · change (rank π v).val < (rank π a).val at h
      omega

theorem beforeSet_subset_prefix {π : Perm V} {a : V} {m : ℕ} (ha : a ∈ prefixSet π m) :
    beforeSet π a ⊆ prefixSet π m := by
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hv).2 (mem_filter.mp ha).2⟩

theorem prefixSet_mul_ofSubtype (π : Perm V) (S : Finset V) (σ : Perm S)
    {s m : ℕ} (hS : S = prefixSet π s) (hsm : s ≤ m) :
    prefixSet (π * Perm.ofSubtype σ) m = prefixSet π m := by
  ext v
  simp only [prefixSet, mem_filter, mem_univ, true_and]
  by_cases hv : v ∈ S
  · have hv' : (Perm.ofSubtype σ) v ∈ S :=
      (Perm.ofSubtype_apply_mem_iff_mem σ v).mpr hv
    have h1 := (mem_filter.mp (show v ∈ prefixSet π s from by rw [← hS]; exact hv)).2
    have h2 := (mem_filter.mp (show (Perm.ofSubtype σ) v ∈ prefixSet π s from by
      rw [← hS]; exact hv')).2
    change (rank π ((Perm.ofSubtype σ) v)).val < m ↔ (rank π v).val < m
    exact iff_of_true (lt_of_lt_of_le h2 hsm) (lt_of_lt_of_le h1 hsm)
  · simp only [rank, Perm.mul_apply, Perm.ofSubtype_apply_of_not_mem σ hv]

theorem prefixSet_mul_swap (π : Perm V) {s m : ℕ} (hsm : s ≤ m) {x y : V}
    (hx : x ∈ prefixSet π s) (hy : y ∈ prefixSet π s) :
    prefixSet (π * swap x y) m = prefixSet π m := by
  ext v
  simp only [prefixSet, mem_filter, mem_univ, true_and]
  by_cases hvx : v = x
  · subst v
    change (rank π (swap x y x)).val < m ↔ (rank π x).val < m
    rw [swap_apply_left]
    exact iff_of_true (lt_of_lt_of_le (mem_filter.mp hy).2 hsm)
      (lt_of_lt_of_le (mem_filter.mp hx).2 hsm)
  by_cases hvy : v = y
  · subst v
    change (rank π (swap x y y)).val < m ↔ (rank π y).val < m
    rw [swap_apply_right]
    exact iff_of_true (lt_of_lt_of_le (mem_filter.mp hx).2 hsm)
      (lt_of_lt_of_le (mem_filter.mp hy).2 hsm)
  · simp only [rank, Perm.mul_apply, swap_apply_of_ne_of_ne hvx hvy]

noncomputable def stopIndex (allowed : Finset V → Prop) (π : Perm V) : ℕ := by
  classical
  exact Nat.findGreatest (fun m => allowed (prefixSet π m)) (Fintype.card V)

noncomputable def stopSet (allowed : Finset V → Prop) (π : Perm V) : Finset V :=
  prefixSet π (stopIndex allowed π)

theorem stopIndex_le (allowed : Finset V → Prop) (π : Perm V) :
    stopIndex allowed π ≤ Fintype.card V := by
  classical
  exact Nat.findGreatest_le _

theorem stopSet_allowed (allowed : Finset V → Prop) (h0 : allowed ∅) (π : Perm V) :
    allowed (stopSet allowed π) := by
  classical
  exact Nat.findGreatest_spec (P := fun m => allowed (prefixSet π m))
    (m := 0) (Nat.zero_le _) (by simpa using h0)

theorem stopIndex_mul_ofSubtype (allowed : Finset V → Prop) (h0 : allowed ∅)
    (π : Perm V) (S : Finset V) (hS : S = stopSet allowed π) (σ : Perm S) :
    stopIndex allowed (π * Perm.ofSubtype σ) = stopIndex allowed π := by
  classical
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨stopIndex_le allowed π, ?_, ?_⟩
  · intro hn
    rw [prefixSet_mul_ofSubtype π S σ hS (le_refl _)]
    exact stopSet_allowed allowed h0 π
  · intro m hsm hmn
    rw [prefixSet_mul_ofSubtype π S σ hS hsm.le]
    exact Nat.findGreatest_is_greatest hsm hmn

theorem stopSet_mul_ofSubtype (allowed : Finset V → Prop) (h0 : allowed ∅)
    (π : Perm V) (S : Finset V) (hS : S = stopSet allowed π) (σ : Perm S) :
    stopSet allowed (π * Perm.ofSubtype σ) = S := by
  unfold stopSet
  rw [stopIndex_mul_ofSubtype allowed h0 π S hS σ,
    prefixSet_mul_ofSubtype π S σ hS (le_refl _)]
  exact hS.symm

theorem stopSet_mul_swap (allowed : Finset V → Prop) (h0 : allowed ∅)
    (π : Perm V) {x y : V} (hx : x ∈ stopSet allowed π) (hy : y ∈ stopSet allowed π) :
    stopSet allowed (π * swap x y) = stopSet allowed π := by
  classical
  have hi : stopIndex allowed (π * swap x y) = stopIndex allowed π := by
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨stopIndex_le allowed π, ?_, ?_⟩
    · intro hn
      rw [prefixSet_mul_swap π (le_refl _) hx hy]
      exact stopSet_allowed allowed h0 π
    · intro m hsm hmn
      rw [prefixSet_mul_swap π hsm.le hx hy]
      exact Nat.findGreatest_is_greatest hsm hmn
  unfold stopSet
  rw [hi, prefixSet_mul_swap π (le_refl _) hx hy]

theorem pivot_mem_stopSet (allowed : Finset V → Prop) (a : V) (π : Perm V)
    (hins : ∀ P, allowed P → allowed (insert a P)) (hπ : allowed (beforeSet π a)) :
    a ∈ stopSet allowed π := by
  classical
  have he : allowed (prefixSet π ((rank π a).val + 1)) := by
    rw [prefixSet_succ_rank]
    exact hins _ hπ
  have hle : (rank π a).val + 1 ≤ stopIndex allowed π :=
    Nat.le_findGreatest (by have := (rank π a).isLt; omega) he
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

noncomputable def stopFiber (allowed : Finset V → Prop) (a : V) (S : Finset V) :
    Finset (Perm V) := by
  classical
  exact univ.filter (fun π => allowed (beforeSet π a) ∧ stopSet allowed π = S)

theorem stopFiber_reorder (allowed : Finset V → Prop) (h0 : allowed ∅)
    (hdown : ∀ P Q, P ⊆ Q → allowed Q → allowed P) (a : V)
    (S : Finset V) (ha : a ∈ S) (σ : Perm S) (π : Perm V) :
    π * Perm.ofSubtype σ ∈ stopFiber allowed a S ↔ π ∈ stopFiber allowed a S := by
  classical
  have hforward : ∀ ρ : Perm V, ρ ∈ stopFiber allowed a S →
      ∀ τ : Perm S, ρ * Perm.ofSubtype τ ∈ stopFiber allowed a S := by
    intro ρ hρ τ
    have hρS := (mem_filter.mp hρ).2.2
    have hnew := stopSet_mul_ofSubtype allowed h0 ρ S hρS.symm τ
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, hnew⟩
    apply hdown _ S
    · have ha' : a ∈ stopSet allowed (ρ * Perm.ofSubtype τ) := by rwa [hnew]
      have hh := beforeSet_subset_prefix ha'
      change beforeSet (ρ * Perm.ofSubtype τ) a ⊆ stopSet allowed (ρ * Perm.ofSubtype τ) at hh
      rwa [hnew] at hh
    · rw [← hρS]
      exact stopSet_allowed allowed h0 ρ
  constructor
  · intro h
    have hh := hforward (π * Perm.ofSubtype σ) h σ⁻¹
    simpa only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] using hh
  · exact fun h => hforward π h σ

theorem stopFiber_swap (allowed : Finset V → Prop) (h0 : allowed ∅)
    (hdown : ∀ P Q, P ⊆ Q → allowed Q → allowed P) (a : V)
    (S : Finset V) (ha : a ∈ S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (π : Perm V) :
    π * swap x y ∈ stopFiber allowed a S ↔ π ∈ stopFiber allowed a S := by
  classical
  have hf : ∀ ρ : Perm V, ρ ∈ stopFiber allowed a S → ρ * swap x y ∈ stopFiber allowed a S := by
    intro ρ hρ
    have hρS := (mem_filter.mp hρ).2.2
    have hstop := stopSet_mul_swap allowed h0 ρ (hρS ▸ hx) (hρS ▸ hy)
    have hnew : stopSet allowed (ρ * swap x y) = S := hstop.trans hρS
    have ha' : a ∈ stopSet allowed (ρ * swap x y) := by rwa [hnew]
    have hsub := beforeSet_subset_prefix ha'
    change beforeSet (ρ * swap x y) a ⊆ stopSet allowed (ρ * swap x y) at hsub
    rw [hnew] at hsub
    exact mem_filter.mpr ⟨mem_univ _, hdown _ S hsub (hρS ▸ stopSet_allowed allowed h0 ρ), hnew⟩
  constructor
  · intro h
    simpa only [mul_assoc, swap_mul_self, mul_one] using hf (π * swap x y) h
  · exact hf π

end StoppedPrefix

end TightTreeCounting
