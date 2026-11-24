module

public import TightTreeCounting.RestrictedPermutations

/-! The binomial relative-order factor, proved by removing a last element recursively. -/

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

section SplitCount

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev SplitBefore (π : Perm V) (A B : Finset V) (a : V) : Prop :=
  A ⊆ beforeSet π a ∧ ∀ b ∈ B, rank π a < rank π b

noncomputable def splitEvent (E : Finset (Perm V)) (A B : Finset V) (a : V) :
    Finset (Perm V) := E.filter (fun π => SplitBefore π A B a)

theorem isLast_mul_swap_fixed (π : Perm V) (S : Finset V) {a x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (hax : a ≠ x) (hay : a ≠ y) :
    IsLast (π * swap x y) S a ↔ IsLast π S a := by
  constructor
  · intro h v hv
    have hh := h (swap x y v) ((swap_mem_iff hx hy v).mpr hv)
    simpa only [rank, Perm.mul_apply, swap_apply_self, swap_apply_of_ne_of_ne hax hay] using hh
  · intro h v hv
    have hh := h (swap x y v) ((swap_mem_iff hx hy v).mpr hv)
    simpa only [rank, Perm.mul_apply, swap_apply_of_ne_of_ne hax hay] using hh

theorem splitBefore_mul_swap (π : Perm V) (A B : Finset V) (a : V)
    (hAB : Disjoint A B) (ha : a ∉ B) {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    SplitBefore (π * swap x y) A B a ↔ SplitBefore π A B a := by
  have hax : a ≠ x := fun h => ha (h ▸ hx)
  have hay : a ≠ y := fun h => ha (h ▸ hy)
  have hforward : ∀ ρ : Perm V, SplitBefore (ρ * swap x y) A B a → SplitBefore ρ A B a := by
    intro ρ h
    constructor
    · intro v hv
      have hvB : v ∉ B := fun hv' => disjoint_left.mp hAB hv hv'
      have hvx : v ≠ x := fun he => hvB (he ▸ hx)
      have hvy : v ≠ y := fun he => hvB (he ▸ hy)
      have hh := (mem_filter.mp (h.1 hv)).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      simpa only [rank, Perm.mul_apply, swap_apply_of_ne_of_ne hvx hvy,
        swap_apply_of_ne_of_ne hax hay] using hh
    · intro v hv
      have hh := h.2 (swap x y v) ((swap_mem_iff hx hy v).mpr hv)
      simpa only [rank, Perm.mul_apply, swap_apply_self, swap_apply_of_ne_of_ne hax hay] using hh
  constructor
  · exact hforward π
  · intro h
    have hh : SplitBefore ((π * swap x y) * swap x y) A B a := by
      simpa only [mul_assoc, swap_mul_self, mul_one] using h
    exact hforward (π * swap x y) hh

theorem split_last_iff (π : Perm V) (A B : Finset V) (a b : V)
    (hπ : SplitBefore π A B a) (hb : b ∈ B) :
    IsLast π B b ↔ IsLast π (insert a (A ∪ B)) b := by
  constructor
  · intro h v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact (hπ.2 b hb).le
    rcases mem_union.mp hv with hv | hv
    · exact (lt_trans (mem_filter.mp (hπ.1 hv)).2 (hπ.2 b hb)).le
    · exact h v hv
  · intro h v hv
    exact h v (mem_insert_of_mem (mem_union_right A hv))

/-- The binomial factor in P-exact, valid inside any event invariant under support swaps. -/
theorem split_count (A B : Finset V) (a : V) (E : Finset (Perm V))
    (hAB : Disjoint A B) (haA : a ∉ A) (haB : a ∉ B)
    (hinv : ∀ x ∈ insert a (A ∪ B), ∀ y ∈ insert a (A ∪ B), ∀ π : Perm V,
      π * swap x y ∈ E ↔ π ∈ E) :
    (A.card + B.card).choose A.card * (splitEvent E A B a).card =
      restrictedLastCount E (insert a (A ∪ B)) a := by
  classical
  induction B using Finset.induction_on generalizing E with
  | empty =>
    simp [splitEvent, restrictedLastCount, SplitBefore, subset_before_iff haA]
  | @insert b B hb ih =>
    let T := insert a (A ∪ insert b B)
    let T' := insert a (A ∪ B)
    let E' := E.filter (fun π => IsLast π T b)
    let Z := splitEvent E A (insert b B) a
    have hAB' : Disjoint A B := hAB.mono_right (subset_insert b B)
    have haB' : a ∉ B := fun h => haB (mem_insert_of_mem h)
    have hba : b ≠ a := by intro h; exact haB (h ▸ mem_insert_self b B)
    have hbA : b ∉ A := fun h => disjoint_left.mp hAB h (mem_insert_self b B)
    have hbT' : b ∉ T' := by simp [T', hba, hbA, hb]
    have hsub : T' ⊆ T := by
      intro v hv
      simp only [T', mem_insert, mem_union] at hv
      rcases hv with rfl | hv | hv
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_left _ hv)
      · exact mem_insert_of_mem (mem_union_right _ (mem_insert_of_mem hv))
    have hiE : ∀ x ∈ T', ∀ y ∈ T', ∀ π : Perm V, π * swap x y ∈ E' ↔ π ∈ E' := by
      intro x hx y hy π
      have hbx : b ≠ x := fun h => hbT' (h ▸ hx)
      have hby : b ≠ y := fun h => hbT' (h ▸ hy)
      simp only [E', mem_filter, hinv x (hsub hx) y (hsub hy) π,
        isLast_mul_swap_fixed π T (hsub hx) (hsub hy) hbx hby]
    have hih := ih E' hAB' haB' hiE
    have hTcard : T'.card = A.card + B.card + 1 := by
      dsimp [T']
      rw [card_insert_of_notMem (by simp [haA, haB']), card_union_of_disjoint hAB']
    have hrec := card_mul_restrictedLastCount (E := E') (S := T') (a := a)
      (mem_insert_self _ _) hiE
    have hiZ : ∀ x ∈ insert b B, ∀ y ∈ insert b B, ∀ π : Perm V,
        π * swap x y ∈ Z ↔ π ∈ Z := by
      intro x hx y hy π
      have hxT : x ∈ T := mem_insert_of_mem (mem_union_right _ hx)
      have hyT : y ∈ T := mem_insert_of_mem (mem_union_right _ hy)
      simp only [Z, splitEvent, mem_filter, hinv x hxT y hyT π,
        splitBefore_mul_swap π A (insert b B) a hAB haB hx hy]
    have hfac := card_mul_restrictedLastCount (E := Z) (S := insert b B) (a := b)
      (mem_insert_self _ _) hiZ
    have hevents : splitEvent E' A B a = Z.filter (fun π => IsLast π (insert b B) b) := by
      ext π
      simp only [splitEvent, E', Z, mem_filter]
      constructor
      · rintro ⟨⟨hπ, hlast⟩, hsplit⟩
        have hab : rank π a < rank π b := by
          apply lt_of_le_of_ne (hlast a (mem_insert_self _ _))
          intro h
          exact hba (rank_injective π h.symm)
        refine ⟨⟨hπ, hsplit.1, ?_⟩, ?_⟩
        · intro v hv
          rcases mem_insert.mp hv with rfl | hv
          · exact hab
          · exact hsplit.2 v hv
        · intro v hv
          exact hlast v (mem_insert_of_mem (mem_union_right _ hv))
      · rintro ⟨⟨hπ, hsplit⟩, hlast⟩
        have hlastT := (split_last_iff π A (insert b B) a b hsplit (mem_insert_self _ _)).mp hlast
        exact ⟨⟨hπ, hlastT⟩, hsplit.1, fun v hv => hsplit.2 v (mem_insert_of_mem hv)⟩
    have hc : (A.card + (B.card + 1)).choose A.card * (B.card + 1) =
        (A.card + B.card + 1) * (A.card + B.card).choose A.card := by
      have hh := Nat.choose_mul_succ_eq (A.card + B.card) A.card
      rw [show A.card + B.card + 1 - A.card = B.card + 1 by omega] at hh
      simpa only [Nat.add_assoc, Nat.mul_comm] using hh.symm
    have hroot := restrictedLastCount_eq (E := E) (S := T)
      (a := a) (b := b) (mem_insert_self _ _)
      (mem_insert_of_mem (mem_union_right _ (mem_insert_self _ _)))
      (hinv a (mem_insert_self _ _) b (mem_insert_of_mem (mem_union_right _ (mem_insert_self _ _))))
    rw [card_insert_of_notMem hb] at hfac ⊢
    change (A.card + (B.card + 1)).choose A.card * Z.card = restrictedLastCount E T a
    have hf : (B.card + 1) * (splitEvent E' A B a).card = Z.card := by
      rw [hevents]
      exact hfac
    calc
      _ = (A.card + (B.card + 1)).choose A.card *
          ((B.card + 1) * (splitEvent E' A B a).card) := by rw [hf]
      _ = (A.card + B.card + 1) *
          ((A.card + B.card).choose A.card * (splitEvent E' A B a).card) := by
        rw [← Nat.mul_assoc, hc, Nat.mul_assoc]
      _ = T'.card * restrictedLastCount E' T' a := by rw [hTcard, hih]
      _ = E'.card := hrec
      _ = restrictedLastCount E T a := hroot.symm

end SplitCount

end TightTreeCounting
