module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic
public import Mathlib.Basic.Real.Basic

/-! Real coefficient tables for a commutative square-zero algebra. -/

@[expose] public section

namespace TightTreeCounting.RealModel

open Finset

section Coefficients

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Coeff := Finset V → ℝ

def Homogeneous (k : ℕ) (F : Coeff (V := V)) : Prop :=
  ∀ S, S.card ≠ k → F S = 0

def localValue (F : Coeff (V := V)) (P : Finset V) : ℝ :=
  ∑ S ∈ P.powerset, F S

def coeffUnit : Coeff (V := V) := fun S => if S = ∅ then 1 else 0

def coeffProduct (F G : Coeff (V := V)) (S : Finset V) : ℝ :=
  ∑ A : Finset V, ∑ B : Finset V,
    if Disjoint A B then if A ∪ B = S then F A * G B else 0 else 0

omit [Fintype V] [DecidableEq V] in
theorem localValue_mono (F : Coeff (V := V)) (hF : ∀ S, 0 ≤ F S) : Monotone (localValue F) := by
  intro P Q hPQ
  exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr hPQ) (fun S _ _ => hF S)

omit [Fintype V] [DecidableEq V] in
theorem localValue_sum (F G : Coeff (V := V)) (P : Finset V) :
    localValue (fun S => F S + G S) P = localValue F P + localValue G P := by
  exact sum_add_distrib

omit [Fintype V] in
@[simp] theorem localValue_unit (P : Finset V) : localValue coeffUnit P = 1 := by
  simp [localValue, coeffUnit]

omit [Fintype V] in
theorem homogeneous_unit : Homogeneous 0 (coeffUnit (V := V)) := by
  intro S hS
  simp [coeffUnit, show S ≠ ∅ from fun h => hS (by simp [h])]

theorem sum_powerset_eq_sum_ite (F : Coeff (V := V)) (P : Finset V) :
    localValue F P = ∑ S : Finset V, if S ⊆ P then F S else 0 := by
  have he : P.powerset = univ.filter (fun S : Finset V => S ⊆ P) := by ext S; simp
  rw [localValue, he, sum_filter]

/-- E1: expanding a local product retains precisely the disjoint supports. -/
theorem localValue_product (F G : Coeff (V := V)) (P : Finset V) :
    localValue (coeffProduct F G) P =
      ∑ A ∈ P.powerset, ∑ B ∈ P.powerset,
        if Disjoint A B then F A * G B else 0 := by
  unfold localValue coeffProduct
  rw [sum_comm]
  conv_lhs => arg 2; ext A; rw [sum_comm]
  have he : ∀ A B : Finset V,
      (∑ S ∈ P.powerset,
        if Disjoint A B then if A ∪ B = S then F A * G B else 0 else 0) =
      if A ⊆ P then if B ⊆ P then if Disjoint A B then F A * G B else 0 else 0 else 0 := by
    intro A B
    by_cases hAB : Disjoint A B
    · simp [hAB, union_subset_iff, ite_and]
    · simp [hAB]
  simp_rw [he]
  have hpow : P.powerset = univ.filter (fun S : Finset V => S ⊆ P) := by ext S; simp
  rw [hpow, sum_filter]
  apply sum_congr rfl
  intro A hA
  rw [sum_filter]
  by_cases hAP : A ⊆ P <;> simp [hAP]

theorem homogeneous_product {a b : ℕ} {F G : Coeff (V := V)}
    (hF : Homogeneous a F) (hG : Homogeneous b G) :
    Homogeneous (a + b) (coeffProduct F G) := by
  intro S hS
  unfold coeffProduct
  apply sum_eq_zero
  intro A hA
  apply sum_eq_zero
  intro B hB
  split_ifs with hdis huni
  · by_cases hFa : A.card = a
    · have hGb : B.card ≠ b := by
        intro hGb
        apply hS
        rw [← huni, card_union_of_disjoint hdis, hFa, hGb]
      rw [hG B hGb, mul_zero]
    · rw [hF A hFa, zero_mul]
  · rfl
  · rfl

/-- The local root-transfer operator in one projection fibre. -/
def coeffTransfer (N : Finset V) (F : V → Coeff (V := V)) (S : Finset V) : ℝ :=
  ∑ b ∈ S ∩ N, F b (S.erase b)

omit [Fintype V] in
theorem homogeneous_transfer {k : ℕ} (N : Finset V) (F : V → Coeff (V := V))
    (hF : ∀ b ∈ N, Homogeneous k (F b)) :
    Homogeneous (k + 1) (coeffTransfer N F) := by
  intro S hS
  apply sum_eq_zero
  intro b hb
  have hbS := (mem_inter.mp hb).1
  have hbN := (mem_inter.mp hb).2
  apply hF b hbN (S.erase b)
  intro he
  apply hS
  rw [← card_erase_add_one hbS, he]

omit [Fintype V] in
/-- E2, proved by the bijection `(S,b) ↔ (b,S.erase b)`. -/
theorem localValue_transfer (N : Finset V) (F : V → Coeff (V := V)) (P : Finset V) :
    localValue (coeffTransfer N F) P = ∑ b ∈ P ∩ N, localValue (F b) (P.erase b) := by
  unfold localValue coeffTransfer
  rw [sum_sigma', sum_sigma']
  apply sum_bij (fun p _ => (⟨p.2, p.1.erase p.2⟩ : Sigma (fun _ : V => Finset V)))
  · intro p hp
    simp only [mem_sigma, mem_powerset, mem_inter] at hp ⊢
    exact ⟨⟨hp.1 hp.2.1, hp.2.2⟩, erase_subset_erase _ hp.1⟩
  · intro p hp q hq he
    simp only [mem_sigma, mem_powerset, mem_inter] at hp hq
    have hb : p.2 = q.2 := congrArg Sigma.fst he
    have hS : p.1.erase p.2 = q.1.erase q.2 :=
      congrArg (fun t : Sigma (fun _ : V => Finset V) => t.2) he
    have hST : p.1 = q.1 := by
      calc
        p.1 = insert p.2 (p.1.erase p.2) := (insert_erase hp.2.1).symm
        _ = insert q.2 (q.1.erase q.2) := by rw [hS, hb]
        _ = q.1 := insert_erase hq.2.1
    cases p
    cases q
    simp_all
  · intro q hq
    simp only [mem_sigma, mem_powerset, mem_inter] at hq
    have hb : q.1 ∉ q.2 := fun h => (mem_erase.mp (hq.2 h)).1 rfl
    refine ⟨⟨insert q.1 q.2, q.1⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_powerset, mem_inter, mem_insert, true_or, true_and]
      exact ⟨insert_subset hq.1.1 (subset_trans hq.2 (erase_subset _ _)), hq.1.2⟩
    · simp [hb]
  · intro p hp
    rfl


theorem localValue_nonneg (F : Coeff (V := V)) (hF : ∀ S, 0 ≤ F S) (P : Finset V) :
    0 ≤ localValue F P := sum_nonneg (fun S _ => hF S)

theorem coeffProduct_nonneg (F G : Coeff (V := V))
    (hF : ∀ S, 0 ≤ F S) (hG : ∀ S, 0 ≤ G S) (S : Finset V) :
    0 ≤ coeffProduct F G S := by
  apply sum_nonneg
  intro A hA
  apply sum_nonneg
  intro B hB
  split_ifs
  · exact mul_nonneg (hF A) (hG B)
  · exact le_rfl
  · exact le_rfl

theorem coeffTransfer_nonneg (N : Finset V) (F : V → Coeff (V := V))
    (hF : ∀ b S, 0 ≤ F b S) (S : Finset V) : 0 ≤ coeffTransfer N F S :=
  sum_nonneg (fun b _ => hF b (S.erase b))

end Coefficients

end TightTreeCounting.RealModel
