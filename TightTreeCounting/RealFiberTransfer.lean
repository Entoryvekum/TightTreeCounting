module

public import TightTreeCounting.RealTransferAverage
public import TightTreeCounting.RealPruning

/-! Root transfer on an arbitrary finite system of projection fibres. -/

@[expose] public section

namespace TightTreeCounting.RealModel

open Finset Equiv

section FiberTransfer

variable {Q V : Type*} [Fintype Q] [Fintype V] [decQ : DecidableEq Q] [decV : DecidableEq V]
variable (N : Q → Finset V) (F : Q → V → Coeff (V := V))

abbrev FiberSample := Σ c : Q, (N c) × Perm V

noncomputable def fiberValue (ω : FiberSample N) : ℝ :=
  localValue (F ω.1 ω.2.1.val) (beforeSet ω.2.2 ω.2.1.val)

noncomputable def transferValue (ω : FiberSample N) : ℝ :=
  localValue (coeffTransfer (N ω.1) (F ω.1)) (beforeSet ω.2.2 ω.2.1.val)

def sampleFiber (ω : FiberSample N) : Q × Perm V := (ω.1, ω.2.2)

noncomputable def sampleOrder (ω : FiberSample N) : ℕ := (rank ω.2.2 ω.2.1.val).val

omit [Fintype Q] decQ decV in
theorem sampleOrder_injective (x y : FiberSample N)
    (hf : sampleFiber N x = sampleFiber N y) (ho : sampleOrder N x = sampleOrder N y) : x = y := by
  rcases x with ⟨c, a, π⟩
  rcases y with ⟨d, b, ρ⟩
  have hcd : c = d := congrArg Prod.fst hf
  subst d
  have hπρ : π = ρ := congrArg Prod.snd hf
  subst ρ
  have hab : a = b := by
    apply Subtype.ext
    apply rank_injective π
    exact Fin.ext ho
  subst b
  rfl

theorem fiber_predecessor_sum (ω : FiberSample N) :
    (∑ v ∈ univ.filter (fun v : FiberSample N =>
      sampleFiber N ω = sampleFiber N v ∧ sampleOrder N v < sampleOrder N ω), fiberValue N F v) =
    ∑ b ∈ N ω.1, if b ∈ beforeSet ω.2.2 ω.2.1.val then
      localValue (F ω.1 b) (beforeSet ω.2.2 b) else 0 := by
  classical
  let : DecidableEq V := decV
  rcases ω with ⟨c, a, π⟩
  rw [← sum_filter]
  symm
  apply sum_bij (fun b hb => (⟨c, (⟨b, (mem_filter.mp hb).1⟩, π)⟩ : FiberSample N))
  · intro b hb
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨rfl, (mem_filter.mp (mem_filter.mp hb).2).2⟩
  · intro b hb b' hb' he
    exact congrArg (fun v : FiberSample N => v.2.1.val) he
  · intro v hv
    rcases v with ⟨d, b, ρ⟩
    have hh := (mem_filter.mp hv).2
    have hcd : c = d := congrArg Prod.fst hh.1
    subst d
    have hπρ : π = ρ := congrArg Prod.snd hh.1
    subst ρ
    refine ⟨b.val, mem_filter.mpr ⟨b.property, ?_⟩, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, hh.2⟩
  · intro b hb
    rfl

omit decQ in
theorem fiber_transfer_average (k : ℕ) (hF : ∀ c b, b ∈ N c → Homogeneous k (F c b))
    (τ : ℝ) :
    (∑ ω ∈ univ.filter (fun ω : FiberSample N => transferValue N F ω ≤ τ), transferValue N F ω) =
      (k + 1 : ℝ) * (∑ ω ∈ univ.filter (fun ω : FiberSample N => transferValue N F ω ≤ τ),
        ∑ b ∈ N ω.1, if b ∈ beforeSet ω.2.2 ω.2.1.val then
          localValue (F ω.1 b) (beforeSet ω.2.2 b) else 0) := by
  classical
  let : DecidableEq V := decV
  simp only [sum_filter, Fintype.sum_sigma, Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro a ha
  rw [← mul_sum]
  have hh := transfer_average
    (fun P => localValue (coeffTransfer (N c) (F c)) P ≤ τ) a.val (N c) (F c) k (hF c)
  simp only [prefixEvent, empty_subset, true_and, sum_filter] at hh
  convert hh using 1 <;> congr 1

/-- The root-transfer estimate on a complete sublevel set before extension to fractional mass. -/
theorem fiber_transfer_sublevel (k : ℕ)
    (hF : ∀ c b, b ∈ N c → Homogeneous k (F c b))
    (hF0 : ∀ c b S, 0 ≤ F c b S) (τ : ℝ) :
    let D := univ.filter (fun ω : FiberSample N => transferValue N F ω ≤ τ)
    (k + 1 : ℝ) * (∑ q ∈ range (Fintype.card (FiberSample N)),
      realLowerSum (fiberValue N F) (D.card - (q + 1) * Fintype.card (Q × Perm V))) ≤
      ∑ ω ∈ D, transferValue N F ω := by
  classical
  let : DecidableEq V := decV
  let D := univ.filter (fun ω : FiberSample N => transferValue N F ω ≤ τ)
  have hf0 : ∀ ω : FiberSample N, 0 ≤ fiberValue N F ω := by
    intro ω
    exact localValue_nonneg _ (hF0 _ _) _
  have hh := pruning_lowerSum (sampleFiber N) (sampleOrder N) (fiberValue N F) hf0 D
    (sampleOrder_injective N)
  have hm := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ k + 1 by positivity)
  simp_rw [fiber_predecessor_sum N F] at hm
  exact hm.trans_eq (fiber_transfer_average N F k hF τ).symm

end FiberTransfer

end TightTreeCounting.RealModel
