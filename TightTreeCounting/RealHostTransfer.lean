module

public import TightTreeCounting.RootCoordinates
public import TightTreeCounting.RealInvariantTransport
public import TightTreeCounting.SampleEquivalence
public import TightTreeCounting.RealStability
public import TightTreeCounting.HostTransfer

/-! Instantiating the abstract transfer theorem on the host hypergraph's coordinate fibres. -/

@[expose] public section

namespace TightTreeCounting.RealModel

open Finset Equiv

section HostTransfer

variable {W : Type*} [Fintype W] [decW : DecidableEq W] {r : ℕ}

noncomputable def coordinateSampleEquiv (H : Hypergraph W (r + 1)) (i : Fin (r + 1)) :
    FiberSample (rootCompletions H) ≃ RootState H × Perm W :=
  (Equiv.sigmaProdDistrib (fun c : RootState (shadowGraph H) => rootCompletions H c) (Perm W)).symm.trans
    ((rootFiberEquiv H i).symm.prodCongr (Equiv.refl _))

@[simp] theorem coordinateSampleEquiv_apply (H : Hypergraph W (r + 1)) (i : Fin (r + 1))
    (c : RootState (shadowGraph H)) (a : rootCompletions H c) (π : Perm W) :
    coordinateSampleEquiv H i ⟨c, (a, π)⟩ = (completedRoot H i c a, π) := rfl

def coordinateFamily (H : Hypergraph W (r + 1)) (i : Fin (r + 1))
    (F : RootState H → Coeff (V := W)) (c : RootState (shadowGraph H)) (b : W) : Coeff (V := W) :=
  if hb : b ∈ rootCompletions H c then F (completedRoot H i c ⟨b, hb⟩) else fun _ => 0

def coordinateTransfer (H : Hypergraph W (r + 1)) (i : Fin (r + 1))
    (F : RootState H → Coeff (V := W)) (u : RootState H) : Coeff (V := W) :=
  coeffTransfer (rootCompletions H (projectedRoot H i u))
    (coordinateFamily H i F (projectedRoot H i u))

theorem coordinateFamily_eval (H : Hypergraph W (r + 1)) (i : Fin (r + 1))
    (F : RootState H → Coeff (V := W)) (c : RootState (shadowGraph H)) (a : rootCompletions H c) :
    coordinateFamily H i F c a.val = F (completedRoot H i c a) := by
  simp only [coordinateFamily, dite_eq_left a.property]

/-- L for the actual ordered host-root state space, with the shadow normalization. -/
theorem host_transfer_invariant (H : Hypergraph W (r + 1)) (i : Fin (r + 1))
    (F : RootState H → Coeff (V := W)) (C : ℝ) (k : ℕ) (hC : 0 < C)
    (hshadow : ((r.factorial * H.shadow.card : ℕ) : ℝ) ≤ C) (hF : ∀ u, Homogeneous k (F u))
    (hF0 : ∀ u S, 0 ≤ F u S)
    (hInv : RealInvariant (C * (Fintype.card W).factorial) k (sampleValue F (fun u => u.val i))) :
    RealInvariant (C * (Fintype.card W).factorial) (k + 1)
      (sampleValue (coordinateTransfer H i F) (fun u => u.val i)) := by
  classical
  let : DecidableEq W := decW
  let N := rootCompletions H
  let K := coordinateFamily H i F
  let e := coordinateSampleEquiv H i
  have hOld : ∀ ω : FiberSample N,
      fiberValue N K ω = sampleValue F (fun u => u.val i) (e ω) := by
    rintro ⟨c, a, π⟩
    have heq : e ⟨c, (a, π)⟩ = (completedRoot H i c a, π) := coordinateSampleEquiv_apply H i c a π
    rw [heq]
    change localValue (coordinateFamily H i F c a.val) (beforeSet π a.val) =
      localValue (F (completedRoot H i c a)) (beforeSet π ((completedRoot H i c a).val i))
    rw [coordinateFamily_eval, completedRoot_pivot]
  have hNew : ∀ ω : FiberSample N,
      transferValue N K ω = sampleValue (coordinateTransfer H i F) (fun u => u.val i) (e ω) := by
    rintro ⟨c, a, π⟩
    have heq : e ⟨c, (a, π)⟩ = (completedRoot H i c a, π) := coordinateSampleEquiv_apply H i c a π
    rw [heq]
    change localValue (coeffTransfer (N c) (K c)) (beforeSet π a.val) =
      localValue (coordinateTransfer H i F (completedRoot H i c a))
        (beforeSet π ((completedRoot H i c a).val i))
    rw [coordinateTransfer, projected_completedRoot, completedRoot_pivot]
  have hBase : (Fintype.card (RootState (shadowGraph H) × Perm W) : ℝ) ≤ C * (Fintype.card W).factorial := by
    rw [Fintype.card_prod, Fintype.card_perm, projection_card, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hshadow (Nat.cast_nonneg _)
  have hK0 : ∀ c b S, 0 ≤ K c b S := by
    intro c b S
    change 0 ≤ coordinateFamily H i F c b S
    unfold coordinateFamily
    split_ifs
    · exact hF0 _ _
    · exact le_rfl
  have hK : ∀ c b, b ∈ N c → Homogeneous k (K c b) := by
    intro c b hb
    change Homogeneous k (coordinateFamily H i F c b)
    rw [coordinateFamily, dite_eq_left hb]
    exact hF _
  have hInvOld := (realInvariant_equiv (fiberValue N K) (sampleValue F (fun u => u.val i)) e hOld
    (C * (Fintype.card W).factorial) k).mpr hInv
  have hh := transfer_realInvariant N K k hK hK0 (C * (Fintype.card W).factorial)
    (mul_pos hC (Nat.cast_pos.mpr (Nat.factorial_pos _))) hBase hInvOld
  exact (realInvariant_equiv (transferValue N K)
    (sampleValue (coordinateTransfer H i F) (fun u => u.val i)) e hNew
    (C * (Fintype.card W).factorial) (k + 1)).mp hh

end HostTransfer

end TightTreeCounting.RealModel
