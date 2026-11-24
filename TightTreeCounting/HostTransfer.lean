module

public import TightTreeCounting.RootCoordinates

/-! Coordinate transfer for natural embedding multiplicities. -/

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

section HostTransfer

variable {W : Type*} [Fintype W] [decW : DecidableEq W] {r : ℕ}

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

end HostTransfer

end TightTreeCounting
