module

public import TightTreeCounting.RealInvariantTransport
public import TightTreeCounting.SupportedEmbeddings
public import TightTreeCounting.HostTransfer

/-! Casting actual embedding multiplicities into the real square-zero algebra. -/

@[expose] public section

namespace TightTreeCounting.RealModel

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

def ofNatCoeff (F : TightTreeCounting.Coeff (V := V)) : Coeff (V := V) := fun S => (F S : ℝ)

theorem ofNatCoeff_homogeneous (F : TightTreeCounting.Coeff (V := V)) (k : ℕ)
    (hF : TightTreeCounting.Homogeneous k F) : Homogeneous k (ofNatCoeff F) := by
  intro S hS
  simp only [ofNatCoeff, hF S hS, Nat.cast_zero]

@[simp] theorem ofNatCoeff_localValue (F : TightTreeCounting.Coeff (V := V)) (P : Finset V) :
    localValue (ofNatCoeff F) P = (TightTreeCounting.localValue F P : ℝ) := by
  simp only [localValue, TightTreeCounting.localValue, ofNatCoeff, Nat.cast_sum]

theorem ofNatCoeff_product (F G : TightTreeCounting.Coeff (V := V)) :
    coeffProduct (ofNatCoeff F) (ofNatCoeff G) = ofNatCoeff (TightTreeCounting.coeffProduct F G) := by
  funext S
  simp only [coeffProduct, TightTreeCounting.coeffProduct, ofNatCoeff,
    Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_mul]

theorem ofNatCoeff_transfer (N : Finset V) (F : V → TightTreeCounting.Coeff (V := V)) :
    coeffTransfer N (fun b => ofNatCoeff (F b)) = ofNatCoeff (TightTreeCounting.coeffTransfer N F) := by
  funext S
  simp only [coeffTransfer, TightTreeCounting.coeffTransfer, ofNatCoeff, Nat.cast_sum]

theorem ofNatCoeff_sample {R : Type*} [Fintype R] (F : R → TightTreeCounting.Coeff (V := V))
    (pivot : R → V) (ω : R × Perm V) :
    sampleValue (fun u => ofNatCoeff (F u)) pivot ω = (TightTreeCounting.sampleValue F pivot ω : ℝ) :=
  ofNatCoeff_localValue _ _

end TightTreeCounting.RealModel
