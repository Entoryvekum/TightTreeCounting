module

public import TightTreeCounting.SupportedGlue
public import TightTreeCounting.CoefficientFibers

/-! The actual embedding coefficient inequality needed to apply the product invariant. -/

@[expose] public section

namespace TightTreeCounting

open Finset

section SupportedProduct

set_option maxHeartbeats 2000000

variable {V W : Type*} [Fintype V] [Fintype W] [decV : DecidableEq V] [decW : DecidableEq W] {r : ℕ}

theorem supportedCoeff_product_le (E F : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hrE : univ.map root ∈ E) (hrF : univ.map root ∈ F)
    (hi : edgeVertices E ∩ edgeVertices F = univ.map root) (u : RootState H) (S : Finset W) :
    coeffProduct (supportedCoeff E H root hrE u) (supportedCoeff F H root hrF u) S ≤
      supportedCoeff (E ∪ F) H root (mem_union_left F hrE) u S := by
  classical
  let : DecidableEq V := decV
  let : DecidableEq W := decW
  let pE := fun φ : SupportedEmbedding E H => rootOfSupported E H root hrE φ = u
  let pF := fun ψ : SupportedEmbedding F H => rootOfSupported F H root hrF ψ = u
  let sE := supportedInternal E H root hrE
  let sF := supportedInternal F H root hrF
  let Γ := compatiblePairs pE pF sE sF S
  let Δ := univ.filter (fun θ : SupportedEmbedding (E ∪ F) H =>
    rootOfSupported (E ∪ F) H root (mem_union_left F hrE) θ = u ∧
      supportedInternal (E ∪ F) H root (mem_union_left F hrE) θ = S)
  let m : Γ → Δ := fun p => by
    have hp : pE p.val.1 ∧ pF p.val.2 ∧ Disjoint (sE p.val.1) (sF p.val.2) ∧
        sE p.val.1 ∪ sF p.val.2 = S := by
      have hh := p.property
      simpa only [Γ, compatiblePairs, mem_filter, mem_univ, true_and] using hh
    let c : RootCompatiblePair E F H root hrE hrF u := ⟨p.val, hp.1, hp.2.1, hp.2.2.1⟩
    refine ⟨glueRootPair E F H root hrE hrF u hi c, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
    · exact glueSupported_root E F H root hrE hrF u p.val.1 p.val.2 hp.1 hp.2.1 hi hp.2.2.1
    · exact (glueSupported_internal E F H root hrE hrF u p.val.1 p.val.2
        hp.1 hp.2.1 hi hp.2.2.1).trans hp.2.2.2
  have hm : Function.Injective m := by
    intro p q he
    have hp : pE p.val.1 ∧ pF p.val.2 ∧ Disjoint (sE p.val.1) (sF p.val.2) ∧
        sE p.val.1 ∪ sF p.val.2 = S := by
      have hh := p.property
      simpa only [Γ, compatiblePairs, mem_filter, mem_univ, true_and] using hh
    have hq : pE q.val.1 ∧ pF q.val.2 ∧ Disjoint (sE q.val.1) (sF q.val.2) ∧
        sE q.val.1 ∪ sF q.val.2 = S := by
      have hh := q.property
      simpa only [Γ, compatiblePairs, mem_filter, mem_univ, true_and] using hh
    let cp : RootCompatiblePair E F H root hrE hrF u := ⟨p.val, hp.1, hp.2.1, hp.2.2.1⟩
    let cq : RootCompatiblePair E F H root hrE hrF u := ⟨q.val, hq.1, hq.2.1, hq.2.2.1⟩
    have he' : glueRootPair E F H root hrE hrF u hi cp = glueRootPair E F H root hrE hrF u hi cq :=
      congrArg (fun x : Δ => x.val) he
    have hc := glueRootPair_injective E F H root hrE hrF u hi he'
    apply Subtype.ext
    exact congrArg (fun x : RootCompatiblePair E F H root hrE hrF u => x.val) hc
  have hcard : Γ.card ≤ Δ.card := by
    have hh := Fintype.card_le_of_injective m hm
    simpa only [Fintype.card_coe] using hh
  have hf : fiberCoeff pE sE = supportedCoeff E H root hrE u := by
    funext A
    unfold fiberCoeff supportedCoeff
    congr 1
    ext φ
    simp only [mem_filter, mem_univ, true_and]
    rfl
  have hg : fiberCoeff pF sF = supportedCoeff F H root hrF u := by
    funext A
    unfold fiberCoeff supportedCoeff
    congr 1
    ext φ
    simp only [mem_filter, mem_univ, true_and]
    rfl
  rw [← hf, ← hg, coeffProduct_fiberCoeff]
  exact hcard

end SupportedProduct

end TightTreeCounting
