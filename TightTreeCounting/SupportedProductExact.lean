module

public import TightTreeCounting.SupportedRestriction
public import TightTreeCounting.SupportedProduct

/-! Exact product identities for embeddings glued along a common root edge. -/

@[expose] public section

namespace TightTreeCounting

open Finset

variable {V W : Type*} [Fintype V] [Fintype W] [decV : DecidableEq V] [decW : DecidableEq W] {r : ℕ}

set_option maxHeartbeats 2000000

theorem supportedCoeff_le_product (E F : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hrE : univ.map root ∈ E) (hrF : univ.map root ∈ F)
    (hi : edgeVertices E ∩ edgeVertices F = univ.map root) (u : RootState H) (S : Finset W) :
    supportedCoeff (E ∪ F) H root (mem_union_left F hrE) u S ≤
      coeffProduct (supportedCoeff E H root hrE u) (supportedCoeff F H root hrF u) S := by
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
  have hθ : ∀ θ : Δ, rootOfSupported (E ∪ F) H root (mem_union_left F hrE) θ.val = u ∧
      supportedInternal (E ∪ F) H root (mem_union_left F hrE) θ.val = S := by
    intro θ
    have hh := θ.property
    simpa only [Δ, mem_filter, mem_univ, true_and] using hh
  let c := fun θ : Δ => restrictRootPair E F H root hrE hrF u hi θ.val (hθ θ).1
  let m : Δ → Γ := fun θ => by
    refine ⟨(c θ).val, ?_⟩
    simp only [Γ, compatiblePairs, mem_filter, mem_univ, true_and]
    refine ⟨(c θ).property.1, (c θ).property.2.1, (c θ).property.2.2, ?_⟩
    exact (restrictRootPair_internal E F H root hrE hrF u hi θ.val (hθ θ).1).trans (hθ θ).2
  have hm : Function.Injective m := by
    intro θ ψ he
    have hp : c θ = c ψ := Subtype.ext (congrArg (fun x : Γ => x.val) he)
    apply Subtype.ext
    calc
      θ.val = glueRootPair E F H root hrE hrF u hi (c θ) :=
        (glue_restrictRootPair E F H root hrE hrF u hi θ.val (hθ θ).1).symm
      _ = glueRootPair E F H root hrE hrF u hi (c ψ) := congrArg _ hp
      _ = ψ.val := glue_restrictRootPair E F H root hrE hrF u hi ψ.val (hθ ψ).1
  have hcard : Δ.card ≤ Γ.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective m hm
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

/-- Root-edge gluing preserves coefficient multiplicities exactly. -/
theorem supportedCoeff_product_eq (E F : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hrE : univ.map root ∈ E) (hrF : univ.map root ∈ F)
    (hi : edgeVertices E ∩ edgeVertices F = univ.map root) (u : RootState H) :
    coeffProduct (supportedCoeff E H root hrE u) (supportedCoeff F H root hrF u) =
      supportedCoeff (E ∪ F) H root (mem_union_left F hrE) u := by
  funext S
  exact le_antisymm (supportedCoeff_product_le E F H root hrE hrF hi u S)
    (supportedCoeff_le_product E F H root hrE hrF hi u S)

end TightTreeCounting
