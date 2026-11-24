module

public import TightTreeCounting.SupportedGlue

/-! Restriction maps inverse to gluing actual embeddings along a common ordered root. -/

@[expose] public section

namespace TightTreeCounting

open Finset

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {r : ℕ}

theorem edgeVertices_mono {E F : Finset (Finset V)} (hEF : E ⊆ F) : edgeVertices E ⊆ edgeVertices F := by
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_edgeVertices.mp hv
  exact mem_edgeVertices.mpr ⟨e, hEF he, hve⟩

def restrictSupported (E F : Finset (Finset V)) (hEF : E ⊆ F) (H : Hypergraph W r)
    (θ : SupportedEmbedding F H) : SupportedEmbedding E H := by
  refine ⟨restrictInjection (edgeVertices_mono hEF) θ.val, ?_⟩
  intro e he
  have hi : supportedEdgeImage E (restrictInjection (edgeVertices_mono hEF) θ.val) e he =
      supportedEdgeImage F θ.val e (hEF he) := by
    unfold supportedEdgeImage
    congr 1
  rw [hi]
  exact θ.property e (hEF he)

theorem restrictSupported_root (E F : Finset (Finset V)) (hEF : E ⊆ F) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hr : univ.map root ∈ E) (θ : SupportedEmbedding F H) :
    rootOfSupported E H root hr (restrictSupported E F hEF H θ) = rootOfSupported F H root (hEF hr) θ := by
  apply Subtype.ext
  apply Function.Embedding.ext
  intro i
  rfl

theorem restrictSupported_internal_subset (E F : Finset (Finset V)) (hEF : E ⊆ F) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hr : univ.map root ∈ E) (θ : SupportedEmbedding F H) :
    supportedInternal E H root hr (restrictSupported E F hEF H θ) ⊆
      supportedInternal F H root (hEF hr) θ := by
  intro w hw
  obtain ⟨v, hv, hvw⟩ := mem_map.mp hw
  let x : edgeVertices F := ⟨v.val, edgeVertices_mono hEF v.property⟩
  have hx : x.val ∉ univ.map root := by
    intro h
    exact (mem_sdiff.mp hv).2 ((mem_supportedRoot_image E root hr v).mpr h)
  have hh := supportedInternal_mem F H root (hEF hr) θ x hx
  exact hvw ▸ hh

theorem restrictSupported_disjoint (E F : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hrE : univ.map root ∈ E) (hrF : univ.map root ∈ F)
    (hi : edgeVertices E ∩ edgeVertices F = univ.map root) (θ : SupportedEmbedding (E ∪ F) H) :
    Disjoint (supportedInternal E H root hrE (restrictSupported E (E ∪ F) subset_union_left H θ))
      (supportedInternal F H root hrF (restrictSupported F (E ∪ F) subset_union_right H θ)) := by
  apply disjoint_left.mpr
  intro w hwE hwF
  obtain ⟨x, hx, hxw⟩ := mem_map.mp hwE
  obtain ⟨y, hy, hyw⟩ := mem_map.mp hwF
  have hxy : x.val = y.val := by
    have hh := θ.val.injective (hxw.trans hyw.symm)
    exact congrArg (fun v : edgeVertices (E ∪ F) => v.val) hh
  have hxroot : x.val ∈ univ.map root := by
    rw [← hi]
    exact mem_inter.mpr ⟨x.property, hxy ▸ y.property⟩
  exact (mem_sdiff.mp hx).2 ((mem_supportedRoot_image E root hrE x).mpr hxroot)


def restrictRootPair (E F : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hrE : univ.map root ∈ E) (hrF : univ.map root ∈ F)
    (u : RootState H) (hi : edgeVertices E ∩ edgeVertices F = univ.map root)
    (θ : SupportedEmbedding (E ∪ F) H)
    (hθ : rootOfSupported (E ∪ F) H root (mem_union_left F hrE) θ = u) :
    RootCompatiblePair E F H root hrE hrF u :=
  ⟨(restrictSupported E (E ∪ F) subset_union_left H θ,
    restrictSupported F (E ∪ F) subset_union_right H θ),
    (restrictSupported_root E (E ∪ F) subset_union_left H root hrE θ).trans hθ,
    (restrictSupported_root F (E ∪ F) subset_union_right H root hrF θ).trans hθ,
    restrictSupported_disjoint E F H root hrE hrF hi θ⟩

theorem glue_restrictRootPair (E F : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hrE : univ.map root ∈ E) (hrF : univ.map root ∈ F)
    (u : RootState H) (hi : edgeVertices E ∩ edgeVertices F = univ.map root)
    (θ : SupportedEmbedding (E ∪ F) H)
    (hθ : rootOfSupported (E ∪ F) H root (mem_union_left F hrE) θ = u) :
    glueRootPair E F H root hrE hrF u hi (restrictRootPair E F H root hrE hrF u hi θ hθ) = θ := by
  let p := restrictRootPair E F H root hrE hrF u hi θ hθ
  apply Subtype.ext
  apply Function.Embedding.ext
  intro v
  obtain ⟨e, he, hve⟩ := mem_edgeVertices.mp v.property
  rcases mem_union.mp he with heE | heF
  · have hv : v.val ∈ edgeVertices E := edge_subset_vertices heE hve
    exact glueSupported_left E F H root hrE hrF u p.val.1 p.val.2 p.property.1 p.property.2.1 hi p.property.2.2 v hv
  · have hv : v.val ∈ edgeVertices F := edge_subset_vertices heF hve
    exact glueSupported_right E F H root hrE hrF u p.val.1 p.val.2 p.property.1 p.property.2.1 hi p.property.2.2 v hv

theorem restrictRootPair_internal (E F : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hrE : univ.map root ∈ E) (hrF : univ.map root ∈ F)
    (u : RootState H) (hi : edgeVertices E ∩ edgeVertices F = univ.map root)
    (θ : SupportedEmbedding (E ∪ F) H)
    (hθ : rootOfSupported (E ∪ F) H root (mem_union_left F hrE) θ = u) :
    let p := restrictRootPair E F H root hrE hrF u hi θ hθ
    supportedInternal E H root hrE p.val.1 ∪ supportedInternal F H root hrF p.val.2 =
      supportedInternal (E ∪ F) H root (mem_union_left F hrE) θ := by
  let p := restrictRootPair E F H root hrE hrF u hi θ hθ
  have hh := glueSupported_internal E F H root hrE hrF u p.val.1 p.val.2
    p.property.1 p.property.2.1 hi p.property.2.2
  change supportedInternal (E ∪ F) H root (mem_union_left F hrE)
    (glueRootPair E F H root hrE hrF u hi p) = _ at hh
  rw [glue_restrictRootPair] at hh
  exact hh.symm

end TightTreeCounting
