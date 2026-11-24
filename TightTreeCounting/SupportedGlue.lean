module

public import TightTreeCounting.SupportedEmbeddings
public import TightTreeCounting.FiniteEmbeddingGlue

/-! Gluing actual injective embeddings of two edge families along their common root. -/

@[expose] public section

namespace TightTreeCounting

open Finset

section SupportedGlue

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {r : ℕ}

theorem supported_agree (E F : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hrE : univ.map root ∈ E) (hrF : univ.map root ∈ F)
    (u : RootState H) (φ : SupportedEmbedding E H) (ψ : SupportedEmbedding F H)
    (hφ : rootOfSupported E H root hrE φ = u) (hψ : rootOfSupported F H root hrF ψ = u)
    (hi : edgeVertices E ∩ edgeVertices F = univ.map root) :
    ∀ x : edgeVertices E, ∀ y : edgeVertices F, x.val = y.val → φ.val x = ψ.val y := by
  intro x y hxy
  have hx : x.val ∈ univ.map root := by
    rw [← hi]
    exact mem_inter.mpr ⟨x.property, hxy.symm ▸ y.property⟩
  obtain ⟨i, hi, hix⟩ := mem_map.mp hx
  have he : supportedRoot E root hrE i = x := Subtype.ext hix
  have hf : supportedRoot F root hrF i = y := Subtype.ext (hix.trans hxy)
  rw [← he, ← hf, rootOfSupported_apply E H root hrE φ u hφ,
    rootOfSupported_apply F H root hrF ψ u hψ]

theorem supported_cross (E F : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hrE : univ.map root ∈ E) (hrF : univ.map root ∈ F)
    (u : RootState H) (φ : SupportedEmbedding E H) (ψ : SupportedEmbedding F H)
    (hφ : rootOfSupported E H root hrE φ = u) (hψ : rootOfSupported F H root hrF ψ = u)
    (hd : Disjoint (supportedInternal E H root hrE φ) (supportedInternal F H root hrF ψ)) :
    ∀ x : edgeVertices E, ∀ y : edgeVertices F, φ.val x = ψ.val y → x.val = y.val := by
  intro x y hxy
  by_cases hx : x.val ∈ univ.map root
  · obtain ⟨i, hi, hix⟩ := mem_map.mp hx
    have he : supportedRoot E root hrE i = x := Subtype.ext hix
    have hv : ψ.val (supportedRoot F root hrF i) = ψ.val y := by
      rw [rootOfSupported_apply F H root hrF ψ u hψ, ← hxy, ← he,
        rootOfSupported_apply E H root hrE φ u hφ]
    exact hix.symm.trans (congrArg Subtype.val (ψ.val.injective hv))
  by_cases hy : y.val ∈ univ.map root
  · obtain ⟨i, hi, hiy⟩ := mem_map.mp hy
    have hf : supportedRoot F root hrF i = y := Subtype.ext hiy
    have hv : φ.val x = φ.val (supportedRoot E root hrE i) := by
      rw [rootOfSupported_apply E H root hrE φ u hφ, hxy, ← hf,
        rootOfSupported_apply F H root hrF ψ u hψ]
    exact (congrArg Subtype.val (φ.val.injective hv)).trans hiy
  · have hmE := supportedInternal_mem E H root hrE φ x hx
    have hmF := supportedInternal_mem F H root hrF ψ y hy
    rw [← hxy] at hmF
    exact (disjoint_left.mp hd hmE hmF).elim

def glueSupportedMap (E F : Finset (Finset V)) (φ : edgeVertices E ↪ W) (ψ : edgeVertices F ↪ W)
    (hcross : ∀ x : edgeVertices E, ∀ y : edgeVertices F, φ x = ψ y → x.val = y.val) :
    edgeVertices (E ∪ F) ↪ W where
  toFun v := unionInjection (edgeVertices E) (edgeVertices F) φ ψ hcross
    ⟨v.val, by rw [← edgeVertices_union]; exact v.property⟩
  inj' := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun v : ↥(edgeVertices E ∪ edgeVertices F) => v.val)
      ((unionInjection _ _ φ ψ hcross).injective h)

theorem glueSupportedMap_left (E F : Finset (Finset V)) (φ : edgeVertices E ↪ W) (ψ : edgeVertices F ↪ W)
    (hcross : ∀ x : edgeVertices E, ∀ y : edgeVertices F, φ x = ψ y → x.val = y.val)
    (v : edgeVertices (E ∪ F)) (hv : v.val ∈ edgeVertices E) :
    glueSupportedMap E F φ ψ hcross v = φ ⟨v.val, hv⟩ := by
  change (if hx : v.val ∈ edgeVertices E then φ ⟨v.val, hx⟩ else _) = φ ⟨v.val, hv⟩
  rw [dite_eq_left hv]

theorem glueSupportedMap_right (E F : Finset (Finset V)) (φ : edgeVertices E ↪ W) (ψ : edgeVertices F ↪ W)
    (hcross : ∀ x : edgeVertices E, ∀ y : edgeVertices F, φ x = ψ y → x.val = y.val)
    (hagree : ∀ x : edgeVertices E, ∀ y : edgeVertices F, x.val = y.val → φ x = ψ y)
    (v : edgeVertices (E ∪ F)) (hv : v.val ∈ edgeVertices F) :
    glueSupportedMap E F φ ψ hcross v = ψ ⟨v.val, hv⟩ := by
  change (if hx : v.val ∈ edgeVertices E then φ ⟨v.val, hx⟩ else _) = ψ ⟨v.val, hv⟩
  split_ifs with hx
  · exact hagree _ _ rfl
  · rfl

theorem glueSupportedMap_injective (E F : Finset (Finset V))
    (φ φ' : edgeVertices E ↪ W) (ψ ψ' : edgeVertices F ↪ W)
    (hc : ∀ x : edgeVertices E, ∀ y : edgeVertices F, φ x = ψ y → x.val = y.val)
    (hc' : ∀ x : edgeVertices E, ∀ y : edgeVertices F, φ' x = ψ' y → x.val = y.val)
    (ha : ∀ x : edgeVertices E, ∀ y : edgeVertices F, x.val = y.val → φ x = ψ y)
    (ha' : ∀ x : edgeVertices E, ∀ y : edgeVertices F, x.val = y.val → φ' x = ψ' y)
    (he : glueSupportedMap E F φ ψ hc = glueSupportedMap E F φ' ψ' hc') :
    φ = φ' ∧ ψ = ψ' := by
  constructor
  · apply Function.Embedding.ext
    intro v
    let v' : edgeVertices (E ∪ F) := ⟨v.val, by
      rw [edgeVertices_union]; exact mem_union_left _ v.property⟩
    calc
      φ v = glueSupportedMap E F φ ψ hc v' := (glueSupportedMap_left E F φ ψ hc v' v.property).symm
      _ = glueSupportedMap E F φ' ψ' hc' v' := congrArg (fun f : edgeVertices (E ∪ F) ↪ W => f v') he
      _ = φ' v := glueSupportedMap_left E F φ' ψ' hc' v' v.property
  · apply Function.Embedding.ext
    intro v
    let v' : edgeVertices (E ∪ F) := ⟨v.val, by
      rw [edgeVertices_union]; exact mem_union_right _ v.property⟩
    calc
      ψ v = glueSupportedMap E F φ ψ hc v' := (glueSupportedMap_right E F φ ψ hc ha v' v.property).symm
      _ = glueSupportedMap E F φ' ψ' hc' v' := congrArg (fun f : edgeVertices (E ∪ F) ↪ W => f v') he
      _ = ψ' v := glueSupportedMap_right E F φ' ψ' hc' ha' v' v.property

def glueSupported (E F : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hrE : univ.map root ∈ E) (hrF : univ.map root ∈ F)
    (u : RootState H) (φ : SupportedEmbedding E H) (ψ : SupportedEmbedding F H)
    (hφ : rootOfSupported E H root hrE φ = u) (hψ : rootOfSupported F H root hrF ψ = u)
    (hi : edgeVertices E ∩ edgeVertices F = univ.map root)
    (hd : Disjoint (supportedInternal E H root hrE φ) (supportedInternal F H root hrF ψ)) :
    SupportedEmbedding (E ∪ F) H := by
  let hcross := supported_cross E F H root hrE hrF u φ ψ hφ hψ hd
  let hagree := supported_agree E F H root hrE hrF u φ ψ hφ hψ hi
  refine ⟨glueSupportedMap E F φ.val ψ.val hcross, ?_⟩
  intro e he
  rcases mem_union.mp he with heE | heF
  · have heq : supportedEdgeImage (E ∪ F) (glueSupportedMap E F φ.val ψ.val hcross) e he =
        supportedEdgeImage E φ.val e heE := by
      unfold supportedEdgeImage
      apply congrArg (fun f : e ↪ W => univ.map f)
      apply Function.Embedding.ext
      intro v
      exact glueSupportedMap_left E F φ.val ψ.val hcross _ (edge_subset_vertices heE v.property)
    rw [heq]
    exact φ.property e heE
  · have heq : supportedEdgeImage (E ∪ F) (glueSupportedMap E F φ.val ψ.val hcross) e he =
        supportedEdgeImage F ψ.val e heF := by
      unfold supportedEdgeImage
      apply congrArg (fun f : e ↪ W => univ.map f)
      apply Function.Embedding.ext
      intro v
      exact glueSupportedMap_right E F φ.val ψ.val hcross hagree _ (edge_subset_vertices heF v.property)
    rw [heq]
    exact ψ.property e heF

theorem glueSupported_left (E F : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hrE : univ.map root ∈ E) (hrF : univ.map root ∈ F)
    (u : RootState H) (φ : SupportedEmbedding E H) (ψ : SupportedEmbedding F H)
    (hφ : rootOfSupported E H root hrE φ = u) (hψ : rootOfSupported F H root hrF ψ = u)
    (hi : edgeVertices E ∩ edgeVertices F = univ.map root)
    (hd : Disjoint (supportedInternal E H root hrE φ) (supportedInternal F H root hrF ψ))
    (v : edgeVertices (E ∪ F)) (hv : v.val ∈ edgeVertices E) :
    (glueSupported E F H root hrE hrF u φ ψ hφ hψ hi hd).val v = φ.val ⟨v.val, hv⟩ :=
  glueSupportedMap_left E F φ.val ψ.val (supported_cross E F H root hrE hrF u φ ψ hφ hψ hd) v hv

theorem glueSupported_right (E F : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hrE : univ.map root ∈ E) (hrF : univ.map root ∈ F)
    (u : RootState H) (φ : SupportedEmbedding E H) (ψ : SupportedEmbedding F H)
    (hφ : rootOfSupported E H root hrE φ = u) (hψ : rootOfSupported F H root hrF ψ = u)
    (hi : edgeVertices E ∩ edgeVertices F = univ.map root)
    (hd : Disjoint (supportedInternal E H root hrE φ) (supportedInternal F H root hrF ψ))
    (v : edgeVertices (E ∪ F)) (hv : v.val ∈ edgeVertices F) :
    (glueSupported E F H root hrE hrF u φ ψ hφ hψ hi hd).val v = ψ.val ⟨v.val, hv⟩ :=
  glueSupportedMap_right E F φ.val ψ.val (supported_cross E F H root hrE hrF u φ ψ hφ hψ hd)
    (supported_agree E F H root hrE hrF u φ ψ hφ hψ hi) v hv

theorem glueSupported_root (E F : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hrE : univ.map root ∈ E) (hrF : univ.map root ∈ F)
    (u : RootState H) (φ : SupportedEmbedding E H) (ψ : SupportedEmbedding F H)
    (hφ : rootOfSupported E H root hrE φ = u) (hψ : rootOfSupported F H root hrF ψ = u)
    (hi : edgeVertices E ∩ edgeVertices F = univ.map root)
    (hd : Disjoint (supportedInternal E H root hrE φ) (supportedInternal F H root hrF ψ)) :
    rootOfSupported (E ∪ F) H root (mem_union_left F hrE)
      (glueSupported E F H root hrE hrF u φ ψ hφ hψ hi hd) = u := by
  apply Subtype.ext
  apply Function.Embedding.ext
  intro i
  change (glueSupported E F H root hrE hrF u φ ψ hφ hψ hi hd).val
    (supportedRoot (E ∪ F) root (mem_union_left F hrE) i) = u.val i
  rw [glueSupported_left E F H root hrE hrF u φ ψ hφ hψ hi hd _
    (edge_subset_vertices hrE (mem_map.mpr ⟨i, mem_univ _, rfl⟩))]
  exact rootOfSupported_apply E H root hrE φ u hφ i

theorem glueSupported_internal (E F : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hrE : univ.map root ∈ E) (hrF : univ.map root ∈ F)
    (u : RootState H) (φ : SupportedEmbedding E H) (ψ : SupportedEmbedding F H)
    (hφ : rootOfSupported E H root hrE φ = u) (hψ : rootOfSupported F H root hrF ψ = u)
    (hi : edgeVertices E ∩ edgeVertices F = univ.map root)
    (hd : Disjoint (supportedInternal E H root hrE φ) (supportedInternal F H root hrF ψ)) :
    supportedInternal (E ∪ F) H root (mem_union_left F hrE)
        (glueSupported E F H root hrE hrF u φ ψ hφ hψ hi hd) =
      supportedInternal E H root hrE φ ∪ supportedInternal F H root hrF ψ := by
  let θ := glueSupported E F H root hrE hrF u φ ψ hφ hψ hi hd
  let hr := mem_union_left F hrE
  ext w
  constructor
  · intro hw
    obtain ⟨v, hv, hvw⟩ := mem_map.mp hw
    have hvn : v.val ∉ univ.map root := fun h => (mem_sdiff.mp hv).2
      ((mem_supportedRoot_image (E ∪ F) root hr v).mpr h)
    by_cases hvE : v.val ∈ edgeVertices E
    · have hm := supportedInternal_mem E H root hrE φ ⟨v.val, hvE⟩ hvn
      have he := glueSupported_left E F H root hrE hrF u φ ψ hφ hψ hi hd v hvE
      rw [← he, hvw] at hm
      exact mem_union_left _ hm
    · have hvF : v.val ∈ edgeVertices F := by
        obtain ⟨e, he, hve⟩ := mem_edgeVertices.mp v.property
        rcases mem_union.mp he with he | he
        · exact (hvE (edge_subset_vertices he hve)).elim
        · exact edge_subset_vertices he hve
      have hm := supportedInternal_mem F H root hrF ψ ⟨v.val, hvF⟩ hvn
      have he := glueSupported_right E F H root hrE hrF u φ ψ hφ hψ hi hd v hvF
      rw [← he, hvw] at hm
      exact mem_union_right _ hm
  · intro hw
    rcases mem_union.mp hw with hw | hw
    · obtain ⟨v, hv, hvw⟩ := mem_map.mp hw
      have hvn : v.val ∉ univ.map root := fun h => (mem_sdiff.mp hv).2
        ((mem_supportedRoot_image E root hrE v).mpr h)
      let v' : edgeVertices (E ∪ F) := ⟨v.val, by
        rw [edgeVertices_union]; exact mem_union_left _ v.property⟩
      have hm := supportedInternal_mem (E ∪ F) H root hr θ v' hvn
      have he := glueSupported_left E F H root hrE hrF u φ ψ hφ hψ hi hd v' v.property
      have hv'w : θ.val v' = w := he.trans hvw
      rwa [hv'w] at hm

    · obtain ⟨v, hv, hvw⟩ := mem_map.mp hw
      have hvn : v.val ∉ univ.map root := fun h => (mem_sdiff.mp hv).2
        ((mem_supportedRoot_image F root hrF v).mpr h)
      let v' : edgeVertices (E ∪ F) := ⟨v.val, by
        rw [edgeVertices_union]; exact mem_union_right _ v.property⟩
      have hm := supportedInternal_mem (E ∪ F) H root hr θ v' hvn
      have he := glueSupported_right E F H root hrE hrF u φ ψ hφ hψ hi hd v' v.property
      have hv'w : θ.val v' = w := he.trans hvw
      rwa [hv'w] at hm

abbrev RootCompatiblePair (E F : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hrE : univ.map root ∈ E) (hrF : univ.map root ∈ F) (u : RootState H) :=
  {p : SupportedEmbedding E H × SupportedEmbedding F H //
    rootOfSupported E H root hrE p.1 = u ∧ rootOfSupported F H root hrF p.2 = u ∧
      Disjoint (supportedInternal E H root hrE p.1) (supportedInternal F H root hrF p.2)}

def glueRootPair (E F : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hrE : univ.map root ∈ E) (hrF : univ.map root ∈ F) (u : RootState H)
    (hi : edgeVertices E ∩ edgeVertices F = univ.map root)
    (p : RootCompatiblePair E F H root hrE hrF u) : SupportedEmbedding (E ∪ F) H :=
  glueSupported E F H root hrE hrF u p.val.1 p.val.2 p.property.1 p.property.2.1 hi p.property.2.2

theorem glueRootPair_injective (E F : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hrE : univ.map root ∈ E) (hrF : univ.map root ∈ F) (u : RootState H)
    (hi : edgeVertices E ∩ edgeVertices F = univ.map root) :
    Function.Injective (glueRootPair E F H root hrE hrF u hi) := by
  intro p q he
  have hh := glueSupportedMap_injective E F p.val.1.val q.val.1.val p.val.2.val q.val.2.val
    (supported_cross E F H root hrE hrF u p.val.1 p.val.2 p.property.1 p.property.2.1 p.property.2.2)
    (supported_cross E F H root hrE hrF u q.val.1 q.val.2 q.property.1 q.property.2.1 q.property.2.2)
    (supported_agree E F H root hrE hrF u p.val.1 p.val.2 p.property.1 p.property.2.1 hi)
    (supported_agree E F H root hrE hrF u q.val.1 q.val.2 q.property.1 q.property.2.1 hi)
    (congrArg Subtype.val he)
  apply Subtype.ext
  exact Prod.ext (Subtype.ext hh.1) (Subtype.ext hh.2)
end SupportedGlue

end TightTreeCounting
