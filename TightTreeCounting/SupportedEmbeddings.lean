module

public import TightTreeCounting.RootedStructure
public import TightTreeCounting.RootStates
public import TightTreeCounting.FiniteOrder

/-! Embeddings whose domain is exactly the vertices of a finite edge family. This lets
the recursive factors live in a common ambient vertex type without counting isolated vertices. -/

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

section SupportedEmbeddings

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {r : ℕ}

def edgeIntoVertices (E : Finset (Finset V)) (e : Finset V) (he : e ∈ E) : e ↪ edgeVertices E where
  toFun v := ⟨v.val, edge_subset_vertices he v.property⟩
  inj' := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun v : edgeVertices E => v.val) h

def supportedEdgeImage (E : Finset (Finset V)) (φ : edgeVertices E ↪ W)
    (e : Finset V) (he : e ∈ E) : Finset W :=
  univ.map ((edgeIntoVertices E e he).trans φ)

abbrev SupportedEmbedding (E : Finset (Finset V)) (H : Hypergraph W r) :=
  {φ : edgeVertices E ↪ W // ∀ e (he : e ∈ E), supportedEdgeImage E φ e he ∈ H.edges}

noncomputable def supportedCount (E : Finset (Finset V)) (H : Hypergraph W r) : ℕ :=
  Nat.card (SupportedEmbedding E H)

def supportedRoot (E : Finset (Finset V)) (root : Fin r ↪ V) (hr : univ.map root ∈ E) :
    Fin r ↪ edgeVertices E where
  toFun i := ⟨root i, edge_subset_vertices hr (mem_map.mpr ⟨i, mem_univ _, rfl⟩)⟩
  inj' := fun _ _ h => root.injective (congrArg Subtype.val h)

theorem supportedRoot_image (E : Finset (Finset V)) (root : Fin r ↪ V) (hr : univ.map root ∈ E)
    (φ : edgeVertices E ↪ W) :
    univ.map ((supportedRoot E root hr).trans φ) = supportedEdgeImage E φ (univ.map root) hr := by
  ext w
  constructor
  · intro hw
    obtain ⟨i, hi, hw⟩ := mem_map.mp hw
    exact mem_map.mpr ⟨⟨root i, mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩, mem_univ _, hw⟩
  · intro hw
    obtain ⟨v, hv, hw⟩ := mem_map.mp hw
    obtain ⟨i, hi, hiv⟩ := mem_map.mp v.property
    refine mem_map.mpr ⟨i, mem_univ _, ?_⟩
    have hdom : supportedRoot E root hr i = edgeIntoVertices E (univ.map root) hr v :=
      Subtype.ext hiv
    change φ (supportedRoot E root hr i) = w
    rw [hdom]
    exact hw

def rootOfSupported (E : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hr : univ.map root ∈ E) (φ : SupportedEmbedding E H) : RootState H :=
  ⟨(supportedRoot E root hr).trans φ.val, by
    rw [supportedRoot_image]
    exact φ.property _ hr⟩

def supportedInternal (E : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hr : univ.map root ∈ E) (φ : SupportedEmbedding E H) : Finset W :=
  (univ \ univ.map (supportedRoot E root hr)).map φ.val

theorem mem_supportedRoot_image (E : Finset (Finset V)) (root : Fin r ↪ V)
    (hr : univ.map root ∈ E) (v : edgeVertices E) :
    v ∈ univ.map (supportedRoot E root hr) ↔ v.val ∈ univ.map root := by
  constructor
  · intro h
    obtain ⟨i, hi, hiv⟩ := mem_map.mp h
    exact mem_map.mpr ⟨i, hi, congrArg Subtype.val hiv⟩
  · intro h
    obtain ⟨i, hi, hiv⟩ := mem_map.mp h
    exact mem_map.mpr ⟨i, hi, Subtype.ext hiv⟩

theorem supportedInternal_mem (E : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hr : univ.map root ∈ E) (φ : SupportedEmbedding E H)
    (v : edgeVertices E) (hv : v.val ∉ univ.map root) :
    φ.val v ∈ supportedInternal E H root hr φ := by
  apply mem_map.mpr
  refine ⟨v, mem_sdiff.mpr ⟨mem_univ _, ?_⟩, rfl⟩
  intro h
  exact hv ((mem_supportedRoot_image E root hr v).mp h)

theorem rootOfSupported_apply (E : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hr : univ.map root ∈ E) (φ : SupportedEmbedding E H)
    (u : RootState H) (hu : rootOfSupported E H root hr φ = u) (i : Fin r) :
    φ.val (supportedRoot E root hr i) = u.val i := by
  exact congrArg (fun u : RootState H => u.val i) hu

theorem supportedInternal_card (E : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hr : univ.map root ∈ E) (φ : SupportedEmbedding E H) :
    (supportedInternal E H root hr φ).card = (edgeVertices E).card - r := by
  rw [supportedInternal, card_map, card_sdiff_of_subset (subset_univ _), card_univ,
    Fintype.card_coe, card_map, card_univ, Fintype.card_fin]

noncomputable def supportedCoeff (E : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hr : univ.map root ∈ E) (u : RootState H) (S : Finset W) : ℕ := by
  classical
  exact #{φ : SupportedEmbedding E H |
    rootOfSupported E H root hr φ = u ∧ supportedInternal E H root hr φ = S}

theorem supportedCoeff_homogeneous (E : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hr : univ.map root ∈ E) (u : RootState H) :
    Homogeneous ((edgeVertices E).card - r) (supportedCoeff E H root hr u) := by
  classical
  intro S hS
  unfold supportedCoeff
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro φ hφ hp
  apply hS
  rw [← hp.2, supportedInternal_card]

theorem supportedCoeff_witness (E : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hr : univ.map root ∈ E) (u : RootState H) (S : Finset W)
    (hS : supportedCoeff E H root hr u S ≠ 0) :
    ∃ φ : SupportedEmbedding E H,
      rootOfSupported E H root hr φ = u ∧ supportedInternal E H root hr φ = S := by
  classical
  obtain ⟨φ, hφ⟩ := card_pos.mp (Nat.pos_of_ne_zero hS)
  exact ⟨φ, (mem_filter.mp hφ).2⟩

theorem supportedCoeff_avoids (E : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hr : univ.map root ∈ E) (u : RootState H) (i : Fin r) :
    ∀ S, u.val i ∈ S → supportedCoeff E H root hr u S = 0 := by
  classical
  intro S hi
  by_contra hn
  obtain ⟨φ, hu, hS⟩ := supportedCoeff_witness E H root hr u S hn
  rw [← hS] at hi
  obtain ⟨v, hv, hvi⟩ := mem_map.mp hi
  have hui : u.val i = φ.val (supportedRoot E root hr i) := by rw [← hu]; rfl
  have heq : v = supportedRoot E root hr i := φ.val.injective (hvi.trans hui)
  exact (mem_sdiff.mp hv).2 (mem_map.mpr ⟨i, mem_univ _, heq.symm⟩)

theorem supportedCoeff_total (E : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hr : univ.map root ∈ E) :
    (∑ u : RootState H, ∑ S : Finset W, supportedCoeff E H root hr u S) = supportedCount E H := by
  classical
  unfold supportedCoeff
  calc
    _ = ∑ p : RootState H × Finset W, #{φ : SupportedEmbedding E H |
        (rootOfSupported E H root hr φ, supportedInternal E H root hr φ) = p} := by
      rw [Fintype.sum_prod_type]
      simp only [Prod.mk.injEq]
    _ = Fintype.card (SupportedEmbedding E H) := by
      have hh := sum_card_fiberwise_eq_card_filter (univ : Finset (SupportedEmbedding E H))
        (univ : Finset (RootState H × Finset W))
        (fun φ => (rootOfSupported E H root hr φ, supportedInternal E H root hr φ))
      simpa using hh
    _ = supportedCount E H := Nat.card_eq_fintype_card.symm

theorem supported_perm_count (E : Finset (Finset V)) (H : Hypergraph W r)
    (root : Fin r ↪ V) (hr : univ.map root ∈ E) (i : Fin r) :
    ((edgeVertices E).card - r + 1) *
      lowerSum (sampleValue (supportedCoeff E H root hr) (fun u => u.val i))
        (Fintype.card (RootState H × Perm W)) = (Fintype.card W).factorial * supportedCount E H := by
  classical
  rw [lowerSum_full]
  have hh := rooted_perm_count (supportedCoeff E H root hr) (fun u => u.val i)
    (supportedCoeff_homogeneous E H root hr)
    (fun u S hn hi => hn (supportedCoeff_avoids E H root hr u i S hi))
  rwa [supportedCoeff_total] at hh

end SupportedEmbeddings

end TightTreeCounting
