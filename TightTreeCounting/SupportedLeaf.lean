module

public import TightTreeCounting.SupportedEmbeddings
public import TightTreeCounting.FiniteEmbeddingGlue
public import TightTreeCounting.HostTransfer

@[expose] public section

namespace TightTreeCounting

open Finset

section SupportedLeaf

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {r : ℕ}

set_option maxHeartbeats 1000000

theorem leafDomain_eq (E : Finset (Finset V)) (α β : Fin (r + 1) ↪ V)
    (hp : univ.map α ∈ E) (i : Fin (r + 1)) (hc : ∀ j, j ≠ i → α j = β j) :
    edgeVertices (insert (univ.map β) E) = insert (β i) (edgeVertices E) := by
  apply leaf_vertices hp (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  intro v hv
  obtain ⟨j, hj, rfl⟩ := mem_map.mp (mem_erase.mp hv).2
  have hji : j ≠ i := fun h => (mem_erase.mp hv).1 (congrArg β h)
  exact mem_map.mpr ⟨j, mem_univ _, hc j hji⟩

def leafMap (E : Finset (Finset V)) (α β : Fin (r + 1) ↪ V)
    (hp : univ.map α ∈ E) (i : Fin (r + 1)) (hc : ∀ j, j ≠ i → α j = β j)
    (φ : edgeVertices E ↪ W) (a : W) (ha : ∀ v, φ v ≠ a) :
    edgeVertices (insert (univ.map β) E) ↪ W where
  toFun v := addPointInjection (edgeVertices E) φ (β i) a ha
    ⟨v.val, by rw [← leafDomain_eq E α β hp i hc]; exact v.property⟩
  inj' := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun v : ↥(insert (β i) (edgeVertices E)) => v.val)
      ((addPointInjection (edgeVertices E) φ (β i) a ha).injective h)

theorem leafMap_apply (E : Finset (Finset V)) (α β : Fin (r + 1) ↪ V)
    (hp : univ.map α ∈ E) (i : Fin (r + 1)) (hc : ∀ j, j ≠ i → α j = β j)
    (φ : edgeVertices E ↪ W) (a : W) (ha : ∀ v, φ v ≠ a)
    (v : edgeVertices (insert (univ.map β) E)) :
    leafMap E α β hp i hc φ a ha v =
      if hz : v.val = β i then a else
        φ ⟨v.val, by
          have hv : v.val ∈ insert (β i) (edgeVertices E) := by
            rw [← leafDomain_eq E α β hp i hc]; exact v.property
          exact (mem_insert.mp hv).resolve_left hz⟩ := rfl

theorem leafMap_old (E : Finset (Finset V)) (α β : Fin (r + 1) ↪ V)
    (hp : univ.map α ∈ E) (i : Fin (r + 1)) (hc : ∀ j, j ≠ i → α j = β j)
    (hn : β i ∉ edgeVertices E) (φ : edgeVertices E ↪ W) (a : W) (ha : ∀ v, φ v ≠ a)
    (v : edgeVertices E) :
    leafMap E α β hp i hc φ a ha
      ⟨v.val, by
        rw [leafDomain_eq E α β hp i hc]
        exact mem_insert_of_mem v.property⟩ = φ v := by
  rw [leafMap_apply]
  rw [dite_eq_right (show v.val ≠ β i from fun he => hn (he ▸ v.property))]



theorem leafMap_root (E : Finset (Finset V)) (H : Hypergraph W (r + 1))
    (α β : Fin (r + 1) ↪ V) (hp : univ.map α ∈ E) (i : Fin (r + 1))
    (hc : ∀ j, j ≠ i → α j = β j) (φ : SupportedEmbedding E H)
    (u v : RootState H) (hφ : rootOfSupported E H α hp φ = v)
    (huv : ∀ j, j ≠ i → v.val j = u.val j) (ha : ∀ x, φ.val x ≠ u.val i) :
    (supportedRoot (insert (univ.map β) E) β (mem_insert_self _ _)).trans
      (leafMap E α β hp i hc φ.val (u.val i) ha) = u.val := by
  apply Function.Embedding.ext
  intro j
  change leafMap E α β hp i hc φ.val (u.val i) ha _ = u.val j
  rw [leafMap_apply]
  split_ifs with hj
  · have hji : j = i := β.injective hj
    subst j
    rfl
  · have hji : j ≠ i := fun h => hj (by subst j; rfl)
    have hx : (⟨β j, by
        have hh := edge_subset_vertices hp (mem_map.mpr ⟨j, mem_univ _, rfl⟩)
        rwa [hc j hji] at hh⟩ : edgeVertices E) = supportedRoot E α hp j :=
      Subtype.ext (hc j hji).symm
    change φ.val _ = u.val j
    exact (congrArg φ.val hx).trans ((rootOfSupported_apply E H α hp φ v hφ j).trans (huv j hji))

def leafSupported (E : Finset (Finset V)) (H : Hypergraph W (r + 1))
    (α β : Fin (r + 1) ↪ V) (hp : univ.map α ∈ E) (i : Fin (r + 1))
    (hc : ∀ j, j ≠ i → α j = β j) (hn : β i ∉ edgeVertices E)
    (φ : SupportedEmbedding E H) (u v : RootState H)
    (hφ : rootOfSupported E H α hp φ = v) (huv : ∀ j, j ≠ i → v.val j = u.val j)
    (ha : ∀ x, φ.val x ≠ u.val i) : SupportedEmbedding (insert (univ.map β) E) H := by
  let f := leafMap E α β hp i hc φ.val (u.val i) ha
  refine ⟨f, ?_⟩
  intro e he
  rcases mem_insert.mp he with rfl | he
  · rw [← supportedRoot_image]
    rw [leafMap_root E H α β hp i hc φ u v hφ huv ha]
    exact u.property
  · have himage : supportedEdgeImage (insert (univ.map β) E) f e (mem_insert_of_mem he) =
        supportedEdgeImage E φ.val e he := by
      unfold supportedEdgeImage
      congr 1
      apply Function.Embedding.ext
      intro x
      exact leafMap_old E α β hp i hc hn φ.val (u.val i) ha (edgeIntoVertices E e he x)
    rw [himage]
    exact φ.property e he

theorem leafSupported_root (E : Finset (Finset V)) (H : Hypergraph W (r + 1))
    (α β : Fin (r + 1) ↪ V) (hp : univ.map α ∈ E) (i : Fin (r + 1))
    (hc : ∀ j, j ≠ i → α j = β j) (hn : β i ∉ edgeVertices E)
    (φ : SupportedEmbedding E H) (u v : RootState H)
    (hφ : rootOfSupported E H α hp φ = v) (huv : ∀ j, j ≠ i → v.val j = u.val j)
    (ha : ∀ x, φ.val x ≠ u.val i) :
    rootOfSupported (insert (univ.map β) E) H β (mem_insert_self _ _)
      (leafSupported E H α β hp i hc hn φ u v hφ huv ha) = u := by
  apply Subtype.ext
  exact leafMap_root E H α β hp i hc φ u v hφ huv ha
 

theorem leafSupported_internal (E : Finset (Finset V)) (H : Hypergraph W (r + 1))
    (α β : Fin (r + 1) ↪ V) (hp : univ.map α ∈ E) (i : Fin (r + 1))
    (hc : ∀ j, j ≠ i → α j = β j) (hn : β i ∉ edgeVertices E)
    (φ : SupportedEmbedding E H) (u v : RootState H)
    (hφ : rootOfSupported E H α hp φ = v) (huv : ∀ j, j ≠ i → v.val j = u.val j)
    (ha : ∀ x, φ.val x ≠ u.val i) (S : Finset W) (hb : v.val i ∈ S)
    (hS : supportedInternal E H α hp φ = S.erase (v.val i)) :
    supportedInternal (insert (univ.map β) E) H β (mem_insert_self _ _)
      (leafSupported E H α β hp i hc hn φ u v hφ huv ha) = S := by
  apply eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨x, hx, hxw⟩ := mem_map.mp hw
    have hxnot : x.val ∉ univ.map β := fun h =>
      (mem_sdiff.mp hx).2 ((mem_supportedRoot_image _ β _ x).mpr h)
    have hxz : x.val ≠ β i := fun h => hxnot (mem_map.mpr ⟨i, mem_univ _, h.symm⟩)
    have hxold : x.val ∈ edgeVertices E := by
      have hh : x.val ∈ insert (β i) (edgeVertices E) := by
        simpa only [leafDomain_eq E α β hp i hc] using x.property
      exact (mem_insert.mp hh).resolve_left hxz
    let y : edgeVertices E := ⟨x.val, hxold⟩
    have hxy : (leafSupported E H α β hp i hc hn φ u v hφ huv ha).val x = φ.val y := by
      change leafMap E α β hp i hc φ.val (u.val i) ha x = φ.val y
      rw [leafMap_apply, dite_eq_right hxz]
    rw [hxy] at hxw
    rw [← hxw]
    by_cases hy : y.val ∈ univ.map α
    · obtain ⟨j, hj, hjy⟩ := mem_map.mp hy
      have hji : j = i := by
        by_contra hji
        exact hxnot (mem_map.mpr ⟨j, mem_univ _, (hc j hji).symm.trans hjy⟩)
      subst j
      have hyroot : y = supportedRoot E α hp i := Subtype.ext hjy.symm
      rw [hyroot, rootOfSupported_apply E H α hp φ v hφ i]
      exact hb
    · have hh := supportedInternal_mem E H α hp φ y hy
      rw [hS] at hh
      exact (mem_erase.mp hh).2
  · rw [supportedInternal_card, leafDomain_eq E α β hp i hc, card_insert_of_notMem hn]
    have hh := supportedInternal_card E H α hp φ
    rw [hS] at hh
    have he := card_erase_add_one hb
    have hd : r + 1 ≤ (edgeVertices E).card := by
      calc
        r + 1 = (univ.map α).card := by simp
        _ ≤ (edgeVertices E).card := card_le_card (edge_subset_vertices hp)
    omega


theorem supported_fresh (E : Finset (Finset V)) (H : Hypergraph W (r + 1))
    (α : Fin (r + 1) ↪ V) (hp : univ.map α ∈ E) (i : Fin (r + 1))
    (φ : SupportedEmbedding E H) (u v : RootState H)
    (hφ : rootOfSupported E H α hp φ = v) (huv : ∀ j, j ≠ i → v.val j = u.val j)
    (S : Finset W) (hb : v.val i ∈ S) (ha : u.val i ∉ S)
    (hS : supportedInternal E H α hp φ ⊆ S) : ∀ x, φ.val x ≠ u.val i := by
  intro x he
  by_cases hx : x.val ∈ univ.map α
  · obtain ⟨j, hj, hjx⟩ := mem_map.mp hx
    have hxj : x = supportedRoot E α hp j := Subtype.ext hjx.symm
    rw [hxj, rootOfSupported_apply E H α hp φ v hφ j] at he
    by_cases hji : j = i
    · subst j
      exact ha (he ▸ hb)
    · exact hji (u.val.injective ((huv j hji).symm.trans he))
  · exact ha (he ▸ hS (supportedInternal_mem E H α hp φ x hx))

end SupportedLeaf

end TightTreeCounting
