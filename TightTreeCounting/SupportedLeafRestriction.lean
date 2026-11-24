module

public import TightTreeCounting.SupportedRestriction
public import TightTreeCounting.SupportedLeaf

/-! Restricting a new-root embedding recovers the unique old root and erased support. -/

@[expose] public section

namespace TightTreeCounting

open Finset

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {r : ℕ}

set_option maxHeartbeats 1000000

theorem parent_pivot_not_new_root (E : Finset (Finset V))
    (α β : Fin (r + 1) ↪ V) (hp : univ.map α ∈ E) (i : Fin (r + 1))
    (hc : ∀ j, j ≠ i → α j = β j) (hn : β i ∉ edgeVertices E) : α i ∉ univ.map β := by
  intro h
  obtain ⟨j, hj, hji⟩ := mem_map.mp h
  by_cases hji' : j = i
  · subst j
    apply hn
    rw [hji]
    exact edge_subset_vertices hp (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  · exact hji' (α.injective ((hc j hji').trans hji))

theorem leaf_restriction_common (E : Finset (Finset V)) (H : Hypergraph W (r + 1))
    (α β : Fin (r + 1) ↪ V) (hp : univ.map α ∈ E) (i : Fin (r + 1))
    (hc : ∀ j, j ≠ i → α j = β j)
    (θ : SupportedEmbedding (insert (univ.map β) E) H) (u : RootState H)
    (hu : rootOfSupported _ H β (mem_insert_self _ _) θ = u) :
    ∀ j, j ≠ i →
      (rootOfSupported E H α hp (restrictSupported E _ (subset_insert _ _) H θ)).val j = u.val j := by
  intro j hj
  have hh := rootOfSupported_apply _ H β (mem_insert_self _ _) θ u hu j
  change θ.val _ = u.val j
  convert hh using 1
  congr 1
  apply Subtype.ext
  exact hc j hj

theorem leaf_restriction_support (E : Finset (Finset V)) (H : Hypergraph W (r + 1))
    (α β : Fin (r + 1) ↪ V) (hp : univ.map α ∈ E) (i : Fin (r + 1))
    (hc : ∀ j, j ≠ i → α j = β j) (hn : β i ∉ edgeVertices E)
    (θ : SupportedEmbedding (insert (univ.map β) E) H) :
    let φ := restrictSupported E _ (subset_insert _ _) H θ
    let b := (rootOfSupported E H α hp φ).val i
    b ∈ supportedInternal _ H β (mem_insert_self _ _) θ ∧
      supportedInternal E H α hp φ = (supportedInternal _ H β (mem_insert_self _ _) θ).erase b := by
  let φ := restrictSupported E _ (subset_insert _ _) H θ
  let b := (rootOfSupported E H α hp φ).val i
  let S := supportedInternal (insert (univ.map β) E) H β (mem_insert_self _ _) θ
  have hb : b ∈ S := by
    exact supportedInternal_mem _ H β (mem_insert_self _ _) θ
      ⟨α i, edge_subset_vertices (mem_insert_of_mem hp) (mem_map.mpr ⟨i, mem_univ _, rfl⟩)⟩
      (parent_pivot_not_new_root E α β hp i hc hn)
  refine ⟨hb, ?_⟩
  apply eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨x, hx, hxw⟩ := mem_map.mp hw
    have hxn : x.val ∉ univ.map α := fun h => (mem_sdiff.mp hx).2
      ((mem_supportedRoot_image E α hp x).mpr h)
    have hxβ : x.val ∉ univ.map β := by
      intro h
      obtain ⟨j, hj, hjx⟩ := mem_map.mp h
      by_cases hji : j = i
      · subst j
        exact hn (by rw [hjx]; exact x.property)
      · exact hxn (mem_map.mpr ⟨j, mem_univ _, (hc j hji).trans hjx⟩)
    have hwS : w ∈ S := by
      have hh := supportedInternal_mem _ H β (mem_insert_self _ _) θ
        ⟨x.val, edgeVertices_mono (subset_insert _ _) x.property⟩ hxβ
      exact hxw ▸ hh
    refine mem_erase.mpr ⟨?_, hwS⟩
    intro hwb
    have hxb : x = supportedRoot E α hp i := φ.val.injective (hxw.trans hwb)
    exact (mem_sdiff.mp hx).2 (mem_map.mpr ⟨i, mem_univ _, hxb.symm⟩)
  · change (S.erase b).card ≤ (supportedInternal E H α hp φ).card
    have hφcard := supportedInternal_card E H α hp φ
    have hθcard := supportedInternal_card (insert (univ.map β) E) H β (mem_insert_self _ _) θ
    have hD : (edgeVertices (insert (univ.map β) E)).card = (edgeVertices E).card + 1 := by
      rw [leafDomain_eq E α β hp i hc, card_insert_of_notMem hn]
    rw [hD] at hθcard
    have he := card_erase_add_one hb
    have hd : r + 1 ≤ (edgeVertices E).card := by
      have hh := card_le_card (edge_subset_vertices hp)
      simpa using hh
    change S.card = _ at hθcard
    omega

theorem leaf_restriction_completion (E : Finset (Finset V)) (H : Hypergraph W (r + 1))
    (α β : Fin (r + 1) ↪ V) (hp : univ.map α ∈ E) (i : Fin (r + 1))
    (hc : ∀ j, j ≠ i → α j = β j)
    (θ : SupportedEmbedding (insert (univ.map β) E) H) (u : RootState H)
    (hu : rootOfSupported _ H β (mem_insert_self _ _) θ = u) :
    let v := rootOfSupported E H α hp (restrictSupported E _ (subset_insert _ _) H θ)
    ∃ hb : v.val i ∈ rootCompletions H (projectedRoot H i u),
      completedRoot H i (projectedRoot H i u) ⟨v.val i, hb⟩ = v := by
  let v := rootOfSupported E H α hp (restrictSupported E _ (subset_insert _ _) H θ)
  have hcommon := leaf_restriction_common E H α β hp i hc θ u hu
  have hdel : deleteRoot v.val i = deleteRoot u.val i := by
    apply Function.Embedding.ext
    intro j
    exact hcommon (i.succAbove j) (Fin.succAbove_ne i j)
  have hcimage : univ.map (projectedRoot H i u).val = (univ.map v.val).erase (v.val i) := by
    change univ.map (deleteRoot u.val i) = _
    rw [← hdel, deleteRoot_image]
  have hb : v.val i ∈ rootCompletions H (projectedRoot H i u) := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, ?_⟩
    · rw [hcimage]
      exact notMem_erase _ _
    · rw [hcimage, insert_erase (mem_map.mpr ⟨i, mem_univ _, rfl⟩)]
      exact v.property
  refine ⟨hb, ?_⟩
  apply Subtype.ext
  change insertRoot (deleteRoot u.val i) i (v.val i)
    (by rw [← hdel, deleteRoot_image]; exact notMem_erase _ _) = v.val
  apply Function.Embedding.ext
  intro j
  by_cases hj : j = i
  · subst j
    exact insertRoot_pivot _ _ _ _
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [insertRoot_succAbove]
    exact (hcommon (i.succAbove k) (Fin.succAbove_ne i k)).symm

theorem leaf_restriction_injective (E : Finset (Finset V)) (H : Hypergraph W (r + 1))
    (α β : Fin (r + 1) ↪ V) (hp : univ.map α ∈ E) (i : Fin (r + 1))
    (hc : ∀ j, j ≠ i → α j = β j) (u : RootState H)
    (θ ψ : SupportedEmbedding (insert (univ.map β) E) H)
    (hθ : rootOfSupported _ H β (mem_insert_self _ _) θ = u)
    (hψ : rootOfSupported _ H β (mem_insert_self _ _) ψ = u)
    (he : restrictSupported E _ (subset_insert _ _) H θ = restrictSupported E _ (subset_insert _ _) H ψ) : θ = ψ := by
  apply Subtype.ext
  apply Function.Embedding.ext
  intro x
  by_cases hx : x.val = β i
  · have hxroot : x = supportedRoot _ β (mem_insert_self _ _) i := Subtype.ext hx
    rw [hxroot, rootOfSupported_apply _ H β _ θ u hθ i, rootOfSupported_apply _ H β _ ψ u hψ i]
  · have hxE : x.val ∈ edgeVertices E := by
      have hh : x.val ∈ insert (β i) (edgeVertices E) := by
        simpa only [leafDomain_eq E α β hp i hc] using x.property
      exact (mem_insert.mp hh).resolve_left hx
    exact congrArg (fun φ : SupportedEmbedding E H => φ.val ⟨x.val, hxE⟩) he

end TightTreeCounting
