module

public import TightTreeCounting.SupportedEmbeddings

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {r : ℕ}

theorem supportedRoot_single_surjective (root : Fin r ↪ V) :
    Function.Surjective (supportedRoot {univ.map root} root (mem_singleton_self _)) := by
  intro x
  have hx : x.val ∈ univ.map root := by simpa using x.property
  obtain ⟨i, hi, hix⟩ := mem_map.mp hx
  exact ⟨i, Subtype.ext hix⟩

noncomputable def singleSupported (H : Hypergraph W r) (root : Fin r ↪ V) (u : RootState H) :
    SupportedEmbedding {univ.map root} H := by
  let e := Equiv.ofBijective (supportedRoot {univ.map root} root (mem_singleton_self _))
    ⟨(supportedRoot _ root _).injective, supportedRoot_single_surjective root⟩
  refine ⟨e.symm.toEmbedding.trans u.val, ?_⟩
  intro f hf
  have hf' : f = univ.map root := mem_singleton.mp hf
  subst f
  rw [← supportedRoot_image]
  have he : (supportedRoot {univ.map root} root (mem_singleton_self _)).trans
      (e.symm.toEmbedding.trans u.val) = u.val := by
    apply Function.Embedding.ext
    intro i
    exact congrArg u.val (e.symm_apply_apply i)
  rw [he]
  exact u.property

theorem singleSupported_root (H : Hypergraph W r) (root : Fin r ↪ V) (u : RootState H) :
    rootOfSupported {univ.map root} H root (mem_singleton_self _) (singleSupported H root u) = u := by
  apply Subtype.ext
  apply Function.Embedding.ext
  intro i
  change u.val ((Equiv.ofBijective _ _).symm ((supportedRoot _ root _) i)) = u.val i
  congr 1
  exact Equiv.symm_apply_apply _ i

theorem singleSupported_internal (H : Hypergraph W r) (root : Fin r ↪ V) (u : RootState H) :
    supportedInternal {univ.map root} H root (mem_singleton_self _) (singleSupported H root u) = ∅ := by
  apply card_eq_zero.mp
  rw [supportedInternal_card]
  simp

end TightTreeCounting
