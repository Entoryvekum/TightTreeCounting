module

public import TightTreeCounting.Hypergraph
public import TightTreeCounting.Permutations
public import Mathlib.Data.Fintype.CardEmbedding

/-! Counting ordered host edges, including an empty host. -/

@[expose] public section

namespace TightTreeCounting

open Finset

abbrev RootState {W : Type*} {r : ℕ} (H : Hypergraph W r) :=
  {u : Fin r ↪ W // (univ.map u) ∈ H.edges}

section RootStates

variable {W : Type*} [Fintype W] [DecidableEq W] {r : ℕ} (H : Hypergraph W r)

def edgeRootEmbedding (e : H.edges) (g : Fin r ↪ (e.val : Finset W)) : Fin r ↪ W :=
  g.trans ⟨Subtype.val, Subtype.val_injective⟩

omit [Fintype W] [DecidableEq W] in
theorem edgeRootEmbedding_image (e : H.edges) (g : Fin r ↪ (e.val : Finset W)) :
    univ.map (edgeRootEmbedding H e g) = e.val := by
  apply eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hw
    exact (g i).property
  · rw [card_map, card_univ, Fintype.card_fin, H.uniform e.val e.property]

def assembleRoot (p : Σ e : H.edges, Fin r ↪ (e.val : Finset W)) : RootState H :=
  ⟨edgeRootEmbedding H p.1 p.2, by rw [edgeRootEmbedding_image]; exact p.1.property⟩

omit [Fintype W] [DecidableEq W] in
theorem assembleRoot_bijective : Function.Bijective (assembleRoot H) := by
  classical
  constructor
  · rintro ⟨e, g⟩ ⟨e', g'⟩ heq
    have hval : edgeRootEmbedding H e g = edgeRootEmbedding H e' g' := congrArg Subtype.val heq
    have he : e = e' := by
      apply Subtype.ext
      rw [← edgeRootEmbedding_image H e g, ← edgeRootEmbedding_image H e' g', hval]
    subst e'
    have hg : g = g' := by
      apply Function.Embedding.ext
      intro i
      apply Subtype.ext
      exact congrArg (fun u : Fin r ↪ W => u i) hval
    subst g'
    rfl
  · intro u
    let e : H.edges := ⟨univ.map u.val, u.property⟩
    let g : Fin r ↪ (e.val : Finset W) :=
      ⟨fun i => ⟨u.val i, mem_map.mpr ⟨i, mem_univ i, rfl⟩⟩,
        fun i j h => u.val.injective (congrArg Subtype.val h)⟩
    refine ⟨⟨e, g⟩, ?_⟩
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    rfl

theorem rootState_card : Fintype.card (RootState H) = r.factorial * H.edges.card := by
  classical
  rw [← Fintype.card_congr (Equiv.ofBijective (assembleRoot H) (assembleRoot_bijective H)),
    Fintype.card_sigma]
  have he : ∀ e : H.edges, Fintype.card (Fin r ↪ (e.val : Finset W)) = r.factorial := by
    intro e
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
      H.uniform e.val e.property, Nat.descFactorial_self]
  simp_rw [he]
  simp [Nat.mul_comm]

end RootStates

def oneEdge (r : ℕ) : Hypergraph (Fin r) r where
  edges := {univ}
  uniform := by intro e he; simp only [mem_singleton.mp he, card_univ, Fintype.card_fin]

theorem oneEdge_tight (r : ℕ) (hr : 2 ≤ r) : IsTightTree (oneEdge r) := by
  refine ⟨hr, ?_, [univ], ?_, TightConstruction.single _ (by simp)⟩
  · intro v
    exact ⟨univ, by simp [oneEdge], mem_univ v⟩
  · simp [oneEdge]

theorem oneEdge_embeddingCount {W : Type*} [Fintype W] [DecidableEq W] {r : ℕ}
    (H : Hypergraph W r) : (oneEdge r).embeddingCount H = r.factorial * H.edges.card := by
  classical
  let e : (oneEdge r).LabelledEmbedding H ≃ RootState H :=
    { toFun := fun φ => ⟨φ.val, φ.property univ (by simp [oneEdge])⟩
      invFun := fun u => ⟨u.val, by
        intro e he
        have he' : e = univ := by simpa [oneEdge] using he
        simpa only [he'] using u.property⟩
      left_inv := fun φ => Subtype.ext rfl
      right_inv := fun u => Subtype.ext rfl }
  have hh := Fintype.card_congr e
  rw [Hypergraph.embeddingCount, Nat.card_eq_fintype_card]
  rw [hh, rootState_card H]

end TightTreeCounting
