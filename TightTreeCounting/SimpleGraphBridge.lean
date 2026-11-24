module

public import TightTreeCounting.Consequences
public import TightTreeCounting.ConstructionMap
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Standard simple graphs as uniform hypergraphs, preserving non-induced injective counts. -/

@[expose] public section

namespace TightTreeCounting

open Finset

noncomputable local instance {X : Type*} (G : SimpleGraph X) : DecidableRel G.Adj := Classical.decRel _

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

noncomputable def graphHypergraph (G : SimpleGraph V) : Hypergraph V 2 := by
  classical
  exact ⟨G.edgeFinset.image Sym2.toFinset, by
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    exact G.card_toFinset_mem_edgeFinset ⟨f, hf⟩⟩

theorem sym2_toFinset_injective : Function.Injective (Sym2.toFinset : Sym2 V → Finset V) := by
  intro a b h
  apply Sym2.ext
  intro v
  simpa only [Sym2.mem_toFinset] using (Finset.ext_iff.mp h v)

@[simp] theorem graphHypergraph_edge_count (G : SimpleGraph V) :
    (graphHypergraph G).edges.card = G.edgeFinset.card := by
  classical
  exact card_image_of_injective _ sym2_toFinset_injective

@[simp] theorem graphHypergraph_pair (G : SimpleGraph V) (v w : V) :
    {v, w} ∈ (graphHypergraph G).edges ↔ G.Adj v w := by
  classical
  change {v, w} ∈ G.edgeFinset.image Sym2.toFinset ↔ _
  rw [← Sym2.toFinset_mk_eq, mem_image]
  constructor
  · rintro ⟨e, he, heq⟩
    have he' := sym2_toFinset_injective heq
    subst e
    simpa using he
  · intro h
    exact ⟨s(v, w), by simpa using h, rfl⟩

theorem graphHypergraph_edges (G : SimpleGraph V) (e : Finset V) :
    e ∈ (graphHypergraph G).edges ↔ ∃ v w, G.Adj v w ∧ e = {v, w} := by
  classical
  constructor
  · intro he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    induction f using Sym2.inductionOn with
    | _ v w => exact ⟨v, w, by simpa using hf, Sym2.toFinset_mk_eq⟩
  · rintro ⟨v, w, hvw, rfl⟩
    exact (graphHypergraph_pair G v w).mpr hvw

/-- This is the labelled, injective, non-induced embedding count for native SimpleGraph inputs. -/
noncomputable def graphEmbeddingCount (T : SimpleGraph V) (G : SimpleGraph W) : ℕ :=
  Nat.card {φ : V ↪ W // ∀ v w, T.Adj v w → G.Adj (φ v) (φ w)}

theorem graphHypergraph_embeddingCount (T : SimpleGraph V) (G : SimpleGraph W) :
    (graphHypergraph T).embeddingCount (graphHypergraph G) = graphEmbeddingCount T G := by
  classical
  have hp (φ : V ↪ W) :
      (∀ e ∈ (graphHypergraph T).edges, e.map φ ∈ (graphHypergraph G).edges) ↔
        ∀ v w, T.Adj v w → G.Adj (φ v) (φ w) := by
    constructor
    · intro h v w hvw
      have hh := h {v, w} ((graphHypergraph_pair T v w).mpr hvw)
      simpa using hh
    · intro h e he
      obtain ⟨v, w, hvw, rfl⟩ := (graphHypergraph_edges T e).mp he
      simpa using (graphHypergraph_pair G (φ v) (φ w)).mpr (h v w hvw)
  exact Nat.card_congr (Equiv.subtypeEquivRight hp)

end TightTreeCounting
