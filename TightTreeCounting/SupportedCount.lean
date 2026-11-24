module

public import TightTreeCounting.SupportedEmbeddings

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {r : ℕ}

def coveredVertices (T : Hypergraph V r) (hT : T.covers) : V ↪ edgeVertices T.edges where
  toFun v := ⟨v, mem_edgeVertices.mpr (hT v)⟩
  inj' := fun _ _ h => congrArg Subtype.val h

def supportedToEmbedding (T : Hypergraph V r) (H : Hypergraph W r) (hT : T.covers)
    (φ : SupportedEmbedding T.edges H) : Hypergraph.LabelledEmbedding T H := by
  refine ⟨(coveredVertices T hT).trans φ.val, ?_⟩
  intro e he
  have himage : e.map ((coveredVertices T hT).trans φ.val) = supportedEdgeImage T.edges φ.val e he := by
    ext w
    constructor
    · intro hw
      obtain ⟨v, hv, hvw⟩ := mem_map.mp hw
      exact mem_map.mpr ⟨⟨v, hv⟩, mem_univ _, hvw⟩
    · intro hw
      obtain ⟨v, hv, hvw⟩ := mem_map.mp hw
      exact mem_map.mpr ⟨v.val, v.property, hvw⟩
  rw [himage]
  exact φ.property e he

theorem supportedToEmbedding_injective (T : Hypergraph V r) (H : Hypergraph W r) (hT : T.covers) :
    Function.Injective (supportedToEmbedding T H hT) := by
  intro φ ψ h
  apply Subtype.ext
  apply Function.Embedding.ext
  intro v
  exact congrArg (fun f : Hypergraph.LabelledEmbedding T H => f.val v.val) h

theorem supportedCount_le_embeddingCount (T : Hypergraph V r) (H : Hypergraph W r) (hT : T.covers) :
    supportedCount T.edges H ≤ T.embeddingCount H :=
  Nat.card_le_card_of_injective (supportedToEmbedding T H hT) (supportedToEmbedding_injective T H hT)

end TightTreeCounting
