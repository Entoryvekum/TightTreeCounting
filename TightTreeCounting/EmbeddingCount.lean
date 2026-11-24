module

public import TightTreeCounting.RealPermutationCount
public import TightTreeCounting.RealCoefficientBridge
public import TightTreeCounting.SupportedCount
public import TightTreeCounting.SupportedBase

/-! Exact global embedding counts and their integrated-quantile representation. -/

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {r : ℕ}

def embeddingToSupported (T : Hypergraph V r) (H : Hypergraph W r)
    (φ : Hypergraph.LabelledEmbedding T H) : SupportedEmbedding T.edges H := by
  refine ⟨(Function.Embedding.subtype _).trans φ.val, ?_⟩
  intro e he
  have hi : supportedEdgeImage T.edges ((Function.Embedding.subtype _).trans φ.val) e he = e.map φ.val := by
    ext w
    constructor
    · intro hw
      obtain ⟨v, hv, hvw⟩ := mem_map.mp hw
      exact mem_map.mpr ⟨v.val, v.property, hvw⟩
    · intro hw
      obtain ⟨v, hv, hvw⟩ := mem_map.mp hw
      exact mem_map.mpr ⟨⟨v, hv⟩, mem_univ _, hvw⟩
  rw [hi]
  exact φ.property e he

theorem supportedToEmbedding_surjective (T : Hypergraph V r) (H : Hypergraph W r) (hT : T.covers) :
    Function.Surjective (supportedToEmbedding T H hT) := by
  intro φ
  refine ⟨embeddingToSupported T H φ, ?_⟩
  apply Subtype.ext
  apply Function.Embedding.ext
  intro v
  rfl

theorem supportedCount_eq_embeddingCount (T : Hypergraph V r) (H : Hypergraph W r) (hT : T.covers) :
    supportedCount T.edges H = T.embeddingCount H :=
  Nat.card_congr (Equiv.ofBijective (supportedToEmbedding T H hT)
    ⟨supportedToEmbedding_injective T H hT, supportedToEmbedding_surjective T H hT⟩)

/-- The exact embedding-count identity, with mass one per root in the full-permutation model. -/
theorem embedding_count_identity (T : Hypergraph V r) (H : Hypergraph W r) (hT : IsTightTree T)
    (root : Fin r ↪ V) (hr : univ.map root ∈ T.edges) (i : Fin r) :
    (T.edges.card : ℝ) * normalizedLower
      (RealModel.sampleValue (fun u => RealModel.ofNatCoeff (supportedCoeff T.edges H root hr u))
        (fun u => u.val i)) (Fintype.card W).factorial (((r.factorial * H.edges.card : ℕ) : ℝ)) =
      (T.embeddingCount H : ℝ) := by
  classical
  have hdeg : (edgeVertices T.edges).card - r = T.edges.card - 1 := by
    have hh := (hT.rootedTree (univ.map root) hr).vertex_count
    have hn : r ≤ (edgeVertices T.edges).card := by
      have hh := card_le_card (edge_subset_vertices hr)
      simpa using hh
    omega
  have hhom : ∀ u, RealModel.Homogeneous (T.edges.card - 1)
      (RealModel.ofNatCoeff (supportedCoeff T.edges H root hr u)) := by
    intro u
    apply RealModel.ofNatCoeff_homogeneous
    rw [← hdeg]
    exact supportedCoeff_homogeneous T.edges H root hr u
  have hh := RealModel.total_integrated_quantile
    (fun u => RealModel.ofNatCoeff (supportedCoeff T.edges H root hr u)) (fun u => u.val i) hhom
    (fun u S hn hi => hn (by simp only [RealModel.ofNatCoeff,
      supportedCoeff_avoids T.edges H root hr u i S hi, Nat.cast_zero]))
  have hk : ((T.edges.card - 1 : ℕ) : ℝ) + 1 = T.edges.card := by
    rw [Nat.cast_sub (card_pos.mpr hT.edges_nonempty), Nat.cast_one]
    ring
  rw [hk, rootState_card H] at hh
  simp only [RealModel.ofNatCoeff, ← Nat.cast_sum, supportedCoeff_total,
    supportedCount_eq_embeddingCount T H hT.2.1] at hh
  exact hh

end TightTreeCounting
