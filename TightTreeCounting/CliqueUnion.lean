module

public import TightTreeCounting.Cliques

/-! Exact labelled embedding counts in disjoint unions of cliques. -/

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] {r : ℕ}

noncomputable def cliqueUnion (a : I → ℕ) (r : ℕ) : Hypergraph (Σ i, Fin (a i)) r := by
  classical
  exact ⟨univ.powersetCard r |>.filter (fun e => ∃ i : I, ∀ v ∈ e, v.1 = i),
    fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2⟩

def intoClique (a : I → ℕ) (i : I) (φ : V ↪ Fin (a i)) : V ↪ (Σ j, Fin (a j)) where
  toFun v := ⟨i, φ v⟩
  inj' := by
    intro x y h
    apply φ.injective
    exact eq_of_heq (Sigma.ext_iff.mp h).2

noncomputable def assembleCliqueEmbedding (T : Hypergraph V r) (a : I → ℕ)
    (p : Σ i, V ↪ Fin (a i)) : Hypergraph.LabelledEmbedding T (cliqueUnion a r) := by
  classical
  refine ⟨intoClique a p.1 p.2, ?_⟩
  intro e he
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, T.uniform e he]⟩, p.1, ?_⟩
  intro v hv
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
  rfl

theorem cliqueUnion_embedding_monochromatic (T : Hypergraph V r) (hT : IsTightTree T) (a : I → ℕ)
    (φ : Hypergraph.LabelledEmbedding T (cliqueUnion a r)) :
    ∃ i, ∀ v, (φ.val v).1 = i := by
  classical
  apply IsTightTree.monochromatic T hT (fun v => (φ.val v).1)
  intro e he
  have hh := (mem_filter.mp (φ.property e he)).2
  obtain ⟨i, hi⟩ := hh
  exact ⟨i, fun v hv => hi (φ.val v) (mem_map.mpr ⟨v, hv, rfl⟩)⟩

theorem assembleCliqueEmbedding_bijective (T : Hypergraph V r) (hT : IsTightTree T) (a : I → ℕ) :
    Function.Bijective (assembleCliqueEmbedding T a) := by
  classical
  have hV : 0 < Fintype.card V := by
    have hh := hT.vertex_count
    have hr := hT.1
    have ht := card_pos.mpr hT.edges_nonempty
    omega
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hV
  constructor
  · rintro ⟨i, φ⟩ ⟨j, ψ⟩ he
    have hij : i = j := congrArg (fun f : Hypergraph.LabelledEmbedding T (cliqueUnion a r) => (f.val v₀).1) he
    subst j
    have hφψ : φ = ψ := by
      apply Function.Embedding.ext
      intro v
      apply Fin.ext
      exact congrArg (fun f : Hypergraph.LabelledEmbedding T (cliqueUnion a r) => (f.val v).2.val) he
    subst ψ
    rfl
  · intro θ
    obtain ⟨i, hi⟩ := cliqueUnion_embedding_monochromatic T hT a θ
    let φ : V ↪ Fin (a i) := {
      toFun v := ⟨(θ.val v).2.val, by exact (θ.val v).2.isLt.trans_eq (congrArg a (hi v))⟩
      inj' := by
        intro x y he
        apply θ.val.injective
        have hxy : (θ.val x).1 = (θ.val y).1 := (hi x).trans (hi y).symm
        apply Sigma.ext hxy
        apply (Fin.heq_ext_iff (congrArg a hxy)).mpr
        exact congrArg Fin.val he }
    refine ⟨⟨i, φ⟩, ?_⟩
    apply Subtype.ext
    apply Function.Embedding.ext
    intro v
    apply Sigma.ext (hi v).symm
    apply (Fin.heq_ext_iff (congrArg a (hi v).symm)).mpr
    rfl

/-- Every embedding lies in one clique, and every injection into that clique is an embedding. -/
theorem cliqueUnion_embeddingCount (T : Hypergraph V r) (hT : IsTightTree T) (a : I → ℕ) :
    T.embeddingCount (cliqueUnion a r) = ∑ i, fall (a i) (Fintype.card V) := by
  classical
  let e := Equiv.ofBijective (assembleCliqueEmbedding T a) (assembleCliqueEmbedding_bijective T hT a)
  unfold Hypergraph.embeddingCount
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply sum_congr rfl
  intro i hi
  rw [Fintype.card_embedding_eq, Fintype.card_fin, fall_eq_descFactorial]

@[simp] theorem cliqueUnion_vertex_count (a : I → ℕ) : Fintype.card (Σ i, Fin (a i)) = ∑ i, a i := by
  simp only [Fintype.card_sigma, Fintype.card_fin]

theorem cliqueUnion_edge_count (a : I → ℕ) (hr : 2 ≤ r) :
    (cliqueUnion a r).edges.card = ∑ i, (a i).choose r := by
  have hh := cliqueUnion_embeddingCount (oneEdge r) (oneEdge_tight r hr) a
  rw [oneEdge_embeddingCount] at hh
  simp only [Fintype.card_fin, fall] at hh
  rw [← mul_sum] at hh
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos r) hh

/-- The exact count underlying both integer and noninteger graph sharpness examples. -/
theorem cliqueUnion_tree_embeddingCount (T : Hypergraph V 2) (hT : IsTightTree T) (a : I → ℕ) :
    T.embeddingCount (cliqueUnion a 2) = ∑ i, (a i) * fall (a i - 1) T.edges.card := by
  have hV : Fintype.card V = T.edges.card + 1 := by have hh := hT.vertex_count; omega
  rw [cliqueUnion_embeddingCount T hT a, hV]
  apply sum_congr rfl
  intro i hi
  cases hn : a i with
  | zero => simp [fall]
  | succ n =>
    simp only [Nat.add_sub_cancel, fall_eq_descFactorial]
    exact Nat.succ_descFactorial_succ n _

end TightTreeCounting
