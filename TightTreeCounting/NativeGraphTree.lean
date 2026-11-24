module

public import TightTreeCounting.SimpleGraphBridge

/-! Finite SimpleGraph trees admit 2-uniform tight-tree construction certificates. -/

@[expose] public section

namespace TightTreeCounting

open Finset

noncomputable local instance {X : Type*} (G : SimpleGraph X) : DecidableRel G.Adj := Classical.decRel _

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem graph_without_vertex_edges (G : SimpleGraph V) (z : V) (e : Finset V) :
    e ∈ (graphHypergraph (G.induce ({z}ᶜ : Set V))).edges.image
      (fun a => a.map (Function.Embedding.subtype _)) ↔
    e ∈ (graphHypergraph G).edges ∧ z ∉ e := by
  classical
  constructor
  · rintro he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    obtain ⟨v, w, hvw, rfl⟩ := (graphHypergraph_edges _ _).mp ha
    constructor
    · simpa using (graphHypergraph_pair G v.val w.val).mpr hvw
    · simp only [map_insert, map_singleton, Function.Embedding.subtype_apply, mem_insert,
        mem_singleton, not_or]
      exact ⟨fun h => v.property (by simpa using h.symm),
        fun h => w.property (by simpa using h.symm)⟩
  · rintro ⟨he, hz⟩
    obtain ⟨v, w, hvw, rfl⟩ := (graphHypergraph_edges _ _).mp he
    have hv : v ∈ ({z}ᶜ : Set V) := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, ne_eq, eq_comm] using (by simpa only [mem_insert, mem_singleton, not_or] using hz : z ≠ v ∧ z ≠ w).1
    have hw : w ∈ ({z}ᶜ : Set V) := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff, ne_eq, eq_comm] using (by simpa only [mem_insert, mem_singleton, not_or] using hz : z ≠ v ∧ z ≠ w).2
    refine mem_image.mpr ⟨{⟨v, hv⟩, ⟨w, hw⟩}, (graphHypergraph_pair (G.induce ({z}ᶜ : Set V)) (⟨v, hv⟩) (⟨w, hw⟩)).mpr hvw, ?_⟩
    simp

theorem graph_tree_construction (n : ℕ) :
    ∀ (X : Type u) [Fintype X] [DecidableEq X] (G : SimpleGraph X),
    Fintype.card X = n → 2 ≤ n → G.IsTree →
    ∃ l : List (Finset X), l.toFinset = (graphHypergraph G).edges ∧ TightConstruction 2 l := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X _ _ G hcard hn hG
    classical
    haveI : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    by_cases hn2 : n = 2
    · have hedges : (graphHypergraph G).edges.card = 1 := by
        have hh := hG.card_edgeFinset
        rw [graphHypergraph_edge_count]
        omega
      obtain ⟨e, he⟩ := card_eq_one.mp hedges
      refine ⟨[e], by simpa using he.symm, TightConstruction.single e ?_⟩
      exact (graphHypergraph G).uniform e (by rw [he]; simp)
    · obtain ⟨z, hz⟩ := hG.exists_vert_degree_one_of_nontrivial
      obtain ⟨w, hzw, hw⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hz
      let Y := ↥({z}ᶜ : Set X)
      let G' := G.induce ({z}ᶜ : Set X)
      have hY : Fintype.card Y = n - 1 := by
        dsimp [Y]
        rw [Fintype.card_compl_set]
        simpa using congrArg (fun k => k - 1) hcard
      have hG' : G'.IsTree := ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hz,
        hG.isAcyclic.induce _⟩
      obtain ⟨l, hl, hbuild⟩ := ih (Fintype.card Y) (by omega) Y G' rfl (by omega) hG'
      let f : Y ↪ X := Function.Embedding.subtype _
      let l' := l.map (fun e => e.map f)
      have hlist (e : Finset X) : e ∈ l' ↔ e ∈ (graphHypergraph G).edges ∧ z ∉ e := by
        have hh := graph_without_vertex_edges G z e
        rw [← hl] at hh
        simpa only [l', List.mem_map, mem_image, List.mem_toFinset] using hh
      have hwz : w ≠ z := hzw.ne.symm
      let w' : Y := ⟨w, by simpa using hwz⟩
      haveI : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v', hwv⟩ := hG'.connected.preconnected.exists_adj_of_nontrivial w'
      let p : Finset X := {w, v'.val}
      have hp : p ∈ l' := hlist p |>.mpr ⟨(graphHypergraph_pair G _ _).mpr hwv,
        by simp only [p, mem_insert, mem_singleton, not_or]; exact ⟨hwz.symm, fun h => v'.property (by simpa using h.symm)⟩⟩
      have hnew : z ∉ vertexUnion l' := by
        rintro hz'
        obtain ⟨a, ha, hza⟩ := (mem_vertexUnion z l').mp hz'
        exact (hlist a |>.mp ha).2 hza
      have heq : (l' ++ [{z, w}]).toFinset = (graphHypergraph G).edges := by
        ext e
        simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, hlist]
        constructor
        · rintro (⟨he, _⟩ | rfl)
          · exact he
          · exact (graphHypergraph_pair G z w).mpr hzw
        · intro he
          by_cases hze : z ∈ e
          · right
            obtain ⟨x, y, hxy, rfl⟩ := (graphHypergraph_edges G e).mp he
            rcases mem_insert.mp hze with rfl | hy
            · have hyw : y = w := hw y hxy
              simp [hyw]
            · have hyz : z = y := mem_singleton.mp hy
              subst y
              have hxw : x = w := hw x hxy.symm
              simp [hxw, pair_comm]
          · exact Or.inl ⟨he, hze⟩
      refine ⟨l' ++ [{z, w}], heq, ?_⟩
      apply TightConstruction.snoc (hbuild.map f) {z, w} p z hp
      · simp [hzw.ne]
      · simp
      · exact hnew
      · intro x hx
        have hxw : x = w := by simpa [hzw.ne] using hx
        simp [p, hxw]

theorem graph_tree_isTightTree {G : SimpleGraph V} (hG : G.IsTree)
    (ht : 0 < G.edgeFinset.card) : IsTightTree (graphHypergraph G) := by
  classical
  have hcard := hG.card_edgeFinset
  have hn : 2 ≤ Fintype.card V := by omega
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨le_refl _, ?_, graph_tree_construction _ V G rfl hn hG⟩
  intro v
  obtain ⟨w, hvw⟩ := hG.connected.preconnected.exists_adj_of_nontrivial v
  exact ⟨{v, w}, (graphHypergraph_pair G v w).mpr hvw, by simp⟩

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The embedding-count bound for finite simple graphs and trees. -/
theorem simple_graph_counting_bound (T : SimpleGraph V) (G : SimpleGraph W)
    (hT : T.IsTree) (ht : 0 < T.edgeFinset.card) (hn : 0 < Fintype.card W) :
    (Fintype.card W : ℝ) * interpolatedFall T.edgeFinset.card
      (((2 * G.edgeFinset.card : ℕ) : ℝ) / Fintype.card W) ≤ (graphEmbeddingCount T G : ℝ) := by
  simpa only [graphHypergraph_edge_count, graphHypergraph_embeddingCount] using
    graph_counting_bound (graphHypergraph T) (graphHypergraph G) (graph_tree_isTightTree hT ht) hn

theorem simple_graph_counting_bound_falling (T : SimpleGraph V) (G : SimpleGraph W)
    (hT : T.IsTree) (ht : 0 < T.edgeFinset.card) (hn : 0 < Fintype.card W)
    (hd : (T.edgeFinset.card : ℝ) - 1 ≤ ((2 * G.edgeFinset.card : ℕ) : ℝ) / Fintype.card W) :
    (Fintype.card W : ℝ) * realFall T.edgeFinset.card
      (((2 * G.edgeFinset.card : ℕ) : ℝ) / Fintype.card W) ≤ (graphEmbeddingCount T G : ℝ) := by
  simpa only [graphHypergraph_edge_count, graphHypergraph_embeddingCount] using
    graph_counting_bound_falling (graphHypergraph T) (graphHypergraph G)
      (graph_tree_isTightTree hT ht) hn (by simpa only [graphHypergraph_edge_count] using hd)

end TightTreeCounting
