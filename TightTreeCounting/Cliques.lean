module

public import TightTreeCounting.Main

/-! Complete uniform hosts and the clique equality examples. -/

@[expose] public section

namespace TightTreeCounting

open Finset

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {r : ℕ}

def completeUniform (W : Type*) [Fintype W] (r : ℕ) : Hypergraph W r where
  edges := univ.powersetCard r
  uniform := fun e he => (mem_powersetCard.mp he).2

@[simp] theorem completeUniform_edge_count (W : Type*) [Fintype W] (r : ℕ) :
    (completeUniform W r).edges.card = (Fintype.card W).choose r := by
  simp [completeUniform]

theorem completeUniform_embeddingCount (T : Hypergraph V r) :
    T.embeddingCount (completeUniform W r) = fall (Fintype.card W) (Fintype.card V) := by
  classical
  have hall (φ : V ↪ W) : ∀ e ∈ T.edges, e.map φ ∈ (completeUniform W r).edges := by
    intro e he
    exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_map, T.uniform e he]⟩
  let e : Hypergraph.LabelledEmbedding T (completeUniform W r) ≃ (V ↪ W) :=
    ⟨Subtype.val, fun φ => ⟨φ, hall φ⟩, fun _ => rfl, fun _ => rfl⟩
  unfold Hypergraph.embeddingCount
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq, fall_eq_descFactorial]

/-- The clique equality case for a t-edge graph tree. -/
theorem clique_tree_embeddingCount (T : Hypergraph V 2) (hT : IsTightTree T) :
    T.embeddingCount (completeUniform W 2) = (Fintype.card W) * fall (Fintype.card W - 1) T.edges.card := by
  have hV : Fintype.card V = T.edges.card + 1 := by have hh := hT.vertex_count; omega
  rw [completeUniform_embeddingCount, hV]
  cases hn : Fintype.card W with
  | zero => simp [fall]
  | succ n =>
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, fall_eq_descFactorial]
    exact Nat.succ_descFactorial_succ n _

theorem clique_tree_interpolation_equality (T : Hypergraph V 2) (hT : IsTightTree T) :
    (T.embeddingCount (completeUniform W 2) : ℝ) = (Fintype.card W : ℝ) *
      interpolatedFall T.edges.card (Fintype.card W - 1 : ℕ) := by
  rw [clique_tree_embeddingCount T hT, Nat.cast_mul, interpolatedFall_nat]

section Monochromatic

variable {I : Type*} [DecidableEq I]

/-- A tight tree is connected in the exact form needed for disjoint clique hosts. -/
theorem TightConstruction.monochromatic {l : List (Finset V)} (h : TightConstruction r l)
    (hr : 2 ≤ r) (c : V → I) (hc : ∀ e ∈ l, ∃ i, ∀ v ∈ e, c v = i) :
    ∃ i, ∀ v ∈ vertexUnion l, c v = i := by
  induction h with
  | single e he =>
    obtain ⟨i, hi⟩ := hc e (by simp)
    exact ⟨i, by simpa using hi⟩
  | @snoc l hl e p z hp he hz hn hpar ih =>
    have hcl : ∀ f ∈ l, ∃ i, ∀ v ∈ f, c v = i := fun f hf => hc f (List.mem_append_left _ hf)
    obtain ⟨i, hi⟩ := ih hcl
    obtain ⟨j, hj⟩ := hc e (by simp)
    have hne : (e.erase z).Nonempty := by
      apply card_pos.mp
      have hh := card_erase_add_one hz
      omega
    obtain ⟨v, hv⟩ := hne
    have hvi : c v = i := hi v ((mem_vertexUnion v l).mpr ⟨p, hp, hpar hv⟩)
    have hvj : c v = j := hj v (mem_erase.mp hv).2
    have hji : j = i := hvj.symm.trans hvi
    refine ⟨i, ?_⟩
    intro v hv
    rw [vertexUnion_append] at hv
    rcases mem_union.mp hv with hv | hv
    · exact hi v hv
    · have hve : v ∈ e := by simpa using hv
      exact (hj v hve).trans hji

theorem IsTightTree.monochromatic (T : Hypergraph V r) (hT : IsTightTree T)
    (c : V → I) (hc : ∀ e ∈ T.edges, ∃ i, ∀ v ∈ e, c v = i) :
    ∃ i, ∀ v, c v = i := by
  obtain ⟨hr, hcover, l, hE, hl⟩ := hT
  obtain ⟨i, hi⟩ := hl.monochromatic hr c (by
    intro e he
    exact hc e (hE ▸ List.mem_toFinset.mpr he))
  refine ⟨i, ?_⟩
  intro v
  obtain ⟨e, he, hv⟩ := hcover v
  apply hi v
  exact (mem_vertexUnion v l).mpr ⟨e, List.mem_toFinset.mp (hE ▸ he), hv⟩

end Monochromatic

end TightTreeCounting
