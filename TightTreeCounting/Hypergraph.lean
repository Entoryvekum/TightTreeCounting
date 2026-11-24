module

public import TightTreeCounting.FallingFactorial
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset

/-! Simple finite uniform hypergraphs, labelled injective embeddings, and the original
construction-order definition of a tight tree. No counting conjecture is assumed. -/

@[expose] public section

namespace TightTreeCounting

open Finset

structure Hypergraph (V : Type*) (r : ℕ) where
  edges : Finset (Finset V)
  uniform : ∀ e ∈ edges, e.card = r

namespace Hypergraph

variable {V W : Type*} {r : ℕ}

abbrev LabelledEmbedding [DecidableEq W] (T : Hypergraph V r) (H : Hypergraph W r) :=
  {φ : V ↪ W // ∀ e ∈ T.edges, e.map φ ∈ H.edges}

noncomputable def embeddingCount [Fintype V] [Fintype W] [DecidableEq W]
    (T : Hypergraph V r) (H : Hypergraph W r) : ℕ :=
  Nat.card (LabelledEmbedding T H)

def shadow [DecidableEq V] (H : Hypergraph V r) : Finset (Finset V) :=
  H.edges.biUnion (fun e => e.powersetCard (r - 1))

def covers [Fintype V] (H : Hypergraph V r) : Prop :=
  ∀ v : V, ∃ e ∈ H.edges, v ∈ e

def IsEmptyHost [Fintype V] (H : Hypergraph V r) : Prop := H.edges = ∅

end Hypergraph

section TightConstruction

variable {V : Type*} [DecidableEq V]

def vertexUnion (l : List (Finset V)) : Finset V := l.foldr (· ∪ ·) ∅

@[simp] theorem vertexUnion_nil : vertexUnion ([] : List (Finset V)) = ∅ := rfl

@[simp] theorem vertexUnion_cons (e : Finset V) (l : List (Finset V)) :
    vertexUnion (e :: l) = e ∪ vertexUnion l := rfl

@[simp] theorem mem_vertexUnion (v : V) (l : List (Finset V)) :
    v ∈ vertexUnion l ↔ ∃ e ∈ l, v ∈ e := by
  induction l with
  | nil => simp
  | cons e l ih => simp [ih]

theorem vertexUnion_append (l l' : List (Finset V)) :
    vertexUnion (l ++ l') = vertexUnion l ∪ vertexUnion l' := by
  ext v
  simp only [mem_vertexUnion, List.mem_append, mem_union]
  constructor
  · rintro ⟨e, he | he, hv⟩
    · exact Or.inl ⟨e, he, hv⟩
    · exact Or.inr ⟨e, he, hv⟩
  · rintro (⟨e, he, hv⟩ | ⟨e, he, hv⟩)
    · exact ⟨e, Or.inl he, hv⟩
    · exact ⟨e, Or.inr he, hv⟩

/-- A construction certificate that adds one fresh vertex with each new edge. -/
inductive TightConstruction (r : ℕ) : List (Finset V) → Prop
  | single (e : Finset V) (he : e.card = r) : TightConstruction r [e]
  | snoc {l : List (Finset V)} (hl : TightConstruction r l)
      (e p : Finset V) (z : V) (hp : p ∈ l) (he : e.card = r)
      (hz : z ∈ e) (hnew : z ∉ vertexUnion l) (hparent : e.erase z ⊆ p) :
      TightConstruction r (l ++ [e])

def IsTightTree [Fintype V] {r : ℕ} (T : Hypergraph V r) : Prop :=
  2 ≤ r ∧ T.covers ∧ ∃ l : List (Finset V), l.toFinset = T.edges ∧ TightConstruction r l

theorem TightConstruction.nonempty {r : ℕ} {l : List (Finset V)}
    (h : TightConstruction r l) : l ≠ [] := by
  cases h <;> simp

theorem TightConstruction.nodup {r : ℕ} {l : List (Finset V)}
    (h : TightConstruction r l) : l.Nodup := by
  induction h with
  | single e he => simp
  | @snoc l hl e p z hp he hz hnew hparent ih =>
    have hen : e ∉ l := by
      intro hem
      exact hnew ((mem_vertexUnion z l).mpr ⟨e, hem, hz⟩)
    simp only [List.nodup_append, ih, List.nodup_singleton, List.mem_singleton,
      forall_eq, ne_eq, true_and]
    intro a ha heq
    exact hen (heq ▸ ha)

theorem TightConstruction.uniform {r : ℕ} {l : List (Finset V)}
    (h : TightConstruction r l) : ∀ e ∈ l, e.card = r := by
  induction h with
  | single e he => simpa using he
  | @snoc l hl e p z hp he hz hnew hparent ih =>
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact ih f hf
    · simpa only [List.mem_singleton.mp hf] using he

theorem TightConstruction.vertex_count {r : ℕ} {l : List (Finset V)}
    (h : TightConstruction r l) : (vertexUnion l).card + 1 = r + l.length := by
  induction h with
  | single e he => simp [he]
  | @snoc l hl e p z hp he hz hnew hparent ih =>
    have hmem : ∀ x ∈ e, x = z ∨ x ∈ vertexUnion l := by
      intro x hx
      by_cases hxz : x = z
      · exact Or.inl hxz
      · exact Or.inr ((mem_vertexUnion x l).mpr ⟨p, hp, hparent (mem_erase.mpr ⟨hxz, hx⟩)⟩)
    have hunion : vertexUnion (l ++ [e]) = insert z (vertexUnion l) := by
      ext x
      simp only [vertexUnion_append, vertexUnion_cons, vertexUnion_nil, union_empty,
        mem_union, mem_insert]
      constructor
      · rintro (hx | hx)
        · exact Or.inr hx
        · exact hmem x hx
      · rintro (rfl | hx)
        · exact Or.inr hz
        · exact Or.inl hx
    rw [hunion, card_insert_of_notMem hnew]
    simp only [List.length_append, List.length_singleton]
    omega

theorem IsTightTree.edges_nonempty [Fintype V] {r : ℕ} {T : Hypergraph V r}
    (hT : IsTightTree T) : T.edges.Nonempty := by
  obtain ⟨hr, hcover, l, hedges, hl⟩ := hT
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil l (TightConstruction.nonempty hl)
  exact ⟨e, hedges ▸ List.mem_toFinset.mpr he⟩

theorem IsTightTree.vertex_count [Fintype V] {r : ℕ} {T : Hypergraph V r}
    (hT : IsTightTree T) : Fintype.card V + 1 = r + T.edges.card := by
  obtain ⟨hr, hcover, l, hedges, hl⟩ := hT
  have hUnion : vertexUnion l = univ := by
    ext v
    simp only [mem_vertexUnion, mem_univ, iff_true]
    obtain ⟨e, he, hv⟩ := hcover v
    exact ⟨e, List.mem_toFinset.mp (by rwa [hedges]), hv⟩
  have hcard := hl.vertex_count
  rw [hUnion, card_univ] at hcard
  have hlen : l.length = T.edges.card := by
    rw [← hedges, List.toFinset_card_of_nodup hl.nodup]
  rwa [hlen] at hcard

end TightConstruction

end TightTreeCounting
