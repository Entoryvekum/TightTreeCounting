module

public import TightTreeCounting.Hypergraph

/-! A recursive structure theorem for every specified root edge, proved directly from
the original edge-addition definition. No stronger tight-tree definition is assumed. -/

@[expose] public section

namespace TightTreeCounting

open Finset

section RootedStructure

variable {V : Type*} [DecidableEq V]

def edgeVertices (E : Finset (Finset V)) : Finset V := E.biUnion id

theorem mem_edgeVertices {E : Finset (Finset V)} {v : V} :
    v ∈ edgeVertices E ↔ ∃ e ∈ E, v ∈ e := by simp [edgeVertices]

theorem edge_subset_vertices {E : Finset (Finset V)} {e : Finset V} (he : e ∈ E) :
    e ⊆ edgeVertices E := fun _ hv => mem_edgeVertices.mpr ⟨e, he, hv⟩

@[simp] theorem edgeVertices_singleton (e : Finset V) : edgeVertices {e} = e := by simp [edgeVertices]

@[simp] theorem edgeVertices_union (E F : Finset (Finset V)) :
    edgeVertices (E ∪ F) = edgeVertices E ∪ edgeVertices F := by
  ext v
  simp only [mem_edgeVertices, mem_union, or_and_right, exists_or]

@[simp] theorem edgeVertices_insert (e : Finset V) (E : Finset (Finset V)) :
    edgeVertices (insert e E) = e ∪ edgeVertices E := by simp [edgeVertices]

theorem edgeVertices_list (l : List (Finset V)) : edgeVertices l.toFinset = vertexUnion l := by
  ext v
  simp only [mem_edgeVertices, mem_vertexUnion, List.mem_toFinset]

theorem leaf_vertices {E : Finset (Finset V)} {p e : Finset V} {z : V}
    (hp : p ∈ E) (hz : z ∈ e) (hparent : e.erase z ⊆ p) :
    edgeVertices (insert e E) = insert z (edgeVertices E) := by
  ext v
  simp only [edgeVertices_insert, mem_union, mem_insert]
  constructor
  · rintro (hv | hv)
    · by_cases hvz : v = z
      · exact Or.inl hvz
      · exact Or.inr (edge_subset_vertices hp (hparent (mem_erase.mpr ⟨hvz, hv⟩)))
    · exact Or.inr hv
  · rintro (rfl | hv)
    · exact Or.inl hz
    · exact Or.inr hv

theorem reverse_leaf (e f : Finset V) (z : V) (hz : z ∈ f) (hze : z ∉ e)
    (hparent : f.erase z ⊆ e) (hcard : e.card = f.card) :
    ∃ w ∈ e, w ∉ f ∧ e.erase w ⊆ f := by
  have hsmall := card_erase_add_one hz
  have hn : ¬e ⊆ f.erase z := by
    intro h
    have hh := card_le_card h
    omega
  obtain ⟨w, hw, hwn⟩ := not_subset.mp hn
  have hwz : w ≠ z := fun h => hze (h ▸ hw)
  have hwf : w ∉ f := fun h => hwn (mem_erase.mpr ⟨hwz, h⟩)
  have hsub : f.erase z ⊆ e.erase w := by
    intro v hv
    exact mem_erase.mpr ⟨fun h => hwf (h ▸ (mem_erase.mp hv).2), hparent hv⟩
  have heq : f.erase z = e.erase w := by
    apply eq_of_subset_of_card_le hsub
    have hh := card_erase_add_one hw
    omega
  exact ⟨w, hw, hwf, heq ▸ erase_subset z f⟩

inductive RootedTree (r : ℕ) : Finset (Finset V) → Finset V → Prop
  | single (e : Finset V) (he : e.card = r) : RootedTree r {e} e
  | extend {E : Finset (Finset V)} {p : Finset V} (old : RootedTree r E p)
      (e : Finset V) (z : V) (he : e.card = r) (hz : z ∈ e)
      (hnew : z ∉ edgeVertices E) (hparent : e.erase z ⊆ p) : RootedTree r (insert e E) e
  | glue {E F : Finset (Finset V)} {e : Finset V} (left : RootedTree r E e)
      (right : RootedTree r F e) (hinter : edgeVertices E ∩ edgeVertices F = e) :
      RootedTree r (E ∪ F) e

theorem RootedTree.root_mem {r : ℕ} {E : Finset (Finset V)} {e : Finset V}
    (h : RootedTree r E e) : e ∈ E := by
  induction h with
  | single => simp
  | extend => exact mem_insert_self _ _
  | glue h1 h2 hi ih1 ih2 => exact mem_union_left _ ih1

theorem RootedTree.root_card {r : ℕ} {E : Finset (Finset V)} {e : Finset V}
    (h : RootedTree r E e) : e.card = r := by
  induction h with
  | single e he => exact he
  | extend h e z he hz hn hp ih => exact he
  | glue h1 h2 hi ih1 ih2 => exact ih1

theorem RootedTree.uniform {r : ℕ} {E : Finset (Finset V)} {e : Finset V}
    (h : RootedTree r E e) : ∀ f ∈ E, f.card = r := by
  induction h with
  | single e he => intro f hf; simpa only [mem_singleton.mp hf] using he
  | extend h e z he hz hn hp ih =>
    intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact he
    · exact ih f hf
  | glue h1 h2 hi ih1 ih2 =>
    intro f hf
    exact (mem_union.mp hf).elim (ih1 f) (ih2 f)

theorem RootedTree.shared_edges {r : ℕ} {E F : Finset (Finset V)} {e : Finset V}
    (hE : RootedTree r E e) (hF : RootedTree r F e)
    (hi : edgeVertices E ∩ edgeVertices F = e) : E ∩ F = {e} := by
  ext f
  rw [mem_inter, mem_singleton]
  constructor
  · rintro ⟨hfE, hfF⟩
    have hsub : f ⊆ e := by
      intro v hv
      rw [← hi]
      exact mem_inter.mpr ⟨edge_subset_vertices hfE hv, edge_subset_vertices hfF hv⟩
    apply eq_of_subset_of_card_le hsub
    rw [hE.root_card, hE.uniform f hfE]
  · rintro rfl
    exact ⟨hE.root_mem, hF.root_mem⟩

theorem RootedTree.vertex_count {r : ℕ} {E : Finset (Finset V)} {e : Finset V}
    (h : RootedTree r E e) : (edgeVertices E).card + 1 = r + E.card := by
  induction h with
  | single e he => simp [he]
  | @extend E p old e z he hz hn hp ih =>
    have heE : e ∉ E := fun h => hn (edge_subset_vertices h hz)
    rw [leaf_vertices old.root_mem hz hp, card_insert_of_notMem hn, card_insert_of_notMem heE]
    omega
  | @glue E F e left right hi ihl ihr =>
    have hV := card_union_add_card_inter (edgeVertices E) (edgeVertices F)
    rw [hi, left.root_card] at hV
    have hEF := card_union_add_card_inter E F
    rw [left.shared_edges right hi, card_singleton] at hEF
    rw [edgeVertices_union]
    omega

theorem RootedTree.graft_at_root {r : ℕ} {E : Finset (Finset V)} {e : Finset V}
    (h : RootedTree r E e) (f : Finset V) (z : V) (hf : f.card = r) (hz : z ∈ f)
    (hnew : z ∉ edgeVertices E) (hparent : f.erase z ⊆ e) : RootedTree r (insert f E) e := by
  have heU := edge_subset_vertices h.root_mem
  have hze : z ∉ e := fun hz => hnew (heU hz)
  obtain ⟨w, hw, hwf, hback⟩ := reverse_leaf e f z hz hze hparent (h.root_card.trans hf.symm)
  have hpair : RootedTree r (insert f {e}) e := by
    have hh := RootedTree.extend (RootedTree.single f hf) e w h.root_card hw
      (by simpa using hwf) hback
    rwa [pair_comm e f] at hh
  have hpairU : edgeVertices (insert f {e}) = insert z e := by
    simpa using leaf_vertices (mem_singleton_self e) hz hparent
  have hinter : edgeVertices E ∩ edgeVertices (insert f {e}) = e := by
    rw [hpairU]
    ext v
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨hv, rfl | hv⟩
      · exact (hnew hv).elim
      · exact hv
    · intro hv
      exact ⟨heU hv, Or.inr hv⟩
  have hh := RootedTree.glue h hpair hinter
  have heq : E ∪ insert f {e} = insert f E := by
    ext g
    simp only [mem_union, mem_insert, mem_singleton]
    constructor
    · rintro (hg | rfl | rfl)
      · exact Or.inr hg
      · exact Or.inl rfl
      · exact Or.inr h.root_mem
    · rintro (rfl | hg)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hg
  rwa [heq] at hh

/-- Adding a leaf at any edge preserves the recursive description at an arbitrary root. -/
theorem RootedTree.add_leaf {r : ℕ} {E : Finset (Finset V)} {e : Finset V}
    (h : RootedTree r E e) (p f : Finset V) (z : V) (hp : p ∈ E)
    (hf : f.card = r) (hz : z ∈ f) (hnew : z ∉ edgeVertices E) (hparent : f.erase z ⊆ p) :
    RootedTree r (insert f E) e := by
  induction h generalizing p f z with
  | single e he =>
    have hpe : p = e := mem_singleton.mp hp
    subst p
    exact (RootedTree.single e he).graft_at_root f z hf hz hnew hparent
  | @extend E e' old e w he hw hn hback ih =>
    by_cases hpe : p = e
    · subst p
      exact (RootedTree.extend old e w he hw hn hback).graft_at_root f z hf hz hnew hparent
    · have hp0 : p ∈ E := (mem_insert.mp hp).resolve_left hpe
      have hnz : z ∉ edgeVertices E := by
        intro h
        exact hnew (by rw [edgeVertices_insert]; exact mem_union_right _ h)
      have hs := ih p f z hp0 hf hz hnz hparent
      have hwz : w ≠ z := by
        intro h
        apply hnew
        rw [← h]
        exact edge_subset_vertices (mem_insert_self e E) hw
      have hn' : w ∉ edgeVertices (insert f E) := by
        rw [edgeVertices_insert]
        intro h
        rcases mem_union.mp h with h | h
        · exact hn (edge_subset_vertices hp0 (hparent (mem_erase.mpr ⟨hwz, h⟩)))
        · exact hn h
      have hh := RootedTree.extend hs e w he hw hn' hback
      simpa only [insert_comm] using hh
  | @glue E F e left right hi ihl ihr =>
    have hnE : z ∉ edgeVertices E := by
      intro h
      exact hnew (by rw [edgeVertices_union]; exact mem_union_left _ h)
    have hnF : z ∉ edgeVertices F := by
      intro h
      exact hnew (by rw [edgeVertices_union]; exact mem_union_right _ h)
    rcases mem_union.mp hp with hp | hp
    · have hs := ihl p f z hp hf hz hnE hparent
      have hU := leaf_vertices hp hz hparent
      have hi' : edgeVertices (insert f E) ∩ edgeVertices F = e := by
        rw [hU]
        calc
          _ = edgeVertices E ∩ edgeVertices F := by
            ext v
            by_cases hv : v = z
            · subst v
              simp [hnF]
            · simp [hv]
          _ = e := hi
      have hh := RootedTree.glue hs right hi'
      simpa only [insert_union] using hh
    · have hs := ihr p f z hp hf hz hnF hparent
      have hU := leaf_vertices hp hz hparent
      have hi' : edgeVertices E ∩ edgeVertices (insert f F) = e := by
        rw [hU]
        calc
          _ = edgeVertices E ∩ edgeVertices F := by
            ext v
            by_cases hv : v = z
            · subst v
              simp [hnE]
            · simp [hv]
          _ = e := hi
      have hh := RootedTree.glue left hs hi'
      simpa only [union_insert] using hh

/-- Every edge in an original tight construction can be specified as the recursive root. -/
theorem TightConstruction.rootedTree {r : ℕ} {l : List (Finset V)}
    (h : TightConstruction r l) : ∀ e ∈ l.toFinset, RootedTree r l.toFinset e := by
  induction h with
  | single e he =>
    intro f hf
    have hf' : f = e := by simpa using hf
    subst f
    simpa using RootedTree.single e he
  | @snoc l hl f p z hp hf hz hn hparent ih =>
    intro e he
    have hlist : (l ++ [f]).toFinset = insert f l.toFinset := by simp
    rw [hlist] at he ⊢
    have hn' : z ∉ edgeVertices l.toFinset := by rwa [edgeVertices_list]
    have hp' : p ∈ l.toFinset := List.mem_toFinset.mpr hp
    rcases mem_insert.mp he with rfl | he
    · exact RootedTree.extend (ih p hp') e z hf hz hn' hparent
    · exact (ih e he).add_leaf p f z hp' hf hz hn' hparent

theorem IsTightTree.rootedTree [Fintype V] {r : ℕ} {T : Hypergraph V r}
    (hT : IsTightTree T) (e : Finset V) (he : e ∈ T.edges) : RootedTree r T.edges e := by
  obtain ⟨hr, hc, l, hE, hl⟩ := hT
  rw [← hE] at he ⊢
  exact hl.rootedTree e he

end RootedStructure

end TightTreeCounting
