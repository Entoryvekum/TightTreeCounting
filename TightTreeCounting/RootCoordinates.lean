module

public import TightTreeCounting.RootStates
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fin.Tuple.Basic

/-! Deleting and inserting an ordered root coordinate and the shadow projection fibres. -/

@[expose] public section

namespace TightTreeCounting

open Finset

section RootCoordinates

variable {W : Type*} [Fintype W] [decW : DecidableEq W] {r : ℕ}

def deleteRoot (u : Fin (r + 1) ↪ W) (i : Fin (r + 1)) : Fin r ↪ W :=
  i.succAboveEmb.trans u

def insertRoot (c : Fin r ↪ W) (i : Fin (r + 1)) (a : W) (ha : a ∉ univ.map c) :
    Fin (r + 1) ↪ W where
  toFun := Fin.insertNth i a c
  inj' := by
    intro j k he
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · exact hk.symm
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at he
      exact (ha (mem_map.mpr ⟨k', mem_univ _, he.symm⟩)).elim
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
      by_cases hk : k = i
      · subst k
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at he
        exact (ha (mem_map.mpr ⟨j', mem_univ _, he⟩)).elim
      · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
        simp only [Fin.insertNth_apply_succAbove] at he
        exact congrArg i.succAbove (c.injective he)

@[simp] theorem insertRoot_pivot (c : Fin r ↪ W) (i : Fin (r + 1)) (a : W) (ha) :
    insertRoot c i a ha i = a := by
  change Fin.insertNth (α := fun _ => W) i a (fun j => c j) i = a
  exact Fin.insertNth_apply_same _ _ _

@[simp] theorem insertRoot_succAbove (c : Fin r ↪ W) (i : Fin (r + 1)) (a : W) (ha) (j : Fin r) :
    insertRoot c i a ha (i.succAbove j) = c j := by
  change Fin.insertNth (α := fun _ => W) i a (fun j => c j) (i.succAbove j) = c j
  exact Fin.insertNth_apply_succAbove _ _ _ _

@[simp] theorem delete_insertRoot (c : Fin r ↪ W) (i : Fin (r + 1)) (a : W) (ha) :
    deleteRoot (insertRoot c i a ha) i = c := by
  apply Function.Embedding.ext
  intro j
  exact insertRoot_succAbove c i a ha j

theorem deleteRoot_image (u : Fin (r + 1) ↪ W) (i : Fin (r + 1)) :
    univ.map (deleteRoot u i) = (univ.map u).erase (u i) := by
  ext w
  constructor
  · intro hw
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hw
    exact mem_erase.mpr ⟨fun h => Fin.succAbove_ne i j (u.injective h),
      mem_map.mpr ⟨i.succAbove j, mem_univ _, rfl⟩⟩
  · intro hw
    obtain ⟨j, hj, hjw⟩ := mem_map.mp (mem_erase.mp hw).2
    have hji : j ≠ i := fun h => (mem_erase.mp hw).1 (hjw ▸ congrArg u h)
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji
    exact mem_map.mpr ⟨j', mem_univ _, hjw⟩

theorem insertRoot_image (c : Fin r ↪ W) (i : Fin (r + 1)) (a : W) (ha) :
    univ.map (insertRoot c i a ha) = insert a (univ.map c) := by
  ext w
  constructor
  · intro hw
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hw
    by_cases hji : j = i
    · subst j
      simp only [insertRoot_pivot, mem_insert, true_or]
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji
      apply mem_insert_of_mem
      exact mem_map.mpr ⟨j', mem_univ _, (insertRoot_succAbove c i a ha j').symm⟩
  · intro hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_map.mpr ⟨i, mem_univ _, insertRoot_pivot _ _ _ _⟩
    · obtain ⟨j, hj, rfl⟩ := mem_map.mp hw
      exact mem_map.mpr ⟨i.succAbove j, mem_univ _, insertRoot_succAbove c i a ha j⟩

theorem insert_deleteRoot (u : Fin (r + 1) ↪ W) (i : Fin (r + 1)) :
    insertRoot (deleteRoot u i) i (u i)
      (by rw [deleteRoot_image]; exact notMem_erase _ _) = u := by
  apply Function.Embedding.ext
  intro j
  by_cases hji : j = i
  · subst j
    exact insertRoot_pivot _ _ _ _
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji
    exact insertRoot_succAbove _ _ _ _ _

def shadowGraph (H : Hypergraph W (r + 1)) : Hypergraph W r where
  edges := H.shadow
  uniform := by
    intro e he
    obtain ⟨f, hf, he⟩ := mem_biUnion.mp he
    exact (mem_powersetCard.mp he).2.trans (by omega)

def projectedRoot (H : Hypergraph W (r + 1)) (i : Fin (r + 1)) (u : RootState H) :
    RootState (shadowGraph H) :=
  ⟨deleteRoot u.val i, by
    apply mem_biUnion.mpr
    refine ⟨univ.map u.val, u.property, mem_powersetCard.mpr ⟨?_, ?_⟩⟩
    · rw [deleteRoot_image]
      exact erase_subset _ _
    · simp⟩

def rootCompletions (H : Hypergraph W (r + 1)) (c : RootState (shadowGraph H)) : Finset W :=
  univ.filter (fun a => a ∉ univ.map c.val ∧ insert a (univ.map c.val) ∈ H.edges)

def completedRoot (H : Hypergraph W (r + 1)) (i : Fin (r + 1))
    (c : RootState (shadowGraph H)) (a : rootCompletions H c) : RootState H :=
  ⟨insertRoot c.val i a.val (mem_filter.mp a.property).2.1, by
    rw [insertRoot_image]
    exact (mem_filter.mp a.property).2.2⟩

@[simp] theorem projected_completedRoot (H : Hypergraph W (r + 1)) (i : Fin (r + 1))
    (c : RootState (shadowGraph H)) (a : rootCompletions H c) :
    projectedRoot H i (completedRoot H i c a) = c := by
  apply Subtype.ext
  exact delete_insertRoot c.val i a.val (mem_filter.mp a.property).2.1

@[simp] theorem completedRoot_pivot (H : Hypergraph W (r + 1)) (i : Fin (r + 1))
    (c : RootState (shadowGraph H)) (a : rootCompletions H c) :
    (completedRoot H i c a).val i = a.val :=
  insertRoot_pivot c.val i a.val (mem_filter.mp a.property).2.1

def assembleCoordinateRoot (H : Hypergraph W (r + 1)) (i : Fin (r + 1))
    (p : Σ c : RootState (shadowGraph H), rootCompletions H c) : RootState H :=
  completedRoot H i p.1 p.2

theorem assembleCoordinateRoot_bijective (H : Hypergraph W (r + 1)) (i : Fin (r + 1)) :
    Function.Bijective (assembleCoordinateRoot H i) := by
  classical
  let : DecidableEq W := decW
  constructor
  · rintro ⟨c, a⟩ ⟨d, b⟩ he
    have hc : c = d := by
      have hh := congrArg (projectedRoot H i) he
      simpa only [assembleCoordinateRoot, projected_completedRoot] using hh
    subst d
    have hab : a = b := by
      apply Subtype.ext
      have hh := congrArg (fun u : RootState H => u.val i) he
      simpa only [assembleCoordinateRoot, completedRoot_pivot] using hh
    subst b
    rfl
  · intro u
    let c := projectedRoot H i u
    have himage : univ.map c.val = (univ.map u.val).erase (u.val i) := deleteRoot_image u.val i
    have hai : u.val i ∈ univ.map u.val := mem_map.mpr ⟨i, mem_univ _, rfl⟩
    have ha : u.val i ∈ rootCompletions H c := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_, ?_⟩
      · rw [himage]
        exact notMem_erase _ _
      · rw [himage, insert_erase hai]
        exact u.property
    refine ⟨⟨c, ⟨u.val i, ha⟩⟩, ?_⟩
    apply Subtype.ext
    exact insert_deleteRoot u.val i

noncomputable def rootFiberEquiv (H : Hypergraph W (r + 1)) (i : Fin (r + 1)) :
    RootState H ≃ Σ c : RootState (shadowGraph H), rootCompletions H c :=
  (Equiv.ofBijective (assembleCoordinateRoot H i) (assembleCoordinateRoot_bijective H i)).symm

theorem projection_card (H : Hypergraph W (r + 1)) :
    Fintype.card (RootState (shadowGraph H)) = r.factorial * H.shadow.card :=
  rootState_card (shadowGraph H)

end RootCoordinates

end TightTreeCounting
