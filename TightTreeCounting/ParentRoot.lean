module

public import TightTreeCounting.SupportedLeaf

@[expose] public section

namespace TightTreeCounting

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

theorem exists_compatible_parent_root (p : Finset V) (β : Fin (r + 1) ↪ V)
    (i : Fin (r + 1)) (hp : p.card = r + 1) (hzp : β i ∉ p)
    (hpar : (univ.map β).erase (β i) ⊆ p) :
    ∃ α : Fin (r + 1) ↪ V, univ.map α = p ∧ ∀ j, j ≠ i → α j = β j := by
  have hz : β i ∈ univ.map β := mem_map.mpr ⟨i, mem_univ _, rfl⟩
  obtain ⟨w, hw, hwn, hback⟩ := reverse_leaf p (univ.map β) (β i) hz hzp hpar (by simp [hp])
  have hwc : w ∉ univ.map (deleteRoot β i) := by
    rw [deleteRoot_image]
    exact fun h => hwn (mem_erase.mp h).2
  let α := insertRoot (deleteRoot β i) i w hwc
  refine ⟨α, ?_, ?_⟩
  · apply eq_of_subset_of_card_le
    · rw [insertRoot_image, deleteRoot_image]
      exact insert_subset hw hpar
    · simp [hp]
  · intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    exact insertRoot_succAbove (deleteRoot β i) i w hwc k

end TightTreeCounting
