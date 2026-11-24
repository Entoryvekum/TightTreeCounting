module

public import TightTreeCounting.RootedStructure

@[expose] public section

namespace TightTreeCounting

open Finset

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem vertexUnion_map (f : V ↪ W) (l : List (Finset V)) :
    vertexUnion (l.map (fun e => e.map f)) = (vertexUnion l).map f := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons, vertexUnion_cons, ih, map_union]

theorem TightConstruction.map {r : ℕ} {l : List (Finset V)} (h : TightConstruction r l) (f : V ↪ W) :
    TightConstruction r (l.map (fun e => e.map f)) := by
  induction h with
  | single e he =>
    simpa using TightConstruction.single (e.map f) (by rwa [card_map])
  | @snoc l hl e p z hp he hz hn hpar ih =>
    have hnew : f z ∉ vertexUnion (l.map (fun e => e.map f)) := by
      rw [vertexUnion_map]
      intro h
      obtain ⟨v, hv, hvz⟩ := mem_map.mp h
      have hvz' : v = z := f.injective hvz
      exact hn (hvz' ▸ hv)
    have hparent : (e.map f).erase (f z) ⊆ p.map f := by
      intro w hw
      obtain ⟨v, hv, hvw⟩ := mem_map.mp (mem_erase.mp hw).2
      have hvz : v ≠ z := fun h => (mem_erase.mp hw).1 (hvw ▸ congrArg f h)
      exact mem_map.mpr ⟨v, hpar (mem_erase.mpr ⟨hvz, hv⟩), hvw⟩
    simpa only [List.map_append, List.map_singleton] using
      TightConstruction.snoc ih (e.map f) (p.map f) (f z)
        (List.mem_map.mpr ⟨p, hp, rfl⟩) (by rwa [card_map])
        (mem_map.mpr ⟨z, hz, rfl⟩) hnew hparent

end TightTreeCounting
