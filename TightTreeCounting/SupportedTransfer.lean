module

public import TightTreeCounting.SupportedLeaf

@[expose] public section

namespace TightTreeCounting

open Finset

section SupportedTransfer

variable {V W : Type*} [Fintype V] [Fintype W] [decV : DecidableEq V] [decW : DecidableEq W] {r : ℕ}

set_option maxHeartbeats 2000000

theorem completedRoot_common (H : Hypergraph W (r + 1)) (i : Fin (r + 1))
    (u : RootState H) (b : rootCompletions H (projectedRoot H i u)) :
    ∀ j, j ≠ i → (completedRoot H i (projectedRoot H i u) b).val j = u.val j := by
  intro j hj
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
  rw [show (completedRoot H i (projectedRoot H i u) b).val =
    insertRoot (projectedRoot H i u).val i b.val (mem_filter.mp b.property).2.1 from rfl,
    insertRoot_succAbove]
  rfl

theorem supportedCoeff_transfer_le (E : Finset (Finset V)) (H : Hypergraph W (r + 1))
    (α β : Fin (r + 1) ↪ V) (hp : univ.map α ∈ E) (i : Fin (r + 1))
    (hc : ∀ j, j ≠ i → α j = β j) (hn : β i ∉ edgeVertices E)
    (u : RootState H) (S : Finset W) (haS : u.val i ∉ S) :
    coordinateTransfer H i (supportedCoeff E H α hp) u S ≤
      supportedCoeff (insert (univ.map β) E) H β (mem_insert_self _ _) u S := by
  classical
  let : DecidableEq V := decV
  let : DecidableEq W := decW
  let c := projectedRoot H i u
  let B := S ∩ rootCompletions H c
  let v := fun b : B => completedRoot H i c ⟨b.val, (mem_inter.mp b.property).2⟩
  let A := fun b : B => univ.filter (fun φ : SupportedEmbedding E H =>
    rootOfSupported E H α hp φ = v b ∧ supportedInternal E H α hp φ = S.erase b.val)
  let X := Σ b : B, ↥(A b)
  let Δ := univ.filter (fun θ : SupportedEmbedding (insert (univ.map β) E) H =>
    rootOfSupported (insert (univ.map β) E) H β (mem_insert_self _ _) θ = u ∧
      supportedInternal (insert (univ.map β) E) H β (mem_insert_self _ _) θ = S)
  have hvb : ∀ b : B, (v b).val i = b.val := by
    intro b
    exact completedRoot_pivot H i c _
  have hvc : ∀ b : B, ∀ j, j ≠ i → (v b).val j = u.val j := by
    intro b
    exact completedRoot_common H i u _
  have hφ : ∀ x : X, rootOfSupported E H α hp x.2.val = v x.1 ∧
      supportedInternal E H α hp x.2.val = S.erase x.1.val := by
    intro x
    have hh := x.2.property
    simpa only [A, mem_filter, mem_univ, true_and] using hh
  have hfresh : ∀ x : X, ∀ y, x.2.val.val y ≠ u.val i := by
    intro x
    apply supported_fresh E H α hp i x.2.val u (v x.1) (hφ x).1 (hvc x.1) S
    · rw [hvb]
      exact (mem_inter.mp x.1.property).1
    · exact haS
    · rw [(hφ x).2]
      exact erase_subset _ _
  let m : X → Δ := fun x => by
    let θ := leafSupported E H α β hp i hc hn x.2.val u (v x.1) (hφ x).1 (hvc x.1) (hfresh x)
    refine ⟨θ, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
    · exact leafSupported_root E H α β hp i hc hn x.2.val u (v x.1) (hφ x).1 (hvc x.1) (hfresh x)
    · apply leafSupported_internal E H α β hp i hc hn x.2.val u (v x.1)
        (hφ x).1 (hvc x.1) (hfresh x) S
      · rw [hvb]
        exact (mem_inter.mp x.1.property).1
      · rw [hvb]
        exact (hφ x).2
  have hm : Function.Injective m := by
    intro x y hxy
    have he : x.2.val = y.2.val := by
      apply Subtype.ext
      apply Function.Embedding.ext
      intro z
      have hh := congrArg (fun θ : Δ => θ.val.val
        ⟨z.val, by rw [leafDomain_eq E α β hp i hc]; exact mem_insert_of_mem z.property⟩) hxy
      change leafMap E α β hp i hc x.2.val.val (u.val i) (hfresh x) _ =
        leafMap E α β hp i hc y.2.val.val (u.val i) (hfresh y) _ at hh
      simpa only [leafMap_old E α β hp i hc hn] using hh
    have hb : x.1 = y.1 := by
      apply Subtype.ext
      calc
        x.1.val = (v x.1).val i := (hvb x.1).symm
        _ = (rootOfSupported E H α hp x.2.val).val i := congrArg (fun t : RootState H => t.val i) (hφ x).1.symm
        _ = (rootOfSupported E H α hp y.2.val).val i := by rw [he]
        _ = (v y.1).val i := congrArg (fun t : RootState H => t.val i) (hφ y).1
        _ = y.1.val := hvb y.1
    apply Sigma.ext hb
    exact (Subtype.heq_iff_coe_eq (by intro φ; rw [hb])).mpr he
  have hcard : Fintype.card X ≤ Δ.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective m hm
  have hcount : coordinateTransfer H i (supportedCoeff E H α hp) u S = Fintype.card X := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe]
    change (∑ b ∈ S ∩ rootCompletions H c,
      coordinateFamily H i (supportedCoeff E H α hp) c b (S.erase b)) = ∑ b : B, (A b).card
    rw [← sum_coe_sort]
    apply sum_congr rfl
    intro b hb
    rw [coordinateFamily_eval H i (supportedCoeff E H α hp) c
      ⟨b.val, (mem_inter.mp b.property).2⟩]
    unfold supportedCoeff
    congr 1
  rw [hcount]
  exact hcard

end SupportedTransfer

end TightTreeCounting
