module

public import TightTreeCounting.SupportedLeafRestriction
public import TightTreeCounting.SupportedTransfer

/-! Exact masked root-transfer identities for embedding coefficients. -/

@[expose] public section

namespace TightTreeCounting

open Finset

variable {V W : Type*} [Fintype V] [Fintype W] [decV : DecidableEq V] [decW : DecidableEq W] {r : ℕ}

set_option maxHeartbeats 2000000

theorem supportedCoeff_le_transfer (E : Finset (Finset V)) (H : Hypergraph W (r + 1))
    (α β : Fin (r + 1) ↪ V) (hp : univ.map α ∈ E) (i : Fin (r + 1))
    (hc : ∀ j, j ≠ i → α j = β j) (hn : β i ∉ edgeVertices E)
    (u : RootState H) (S : Finset W) :
    supportedCoeff (insert (univ.map β) E) H β (mem_insert_self _ _) u S ≤
      coordinateTransfer H i (supportedCoeff E H α hp) u S := by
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
  have hθ : ∀ θ : Δ, rootOfSupported _ H β (mem_insert_self _ _) θ.val = u ∧
      supportedInternal _ H β (mem_insert_self _ _) θ.val = S := by
    intro θ
    have hh := θ.property
    simpa only [Δ, mem_filter, mem_univ, true_and] using hh
  let m : Δ → X := fun θ => by
    let φ := restrictSupported E _ (subset_insert _ _) H θ.val
    let w := rootOfSupported E H α hp φ
    have hsup := leaf_restriction_support E H α β hp i hc hn θ.val
    have hdata := leaf_restriction_completion E H α β hp i hc θ.val u (hθ θ).1
    let hbN := Classical.choose hdata
    have hcomp := Classical.choose_spec hdata
    have hbS : w.val i ∈ S := by rw [← (hθ θ).2]; exact hsup.1
    let b : B := ⟨w.val i, mem_inter.mpr ⟨hbS, hbN⟩⟩
    refine ⟨b, φ, ?_⟩
    simp only [A, mem_filter, mem_univ, true_and]
    refine ⟨hcomp.symm, ?_⟩
    have hh := hsup.2
    rw [(hθ θ).2] at hh
    exact hh
  have hm : Function.Injective m := by
    intro θ ψ he
    have hRestr : restrictSupported E _ (subset_insert _ _) H θ.val =
        restrictSupported E _ (subset_insert _ _) H ψ.val :=
      congrArg (fun x : X => x.2.val) he
    apply Subtype.ext
    exact leaf_restriction_injective E H α β hp i hc u θ.val ψ.val (hθ θ).1 (hθ ψ).1 hRestr
  have hcard : Δ.card ≤ Fintype.card X := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective m hm
  have hcount : coordinateTransfer H i (supportedCoeff E H α hp) u S = Fintype.card X := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe]
    change (∑ b ∈ S ∩ rootCompletions H c,
      coordinateFamily H i (supportedCoeff E H α hp) c b (S.erase b)) = ∑ b : B, (A b).card
    rw [← sum_coe_sort]
    apply sum_congr rfl
    intro b hb
    rw [coordinateFamily_eval H i (supportedCoeff E H α hp) c ⟨b.val, (mem_inter.mp b.property).2⟩]
    unfold supportedCoeff
    congr 1
  rw [hcount]
  exact hcard

theorem supportedCoeff_transfer_eq_of_not_mem (E : Finset (Finset V)) (H : Hypergraph W (r + 1))
    (α β : Fin (r + 1) ↪ V) (hp : univ.map α ∈ E) (i : Fin (r + 1))
    (hc : ∀ j, j ≠ i → α j = β j) (hn : β i ∉ edgeVertices E)
    (u : RootState H) (S : Finset W) (ha : u.val i ∉ S) :
    coordinateTransfer H i (supportedCoeff E H α hp) u S =
      supportedCoeff (insert (univ.map β) E) H β (mem_insert_self _ _) u S :=
  le_antisymm (supportedCoeff_transfer_le E H α β hp i hc hn u S ha)
    (supportedCoeff_le_transfer E H α β hp i hc hn u S)

def maskedCoordinateTransfer (H : Hypergraph W (r + 1)) (i : Fin (r + 1))
    (F : RootState H → Coeff (V := W)) (u : RootState H) (S : Finset W) : ℕ :=
  if u.val i ∈ S then 0 else coordinateTransfer H i F u S

/-- The coefficientwise leaf-extension identity, including the specialization x_a=0. -/
theorem supportedCoeff_maskedTransfer_eq (E : Finset (Finset V)) (H : Hypergraph W (r + 1))
    (α β : Fin (r + 1) ↪ V) (hp : univ.map α ∈ E) (i : Fin (r + 1))
    (hc : ∀ j, j ≠ i → α j = β j) (hn : β i ∉ edgeVertices E) (u : RootState H) :
    maskedCoordinateTransfer H i (supportedCoeff E H α hp) u =
      supportedCoeff (insert (univ.map β) E) H β (mem_insert_self _ _) u := by
  funext S
  by_cases ha : u.val i ∈ S
  · rw [maskedCoordinateTransfer, ite_eq_left ha, supportedCoeff_avoids _ H β _ u i S ha]
  · rw [maskedCoordinateTransfer, ite_eq_right ha]
    exact supportedCoeff_transfer_eq_of_not_mem E H α β hp i hc hn u S ha

end TightTreeCounting
