module

public import TightTreeCounting.RealTreeInvariant
public import TightTreeCounting.RealInterpolation
public import TightTreeCounting.EmbeddingCount

/-! Tight-tree embedding bounds from integrated-quantile comparison inequalities. -/

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {r : ℕ}

theorem counting_bound_of_invariant
    (T : Hypergraph V r) (H : Hypergraph W r) (hT : IsTightTree T)
    (root : Fin r ↪ V) (hr : univ.map root ∈ T.edges) (i : Fin r)
    (C : ℝ) (hC : 0 < C)
    (hInv : RealInvariant (C * (Fintype.card W).factorial) (T.edges.card - 1)
      (RealModel.sampleValue (fun u => RealModel.ofNatCoeff (supportedCoeff T.edges H root hr u))
        (fun u => u.val i))) :
    C * interpolatedFall T.edges.card (((r.factorial * H.edges.card : ℕ) : ℝ) / C) ≤
      (T.embeddingCount H : ℝ) := by
  classical
  let L : ℝ := (Fintype.card W).factorial
  let M : ℝ := (r.factorial * H.edges.card : ℕ)
  let K := Fintype.card (RootState H × Perm W)
  let f := RealModel.sampleValue (fun u => RealModel.ofNatCoeff (supportedCoeff T.edges H root hr u))
    (fun u => u.val i)
  have hL : 0 < L := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht : 0 < T.edges.card := card_pos.mpr hT.edges_nonempty
  have hK : (K : ℝ) = M * L := by
    dsimp [K, M, L]
    rw [Fintype.card_prod, rootState_card H, Fintype.card_perm, Nat.cast_mul]
  have hcount := supported_perm_count T.edges H root hr i
  have hd : (edgeVertices T.edges).card - r + 1 = T.edges.card := by
    have hh := (hT.rootedTree (univ.map root) hr).vertex_count
    omega
  rw [hd] at hcount
  have hfull : integratedLower f K = (lowerSum (sampleValue (supportedCoeff T.edges H root hr)
      (fun u => u.val i)) K : ℝ) := by
    rw [integratedLower_nat, realLowerSum_full, lowerSum_full]
    simp only [f, RealModel.ofNatCoeff_sample, Nat.cast_sum]
  have hcountR : (T.edges.card : ℝ) * integratedLower f K = L * (supportedCount T.edges H : ℝ) := by
    rw [hfull]
    have hh := congrArg (fun n : ℕ => (n : ℝ)) hcount
    simp only [Nat.cast_mul] at hh
    exact hh
  have hi := hInv K (Nat.cast_nonneg _) (le_refl _)
  have hmult := mul_le_mul_of_nonneg_left hi (show (0 : ℝ) ≤ T.edges.card from Nat.cast_nonneg _)
  change (T.edges.card : ℝ) * comparisonIntegral (C * L) (T.edges.card - 1) K ≤
    (T.edges.card : ℝ) * integratedLower f K at hmult
  rw [hcountR] at hmult
  have hnorm : (T.edges.card : ℝ) * comparisonIntegral (C * L) (T.edges.card - 1) K =
      L * (C * interpolatedFall T.edges.card (M / C)) := by
    unfold comparisonIntegral
    rw [hK]
    have hratio : M * L / (C * L) = M / C := by field_simp
    rw [hratio, interpolatedFall_eq_primitive _ ht]
    ring
  rw [hnorm] at hmult
  have hh : C * interpolatedFall T.edges.card (M / C) ≤ (supportedCount T.edges H : ℝ) :=
    le_of_mul_le_mul_left hmult hL
  simpa only [supportedCount_eq_embeddingCount T H hT.2.1] using hh

/-- The labelled embedding-count bound for tight trees with positive real normalization. -/
theorem tight_tree_counting
    (T : Hypergraph V r) (H : Hypergraph W r) (hT : IsTightTree T)
    (C : ℝ) (hC : 0 < C)
    (hshadow : (((r - 1).factorial * H.shadow.card : ℕ) : ℝ) ≤ C) :
    C * interpolatedFall T.edges.card (((r.factorial * H.edges.card : ℕ) : ℝ) / C) ≤
      (T.embeddingCount H : ℝ) := by
  classical
  cases r with
  | zero => have hh := hT.1; omega
  | succ r =>
    obtain ⟨e, he⟩ := hT.edges_nonempty
    let g : Fin (r + 1) ↪ e := (Finset.equivFinOfCardEq (T.uniform e he)).symm.toEmbedding
    let root := edgeRootEmbedding T ⟨e, he⟩ g
    have hr : univ.map root = e := edgeRootEmbedding_image T ⟨e, he⟩ g
    let i : Fin (r + 1) := ⟨0, Nat.zero_lt_succ r⟩
    have hInv := (hT.rootedTree e he).real_embedding_invariant H C hC (by simpa using hshadow) root hr i
    exact counting_bound_of_invariant T H hT root (hr ▸ he) i C hC hInv

theorem tight_tree_counting_falling
    (T : Hypergraph V r) (H : Hypergraph W r) (hT : IsTightTree T)
    (C : ℝ) (hC : 0 < C)
    (hshadow : (((r - 1).factorial * H.shadow.card : ℕ) : ℝ) ≤ C)
    (hd : (T.edges.card : ℝ) - 1 ≤ ((r.factorial * H.edges.card : ℕ) : ℝ) / C) :
    C * realFall T.edges.card (((r.factorial * H.edges.card : ℕ) : ℝ) / C) ≤
      (T.embeddingCount H : ℝ) := by
  exact (mul_le_mul_of_nonneg_left
    (realFall_le_interpolatedFall _ (card_pos.mpr hT.edges_nonempty) hd) hC.le).trans
      (tight_tree_counting T H hT C hC hshadow)

end TightTreeCounting
