module

public import TightTreeCounting.Main

/-! Graph counting bounds and shadow extremal consequences. -/

@[expose] public section

namespace TightTreeCounting

open Finset

theorem realFall_pos_of_gt (t : ℕ) {x : ℝ} (hx : (t : ℝ) - 1 < x) : 0 < realFall t x := by
  unfold realFall
  rw [descPochhammer_eval_eq_prod_range]
  apply prod_pos
  intro j hj
  have hjt : j + 1 ≤ t := by have hh := mem_range.mp hj; omega
  have hcast : (j : ℝ) + 1 ≤ t := by exact_mod_cast hjt
  linarith

theorem interpolatedFall_pos_of_gt (t : ℕ) (ht : 0 < t) {x : ℝ} (hx : (t : ℝ) - 1 < x) :
    0 < interpolatedFall t x :=
  (realFall_pos_of_gt t hx).trans_le (realFall_le_interpolatedFall t ht hx.le)

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {r : ℕ}

theorem Hypergraph.shadow_card_le_choose (H : Hypergraph W r) :
    H.shadow.card ≤ (Fintype.card W).choose (r - 1) := by
  have hsub : H.shadow ⊆ univ.powersetCard (r - 1) := by
    intro e he
    obtain ⟨f, hf, hef⟩ := mem_biUnion.mp he
    exact mem_powersetCard.mpr ⟨subset_univ e, (mem_powersetCard.mp hef).2⟩
  simpa using card_le_card hsub

theorem Hypergraph.shadow_nonempty (H : Hypergraph W r) (hH : H.edges.Nonempty) :
    H.shadow.Nonempty := by
  obtain ⟨e, he⟩ := hH
  obtain ⟨f, hf⟩ := powersetCard_nonempty.mpr (show r - 1 ≤ e.card by rw [H.uniform e he]; omega)
  exact ⟨f, mem_biUnion.mpr ⟨e, he, hf⟩⟩

/-- The graph interpolation theorem, with simple graphs represented by their unordered 2-edges. -/
theorem graph_counting_bound
    (T : Hypergraph V 2) (G : Hypergraph W 2) (hT : IsTightTree T) (hn : 0 < Fintype.card W) :
    (Fintype.card W : ℝ) * interpolatedFall T.edges.card
      (((2 * G.edges.card : ℕ) : ℝ) / Fintype.card W) ≤ (T.embeddingCount G : ℝ) := by
  have hc : ((1 * G.shadow.card : ℕ) : ℝ) ≤ Fintype.card W := by
    have hh := G.shadow_card_le_choose
    norm_num at hh
    simpa only [Nat.one_mul] using (Nat.cast_le.mpr hh : (G.shadow.card : ℝ) ≤ Fintype.card W)
  simpa only [Nat.reduceSub, Nat.factorial_one, Nat.factorial_two] using
    tight_tree_counting T G hT (Fintype.card W) (Nat.cast_pos.mpr hn) hc

/-- The falling-factorial graph conclusion at average degree at least t-1. -/
theorem graph_counting_bound_falling
    (T : Hypergraph V 2) (G : Hypergraph W 2) (hT : IsTightTree T) (hn : 0 < Fintype.card W)
    (hd : (T.edges.card : ℝ) - 1 ≤ ((2 * G.edges.card : ℕ) : ℝ) / Fintype.card W) :
    (Fintype.card W : ℝ) * realFall T.edges.card
      (((2 * G.edges.card : ℕ) : ℝ) / Fintype.card W) ≤ (T.embeddingCount G : ℝ) :=
  (mul_le_mul_of_nonneg_left (realFall_le_interpolatedFall _ (card_pos.mpr hT.edges_nonempty) hd)
    (Nat.cast_nonneg _)).trans (graph_counting_bound T G hT hn)

/-- The shadow-normalized extremal consequence, in its denominator-free integer form. -/
theorem shadow_extremal_bound
    (T : Hypergraph V r) (H : Hypergraph W r) (hT : IsTightTree T) (hEmb : T.embeddingCount H = 0) :
    r * H.edges.card ≤ (T.edges.card - 1) * H.shadow.card := by
  classical
  by_cases hH : H.edges.Nonempty
  · let C₀ := (r - 1).factorial * H.shadow.card
    have hC₀ : 0 < C₀ := Nat.mul_pos (Nat.factorial_pos _) (card_pos.mpr (H.shadow_nonempty hH))
    have hCr : (0 : ℝ) < C₀ := Nat.cast_pos.mpr hC₀
    have ht : 0 < T.edges.card := card_pos.mpr hT.edges_nonempty
    have hb := tight_tree_counting T H hT C₀ hCr (le_refl _)
    rw [hEmb, Nat.cast_zero] at hb
    have hd : (((r.factorial * H.edges.card : ℕ) : ℝ) / C₀) ≤ (T.edges.card : ℝ) - 1 := by
      by_contra hn
      have hp := interpolatedFall_pos_of_gt _ ht (lt_of_not_ge hn)
      have hc := mul_pos hCr hp
      exact (not_le_of_gt hc) hb
    have hnat : r.factorial * H.edges.card ≤ (T.edges.card - 1) * C₀ := by
      have hh := (div_le_iff₀ hCr).mp hd
      have ht1 : 1 ≤ T.edges.card := ht
      have hcast : ((T.edges.card - 1 : ℕ) : ℝ) = (T.edges.card : ℝ) - 1 := by
        rw [Nat.cast_sub ht1, Nat.cast_one]
      rw [← hcast, ← Nat.cast_mul] at hh
      exact Nat.cast_le.mp hh
    cases r with
    | zero => simp
    | succ r =>
      change (r + 1) * H.edges.card ≤ _
      have hh : r.factorial * ((r + 1) * H.edges.card) ≤ r.factorial * ((T.edges.card - 1) * H.shadow.card) := by
        simpa only [Nat.add_sub_cancel, Nat.factorial_succ, C₀, Nat.mul_assoc,
          Nat.mul_left_comm, Nat.mul_comm] using hnat
      exact Nat.le_of_mul_le_mul_left hh (Nat.factorial_pos _)
  · have he : H.edges = ∅ := not_nonempty_iff_eq_empty.mp hH
    simp [he]

/-- The extremal bound with full (r-1)-set normalization. -/
theorem full_shadow_extremal_bound
    (T : Hypergraph V r) (H : Hypergraph W r) (hT : IsTightTree T) (hEmb : T.embeddingCount H = 0) :
    r * H.edges.card ≤ (T.edges.card - 1) * (Fintype.card W).choose (r - 1) :=
  (shadow_extremal_bound T H hT hEmb).trans (Nat.mul_le_mul_left _ H.shadow_card_le_choose)

end TightTreeCounting
