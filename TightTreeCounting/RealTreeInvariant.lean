module

public import TightTreeCounting.RealBase
public import TightTreeCounting.RealHostTransfer
public import TightTreeCounting.RealCoefficientBridge
public import TightTreeCounting.SupportedBase
public import TightTreeCounting.ParentRoot
public import TightTreeCounting.SupportedProductExact
public import TightTreeCounting.SupportedTransferExact

/-! Integrated-quantile comparison bounds for tight-tree embedding coefficients. -/

@[expose] public section

namespace TightTreeCounting

open Finset Equiv

namespace RealModel

variable {W : Type*} [Fintype W] [DecidableEq W] {r : ℕ}

theorem ofNatCoeff_coordinateTransfer (H : Hypergraph W (r + 1)) (i : Fin (r + 1))
    (F : RootState H → TightTreeCounting.Coeff (V := W)) (u : RootState H) :
    coordinateTransfer H i (fun u => ofNatCoeff (F u)) u =
      ofNatCoeff (TightTreeCounting.coordinateTransfer H i F u) := by
  have he (c : RootState (shadowGraph H)) :
      coordinateFamily H i (fun u => ofNatCoeff (F u)) c =
        fun b => ofNatCoeff (TightTreeCounting.coordinateFamily H i F c b) := by
    funext b S
    unfold coordinateFamily TightTreeCounting.coordinateFamily
    split_ifs
    · rfl
    · simp only [ofNatCoeff, Nat.cast_zero]
  unfold coordinateTransfer TightTreeCounting.coordinateTransfer
  rw [he, ofNatCoeff_transfer]

end RealModel

section RealTree

variable {V W : Type*} [Fintype V] [Fintype W] [decV : DecidableEq V] [decW : DecidableEq W] {r : ℕ}

set_option maxHeartbeats 1000000

theorem RootedTree.internal_degree {E : Finset (Finset V)} {e : Finset V}
    (h : RootedTree r E e) : (edgeVertices E).card - r = E.card - 1 := by
  have hh := h.vertex_count
  have hp : 0 < E.card := card_pos.mpr ⟨e, h.root_mem⟩
  omega

theorem supportedCoeff_tree_homogeneous {E : Finset (Finset V)} {e : Finset V}
    (h : RootedTree r E e) (H : Hypergraph W r) (root : Fin r ↪ V)
    (hr : univ.map root = e) (u : RootState H) :
    Homogeneous (E.card - 1) (supportedCoeff E H root (hr ▸ h.root_mem) u) := by
  rw [← h.internal_degree]
  exact supportedCoeff_homogeneous E H root _ u

theorem supported_single_value_one_le (H : Hypergraph W r) (root : Fin r ↪ V) (i : Fin r)
    (ω : RootState H × Perm W) :
    1 ≤ sampleValue (supportedCoeff {univ.map root} H root (mem_singleton_self _)) (fun u => u.val i) ω := by
  classical
  let : DecidableEq V := decV
  let : DecidableEq W := decW
  obtain ⟨u, π⟩ := ω
  change 1 ≤ localValue (supportedCoeff {univ.map root} H root (mem_singleton_self _) u) _
  have hc : 1 ≤ supportedCoeff {univ.map root} H root (mem_singleton_self _) u ∅ := by
    apply card_pos.mpr
    refine ⟨singleSupported H root u, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
    · exact singleSupported_root H root u
    · exact singleSupported_internal H root u
  exact hc.trans (single_le_sum (fun _ _ => Nat.zero_le _) (by simp))

/-- Every rooted tight tree satisfies the embedding comparison bound. -/
theorem RootedTree.real_embedding_invariant {E : Finset (Finset V)} {e : Finset V}
    (h : RootedTree (r + 1) E e) (H : Hypergraph W (r + 1)) (C : ℝ)
    (hC : 0 < C) (hshadow : ((r.factorial * H.shadow.card : ℕ) : ℝ) ≤ C) :
    ∀ (root : Fin (r + 1) ↪ V) (hr : univ.map root = e) (i : Fin (r + 1)),
    RealInvariant (C * (Fintype.card W).factorial) (E.card - 1)
      (RealModel.sampleValue (fun u => RealModel.ofNatCoeff (supportedCoeff E H root (hr ▸ h.root_mem) u))
        (fun u => u.val i)) := by
  induction h with
  | single e he =>
    intro root hr i
    subst e
    rw [card_singleton, Nat.sub_self]
    apply realInvariant_mono (fun _ : RootState H × Perm W => (1 : ℝ)) _ _ 0
      (realInvariant_one (mul_pos hC (Nat.cast_pos.mpr (Nat.factorial_pos _))))
    intro ω
    rw [RealModel.ofNatCoeff_sample]
    exact_mod_cast supported_single_value_one_le H root i ω
  | @extend E p old e z he hz hn hpar ih =>
    intro β hβ j
    subst e
    obtain ⟨i, hi, hiz⟩ := mem_map.mp hz
    have hni : β i ∉ edgeVertices E := hiz ▸ hn
    have hzp : β i ∉ p := fun hp => hni (edge_subset_vertices old.root_mem hp)
    have hpar' : (univ.map β).erase (β i) ⊆ p := by simpa only [hiz] using hpar
    obtain ⟨α, hα, hc⟩ := exists_compatible_parent_root p β i old.root_card hzp hpar'
    have hp : univ.map α ∈ E := hα ▸ old.root_mem
    let F := supportedCoeff E H α hp
    have hHom : ∀ u, RealModel.Homogeneous (E.card - 1) (RealModel.ofNatCoeff (F u)) :=
      fun u => RealModel.ofNatCoeff_homogeneous (F u) _ (supportedCoeff_tree_homogeneous old H α hα u)
    have hF0 : ∀ u S, 0 ≤ RealModel.ofNatCoeff (F u) S := fun u S => Nat.cast_nonneg _
    have hL := RealModel.host_transfer_invariant H i (fun u => RealModel.ofNatCoeff (F u)) C (E.card - 1)
      hC hshadow hHom hF0 (ih α hα i)
    have hmono : RealInvariant (C * (Fintype.card W).factorial) (E.card - 1 + 1)
        (RealModel.sampleValue (fun u => RealModel.ofNatCoeff
          (supportedCoeff (insert (univ.map β) E) H β (mem_insert_self _ _) u)) (fun u => u.val i)) := by
      apply realInvariant_mono _ _ _ _ hL
      rintro ⟨u, π⟩
      change RealModel.localValue (RealModel.coordinateTransfer H i (fun u => RealModel.ofNatCoeff (F u)) u) _ ≤ _
      rw [RealModel.ofNatCoeff_coordinateTransfer, RealModel.ofNatCoeff_localValue]
      change (localValue (coordinateTransfer H i F u) (beforeSet π (u.val i)) : ℝ) ≤
        RealModel.localValue (RealModel.ofNatCoeff (supportedCoeff _ H β _ u)) (beforeSet π (u.val i))
      rw [RealModel.ofNatCoeff_localValue]
      apply Nat.cast_le.mpr
      apply sum_le_sum
      intro S hS
      apply le_of_eq
      apply supportedCoeff_transfer_eq_of_not_mem E H α β hp i hc hni u S
      intro ha
      have ha' := (mem_powerset.mp hS) ha
      exact (lt_irrefl _) (mem_filter.mp ha').2
    have hpivot := (RealModel.realInvariant_change_pivot
      (fun u => RealModel.ofNatCoeff (supportedCoeff (insert (univ.map β) E) H β (mem_insert_self _ _) u))
      (fun u => u.val i) (fun u => u.val j) _ _
      (fun u S hS => by simp only [RealModel.ofNatCoeff, supportedCoeff_avoids _ H β _ u i S hS, Nat.cast_zero])
      (fun u S hS => by simp only [RealModel.ofNatCoeff, supportedCoeff_avoids _ H β _ u j S hS, Nat.cast_zero])).mp hmono
    have heE : univ.map β ∉ E := fun hh => hn (edge_subset_vertices hh hz)
    have hpos : 0 < E.card := card_pos.mpr ⟨p, old.root_mem⟩
    have hd : (insert (univ.map β) E).card - 1 = E.card - 1 + 1 := by
      rw [card_insert_of_notMem heE]
      omega
    rw [hd]
    exact hpivot
  | @glue E F e left right hi ihl ihr =>
    intro root hr i
    have hrE : univ.map root ∈ E := hr ▸ left.root_mem
    have hrF : univ.map root ∈ F := hr ▸ right.root_mem
    let A := supportedCoeff E H root hrE
    let B := supportedCoeff F H root hrF
    have hprod := RealModel.product_realInvariant (fun u => RealModel.ofNatCoeff (A u))
      (fun u => RealModel.ofNatCoeff (B u)) (fun u => u.val i) (E.card - 1) (F.card - 1)
      (fun u => RealModel.ofNatCoeff_homogeneous _ _ (supportedCoeff_tree_homogeneous left H root hr u))
      (fun u => RealModel.ofNatCoeff_homogeneous _ _ (supportedCoeff_tree_homogeneous right H root hr u))
      (fun u S hS => by simp only [RealModel.ofNatCoeff, A, supportedCoeff_avoids E H root hrE u i S hS, Nat.cast_zero])
      (fun u S hS => by simp only [RealModel.ofNatCoeff, B, supportedCoeff_avoids F H root hrF u i S hS, Nat.cast_zero])
      (fun u S => Nat.cast_nonneg _) (fun u S => Nat.cast_nonneg _)
      (C * (Fintype.card W).factorial) (mul_pos hC (Nat.cast_pos.mpr (Nat.factorial_pos _)))
      (ihl root hr i) (ihr root hr i)
    have hmono : RealInvariant (C * (Fintype.card W).factorial) (E.card - 1 + (F.card - 1))
        (RealModel.sampleValue (fun u => RealModel.ofNatCoeff
          (supportedCoeff (E ∪ F) H root (mem_union_left F hrE) u)) (fun u => u.val i)) := by
      apply realInvariant_mono _ _ _ _ hprod
      rintro ⟨u, π⟩
      change RealModel.localValue (RealModel.coeffProduct (RealModel.ofNatCoeff (A u)) (RealModel.ofNatCoeff (B u))) _ ≤ _
      rw [RealModel.ofNatCoeff_product, RealModel.ofNatCoeff_localValue]
      change (localValue (coeffProduct (A u) (B u)) (beforeSet π (u.val i)) : ℝ) ≤
        RealModel.localValue (RealModel.ofNatCoeff (supportedCoeff _ H root _ u)) (beforeSet π (u.val i))
      rw [RealModel.ofNatCoeff_localValue]
      apply Nat.cast_le.mpr
      exact sum_le_sum (fun S _ => (congrFun
        (supportedCoeff_product_eq E F H root hrE hrF (hi.trans hr.symm) u) S).le)
    have hcard := card_union_add_card_inter E F
    rw [left.shared_edges right hi, card_singleton] at hcard
    have hEp : 0 < E.card := card_pos.mpr ⟨e, left.root_mem⟩
    have hFp : 0 < F.card := card_pos.mpr ⟨e, right.root_mem⟩
    have hd : (E ∪ F).card - 1 = E.card - 1 + (F.card - 1) := by omega
    rw [hd]
    exact hmono

end RealTree

end TightTreeCounting
