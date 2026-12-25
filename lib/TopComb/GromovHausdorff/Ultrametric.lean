module

public import TopComb.GromovHausdorff.Simplex
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Minimal spanning trees and the distance between simplexes and ultrametric spaces

For a finite metric space `X`, a *minimal spanning tree* is a tree with vertex set `X` whose total
edge length is as small as possible.

* `TopComb.isUltrametricDist_iff_isGreatest_edgeLength`: `X` is ultrametric if and only if the
  distance between any two points is the greatest edge length on the path between them in a minimal
  spanning tree.
* `TopComb.two_mul_correspondenceEGHDist_simplex_ultrametric`: the Gromov–Hausdorff distance between
  a simplex and a finite ultrametric space in terms of the edge lengths `σ₁ ≥ … ≥ σₙ₋₁` of a minimal
  spanning tree.
* `TopComb.exists_isMinSpanningTree` and `TopComb.exists_antitone_edgeLength`: minimal spanning
  trees and enumerations of their edges by decreasing length exist.

These are Theorems 3.1 and 3.3 of A. O. Ivanov and A. A. Tuzhilin, *The Gromov–Hausdorff distances
between simplexes and ultrametric spaces* (arXiv:1907.03828).
-/

@[expose] public section

open Metric Set Cardinal

namespace TopComb

universe u

section MinSpanningTree

variable {X : Type u} [MetricSpace X]

/-- The length of an edge: the distance between its ends. -/
def edgeLength : Sym2 X → ℝ := Sym2.lift ⟨dist, dist_comm⟩

@[simp] theorem edgeLength_mk (x y : X) : edgeLength s(x, y) = dist x y := rfl

/-- The length of a graph on a metric space: the sum of the lengths of its edges. -/
noncomputable def graphLength (G : SimpleGraph X) : ℝ := ∑ᶠ e ∈ G.edgeSet, edgeLength e

/-- A tree with vertex set `X` is a minimal spanning tree if no tree with vertex set `X` is
shorter. -/
def IsMinSpanningTree (G : SimpleGraph X) : Prop :=
  G.IsTree ∧ ∀ T : SimpleGraph X, T.IsTree → graphLength G ≤ graphLength T

/-- Every nonempty finite metric space has a minimal spanning tree. -/
theorem exists_isMinSpanningTree (X : Type u) [MetricSpace X] [Finite X] [Nonempty X] :
    ∃ G : SimpleGraph X, IsMinSpanningTree G := by
  obtain ⟨T, -, hT⟩ := (SimpleGraph.connected_top (V := X)).exists_isTree_le
  obtain ⟨G, hG, hmin⟩ := (toFinite {G : SimpleGraph X | G.IsTree}).exists_minimalFor
    graphLength _ ⟨T, hT⟩
  exact ⟨G, hG, fun T hT ↦ (le_total (graphLength G) (graphLength T)).elim id fun h ↦ hmin hT h⟩

/-- An edge on the path between two points in a minimal spanning tree is at most as long as the
distance between the two points. -/
theorem IsMinSpanningTree.edgeLength_le_dist [Finite X] {G : SimpleGraph X}
    (hG : IsMinSpanningTree G) {v w : X} {p : G.Walk v w} (hp : p.IsPath) {e : Sym2 X}
    (he : e ∈ p.edges) : edgeLength e ≤ dist v w := by
  -- Replace the edge `e` by the edge `vw`.
  have heG : e ∈ G.edgeSet := p.edges_subset_edgeSet he
  set H := G.deleteEdges {e}
  have hHG : H ≤ G := G.deleteEdges_le _
  have hnr : ¬H.Reachable v w := by
    rintro ⟨q⟩
    classical
    have hq := q.bypass_isPath
    have h1 : (q.bypass.mapLe hHG).IsPath := hq.mapLe hHG
    have h2 := (hG.1.isAcyclic.subsingleton_path v w).elim ⟨p, hp⟩ ⟨_, h1⟩
    have h3 : e ∈ (q.bypass.mapLe hHG).edges := by
      rw [← congrArg (fun r : G.Path v w ↦ r.1.edges) h2]
      exact he
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at h3
    have h4 := q.bypass.edges_subset_edgeSet h3
    rw [SimpleGraph.edgeSet_deleteEdges] at h4
    exact h4.2 rfl
  have hvw : v ≠ w := by
    rintro rfl
    exact hnr .rfl
  have hac := (hG.1.isAcyclic.anti hHG).sup_edge_of_not_reachable hnr
  have hset : (H ⊔ SimpleGraph.edge v w).edgeSet = insert s(v, w) (G.edgeSet \ {e}) := by
    rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_deleteEdges,
      SimpleGraph.edgeSet_edge_of_ne hvw, union_comm, singleton_union]
  have hnot : s(v, w) ∉ G.edgeSet \ {e} := fun h ↦ by
    rw [← SimpleGraph.edgeSet_deleteEdges] at h
    exact hnr (SimpleGraph.Adj.reachable h)
  have hfin : (G.edgeSet \ {e}).Finite := toFinite _
  have htree : (H ⊔ SimpleGraph.edge v w).IsTree := by
    rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
    refine ⟨hac, ?_⟩
    rw [hset, ncard_insert_of_notMem hnot hfin, ncard_sdiff_singleton_add_one heG]
    exact hG.1.ncard_edgeSet_add_one
  have h := hG.2 _ htree
  have hsum := finsum_mem_insert edgeLength (a := e) (s := G.edgeSet \ {e}) (by simp) hfin
  rw [insert_sdiff_self_of_mem heG] at hsum
  rw [graphLength, graphLength, hset, finsum_mem_insert _ hnot hfin, hsum] at h
  simpa using h

/-- In an ultrametric space the distance between two points is at most the length of some edge of
every walk between them. -/
private theorem exists_dist_le_edgeLength [IsUltrametricDist X] {G : SimpleGraph X} {v w : X}
    (p : G.Walk v w) : v = w ∨ ∃ e ∈ p.edges, dist v w ≤ edgeLength e := by
  induction p with
  | nil => exact .inl rfl
  | @cons u v w h p ih =>
    refine .inr ?_
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, exists_eq_or_imp, edgeLength_mk]
    rcases ih with rfl | ⟨e, he, hle⟩
    · exact .inl le_rfl
    · rcases le_max_iff.1 (dist_triangle_max u v w) with h | h
      · exact .inl h
      · exact .inr ⟨e, he, h.trans hle⟩

/-- Theorem 3.1 of A. O. Ivanov and A. A. Tuzhilin (arXiv:1907.03828): let `G` be a minimal spanning
tree on a finite metric space `X`. Then `X` is ultrametric if and only if the distance between any
two distinct points `v`, `w` is the greatest length of an edge on the path from `v` to `w` in
`G`. -/
theorem isUltrametricDist_iff_isGreatest_edgeLength [Finite X] {G : SimpleGraph X}
    (hG : IsMinSpanningTree G) :
    IsUltrametricDist X ↔ ∀ ⦃v w : X⦄, v ≠ w → ∀ p : G.Walk v w, p.IsPath →
      IsGreatest (edgeLength '' {e | e ∈ p.edges}) (dist v w) := by
  constructor
  · intro _ v w hvw p hp
    refine ⟨?_, forall_mem_image.2 fun e he ↦ hG.edgeLength_le_dist hp he⟩
    obtain ⟨e, he, hle⟩ := (exists_dist_le_edgeLength p).resolve_left hvw
    exact ⟨e, he, (hG.edgeLength_le_dist hp he).antisymm hle⟩
  · intro h
    refine ⟨fun x y z ↦ ?_⟩
    rcases eq_or_ne x z with rfl | hxz
    · simp
    rcases eq_or_ne x y with rfl | hxy
    · simp
    rcases eq_or_ne y z with rfl | hyz
    · simp
    classical
    obtain ⟨p, hp, -⟩ := hG.1.existsUnique_path x y
    obtain ⟨q, hq, -⟩ := hG.1.existsUnique_path y z
    obtain ⟨e, he, heq⟩ := (h hxz _ (p.append q).bypass_isPath).1
    have he' := (p.append q).edges_bypass_subset_edges he
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at he'
    rw [← heq]
    exact he'.elim (fun h' ↦ le_max_of_le_left ((h hxy p hp).2 ⟨e, h', rfl⟩))
      fun h' ↦ le_max_of_le_right ((h hyz q hq).2 ⟨e, h', rfl⟩)

/-- The edges of a finite tree can be enumerated by decreasing length. -/
theorem exists_antitone_edgeLength [Finite X] {G : SimpleGraph X} (hG : G.IsTree) :
    ∃ e : Fin (Nat.card X - 1) ≃ G.edgeSet, Antitone fun i ↦ edgeLength (e i).1 := by
  have hc : Nat.card G.edgeSet = Nat.card X - 1 := by
    rw [← hG.ncard_edgeSet_add_one, Nat.add_sub_cancel]
    rfl
  let e₀ : Fin (Nat.card X - 1) ≃ G.edgeSet := (Finite.equivFinOfCardEq hc).symm
  let f : Fin (Nat.card X - 1) → ℝ := fun i ↦ -edgeLength (e₀ i).1
  refine ⟨(Tuple.sort f).trans e₀, fun i j hij ↦ ?_⟩
  exact neg_le_neg_iff.1 (Tuple.monotone_sort f hij)

end MinSpanningTree

section Distance

variable {X : Type u} [MetricSpace X] {G : SimpleGraph X} {k : ℕ}

/-- The number `σᵢ`, for `1 ≤ i ≤ k`, for an enumeration `e` of the `k` edges of a graph: the length
of the `i`-th edge. It is `0` for `i > k`. If `G` is a minimal spanning tree and `e` enumerates its
edges by decreasing length, `(σ₁, …, σₖ)` is the mst-spectrum of arXiv:1907.03828,
Definition 1.8. -/
noncomputable def spectrumLength (e : Fin k ≃ G.edgeSet) (i : ℕ) : ℝ :=
  if h : i - 1 < k then edgeLength (e ⟨i - 1, h⟩).1 else 0

theorem spectrumLength_nonneg (e : Fin k ≃ G.edgeSet) (i : ℕ) : 0 ≤ spectrumLength e i := by
  unfold spectrumLength
  split_ifs with h
  · induction (e ⟨i - 1, h⟩).1 using Sym2.ind with
    | _ x y => exact dist_nonneg
  · exact le_rfl

theorem spectrumLength_antitone {e : Fin k ≃ G.edgeSet}
    (he : Antitone fun i ↦ edgeLength (e i).1) : Antitone (spectrumLength e) := by
  intro i j hij
  have h0 := spectrumLength_nonneg e i
  unfold spectrumLength at h0 ⊢
  by_cases hj : j - 1 < k
  · have hi : i - 1 < k := by omega
    rw [dite_eq_left hi, dite_eq_left hj]
    exact he (Fin.mk_le_mk.2 (by omega))
  · rw [dite_eq_right hj]
    exact h0

/-- The graph obtained from `G` by deleting the first `j` edges of an enumeration. -/
private def cutGraph (e : Fin k ≃ G.edgeSet) (j : ℕ) : SimpleGraph X :=
  G.deleteEdges ((fun i ↦ (e i).1) '' {i : Fin k | i.1 < j})

omit [MetricSpace X] in
private theorem mem_edgeSet_cutGraph (e : Fin k ≃ G.edgeSet) {j : ℕ} {s : Sym2 X} :
    s ∈ (cutGraph e j).edgeSet ↔ ∃ i : Fin k, j ≤ i.1 ∧ (e i).1 = s := by
  rw [cutGraph, SimpleGraph.edgeSet_deleteEdges]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨s, h1⟩
    exact ⟨i, not_lt.1 fun h ↦ h2 ⟨i, h, congrArg Subtype.val hi⟩, congrArg Subtype.val hi⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(e i).2, ?_⟩
    rintro ⟨i', hi', h⟩
    rw [e.injective (Subtype.ext h)] at hi'
    exact absurd hi (not_le.2 hi')

omit [MetricSpace X] in
/-- Deleting `j` edges of a tree leaves `j + 1` components. -/
private theorem card_connectedComponent_cutGraph [Finite X] (hG : G.IsTree) (e : Fin k ≃ G.edgeSet)
    {j : ℕ} (hj : j ≤ k) : Nat.card (cutGraph e j).ConnectedComponent = j + 1 := by
  have hac : (cutGraph e j).IsAcyclic := hG.isAcyclic.anti (G.deleteEdges_le _)
  have h1 := hac.ncard_edgeSet_add_card_connectedComponent
  have h2 := hG.ncard_edgeSet_add_one
  have h3 : G.edgeSet.ncard = k := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h4 : (cutGraph e j).edgeSet.ncard = k - j := by
    have : (cutGraph e j).edgeSet = (fun i ↦ (e i).1) '' {i : Fin k | j ≤ i.1} := by
      ext s
      rw [mem_edgeSet_cutGraph]
      rfl
    rw [this, ncard_image_of_injective _ fun i i' h ↦ e.injective (Subtype.ext h),
      ncard_eq_toFinset_card']
    have h5 : ({i : Fin k | j ≤ i.1} : Set (Fin k)).toFinset =
        Finset.univ.filter fun i : Fin k ↦ j ≤ i.1 := by ext; simp
    have h6 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (fun i : Fin k ↦ i.1 < j)
    rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin, min_eq_right hj] at h6
    simp only [not_lt] at h6
    rw [h5]
    omega
  omega

private theorem adj_cutGraph (e : Fin k ≃ G.edgeSet) {j : ℕ} {x y : X}
    (h : (cutGraph e j).Adj x y) : ∃ i : Fin k, j ≤ i.1 ∧ edgeLength (e i).1 = dist x y := by
  obtain ⟨i, hi, h'⟩ := (mem_edgeSet_cutGraph e).1 ((SimpleGraph.mem_edgeSet _).2 h)
  exact ⟨i, hi, by rw [h', edgeLength_mk]⟩

section Ultrametric

variable [Finite X] [IsUltrametricDist X] (hG : IsMinSpanningTree G) {e : Fin k ≃ G.edgeSet}
  (he : Antitone fun i ↦ edgeLength (e i).1)

include hG he

/-- Two points in the same component after deleting the first `j` edges have distance at most
`σⱼ₊₁`. -/
private theorem dist_le_of_reachable_cutGraph {j : ℕ} {x y : X}
    (h : (cutGraph e j).Reachable x y) : dist x y ≤ spectrumLength e (j + 1) := by
  rcases eq_or_ne x y with rfl | hxy
  · simpa using spectrumLength_nonneg e _
  obtain ⟨p, hp⟩ := h.exists_isPath
  have hle : cutGraph e j ≤ G := G.deleteEdges_le _
  obtain ⟨⟨s, hs, hd⟩, -⟩ := (isUltrametricDist_iff_isGreatest_edgeLength hG).1 inferInstance hxy
    (p.mapLe hle) (hp.mapLe hle)
  rw [mem_ofPred_eq, SimpleGraph.Walk.edges_mapLe_eq_edges] at hs
  obtain ⟨i, hi, rfl⟩ := (mem_edgeSet_cutGraph e).1 (p.edges_subset_edgeSet hs)
  rw [← hd, spectrumLength, dite_eq_left (by simpa using hi.trans_lt i.2)]
  exact he (Fin.mk_le_mk.2 (by simpa using hi))

omit [IsUltrametricDist X] in
/-- Two points in different components after deleting the first `j` edges have distance at least
`σⱼ`. -/
private theorem le_dist_of_not_reachable_cutGraph {j : ℕ} (hjk : j ≤ k) {x y : X}
    (h : ¬(cutGraph e j).Reachable x y) : spectrumLength e j ≤ dist x y := by
  obtain ⟨p, hp, -⟩ := hG.1.existsUnique_path x y
  by_cases hs : ∀ s ∈ p.edges, s ∉ (fun i ↦ (e i).1) '' {i : Fin k | i.1 < j}
  · exact absurd ⟨p.toDeleteEdges _ hs⟩ h
  · push Not at hs
    obtain ⟨s, hs, i, hi, rfl⟩ := hs
    rw [mem_ofPred_eq] at hi
    refine le_trans ?_ (hG.edgeLength_le_dist hp hs)
    rw [spectrumLength, dite_eq_left (by omega)]
    exact he (Fin.mk_le_mk.2 (by omega))

/-- The diameter of a finite ultrametric space is `σ₁` (arXiv:1907.03828, Corollary 3.2). -/
theorem diam_eq_spectrumLength_one : diam (univ : Set X) = spectrumLength e 1 := by
  apply le_antisymm
  · refine diam_le_of_forall_dist_le (spectrumLength_nonneg e _) fun x _ y _ ↦ ?_
    refine dist_le_of_reachable_cutGraph hG he (j := 0) ?_
    have : cutGraph e 0 = G := by simp [cutGraph]
    rw [this]
    exact hG.1.connected.preconnected x y
  · rw [spectrumLength]
    split_ifs with h
    · induction (e ⟨1 - 1, h⟩).1 using Sym2.ind with
      | _ x y => exact dist_le_diam_of_mem (toFinite _).isBounded (mem_univ _) (mem_univ _)
    · exact diam_nonneg

/-- For `2 ≤ m ≤ n` the best partition of an `n`-point ultrametric space into `m` sets arises from a
minimal spanning tree by deleting its `m - 1` longest edges. -/
private theorem iInf_partition_eq {Y : Type u} [Nontrivial Y] (hY : #Y ≤ #X) (l a : ℝ) :
    ⨅ D : PartitionsInto X #Y, max (max (partitionDiam D.1) (l - partitionGap D.1)) a =
      max (max (spectrumLength e (Nat.card Y)) (l - spectrumLength e (Nat.card Y - 1))) a := by
  have hYf : Finite Y := mk_lt_aleph0_iff.1 (hY.trans_lt mk_lt_aleph0)
  have h2 : 1 < Nat.card Y := Finite.one_lt_card
  have hk : k + 1 = Nat.card X := by
    rw [← hG.1.ncard_edgeSet_add_one, ← Nat.card_coe_set_eq, ← Nat.card_congr e,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hm : Nat.card Y ≤ k + 1 := hk ▸ toNat_le_toNat hY mk_lt_aleph0
  set m := Nat.card Y with hmdef
  have hcard {Z : Type u} [Finite Z] : #Z = #Y ↔ Nat.card Z = m :=
    ⟨fun h ↦ congrArg toNat h, fun h ↦ toNat_injOn mk_lt_aleph0 mk_lt_aleph0 h⟩
  -- The partition into the components of the graph without the `m - 1` longest edges.
  let D₀ : PartitionsInto X #Y := ⟨(cutGraph e (m - 1)).reachableSetoid, hcard.2 <| by
    have := card_connectedComponent_cutGraph hG.1 e (j := m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at this
    exact this⟩
  have hbdd : BddBelow (range fun D : PartitionsInto X #Y ↦
      max (max (partitionDiam D.1) (l - partitionGap D.1)) a) :=
    ⟨a, forall_mem_range.2 fun _ ↦ le_max_right _ _⟩
  -- A partition into `m` sets is not trivial.
  have hne (D : PartitionsInto X #Y) : ∃ x y, ¬D.1 x y := by
    obtain ⟨ε⟩ := Cardinal.eq.1 D.2
    obtain ⟨c, c', hc⟩ := ε.nontrivial.exists_pair_ne
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c'
    exact ⟨x, y, fun h ↦ hc (Quotient.sound h)⟩
  apply le_antisymm
  · refine (ciInf_le hbdd D₀).trans (max_le_max (max_le_max ?_ (sub_le_sub_left ?_ _)) le_rfl)
    · refine partitionDiam_le (spectrumLength_nonneg e _) fun x y h ↦ ?_
      have := dist_le_of_reachable_cutGraph hG he h
      rwa [show m - 1 + 1 = m by omega] at this
    · exact le_partitionGap (hne D₀) fun x y h ↦
        le_dist_of_not_reachable_cutGraph hG he (by omega) h
  · have : Nonempty (PartitionsInto X #Y) := ⟨D₀⟩
    refine le_ciInf fun D ↦ max_le_max (max_le_max ?_ (sub_le_sub_left ?_ _)) le_rfl
    · -- Otherwise the classes of `D` lie in the `m + 1` components without the `m` longest edges.
      by_contra! hlt
      have hmk : m - 1 < k := by
        by_contra h
        rw [spectrumLength, dite_eq_right h] at hlt
        exact hlt.not_ge (partitionDiam_nonneg _)
      have hsub (x y : X) (hxy : D.1 x y) : (cutGraph e m).Reachable x y := by
        obtain ⟨p, hp, -⟩ := hG.1.existsUnique_path x y
        refine ⟨p.toDeleteEdges _ ?_⟩
        rintro _ hs ⟨i, hi, rfl⟩
        rw [mem_ofPred_eq] at hi
        have h1 := hG.edgeLength_le_dist hp hs
        have h2 := dist_le_partitionDiam D.1 hxy
        have h3 : spectrumLength e m ≤ edgeLength (e i).1 := by
          rw [spectrumLength, dite_eq_left hmk]
          exact he (Fin.mk_le_mk.2 (by omega))
        linarith
      have hle := Nat.card_le_card_of_surjective
        (Quotient.map' (s₂ := (cutGraph e m).reachableSetoid) id hsub)
        (fun c ↦ by
          obtain ⟨x, rfl⟩ := Quotient.exists_rep c
          exact ⟨Quotient.mk _ x, rfl⟩)
      have h1 := card_connectedComponent_cutGraph hG.1 e (j := m) (by omega)
      have h2 := hcard.1 D.2
      have h3 : Nat.card (Quotient (cutGraph e m).reachableSetoid) = m + 1 := h1
      omega
    · -- Otherwise the `m - 1` components without the `m - 2` longest edges lie in classes of `D`.
      by_contra! hlt
      have hadj (x y : X) (hxy : (cutGraph e (m - 2)).Adj x y) : D.1 x y := by
        by_contra h
        obtain ⟨i, hi, hd⟩ := adj_cutGraph e hxy
        have h1 := partitionGap_le D.1 h
        have h2 : edgeLength (e i).1 ≤ spectrumLength e (m - 1) := by
          rw [spectrumLength, dite_eq_left (by omega)]
          exact he (Fin.mk_le_mk.2 (by omega))
        linarith
      have hsub (x y : X) (hxy : (cutGraph e (m - 2)).Reachable x y) : D.1 x y := by
        obtain ⟨p⟩ := hxy
        induction p with
        | nil => exact D.1.refl _
        | cons h p ih => exact D.1.trans (hadj _ _ h) ih
      have hle := Nat.card_le_card_of_surjective
        (Quotient.map' (s₁ := (cutGraph e (m - 2)).reachableSetoid) (s₂ := D.1) id hsub)
        (fun c ↦ by
          obtain ⟨x, rfl⟩ := Quotient.exists_rep c
          exact ⟨Quotient.mk _ x, rfl⟩)
      have h1 := card_connectedComponent_cutGraph hG.1 e (j := m - 2) (by omega)
      have h2 := hcard.1 D.2
      have h3 : Nat.card (Quotient (cutGraph e (m - 2)).reachableSetoid) = m - 2 + 1 := h1
      omega

/-- Theorem 3.3 of A. O. Ivanov and A. A. Tuzhilin (arXiv:1907.03828): let `X` be a finite
ultrametric space with `n` points, let `σ₁ ≥ … ≥ σₙ₋₁` be the edge lengths of a minimal spanning
tree, and let `Y` be a simplex with `m` points and distances `l > 0`. Then `2 d_GH(Y, X)` is
* `σ₁` for `m = 1`;
* `max {σ₁ - l, σₘ, l - σₘ₋₁}` for `1 < m < n`;
* `max {σ₁ - l, l - σₙ₋₁}` for `1 < m = n`;
* `max {σ₁ - l, l}` for `m > n`, where `m` may be infinite. -/
theorem two_mul_correspondenceEGHDist_simplex_ultrametric {Y : Type u} [MetricSpace Y] {l : ℝ}
    (hl : 0 < l) (hY : IsMetricSimplex l Y) :
    (#Y = 1 → 2 * correspondenceEGHDist Y X = ENNReal.ofReal (spectrumLength e 1)) ∧
    (1 < #Y → #Y < #X → 2 * correspondenceEGHDist Y X = ENNReal.ofReal
      (max (max (spectrumLength e 1 - l) (spectrumLength e (Nat.card Y)))
        (l - spectrumLength e (Nat.card Y - 1)))) ∧
    (1 < #Y → #Y = #X → 2 * correspondenceEGHDist Y X = ENNReal.ofReal
      (max (spectrumLength e 1 - l) (l - spectrumLength e (Nat.card X - 1)))) ∧
    (#X < #Y → 2 * correspondenceEGHDist Y X = ENNReal.ofReal
      (max (spectrumLength e 1 - l) l)) := by
  have hX : Nonempty X := hG.1.connected.nonempty
  have hdiam := diam_eq_spectrumLength_one hG he
  have hmid (h1 : 1 < #Y) (h2 : #Y ≤ #X) : 2 * correspondenceEGHDist Y X = ENNReal.ofReal
      (max (max (spectrumLength e 1 - l) (spectrumLength e (Nat.card Y)))
        (l - spectrumLength e (Nat.card Y - 1))) := by
    have := one_lt_iff_nontrivial.1 h1
    rw [two_mul_correspondenceEGHDist_simplex hl hY h2, iInf_partition_eq hG he h2, hdiam, max_comm,
      max_assoc]
  refine ⟨fun h ↦ ?_, fun h1 h2 ↦ hmid h1 h2.le, fun h1 h2 ↦ ?_, fun h ↦ ?_⟩
  · have hu := (Cardinal.eq_one_iff_unique.1 h)
    obtain ⟨_, ⟨y⟩⟩ := hu
    let _ : Unique Y := uniqueOfSubsingleton y
    rw [two_mul_correspondenceEGHDist_of_unique, hdiam]
  · have hk : k + 1 = Nat.card X := by
      rw [← hG.1.ncard_edgeSet_add_one, ← Nat.card_coe_set_eq, ← Nat.card_congr e,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have hc : Nat.card Y = Nat.card X := congrArg toNat h2
    have h0 : spectrumLength e (Nat.card X) = 0 := by
      rw [spectrumLength, dite_eq_right (by omega)]
    have hX1 : 1 < Nat.card X := by
      have := one_lt_iff_nontrivial.1 (h2 ▸ h1)
      exact Finite.one_lt_card
    have ha := spectrumLength_antitone he (show 1 ≤ Nat.card X - 1 by omega)
    rw [hmid h1 h2.le, hc, h0, max_assoc]
    congr 1
    apply le_antisymm
    · refine max_le (le_max_left _ _) (max_le ?_ (le_max_right _ _))
      rcases le_total l (spectrumLength e 1) with h | h
      · exact le_max_of_le_left (by linarith)
      · exact le_max_of_le_right (by linarith)
    · exact max_le_max le_rfl (le_max_right _ _)
  · rw [two_mul_correspondenceEGHDist_simplex_of_card_lt hl hY h, hdiam, max_comm]

end Ultrametric

end Distance

end TopComb
