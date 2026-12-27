module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TopComb.Subdivisions.Delaunay

/-!
# Minimum spanning trees and the Delaunay subdivision

Let `a` be a finite family of different points of a Euclidean space of any dimension. A minimum
spanning tree of the points is a tree on the index set whose edges have the smallest possible total
length. Every edge of a minimum spanning tree is a cell of the Delaunay subdivision, because the
ball that has the edge as a diameter contains no other point.

## Main definitions

* `graphLength a G`: the sum of the lengths of the edges of `G`.
* `IsMinSpanningTree a G`: `G` is a tree of the smallest possible length.

## Main results

* `exists_isMinSpanningTree`: minimum spanning trees exist.
* `IsMinSpanningTree.graphLength_le`: a minimum spanning tree is at most as long as every connected
  graph.
* `IsMinSpanningTree.dist_le_max`: an edge is not the longest side of a triangle.
* `IsMinSpanningTree.dist_midpoint_lt`: the ball with an edge as a diameter contains no other point.
* `IsMinSpanningTree.pair_mem_delaunaySubdivision`: **the edges of a minimum spanning tree are edges
  of the Delaunay subdivision**.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 5.7, Bibliography and remarks, and Exercise 5.7.6.
-/

@[expose] public section

open Module TopComb.Subdivisions
open scoped RealInnerProductSpace

namespace TopComb.VoronoiDiagrams

variable {ι E : Type*} [NormedAddCommGroup E] {a : ι → E}
  {G H : SimpleGraph ι} {i j k : ι}

/-- The distance between the points of the two labels of an unordered pair. -/
noncomputable def pairLength (a : ι → E) : Sym2 ι → ℝ :=
  Sym2.lift ⟨fun i j => dist (a i) (a j), fun _ _ => dist_comm _ _⟩

@[simp] theorem pairLength_mk (a : ι → E) (i j : ι) : pairLength a s(i, j) = dist (a i) (a j) := rfl

theorem pairLength_nonneg (a : ι → E) (e : Sym2 ι) : 0 ≤ pairLength a e := by
  induction e using Sym2.ind with
  | _ i j => exact dist_nonneg

/-- The total length of the edges of a graph on the index set of a family of points. -/
noncomputable def graphLength (a : ι → E) (G : SimpleGraph ι) : ℝ :=
  ∑ᶠ e ∈ G.edgeSet, pairLength a e

/-- A minimum spanning tree of a family of points: a tree on the index set whose total length is at
most the total length of every tree. -/
structure IsMinSpanningTree (a : ι → E) (G : SimpleGraph ι) : Prop where
  isTree : G.IsTree
  le_of_isTree {H : SimpleGraph ι} : H.IsTree → graphLength a G ≤ graphLength a H

private theorem finsum_pairLength_nonneg (a : ι → E) (s : Set (Sym2 ι)) :
    0 ≤ ∑ᶠ e ∈ s, pairLength a e :=
  finsum_nonneg fun e => finsum_nonneg fun _ => pairLength_nonneg a e

variable [Finite ι]

theorem graphLength_mono (h : G ≤ H) : graphLength a G ≤ graphLength a H := by
  have h1 : G.edgeSet ⊆ H.edgeSet := SimpleGraph.edgeSet_mono h
  rw [graphLength, graphLength, ← finsum_mem_inter_add_sdiff (s := H.edgeSet) G.edgeSet
    (Set.toFinite _), Set.inter_eq_right.2 h1]
  exact le_add_of_nonneg_right (finsum_pairLength_nonneg a _)

/-- **A minimum spanning tree exists.** -/
theorem exists_isMinSpanningTree [Nonempty ι] (a : ι → E) : ∃ G, IsMinSpanningTree a G := by
  obtain ⟨T, -, hT⟩ := (SimpleGraph.connected_top (V := ι)).exists_isTree_le
  obtain ⟨G, hG, h⟩ := (Set.toFinite {G : SimpleGraph ι | G.IsTree}).exists_minimalFor
    (graphLength a) _ ⟨T, hT⟩
  exact ⟨G, hG, fun {H} hH => (le_total (graphLength a G) (graphLength a H)).elim id (h hH)⟩

namespace IsMinSpanningTree

/-- A minimum spanning tree is at most as long as every connected graph. -/
theorem graphLength_le (hG : IsMinSpanningTree a G) (hH : H.Connected) :
    graphLength a G ≤ graphLength a H := by
  obtain ⟨T, hTH, hT⟩ := hH.exists_isTree_le
  exact (hG.le_of_isTree hT).trans (graphLength_mono hTH)

/-- The exchange of the edge `{i, j}` for the edge `{k, j}`, if `k` is connected with `i` without
the edge `{i, j}`. -/
private theorem dist_le_of_reachable (hG : IsMinSpanningTree a G) (hij : G.Adj i j) (hkj : k ≠ j)
    (hk : (G.deleteEdges {s(i, j)}).Reachable k i) : dist (a i) (a j) ≤ dist (a k) (a j) := by
  let H := G.deleteEdges {s(i, j)} ⊔ SimpleGraph.edge k j
  have h1 : G.deleteEdges {s(i, j)} ≤ H := le_sup_left
  have hkj' : H.Adj k j := Or.inr ((SimpleGraph.edge_adj _ _ _ _).2 ⟨.inl ⟨rfl, rfl⟩, hkj⟩)
  have h2 : H.Reachable i j := (hk.mono h1).symm.trans hkj'.reachable
  have h3 : ∀ u v, G.Adj u v → H.Reachable u v := fun u v huv => by
    by_cases h : s(u, v) = s(i, j)
    · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h2
      · exact h2.symm
    · exact (h1 (SimpleGraph.deleteEdges_adj.2 ⟨huv, h⟩)).reachable
  have h4 : ∀ u v, G.Walk u v → H.Reachable u v := fun u v p => by
    induction p with
    | nil => exact .refl _
    | cons h _ ih => exact (h3 _ _ h).trans ih
  have := hG.isTree.connected.nonempty
  have hH : H.Connected := ⟨fun u v => by
    obtain ⟨p⟩ := hG.isTree.connected.preconnected u v
    exact h4 u v p⟩
  have h5 := hG.graphLength_le hH
  have h6 : graphLength a G = dist (a i) (a j) + graphLength a (G.deleteEdges {s(i, j)}) := by
    rw [graphLength, graphLength, SimpleGraph.edgeSet_deleteEdges,
      ← finsum_mem_inter_add_sdiff (s := G.edgeSet) {s(i, j)} (Set.toFinite _),
      Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hij), finsum_mem_singleton, pairLength_mk]
  have h7 : graphLength a H ≤ dist (a k) (a j) + graphLength a (G.deleteEdges {s(i, j)}) := by
    rw [graphLength, graphLength, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge_of_ne hkj]
    have h8 := finsum_mem_union_inter (f := pairLength a)
      (Set.toFinite (G.deleteEdges {s(i, j)}).edgeSet) (Set.toFinite {s(k, j)})
    rw [finsum_mem_singleton, pairLength_mk] at h8
    have h9 : 0 ≤ ∑ᶠ e ∈ (G.deleteEdges {s(i, j)}).edgeSet ∩ {s(k, j)}, pairLength a e :=
      finsum_pairLength_nonneg a _
    linarith
  linarith

/-- **An edge of a minimum spanning tree is not the longest side of a triangle.** -/
theorem dist_le_max (hG : IsMinSpanningTree a G) (hij : G.Adj i j) (hki : k ≠ i) (hkj : k ≠ j) :
    dist (a i) (a j) ≤ max (dist (a k) (a i)) (dist (a k) (a j)) := by
  -- without the edge `{i, j}` every vertex is connected with `i` or with `j`
  have h : ∀ u v, G.Walk u v → v = i → (G.deleteEdges {s(i, j)}).Reachable u i ∨
      (G.deleteEdges {s(i, j)}).Reachable u j := fun u v p => by
    induction p with
    | nil => rintro rfl; exact .inl (.refl _)
    | @cons u v _ huv _ ih =>
      intro hv
      by_cases hs : s(u, v) = s(i, j)
      · rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl (.refl _)
        · exact .inr (.refl _)
      · have h1 : (G.deleteEdges {s(i, j)}).Reachable u v :=
          (SimpleGraph.deleteEdges_adj.2 ⟨huv, hs⟩).reachable
        exact (ih hv).imp h1.trans h1.trans
  obtain ⟨p⟩ := hG.isTree.connected.preconnected k i
  rcases h k i p rfl with h1 | h1
  · exact (dist_le_of_reachable hG hij hkj h1).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    rw [dist_comm]
    rw [Sym2.eq_swap] at h1
    exact dist_le_of_reachable hG hij.symm hki h1

variable [InnerProductSpace ℝ E]

omit [Finite ι] in
/-- A point of the ball with the diameter `[x, y]` sees the diameter under an angle of at least
`90°`. -/
private theorem dist_sq_add_dist_sq_le {x y z : E}
    (h : dist z (midpoint ℝ x y) ≤ dist x y / 2) :
    dist z x ^ 2 + dist z y ^ 2 ≤ dist x y ^ 2 := by
  have h1 : z - midpoint ℝ x y = (2 : ℝ)⁻¹ • ((z - x) + (z - y)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have h2 := pow_le_pow_left₀ dist_nonneg h 2
  rw [dist_eq_norm z, h1, norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num)] at h2
  have h3 := parallelogram_law_with_norm ℝ (z - x) (z - y)
  rw [sub_sub_sub_cancel_left, ← dist_eq_norm, dist_comm y x] at h3
  rw [dist_eq_norm z, dist_eq_norm z]
  nlinarith

/-- **The ball that has an edge of a minimum spanning tree as a diameter contains no other point.**
-/
theorem dist_midpoint_lt (hG : IsMinSpanningTree a G) (ha : Function.Injective a) (hij : G.Adj i j)
    (hki : k ≠ i) (hkj : k ≠ j) :
    dist (a i) (a j) / 2 < dist (a k) (midpoint ℝ (a i) (a j)) := by
  by_contra! h
  have h1 := dist_sq_add_dist_sq_le h
  have h2 : 0 < dist (a k) (a i) := dist_pos.2 (ha.ne hki)
  have h3 : 0 < dist (a k) (a j) := dist_pos.2 (ha.ne hkj)
  have h4 : 0 ≤ dist (a i) (a j) := dist_nonneg
  rcases le_max_iff.1 (hG.dist_le_max hij hki hkj) with h5 | h5
  · nlinarith [pow_le_pow_left₀ h4 h5 2, pow_pos h3 2]
  · nlinarith [pow_le_pow_left₀ h4 h5 2, pow_pos h2 2]

/-- **The Delaunay subdivision contains every minimum spanning tree** (J. Matoušek, *Lectures on
Discrete Geometry*, p. 122 and Exercise 5.7.6): the two ends of an edge of the tree form a cell. -/
theorem pair_mem_delaunaySubdivision {ι : Type*} [Fintype ι] [DecidableEq ι]
    [FiniteDimensional ℝ E] {a : ι → E} {G : SimpleGraph ι} {i j : ι}
    (hG : IsMinSpanningTree a G) (ha : Function.Injective a) (hij : G.Adj i j) :
    {i, j} ∈ (delaunaySubdivision a).cells := by
  have hi : dist (a i) (midpoint ℝ (a i) (a j)) = dist (a i) (a j) / 2 := by
    rw [dist_left_midpoint, Real.norm_of_nonneg zero_le_two]
    ring
  have hj : dist (a j) (midpoint ℝ (a i) (a j)) = dist (a i) (a j) / 2 := by
    rw [dist_right_midpoint, Real.norm_of_nonneg zero_le_two]
    ring
  refine mem_delaunaySubdivision_iff.2 ⟨Finset.insert_nonempty _ _, midpoint ℝ (a i) (a j),
    dist (a i) (a j) / 2, fun k => ?_, fun k => ?_⟩
  · by_cases hki : k = i
    · rw [hki, hi]
    by_cases hkj : k = j
    · rw [hkj, hj]
    exact (hG.dist_midpoint_lt ha hij hki hkj).le
  · rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact hi
      · exact hj
    · intro h
      by_contra! hk
      exact (hG.dist_midpoint_lt ha hij hk.1 hk.2).ne' h

end IsMinSpanningTree

end TopComb.VoronoiDiagrams
