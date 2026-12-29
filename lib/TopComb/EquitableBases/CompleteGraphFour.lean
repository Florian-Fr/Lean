module

public import TopComb.EquitableBases.Partitions
public import TopComb.GraphComplexes.Forests

/-! # Two sets cannot always be divided equally: the complete graph with four vertices

The six edges of the complete graph `K₄` with the vertices `0, 1, 2, 3` can be partitioned into two
spanning trees, that is, into two bases of its graphic matroid. For the disjoint sets
`S₁ = {01, 23}` and `S₂ = {02, 13}` there is no partition into two spanning trees such that the
first one has exactly one edge in `S₁` and exactly one edge in `S₂`
(`completeGraph_four_two_sets`). So the bounds for two sets in
`TopComb.EquitableBases.exists_partition_two_sets` cannot be replaced by a difference of at most one
for both sets.

* `isBase_edgeOracle`: the edge sets of spanning trees are bases of the graphic matroid.

## References

* H. Akrami, S. Liu, R. Raj, L. A. Végh, *Matroids are Equitable*, arXiv:2507.12100.
-/

@[expose] public section

namespace TopComb

namespace EquitableBases

open Set GraphComplexes

/-- The edge set of a spanning tree is a basis of the graphic matroid. -/
theorem isBase_edgeOracle {V : Type*} [Finite V] {G T : SimpleGraph V} (hT : T.IsTree)
    (hTG : T ≤ G) : (graphicMatroid G).IsBase (edgeOracle T) := by
  rw [Matroid.isBase_iff_maximal_indep]
  refine ⟨⟨fun e he => SimpleGraph.edgeSet_mono hTG he, ?_⟩, fun J hJ hTJ => ?_⟩
  · rw [graphOfEdges_edgeOracle]
    exact hT.isAcyclic
  · have h1 := (SimpleGraph.isTree_iff_maximal_isAcyclic.mp hT).2
    have h2 : T ≤ graphOfEdges J := by
      have := graphOfEdges_mono hTJ
      rwa [graphOfEdges_edgeOracle] at this
    have h3 := h1.2 hJ.2 h2
    intro e he
    obtain ⟨x, y, hxy, rfl⟩ := exists_eq_potentialEdge e
    exact h3 ((graphOfEdges_adj_of_ne hxy).2 he)

/-- A basis of a graphic matroid does not contain the three edges of a triangle. -/
theorem not_mem_triangle {V : Type*} [Finite V] {G : SimpleGraph V} {A : Set (PotentialEdge V)}
    (hA : (graphicMatroid G).IsBase A) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ (potentialEdge hxy ∈ A ∧ potentialEdge hxz ∈ A ∧ potentialEdge hyz ∈ A) := by
  classical
  rintro ⟨h1, h2, h3⟩
  refine (graphicMatroid_indep_iff.mp hA.indep).2.cliqueFree_three {x, y, z} ?_
  rw [SimpleGraph.is3Clique_triple_iff]
  exact ⟨(graphOfEdges_adj_of_ne _).2 h1, (graphOfEdges_adj_of_ne _).2 h2,
    (graphOfEdges_adj_of_ne _).2 h3⟩

theorem mem_iff_notMem_of_ncard_inter_pair {α : Type*} {A : Set α} {x y : α} (hxy : x ≠ y)
    (h : (A ∩ {x, y}).ncard = 1) : x ∈ A ↔ y ∉ A := by
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · rw [inter_eq_right.mpr (pair_subset hx hy), ncard_pair hxy] at h
    exact absurd h (by decide)
  · simp [hx, hy]
  · simp [hx, hy]
  · have h1 : A ∩ {x, y} = ∅ := by
      ext a
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨h1, rfl | rfl⟩
      · exact hx h1
      · exact hy h1
    rw [h1, ncard_empty] at h
    exact absurd h (by decide)

/-- **The complete graph with four vertices.** The edge set of `K₄` is the disjoint union of two
bases of the graphic matroid, that is, of the edge sets of two spanning trees. For the sets
`S₁ = {01, 23}` and `S₂ = {02, 13}` of edges there is no partition of the edges into two bases
`B₁`, `B₂` with `|B₁ ∩ S₁| = 1` and `|B₁ ∩ S₂| = 1`. Example 4.3 of arXiv:2507.12100 (H. Akrami,
S. Liu, R. Raj, L. A. Végh). -/
theorem completeGraph_four_two_sets :
    (∃ B : Fin 2 → Set (PotentialEdge (Fin 4)),
      IsBasePartition (graphicMatroid ⊤) (graphicMatroid (⊤ : SimpleGraph (Fin 4))).E B) ∧
    ∀ B : Fin 2 → Set (PotentialEdge (Fin 4)),
      IsBasePartition (graphicMatroid ⊤) (graphicMatroid (⊤ : SimpleGraph (Fin 4))).E B →
      ¬ ((B 0 ∩ {potentialEdge (show (0 : Fin 4) ≠ 1 by decide),
            potentialEdge (show (2 : Fin 4) ≠ 3 by decide)}).ncard = 1 ∧
        (B 0 ∩ {potentialEdge (show (0 : Fin 4) ≠ 2 by decide),
            potentialEdge (show (1 : Fin 4) ≠ 3 by decide)}).ncard = 1) := by
  constructor
  · -- the paths `2 - 0 - 1 - 3` and `0 - 3 - 2 - 1`
    let σ : Equiv.Perm (Fin 4) := ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩
    let τ : Equiv.Perm (Fin 4) := ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩
    let T : Equiv.Perm (Fin 4) → SimpleGraph (Fin 4) := fun σ =>
      (SimpleGraph.pathGraph 4).comap σ.symm
    have hT (σ : Equiv.Perm (Fin 4)) : (graphicMatroid ⊤).IsBase (edgeOracle (T σ)) :=
      isBase_edgeOracle ((SimpleGraph.Iso.comap σ.symm _).isTree_iff.mpr
        (SimpleGraph.isTree_pathGraph.mpr (by decide))) le_top
    have hadj : ∀ x y : Fin 4, x ≠ y → ((T σ).Adj x y ↔ ¬ (T τ).Adj x y) := by
      simp only [T, SimpleGraph.comap_adj, SimpleGraph.pathGraph_adj]
      decide
    have hd : Disjoint (edgeOracle (T σ)) (edgeOracle (T τ)) := by
      rw [disjoint_left]
      intro e
      obtain ⟨x, y, hxy, rfl⟩ := exists_eq_potentialEdge e
      exact (hadj x y hxy).mp
    refine ⟨![edgeOracle (T σ), edgeOracle (T τ)], ?_⟩
    convert isBasePartition_pair (hT σ) (hT τ) hd using 1
    ext e
    obtain ⟨x, y, hxy, rfl⟩ := exists_eq_potentialEdge e
    have := hadj x y hxy
    rw [graphicMatroid_ground, mem_union, potentialEdge_mem_edgeOracle,
      potentialEdge_mem_edgeOracle, potentialEdge_mem_edgeOracle, SimpleGraph.top_adj]
    tauto
  · rintro B hB ⟨h1, h2⟩
    have g1 := mem_iff_notMem_of_ncard_inter_pair (by
      rw [Ne, potentialEdge_eq_iff]; decide) h1
    have g2 := mem_iff_notMem_of_ncard_inter_pair (by
      rw [Ne, potentialEdge_eq_iff]; decide) h2
    have hcompl (e : PotentialEdge (Fin 4)) : e ∈ B 1 ↔ e ∉ B 0 := by
      constructor
      · exact fun h3 h4 => absurd (hB.eq_of_mem h3 h4) (by decide)
      · intro h3
        obtain ⟨x, y, hxy, rfl⟩ := exists_eq_potentialEdge e
        have h4 : potentialEdge hxy ∈ ⋃ i, B i := by
          rw [hB.iUnion_eq]
          exact hxy
        obtain ⟨i, hi⟩ := mem_iUnion.mp h4
        fin_cases i
        · exact absurd hi h3
        · exact hi
    have t (i : Fin 2) {x y z : Fin 4} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :=
      not_mem_triangle (hB.isBase i) hxy hxz hyz
    have a1 := t 0 (x := 0) (y := 1) (z := 2) (by decide) (by decide) (by decide)
    have a2 := t 0 (x := 0) (y := 1) (z := 3) (by decide) (by decide) (by decide)
    have a3 := t 0 (x := 0) (y := 2) (z := 3) (by decide) (by decide) (by decide)
    have a4 := t 0 (x := 1) (y := 2) (z := 3) (by decide) (by decide) (by decide)
    have b1 := t 1 (x := 0) (y := 1) (z := 2) (by decide) (by decide) (by decide)
    have b2 := t 1 (x := 0) (y := 1) (z := 3) (by decide) (by decide) (by decide)
    have b3 := t 1 (x := 0) (y := 2) (z := 3) (by decide) (by decide) (by decide)
    have b4 := t 1 (x := 1) (y := 2) (z := 3) (by decide) (by decide) (by decide)
    simp only [hcompl] at b1 b2 b3 b4
    grind

end EquitableBases

end TopComb
