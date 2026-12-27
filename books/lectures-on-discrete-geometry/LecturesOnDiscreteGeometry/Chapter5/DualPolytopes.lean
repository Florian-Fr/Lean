module

public import TopComb.Polytopes.Crosspolytopes
public import TopComb.Polytopes.FacetGraphs
public import TopComb.Polytopes.SimpleForms

/-!
# Chapter 5: The face lattice and the dual polytope

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.3, pp. 89–90.

The dual set `P*` of a set `P ⊆ ℝ^d` is `InnerProductSpace.oneSidedPolar P`, see
`definition_5_1_3`. The number `faceRank F` is `dim F + 1` for a nonempty face `F`, and
`faceRank ∅ = 0`.
-/

public section

open Set Convex OrderDual TopComb.Polytope TopComb.Polytopes InnerProductSpace

namespace LecturesOnDiscreteGeometry

section Lattice

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- **The face lattice is atomic and coatomic** (p. 89). Every face of a polytope is the convex hull
of the vertices that it contains, and for a polytope of dimension at least one every face other than
`P` is the intersection of the facets that contain it. In the face lattice every element is a join
of atoms and a meet of coatoms. -/
theorem page_89_atomic_coatomic {P : Set E} (hP : IsPolytope P) :
    (∀ F, IsFace P F → F = convexHull ℝ (P.extremePoints ℝ ∩ F)) ∧
      (1 ≤ affineDim P → ∀ F, IsFace P F → F = P ∩ ⋂₀ {H | IsFacet P H ∧ F ⊆ H}) ∧
      IsAtomistic (FaceLattice P) ∧ IsCoatomistic (FaceLattice P) := by
  have := Fact.mk hP
  refine ⟨fun F hF => ?_, fun hd F hF => eq_inter_facets hP hd hF, inferInstance, inferInstance⟩
  have h := (hP.of_isFace hF).convexHull_extremePoints
  have h1 : F.extremePoints ℝ = P.extremePoints ℝ ∩ F :=
    Set.ext fun _ => mem_extremePoints_face hF
  rw [h1] at h
  exact h

/-- **Vertex–facet incidences** (p. 89). The vertex sets of the facets determine the vertex sets of
all faces: these are the empty set and the intersections of vertex sets of facets, where the empty
intersection is the set of all vertices. Two polytopes are combinatorially equivalent if and only if
there is a bijection of the vertices that carries the vertex sets of the facets of one to those of
the other. -/
theorem page_89_vertex_facet_incidences {P : Set E} {Q : Set E'} (hP : IsPolytope P)
    (hQ : IsPolytope Q) :
    (∀ S : Set (P.extremePoints ℝ), (∃ F, IsFace P F ∧ Subtype.val ⁻¹' F = S) ↔
      S = ∅ ∨ ∃ 𝒯 : Set (Set (P.extremePoints ℝ)),
        (∀ T ∈ 𝒯, ∃ H, IsFacet P H ∧ Subtype.val ⁻¹' H = T) ∧ S = ⋂₀ 𝒯) ∧
    (Nonempty (FaceLattice P ≃o FaceLattice Q) ↔ ∃ σ : P.extremePoints ℝ ≃ Q.extremePoints ℝ,
      ∀ S : Set (P.extremePoints ℝ), (∃ H, IsFacet P H ∧ Subtype.val ⁻¹' H = S) ↔
        ∃ H, IsFacet Q H ∧ Subtype.val ⁻¹' H = σ '' S) := by
  have h1 : ∀ S : Set (P.extremePoints ℝ), (∃ F, IsFacet P F ∧ Subtype.val ⁻¹' F = S) ↔
      S ∈ facetVertexSets P := fun S => exists_congr fun F => and_congr_right fun _ => eq_comm
  have h2 : ∀ S : Set (Q.extremePoints ℝ), (∃ F, IsFacet Q F ∧ Subtype.val ⁻¹' F = S) ↔
      S ∈ facetVertexSets Q := fun S => exists_congr fun F => and_congr_right fun _ => eq_comm
  simp only [h1, h2]
  refine ⟨fun S => ?_, nonempty_orderIso_iff_facetVertexSets hP hQ⟩
  exact (exists_congr fun F => and_congr_right fun _ => eq_comm).trans (mem_faceVertexSets_iff hP)

end Lattice

variable {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}

/-- **The dual polytope** (p. 90). If the polytope `P` contains the origin in its interior, then the
dual set `P*` is a polytope with the origin in its interior, and `P** = P`. -/
theorem page_90_dual_polytope (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    IsPolytope (oneSidedPolar P) ∧ 0 ∈ interior (oneSidedPolar P) ∧
      oneSidedPolar (oneSidedPolar P) = P := by
  refine ⟨isPolytope_oneSidedPolar hP h0,
    zero_mem_interior_oneSidedPolar hP.isCompact.isBounded, ?_⟩
  exact oneSidedPolar_oneSidedPolar_of_isClosed_of_convex hP.isCompact.isClosed hP.convex
    (interior_subset h0)

/-- **Proposition 5.3.5** (p. 90). Let `P` be a polytope in `ℝ^d` with the origin in its interior.
The map that takes a face `F` to the set of the points `y ∈ P*` with `⟨x, y⟩ = 1` for all `x ∈ F` is
a bijection from the faces of `P` to the faces of `P*` that reverses inclusion. It takes the
`j`-faces to the `(d - j - 1)`-faces, `j = -1, 0, …, d`, where `-1` is the dimension of the empty
face. -/
theorem proposition_5_3_5 (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    ∃ e : FaceLattice P ≃o (FaceLattice (oneSidedPolar P))ᵒᵈ,
      (∀ F, (ofDual (e F)).1 = {y | y ∈ oneSidedPolar P ∧ ∀ x ∈ F.1, inner ℝ x y = 1}) ∧
        ∀ F, faceRank F.1 + faceRank (ofDual (e F)).1 = d + 1 := by
  refine ⟨dualFaceOrderIso hP h0, fun F => ?_, fun F => ?_⟩
  · rw [coe_dualFaceOrderIso]
    rfl
  · rw [coe_dualFaceOrderIso, faceRank_add_faceRank_dualFace hP h0 F.2, finrank_euclideanSpace_fin]

/-- **Duals of simple and of simplicial polytopes** (p. 90). The dual of a simple polytope is
simplicial, and vice versa. -/
theorem page_90_dual_simple (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    (IsSimple P ↔ IsSimplicial (oneSidedPolar P)) ∧
      (IsSimplicial P ↔ IsSimple (oneSidedPolar P)) :=
  ⟨(isSimplicial_oneSidedPolar_iff hP h0).symm, (isSimple_oneSidedPolar_iff hP h0).symm⟩

/-- **The dual of a simplex** (p. 90). The dual of a polytope with the origin in its interior is a
simplex if and only if the polytope is a simplex. -/
theorem page_90_dual_simplex (hP : IsPolytope P) (h0 : 0 ∈ interior P) :
    IsSimplex P ↔ IsSimplex (oneSidedPolar P) :=
  (show IsCombinatoriallyPolar P (oneSidedPolar P) from
    ⟨InnerProductSpace.dualFaceOrderIso hP h0⟩).isSimplex_iff hP
      (InnerProductSpace.isPolytope_oneSidedPolar hP h0)

/-- **The graph of the dual polytope** (p. 90). Let `P` be a polytope of dimension three. The graph
of `P*` is the dual graph of the graph of `P`: its vertices correspond to the facets of `P`, and two
of them are adjacent if and only if the facets have a common edge. -/
theorem page_90_dual_graph {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsPolytope P)
    (h0 : 0 ∈ interior P) :
    ∃ e : (oneSidedPolar P).extremePoints ℝ ≃ {F : Set (EuclideanSpace ℝ (Fin 3)) // IsFacet P F},
      ∀ u v, (graph (oneSidedPolar P)).Adj u v ↔ e u ≠ e v ∧ IsEdge P ((e u).1 ∩ (e v).1) := by
  have hd : affineDim P = 3 := by
    rw [affineDim_eq_finrank ⟨0, h0⟩, finrank_euclideanSpace_fin]
  obtain ⟨e⟩ := IsCombinatoriallyPolar.nonempty_graph_iso_facetGraph
    (InnerProductSpace.isPolytope_oneSidedPolar hP h0) hP (by omega)
    (show IsCombinatoriallyPolar P (oneSidedPolar P) from
      ⟨InnerProductSpace.dualFaceOrderIso hP h0⟩).symm
  refine ⟨e.toEquiv, fun u v => ?_⟩
  rw [← e.map_adj_iff, facetGraph_adj_iff_affineDim_eq_one hd]
  refine and_congr_right fun _ => ⟨fun h => ⟨?_, ?_, h⟩, fun h => h.2.2⟩
  · exact IsExposed.inter (e u).2.1 (e v).2.1
  · by_contra h1
    change affineDim ((e u).1 ∩ (e v).1) = 1 at h
    change ¬((e u).1 ∩ (e v).1).Nonempty at h1
    rw [not_nonempty_iff_eq_empty.1 h1, affineDim_empty] at h
    exact zero_ne_one h

end LecturesOnDiscreteGeometry
