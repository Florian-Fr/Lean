module

public import TopComb.Planar.Faces
public import TopComb.Polytopes.PlaneDiagramTypes
public import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Convex drawings of 3-connected planar graphs

* `TopComb.GeometricPolyhedralComplex.IsDiagram.regions_eq`: **the regions of the drawing of a
  2-diagram in a plane** are the interiors of the cells of dimension two and the complement of the
  underlying polygon.
* `TopComb.GeometricPolyhedralComplex.IsDiagram.exists_graph_iso_of_latticeIso`: an isomorphism of
  the face lattice of a 2-diagram with the face lattice of a polytope comes from an isomorphism of
  the graphs.
* `TopComb.Polytopes.exists_isDiagram_graph_iso_of_isFacet`: the Schlegel diagram for a facet of a
  polytope of dimension three, with an isomorphism of the graphs.
* `TopComb.exists_convex_drawing_of_isNonseparatingInducedCycle`,
  `TopComb.exists_convex_drawing`: **every finite planar 3-connected graph has a drawing with
  straight edges such that all bounded regions are the interiors of convex polygons, and the union
  of these polygons is a convex polygon**. The vertices of the outer polygon can be the vertices of
  any chordless cycle that does not separate the graph.

The drawing is a Schlegel diagram of a polytope of dimension three with the given graph.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Corollary 4.9.
-/

@[expose] public section

open Set Convex TopComb.Polytopes Bornology

namespace TopComb.GeometricPolyhedralComplex

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {Γ : GeometricPolyhedralComplex E} {C : Set E} {P : Set E'}

open DiagramLattice

/-- **An isomorphism of the face lattice of a 2-diagram with the face lattice of a polytope** comes
from an isomorphism of the graphs. -/
theorem IsDiagram.exists_graph_iso_of_latticeIso (h : Γ.IsDiagram 2) (hP : IsPolytope P)
    (φ : DiagramLattice Γ ≃o FaceLattice P) : ∃ σ : Γ.graph ≃g Polytopes.graph P,
      ∀ (x : DiagramLattice Γ) (v : Γ.vertices), (σ v : E') ∈ (φ x).1 ↔ v ∈ x.vertexSet := by
  have := h.finite_vertices
  obtain ⟨R, hR, hd, -, ⟨σ⟩⟩ := exists_graph_iso_of_isPlanarGraph
    (isPlanarGraph_graph h.isPolytope.convex h.affineDim_eq.le) h.isVertexConnected_graph
  obtain ⟨ψ, hψ⟩ := h.exists_latticeIso_of_graph_iso hR hd σ
  obtain ⟨τ, hτ⟩ := exists_graphIso hR hP (ψ.symm.trans φ)
  refine ⟨σ.trans τ, fun x v => ?_⟩
  have h1 := hτ (ψ x) (σ v)
  rw [hψ] at h1
  rw [← h1]
  exact iff_of_eq (congrArg (fun y : DiagramLattice Γ => (τ (σ v) : E') ∈ (φ y).1)
    (ψ.symm_apply_apply x).symm)

namespace IsDiagram

variable (h : Γ.IsDiagram 2) (hE : Module.finrank ℝ E = 2)
include h hE

/-- **The regions of the drawing of a 2-diagram** in a plane are the interiors of the
two-dimensional cells and the complement of the underlying polygon. -/
theorem regions_eq : isStraightDrawing_graph.drawing.regions (univ : Set Γ.graph.edgeSet) =
    {R | ∃ C ∈ Γ.cells, affineDim C = 2 ∧ R = interior C} ∪ {(⋃₀ Γ.cells)ᶜ} := by
  have := h.finite_vertices
  have hsupp {x : E} : x ∈ (isStraightDrawing_graph (Γ := Γ)).drawing.support univ ↔
      ∃ D ∈ Γ.cells, affineDim D ≤ 1 ∧ x ∈ D := by
    rw [IsStraightDrawing.mem_support_drawing]
    constructor
    · rintro (⟨v, rfl⟩ | ⟨a, b, hab, hx⟩)
      · exact ⟨_, mem_vertices_iff.1 v.2, by rw [affineDim_singleton]; omega, rfl⟩
      · exact ⟨_, hab.2, by rw [affineDim_segment fun h => hab.1 (Subtype.ext h)], hx⟩
    · rintro ⟨D, hD, hd, hx⟩
      obtain ⟨v, hv, -⟩ := exists_vertex_max (Γ.isPolytope hD) (Γ.nonempty hD) 0
      by_cases hD' : ∃ w ∈ D.extremePoints ℝ, w ≠ v
      · obtain ⟨w, hw, hwv⟩ := hD'
        right
        refine ⟨⟨v, mem_vertices_of_mem_extremePoints hD hv⟩,
          ⟨w, mem_vertices_of_mem_extremePoints hD hw⟩, ?_, ?_⟩
        · exact (adj_of_affineDim_le_one hD hd hv.1 hw.1
            fun h => hwv (congrArg Subtype.val h).symm).1
        · rw [(Γ.isPolytope hD).convexHull_extremePoints] at hx
          rw [← convexHull_pair]
          refine convexHull_mono (fun z hz => ?_) hx
          have h1 := (adj_of_affineDim_le_one hD hd
            (a := ⟨v, mem_vertices_of_mem_extremePoints hD hv⟩)
            (b := ⟨w, mem_vertices_of_mem_extremePoints hD hw⟩) hv.1 hw.1
            fun h => hwv (congrArg Subtype.val h).symm).2
              ⟨z, mem_vertices_of_mem_extremePoints hD hz⟩ hz.1
          exact h1.imp (congrArg Subtype.val) (congrArg Subtype.val)
      · push Not at hD'
        rw [(Γ.isPolytope hD).convexHull_extremePoints,
          eq_singleton_iff_unique_mem.2 ⟨hv, hD'⟩, convexHull_singleton] at hx
        exact Or.inl ⟨⟨v, mem_vertices_of_mem_extremePoints hD hv⟩, hx⟩
  have hint {C : Set E} (hC : C ∈ Γ.cells) (hd : affineDim C = 2) :
      intrinsicInterior ℝ C = interior C :=
    intrinsicInterior_eq_interior ((affineSpan_eq_top_iff (Γ.nonempty hC)).2 (hd.trans hE.symm))
  -- a point of a two-dimensional cell lies in its interior or in the drawing
  have hsplit {C : Set E} (hC : C ∈ Γ.cells) (hd : affineDim C = 2) {x : E} (hx : x ∈ C) :
      x ∈ (isStraightDrawing_graph (Γ := Γ)).drawing.support univ ↔ x ∉ interior C := by
    rw [hsupp, ← hint hC hd]
    constructor
    · rintro ⟨D, hD, hdD, hxD⟩ hxC
      have h1 := affineDim_mono (subset_of_mem_intrinsicInterior hC hD hxC hxD)
      omega
    · intro hxC
      have hF := isFace_minimalFace (Γ.isPolytope hC) hx
      have hxF := mem_intrinsicInterior_minimalFace (Γ.isPolytope hC) hx
      refine ⟨_, Γ.mem_of_isFace hC hF ⟨x, intrinsicInterior_subset hxF⟩, ?_,
        intrinsicInterior_subset hxF⟩
      have h1 := affineDim_lt_of_isFace_ne (convex_of_mem hC) hF
        ⟨x, intrinsicInterior_subset hxF⟩ (fun h' => hxC (h' ▸ hxF))
      omega
  have hQint : intrinsicInterior ℝ (⋃₀ Γ.cells) = interior (⋃₀ Γ.cells) :=
    intrinsicInterior_eq_interior ((affineSpan_eq_top_iff (sUnion_cells_nonempty h.nonempty)).2
      (h.affineDim_eq.trans hE.symm))
  have hcov {x : E} (hx : x ∈ ⋃₀ Γ.cells) : ∃ C ∈ Γ.cells, affineDim C = 2 ∧ x ∈ C := by
    obtain ⟨D, hD, hxD⟩ := hx
    obtain ⟨C, hC, hDC, hd⟩ :=
      exists_superset_affineDim_eq h.finite h.isPolytope.convex h.affineDim_eq hD
    exact ⟨C, hC, hd, hDC hxD⟩
  have hcell {C : Set E} (hC : C ∈ Γ.cells) (hd : affineDim C = 2) :
      interior C ∈ (isStraightDrawing_graph (Γ := Γ)).drawing.regions univ := by
    refine (GraphDrawing.mem_regions_iff (toFinite _)).2 ⟨?_, ?_,
      (convex_of_mem hC).interior.isPreconnected, isOpen_interior, fun x hx => ?_⟩
    · rw [← hint hC hd]
      exact (Γ.nonempty hC).intrinsicInterior (convex_of_mem hC)
    · exact disjoint_left.2 fun x hx hx' => (hsplit hC hd (interior_subset hx)).1 hx' hx
    · have hxC := closure_minimal interior_subset (Γ.isPolytope hC).isCompact.isClosed hx.1
      exact (hsplit hC hd hxC).2 fun h' => hx.2 (by rwa [interior_interior])
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, hE]
    norm_num
  have houter : (⋃₀ Γ.cells)ᶜ ∈ (isStraightDrawing_graph (Γ := Γ)).drawing.regions univ := by
    have hclosed := h.isPolytope.isCompact.isClosed
    have h1 : TauCeti.filledHull (⋃₀ Γ.cells) = ⋃₀ Γ.cells := by
      refine Subset.antisymm ?_ TauCeti.subset_filledHull
      refine (TauCeti.filledHull_subset_closedConvexHull (sUnion_cells_nonempty h.nonempty)).trans
        ?_
      exact closedConvexHull_min subset_rfl h.isPolytope.convex hclosed
    have h2 := TauCeti.isConnected_compl_filledHull hrank h.isPolytope.isCompact.isBounded
    rw [h1] at h2
    refine (GraphDrawing.mem_regions_iff (toFinite _)).2 ⟨h2.nonempty, ?_, h2.isPreconnected,
      hclosed.isOpen_compl, fun x hx => ?_⟩
    · refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨D, hD, -, hxD⟩ := hsupp.1 hx'
      exact hx ⟨D, hD, hxD⟩
    · rw [frontier_compl] at hx
      obtain ⟨C, hC, hd, hxC⟩ := hcov (hclosed.frontier_subset hx)
      exact (hsplit hC hd hxC).2 fun h' =>
        hx.2 (interior_mono (subset_sUnion_of_mem hC) h')
  refine Subset.antisymm (fun R hR => ?_) ?_
  · obtain ⟨x, hx⟩ := nonempty_of_mem_components hR
    by_cases hxQ : x ∈ ⋃₀ Γ.cells
    · obtain ⟨C, hC, hd, hxC⟩ := hcov hxQ
      refine Or.inl ⟨C, hC, hd, eq_of_mem_components hR (hcell hC hd) ⟨x, hx, ?_⟩⟩
      by_contra h'
      exact subset_of_mem_components hR hx ((hsplit hC hd hxC).2 h')
    · exact Or.inr (eq_of_mem_components hR houter ⟨x, hx, hxQ⟩)
  · rintro R (⟨C, hC, hd, rfl⟩ | rfl)
    exacts [hcell hC hd, houter]

end IsDiagram

end TopComb.GeometricPolyhedralComplex

namespace TopComb

open GeometricPolyhedralComplex DiagramLattice

/-- **Schlegel diagrams and graphs**: for every facet `F` of a polytope `P` of dimension three there
is a 2-diagram in the plane whose graph is isomorphic to the graph of `P`, such that the vertices of
the underlying polygon correspond to the vertices of `F`. -/
theorem Polytopes.exists_isDiagram_graph_iso_of_isFacet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P F : Set E} (hP : IsPolytope P)
    (hd : affineDim P = 3) (hF : IsFacet P F) :
    ∃ Γ : GeometricPolyhedralComplex (EuclideanSpace ℝ (Fin 2)), Γ.IsDiagram 2 ∧
      ∃ σ : Γ.graph ≃g Polytopes.graph P, ∀ v : Γ.vertices,
        (v : EuclideanSpace ℝ (Fin 2)) ∈ (⋃₀ Γ.cells).extremePoints ℝ ↔ (σ v : E) ∈ F := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨Γ, hΓ, hdΓ, φ, hφ⟩ :=
    exists_isSchlegel_of_isFacet (E := EuclideanSpace ℝ (Fin 2)) hP hF (by omega)
  have h : Γ.IsDiagram 2 := by
    have := hΓ.isDiagram
    rwa [show affineDim (⋃₀ Γ.cells) = 2 by omega] at this
  obtain ⟨σ, hσ⟩ := h.exists_graph_iso_of_latticeIso hP φ
  refine ⟨Γ, h, σ, fun v => ?_⟩
  have h2 := hσ base v
  rw [hφ] at h2
  rw [h2, h.mem_extremePoints_iff (by omega), and_iff_right v.2]
  rfl

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- **Convex drawings with a given outer polygon.** Let `S` be the set of the vertices of a
chordless cycle that does not separate the finite planar 3-connected graph `G`. Then `G` has a
drawing with straight edges in the plane and there is a convex polygon `Q` with the vertices in `S`
as its vertices such that the bounded regions are the interiors of convex polygons with union `Q`,
and the complement of `Q` is the only other region. -/
theorem exists_convex_drawing_of_isNonseparatingInducedCycle (hG : IsPlanarGraph G)
    (h3 : G.IsVertexConnected 3) {S : Set V} (hS : IsNonseparatingInducedCycle G S) :
    ∃ (p : V → EuclideanSpace ℝ (Fin 2)) (h : IsStraightDrawing G p)
      (Q : Set (EuclideanSpace ℝ (Fin 2))),
      IsPolytope Q ∧ affineDim Q = 2 ∧ Q.extremePoints ℝ = p '' S ∧
      (∀ R ∈ h.drawing.regions univ, IsBounded R →
        IsPolytope (closure R) ∧ affineDim (closure R) = 2 ∧ R = interior (closure R)) ∧
      ⋃₀ {C | ∃ R ∈ h.drawing.regions univ, IsBounded R ∧ C = closure R} = Q ∧
      ∀ R ∈ h.drawing.regions univ, ¬ IsBounded R ↔ R = Qᶜ := by
  obtain ⟨P, hP, hd, -, ⟨τ⟩⟩ := exists_graph_iso_of_isPlanarGraph hG h3
  obtain ⟨F, hF, hFS⟩ := (mem_facetVertexSets_iff_isNonseparatingInducedCycle hP hd).2
    ((isNonseparatingInducedCycle_image_iff τ).2 hS)
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  obtain ⟨Γ, h, σ, hσ⟩ := exists_isDiagram_graph_iso_of_isFacet hP hd hF
  let e : G ≃g Γ.graph := τ.trans σ.symm
  have hp : IsStraightDrawing G ((Subtype.val : Γ.vertices → _) ∘ e) :=
    isStraightDrawing_graph.comp_hom e.toHom e.injective
  have hregions : hp.drawing.regions univ =
      {R | ∃ C ∈ Γ.cells, affineDim C = 2 ∧ R = interior C} ∪ {(⋃₀ Γ.cells)ᶜ} := by
    rw [← h.regions_eq hE, GraphDrawing.regions, GraphDrawing.regions]
    congr 2
    ext x
    rw [IsStraightDrawing.mem_support_drawing, IsStraightDrawing.mem_support_drawing]
    refine or_congr ⟨fun ⟨v, hv⟩ => ⟨e v, hv⟩, fun ⟨v, hv⟩ => ⟨e.symm v, ?_⟩⟩
      ⟨fun ⟨a, b, hab, hx⟩ => ⟨e a, e b, e.map_adj_iff.2 hab, hx⟩,
        fun ⟨a, b, hab, hx⟩ => ⟨e.symm a, e.symm b, e.symm.map_adj_iff.2 hab, ?_⟩⟩
    · rw [Function.comp_apply, e.apply_symm_apply]
      exact hv
    · rw [Function.comp_apply, Function.comp_apply, e.apply_symm_apply, e.apply_symm_apply]
      exact hx
  have hcl {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : C ∈ Γ.cells) (hdC : affineDim C = 2) :
      closure (interior C) = C := by
    have hne : (interior C).Nonempty := by
      rw [← intrinsicInterior_eq_interior
        ((affineSpan_eq_top_iff (Γ.nonempty hC)).2 (hdC.trans hE.symm))]
      exact (Γ.nonempty hC).intrinsicInterior (convex_of_mem hC)
    rw [(convex_of_mem hC).closure_interior_eq_closure_of_nonempty_interior hne]
    exact (Γ.isPolytope hC).isCompact.isClosed.closure_eq
  have hunb : ¬ IsBounded (⋃₀ Γ.cells)ᶜ := fun h' => by
    have := h'.union h.isPolytope.isCompact.isBounded
    rw [compl_union_self] at this
    exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 2)) this
  have hbdd {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : C ∈ Γ.cells) : IsBounded (interior C) :=
    (Γ.isPolytope hC).isCompact.isBounded.subset interior_subset
  refine ⟨_, hp, ⋃₀ Γ.cells, h.isPolytope, h.affineDim_eq, ?_, ?_, ?_, ?_⟩
  · -- the vertices of the outer polygon
    have h1 (v : V) : v ∈ S ↔ ((e v : Γ.vertices) : EuclideanSpace ℝ (Fin 2)) ∈
        (⋃₀ Γ.cells).extremePoints ℝ := by
      rw [hσ, show σ (e v) = τ v from σ.apply_symm_apply _, ← τ.injective.mem_set_image, hFS]
      rfl
    refine Subset.antisymm (fun x hx => ?_) ?_
    · have hxΓ := ((h.mem_extremePoints_iff (by omega)).1 hx).1
      refine ⟨e.symm ⟨x, hxΓ⟩, (h1 _).2 ?_, ?_⟩
      · rwa [e.apply_symm_apply]
      · rw [Function.comp_apply, e.apply_symm_apply]
    · rintro _ ⟨v, hv, rfl⟩
      exact (h1 v).1 hv
  · rw [hregions]
    rintro R (⟨C, hC, hdC, rfl⟩ | rfl) hR
    · rw [hcl hC hdC]
      exact ⟨Γ.isPolytope hC, hdC, rfl⟩
    · exact (hunb hR).elim
  · rw [hregions]
    refine Subset.antisymm (sUnion_subset ?_) fun x ⟨D, hD, hxD⟩ => ?_
    · rintro _ ⟨R, ⟨C, hC, hdC, rfl⟩ | rfl, hR, rfl⟩
      · rw [hcl hC hdC]
        exact subset_sUnion_of_mem hC
      · exact (hunb hR).elim
    · obtain ⟨C, hC, hDC, hdC⟩ :=
        exists_superset_affineDim_eq h.finite h.isPolytope.convex h.affineDim_eq hD
      exact ⟨C, ⟨_, Or.inl ⟨C, hC, hdC, rfl⟩, hbdd hC, (hcl hC hdC).symm⟩, hDC hxD⟩
  · rw [hregions]
    rintro R (⟨C, hC, -, rfl⟩ | rfl)
    · exact iff_of_false (not_not.2 (hbdd hC)) fun h' => hunb (h' ▸ hbdd hC)
    · exact iff_of_true hunb rfl

/-- **Convex drawings of 3-connected planar graphs** (G. M. Ziegler, *Lectures on Polytopes*,
Corollary 4.9): every finite planar 3-connected graph has a drawing with straight edges in the plane
such that all bounded regions are the interiors of convex polygons, and the union of these polygons
is a convex polygon. -/
theorem exists_convex_drawing (hG : IsPlanarGraph G) (h3 : G.IsVertexConnected 3) :
    ∃ (p : V → EuclideanSpace ℝ (Fin 2)) (h : IsStraightDrawing G p)
      (Q : Set (EuclideanSpace ℝ (Fin 2))), IsPolytope Q ∧ affineDim Q = 2 ∧
      (∀ R ∈ h.drawing.regions univ, IsBounded R →
        IsPolytope (closure R) ∧ affineDim (closure R) = 2 ∧ R = interior (closure R)) ∧
      ⋃₀ {C | ∃ R ∈ h.drawing.regions univ, IsBounded R ∧ C = closure R} = Q ∧
      ∀ R ∈ h.drawing.regions univ, ¬ IsBounded R ↔ R = Qᶜ := by
  obtain ⟨P, hP, hd, -, ⟨τ⟩⟩ := exists_graph_iso_of_isPlanarGraph hG h3
  obtain ⟨F, hF, -⟩ := exists_isFacet_notMem_of_affineDim_pos hP (by omega) 0
  obtain ⟨p, h, Q, h1, h2, -, h4⟩ := exists_convex_drawing_of_isNonseparatingInducedCycle hG h3
    ((isNonseparatingInducedCycle_image_iff τ.symm).2
      (isNonseparatingInducedCycle_of_isFacet hP hd hF))
  exact ⟨p, h, Q, h1, h2, h4⟩

end TopComb
