module

public import TopComb.VoronoiDiagrams.ParaboloidLifting

/-!
# Chapter 5: Voronoi diagrams as projections of polyhedra

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.7, pp. 115–119.

The space `ℝ^(d+1)` is written as the product `ℝ^d × ℝ`; the last coordinate is the vertical one.
The unit paraboloid consists of the points `(x, ‖x‖ ^ 2)`. The hyperplane `e(p)` is
`liftedHyperplane p 0`, and `diagramFaces R` is the set of the nonempty intersections
`⋂ i ∈ σ, R i` with a nonempty set `σ` of indices.
-/

public section

open Set Convex TopComb TopComb.Polytopes TopComb.VoronoiDiagrams
open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

variable {ι : Type*} [Finite ι] {d : ℕ}

/-- **Observation 5.7.1** (p. 116). The region of `p_i` in the Voronoi diagram of `n` points is the
intersection of the `n - 1` half-spaces of the points that are at most as far from `p_i` as from
`p_j`, for `j ≠ i`. It is a convex polyhedron with at most `n - 1` facets. -/
theorem observation_5_7_1 (p : ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    voronoiRegion p i = ⋂ j ∈ {j | j ≠ i}, {x | dist x (p i) ≤ dist x (p j)} ∧
      TauCeti.IsConvexPolyhedron (voronoiRegion p i) ∧
      {H | IsFacet (voronoiRegion p i) H}.ncard ≤ Nat.card ι - 1 :=
  ⟨voronoiRegion_eq_iInter p i, isConvexPolyhedron_voronoiRegion i,
    ncard_facets_voronoiRegion_le i⟩

/-- **The faces of a Voronoi diagram** (p. 115). The nonempty faces of the region of `p_i` are the
nonempty sets of the form `⋂ j ∈ σ, reg(p_j)` with `i ∈ σ`. So `diagramFaces (voronoiRegion p)` is
the set of the nonempty faces of all regions, and it is finite. -/
theorem page_116_faces (p : ι → EuclideanSpace ℝ (Fin d)) :
    (∀ i C, C.Nonempty → (IsFace (voronoiRegion p i) C ↔
      ∃ σ : Set ι, i ∈ σ ∧ C = ⋂ j ∈ σ, voronoiRegion p j)) ∧
    (∀ C, C ∈ diagramFaces (voronoiRegion p) ↔
      C.Nonempty ∧ ∃ i, IsFace (voronoiRegion p i) C) ∧
    (diagramFaces (voronoiRegion p)).Finite := by
  refine ⟨fun i C hC => isFace_voronoiRegion_iff hC, fun C => ?_, finite_diagramFaces _⟩
  rw [voronoiRegion_eq_envelopeRegion]
  exact mem_diagramFaces_envelopeRegion_iff

omit [Finite ι] in
/-- **Proposition 5.7.2** (p. 118). For `p` in `ℝ^d` let `e(p)` be the hyperplane with the equation
`t = 2 ⟪p, x⟫ - ‖p‖ ^ 2`. The point `(x, ‖x‖ ^ 2)` of the paraboloid lies on or above `e(p)`, and
its vertical distance from `e(p)` is `dist x p ^ 2`. So `e(p)` touches the paraboloid at the point
above `p` only. -/
theorem proposition_5_7_2 (p : EuclideanSpace ℝ (Fin d)) :
    (∀ z : EuclideanSpace ℝ (Fin d) × ℝ,
      z ∈ liftedHyperplane p 0 ↔ z.2 = 2 * ⟪p, z.1⟫ - ‖p‖ ^ 2) ∧
    (∀ x, (x, ‖x‖ ^ 2) ∈ liftedHyperplane p 0 ∨ IsAbove (x, ‖x‖ ^ 2) (liftedHyperplane p 0)) ∧
    (∀ x t, (x, t) ∈ liftedHyperplane p 0 → ‖x‖ ^ 2 - t = dist x p ^ 2) ∧
    ∀ x, (x, ‖x‖ ^ 2) ∈ liftedHyperplane p 0 ↔ x = p := by
  have h : ∀ x, ‖x‖ ^ 2 - liftedForm p 0 x = dist x p ^ 2 := fun x => by
    rw [sq_norm_sub_liftedForm, sub_zero]
  refine ⟨fun z => ?_, fun x => ?_, fun x t ht => ?_, fun x => ?_⟩
  · rw [mem_liftedHyperplane, liftedForm_apply, add_zero]
  · rw [mem_liftedHyperplane, isAbove_liftedHyperplane, eq_comm, ← le_iff_eq_or_lt, ← sub_nonneg, h]
    positivity
  · rw [mem_liftedHyperplane] at ht
    rw [show t = _ from ht, h]
  · rw [mem_liftedHyperplane, ← sub_eq_zero, h, sq_eq_zero_iff, dist_eq_zero]

/-- **Corollary 5.7.3** (p. 119). Let `Q` be the polyhedron of the points that lie on or above all
hyperplanes `e(p_i)`, for different points `p_i`. The projections of the facets of `Q` to `ℝ^d` are
the regions of the Voronoi diagram. Moreover the projection is an isomorphism from the poset of the
nonempty proper faces of `Q` onto the poset of the faces of the Voronoi diagram, and it keeps the
dimensions. -/
theorem corollary_5_7_3 {p : ι → EuclideanSpace ℝ (Fin d)} (hp : Function.Injective p) :
    TauCeti.IsConvexPolyhedron
      {z | ∀ i, z ∈ liftedHyperplane (p i) 0 ∨ IsAbove z (liftedHyperplane (p i) 0)} ∧
    (fun F => Prod.fst '' F) '' {F | IsFacet
      {z | ∀ i, z ∈ liftedHyperplane (p i) 0 ∨ IsAbove z (liftedHyperplane (p i) 0)} F} =
        range (voronoiRegion p) ∧
    ∃ Φ : {F : Set (EuclideanSpace ℝ (Fin d) × ℝ) // IsFace
        {z | ∀ i, z ∈ liftedHyperplane (p i) 0 ∨ IsAbove z (liftedHyperplane (p i) 0)} F ∧
          F.Nonempty ∧ F ≠ {z | ∀ i, z ∈ liftedHyperplane (p i) 0 ∨
            IsAbove z (liftedHyperplane (p i) 0)}} ≃o diagramFaces (voronoiRegion p),
      ∀ F, (Φ F : Set (EuclideanSpace ℝ (Fin d))) = Prod.fst '' F.1 ∧
        affineDim (Φ F : Set (EuclideanSpace ℝ (Fin d))) = affineDim F.1 :=
  ⟨isConvexPolyhedron_liftedPolyhedron p 0, image_fst_facets_voronoi hp, voronoiFaceOrderIso p,
    fun F => ⟨coe_voronoiFaceOrderIso p F, (congrArg affineDim (coe_voronoiFaceOrderIso p F)).trans
      (affineDim_image_fst_liftedPolyhedron F.2.1 F.2.2.1 F.2.2.2)⟩⟩

end LecturesOnDiscreteGeometry
