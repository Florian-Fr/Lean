module

public import TopComb.VoronoiDiagrams.HigherOrder
public import TopComb.VoronoiDiagrams.PowerDiagramSections

/-!
# Chapter 5: Farthest-point diagrams, power diagrams, diagrams of higher order

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.7, pp. 120–122.

The space `ℝ^(d+1)` is written as the product `ℝ^d × ℝ`; the last coordinate is the vertical one.
The hyperplane `e(p)` with the equation `t = 2 ⟪p, x⟫ - ‖p‖ ^ 2` is `liftedHyperplane p 0`. For a
family `R` of regions `diagramFaces R` is the set of the nonempty intersections `⋂ i ∈ σ, R i` with
a nonempty set `σ` of indices.
-/

public section

open Set Convex TopComb TopComb.Polytopes TopComb.PowerDiagrams TopComb.AffineArrangement
  TopComb.VoronoiDiagrams

namespace LecturesOnDiscreteGeometry

variable {ι : Type*} {d : ℕ}

/-- **The farthest-point Voronoi diagram** (p. 120). The region of `p_i` consists of the points for
which `p_i` is a farthest point. Let `Q` be the polyhedron of the points on or below all hyperplanes
`e(p_i)`. The projection to `ℝ^d` is an isomorphism from the poset of the nonempty proper faces of
`Q` onto the poset of the faces of the diagram. For `d ≥ 1` every nonempty region is unbounded, and
the region of `p_i` is nonempty if and only if `p_i` is a vertex of the convex hull. -/
theorem page_120_farthest_point [Finite ι] (p : ι → EuclideanSpace ℝ (Fin d)) :
    (∀ i, farthestRegion p i = {x | ∀ j, dist x (p j) ≤ dist x (p i)}) ∧
    (∃ Φ : {F : Set (EuclideanSpace ℝ (Fin d) × ℝ) // IsFace
        {z | ∀ i, z ∈ liftedHyperplane (p i) 0 ∨ IsBelow z (liftedHyperplane (p i) 0)} F ∧
          F.Nonempty ∧ F ≠ {z | ∀ i, z ∈ liftedHyperplane (p i) 0 ∨
            IsBelow z (liftedHyperplane (p i) 0)}} ≃o diagramFaces (farthestRegion p),
      ∀ F, (Φ F : Set (EuclideanSpace ℝ (Fin d))) = Prod.fst '' F.1) ∧
    (1 ≤ d → ∀ i, (farthestRegion p i).Nonempty →
      ¬ Bornology.IsBounded (farthestRegion p i)) ∧
    ∀ i, (farthestRegion p i).Nonempty ↔ p i ∈ (convexHull ℝ (range p)).extremePoints ℝ := by
  refine ⟨fun _ => rfl, ⟨farthestFaceOrderIso p, fun F => coe_farthestFaceOrderIso p F⟩,
    fun hd i h => ?_, fun i => farthestRegion_nonempty_iff⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact not_isBounded_farthestRegion h

/-- **Power diagrams** (p. 121). For weights `w_i` the cell of `p_i` consists of the points `x` with
`dist x p_i ^ 2 - w_i ≤ dist x p_j ^ 2 - w_j` for all `j`.

(1) Let `Q` be the intersection of the closed upper half-spaces of finitely many nonvertical
hyperplanes `h_i` of `ℝ^(d+1)`. There are points and weights such that the projection to `ℝ^d` is an
isomorphism from the poset of the nonempty proper faces of `Q` onto the poset of the faces of the
power diagram; the cell of `i` is the projection of the part of `h_i` in `Q`.

(2) Let `φ` be an isometric affine map from `ℝ^m` to `ℝ^d`; the images of these maps are the affine
subspaces of dimension `m`, for instance the hyperplanes. The cells of a power diagram in `ℝ^d` meet
the subspace in the cells of a power diagram. -/
theorem page_121_power_diagrams :
    (∀ {ι : Type*} (p : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ) (i : ι),
      powerCell p w i = {x | ∀ j, dist x (p i) ^ 2 - w i ≤ dist x (p j) ^ 2 - w j}) ∧
    (∀ {ι : Type*} [Finite ι] (h : ι → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d) × ℝ)),
      (∀ i, IsNonvertical (h i)) → ∃ (p : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ),
        (∀ i, powerCell p w i = {x | ∃ t, (x, t) ∈ h i ∧
          ∀ j, (x, t) ∈ h j ∨ IsAbove (x, t) (h j)}) ∧
        ∃ Φ : {F : Set (EuclideanSpace ℝ (Fin d) × ℝ) //
            IsFace {z | ∀ i, z ∈ h i ∨ IsAbove z (h i)} F ∧ F.Nonempty ∧
              F ≠ {z | ∀ i, z ∈ h i ∨ IsAbove z (h i)}} ≃o diagramFaces (powerCell p w),
          ∀ F, (Φ F : Set (EuclideanSpace ℝ (Fin d))) = Prod.fst '' F.1) ∧
    ∀ {ι : Type*} {m : ℕ} (φ : EuclideanSpace ℝ (Fin m) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
      (p : ι → EuclideanSpace ℝ (Fin d)) (w : ι → ℝ),
      ∃ (q : ι → EuclideanSpace ℝ (Fin m)) (v : ι → ℝ),
        ∀ i, φ ⁻¹' powerCell p w i = powerCell q v i := by
  refine ⟨fun p w i => ext fun x => mem_powerCell, fun h hh => ?_, fun φ p w => ?_⟩
  · obtain ⟨p, w, -, -, h1, h2⟩ := exists_powerCell_projection hh
    exact ⟨p, w, h1, h2⟩
  · obtain ⟨q, v, h, -⟩ := exists_powerCell_section φ p w
    exact ⟨q, v, h⟩

/-- **Voronoi diagrams of higher order** (p. 122). For a set `T` of `k` of the `n` points let
`reg(T)` be the set of the points `x` for which the points of `T` are `k` nearest points. For
`k = 1` this is the Voronoi diagram, and for `k = n - 1` the farthest-point diagram. In the
arrangement of the hyperplanes `e(p_i)` the level of a point is the number of the hyperplanes below
it.

(1) For `1 ≤ k ≤ n` the surface of level `n - k` is the union of the sets of the points on the
hyperplanes `e(p_i)`, `i ∈ T`, that lie on or below the hyperplanes of the other points of `T` and
on or above the hyperplanes of the points outside of `T`, for all sets `T` of `k` points. Such a set
is a closed facet of level `n - k` if one of its points satisfies all these conditions strictly.

(2) The region of `T` is the union of the projections of these sets.

(3) For different points the interior of the region of `T` is the projection of one cell of level
`n - k`: the cell below the hyperplanes of `T` and above all others. -/
theorem page_122_higher_order [Fintype ι] [DecidableEq ι] (p : ι → EuclideanSpace ℝ (Fin d)) :
    (∀ T, nearestSetRegion p T = {x | ∀ i ∈ T, ∀ j ∉ T, dist x (p i) ≤ dist x (p j)}) ∧
    (∀ i, nearestSetRegion p {i} = voronoiRegion p i) ∧
    (∀ i, nearestSetRegion p (Finset.univ.erase i) = farthestRegion p i) ∧
    (∀ i, {z | siteForm (p i) z = 0} = liftedHyperplane (p i) 0) ∧
    (∀ k, 1 ≤ k → k ≤ Fintype.card ι →
      levelSurface (fun i => siteForm (p i)) (0, 1) (Fintype.card ι - k) =
        ⋃ T ∈ {T : Finset ι | T.card = k}, ⋃ i ∈ T,
          closedFace (fun i => siteForm (p i)) (facetSign T i)) ∧
    (∀ T : Finset ι, ∀ i ∈ T, faceLevel (fun i => siteForm (p i)) (0, 1) (facetSign T i) =
      Fintype.card ι - T.card) ∧
    (∀ T : Finset ι, T.Nonempty → nearestSetRegion p T =
      ⋃ i ∈ T, Prod.fst '' closedFace (fun i => siteForm (p i)) (facetSign T i)) ∧
    (∀ T : Finset ι, faceLevel (fun i => siteForm (p i)) (0, 1) (cellSign T) =
      Fintype.card ι - T.card) ∧
    (Function.Injective p → ∀ T, interior (nearestSetRegion p T) =
      Prod.fst '' faceSet (fun i => siteForm (p i)) (cellSign T)) :=
  ⟨fun _ => rfl, nearestSetRegion_singleton p, nearestSetRegion_compl_singleton p,
    fun i => hyperplane_siteForm (p i), fun _ => levelSurface_eq_iUnion p,
    fun _ _ => faceLevel_facetSign p, fun _ => nearestSetRegion_eq_iUnion p,
    faceLevel_cellSign p, interior_nearestSetRegion_eq⟩

end LecturesOnDiscreteGeometry
