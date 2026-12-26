module

public import TopComb.ModelSpaces.FullPerimeter
public import TopComb.ModelSpaces.Homogeneity
public import TopComb.ModelSpaces.NormedSpaces
public import TopComb.ModelSpaces.ProductRigidity
public import TopComb.ModelSpaces.Products
public import TopComb.ModelSpaces.RemovedDiscs
public import TopComb.ModelSpaces.ScaledForms
public import TopComb.ModelSpaces.Subspaces
public import TopComb.ModelSpaces.Triangles

/-!
# Model spaces and first examples of curvature bounds: overview

The curvature bounds are those of `TopComb.LengthSpaces`: `IsCATSpace κ`, `IsCBBSpace κ` in the
large, for triangles of perimeter less than `2π / √κ`, and `CurvatureLE κ`, `CurvatureGE κ` locally.

## Model spaces

The spaces of constant curvature `κ` are Euclidean spaces `E`, spheres `AngSphere E` with the
angular metric and hyperbolic spaces `HyperbolicSpace E`, with the metric scaled by `1 / √|κ|`. For
all `κ` together they are the cones `KCone κ (AngSphere E)`.

* Curvature at most and at least `κ`, Alexandrov spaces, diameter: `ScaledForms.lean`, for example
  `isAlexandrov_kCone_angSphere`.
* **Existence of comparison triangles** in dimension at least two: `hasModelTriangles_kCone`,
  `hasModelTriangles_innerProductSpace`, `hasModelTriangles_angSphere`,
  `hasModelTriangles_hyperbolicSpace`.
* **Uniqueness**: in finite dimension an isometry between two subsets of a model space extends to
  the space (`isFullyHomogeneous_kCone`); triangles with the same sides are congruent
  (`exists_isometryEquiv_triangle`).
* Triangles of perimeter `2π / √κ`: `IsCATSpace.dist_le_of_perimeter_le`,
  `IsCBBSpace.le_dist_of_perimeter_le`.

## Examples

* **Euclidean products**: curvature at most `κ ≥ 0` (`curvatureLE_prod`, `isCATSpace_prod`) and at
  least `κ ≤ 0` (`curvatureGE_prod`, `isCBBSpace_prod`, `isAlexandrov_prod`). There are no
  negative upper and no positive lower bounds for a product (`subsingleton_of_curvatureLE_prod`,
  `subsingleton_of_curvatureGE_prod`).
* **Convex subsets** (`curvatureLE_of_isMetricallyConvex`, …) and **open subsets** with the induced
  length metric (`curvatureLE_of_isOpen`, `curvatureGE_of_isOpen`); curvature bounds that depend on
  the point (`curvatureBoundedAbove_iff`, `curvatureBoundedBelow_iff`).
* The plane without a sequence of discs, a subset that is not open and has no upper curvature bound:
  `not_curvatureLE_removedDiscs`.
* **Normed spaces** with a curvature bound are Euclidean
  (`curvatureLE_iff_nonempty_innerProductSpace`, `curvatureGE_iff_nonempty_innerProductSpace`).

The example at the end is the product of two spheres of radius `1`. The main source is D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Chapter 4 and Section 9.1.
-/

public section

open Real TauCeti TopComb.LengthSpaces TopComb.Discontinuity TopComb.AlexandrovSpaces

namespace TopComb.ModelSpaces

/-- **Example**: the product of two spheres of radius `1` and dimension two has curvature at most
`1` and at least `0`, and it does not have curvature at least `κ` for any `κ > 0`. -/
theorem curvature_prod_spheres :
    let S := AngSphere (EuclideanSpace ℝ (Fin 3))
    CurvatureLE 1 (WithLp 2 (S × S)) ∧ CurvatureGE 0 (WithLp 2 (S × S)) ∧
      ∀ κ > 0, ¬CurvatureGE κ (WithLp 2 (S × S)) := by
  intro S
  have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have : CurvatureGE 0 S := CurvatureGE.anti_curvature (κ := 1) zero_le_one
  have : IsGeodesicSpace S := isGeodesicSpace_angSphere h
  have : PreconnectedSpace S := preconnectedSpace_of_isLengthSpace S
  refine ⟨curvatureLE_prod S S zero_le_one, curvatureGE_prod S S le_rfl, fun κ hκ _ => ?_⟩
  obtain ⟨x, y, hxy⟩ := exists_dist_angSphere_eq h (θ := 1) ⟨zero_le_one, by linarith [two_le_pi]⟩
  have : Nontrivial S := ⟨x, y, dist_pos.1 (hxy ▸ one_pos)⟩
  exact (subsingleton_of_curvatureGE_prod (X := S) (Y := S) hκ).elim (not_subsingleton S)
    (not_subsingleton S)

end TopComb.ModelSpaces
