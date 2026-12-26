module

public import TopComb.AlexandrovSpaces.AntipodalQuotient
public import TopComb.AlexandrovSpaces.Nonbranching

/-!
# Alexandrov spaces of curvature bounded below

Sections 10.1 and 10.2 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001):
complete geodesic spaces in which all triangles satisfy the comparison with the plane of constant
curvature `κ`, and their quotients by groups of isometries.

## Definitions

* `IsAlexandrov κ X`: Alexandrov spaces of curvature at least `κ`. The comparison is that of
  `TopComb.LengthSpaces.IsCBBSpace`; the space is complete and geodesic, and has diameter at most
  `π / √κ` if `κ > 0`. The local notion is `TopComb.LengthSpaces.CurvatureGE`.
* `QuadrupleOn κ U`: the quadruple condition for the points of a set `U`.
* `IsSubmetry`, `IsWeakSubmetry`: maps that send balls onto balls of the same radius.

## Main results

* `isAlexandrov_tfae`: the conditions for distances, for angles, for the monotonicity of comparison
  angles, and for quadruples of points are equivalent, each for all triangles.
* `curvatureGE_iff_quadrupleOn`: a locally compact length space has curvature at least `κ` if and
  only if the quadruple condition holds near every point.
* `IsAlexandrov.perimeter_le`: triangles have perimeter at most `2π / √κ`.
* `IsAlexandrov.anti_curvature`: a lower curvature bound implies the smaller ones.
* `CurvatureGE.upperAngle_add_add_le`: three angles at a point have sum at most `2π`.
* `eqOn_of_eqOn_Icc`, `exists_isLocalGeodesicOn_union`: geodesics do not branch.
* `eqOn_of_upperAngle_eq_zero_of_curvatureGE`: geodesics with angle zero coincide.
* `eqOn_of_two_common_points`: shortest paths with two common points.
* `IsSubmetry.isAlexandrov`, `curvatureGE_quotient`, `isAlexandrov_quotient`: images under
  submetries and quotients by groups of isometries.
* `isAlexandrov_quotient_angSphere`: quotients of unit spheres have curvature at least `1`.
* `dist_coneMap_sq`, `not_isLocallyEuclideanAt_antipodalQuotient`: the quotient of `ℝⁿ` by `x ↦ -x`
  is the cone over the projective space, and is not a manifold if `n ≥ 3`.

The examples show the role of the bound for the diameter: the line satisfies the comparison for all
`κ`, because its triangles of perimeter less than `2π / √κ` are degenerate, but it is an Alexandrov
space of curvature at least `κ` only for `κ ≤ 0`.
-/

public section

open Real TauCeti TopComb.LengthSpaces

namespace TopComb.AlexandrovSpaces

/-- The line is an Alexandrov space of curvature at least `κ` for every `κ ≤ 0`. -/
example {κ : ℝ} (hκ : κ ≤ 0) : IsAlexandrov κ ℝ :=
  have : IsAlexandrov 0 ℝ := isAlexandrov_zero_iff.2
    ⟨inferInstance, isCBBSpace_zero_iff.1 inferInstance⟩
  this.anti_curvature hκ

/-- The line is not an Alexandrov space of curvature at least `κ` for `κ > 0`. -/
example {κ : ℝ} (hκ : 0 < κ) : ¬ IsAlexandrov κ ℝ := fun h => by
  have := h.dist_le hκ (π / √κ + 1) 0
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
  linarith

/-- The quotient of `ℝ³` by `x ↦ -x` is not locally Euclidean at the class of the origin. -/
example (m : ℕ) : ¬ IsLocallyEuclideanAt
    (⟦0⟧ : MulAction.orbitRel.Quotient ℤˣ (EuclideanSpace ℝ (Fin 3))) m :=
  not_isLocallyEuclideanAt_antipodalQuotient (by simp) m

end TopComb.AlexandrovSpaces
