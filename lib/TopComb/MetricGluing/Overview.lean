module

public import TopComb.MetricGluing.Bouquet
public import TopComb.MetricGluing.ChainsWithoutCurves
public import TopComb.MetricGluing.Collapse
public import TopComb.MetricGluing.ConeAndParaboloid
public import TopComb.MetricGluing.ConeNotFlat
public import TopComb.MetricGluing.GluedLengthStructure
public import TopComb.MetricGluing.RotationCones
public import TopComb.MetricGluing.TwoSpaces

/-!
# Gluing of metric spaces: overview

This module imports the theory of quotients of metric spaces and of length spaces by gluing. The
source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Sections 3.1
and 3.3. Distances have values in `[0, ∞]`.

## Chains and metric quotients

* `chainEDist b`: the largest semi-metric below a function `b`, given by chains.
* `gluingEDist r`: the largest semi-metric below the distance of `X` that vanishes on related
  points, for any relation `r`. `gluingEDist_eq_iInf` is the formula by sequences of pairs.
* `MetricQuotient r`: the metric space that results from gluing the related points. It has the
  universal property `MetricQuotient.existsUnique_lift`, and it is a length space if `X` is one.
* `MetricQuotient.homeomorphQuot`: comparison with the topological quotient.
* `familyEDist f`: the largest semi-metric below a family of semi-metrics on pieces.
* `subsingleton_metricQuotient_of_dense`, `gluingEDist_eq_zero_of_contraction`: quotients that
  identify many more points.

## Gluing several spaces

* `DisjointUnion X`: the disjoint union, with distance `∞` between different pieces.
* `gluingEDist_commonRel_same`, `gluingEDist_commonRel_of_ne`: gluing a family of spaces along
  isometric copies of one space; the pieces are embedded isometrically.
* `Amalgam Φ Ψ`: two spaces glued along a common subspace; `Amalgam.isometryEquivGlueSpace` compares
  it with Mathlib's `Metric.GlueSpace`.
* `Bouquet ℓ`: segments of lengths `ℓ i` with a common end.
* `glue`: gluing length structures on the sets of an open covering;
  `pathEDist_glue_eq_familyEDist` says that its distance is the family distance.

## Local properties

* `lipschitzWith_of_eventually`: on a length space a pointwise Lipschitz condition is a global one.
* `isometry_of_eventually_edist_eq`, `exists_locally_edist_eq_of_not_isLengthSpace`: an intrinsic
  metric is determined locally, and no other complete metric is.
* `iSup_stepEDist_eq_intrinsicEDist`: the intrinsic distance by chains with small steps.

## Groups of isometries

* `gluingEDist_smulRel`: the quotient distance is the distance of the orbits.
* `instIsLengthSpaceOrbitRelQuotient`: the orbit space of a length space is a length space.
* `smulIsometryEquivOfDomain`: the quotient by gluing a domain.
* `intervalIsometryEquiv`, `stripIsometryEquiv`, `cubeIsometryEquiv`: the circle, the strip with
  shifted edges, the flat torus.
* `rotationIsometryEquiv`, `halfPlaneIsometryEquiv`, `rotationConeIsometryEquiv`,
  `cylinderIsometryEquiv`: a ray, a half-plane, cones, and the cylinder.
* `IsHomogeneous`, `IsLocallyIsometricTo`, `IsFlat`: homogeneous and flat spaces, with examples
  and with surfaces that do not have these properties.

## Example

Glue the edges of the strip `ℝ × [0, 1]` by identifying `(x, 1)` with `(x + 100, 0)`. The points
`(0, 1/2)` and `(1000, 1/2)` of the strip have distance `1000`. After gluing their distance is `10`:
cross the strip ten times.
-/

public section

open Set TauCeti
open scoped ENNReal

namespace TopComb.MetricGluing

/-- The point `(x, 1/2)` of the strip. -/
noncomputable def stripMiddle (x : ℝ) : strip := ⟨!₂[x, 1 / 2], by constructor <;> norm_num⟩

/-- In the strip with `(x, 1)` glued to `(x + 100, 0)` the points `(0, 1/2)` and `(1000, 1/2)` have
distance `10`. -/
theorem gluingEDist_stripMiddle :
    gluingEDist (stripRel 100) (stripMiddle 0) (stripMiddle 1000) = 10 := by
  have h0 (x : ℝ) : (stripMiddle x).1 0 = x := rfl
  have h1 (x : ℝ) : (stripMiddle x).1 1 = 1 / 2 := rfl
  have h10 : (10 : ℝ≥0∞) = ENNReal.ofReal 10 := by simp
  rw [gluingEDist_strip, h10]
  simp only [h0, h1]
  refine le_antisymm (iInf_le_of_le (-10) (ENNReal.ofReal_le_ofReal ?_)) (le_iInf fun n =>
    ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_))
  · refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    push_cast
    norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, n = k - 10 := ⟨n + 10, by ring⟩
    have h2 : (0 : ℤ) ≤ 10001 * k ^ 2 - 20 * k := by
      rcases le_or_gt k 0 with hk | hk
      · nlinarith [sq_nonneg k]
      · nlinarith
    have h3 : (0 : ℝ) ≤ 10001 * (k : ℝ) ^ 2 - 20 * k := by exact_mod_cast h2
    push_cast
    nlinarith

/-- The two points are joined in the glued strip by a shortest path, of length `10`. -/
theorem exists_isCurveJoining_stripMiddle : ∃ γ : ℝ → MetricQuotient (stripRel 100),
    IsCurveJoining γ (.mk _ (stripMiddle 0)) (.mk _ (stripMiddle 1000)) ∧
      eVariationOn γ (Icc 0 1) = 10 := by
  -- In the plane take the vertical segment from `(0, 1/2)` to `(0, 21/2)`.
  let q : EuclideanSpace ℝ (Fin 2) := !₂[0, 21 / 2]
  have hq : MetricQuotient.mk (vaddRel (AddSubgroup.zmultiples (stripVector 100))) q =
      .mk _ (stripMiddle 1000).1 := by
    refine MetricQuotient.mk_eq_of_rel ⟨⟨(-10 : ℤ) • stripVector 100, -10, rfl⟩, ?_⟩
    change (-10 : ℤ) • stripVector 100 + (stripMiddle 1000).1 = q
    ext i
    fin_cases i <;> simp [stripVector, stripMiddle, q] <;> norm_num
  have hdist : edist (stripMiddle 0).1 q = 10 := by
    rw [edist_dist, EuclideanSpace.dist_eq, Fin.sum_univ_two,
      show dist ((stripMiddle 0).1 0) (q 0) = 0 from dist_self _,
      show dist ((stripMiddle 0).1 1) (q 1) = 10 by
        change dist ((1 : ℝ) / 2) (21 / 2) = 10
        rw [Real.dist_eq]
        norm_num [abs_of_neg],
      show (0 : ℝ) ^ 2 + 10 ^ 2 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp
  obtain ⟨γ, hγ, hlen⟩ := LengthStructures.IsStrictlyIntrinsic.exists_eVariationOn_eq
    (stripMiddle 0).1 q (edist_ne_top _ _)
  have h1 := LengthStructures.isCurveJoining_comp (MetricQuotient.continuous_mk
    (vaddRel (AddSubgroup.zmultiples (stripVector 100)))) hγ
  rw [hq] at h1
  have h2 := LengthStructures.isCurveJoining_comp (stripIsometryEquiv 100).symm.continuous h1
  rw [← stripIsometryEquiv_mk, ← stripIsometryEquiv_mk, IsometryEquiv.symm_apply_apply,
    IsometryEquiv.symm_apply_apply] at h2
  refine ⟨_, h2, le_antisymm ?_ ?_⟩
  · refine (eVariationOn_comp_le_of_lipschitzWith_one
      (stripIsometryEquiv 100).symm.isometry.lipschitzWith _ _).trans ?_
    refine (eVariationOn_comp_le_of_lipschitzWith_one (MetricQuotient.lipschitzWith_mk _) γ _).trans
      ?_
    rw [hlen, hdist]
  · refine le_trans ?_ h2.edist_le
    rw [MetricQuotient.edist_mk, gluingEDist_stripMiddle]

end TopComb.MetricGluing
