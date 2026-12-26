module

public import TopComb.AlexandrovVolume.ConeVolume
public import TopComb.AlexandrovVolume.Doubling
public import TopComb.AlexandrovVolume.SpaceFormVolume

/-!
# Dimension and volume of Alexandrov spaces

Sections 10.6.1 and 10.6.2 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001):
the Hausdorff dimension of Alexandrov spaces and the inequality of Bishop and Gromov for the volume
of balls. The `n`-dimensional volume is the Hausdorff measure `μHE[n]`, normalized such that the
unit cube of `ℝⁿ` has volume `1`. Its values may be `0` or `∞`, and no result assumes that a space
is locally compact or of finite dimension.

## Definitions

* `IsHomothetyToward p l f`: the map `f` sends every point `x` to a point of a shortest path from
  `p` to `x` with distance `l * dist p x` from `p`.
* `radialVolume κ n r`: the integral of `sn_κ(t) ^ (n - 1)` over the radii `t ≤ r`.
* `modelVolume κ n r`: the volume of balls in the `n`-dimensional space of constant curvature `κ`.

## Main results

* `IsHomothetyToward.mul_dist_le`: a homothety with the factor `l` towards `p` satisfies
  `dist (f x) (f y) ≥ (sn_κ(l R) / sn_κ(R)) * dist x y` on the ball of radius `R` for `κ ≤ 0`;
  `IsCBBOn.mul_dist_le` is the local form.
* `IsAlexandrov.dimH_eq`: all nonempty open sets of an Alexandrov space have the same Hausdorff
  dimension; `dimH_eq_of_curvatureGE` is the form for a local curvature bound.
* `IsAlexandrov.antitoneOn_measure_ball_div_model`: the **inequality of Bishop and Gromov**;
  `IsAlexandrov.measure_closedBall_mul_modelVolume_le` is the form without quotients, for a closed
  ball and a smaller open ball, and `IsAlexandrov.measure_closedBall_mul_le` the form with the
  integrals.
* `IsAlexandrov.measure_sphere`: spheres are null sets if balls have finite volume.
* `KCone.measure_ball_apex`, `modelVolume_eq`: the volume of balls in cones and in spaces of
  constant curvature; `measure_ball_sphere`, `measure_ball_hyperbolicSpace`: spheres and hyperbolic
  spaces.
* `IsAlexandrov.measure_closedBall_two_mul_le`, `IsAlexandrov.isUnifLocDoublingMeasure`: doubling.
* `IsAlexandrov.card_mul_radialVolume_le`: the packing estimate;
  `IsAlexandrov.properSpace_of_measure_ball`: bounded closed sets are compact if the volume of a
  ball is positive and finite; `uniformlyTotallyBounded_of_isAlexandrov`: a precompact family.

## Example

In an Alexandrov space of curvature at least `1` a ball of radius `r ≤ π` has at least the fraction
`(1 - cos r) / 2` of the area of the space. On the unit sphere this is an equality, by the theorem
of Archimedes on the area of spherical caps.
-/

public section

open Real Set MeasureTheory Measure Metric TauCeti TopComb.AlexandrovSpaces

namespace TopComb.AlexandrovVolume

/-- The area of spherical caps, up to the factor `2π`. -/
theorem radialVolume_one_two {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ π) :
    radialVolume 1 2 r = 1 - cos r := by
  rw [radialVolume_eq_integral hr (by rwa [sqrt_one, one_mul])]
  simp [curvatureSine_of_pos one_pos, integral_sin]

example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [h : IsAlexandrov 1 X]
    (p : X) {r : ℝ} (hr : 0 < r) (hr' : r ≤ π) :
    μHE[2] (univ : Set X) * ENNReal.ofReal (1 - cos r) ≤ μHE[2] (ball p r) * ENNReal.ofReal 2 := by
  have h1 := h.measure_closedBall_mul_le 1 two_ne_zero p hr hr'
  have h2 : closedBall p π = univ := eq_univ_of_forall fun x => by
    simpa [mem_closedBall] using h.sqrt_mul_dist_le x p
  rw [h2, radialVolume_one_two hr.le hr', radialVolume_one_two pi_pos.le le_rfl, cos_pi] at h1
  norm_num at h1 ⊢
  exact h1

end TopComb.AlexandrovVolume
