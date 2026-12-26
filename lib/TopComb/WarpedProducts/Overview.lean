module

public import TopComb.WarpedProducts.PolarCoordinates
public import TopComb.WarpedProducts.Fibres
public import TopComb.WarpedProducts.FlatTori
import TopComb.MetricCones.ShortestPaths

/-!
# Warped products of length spaces: overview

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001),
Subsection 3.6.4.

Let `X` and `Y` be metric spaces and `f : C(X, ℝ)`. The **warped product** `WarpedProduct f Y`, in
the usual notation `X ×_f Y`, is the metric space of the length structure on `X × Y` whose
admissible paths are the Lipschitz paths `γ = (γ₁, γ₂)`, with the length
`∫ √(|γ₁'|² + f(γ₁)² |γ₂'|²) dt` (`warpedStructure`, `warpedLength`). Here `|γᵢ'|` is the metric
derivative, which exists at almost all parameters. The function `f` can have zeros and also negative
values; only `|f|` enters. Points at distance zero are identified. `WarpedProduct.mk f x y` is the
point with the coordinates `x` and `y`.

## Main results

* `WarpedProduct.homeomorph`: if `f` has no zeros, the warped product has the topology of `X × Y`.
  `WarpedProduct.mk_eq_mk_iff'`: in general the fibres over the zeros of `f` are the only sets that
  are identified to points.
* `WarpedProduct.completeSpace`, `WarpedProduct.isGeodesicSpace`: completeness, and shortest paths
  for complete locally compact factors.
* `WarpedProduct.eVariationOn_mk`: the length of a Lipschitz path for the metric of the warped
  product is the integral above.
* `WarpedProduct.directProductEquiv`: the direct product is the warped product with `f = 1`.
* `WarpedProduct.isometry_mk_left`: the copies of the base are isometric to the base.
* `warpedEDist_eq_real`: the distance depends on the fibre only through the distance of the
  coordinates in the fibre.
* `WarpedProduct.exists_components`: the projection of a shortest path to the fibre is a shortest
  path up to the parametrization, and the projection to the base does not depend on the fibre.
* `coneEquiv`: the cone of curvature `κ` over a length space is a warped product;
  `euclideanConeEquiv` and `suspensionEquiv` are the cases `[0, ∞) ×_t X` and `[0, π] ×_{sin t} X`.
* `euclideanPolarEquiv`, `spherePolarEquiv`, `hyperbolicPolarEquiv`: polar coordinates in the space
  forms.
* `isometry_torusMap`, `isFlat_circleProd`, `exists_torusMap_eq`: products of great circles are flat
  tori in the direct product of two spheres, through every point.

## Example

`WarpedProduct.zeroEquiv`: for `f = 0` the warped product is the base.
-/

@[expose] public section

open TauCeti

noncomputable section

namespace TopComb.WarpedProducts

variable {X : Type*} [MetricSpace X] [IsLengthSpace X]

/-- The warped product with the function `f = 0` is isometric to the base. -/
def WarpedProduct.zeroEquiv (Y : Type*) [MetricSpace Y] [IsLengthSpace Y] [Nonempty Y] :
    WarpedProduct (0 : C(X, ℝ)) Y ≃ᵢ X :=
  isometryEquivOfMap Prod.fst Prod.fst_surjective fun p q => by
    refine le_antisymm (edist_fst_le_warpedEDist _ p q) ?_
    refine (warpedEDist_triangle p (q.1, p.2) q).trans ?_
    rw [show warpedEDist (0 : C(X, ℝ)) (q.1, p.2) q = 0 from
      warpedEDist_same_fst_of_eq_zero rfl p.2 q.2, add_zero]
    exact (warpedEDist_same_snd _ p.1 q.1 p.2).le

/-- Two points at height `1` over opposite directions of a cone: in `[0, ∞) ×_t X` the points
`(1, x)` and `(1, y)` with `d(x, y) ≥ π` have distance `2`, through the apex. -/
theorem edist_eq_two_of_pi_le {x y : X} (h : Real.pi ≤ dist x y) :
    edist (WarpedProduct.mk coneFunction ⟨1, zero_le_one⟩ x)
      (WarpedProduct.mk coneFunction ⟨1, zero_le_one⟩ y) = 2 := by
  have : Nonempty X := ⟨x⟩
  rw [← (euclideanConeEquiv X).edist_eq, euclideanConeEquiv_mk, euclideanConeEquiv_mk, edist_dist]
  have h1 : dist (MetricCones.KCone.mk 0 1 x) (MetricCones.KCone.mk 0 1 y) = 1 + 1 := by
    refine (MetricCones.KCone.dist_eq_radius_add_radius_iff one_pos one_pos
      (by simp [Real.pi_pos.le])).2 ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal h
  rw [h1]
  norm_num

end TopComb.WarpedProducts
