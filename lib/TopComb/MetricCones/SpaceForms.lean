module

public import TopComb.MetricCones.Scaling
public import TopComb.MetricCones.Spheres

/-!
# Cones over spheres as spheres, Euclidean spaces and hyperbolic spaces

Let `E` be a real inner product space. The cone of curvature `κ` over the unit sphere of `E`, with
the angular metric, is `E` for `κ = 0` (`KCone.euclideanEquiv`). This file treats the other
curvatures (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example 10.2.2):

* `KCone.scaledSphereEquiv`: for `0 < κ` it is the unit sphere of `ℝ × E` with the metric multiplied
  by `1 / √κ`, that is, the sphere of radius `1 / √κ`;
* `KCone.scaledHyperbolicEquiv`: for `κ < 0` it is the hyperbolic space over `E` with the metric
  multiplied by `1 / √(-κ)`.
-/

@[expose] public section

open Real TopComb.LengthSpaces TopComb.MetricConvergence TopComb.Discontinuity

noncomputable section

namespace TopComb.MetricCones.KCone

/-- Equal curvatures give the same cone. -/
def curvatureCongr {κ μ : ℝ} (h : κ = μ) (X : Type*) [PseudoEMetricSpace X] :
    KCone κ X ≃ᵢ KCone μ X := by
  subst h
  exact .refl _

@[simp] theorem curvatureCongr_mk {κ μ : ℝ} (h : κ = μ) {X : Type*} [PseudoEMetricSpace X] (r : ℝ)
    (x : X) : curvatureCongr h X (mk κ r x) = mk μ r x := by
  subst h
  rfl

/-- A cone of curvature `κ > 0` is the suspension with the metric multiplied by `1 / √κ`. -/
def suspensionEquiv {κ : ℝ} (hκ : 0 < κ) (X : Type*) [PseudoEMetricSpace X] :
    KCone κ X ≃ᵢ ScaledSpace (1 / √κ) (KCone 1 X) :=
  (curvatureCongr (by rw [div_pow, sq_sqrt hκ.le, one_pow, one_div_one_div]) X).trans
    (scaleEquiv 1 X (one_div_pos.2 (sqrt_pos.2 hκ)))

/-- A cone of curvature `κ < 0` is the hyperbolic cone with the metric multiplied by
`1 / √(-κ)`. -/
def hyperbolicConeEquiv {κ : ℝ} (hκ : κ < 0) (X : Type*) [PseudoEMetricSpace X] :
    KCone κ X ≃ᵢ ScaledSpace (1 / √(-κ)) (KCone (-1) X) :=
  (curvatureCongr (by
    rw [div_pow, sq_sqrt (neg_pos.2 hκ).le, one_pow, div_div_eq_mul_div, div_one, neg_mul, one_mul,
      neg_neg]) X).trans (scaleEquiv (-1) X (one_div_pos.2 (sqrt_pos.2 (neg_pos.2 hκ))))

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : ℝ}

/-- **The cone of curvature `κ > 0` over the unit sphere** of `E` is the sphere of radius `1 / √κ`
in `ℝ × E`. -/
def scaledSphereEquiv (hκ : 0 < κ) :
    KCone κ (AngSphere E) ≃ᵢ ScaledSpace (1 / √κ) (AngSphere (WithLp 2 (ℝ × E))) :=
  (suspensionEquiv hκ _).trans (scaledCongr _ (sphereEquiv E))

/-- **The cone of curvature `κ < 0` over the unit sphere** of `E` is the hyperbolic space over `E`
with the metric multiplied by `1 / √(-κ)`. -/
def scaledHyperbolicEquiv (hκ : κ < 0) :
    KCone κ (AngSphere E) ≃ᵢ ScaledSpace (1 / √(-κ)) (HyperbolicSpace E) :=
  (hyperbolicConeEquiv hκ _).trans (scaledCongr _ (hyperbolicEquiv E))

end TopComb.MetricCones.KCone
