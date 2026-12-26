module

public import TopComb.CurvatureComparison.BarrierInequality
public import TopComb.CurvatureComparison.ExponentialMap
public import TopComb.CurvatureComparison.JacobiFrame
public import TopComb.CurvatureComparison.OperatorJacobi
public import TopComb.CurvatureComparison.ParallelTransport
public import TopComb.CurvatureComparison.PolarMap
public import TopComb.CurvatureComparison.Rauch
public import TopComb.CurvatureComparison.Sturm
public import TopComb.CurvatureComparison.TriangleInequality
import TopComb.LengthSpaces.ModelFunctions

/-!
# Comparison theorems for curvature bounds: overview

The folder contains the comparison of functions, of Jacobi fields and of metrics under bounds for
the curvature. The model functions are `sn = curvatureSine κ` and `cs = curvatureCosine κ`, for
every real `κ` without a distinction of cases.

## Functions of one variable

* `BarrierLE f t c`, `BarrierGE f t c`: the inequalities `f'' ≤ c` and `f'' ≥ c` at `t` in the
  barrier sense. `le_of_barrierLE_of_barrierGE`: comparison of `f'' + κ f ≤ c` with the solution for
  given values at the ends. `forall_barrierLE_iff_threePoint`, `forall_barrierGE_iff_threePoint`:
  the equivalent inequality for three points.
* `cevianDist_le_dist_of_barrierLE`, `dist_le_cevianDist_of_barrierGE`: the comparison of triangles
  in metric spaces as a differential inequality for the distance from a point.
* `le_of_sturm`, `div_le_div_of_sturm`, `exists_eq_zero_of_sturm`: the equations `g'' = -K g` for
  two functions `K`; `riccati_le_of_le_left`, `riccati_le_of_le_right`: the equation `u' = u² + K`.

## Jacobi fields

* `RauchData.mul_norm_le`: the equations `A'' = -R A` for operators and `y'' = -r y` for vectors.
* `exists_parallelTransport`, `exists_jacobiFrame`: parallel transport for a metric connection, and
  the Jacobi equation in a parallel frame.
* `rauch`: **the comparison theorem of Rauch** for geodesics in two Riemannian manifolds of
  arbitrary dimensions. `norm_le_curvatureSine_mul_of_le_sectionalCurvature`: curvature bounded
  below; `rauch_surface`: surfaces.

## Riemannian metrics

* `norm_sq_mfderiv_riemannianExp_le_model`: the metric in geodesic polar coordinates for curvature
  at least `κ`.
* `polarMap`: the map `exp_q ∘ Φ ∘ exp_p⁻¹` for a linear isometry `Φ` of the tangent spaces.
  `exists_abs_dist_polarMap_sub_le`: it changes distances in fourth order if `Φ` respects the
  curvature. `exists_abs_pathELength_geodesicCircle_sub_le`: the length of a small circle.

The example at the end applies the theorem of Sturm to the model functions: the model sine is a
decreasing function of the curvature.

The main reference is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Sections
6.4 and 6.5.
-/

public section

open Set TauCeti

namespace TopComb.CurvatureComparison

/-- **Example**: for `κ₀ ≤ κ₁` the model sines satisfy `sn_{κ₁} t ≤ sn_{κ₀} t` for `t ≥ 0`, up to
the first zero `π / √κ₁` of `sn_{κ₁}` if `κ₁ > 0`. -/
theorem curvatureSine_le_curvatureSine {κ₀ κ₁ t : ℝ} (hκ : κ₀ ≤ κ₁) (ht : 0 ≤ t)
    (hpi : √κ₁ * t < Real.pi) : curvatureSine κ₁ t ≤ curvatureSine κ₀ t := by
  refine le_of_sturm (a := 0) (b := t) (f := curvatureSine κ₀) (f' := curvatureCosine κ₀)
    (f'' := fun s => -(κ₀ * curvatureSine κ₀ s)) (g' := curvatureCosine κ₁)
    (g'' := fun s => -(κ₁ * curvatureSine κ₁ s)) (K₀ := fun _ => κ₀) (K₁ := fun _ => κ₁)
    { deriv_left := fun s _ => (hasDerivAt_curvatureSine κ₀ s).hasDerivWithinAt
      deriv_deriv_left := fun s _ => ((hasDerivAt_curvatureCosine κ₀ s).congr_deriv
        (by ring)).hasDerivWithinAt
      deriv_right := fun s _ => (hasDerivAt_curvatureSine κ₁ s).hasDerivWithinAt
      deriv_deriv_right := fun s _ => ((hasDerivAt_curvatureCosine κ₁ s).congr_deriv
        (by ring)).hasDerivWithinAt
      left_le := fun s _ => le_of_eq (by
        rw [real_inner_eq_re_inner, RCLike.inner_apply, Real.norm_eq_abs, sq_abs]
        simp only [conj_trivial, RCLike.re_to_real]
        ring)
      le_right := fun _ _ => le_rfl
      curvature_le := fun _ _ => hκ
      pos := fun s hs => TopComb.LengthSpaces.sn_pos hs.1
        ((mul_le_mul_of_nonneg_left hs.2.le (Real.sqrt_nonneg _)).trans_lt hpi)
      left_zero := by simp
      right_zero := by simp
      right_deriv_pos := by simp } (by simp) t (right_mem_Icc.2 ht)

end TopComb.CurvatureComparison
