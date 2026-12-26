module

public import TopComb.RiemannianMetrics.ConstantCurvature
public import TopComb.RiemannianMetrics.EuclideanCoordinates
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge

/-!
# Chapter 5, Section 1: important examples

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 5.1.6, pp. 148–150.

The metrics are given by their coefficients in polar coordinates `(r, ρ)`: `polarMap` and
`sphericalMap R` are the coordinate maps of the plane and of the sphere of radius `R`. The metric
(5.9) of the hyperbolic plane is the metric of a surface of constant curvature `k < 0` in polar
coordinates around any point.
-/

public section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Set TauCeti TauCeti.Manifold Real
open TopComb.RiemannianMetrics
open scoped ContDiff Manifold Topology

namespace MetricGeometry

/-- **Formula (5.7)** (p. 149): in polar coordinates the metric of the Euclidean plane has the
coefficients `E = 1`, `F = 0`, `G = r²`. -/
theorem formula_5_7 (r ρ : ℝ) :
    coeffE 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) polarMap (r, ρ) = 1 ∧
      coeffF 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) polarMap (r, ρ) = 0 ∧
      coeffG 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) polarMap (r, ρ) = r ^ 2 :=
  coeffs_polarMap r ρ

/-- **Formula (5.8)** (p. 149): the metric of the sphere of radius `R` has the coefficients `E = 1`,
`F = 0`, `G = R² sin² (x / R)` in the coordinates `sphericalMap R`. -/
theorem formula_5_8 {R : ℝ} (hR : 0 < R) (x ρ : ℝ) : ‖sphericalMap R (x, ρ)‖ = R ∧
    coeffE 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (sphericalMap R) (x, ρ) = 1 ∧
      coeffF 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (sphericalMap R) (x, ρ) = 0 ∧
      coeffG 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (sphericalMap R) (x, ρ) = R ^ 2 * sin (x / R) ^ 2 :=
  ⟨norm_sphericalMap hR.le _, coeffs_sphericalMap hR.ne' x ρ⟩

section Translation

/-- **Exercise 5.1.18** (p. 149): let `ψ` be a representation of the translation by `a` in polar
coordinates near a point with the coordinates `(r, ρ)`. If `ψ` is differentiable, it preserves the
metric `dr² + r² dρ²`. -/
theorem exercise_5_1_18 {ψ : ℝ × ℝ → ℝ × ℝ} {z : ℝ × ℝ} (hψ : DifferentiableAt ℝ ψ z)
    (a : EuclideanSpace ℝ (Fin 2)) (h : ∀ᶠ w in 𝓝 z, polarMap (ψ w) = polarMap w + a)
    (v : ℝ × ℝ) :
    (fderiv ℝ ψ z v).1 ^ 2 + (ψ z).1 ^ 2 * (fderiv ℝ ψ z v).2 ^ 2 =
      v.1 ^ 2 + z.1 ^ 2 * v.2 ^ 2 := by
  have hd (w : ℝ × ℝ) : DifferentiableAt ℝ polarMap w :=
    contDiff_polarMap.differentiable (by simp) w
  have h1 (w u : ℝ × ℝ) : coordMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) polarMap w u u =
      u.1 ^ 2 + w.1 ^ 2 * u.2 ^ 2 := by
    have := coeffs_polarMap w.1 w.2
    rw [Prod.mk.eta] at this
    rw [coordMetric_prod, this.1, this.2.1, this.2.2]
    ring
  rw [← h1, ← h1 z, ← coordMetric_comp (hd _).mdifferentiableAt hψ, coordMetric_vectorSpace,
    coordMetric_vectorSpace,
    Filter.EventuallyEq.fderiv_eq (f₁ := polarMap ∘ ψ) (f := fun w ↦ polarMap w + a) h,
    fderiv_add_const]

/-- **Exercise 5.1.18**, the representation: near every point whose image `q` under the translation
by `a` does not lie on the negative half-axis, the translation has the smooth representation
`(r, ρ) ↦ (|q|, arg q)` in polar coordinates. -/
theorem exercise_5_1_18_representation {a : EuclideanSpace ℝ (Fin 2)} {z : ℝ × ℝ}
    (hz : (⟨(polarMap z + a) 0, (polarMap z + a) 1⟩ : ℂ) ∈ Complex.slitPlane) :
    let q (w : ℝ × ℝ) : ℂ := ⟨(polarMap w + a) 0, (polarMap w + a) 1⟩
    ContDiffAt ℝ ∞ (fun w ↦ (‖q w‖, (q w).arg)) z ∧
      ∀ w, polarMap (‖q w‖, (q w).arg) = polarMap w + a := by
  intro q
  have hq : ContDiff ℝ ∞ q := by
    have h1 (i : Fin 2) : ContDiff ℝ ∞ fun w ↦ (polarMap w + a) i :=
      contDiff_euclidean.1 (contDiff_polarMap.add contDiff_const) i
    have h2 : q = fun w ↦ (((polarMap w + a) 0 : ℝ) : ℂ) + ((polarMap w + a) 1 : ℝ) * Complex.I :=
      funext fun w ↦ (Complex.mk_eq_add_mul_I _ _)
    rw [h2]
    exact (Complex.ofRealCLM.contDiff.comp (h1 0)).add
      ((Complex.ofRealCLM.contDiff.comp (h1 1)).mul contDiff_const)
  refine ⟨?_, fun w ↦ ?_⟩
  · have h0 : q z ≠ 0 := Complex.slitPlane_ne_zero hz
    refine (hq.contDiffAt.norm ℝ h0).prodMk ?_
    have h1 : (fun w ↦ (q w).arg) = fun w ↦ (Complex.log (q w)).im := by simp [Complex.log_im]
    rw [h1]
    exact Complex.imCLM.contDiff.contDiffAt.comp z
      (((Complex.contDiffAt_log (n := ∞) hz).restrict_scalars ℝ).comp z hq.contDiffAt)
  · ext i
    fin_cases i
    · exact Complex.norm_mul_cos_arg (q w)
    · exact Complex.norm_mul_sin_arg (q w)

end Translation

section Circles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Ω : Type*} [TopologicalSpace Ω] [ChartedSpace H Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]

/-- The length of the coordinate line `r = const`, `0 ≤ ρ ≤ 2π`, if `G = g²` is constant on it. -/
private theorem pathELength_circle {φ : ℝ × ℝ → Ω} {r g : ℝ}
    (hφ : ∀ ρ, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I φ (r, ρ)) (hG : ∀ ρ, coeffG I φ (r, ρ) = g ^ 2) :
    pathELength I (fun ρ ↦ φ (r, ρ)) 0 (2 * π) = ENNReal.ofReal (2 * π * |g|) := by
  have hd (ρ : ℝ) : HasDerivAt (fun ρ : ℝ ↦ (r, ρ)) ((0 : ℝ), (1 : ℝ)) ρ :=
    (hasDerivAt_const ρ r).prodMk (hasDerivAt_id ρ)
  have h := pathELength_comp (I := I) (φ := φ) (c := fun ρ ↦ (r, ρ)) (a := 0) (b := 2 * π)
    (fun ρ _ ↦ hφ ρ) fun ρ _ ↦ (hd ρ).differentiableAt
  refine h.trans ?_
  have h1 (ρ : ℝ) : √(coordMetric I φ (r, ρ) (deriv (fun ρ : ℝ ↦ (r, ρ)) ρ)
      (deriv (fun ρ : ℝ ↦ (r, ρ)) ρ)) = |g| := by
    rw [(hd ρ).deriv]
    exact (congrArg _ (hG ρ)).trans (sqrt_sq_eq_abs g)
  simp only [h1, lintegral_const, Measure.restrict_apply_univ, volume_Ioo, sub_zero]
  rw [← ENNReal.ofReal_mul (abs_nonneg g), mul_comm]

/-- **Exercise 5.1.19** (p. 150), the sphere: in the metric (5.8), the circle of radius `r` around
the pole has the length `2π R sin (r / R)`. -/
theorem exercise_5_1_19_sphere {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r ≤ π * R) :
    pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun ρ ↦ sphericalMap R (r, ρ)) 0 (2 * π) =
      ENNReal.ofReal (2 * π * (R * sin (r / R))) := by
  have h0 : 0 ≤ R * sin (r / R) := mul_nonneg hR.le
    (sin_nonneg_of_nonneg_of_le_pi (by positivity) ((div_le_iff₀ hR).2 hrR))
  rw [pathELength_circle (g := R * sin (r / R)) (fun ρ ↦
    ((contDiff_sphericalMap R).differentiable (by simp) _).mdifferentiableAt) fun ρ ↦ by
      rw [(coeffs_sphericalMap hR.ne' r ρ).2.2, mul_pow], abs_of_nonneg h0]

/-- **Exercise 5.1.19** (p. 150), the hyperbolic plane: in a metric with the coefficient
`G = sinh² (√(-k) r) / (-k)` of (5.9), the circle of radius `r` has the length
`2π sinh (√(-k) r) / √(-k)`. -/
theorem exercise_5_1_19_hyperbolic {φ : ℝ × ℝ → Ω} {k r : ℝ} (hk : k < 0) (hr : 0 ≤ r)
    (hφ : ∀ ρ, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I φ (r, ρ))
    (hG : ∀ ρ, coeffG I φ (r, ρ) = 1 / (-k) * sinh (√(-k) * r) ^ 2) :
    pathELength I (fun ρ ↦ φ (r, ρ)) 0 (2 * π) =
      ENNReal.ofReal (2 * π * (sinh (√(-k) * r) / √(-k))) := by
  have h0 : 0 ≤ sinh (√(-k) * r) / √(-k) := div_nonneg (sinh_nonneg_iff.2 (by positivity))
    (sqrt_nonneg _)
  rw [pathELength_circle (g := sinh (√(-k) * r) / √(-k)) hφ fun ρ ↦ by
    rw [hG, div_pow, sq_sqrt (neg_pos.2 hk).le]; ring, abs_of_nonneg h0]

end Circles

section Hyperbolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [ChartedSpace H Ω] [IsManifold I ∞ Ω]
  [RiemannianBundle (fun x : Ω ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : Ω ↦ TangentSpace I x)]

/-- **Formula (5.9)** (p. 149): on a surface of constant curvature `k < 0`, the metric has the
coefficients `E = 1`, `F = 0`, `G = sinh² (√(-k) r) / (-k)` in the polar coordinates
`(r, ρ) ↦ exp_p (r (cos ρ e₁ + sin ρ e₂))`, where `b` maps `1` and `i` to `e₁` and `e₂`. -/
theorem formula_5_9 {k : ℝ} (hk : k < 0)
    (h : (leviCivitaConnection I Ω).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) k) {p : Ω} (b : ℂ →ₗᵢ[ℝ] TangentSpace I p)
    {r ρ : ℝ} (hr : r • b (circleMap 0 1 ρ) ∈ expDomain I Ω p) :
    coeffE I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, ρ) = 1 ∧
      coeffF I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, ρ) = 0 ∧
      coeffG I (fun z : ℝ × ℝ ↦ geodesicCircle b z.1 z.2) (r, ρ) =
        1 / (-k) * sinh (√(-k) * r) ^ 2 := by
  refine ⟨coeffE_geodesicCircle b hr, coeffF_geodesicCircle b hr, ?_⟩
  rw [coeffG_geodesicCircle_eq_curvatureSine_sq b h hr, curvatureSine_of_neg hk, div_pow,
    sq_sqrt (neg_pos.2 hk).le]
  ring

end Hyperbolic

end MetricGeometry
