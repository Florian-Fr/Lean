module

public import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature
public import TopComb.RiemannianMetrics.CoordinateDerivatives
public import TopComb.RiemannianMetrics.NormalCoordinates
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.TwoDim
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Variation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TopComb.RiemannianMetrics.ConstantCurvature

/-!
# Equidistant families of curves on a surface

A family of curves `γ_ε(t) = φ (ε, t)` in a Riemannian manifold is *equidistant* if its variation
field `X = ∂φ/∂ε` is a unit field orthogonal to the velocities `Y = ∂φ/∂t` of the curves
(`IsEquidistantFamily`). In terms of the metric coefficients of the coordinates `(ε, t)` this
says `E = 1` and `F = 0`. The curves may be singular, that is, `G = ‖Y‖²` may vanish.

`familyCurvature I φ (ε, t)` is the geodesic curvature of `γ_ε` at `t` with respect to the normal
`X`; it is `TauCeti.Manifold.geodesicCurvature`, for an arbitrary parametrization of the curves.

## Main results

* `IsEquidistantFamily.familyCurvature_eq`: `k = -G_ε / (2 G)`.
* `IsEquidistantFamily.hasDerivAt_sqrt_coeffG`: the speed `g = √G` satisfies `g_ε = -k g`.
* `IsEquidistantFamily.hasDerivAt_familyCurvature`: **the equation of Riccati** `k_ε = k² + K` on a
  surface with the Gaussian curvature `K`.
* `IsEquidistantFamily.hasDerivAt_inner_acceleration`: the scalar product `q = ⟪D_t Y, X⟫`, which is
  not divided by the square of the speed, satisfies `q_ε = (K - k²) G`.
* `IsEquidistantFamily.hasDerivAt_deriv_sqrt_coeffG`: the scalar equation of Jacobi
  `g_εε = -K g`.
* `IsEquidistantFamily.hasSectionalCurvatureAt`: a surface with the metric `dε² + g(ε, t)² dt²` has
  the curvature `-g_εε / g`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 6.4.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold
open TopComb.RiemannianMetrics
open scoped ContDiff Manifold Topology

noncomputable section

namespace TopComb.FermiCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {φ : ℝ × ℝ → M} {D : Set (ℝ × ℝ)} {z : ℝ × ℝ}

variable (I) in
/-- **An equidistant family of curves** `γ_ε(t) = φ (ε, t)`, defined for `(ε, t)` in an open set
`D`: the variation field `X = ∂φ/∂ε` is a unit field, `E = ⟪X, X⟫ = 1`, and it is orthogonal to the
velocities `Y = ∂φ/∂t` of the curves, `F = ⟪X, Y⟫ = 0`. -/
structure IsEquidistantFamily (φ : ℝ × ℝ → M) (D : Set (ℝ × ℝ)) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen D
  /-- The family is smooth. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ φ D
  /-- The variation field has length one. -/
  coeffE_eq (z : ℝ × ℝ) (hz : z ∈ D) : coeffE I φ z = 1
  /-- The variation field is orthogonal to the curves. -/
  coeffF_eq (z : ℝ × ℝ) (hz : z ∈ D) : coeffF I φ z = 0

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- The velocity of the curve `ε ↦ φ (ε, t)` is the coordinate vector `X`. -/
theorem curveVelocity_fst (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I φ z) :
    curveVelocity I (fun e ↦ φ (e, z.2)) z.1 = coordVector I φ z (1, 0) := by
  have h : HasDerivAt (fun e : ℝ ↦ (e, z.2)) ((1, 0) : ℝ × ℝ) z.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have h1 := curveVelocity_comp (φ := φ) (c := fun e : ℝ ↦ (e, z.2)) hφ h.differentiableAt
  rwa [h.deriv] at h1

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- The velocity of the curve `t ↦ φ (ε, t)` is the coordinate vector `Y`. -/
theorem curveVelocity_snd (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I φ z) :
    curveVelocity I (fun t ↦ φ (z.1, t)) z.2 = coordVector I φ z (0, 1) := by
  have h : HasDerivAt (fun t : ℝ ↦ (z.1, t)) ((0, 1) : ℝ × ℝ) z.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have h1 := curveVelocity_comp (φ := φ) (c := fun t : ℝ ↦ (z.1, t)) hφ h.differentiableAt
  rwa [h.deriv] at h1

namespace IsEquidistantFamily

variable (h : IsEquidistantFamily I φ D) (hz : z ∈ D)
include h hz

theorem contMDiffAt : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ φ z :=
  h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hz)

theorem mdifferentiableAt : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I φ z :=
  (h.contMDiffAt hz).mdifferentiableAt (by simp)

theorem eventually_mem : ∀ᶠ w in 𝓝 z, w ∈ D := h.isOpen.mem_nhds hz

/-- The variation field has length one. -/
theorem norm_coordVector_fst : ‖coordVector I φ z (1, 0)‖ = 1 := by
  have h1 : ‖coordVector I φ z (1, 0)‖ ^ 2 = 1 := coordMetric_self.symm.trans (h.coeffE_eq z hz)
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (h1.trans (one_pow 2).symm)

/-- The coordinates `(ε, t)` are regular exactly where the curves are regular. -/
theorem injective_coordVector (hG : coeffG I φ z ≠ 0) :
    Function.Injective (coordVector I φ z) :=
  (injective_coordVector_iff (h.coeffE_eq z hz) (h.coeffF_eq z hz)).2 hG

omit h hz in
/-- The speed of the curve `γ_ε` is `√G`. -/
theorem norm_curveVelocity_snd (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I φ z) :
    ‖curveVelocity I (fun t ↦ φ (z.1, t)) z.2‖ = √(coeffG I φ z) := by
  rw [curveVelocity_snd hφ, coeffG, coordMetric_self, Real.sqrt_sq (norm_nonneg _)]

end IsEquidistantFamily

/-- **Equidistant families in terms of the curves**: a smooth family `γ_ε` is equidistant if and
only if the vectors `V = ∂γ/∂ε` have length one and are orthogonal to `T = ∂γ/∂t`. -/
theorem isEquidistantFamily_iff {γ : ℝ → ℝ → M} (hD : IsOpen D)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ γ z.1 z.2) D) :
    IsEquidistantFamily I (fun z : ℝ × ℝ ↦ γ z.1 z.2) D ↔
      ∀ e t, (e, t) ∈ D → ‖curveVelocity I (fun q ↦ γ q t) e‖ = 1 ∧
        inner ℝ (curveVelocity I (fun q ↦ γ q t) e) (curveVelocity I (γ e) t) = (0 : ℝ) := by
  have hd (z : ℝ × ℝ) (hz : z ∈ D) :
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ γ z.1 z.2) z :=
    (hγ.contMDiffAt (hD.mem_nhds hz)).mdifferentiableAt (by simp)
  refine ⟨fun h e t hz ↦ ⟨?_, ?_⟩, fun h ↦ ⟨hD, hγ, fun z hz ↦ ?_, fun z hz ↦ ?_⟩⟩
  · exact (congrArg norm (curveVelocity_fst (hd _ hz))).trans (h.norm_coordVector_fst hz)
  · exact (congrArg₂ (fun a b : TangentSpace I (γ e t) ↦ (inner ℝ a b : ℝ))
      (curveVelocity_fst (hd _ hz)) (curveVelocity_snd (hd _ hz))).trans (h.coeffF_eq _ hz)
  · have h1 := (h z.1 z.2 hz).1
    have h2 : ‖coordVector I (fun z : ℝ × ℝ ↦ γ z.1 z.2) z (1, 0)‖ = 1 :=
      (congrArg norm (curveVelocity_fst (hd _ hz)).symm).trans h1
    rw [coeffE, coordMetric_self, h2, one_pow]
  · exact (congrArg₂ (fun a b : TangentSpace I (γ z.1 z.2) ↦ (inner ℝ a b : ℝ))
      (curveVelocity_fst (hd _ hz)) (curveVelocity_snd (hd _ hz))).symm.trans (h z.1 z.2 hz).2

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The geodesic curvature of the curve `γ_ε = φ (ε, ·)` at the parameter `t`, where `z = (ε, t)`,
with respect to the variation field `X = ∂φ/∂ε`. -/
def familyCurvature (φ : ℝ × ℝ → M) (z : ℝ × ℝ) : ℝ :=
  geodesicCurvature (I := I) (fun t ↦ φ (z.1, t)) (fun t ↦ coordVector I φ (z.1, t) (1, 0)) z.2

namespace IsEquidistantFamily

variable (h : IsEquidistantFamily I φ D) (hz : z ∈ D)
include h hz

omit [FiniteDimensional ℝ E] in
theorem contDiffAt_coeffG : ContDiffAt ℝ ∞ (coeffG I φ) z :=
  contDiffAt_coordMetric (n := ∞) ((h.contMDiffAt hz).of_le le_rfl) _ _

omit [FiniteDimensional ℝ E] in
theorem hasDerivAt_coeffG : HasDerivAt (fun e ↦ coeffG I φ (e, z.2))
    (fderiv ℝ (coeffG I φ) z (1, 0)) z.1 := by
  have h1 : HasDerivAt (fun e : ℝ ↦ (e, z.2)) ((1, 0) : ℝ × ℝ) z.1 :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  exact HasFDerivAt.comp_hasDerivAt (l := coeffG I φ) z.1
    ((h.contDiffAt_coeffG hz).differentiableAt (by simp)).hasFDerivAt h1

/-- The normal component of the acceleration of the curves of an equidistant family. -/
theorem inner_acceleration_eq :
    inner ℝ (acceleration (leviCivitaConnection I M) (fun t ↦ φ (z.1, t)) z.2)
      (coordVector I φ z (1, 0)) = -(fderiv ℝ (coeffG I φ) z (1, 0) / 2) := by
  have hF : fderiv ℝ (coeffF I φ) z = 0 := by
    have : coeffF I φ =ᶠ[𝓝 z] fun _ ↦ 0 := (h.eventually_mem hz).mono h.coeffF_eq
    rw [this.fderiv_eq, fderiv_fun_const]; rfl
  have hE : fderiv ℝ (coeffE I φ) z = 0 := by
    have : coeffE I φ =ᶠ[𝓝 z] fun _ ↦ 1 := (h.eventually_mem hz).mono h.coeffE_eq
    rw [this.fderiv_eq, fderiv_fun_const]; rfl
  have h1 := inner_acceleration_coordX (I := I) (φ := φ) (x := fun _ ↦ z.1) (y := fun t ↦ t)
    (t := z.2) ((h.contMDiffAt hz).of_le (by simp)) contDiffAt_const contDiffAt_id
  refine h1.trans ?_
  have h2 : deriv (fun t : ℝ ↦ t) = fun _ ↦ 1 := funext fun t ↦ deriv_id t
  have h3 : ((z.1, z.2) : ℝ × ℝ) = z := rfl
  rw [h2, h3, hF, hE]
  simp
  ring

/-- **The geodesic curvature of the curves of an equidistant family** is `-G_ε / (2 G)`. -/
theorem familyCurvature_eq :
    familyCurvature I φ z = -(fderiv ℝ (coeffG I φ) z (1, 0) / (2 * coeffG I φ z)) := by
  have h1 : ‖curveVelocity I (fun t ↦ φ (z.1, t)) z.2‖ ^ 2 = coeffG I φ z := by
    rw [norm_curveVelocity_snd (h.mdifferentiableAt hz), Real.sq_sqrt (coeffG_nonneg φ z)]
  refine (geodesicCurvature_def _ _ _).trans ?_
  rw [h1, h.inner_acceleration_eq hz]
  ring

/-- The normal component of the acceleration is `k G`. -/
theorem inner_acceleration_eq_mul (hG : coeffG I φ z ≠ 0) :
    inner ℝ (acceleration (leviCivitaConnection I M) (fun t ↦ φ (z.1, t)) z.2)
      (coordVector I φ z (1, 0)) = familyCurvature I φ z * coeffG I φ z := by
  rw [h.inner_acceleration_eq hz, h.familyCurvature_eq hz]
  field_simp

/-- The derivative of the metric coefficient `G` in the direction of the variation:
`G_ε = -2 k G`. -/
theorem hasDerivAt_coeffG_familyCurvature (hG : coeffG I φ z ≠ 0) :
    HasDerivAt (fun e ↦ coeffG I φ (e, z.2)) (-(2 * familyCurvature I φ z * coeffG I φ z)) z.1 := by
  refine (h.hasDerivAt_coeffG hz).congr_deriv ?_
  rw [h.familyCurvature_eq hz]
  field_simp

/-- **The speed of the curves of an equidistant family**: `g = √G` satisfies `g_ε = -k g`. -/
theorem hasDerivAt_sqrt_coeffG (hG : coeffG I φ z ≠ 0) :
    HasDerivAt (fun e ↦ √(coeffG I φ (e, z.2))) (-(familyCurvature I φ z * √(coeffG I φ z)))
      z.1 := by
  have h0 : 0 < coeffG I φ z := lt_of_le_of_ne (coeffG_nonneg φ z) hG.symm
  refine ((h.hasDerivAt_coeffG_familyCurvature hz hG).sqrt hG).congr_deriv ?_
  have h1 := Real.sqrt_pos.2 h0
  have h2 : ((z.1, z.2) : ℝ × ℝ) = z := rfl
  rw [h2, div_eq_iff (by positivity)]
  linear_combination 2 * familyCurvature I φ z * (Real.mul_self_sqrt h0.le)

omit [FiniteDimensional ℝ E] in
/-- The regular points form an open set. -/
theorem eventually_regular (hG : coeffG I φ z ≠ 0) :
    ∀ᶠ e in 𝓝 z.1, (e, z.2) ∈ D ∧ coeffG I φ (e, z.2) ≠ 0 := by
  have hc : ContinuousAt (fun e : ℝ ↦ (e, z.2)) z.1 := by fun_prop
  exact (hc.eventually (h.eventually_mem hz)).and
    (hc.eventually ((h.contDiffAt_coeffG hz).continuousAt.eventually_ne hG))

/-- The curves orthogonal to an equidistant family are geodesics: `∇_X X = 0`. -/
theorem coordNabla_fst_fst (hdim : Module.finrank ℝ E = 2) (hG : coeffG I φ z ≠ 0) :
    coordNabla I φ z (1, 0) (1, 0) = 0 :=
  coordNabla_one_zero hdim ((h.contMDiffAt hz).of_le (by simp)) (h.injective_coordVector hz hG)
    ((h.eventually_mem hz).mono h.coeffE_eq) ((h.eventually_mem hz).mono h.coeffF_eq)

/-- The derivative of the unit normal field along the curves: `∇_Y X = ∇_X Y = -k Y`. -/
theorem coordNabla_fst_snd (hdim : Module.finrank ℝ E = 2) (hG : coeffG I φ z ≠ 0) :
    coordNabla I φ z (1, 0) (0, 1) = -familyCurvature I φ z • coordVector I φ z (0, 1) := by
  rw [coordNabla_zero_one hdim ((h.contMDiffAt hz).of_le (by simp)) (h.injective_coordVector hz hG)
    ((h.eventually_mem hz).mono h.coeffE_eq) ((h.eventually_mem hz).mono h.coeffF_eq),
    h.familyCurvature_eq hz, neg_neg]

/-- The derivative of the velocity along the curves: `∇_Y Y = k G X + (G_t / 2 G) Y`. -/
theorem coordNabla_snd_snd (hdim : Module.finrank ℝ E = 2) (hG : coeffG I φ z ≠ 0) :
    coordNabla I φ z (0, 1) (0, 1) =
      (familyCurvature I φ z * coeffG I φ z) • coordVector I φ z (1, 0) +
        (fderiv ℝ (coeffG I φ) z (0, 1) / (2 * coeffG I φ z)) • coordVector I φ z (0, 1) := by
  rw [coordNabla_zero_one_zero_one hdim ((h.contMDiffAt hz).of_le (by simp))
    (h.injective_coordVector hz hG) ((h.eventually_mem hz).mono h.coeffE_eq)
    ((h.eventually_mem hz).mono h.coeffF_eq), h.familyCurvature_eq hz]
  congr 2
  field_simp

/-- The geodesic curvature is a differentiable function of `(ε, t)`. -/
theorem differentiableAt_familyCurvature (hG : coeffG I φ z ≠ 0) :
    DifferentiableAt ℝ (familyCurvature I φ) z := by
  have h1 : familyCurvature I φ =ᶠ[𝓝 z]
      fun w ↦ -(fderiv ℝ (coeffG I φ) w (1, 0) * (2 * coeffG I φ w)⁻¹) :=
    (h.eventually_mem hz).mono fun w hw ↦ by rw [h.familyCurvature_eq hw, div_eq_mul_inv]
  have h2 := h.contDiffAt_coeffG hz
  have h3 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ (coeffG I φ) w (1, 0)) z :=
    ((h2.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have h4 : DifferentiableAt ℝ (fun w ↦ (2 * coeffG I φ w)⁻¹) z :=
    ((h2.differentiableAt (by simp)).const_mul 2).fun_inv (mul_ne_zero two_ne_zero hG)
  exact (h3.fun_mul h4).fun_neg.congr_of_eventuallyEq h1

/-- The normal component of the second covariant derivative:
`⟪∇_Y ∇_X Y, X⟫ = -‖∇_Y X‖² = -k² G`. -/
theorem inner_alongCurve_coordNabla (hdim : Module.finrank ℝ E = 2) (hG : coeffG I φ z ≠ 0) :
    inner ℝ (alongCurve (leviCivitaConnection I M) (fun t ↦ φ (z.1, t))
        (fun t ↦ coordNabla I φ (z.1, t) (1, 0) (0, 1)) z.2) (coordVector I φ z (1, 0)) =
      -(familyCurvature I φ z ^ 2 * coeffG I φ z) := by
  have hc : HasDerivAt (fun t : ℝ ↦ (z.1, t)) ((0, 1) : ℝ × ℝ) z.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have h1 : (fun t ↦ coordNabla I φ (z.1, t) (1, 0) (0, 1)) =ᶠ[𝓝 z.2]
      fun t ↦ (0 : ℝ) • coordVector I φ (z.1, t) (1, 0) +
        (-familyCurvature I φ (z.1, t)) • coordVector I φ (z.1, t) (0, 1) := by
    filter_upwards [hc.continuousAt.eventually (h.eventually_mem hz),
      hc.continuousAt.eventually ((h.contDiffAt_coeffG hz).continuousAt.eventually_ne hG)]
      with t h2 h3
    rw [h.coordNabla_fst_snd h2 hdim h3, zero_smul, zero_add]
  have hk : DifferentiableAt ℝ (fun t ↦ familyCurvature I φ (z.1, t)) z.2 :=
    DifferentiableAt.comp (g := familyCurvature I φ) z.2
      (h.differentiableAt_familyCurvature hz hG) hc.differentiableAt
  have h4 := alongCurve_smul_coordVector_add (I := I) (φ := φ) (c := fun t : ℝ ↦ (z.1, t))
    (a := fun _ ↦ 0) (b := fun t ↦ -familyCurvature I φ (z.1, t)) (t := z.2)
    ((h.contMDiffAt hz).of_le (by simp)) hc.differentiableAt (differentiableAt_const _)
    hk.fun_neg
  rw [alongCurve_congr (leviCivitaConnection I M) (fun t ↦ φ (z.1, t)) _ h1]
  refine (congrArg (fun a : TangentSpace I (φ z) ↦
    (inner ℝ a (coordVector I φ z (1, 0)) : ℝ)) h4).trans ?_
  have h5 : inner ℝ (coordVector I φ z (0, 1)) (coordVector I φ z (1, 0)) = (0 : ℝ) :=
    (real_inner_comm _ _).trans (h.coeffF_eq z hz)
  have h6 : inner ℝ (coordVector I φ z (1, 0)) (coordVector I φ z (1, 0)) = (1 : ℝ) :=
    h.coeffE_eq z hz
  have h7 : ((z.1, z.2) : ℝ × ℝ) = z := rfl
  rw [hc.deriv, h7, h.coordNabla_snd_snd hz hdim hG, deriv_const]
  simp only [inner_add_left, real_inner_smul_left, h5, h6]
  ring

variable [T2Space M]

/-- **The scalar equation of Jacobi**: on a surface of curvature `K` the speed `g = √G` of the
curves of an equidistant family satisfies `g_εε = -K g`. Here the first derivative is written as
`-k g`. -/
theorem hasDerivAt_deriv_sqrt_coeffG (hdim : Module.finrank ℝ E = 2) (hG : coeffG I φ z ≠ 0) {K : ℝ}
    (hK : (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (φ z) K) :
    HasDerivAt (fun e ↦ -(familyCurvature I φ (e, z.2) * √(coeffG I φ (e, z.2))))
      (-(K * √(coeffG I φ z))) z.1 := by
  obtain ⟨u, v⟩ := z
  -- the regular part of the domain
  set D' : Set (ℝ × ℝ) := {w | w ∈ D ∧ coeffG I φ w ≠ 0}
  have hD' : IsOpen D' := by
    refine isOpen_iff_mem_nhds.2 fun w hw ↦ ?_
    obtain ⟨hw1, hw2⟩ : w ∈ D ∧ coeffG I φ w ≠ 0 := hw
    filter_upwards [h.eventually_mem hw1, (h.contDiffAt_coeffG hw1).continuousAt.eventually_ne hw2]
      with w' h1 h2 using ⟨h1, h2⟩
  have hnormal : IsNormalCoordinateSystem I φ D' := by
    refine isNormalCoordinateSystem_of_coordMetric hD'
      ((h.contMDiffOn.mono (show D' ⊆ D from fun w hw ↦ hw.1)).of_le (by simp)) (fun w hw ↦ ?_)
      (fun w hw ↦ h.coeffE_eq w hw.1) fun w hw a ↦ ?_
    · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank_prod, Module.finrank_self]; exact hdim.symm)).1
          (h.injective_coordVector hw.1 hw.2)
    · have h6 : ((0, a) : ℝ × ℝ) = a • (0, 1) := by ext <;> simp
      rw [h6, coordMetric_smul_right]
      exact mul_eq_zero_of_right _ (h.coeffF_eq w hw.1)
  set F : ℝ → ℝ → M := fun q e ↦ φ (e, q)
  set s : Set ℝ := {e | (e, v) ∈ D'}
  have hs : IsOpen s := hD'.preimage (by fun_prop)
  have hus : u ∈ s := ⟨hz, hG⟩
  have hswap : ContDiff ℝ 3 fun w : ℝ × ℝ ↦ (w.2, w.1) := by fun_prop
  have hJ := isJacobiFieldOn_curveVelocity_fst (I := I) (F := F) (u := v) hs
    (fun e he ↦ (((h.contMDiffAt he.1).of_le (by simp)).comp (v, e) hswap.contMDiff.contMDiffAt))
    (fun e he ↦ by
      have hc : ContinuousAt (fun q : ℝ ↦ (e, q)) v := by fun_prop
      filter_upwards [hc.eventually (hD'.mem_nhds he)] with q hq
      exact ((isGeodesicCurveOn_iff_of_isOpen (hD'.preimage (by fun_prop :
        Continuous fun e : ℝ ↦ (e, q)))).1 (hnormal.isGeodesicCurveOn q)).2 e hq)
  have hV (e : ℝ) (he : e ∈ s) :
      curveVelocity I (fun q ↦ F q e) v = coordVector I φ (e, v) (0, 1) :=
    curveVelocity_snd (h.mdifferentiableAt he.1)
  have hN (e : ℝ) (he : e ∈ s) : curveVelocityWithin I (F v) s e = coordVector I φ (e, v) (1, 0) :=
    (curveVelocityWithin_of_mem_nhds (hs.mem_nhds he)).trans
      (curveVelocity_fst (h.mdifferentiableAt he.1))
  have hnorm (e : ℝ) (he : e ∈ s) :
      ‖curveVelocity I (fun q ↦ F q e) v‖ = √(coeffG I φ (e, v)) :=
    norm_curveVelocity_snd (h.mdifferentiableAt he.1)
  have horth (e : ℝ) (he : e ∈ s) :
      inner ℝ (curveVelocity I (fun q ↦ F q e) v) (curveVelocityWithin I (F v) s e) = (0 : ℝ) :=
    (congrArg₂ (fun a b : TangentSpace I (φ (e, v)) ↦ (inner ℝ a b : ℝ)) (hV e he) (hN e he)).trans
      ((real_inner_comm _ _).trans (h.coeffF_eq _ he.1))
  have hunit : ‖curveVelocityWithin I (F v) s u‖ = 1 :=
    (congrArg norm (hN u hus)).trans (h.norm_coordVector_fst hz)
  have hdim' : Module.finrank ℝ (TangentSpace I (F v u)) = 2 := hdim
  have hVnz (e : ℝ) (he : e ∈ s) : curveVelocity I (fun q ↦ F q e) v ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm e he]
    exact (Real.sqrt_pos.2 (lt_of_le_of_ne (coeffG_nonneg φ _) he.2.symm)).ne'
  have hD : inner ℝ (alongCurveWithin (leviCivitaConnection I M) (F v)
      (fun e ↦ curveVelocity I (fun q ↦ F q e) v) s u) (curveVelocityWithin I (F v) s u) =
        (0 : ℝ) := by
    have h1 : HasDerivWithinAt (fun r ↦ inner ℝ (curveVelocity I (fun q ↦ F q r) v)
        (curveVelocityWithin I (F v) s r)) (0 : ℝ) s u :=
      (hasDerivWithinAt_const u s (0 : ℝ)).congr_of_mem (fun r hr ↦ horth r hr) hus
    have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
    have hγ := hJ.isGeodesicCurveOn
    have h2 := hm.hasDerivWithinAt_inner_alongCurveWithin (hγ.mdifferentiableOn u hus)
      (hJ.differentiableWithinAt_sectionCoord hus)
      (differentiableWithinAt_sectionCoord_curveVelocityWithin _ hγ.uniqueDiffOn hγ.contMDiffOn hus
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F v u)))
    have h3 := (hJ.uniqueDiffOn u hus).eq_deriv s h2 h1
    rwa [← accelerationWithin_def, hγ.accelerationWithin_eq_zero u hus, inner_zero_right,
      add_zero] at h3
  have hli : LinearIndependent ℝ ![curveVelocity I (fun q ↦ F q u) v,
      curveVelocityWithin I (F v) s u] := by
    apply Matrix.det_gram_ne_zero_iff_linearIndependent.mp
    rw [Matrix.real_det_gram_fin_two, horth u hus, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hunit]
    simpa only [one_pow, mul_one, zero_pow two_ne_zero, sub_zero] using
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (hVnz u hus))
  have hkey := (hJ.hasDerivWithinAt_inner_alongCurveWithin_self_div_norm_of_finrank_eq_two hus
    (hVnz u hus) hdim' hunit (horth u hus) hD).hasDerivAt (hs.mem_nhds hus)
  have hK' : (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) (F v u) (curveVelocity I (fun q ↦ F q u) v)
        (curveVelocityWithin I (F v) s u) = K := hK.sectionalCurvature_eq _ _ hli
  rw [hK', hnorm u hus] at hkey
  refine (hkey.congr_deriv (neg_mul _ _)).congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds hus] with e he
  have h4 := (hJ.hasDerivWithinAt_norm he (hVnz e he)).hasDerivAt (hs.mem_nhds he)
  refine HasDerivAt.unique ?_ h4
  refine (h.hasDerivAt_sqrt_coeffG (z := (e, v)) he.1 he.2).congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds he] with e' he' using hnorm e' he'

/-- **The equation of Riccati for the geodesic curvature**: on a surface of Gaussian curvature `K`
the geodesic curvature `k` of the curves of an equidistant family, taken with respect to the
direction in which the curves move, satisfies `k_ε = k² + K`. -/
theorem hasDerivAt_familyCurvature (hdim : Module.finrank ℝ E = 2) (hG : coeffG I φ z ≠ 0) {K : ℝ}
    (hK : (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (φ z) K) :
    HasDerivAt (fun e ↦ familyCurvature I φ (e, z.2)) (familyCurvature I φ z ^ 2 + K) z.1 := by
  have h1 : √(coeffG I φ (z.1, z.2)) ≠ 0 :=
    (Real.sqrt_pos.2 (lt_of_le_of_ne (coeffG_nonneg φ z) hG.symm)).ne'
  have h2 := ((h.hasDerivAt_deriv_sqrt_coeffG hz hdim hG hK).div
    (h.hasDerivAt_sqrt_coeffG hz hG) h1).neg
  refine (h2.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [h.eventually_regular hz hG] with e he
    have h3 : √(coeffG I φ (e, z.2)) ≠ 0 :=
      (Real.sqrt_pos.2 (lt_of_le_of_ne (coeffG_nonneg φ _) he.2.symm)).ne'
    simp only [Pi.neg_apply, Pi.div_apply]
    field_simp
  · change √(coeffG I φ z) ≠ 0 at h1
    change -((-(K * √(coeffG I φ z)) * √(coeffG I φ z) -
      -(familyCurvature I φ z * √(coeffG I φ z)) * -(familyCurvature I φ z * √(coeffG I φ z))) /
        √(coeffG I φ z) ^ 2) = _
    field_simp
    ring

/-- **The normal component of the acceleration**, not divided by the square of the speed: it
satisfies `q_ε = (K - k²) G`. In particular `q_ε = -q² + K` where the curves are parametrized by arc
length. -/
theorem hasDerivAt_inner_acceleration (hdim : Module.finrank ℝ E = 2) (hG : coeffG I φ z ≠ 0)
    {K : ℝ}
    (hK : (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (φ z) K) :
    HasDerivAt (fun e ↦ (inner ℝ (acceleration (leviCivitaConnection I M) (fun t ↦ φ (e, t)) z.2)
        (coordVector I φ (e, z.2) (1, 0)) : ℝ))
      ((K - familyCurvature I φ z ^ 2) * coeffG I φ z) z.1 := by
  refine (((h.hasDerivAt_familyCurvature hz hdim hG hK).mul
    (h.hasDerivAt_coeffG_familyCurvature hz hG)).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [h.eventually_regular hz hG] with e he
    exact h.inner_acceleration_eq_mul (z := (e, z.2)) he.1 he.2
  · change (familyCurvature I φ z ^ 2 + K) * coeffG I φ z +
      familyCurvature I φ z * -(2 * familyCurvature I φ z * coeffG I φ z) = _
    ring

/-- **The curvature in terms of the speed**: if the speed `g = √G` of an equidistant family has the
derivative `g'` near `ε` and `g'` has the derivative `g''` at `ε`, then the Gaussian curvature is
`-g'' / g`. -/
theorem hasSectionalCurvatureAt (hdim : Module.finrank ℝ E = 2) (hG : coeffG I φ z ≠ 0)
    {g' : ℝ → ℝ} {g'' : ℝ}
    (h1 : ∀ᶠ e in 𝓝 z.1, HasDerivAt (fun e ↦ √(coeffG I φ (e, z.2))) (g' e) e)
    (h2 : HasDerivAt g' g'' z.1) :
    (leviCivitaConnection I M).HasSectionalCurvatureAt
      (isMetricCompatible_leviCivitaConnection I) (φ z) (-g'' / √(coeffG I φ z)) := by
  have hK := (leviCivitaConnection I M).hasSectionalCurvatureAt_scalarCurvature_div_two
    (isMetricCompatible_leviCivitaConnection I) (x := φ z) hdim
  convert hK using 1
  have h3 := (h.hasDerivAt_deriv_sqrt_coeffG hz hdim hG hK).congr_of_eventuallyEq (f₁ := g') (by
    filter_upwards [h1, h.eventually_regular hz hG] with e he he'
    exact he.unique (h.hasDerivAt_sqrt_coeffG (z := (e, z.2)) he'.1 he'.2))
  have h4 : √(coeffG I φ z) ≠ 0 :=
    (Real.sqrt_pos.2 (lt_of_le_of_ne (coeffG_nonneg φ z) hG.symm)).ne'
  rw [h2.unique h3]
  field_simp

end IsEquidistantFamily

end TopComb.FermiCoordinates
