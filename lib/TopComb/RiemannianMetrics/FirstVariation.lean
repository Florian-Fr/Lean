module

public import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Length
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration

/-!
# The curvature vector and the first variation of length for an arbitrary parametrization

The curvature vector `S` of a curve is its covariant acceleration with respect to arc length. For a
curve `γ` with any regular parametrization and velocity `T` it is the component of `∇_T T`
orthogonal to `T`, divided by `⟪T, T⟫`.

## Main results

* `inner_acceleration_curveVelocity_eq_zero`: the acceleration of a curve with constant speed is
  orthogonal to the curve.
* `acceleration_eq_of_comp`: the curvature vector in an arbitrary parametrization.
* `hasDerivAt_toReal_pathELength_of_inner_eq_zero`: the first variation of length for a variation
  field orthogonal to the curve, `L' = - ∫ ⟪∇_T T, V⟫ / |T|`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 6.3.2.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace TopComb.RiemannianMetrics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The acceleration of a curve with constant speed is orthogonal to the velocity. -/
theorem inner_acceleration_curveVelocity_eq_zero {γ : ℝ → M} {t c : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t) (hc : ∀ᶠ s in 𝓝 t, ‖curveVelocity I γ s‖ = c) :
    inner ℝ (acceleration (leviCivitaConnection I M) γ t) (curveVelocity I γ t) = (0 : ℝ) := by
  have h1 := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).hasDerivAt_inner_alongCurve
    (hγ.mdifferentiableAt two_ne_zero) hγ.differentiableAt_sectionCoord_curveVelocity
    hγ.differentiableAt_sectionCoord_curveVelocity
  have h2 : (fun s ↦ (inner ℝ (curveVelocity I γ s) (curveVelocity I γ s) : ℝ)) =ᶠ[𝓝 t]
      fun _ ↦ c ^ 2 := hc.mono fun s hs ↦ by simp only [real_inner_self_eq_norm_sq, hs]
  have h3 := h1.unique ((hasDerivAt_const t (c ^ 2)).congr_of_eventuallyEq h2)
  rw [real_inner_comm (alongCurve _ γ _ t)] at h3
  rw [acceleration_def]
  linarith

/-- **The curvature vector in an arbitrary parametrization.** Let `γ = σ ∘ s`, where `σ` has unit
speed, and let `T` be the velocity of `γ`. The acceleration of `σ` is the component of the
acceleration of `γ` orthogonal to `T`, divided by `⟪T, T⟫`. -/
theorem acceleration_eq_of_comp {σ : ℝ → M} {s : ℝ → ℝ} {t : ℝ} (hs : ContDiffAt ℝ 2 s t)
    (hs' : deriv s t ≠ 0) (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 σ (s t))
    (h1 : ∀ᶠ r in 𝓝 (s t), ‖curveVelocity I σ r‖ = 1) :
    acceleration (leviCivitaConnection I M) σ (s t) =
      (‖curveVelocity I (σ ∘ s) t‖ ^ 2)⁻¹ • (acceleration (leviCivitaConnection I M) (σ ∘ s) t -
        (inner ℝ (acceleration (leviCivitaConnection I M) (σ ∘ s) t) (curveVelocity I (σ ∘ s) t) /
          ‖curveVelocity I (σ ∘ s) t‖ ^ 2) • curveVelocity I (σ ∘ s) t) := by
  have hs1 : ∀ᶠ r in 𝓝 t, DifferentiableAt ℝ s r :=
    (hs.eventually (by simp)).mono fun r hr ↦ hr.differentiableAt two_ne_zero
  have hs2 : DifferentiableAt ℝ (deriv s) t := by
    have := hs.derivWithin (m := 1) (n := 2) (by norm_num)
    exact this.differentiableAt one_ne_zero
  have hσ1 : ∀ᶠ r in 𝓝 (s t), MDifferentiableAt 𝓘(ℝ, ℝ) I σ r :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hσ).mono
      fun r hr ↦ hr.mdifferentiableAt two_ne_zero
  have ha := acceleration_comp (leviCivitaConnection I M) (γ := σ) hs1 hs2 hσ1
    hσ.differentiableAt_sectionCoord_curveVelocity
  have hv : curveVelocity I (σ ∘ s) t = deriv s t • curveVelocity I σ (s t) :=
    curveVelocity_comp hs1.self_of_nhds.hasDerivAt hσ1.self_of_nhds
  have h2 := inner_acceleration_curveVelocity_eq_zero hσ h1
  have h3 : ‖curveVelocity I (σ ∘ s) t‖ ^ 2 = deriv s t ^ 2 := by
    rw [hv, norm_smul, h1.self_of_nhds, mul_one, Real.norm_eq_abs, sq_abs]
  have h4 : inner ℝ (curveVelocity I σ (s t)) (curveVelocity I σ (s t)) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, h1.self_of_nhds, one_pow]
  have h5 : inner ℝ (acceleration (leviCivitaConnection I M) (σ ∘ s) t)
      (curveVelocity I (σ ∘ s) t) = deriv (deriv s) t * deriv s t := by
    rw [ha, hv]
    refine (inner_add_left (𝕜 := ℝ) _ _ _).trans ?_
    simp only [real_inner_smul_left, real_inner_smul_right, h2, h4]
    ring
  rw [h3, h5, hv, ha]
  have h6 : (deriv (deriv s) t * deriv s t / deriv s t ^ 2) • deriv s t •
      curveVelocity I σ (s t) = deriv (deriv s) t • curveVelocity I σ (s t) := by
    rw [smul_smul]; congr 1; field_simp
  rw [h6]
  refine Eq.symm ((congrArg _ (add_sub_cancel_left _ _)).trans ?_)
  rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hs'), one_smul]

/-- **The first variation of length for a variation orthogonal to the curve**, in an arbitrary
regular parametrization: `L' = - ∫ ⟪V, ∇_T T⟫ / |T|`. -/
theorem hasDerivAt_toReal_pathELength_of_inner_eq_zero {F : ℝ → ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hγ : ∀ t ∈ Icc a b, curveVelocity I (F 0) t ≠ 0)
    (hV : ∀ t ∈ Ioo a b, inner ℝ (variationField I F t) (curveVelocity I (F 0) t) = (0 : ℝ)) :
    HasDerivAt (fun s ↦ (pathELength I (F s) a b).toReal)
      (-∫ t in a..b, inner ℝ (variationField I F t)
        (acceleration (leviCivitaConnection I M) (F 0) t) / ‖curveVelocity I (F 0) t‖) 0 := by
  refine (hasDerivAt_toReal_pathELength_of_curveVelocity_ne_zero hab hF hγ).congr_deriv ?_
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
  rw [uIoo_of_le hab] at ht
  have h1 := hasDerivAt_inner_variationField_curveVelocity (hF t (Ioo_subset_Icc_self ht))
  have h2 := h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (mem_of_superset (isOpen_Ioo.mem_nhds ht) hV))
  rw [← neg_div]
  congr 1
  linarith

end TopComb.RiemannianMetrics
