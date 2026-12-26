module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
public import TopComb.FermiCoordinates.TurningTangents
import MetricGeometry.Chapter6.Section3Geodesics
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature.Euclidean

/-!
# Chapter 6, Section 3: curves in Euclidean spaces

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Exercise 6.3.6, p. 224.

The curvature vector `S = ∇_T T` of a curve in `ℝⁿ` parametrized by arc length is `γ''`. For plane
curves it is `k N` with the signed curvature `k`, which is `geodesicCurvature` with respect to the
unit normal field `N`. Closed plane curves are curves in `ℂ` with the normal `N = i γ' / ‖γ'‖`,
`TopComb.FermiCoordinates.leftNormal`; for a curve that goes around its inside counterclockwise
this is the inward normal. The orientation of a simple closed curve is the number `jordanSign` from
the Jordan curve theorem, which is `1` for the counterclockwise orientation and `-1` otherwise.
-/

public section

open Bundle CovariantDerivative Filter Manifold Set TauCeti TauCeti.Contour TauCeti.Manifold
open TopComb.FermiCoordinates
open scoped ContDiff Manifold Topology

namespace MetricGeometry

section Space

variable {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}

/-- **Exercise 6.3.6, the curvature vector** (p. 224): for a curve in `ℝⁿ` parametrized by arc
length the vector `S = ∇_T T` is the second derivative `γ''`, the curvature vector of the classical
theory. It is orthogonal to `T`. -/
theorem exercise_6_3_6_curvature_vector (hγ : ContDiffAt ℝ 2 γ t)
    (h1 : ∀ᶠ s in 𝓝 t, ‖deriv γ s‖ = 1) :
    alongCurve (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) γ
        (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) γ) t = deriv (deriv γ) t ∧
      inner ℝ (deriv (deriv γ) t) (deriv γ t) = 0 := by
  refine ⟨(acceleration_def _ _ _).symm.trans (acceleration_model_space hγ), ?_⟩
  have h2 : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have h3 := h2.inner ℝ h2
  have h4 : (fun s ↦ inner ℝ (deriv γ s) (deriv γ s)) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
    h1.mono fun s hs ↦ by simp only [real_inner_self_eq_norm_sq, hs, one_pow]
  have h5 := h3.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq h4)
  rw [real_inner_comm] at h5
  linarith

/-- **Exercise 6.3.6, the curvature in an arbitrary parametrization** (p. 224): the square of the
length of the curvature vector `S = ‖γ'‖⁻² (γ'' - (⟪γ'', γ'⟫ / ‖γ'‖²) γ')` of Exercise 6.3.5 is
`(‖γ'‖² ‖γ''‖² - ⟪γ', γ''⟫²) / ‖γ'‖⁶`. For curves in `ℝ³` this is the classical formula
`|γ' × γ''| / |γ'|³` for the curvature. -/
theorem exercise_6_3_6_curvature (h : deriv γ t ≠ 0) :
    ‖(‖deriv γ t‖ ^ 2)⁻¹ • (deriv (deriv γ) t -
        (inner ℝ (deriv (deriv γ) t) (deriv γ t) / ‖deriv γ t‖ ^ 2) • deriv γ t)‖ ^ 2 =
      (‖deriv γ t‖ ^ 2 * ‖deriv (deriv γ) t‖ ^ 2 - inner ℝ (deriv γ t) (deriv (deriv γ) t) ^ 2) /
        ‖deriv γ t‖ ^ 6 := by
  have h1 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.2 h
  rw [norm_smul, mul_pow, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, norm_inv,
    norm_pow, norm_norm, Real.norm_eq_abs, sq_abs, real_inner_comm (deriv γ t)]
  field_simp
  ring

/-- **Exercise 6.3.6, the first variation** (p. 224): for a family of curves in `ℝⁿ`, where
`F 0` is parametrized by arc length, the first variation of the length is
`⟪V, T⟫ |ᵇₐ - ∫ ⟪V, γ''⟫ dt`. -/
theorem exercise_6_3_6_first_variation {F : ℝ → ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hab : a ≤ b) (hF : ∀ t ∈ Icc a b, ContDiffAt ℝ 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t))
    (hT : ∀ t ∈ Icc a b, ‖deriv (F 0) t‖ = 1) :
    HasDerivAt (fun ε : ℝ ↦
        (pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (F ε) a b).toReal)
      (inner ℝ (deriv (fun ε ↦ F ε b) 0) (deriv (F 0) b) -
        inner ℝ (deriv (fun ε ↦ F ε a) 0) (deriv (F 0) a) -
        ∫ t in a..b, inner ℝ (deriv (fun ε ↦ F ε t) 0) (deriv (deriv (F 0)) t)) 0 := by
  have h1 := first_variation_formula (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) hab
    (fun t ht ↦ (hF t ht).contMDiffAt) fun t ht ↦ by
      rw [norm_tangentSpace_vectorSpace, curveVelocity_eq_deriv]; exact hT t ht
  refine h1.congr_deriv ?_
  have h2 (t : ℝ) (ht : t ∈ Icc a b) : ContDiffAt ℝ 2 (F 0) t :=
    (hF t ht).comp t (contDiffAt_const.prodMk contDiffAt_id)
  have h3 : ∫ t in a..b, inner ℝ (deriv (fun ε ↦ F ε t) 0) (deriv (deriv (F 0)) t) =
      ∫ t in a..b, inner ℝ (variationField 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F t)
        (alongCurve (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
          (F 0) (curveVelocity 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (F 0)) t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    have h4 := (acceleration_def (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))) (F 0) t).symm.trans (acceleration_model_space (h2 t ht))
    simp only [variationField_def, h4, curveVelocity_eq_deriv]
    rfl
  rw [h3]
  simp only [variationField_def, curveVelocity_eq_deriv]
  rfl

end Space

section Plane

variable {γ : ℝ → ℂ} {L : ℝ}

/-- **Exercise 6.3.6, plane curves** (p. 224): for a plane curve parametrized by arc length,
`S = γ'' = k N` and `N' = -k γ'`, where `N` is the normal `i γ'` and `k` is the signed curvature. -/
theorem exercise_6_3_6_plane (hγ : ContDiff ℝ ∞ γ) (h1 : ∀ t, ‖deriv γ t‖ = 1) (t : ℝ) :
    leftNormal γ t = Complex.I * deriv γ t ∧
      deriv (deriv γ) t =
        geodesicCurvature (I := 𝓘(ℝ, ℂ)) γ (leftNormal γ) t • leftNormal γ t ∧
      deriv (leftNormal γ) t =
        -(geodesicCurvature (I := 𝓘(ℝ, ℂ)) γ (leftNormal γ) t • deriv γ t) := by
  have h0 (s : ℝ) : deriv γ s ≠ 0 := norm_ne_zero_iff.1 (by rw [h1 s]; exact one_ne_zero)
  have h2 (s : ℝ) : leftNormal γ s = Complex.I * deriv γ s := by
    rw [leftNormal_def, h1 s, inv_one, one_smul]
  have h3 := ((isCurveWithNormal_leftNormal hγ h0).hasDerivAt_normal
    Complex.finrank_real_complex (mem_univ t)).deriv
  refine ⟨h2 t, ?_, h3⟩
  have h4 : deriv (leftNormal γ) t = Complex.I * deriv (deriv γ) t := by
    rw [funext h2]
    exact deriv_const_mul _
      (((contDiff_infty_iff_deriv.1 hγ).2.differentiable (by simp)) t)
  rw [h4] at h3
  rw [h2]
  have h5 := congrArg (fun z ↦ -Complex.I * z) h3
  simp only [Complex.real_smul] at h5 ⊢
  linear_combination h5 + (deriv (deriv γ) t) * Complex.I_mul_I

/-- **Exercise 6.3.6, the signed curvature** (p. 224) of a plane curve `γ = x + i y` in an arbitrary
parametrization is `(x' y'' - y' x'') / |γ'|³`. -/
theorem exercise_6_3_6_signed_curvature (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ t, deriv γ t ≠ 0) (t : ℝ) :
    geodesicCurvature (I := 𝓘(ℝ, ℂ)) γ (leftNormal γ) t =
      ((deriv γ t).re * (deriv (deriv γ) t).im - (deriv γ t).im * (deriv (deriv γ) t).re) /
        ‖deriv γ t‖ ^ 3 := by
  have h1 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.2 (h0 t)
  have h2 := geodesicCurvature_leftNormal_mul hγ h0 t
  rw [Complex.mul_im, Complex.inv_re, Complex.inv_im, ← Complex.sq_norm] at h2
  rw [eq_div_iff (pow_ne_zero 3 h1)]
  calc _ = geodesicCurvature (I := 𝓘(ℝ, ℂ)) γ (leftNormal γ) t * ‖deriv γ t‖ *
        ‖deriv γ t‖ ^ 2 := by ring
    _ = _ := by rw [h2]; field_simp; ring

/-- **Exercise 6.3.6, equidistants** (p. 224): let `γ` be a closed regular plane curve with the
period `L`. As long as `ε k ≤ 1`, the length of the equidistant curve `γ + ε N` is a linear function
of `ε`: it is the length of `γ` minus `2 π n ε` with an integer `n` that depends only on `γ`. -/
theorem exercise_6_3_6_closed (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ t, deriv γ t ≠ 0) (hL : 0 < L)
    (hper : Function.Periodic γ L) :
    ∃ n : ℤ, ∀ ε : ℝ,
      (∀ t ∈ Icc 0 L, ε * geodesicCurvature (I := 𝓘(ℝ, ℂ)) γ (leftNormal γ) t ≤ 1) →
        ∫ t in (0)..L, ‖deriv (fun s ↦ γ s + ε • leftNormal γ s) t‖ =
          (∫ t in (0)..L, ‖deriv γ t‖) - 2 * Real.pi * n * ε := by
  have hd : deriv γ 0 = deriv γ L := by
    have h1 : (fun s ↦ γ (s + L)) = γ := funext hper
    have h2 := deriv_comp_add_const γ L 0
    rwa [h1, zero_add] at h2
  obtain ⟨n, hn⟩ := exists_int_integral_geodesicCurvature_eq hγ h0 hd
  refine ⟨n, fun ε hε ↦ ?_⟩
  rw [(isCurveWithNormal_leftNormal hγ h0).integral_norm_deriv_equidistant
    Complex.finrank_real_complex hL.le (subset_univ _) hε, hn]
  ring

/-- **Exercise 6.3.6, simple closed curves** (p. 224): let `γ` be a regular simple closed plane
curve with the period `L`, and let `N` be the unit normal that points into the inside, which is
`σ i γ' / |γ'|` with the orientation `σ = ±1` of the curve. As long as `ε k ≤ 1`, where `k` is the
curvature with respect to `N`, the equidistant `γ + ε N` has the length `ℓ - 2 π ε`, where `ℓ` is
the length of `γ`. The inside is `filledHull` of the curve without the curve. -/
theorem exercise_6_3_6_simple_closed (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ t, deriv γ t ≠ 0) (hL : 0 < L)
    (hper : Function.Periodic γ L) (hinj : InjOn γ (Ico 0 L)) :
    (∀ t ∈ Ioo 0 L, ∀ᶠ ε : ℝ in 𝓝[>] 0, γ t + (ε * jordanSign γ 0 L) • leftNormal γ t ∈
        filledHull (γ '' uIcc 0 L) \ (γ '' uIcc 0 L)) ∧
      ∀ ε : ℝ, (∀ t ∈ Icc 0 L, ε * jordanSign γ 0 L *
          geodesicCurvature (I := 𝓘(ℝ, ℂ)) γ (leftNormal γ) t ≤ 1) →
        ∫ t in (0)..L, ‖deriv (fun s ↦ γ s + (ε * jordanSign γ 0 L) • leftNormal γ s) t‖ =
          (∫ t in (0)..L, ‖deriv γ t‖) - 2 * Real.pi * ε :=
  ⟨fun _ ht ↦ (eventually_mem_filledHull_leftNormal hγ h0 hper hinj ht).mono fun _ h ↦ h.1,
    fun _ hε ↦ integral_norm_deriv_equidistant_leftNormal hγ h0 hL hper hinj hε⟩

end Plane

end MetricGeometry
