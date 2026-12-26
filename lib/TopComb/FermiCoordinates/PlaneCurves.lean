module

public import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature.Euclidean
public import TauCeti.Analysis.Contour.Winding.Number.Basic
public import TopComb.FermiCoordinates.EquidistantFamilies
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.TwoDim
import TauCeti.Analysis.Contour.Winding.Integer
import TopComb.RiemannianMetrics.EuclideanCoordinates

/-!
# Equidistants of a plane curve

Let `γ` be a regular curve in a Euclidean plane with a smooth unit normal field `N`
(`IsCurveWithNormal γ N S`, with parameters in the open set `S`), and let
`k = ⟪γ'', N⟫ / ‖γ'‖²` be its curvature with respect to `N`; this is
`TauCeti.Manifold.geodesicCurvature`. The equidistant curves are `γ_ε = γ + ε N`.

## Main results

* `IsCurveWithNormal.hasDerivAt_normal`: `N' = -k γ'`.
* `IsCurveWithNormal.hasDerivAt_equidistant`: `γ_ε' = (1 - ε k) γ'`.
* `IsCurveWithNormal.isEquidistantFamily`: the curves `γ_ε` form an equidistant family.
* `IsCurveWithNormal.deriv_equidistant_eq_zero_iff`: **focal points**. The curve `γ_ε` is singular
  at `t` exactly when `ε k(t) = 1`, that is, at the point `γ(t) + (1 / k(t)) N(t)`.
* `IsCurveWithNormal.familyCurvature_eq`: the curvature of `γ_ε` is `k / (1 - ε k)`; its absolute
  value tends to infinity at the focal point (`IsCurveWithNormal.tendsto_abs_familyCurvature`).
* `IsCurveWithNormal.integral_norm_deriv_equidistant`: the length of `γ_ε` is the length of `γ`
  minus `ε` times the integral of `k` with respect to the length, as long as `ε k ≤ 1`.
* `exists_int_integral_geodesicCurvature_eq`: for a closed curve in `ℂ` this integral is `2 π n`
  with an integer `n`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Exercises 6.3.6 and
  6.4.11.
-/

public section

open Filter Manifold Set TauCeti TauCeti.Manifold
open TopComb.RiemannianMetrics
open scoped ContDiff Manifold Topology InnerProductSpace

noncomputable section

namespace TopComb.FermiCoordinates

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {γ N : ℝ → F} {S : Set ℝ}
  {t e : ℝ}

/-- A regular smooth curve `γ`, with parameters in the open set `S`, and a smooth unit normal field
`N` along it. -/
structure IsCurveWithNormal (γ N : ℝ → F) (S : Set ℝ) : Prop where
  /-- The set of parameters is open. -/
  isOpen : IsOpen S
  /-- The curve is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ γ S
  /-- The curve is regular. -/
  deriv_ne_zero (t : ℝ) (ht : t ∈ S) : deriv γ t ≠ 0
  /-- The normal field is smooth. -/
  contDiffOn_normal : ContDiffOn ℝ ∞ N S
  /-- The normal field consists of unit vectors. -/
  norm_normal (t : ℝ) (ht : t ∈ S) : ‖N t‖ = 1
  /-- The normal field is orthogonal to the velocity. -/
  inner_normal (t : ℝ) (ht : t ∈ S) : ⟪N t, deriv γ t⟫_ℝ = 0

namespace IsCurveWithNormal

variable [FiniteDimensional ℝ F] (h : IsCurveWithNormal γ N S)
  (hdim : Module.finrank ℝ F = 2) (ht : t ∈ S)
include h hdim ht

/-- **The derivative of the unit normal field** is `-k γ'`. -/
theorem hasDerivAt_normal :
    HasDerivAt N (-(geodesicCurvature (I := 𝓘(ℝ, F)) γ N t • deriv γ t)) t := by
  have : Fact (Module.finrank ℝ F = 2) := ⟨hdim⟩
  have hn := h.isOpen.mem_nhds ht
  have hγ : ContDiffAt ℝ ∞ γ t := h.contDiffOn.contDiffAt hn
  have hN : HasDerivAt N (deriv N t) t :=
    ((h.contDiffOn_normal.contDiffAt hn).differentiableAt (by simp)).hasDerivAt
  have hγ' : HasDerivAt (deriv γ) (deriv (deriv γ) t) t :=
    ((hγ.derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero).hasDerivAt
  have h1 : ⟪N t, deriv N t⟫_ℝ + ⟪deriv N t, N t⟫_ℝ = 0 := by
    refine (hN.inner ℝ hN).unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hn] with s hs
    rw [real_inner_self_eq_norm_sq, h.norm_normal s hs, one_pow]
  have h2 : ⟪N t, deriv (deriv γ) t⟫_ℝ + ⟪deriv N t, deriv γ t⟫_ℝ = 0 := by
    refine (hN.inner ℝ hγ').unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hn] with s hs using h.inner_normal s hs
  have h0 : N t ≠ 0 := norm_ne_zero_iff.1 (by rw [h.norm_normal t ht]; exact one_ne_zero)
  have h3 : ⟪N t, deriv N t⟫_ℝ = 0 := by linarith [real_inner_comm (N t) (deriv N t)]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero h0 (h.deriv_ne_zero t ht)
      h3 (h.inner_normal t ht))
  convert hN using 1
  have h4 : ‖deriv γ t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (h.deriv_ne_zero t ht))
  rw [geodesicCurvature_model_space (hγ.of_le (by simp)), ← hc, ← neg_smul]
  rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq] at h2
  congr 1
  rw [real_inner_comm, ← neg_div, div_eq_iff h4]
  linarith

/-- **The velocity of the equidistant curve** `γ + ε N` is `(1 - ε k) γ'`. -/
theorem hasDerivAt_equidistant (e : ℝ) : HasDerivAt (fun s ↦ γ s + e • N s)
    ((1 - e * geodesicCurvature (I := 𝓘(ℝ, F)) γ N t) • deriv γ t) t := by
  have h1 : HasDerivAt γ (deriv γ t) t :=
    ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  refine (h1.add ((h.hasDerivAt_normal hdim ht).const_smul e)).congr_deriv ?_
  module

/-- The speed of the equidistant curve. -/
theorem norm_deriv_equidistant (e : ℝ) : ‖deriv (fun s ↦ γ s + e • N s) t‖ =
    |1 - e * geodesicCurvature (I := 𝓘(ℝ, F)) γ N t| * ‖deriv γ t‖ := by
  rw [(h.hasDerivAt_equidistant hdim ht e).deriv, norm_smul, Real.norm_eq_abs]

/-- **Focal points**: the equidistant curve `γ + ε N` is singular at `t` if and only if
`ε k(t) = 1`. -/
theorem deriv_equidistant_eq_zero_iff : deriv (fun s ↦ γ s + e • N s) t = 0 ↔
    e * geodesicCurvature (I := 𝓘(ℝ, F)) γ N t = 1 := by
  rw [(h.hasDerivAt_equidistant hdim ht e).deriv, smul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]
  exact or_iff_left (h.deriv_ne_zero t ht)

/-- **The curve of the focal points**: a point `x` is the singular point at the parameter `t` of
some equidistant curve if and only if `k(t) ≠ 0` and `x = γ(t) + (1 / k(t)) N(t)`. -/
theorem exists_deriv_equidistant_eq_zero_iff {x : F} :
    (∃ e : ℝ, x = γ t + e • N t ∧ deriv (fun s ↦ γ s + e • N s) t = 0) ↔
      geodesicCurvature (I := 𝓘(ℝ, F)) γ N t ≠ 0 ∧
        x = γ t + (1 / geodesicCurvature (I := 𝓘(ℝ, F)) γ N t) • N t := by
  constructor
  · rintro ⟨e, rfl, he⟩
    rw [h.deriv_equidistant_eq_zero_iff hdim ht] at he
    have h1 := right_ne_zero_of_mul_eq_one he
    exact ⟨h1, by rw [eq_div_of_mul_eq h1 he]⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨_, rfl, (h.deriv_equidistant_eq_zero_iff hdim ht).2 (one_div_mul_cancel h1)⟩

omit [FiniteDimensional ℝ F] hdim ht in
/-- The equidistant curves depend smoothly on both variables. -/
theorem contDiffOn_equidistant :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ γ z.2 + z.1 • N z.2) (univ ×ˢ S) :=
  (h.contDiffOn.comp contDiffOn_snd mapsTo_snd_prod).add
    (contDiffOn_fst.smul (h.contDiffOn_normal.comp contDiffOn_snd mapsTo_snd_prod))

private theorem coeffs_equidistant (e : ℝ) :
    coeffE 𝓘(ℝ, F) (fun z : ℝ × ℝ ↦ γ z.2 + z.1 • N z.2) (e, t) = 1 ∧
      coeffF 𝓘(ℝ, F) (fun z : ℝ × ℝ ↦ γ z.2 + z.1 • N z.2) (e, t) = 0 ∧
        coeffG 𝓘(ℝ, F) (fun z : ℝ × ℝ ↦ γ z.2 + z.1 • N z.2) (e, t) =
          ((1 - e * geodesicCurvature (I := 𝓘(ℝ, F)) γ N t) * ‖deriv γ t‖) ^ 2 := by
  have h1 : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ γ z.2 + z.1 • N z.2) (e, t) :=
    (h.contDiffOn_equidistant.contDiffAt
      ((isOpen_univ.prod h.isOpen).mem_nhds ⟨mem_univ _, ht⟩)).differentiableAt (by simp)
  have h2 : HasDerivAt (fun x : ℝ ↦ γ t + x • N t) (N t) e :=
    (((hasDerivAt_id e).smul_const (N t)).const_add (γ t)).congr_deriv (one_smul ℝ _)
  obtain ⟨hE, hF, hG⟩ := coeffs_vectorSpace (z := (e, t)) h1 h2 (h.hasDerivAt_equidistant hdim ht e)
  refine ⟨?_, ?_, ?_⟩
  · rw [hE, real_inner_self_eq_norm_sq, h.norm_normal t ht, one_pow]
  · rw [hF, real_inner_smul_right, h.inner_normal t ht, mul_zero]
  · rw [hG, real_inner_self_eq_norm_sq, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]

omit ht in
/-- **The equidistants of a plane curve form an equidistant family.** -/
theorem isEquidistantFamily :
    IsEquidistantFamily 𝓘(ℝ, F) (fun z : ℝ × ℝ ↦ γ z.2 + z.1 • N z.2) (univ ×ˢ S) where
  isOpen := isOpen_univ.prod h.isOpen
  contMDiffOn := h.contDiffOn_equidistant.contMDiffOn
  coeffE_eq z hz := (h.coeffs_equidistant hdim hz.2 z.1).1
  coeffF_eq z hz := (h.coeffs_equidistant hdim hz.2 z.1).2.1

/-- The metric coefficient `G = (1 - ε k)² ‖γ'‖²` of the equidistant family. -/
theorem coeffG_equidistant (e : ℝ) :
    coeffG 𝓘(ℝ, F) (fun z : ℝ × ℝ ↦ γ z.2 + z.1 • N z.2) (e, t) =
      ((1 - e * geodesicCurvature (I := 𝓘(ℝ, F)) γ N t) * ‖deriv γ t‖) ^ 2 :=
  (h.coeffs_equidistant hdim ht e).2.2

/-- **The curvature of the equidistant curves** is `k / (1 - ε k)`. -/
theorem familyCurvature_eq (e : ℝ) :
    familyCurvature 𝓘(ℝ, F) (fun z : ℝ × ℝ ↦ γ z.2 + z.1 • N z.2) (e, t) =
      geodesicCurvature (I := 𝓘(ℝ, F)) γ N t /
        (1 - e * geodesicCurvature (I := 𝓘(ℝ, F)) γ N t) := by
  set k := geodesicCurvature (I := 𝓘(ℝ, F)) γ N t
  have hF := h.isEquidistantFamily hdim
  have h1 := hF.hasDerivAt_coeffG (z := (e, t)) ⟨mem_univ _, ht⟩
  have h2 : HasDerivAt (fun s ↦ ((1 - s * k) * ‖deriv γ t‖) ^ 2)
      (-(2 * k * (1 - e * k) * ‖deriv γ t‖ ^ 2)) e := by
    refine (((((hasDerivAt_id e).mul_const k).const_sub 1).mul_const ‖deriv γ t‖).pow 2).congr_deriv
      ?_
    simp
    ring
  have h3 := h1.unique (h2.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ h.coeffG_equidistant hdim ht s))
  have h4 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.2 (h.deriv_ne_zero t ht)
  rw [hF.familyCurvature_eq ⟨mem_univ _, ht⟩, h3, h.coeffG_equidistant hdim ht]
  change -(-(2 * k * (1 - e * k) * ‖deriv γ t‖ ^ 2) / (2 * ((1 - e * k) * ‖deriv γ t‖) ^ 2)) = _
  rcases eq_or_ne (1 - e * k) 0 with h5 | h5
  · simp [h5]
  · field_simp

/-- **The curvature is infinite at a focal point**: the absolute value of the curvature of the
equidistant curve at `t` tends to infinity for `ε → 1 / k(t)`. -/
theorem tendsto_abs_familyCurvature (hk : geodesicCurvature (I := 𝓘(ℝ, F)) γ N t ≠ 0) :
    Tendsto (fun e ↦ |familyCurvature 𝓘(ℝ, F) (fun z : ℝ × ℝ ↦ γ z.2 + z.1 • N z.2) (e, t)|)
      (𝓝[≠] (1 / geodesicCurvature (I := 𝓘(ℝ, F)) γ N t)) atTop := by
  set k := geodesicCurvature (I := 𝓘(ℝ, F)) γ N t
  have h1 : Tendsto (fun e ↦ 1 - e * k) (𝓝[≠] (1 / k)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Continuous fun e ↦ 1 - e * k := by fun_prop
      have h3 := h2.tendsto (1 / k)
      rw [one_div_mul_cancel hk, sub_self] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e he h0
      exact he (eq_div_of_mul_eq hk (sub_eq_zero.1 h0).symm)
  have h4 := (tendsto_norm_inv_nhdsNE_zero_atTop.comp h1).const_mul_atTop (abs_pos.2 hk)
  refine h4.congr fun e ↦ ?_
  rw [h.familyCurvature_eq hdim ht, div_eq_mul_inv, abs_mul]
  rfl

omit hdim ht in
/-- The curvature is a continuous function of the parameter. -/
theorem continuousOn_geodesicCurvature :
    ContinuousOn (geodesicCurvature (I := 𝓘(ℝ, F)) γ N) S := by
  have h1 : ContDiffOn ℝ ∞ (deriv γ) S := h.contDiffOn.deriv_of_isOpen h.isOpen (by simp)
  have h2 : ContDiffOn ℝ ∞ (deriv (deriv γ)) S := h1.deriv_of_isOpen h.isOpen (by simp)
  refine ((h2.continuousOn.inner h.contDiffOn_normal.continuousOn).div
    (h1.continuousOn.norm.pow 2) fun t ht ↦ pow_ne_zero 2
      (norm_ne_zero_iff.2 (h.deriv_ne_zero t ht))).congr fun t ht ↦ ?_
  exact geodesicCurvature_model_space
    ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds ht)).of_le (by simp)) N

omit ht in
/-- **The length of the equidistant curves of a plane curve**: as long as `ε k ≤ 1`, the length of
`γ + ε N` is the length of `γ` minus `ε` times the integral of the curvature with respect to the
length. -/
theorem integral_norm_deriv_equidistant {a b : ℝ} (hab : a ≤ b) (hS : Icc a b ⊆ S)
    (he : ∀ t ∈ Icc a b, e * geodesicCurvature (I := 𝓘(ℝ, F)) γ N t ≤ 1) :
    ∫ t in a..b, ‖deriv (fun s ↦ γ s + e • N s) t‖ = (∫ t in a..b, ‖deriv γ t‖) -
      e * ∫ t in a..b, geodesicCurvature (I := 𝓘(ℝ, F)) γ N t * ‖deriv γ t‖ := by
  have h1 : ContinuousOn (fun t ↦ ‖deriv γ t‖) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact ((h.contDiffOn.continuousOn_deriv_of_isOpen h.isOpen (by simp)).mono hS).norm
  have h2 : ContinuousOn (geodesicCurvature (I := 𝓘(ℝ, F)) γ N) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact h.continuousOn_geodesicCurvature.mono hS
  have h3 : IntervalIntegrable
      (fun t ↦ e * (geodesicCurvature (I := 𝓘(ℝ, F)) γ N t * ‖deriv γ t‖))
      MeasureTheory.volume a b := (h2.mul h1).intervalIntegrable.const_mul e
  have h4 := intervalIntegral.integral_sub h1.intervalIntegrable h3
  rw [intervalIntegral.integral_const_mul] at h4
  refine Eq.trans ?_ h4
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  rw [h.norm_deriv_equidistant hdim (hS ht), abs_of_nonneg (sub_nonneg.2 (he t ht))]
  ring

end IsCurveWithNormal

/-! ### Closed curves in the complex plane -/

section Complex

variable {γ : ℝ → ℂ} {L : ℝ}

/-- The unit normal field `i γ' / ‖γ'‖` of a curve in `ℂ`. For a curve that goes around a region
counterclockwise it points into the region. -/
def leftNormal (γ : ℝ → ℂ) (t : ℝ) : ℂ := ‖deriv γ t‖⁻¹ • (Complex.I * deriv γ t)

/-- The formula for the left normal. -/
theorem leftNormal_def (γ : ℝ → ℂ) (t : ℝ) :
    leftNormal γ t = ‖deriv γ t‖⁻¹ • (Complex.I * deriv γ t) := by rfl

/-- A regular curve in `ℂ` with the normal field `i γ' / ‖γ'‖`. -/
theorem isCurveWithNormal_leftNormal (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ t, deriv γ t ≠ 0) :
    IsCurveWithNormal γ (leftNormal γ) univ where
  isOpen := isOpen_univ
  contDiffOn := hγ.contDiffOn
  deriv_ne_zero t _ := h0 t
  contDiffOn_normal := by
    have h1 : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
    exact (((h1.norm ℝ h0).inv fun t ↦ norm_ne_zero_iff.2 (h0 t)).smul
      (contDiff_const.mul h1)).contDiffOn
  norm_normal t _ := by
    rw [leftNormal, norm_smul, norm_inv, norm_norm, norm_mul, Complex.norm_I, one_mul,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 t))]
  inner_normal t _ := by
    rw [leftNormal, real_inner_smul_left, Complex.inner]
    simp [Complex.mul_re, mul_comm]

/-- The curvature with respect to the left normal, multiplied by the speed, is the imaginary part
of `γ'' / γ'`. -/
theorem geodesicCurvature_leftNormal_mul (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ t, deriv γ t ≠ 0) (t : ℝ) :
    geodesicCurvature (I := 𝓘(ℝ, ℂ)) γ (leftNormal γ) t * ‖deriv γ t‖ =
      ((deriv γ t)⁻¹ * deriv (deriv γ) t).im := by
  have h1 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.2 (h0 t)
  have h2 := geodesicCurvature_model_space (hγ.contDiffAt.of_le (by simp)) (leftNormal γ) (t := t)
  have h3 : Complex.normSq (deriv γ t) ≠ 0 := Complex.normSq_eq_zero.not.2 (h0 t)
  rw [h2, leftNormal, real_inner_smul_right, Complex.inner]
  have h4 : ‖deriv γ t‖ ^ 2 = Complex.normSq (deriv γ t) := Complex.sq_norm _
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
    Complex.I_im, Complex.inv_re, Complex.inv_im]
  rw [h4]
  field_simp
  ring

/-- **The total curvature of a plane curve** is `2 π` times the winding number of its velocity
around the origin. Here the curvature is taken with respect to the left normal and integrated with
respect to the length. -/
theorem integral_geodesicCurvature_eq_windingNumber (hγ : ContDiff ℝ ∞ γ)
    (h0 : ∀ t, deriv γ t ≠ 0) :
    ∫ t in (0)..L, geodesicCurvature (I := 𝓘(ℝ, ℂ)) γ (leftNormal γ) t * ‖deriv γ t‖ =
      2 * Real.pi * (Contour.windingNumber (deriv γ) 0 L 0).re := by
  have h1 : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  have h2 : Continuous (deriv (deriv γ)) := (contDiff_infty_iff_deriv.1 h1).2.continuous
  have h3 : Continuous fun t ↦ (deriv γ t)⁻¹ * deriv (deriv γ) t :=
    (h1.continuous.inv₀ h0).mul h2
  rw [Contour.windingNumber_eq_integral_of_avoidance h1.continuous.continuousOn
    (fun t _ ↦ h0 t) (by simpa using h3.intervalIntegrable 0 L)]
  simp only [sub_zero, geodesicCurvature_leftNormal_mul hγ h0]
  refine (Complex.imCLM.intervalIntegral_comp_comm (h3.intervalIntegrable 0 L)
    (μ := MeasureTheory.volume)).trans ?_
  have h4 : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ = -(((2 * Real.pi)⁻¹ : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [mul_inv, Complex.inv_I]
    ring
  rw [h4]
  have h5 : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [Complex.imCLM_apply, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
  field_simp
  ring

/-- **The total curvature of a closed plane curve is an integral multiple of `2 π`.** -/
theorem exists_int_integral_geodesicCurvature_eq (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ t, deriv γ t ≠ 0)
    (hL : deriv γ 0 = deriv γ L) :
    ∃ n : ℤ, ∫ t in (0)..L, geodesicCurvature (I := 𝓘(ℝ, ℂ)) γ (leftNormal γ) t * ‖deriv γ t‖ =
      2 * Real.pi * n := by
  have h1 : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  obtain ⟨n, hn⟩ := Contour.exists_int_windingNumber_of_closed (γ := deriv γ) (w := 0) hL
    countable_empty h1.continuous.continuousOn
    (fun t _ ↦ (h1.differentiable (by simp)) t) fun t _ ↦ h0 t
  exact ⟨n, by rw [integral_geodesicCurvature_eq_windingNumber hγ h0, hn]; simp⟩

end Complex

end TopComb.FermiCoordinates
