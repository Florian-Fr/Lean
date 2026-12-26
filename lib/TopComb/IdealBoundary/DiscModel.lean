module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TopComb.HyperbolicPlane.PolarCoordinates
public import TopComb.IdealBoundary.Compactification
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TopComb.HyperbolicPlane.ModelBridge

/-!
# The ideal boundary and the horocycles of the Poincaré disc

The disc model of the hyperbolic plane with curvature `-1` is `ScaledSpace 2 PoincareDisc`; the
function `discCoe` gives the point of the open unit disc in `ℂ`.

* `busemann_discRay`: the Busemann function of the ray from the centre in the direction `u = exp iρ`
  is `z ↦ log (|z - u|² / (1 - |z|²))`.
* `horosphere_iff_disc`: **the horocycles are the circles that are internally tangent to the unit
  circle**.
* `closedBallHomeomorph`: **the disc with its ideal boundary is homeomorphic to the closed unit
  disc**; `sphereHomeomorph`: the ideal boundary is homeomorphic to the unit circle.
* `tendsto_discCoe_ray`: every ray converges to a point of the unit circle, and
  `atBoundedDist_iff_exists_tendsto_discCoe`: **two rays are asymptotic if and only if they
  converge to the same point of the unit circle**.

Compare Section 5.3.3 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001).
-/

@[expose] public section

open Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.HadamardSpaces TopComb.HyperbolicPlane
  TopComb.MetricConvergence Topology
open scoped NNReal ComplexConjugate

namespace TopComb.IdealBoundary

instance : IsCATZeroSpace (ScaledSpace 2 PoincareDisc) :=
  have : IsCATSpace (-1) (ScaledSpace 2 PoincareDisc) :=
    .of_isometryEquiv inversionIsometryEquiv
  isCATSpace_zero_iff.1 (IsCATSpace.mono_curvature (κ := -1) (by norm_num))

/-- A form of the limit in the definition of a Busemann function that is convenient in hyperbolic
geometry. -/
theorem busemann_eq_log_of_tendsto_cosh {X : Type*} [PseudoMetricSpace X] {γ : ℝ≥0 → X}
    (hγ : Isometry γ) {p : X} {L : ℝ} (hL : 0 < L)
    (h : Tendsto (fun t : ℝ≥0 => 2 * Real.cosh (dist p (γ t)) * Real.exp (-t)) atTop (𝓝 L)) :
    busemann γ p = Real.log L := by
  have h1 (t : ℝ≥0) : Real.exp (dist p (γ t) - t) =
      2 * Real.cosh (dist p (γ t)) * Real.exp (-t) -
        Real.exp (-(dist p (γ t) - t)) * Real.exp (-(2 * t)) := by
    rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero, add_mul, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add, ← sub_eq_add_neg,
      show -(dist p (γ t) - t) + -(2 * (t : ℝ)) = -dist p (γ t) + -t by ring]
    ring
  have h3 : Tendsto (fun t : ℝ≥0 => Real.exp (-(2 * (t : ℝ)))) atTop (𝓝 0) := by
    have h4 : Tendsto (fun t : ℝ≥0 => 2 * (t : ℝ)) atTop atTop :=
      (NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop two_pos
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h4
  have h4 := ((Real.continuous_exp.tendsto _).comp (tendsto_busemann hγ p).neg).mul h3
  have h5 : Tendsto (fun t : ℝ≥0 => Real.exp (dist p (γ t) - t)) atTop (𝓝 L) := by
    simp only [h1]
    simpa only [mul_zero, sub_zero, Function.comp_apply] using h.sub h4
  refine busemann_eq_of_tendsto ?_
  simpa only [Real.log_exp] using h5.log hL.ne'

/-! ### Rays from the centre -/

/-- The ray from the centre of the disc in the direction `exp iρ`. -/
noncomputable def discRay (ρ : ℝ) (t : ℝ≥0) : ScaledSpace 2 PoincareDisc := geodesicPolar t ρ

theorem isometry_discRay (ρ : ℝ) : Isometry (discRay ρ) :=
  (isometry_geodesicPolar ρ).comp NNReal.isometry_coe

/-- The centre of the disc. -/
noncomputable def discCenter : ScaledSpace 2 PoincareDisc := geodesicPolar 0 0

theorem discCoe_discCenter : discCoe discCenter = 0 := discCoe_geodesicPolar_zero 0

theorem discRay_zero (ρ : ℝ) : discRay ρ 0 = discCenter :=
  discCoe_injective ((discCoe_geodesicPolar_zero ρ).trans discCoe_discCenter.symm)

theorem discCoe_discRay (ρ : ℝ) (t : ℝ≥0) :
    discCoe (discRay ρ t) = (Real.tanh (t / 2) : ℝ) * Complex.exp (ρ * Complex.I) :=
  discCoe_geodesicPolar _ _

/-- **Every ray from the centre is a radius.** -/
theorem exists_eq_discRay {γ : ℝ≥0 → ScaledSpace 2 PoincareDisc} (hγ : Isometry γ)
    (h0 : γ 0 = discCenter) : ∃ ρ : ℝ, γ = discRay ρ := by
  have h1 (t : ℝ≥0) : ∃ ρ : ℝ, γ t = discRay ρ t := by
    refine ⟨(discCoe (γ t)).arg, ?_⟩
    have h2 := exists_geodesicPolar_eq discCoe_discCenter (γ t)
    rw [← h0, dist_comm, dist_ray_eq hγ zero_le, NNReal.coe_zero, sub_zero] at h2
    exact h2.symm
  choose ρ hρ using h1
  refine ⟨ρ 1, funext fun t => discCoe_injective ?_⟩
  rcases eq_or_ne t 0 with rfl | ht
  · rw [h0, discRay_zero]
  -- the law of cosines shows that the angle between the directions vanishes
  have h2 := cosh_dist_geodesicPolar t (ρ t) (1 : ℝ≥0) (ρ 1)
  have h3 : dist (geodesicPolar t (ρ t)) (geodesicPolar (1 : ℝ≥0) (ρ 1)) = |(t : ℝ) - 1| := by
    change dist (discRay (ρ t) t) (discRay (ρ 1) 1) = _
    rw [← hρ, ← hρ, hγ.dist_eq, NNReal.dist_eq, NNReal.coe_one]
  rw [h3, Real.cosh_abs, Real.cosh_sub, NNReal.coe_one] at h2
  have h4 : 0 < Real.sinh t * Real.sinh 1 := mul_pos
    (Real.sinh_pos_iff.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))) (Real.sinh_pos_iff.2 one_pos)
  have h5 : Real.cos (ρ t - ρ 1) = 1 :=
    mul_left_cancel₀ h4.ne' (by linarith)
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h5
  rw [hρ t, discCoe_discRay, discCoe_discRay]
  congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
  have h6 : ρ t = ρ 1 + n * (2 * Real.pi) := by linarith
  rw [h6]
  push_cast
  ring

/-- Every point at infinity is given by a radius. -/
theorem exists_rayEnd_discRay_eq (ξ : IdealBoundary (ScaledSpace 2 PoincareDisc)) :
    ∃ ρ : ℝ, idealRay discCenter ξ = discRay ρ ∧ rayEnd (isometry_discRay ρ) = ξ := by
  obtain ⟨ρ, hρ⟩ := exists_eq_discRay (isometry_idealRay discCenter ξ) (idealRay_zero _ _)
  refine ⟨ρ, hρ, ?_⟩
  rw [← rayEnd_idealRay discCenter ξ]
  congr 1
  exact hρ.symm

/-! ### Busemann functions and horocycles -/

/-- **The Busemann functions of the disc.** -/
theorem busemann_discRay (ρ : ℝ) (z : ScaledSpace 2 PoincareDisc) : busemann (discRay ρ) z =
    Real.log (‖discCoe z - Complex.exp (ρ * Complex.I)‖ ^ 2 / (1 - ‖discCoe z‖ ^ 2)) := by
  set u := Complex.exp (ρ * Complex.I) with hu
  have hu1 : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I ρ
  have hz : 0 < 1 - ‖discCoe z‖ ^ 2 := by
    have h1 := norm_discCoe_lt_one z
    nlinarith [norm_nonneg (discCoe z)]
  have hzu : 0 < ‖discCoe z - u‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h =>
    (norm_discCoe_lt_one z).ne (h ▸ hu1))
  refine busemann_eq_log_of_tendsto_cosh (isometry_discRay ρ) (by positivity) ?_
  have hT : Tendsto (fun t : ℝ≥0 => Real.exp (-(t : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have htanh (t : ℝ) : Real.tanh (t / 2) = (1 - Real.exp (-t)) / (1 + Real.exp (-t)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      div_div_div_cancel_right₀ two_ne_zero, div_eq_div_iff (by positivity) (by positivity)]
    have e1 : Real.exp (-t) = Real.exp (-(t / 2)) * Real.exp (-(t / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
    rw [e1]
    linear_combination (2 * Real.exp (-(t / 2))) * e2
  have h1 (t : ℝ≥0) : 2 * Real.cosh (dist z (discRay ρ t)) * Real.exp (-t) =
      2 * Real.exp (-t) +
        ‖discCoe z - (((1 - Real.exp (-t)) / (1 + Real.exp (-t)) : ℝ) : ℂ) * u‖ ^ 2 *
          (1 + Real.exp (-t)) ^ 2 / (1 - ‖discCoe z‖ ^ 2) := by
    rw [dist_eq_two_mul_hyperbolicDist, cosh_two_mul_hyperbolicDist (norm_discCoe_lt_one _)
      (norm_discCoe_lt_one _), discCoe_discRay, norm_mul, ← hu, hu1, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, htanh]
    have e3 := Real.exp_pos (-(t : ℝ))
    set v := Real.exp (-(t : ℝ))
    have e4 : 1 - ((1 - v) / (1 + v)) ^ 2 = 4 * v / (1 + v) ^ 2 := by
      field_simp
      ring
    rw [e4]
    field_simp
    ring
  simp only [h1]
  have h2 : Tendsto (fun v : ℝ => 2 * v + ‖discCoe z - (((1 - v) / (1 + v) : ℝ) : ℂ) * u‖ ^ 2
        * (1 + v) ^ 2 / (1 - ‖discCoe z‖ ^ 2)) (𝓝 0)
      (𝓝 (‖discCoe z - u‖ ^ 2 / (1 - ‖discCoe z‖ ^ 2))) := by
    have h3 : ContinuousAt (fun v : ℝ => 2 * v +
        ‖discCoe z - (((1 - v) / (1 + v) : ℝ) : ℂ) * u‖ ^ 2 * (1 + v) ^ 2 /
          (1 - ‖discCoe z‖ ^ 2)) 0 := by
      have h4 : ContinuousAt (fun v : ℝ => (1 - v) / (1 + v)) 0 :=
        (by fun_prop : ContinuousAt (fun v : ℝ => 1 - v) 0).div (by fun_prop) (by norm_num)
      have h5 := Complex.continuous_ofReal.continuousAt.comp h4
      exact (continuousAt_const.mul continuousAt_id).add ((((continuousAt_const.sub
        (h5.mul continuousAt_const)).norm.pow 2).mul
          ((continuousAt_const.add continuousAt_id).pow 2)).div_const _)
    simpa using h3.tendsto
  exact h2.comp hT

private theorem circle_aux {z u : ℂ} (hu : ‖u‖ = 1) {q : ℝ} (hq : 0 < q) :
    ‖z - u‖ ^ 2 - q * (1 - ‖z‖ ^ 2) =
      (1 + q) * (dist z ((1 / (1 + q) : ℝ) * u) ^ 2 - (q / (1 + q)) ^ 2) := by
  have h1 : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hu, one_pow]
  have h2 : (1 + q) ≠ 0 := by positivity
  rw [dist_eq_norm]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  field_simp
  linear_combination q * h1

/-- **The horospheres of a radius of the disc** are circles that are tangent to the unit circle in
the end point of the radius. -/
theorem horosphere_discRay (ρ r : ℝ) : horosphere (discRay ρ) r =
    {z | dist (discCoe z) ((1 / (1 + Real.exp r) : ℝ) * Complex.exp (ρ * Complex.I)) =
      Real.exp r / (1 + Real.exp r)} := by
  ext z
  have hu := Complex.norm_exp_ofReal_mul_I ρ
  have h1 := norm_discCoe_lt_one z
  have hz : 0 < 1 - ‖discCoe z‖ ^ 2 := by nlinarith [norm_nonneg (discCoe z)]
  have hzu : 0 < ‖discCoe z - Complex.exp (ρ * Complex.I)‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h => h1.ne (h ▸ hu))
  have h2 := circle_aux (z := discCoe z) hu (Real.exp_pos r)
  rw [mem_horosphere, busemann_discRay, mem_ofPred_eq, ← Real.exp_eq_exp,
    Real.exp_log (by positivity), div_eq_iff hz.ne', ← sq_eq_sq₀ dist_nonneg (by positivity),
    ← sub_eq_zero, h2, mul_eq_zero_iff_left (by positivity), sub_eq_zero]

theorem horoball_discRay (ρ r : ℝ) : horoball (discRay ρ) r =
    {z | dist (discCoe z) ((1 / (1 + Real.exp r) : ℝ) * Complex.exp (ρ * Complex.I)) ≤
      Real.exp r / (1 + Real.exp r)} := by
  ext z
  have hu := Complex.norm_exp_ofReal_mul_I ρ
  have h1 := norm_discCoe_lt_one z
  have hz : 0 < 1 - ‖discCoe z‖ ^ 2 := by nlinarith [norm_nonneg (discCoe z)]
  have hzu : 0 < ‖discCoe z - Complex.exp (ρ * Complex.I)‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h => h1.ne (h ▸ hu))
  have h2 := circle_aux (z := discCoe z) hu (Real.exp_pos r)
  rw [mem_horoball, busemann_discRay, mem_ofPred_eq, ← Real.exp_le_exp,
    Real.exp_log (by positivity), div_le_iff₀ hz, ← sq_le_sq₀ dist_nonneg (by positivity),
    ← sub_nonpos, h2, ← sub_nonpos (a := dist _ _ ^ 2)]
  have h3 : 0 < 1 + Real.exp r := by positivity
  exact ⟨fun h => nonpos_of_mul_nonpos_right h h3, fun h => mul_nonpos_of_nonneg_of_nonpos h3.le h⟩

/-- **The horocycles of the disc** are exactly the circles in the closed unit disc that are tangent
to the unit circle: the circles with centre `(1 - s) u` and radius `s`, where `|u| = 1` and
`0 < s < 1`. (The point `u` itself does not belong to the horocycle.) -/
theorem horosphere_iff_disc {S : Set (ScaledSpace 2 PoincareDisc)} :
    (∃ (γ : ℝ≥0 → ScaledSpace 2 PoincareDisc) (r : ℝ), Isometry γ ∧ S = horosphere γ r) ↔
      ∃ (u : ℂ) (s : ℝ), ‖u‖ = 1 ∧ 0 < s ∧ s < 1 ∧
        S = {z | dist (discCoe z) ((1 - s : ℝ) * u) = s} := by
  constructor
  · rintro ⟨γ, r, hγ, rfl⟩
    obtain ⟨ρ, -, hρ⟩ := exists_rayEnd_discRay_eq (rayEnd hγ)
    have h1 : AtBoundedDist γ (discRay ρ) := ((rayEnd_eq_iff _ _).1 hρ).symm
    set q := Real.exp (r - busemann γ (discRay ρ 0))
    have hq : 0 < q := Real.exp_pos _
    refine ⟨Complex.exp (ρ * Complex.I), q / (1 + q), Complex.norm_exp_ofReal_mul_I ρ,
      by positivity, (div_lt_one (by positivity)).2 (by linarith), ?_⟩
    rw [horosphere_eq_of_atBoundedDist hγ (isometry_discRay ρ) h1, horosphere_discRay,
      show 1 - q / (1 + q) = 1 / (1 + q) by field_simp; ring]
  · rintro ⟨u, s, hu, hs0, hs1, rfl⟩
    have h1 : 0 < 1 - s := by linarith
    refine ⟨discRay u.arg, Real.log (s / (1 - s)), isometry_discRay _, ?_⟩
    have h2 : Complex.exp (u.arg * Complex.I) = u := by
      simpa [hu] using Complex.norm_mul_exp_arg_mul_I u
    rw [horosphere_discRay, Real.exp_log (by positivity), h2,
      show 1 / (1 + s / (1 - s)) = 1 - s by field_simp; ring,
      show s / (1 - s) / (1 + s / (1 - s)) = s by field_simp; ring]

/-! ### The closed disc -/

/-- The end point in the unit circle of the radius that belongs to a point at infinity. -/
noncomputable def discEnd (ξ : IdealBoundary (ScaledSpace 2 PoincareDisc)) : ℂ :=
  discCoe (idealRay discCenter ξ 1) / (Real.tanh (1 / 2) : ℝ)

theorem discEnd_rayEnd_discRay (ρ : ℝ) :
    discEnd (rayEnd (isometry_discRay ρ)) = Complex.exp (ρ * Complex.I) := by
  have h1 : idealRay discCenter (rayEnd (isometry_discRay ρ)) = discRay ρ := by
    have h2 := idealRay_rayEnd (isometry_discRay ρ)
    rwa [discRay_zero] at h2
  have h3 : (Real.tanh (1 / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact (div_pos (Real.sinh_pos_iff.2 (by norm_num)) (Real.cosh_pos _)).ne')
  rw [discEnd, h1, discCoe_discRay, NNReal.coe_one, mul_div_cancel_left₀ _ h3]

theorem norm_discEnd (ξ : IdealBoundary (ScaledSpace 2 PoincareDisc)) : ‖discEnd ξ‖ = 1 := by
  obtain ⟨ρ, -, rfl⟩ := exists_rayEnd_discRay_eq ξ
  rw [discEnd_rayEnd_discRay, Complex.norm_exp_ofReal_mul_I]

theorem discCoe_idealRay_discCenter (ξ : IdealBoundary (ScaledSpace 2 PoincareDisc)) (t : ℝ≥0) :
    discCoe (idealRay discCenter ξ t) = (Real.tanh (t / 2) : ℝ) * discEnd ξ := by
  obtain ⟨ρ, h1, h2⟩ := exists_rayEnd_discRay_eq ξ
  rw [h1, discCoe_discRay, ← h2, discEnd_rayEnd_discRay]

theorem discEnd_injective : Function.Injective discEnd := fun ξ η h => by
  have h1 : idealRay discCenter ξ = idealRay discCenter η := funext fun t =>
    discCoe_injective (by rw [discCoe_idealRay_discCenter, discCoe_idealRay_discCenter, h])
  rw [← rayEnd_idealRay discCenter ξ, ← rayEnd_idealRay discCenter η]
  congr 1

theorem exists_discEnd_eq {u : ℂ} (hu : ‖u‖ = 1) : ∃ ξ, discEnd ξ = u := by
  refine ⟨rayEnd (isometry_discRay u.arg), ?_⟩
  rw [discEnd_rayEnd_discRay]
  simpa [hu] using Complex.norm_mul_exp_arg_mul_I u

/-- The map of the disc with its ideal boundary onto the closed unit disc in `ℂ`: it is the
inclusion on the disc, and a point at infinity goes to the end point of the radius. -/
noncomputable def toClosedBall : Bordification (ScaledSpace 2 PoincareDisc) → ℂ
  | .point z => discCoe z
  | .ideal ξ => discEnd ξ

@[simp] theorem toClosedBall_point (z : ScaledSpace 2 PoincareDisc) :
    toClosedBall (.point z) = discCoe z := rfl

@[simp] theorem toClosedBall_ideal (ξ : IdealBoundary (ScaledSpace 2 PoincareDisc)) :
    toClosedBall (.ideal ξ) = discEnd ξ := rfl

theorem norm_toClosedBall_le (z : Bordification (ScaledSpace 2 PoincareDisc)) :
    ‖toClosedBall z‖ ≤ 1 := by
  cases z with
  | point z => exact (norm_discCoe_lt_one z).le
  | ideal ξ => exact (norm_discEnd ξ).le

private theorem stoppedGeodesic_discRay {d ρ : ℝ} (hd : 0 ≤ d) (t : ℝ≥0) :
    stoppedGeodesic discCenter (geodesicPolar d ρ) t = geodesicPolar (min t d) ρ := by
  have h0 : discCenter = geodesicPolar 0 ρ :=
    discCoe_injective (discCoe_discCenter.trans (discCoe_geodesicPolar_zero ρ).symm)
  have hm : 0 ≤ min (t : ℝ) d := le_min t.coe_nonneg hd
  have h1 : dist discCenter (geodesicPolar d ρ) = d :=
    dist_center_geodesicPolar discCoe_discCenter hd ρ
  rcases le_total d t with h | h
  · rw [min_eq_right h, stoppedGeodesic_of_le (h1.trans_le h)]
  · rw [min_eq_left h]
    refine (eq_stoppedGeodesic ?_ ?_).symm
    · rw [dist_center_geodesicPolar discCoe_discCenter t.coe_nonneg]
    · rw [(isometry_geodesicPolar ρ).dist_eq, dist_comm _ discCenter, h1, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.2 h)]

/-- The points of the geodesics from the centre converge uniformly. -/
theorem dist_discCoe_geodesicTo_le (z : Bordification (ScaledSpace 2 PoincareDisc)) (t : ℝ≥0) :
    dist (discCoe (Bordification.geodesicTo discCenter z t)) (toClosedBall z) ≤
      1 - Real.tanh (t / 2) := by
  cases z with
  | point z =>
    have hz := exists_geodesicPolar_eq discCoe_discCenter z
    set d := dist z discCenter
    have hd : 0 ≤ d := dist_nonneg
    rw [Bordification.geodesicTo_point, toClosedBall_point, ← hz, stoppedGeodesic_discRay hd,
      discCoe_geodesicPolar, discCoe_geodesicPolar, dist_eq_norm, ← sub_mul, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    rcases le_total d t with h | h
    · rw [min_eq_right h, sub_self, abs_zero]
      linarith [Real.tanh_lt_one ((t : ℝ) / 2)]
    · rw [min_eq_left h, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (Real.tanh_strictMono.monotone (by linarith)))]
      linarith [Real.tanh_lt_one (d / 2)]
  | ideal ξ =>
    rw [Bordification.geodesicTo_ideal, toClosedBall_ideal, discCoe_idealRay_discCenter,
      dist_eq_norm, ← sub_one_mul, norm_mul, norm_discEnd, mul_one, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (Real.tanh_lt_one _).le)]

theorem continuous_toClosedBall : Continuous toClosedBall := by
  have h1 : TendstoUniformly
      (fun (t : ℝ≥0) z => discCoe (Bordification.geodesicTo discCenter z t))
      toClosedBall atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    have h2 : Tendsto (fun t : ℝ≥0 => 1 - Real.tanh ((t : ℝ) / 2)) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub (Real.tendsto_tanh_atTop.comp
        ((NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_div_const two_pos))
    rw [sub_self] at h2
    filter_upwards [h2.eventually_lt_const hε] with t ht z
    rw [dist_comm]
    exact (dist_discCoe_geodesicTo_le z t).trans_lt ht
  exact h1.continuous (.of_forall fun t =>
    isEmbedding_discCoe.continuous.comp (Bordification.continuous_geodesicTo discCenter t))

theorem toClosedBall_injective : Function.Injective toClosedBall := by
  have h (z : ScaledSpace 2 PoincareDisc) (ξ : IdealBoundary (ScaledSpace 2 PoincareDisc)) :
      discCoe z ≠ discEnd ξ := fun h =>
    (norm_discCoe_lt_one z).ne ((congrArg norm h).trans (norm_discEnd ξ))
  rintro (z | ξ) (w | η) hzw
  · exact congrArg _ (discCoe_injective hzw)
  · exact absurd hzw (h z η)
  · exact absurd hzw.symm (h w ξ)
  · exact congrArg _ (discEnd_injective hzw)

/-- **The hyperbolic plane together with its ideal boundary is homeomorphic to the closed unit
disc.** -/
noncomputable def closedBallHomeomorph :
    Bordification (ScaledSpace 2 PoincareDisc) ≃ₜ closedBall (0 : ℂ) 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun z => ⟨toClosedBall z, mem_closedBall_zero_iff.2 (norm_toClosedBall_le z)⟩)
      ⟨fun _ _ h => toClosedBall_injective (congrArg Subtype.val h), fun ⟨w, hw⟩ => by
        rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
        · obtain ⟨z, hz⟩ : w ∈ range discCoe := by rwa [range_discCoe, mem_ball_zero_iff]
          exact ⟨.point z, Subtype.ext hz⟩
        · obtain ⟨ξ, hξ⟩ := exists_discEnd_eq h
          exact ⟨.ideal ξ, Subtype.ext hξ⟩⟩)
    (continuous_toClosedBall.subtype_mk _)

@[simp] theorem coe_closedBallHomeomorph (z : Bordification (ScaledSpace 2 PoincareDisc)) :
    (closedBallHomeomorph z : ℂ) = toClosedBall z := rfl

/-- **The ideal boundary of the hyperbolic plane is homeomorphic to the unit circle.** -/
noncomputable def sphereHomeomorph :
    IdealBoundary (ScaledSpace 2 PoincareDisc) ≃ₜ sphere (0 : ℂ) 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun ξ => ⟨discEnd ξ, mem_sphere_zero_iff_norm.2 (norm_discEnd ξ)⟩)
      ⟨fun _ _ h => discEnd_injective (congrArg Subtype.val h), fun ⟨_, hw⟩ =>
        (exists_discEnd_eq (mem_sphere_zero_iff_norm.1 hw)).imp fun _ h => Subtype.ext h⟩)
    ((continuous_toClosedBall.comp isClosedEmbedding_ideal.continuous).subtype_mk _)

@[simp] theorem coe_sphereHomeomorph (ξ : IdealBoundary (ScaledSpace 2 PoincareDisc)) :
    (sphereHomeomorph ξ : ℂ) = discEnd ξ := rfl

theorem isEmbedding_toClosedBall : IsEmbedding toClosedBall :=
  IsEmbedding.subtypeVal.comp closedBallHomeomorph.isEmbedding

/-- **Convergence to a point at infinity** is convergence in `ℂ` to the point of the unit circle. -/
theorem tendsto_ideal_iff_discCoe {ι : Type*} {l : Filter ι} {z : ι → ScaledSpace 2 PoincareDisc}
    {ξ : IdealBoundary (ScaledSpace 2 PoincareDisc)} :
    Tendsto (fun i => Bordification.point (z i)) l (𝓝 (.ideal ξ)) ↔
      Tendsto (fun i => discCoe (z i)) l (𝓝 (discEnd ξ)) :=
  isEmbedding_toClosedBall.tendsto_nhds_iff

variable {γ σ : ℝ≥0 → ScaledSpace 2 PoincareDisc}

/-- **Every ray converges to a point of the unit circle.** -/
theorem tendsto_discCoe_ray (hγ : Isometry γ) :
    Tendsto (fun t => discCoe (γ t)) atTop (𝓝 (discEnd (rayEnd hγ))) :=
  tendsto_ideal_iff_discCoe.1 (Bordification.tendsto_point_ray hγ)

/-- **Rays are asymptotic if and only if they converge to the same point of the unit circle.** -/
theorem atBoundedDist_iff_exists_tendsto_discCoe (hγ : Isometry γ) (hσ : Isometry σ) :
    AtBoundedDist γ σ ↔ ∃ u : ℂ, ‖u‖ = 1 ∧ Tendsto (fun t => discCoe (γ t)) atTop (𝓝 u) ∧
      Tendsto (fun t => discCoe (σ t)) atTop (𝓝 u) := by
  rw [← rayEnd_eq_iff hγ hσ]
  refine ⟨fun h => ⟨_, norm_discEnd (rayEnd hγ), tendsto_discCoe_ray hγ, ?_⟩, ?_⟩
  · rw [h]
    exact tendsto_discCoe_ray hσ
  · rintro ⟨u, -, h1, h2⟩
    exact discEnd_injective ((tendsto_nhds_unique (tendsto_discCoe_ray hγ) h1).trans
      (tendsto_nhds_unique h2 (tendsto_discCoe_ray hσ)))

end TopComb.IdealBoundary
