module

public import NonlinearLL.Phase
public import TopComb.MotionPlanning.Theorem
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# The circle base for the refined real-data theorem

The initial lift is constant as a function of the interval parameter. On the
positive semicircle it uses `arccos x₀`; on the negative semicircle it is the
π-translate of the antipodal positive lift. Its circle projection is exactly
`x₀ + i x₁`, while the real lift may jump at the equator.
-/

noncomputable section

open Set MeasureTheory TopComb.MotionPlanning
open scoped Topology Classical
open TopComb.Examples (Sphere)

namespace NonlinearLL

theorem isometry_smoothMono_const : Isometry SmoothMono.const := by
  apply Isometry.of_dist_eq
  intro a b
  change (∫ _ in (0 : ℝ)..1, ‖a - b‖) = dist a b
  simp [dist_eq_norm]

/-- The angle used for the initial one-dimensional lift. -/
def initialAngle (x : Sphere 1) : ℝ :=
  if IsPositive x.val then Real.arccos (x.val 0)
  else Real.arccos (-x.val 0) + Real.pi

/-- The initial lift in Section 5 is constant in the interval parameter. -/
def initialCircle (x : Sphere 1) : SmoothMono := SmoothMono.const (initialAngle x)

@[simp] theorem initialCircle_apply (x : Sphere 1) (t : ℝ) :
    initialCircle x t = initialAngle x := rfl

theorem initialAngle_positive (x : Sphere 1) (hx : IsPositive x.val) :
    initialAngle x = Real.arccos (x.val 0) := by simp [initialAngle, hx]

theorem initialAngle_negative (x : Sphere 1) (hx : ¬ IsPositive x.val) :
    initialAngle x = Real.arccos (-x.val 0) + Real.pi := by simp [initialAngle, hx]

theorem initialCircle_antipodal_positive (x : Sphere 1) (hx : IsPositive x.val) :
    initialCircle (-x) = rho (initialCircle x) := by
  apply Subtype.ext
  funext t
  change initialAngle (-x) = initialAngle x + Real.pi
  rw [initialAngle_negative (-x) hx.not_neg, initialAngle_positive x hx]
  simp

theorem initialCircle_positive_bounds (x : Sphere 1) (hx : IsPositive x.val) :
    SmoothMono.const 0 ≤ initialCircle x ∧ initialCircle x ≤ SmoothMono.const Real.pi := by
  constructor <;> intro t ht
  · change 0 ≤ initialAngle x
    rw [initialAngle_positive x hx]
    exact Real.arccos_nonneg _
  · change initialAngle x ≤ Real.pi
    rw [initialAngle_positive x hx]
    exact Real.arccos_le_pi _

theorem initialCircle_negative_lower (x : Sphere 1) (hx : ¬ IsPositive x.val) :
    SmoothMono.const Real.pi ≤ initialCircle x := by
  intro t ht
  change Real.pi ≤ initialAngle x
  rw [initialAngle_negative x hx]
  linarith [Real.arccos_nonneg (-x.val 0)]

theorem circle_coords_sq (x : Sphere 1) : (x.val 0) ^ 2 + (x.val 1) ^ 2 = 1 := by
  have hnorm := mem_sphere_zero_iff_norm.mp x.property
  have hs := EuclideanSpace.real_norm_sq_eq x.val
  rw [hnorm] at hs
  simpa [Fin.sum_univ_two] using hs.symm

theorem circle_first_mem_Icc (x : Sphere 1) : x.val 0 ∈ Icc (-1 : ℝ) 1 := by
  have hs := circle_coords_sq x
  have hp := sq_nonneg (x.val 1)
  constructor <;> nlinarith

def circleValue (x : Sphere 1) : ℂ := (x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I

theorem continuous_circleValue : Continuous circleValue := by
  unfold circleValue
  fun_prop

@[simp] theorem circleValue_neg (x : Sphere 1) : circleValue (-x) = -circleValue x := by
  simp [circleValue, neg_add_rev, add_comm]

theorem initialCircle_phase_positive (x : Sphere 1) (hx : IsPositive x.val) (t : ℝ) :
    phase (initialCircle x) t = circleValue x := by
  change Complex.exp ((initialAngle x : ℂ) * Complex.I) = circleValue x
  rw [initialAngle_positive x hx, Complex.exp_ofReal_mul_I,
    Real.cos_arccos (circle_first_mem_Icc x).1 (circle_first_mem_Icc x).2, Real.sin_arccos]
  have hs : Real.sqrt (1 - (x.val 0) ^ 2) = x.val 1 := by
    have hlast : 0 ≤ x.val 1 := hx.last_nonneg
    rw [show 1 - (x.val 0) ^ 2 = (x.val 1) ^ 2 by linarith [circle_coords_sq x],
      Real.sqrt_sq_eq_abs, abs_of_nonneg hlast]
  rw [hs]
  rfl

theorem initialCircle_phase (x : Sphere 1) (t : ℝ) :
    phase (initialCircle x) t = circleValue x := by
  rcases sphere_positive_or_neg x with hx | hx
  · exact initialCircle_phase_positive x hx t
  · have he : initialCircle x = rho (initialCircle (-x)) := by
      simpa using initialCircle_antipodal_positive (-x) hx
    rw [he, phase_rho, SmoothCircleMap.neg_apply, initialCircle_phase_positive (-x) hx t,
      circleValue_neg, neg_neg]

theorem initialCircle_real (x : Sphere 1) (t : ℝ) :
    (phase (initialCircle x) t).re = x.val 0 := by
  rw [initialCircle_phase]
  simp [circleValue]

theorem continuous_projected_initialCircle : Continuous (phase ∘ initialCircle) := by
  have hd (x y : Sphere 1) : dist (phase (initialCircle x)) (phase (initialCircle y)) =
      dist (circleValue x) (circleValue y) := by
    change l1Dist (phase (initialCircle x)) (phase (initialCircle y)) = _
    simp only [l1Dist, initialCircle_phase]
    simp [dist_eq_norm]
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, hh⟩ := Metric.continuous_iff.mp continuous_circleValue x ε hε
  exact ⟨δ, hδ, fun y hy => by simpa only [Function.comp_apply, hd] using hh y hy⟩

theorem continuousOn_initialCircle_upper :
    ContinuousOn initialCircle {x : Sphere 1 | 0 < x.val (Fin.last 1)} := by
  have hc : Continuous (fun x : Sphere 1 => SmoothMono.const (Real.arccos (x.val 0))) :=
    isometry_smoothMono_const.continuous.comp (Real.continuous_arccos.comp (by fun_prop))
  apply hc.continuousOn.congr
  intro x hx
  change SmoothMono.const (initialAngle x) = SmoothMono.const (Real.arccos (x.val 0))
  rw [initialAngle_positive x (isPositive_of_last_pos hx)]

/-- The replacement base satisfies every invariant of Theorem 3.5. -/
theorem good_initialCircle
    (D : LiftedSystem phase rho (Neg.neg : SmoothCircleMap → SmoothCircleMap)
      (fun g₀ g₁ : SmoothMono => g₀ ≤ g₁)) :
    GoodLift D 1 (SmoothMono.const 0) initialCircle where
  positive_bounds := by
    intro x hx
    obtain ⟨hl, hu⟩ := initialCircle_positive_bounds x hx
    refine ⟨hl, ?_⟩
    intro t ht
    simpa using hu t ht
  antipodal_positive := initialCircle_antipodal_positive
  vertical_order := by
    intro x hx
    have hp := upper_positive hx
    have hn : ¬ IsPositive (lower x).val := by
      intro hh
      have hheight := (height_mem_Ioc hx).1
      have hlast := hh.last_nonneg
      simp only [lower, append_last] at hlast
      linarith
    exact le_trans (initialCircle_positive_bounds (upper x) hp).2
      (initialCircle_negative_lower (lower x) hn)
  continuous_upper := continuousOn_initialCircle_upper
  continuous_projected := continuous_projected_initialCircle

/-- Small first coordinate forces the initial positive angle close to π/2. -/
theorem initialCircle_range_near_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x : Sphere 1, IsPositive x.val → |x.val 0| < η →
      SmoothMono.const (Real.pi / 2 - ε) ≤ initialCircle x ∧
      initialCircle x ≤ SmoothMono.const (Real.pi / 2 + ε) := by
  have hca : ContinuousAt Real.arccos 0 := Real.continuous_arccos.continuousAt
  obtain ⟨η, hη, hδ⟩ := Metric.continuousAt_iff.mp hca ε hε
  refine ⟨η, hη, ?_⟩
  intro x hx hsmall
  have hangle : dist (Real.arccos (x.val 0)) (Real.arccos 0) < ε :=
    hδ (by simpa [dist_eq_norm] using hsmall)
  rw [Real.arccos_zero, Real.dist_eq] at hangle
  have hb := abs_lt.mp hangle
  constructor <;> intro t ht
  · change Real.pi / 2 - ε ≤ initialAngle x
    rw [initialAngle_positive x hx]
    linarith [hb.1]
  · change initialAngle x ≤ Real.pi / 2 + ε
    rw [initialAngle_positive x hx]
    linarith [hb.2]

end NonlinearLL
