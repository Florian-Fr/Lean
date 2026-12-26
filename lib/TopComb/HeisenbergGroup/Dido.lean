module

public import TauCeti.Analysis.Fourier.AreaEnergy
public import Mathlib.Analysis.Complex.Circle
import TauCeti.Analysis.Green.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TopComb.CarnotCaratheodory.Curves
import TopComb.MetricCurves.NaturalParameter
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The problem of Dido: curves with given end points that enclose a given area

For an absolutely continuous plane curve `η` on `[a, b]` with `η a = 0`, the signed area
`TauCeti.signedArea η a b = ½ ∫ (x y' - y x')` is the oriented area enclosed by `η` and the segment
from its end point to `0`.

Let `arc c θ = c (1 - e^{iθ})`. This curve starts in `0`, runs on the circle with centre `c` through
`0`, and has the signed area `(|c|² / 2) (θ - sin θ)` and the length `|c| θ`. The arc of angle
`θ ≤ 2π` is the shortest curve from `0` to `arc c θ` with this signed area. This follows from the
isoperimetric inequality for the closed curve that one gets by adding the complementary arc.

## Main results

* `isoperimetric_arc_completion`: the inequality for a curve of any signed area with the end points
  of the arc.
* `length_ge_arc`: a curve with the signed area of the arc is at least as long as the arc.
* `eq_arc_of_hasUnitSpeedOn`: if the lengths are equal, then the curve is the arc.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 5.4.3.
-/

@[expose] public section

open Set MeasureTheory TauCeti Complex
open scoped Real ENNReal NNReal ComplexConjugate

namespace TopComb.HeisenbergGroup

variable {η : ℝ → ℂ} {a b c : ℝ}

/-! ### Signed areas -/

/-- The signed area is additive for adjacent intervals. -/
theorem signedArea_add (h₁ : AbsolutelyContinuousOnInterval η a b)
    (h₂ : AbsolutelyContinuousOnInterval η b c) :
    signedArea η a b + signedArea η b c = signedArea η a c := by
  have key {s t : ℝ} (h : AbsolutelyContinuousOnInterval η s t) :=
    h.intervalIntegrable_circulationFun
      (Green.Examples.contDiff_areaP (n := 0)).continuous.continuousOn
      (Green.Examples.contDiff_areaQ (n := 0)).continuous.continuousOn
  simp only [signedArea_eq_integral_circulationFun]
  exact intervalIntegral.integral_add_adjacent_intervals (key h₁) (key h₂)

/-- The integrand of the signed area of an absolutely continuous curve is integrable. -/
theorem intervalIntegrable_signedArea (h : AbsolutelyContinuousOnInterval η a b) :
    IntervalIntegrable (fun t => (η t).re * (deriv η t).im - (η t).im * (deriv η t).re)
      volume a b := by
  have := (h.intervalIntegrable_circulationFun
    (Green.Examples.contDiff_areaP (n := 0)).continuous.continuousOn
    (Green.Examples.contDiff_areaQ (n := 0)).continuous.continuousOn).const_mul 2
  refine this.congr fun t _ => ?_
  simp only [Green.circulationFun, Green.Examples.areaP_apply, Green.Examples.areaQ_apply]
  ring

/-- The signed area depends only on the curve on the interval. -/
theorem signedArea_congr {ζ : ℝ → ℂ} (hab : a ≤ b) (h : EqOn η ζ (Icc a b)) :
    signedArea η a b = signedArea ζ a b := by
  rw [signedArea_def, signedArea_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [volume.ae_ne b] with t htb ht
  rw [uIoc_of_le hab] at ht
  have h1 : η =ᶠ[nhds t] ζ := h.eventuallyEq_of_mem (Icc_mem_nhds ht.1 (ht.2.lt_of_ne htb))
  rw [h1.deriv_eq, h (Ioc_subset_Icc_self ht)]

/-- Complex conjugation changes the sign of the signed area. -/
theorem signedArea_conj (η : ℝ → ℂ) (a b : ℝ) :
    signedArea (fun t => conj (η t)) a b = -signedArea η a b := by
  have h (t : ℝ) : deriv (fun t => conj (η t)) t = conj (deriv η t) := by
    have h1 := conjCLE.comp_fderiv (f := η) (x := t)
    rw [← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv]
    exact DFunLike.congr_fun h1 1
  simp only [signedArea_def, h, conj_re, conj_im]
  rw [← neg_div, ← intervalIntegral.integral_neg]
  congr 2
  ext t
  ring

/-! ### Arcs of circles through the origin -/

/-- The point `c (1 - e^{iθ})` of the circle with centre `c` through `0`. -/
noncomputable def arc (c : ℂ) (θ : ℝ) : ℂ := c * (1 - exp (θ * I))

@[simp]
theorem arc_zero (c : ℂ) : arc c 0 = 0 := by simp [arc]

@[simp]
theorem arc_two_pi (c : ℂ) : arc c (2 * π) = 0 := by simp [arc]

theorem arc_two_mul_pi (c : ℂ) : arc c (2 * π) = arc c 0 := by simp

/-- The squared distance of the end points of an arc. -/
theorem norm_arc_sq (c : ℂ) (θ : ℝ) : ‖arc c θ‖ ^ 2 = 2 * ‖c‖ ^ 2 * (1 - Real.cos θ) := by
  have h : ‖(1 : ℂ) - exp (θ * I)‖ ^ 2 = 2 * (1 - Real.cos θ) := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, sub_im, one_re, one_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [arc, norm_mul, mul_pow, h]
  ring

theorem contDiff_arc (c : ℂ) (k m : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun t : ℝ => arc c (k * t + m) := by
  unfold arc
  have : ContDiff ℝ n fun t : ℝ => ((k * t + m : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  exact contDiff_const.mul (contDiff_const.sub (this.mul contDiff_const).cexp)

theorem hasDerivAt_arc (c : ℂ) (k m t : ℝ) :
    HasDerivAt (fun t : ℝ => arc c (k * t + m)) (-(c * (k * I) * exp ((k * t + m : ℝ) * I))) t := by
  have h1 : HasDerivAt (fun t : ℝ => k * t + m) k t := by
    simpa using ((hasDerivAt_id t).const_mul k).add_const m
  have h2 := (h1.ofReal_comp.mul_const I).cexp
  refine ((h2.const_sub 1).const_mul c).congr_deriv ?_
  ring

theorem norm_deriv_arc (c : ℂ) (k m t : ℝ) :
    ‖deriv (fun t : ℝ => arc c (k * t + m)) t‖ = ‖c‖ * |k| := by
  rw [(hasDerivAt_arc c k m t).deriv, norm_neg, norm_mul, norm_exp_ofReal_mul_I]
  simp

/-- The signed area of an arc. -/
theorem signedArea_arc (c : ℂ) (k m a b : ℝ) :
    signedArea (fun t : ℝ => arc c (k * t + m)) a b =
      ‖c‖ ^ 2 / 2 * (k * (b - a) - (Real.sin (k * b + m) - Real.sin (k * a + m))) := by
  have h (t : ℝ) : (arc c (k * t + m)).re * (-(c * (k * I) * exp ((k * t + m : ℝ) * I))).im -
      (arc c (k * t + m)).im * (-(c * (k * I) * exp ((k * t + m : ℝ) * I))).re =
      ‖c‖ ^ 2 * (k - Real.cos (k * t + m) * k) := by
    have h1 := Real.sin_sq_add_cos_sq (k * t + m)
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [arc, mul_re, mul_im, sub_re, sub_im, one_re, one_im, neg_re, neg_im, ofReal_re,
      ofReal_im, I_re, I_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    linear_combination k * (c.re * c.re + c.im * c.im) * h1
  rw [signedArea_eq_of_ae_hasDerivAt (.of_forall fun t _ => hasDerivAt_arc c k m t)]
  simp only [h]
  have h2 : ∀ t ∈ uIcc a b, HasDerivAt (fun t => ‖c‖ ^ 2 * (k * t - Real.sin (k * t + m)))
      (‖c‖ ^ 2 * (k - Real.cos (k * t + m) * k)) t := fun t _ => by
    have h1 : HasDerivAt (fun t : ℝ => k * t) k t := by
      simpa using (hasDerivAt_id t).const_mul k
    exact (h1.sub (h1.add_const m).sin).const_mul _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h2
    (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

/-- The length of an arc. -/
theorem eVariationOn_arc (c : ℂ) (k m : ℝ) (hab : a ≤ b) :
    eVariationOn (fun t : ℝ => arc c (k * t + m)) (Icc a b) =
      ENNReal.ofReal (‖c‖ * |k| * (b - a)) := by
  have h : LengthStructures.IsPiecewiseC1 (fun t : ℝ => arc c (k * t + m)) a b :=
    .of hab (contDiff_arc c k m).contDiffOn
  rw [h.eVariationOn_eq]
  simp_rw [← ofReal_norm, norm_deriv_arc]
  rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]

theorem hasConstantSpeedOnWith_arc {c : ℂ} {k : ℝ} (hk : ‖c‖ * |k| = 1) (m : ℝ) (I : Set ℝ)
    (hI : I.OrdConnected) : HasUnitSpeedOn (fun t : ℝ => arc c (k * t + m)) I := by
  refine (MetricCurves.hasConstantSpeedOnWith_iff_of_ordConnected hI).2 fun s _ t _ hst => ?_
  rw [eVariationOn_arc c k m hst, hk]
  simp

theorem absolutelyContinuousOnInterval_arc (c : ℂ) (k m : ℝ) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t : ℝ => arc c (k * t + m)) a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a (le_of_not_ge hab)).symm
  exact CarnotCaratheodory.absolutelyContinuousOnInterval_of_isPiecewiseC1
    (.of hab (contDiff_arc c k m).contDiffOn)

/-! ### Completion to a closed curve -/

/-- The curve `η` on `[a, b]`, followed by the arc from the angle `θ` on, with angular speed `k`. -/
noncomputable def completion (η : ℝ → ℂ) (b : ℝ) (c : ℂ) (k θ : ℝ) (t : ℝ) : ℂ :=
  if t ≤ b then η t else arc c (k * t + (θ - k * b))

theorem completion_eqOn_left (η : ℝ → ℂ) (b : ℝ) (c : ℂ) (k θ : ℝ) :
    EqOn (completion η b c k θ) η (Icc a b) := fun t ht => by
  rw [completion, ite_eq_left ht.2]

theorem completion_eqOn_right {c : ℂ} {θ : ℝ} (h : η b = arc c θ) (k d : ℝ) :
    EqOn (completion η b c k θ) (fun t => arc c (k * t + (θ - k * b))) (Icc b d) := fun t ht => by
  rcases ht.1.eq_or_lt with rfl | h1
  · simp [completion, h]
  · simp [completion, h1.not_ge]

/-- **Isoperimetric inequality for a completed curve.** Let `η` be an absolutely continuous curve
from `0` to the end point `arc c θ` of an arc with the angle `θ ∈ [0, 2π]`. If the signed area of
`η` is by `v` smaller than that of the arc, then
`4π (π |c|² - v) ≤ (L + |c| (2π - θ))²` for the length `L` of `η`. -/
theorem isoperimetric_arc_completion {c : ℂ} {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) (hab : a ≤ b)
    (hη : AbsolutelyContinuousOnInterval η a b) (ha : η a = 0) (hb : η b = arc c θ) :
    4 * π * |π * ‖c‖ ^ 2 - (‖c‖ ^ 2 / 2 * (θ - Real.sin θ) - signedArea η a b)| ≤
      ((eVariationOn η (Icc a b)).toReal + ‖c‖ * (2 * π - θ)) ^ 2 := by
  set d := b + (2 * π - θ) with hd
  have hbd : b ≤ d := by linarith [hθ.2]
  set Λ := completion η b c 1 θ
  have h1 : EqOn Λ η (Icc a b) := completion_eqOn_left η b c 1 θ
  have h2 : EqOn Λ (fun t => arc c (1 * t + (θ - 1 * b))) (Icc b d) := completion_eqOn_right hb 1 d
  have hac1 : AbsolutelyContinuousOnInterval Λ a b := hη.congr (by rwa [uIcc_of_le hab, eqOn_comm])
  have hac2 : AbsolutelyContinuousOnInterval Λ b d :=
    (absolutelyContinuousOnInterval_arc c 1 _ b d).congr (by rwa [uIcc_of_le hbd, eqOn_comm])
  have hac := hac1.trans hac2
  have hcont : ContinuousOn Λ (Icc a d) := by
    simpa [uIcc_of_le (hab.trans hbd)] using hac.continuousOn
  have hclosed : Λ a = Λ d := by
    rw [h1 (left_mem_Icc.2 hab), h2 (right_mem_Icc.2 hbd), ha]
    simp only [hd]
    rw [show 1 * (b + (2 * π - θ)) + (θ - 1 * b) = 2 * π by ring, arc_two_pi]
  have key := four_pi_mul_abs_rectifiableSignedArea_le hcont hclosed
  have hlen : (eVariationOn Λ (Icc a d)).toReal =
      (eVariationOn η (Icc a b)).toReal + ‖c‖ * (2 * π - θ) := by
    have h3 := eVariationOn.Icc_add_Icc Λ hab hbd (mem_univ b)
    simp only [univ_inter] at h3
    have hfin : eVariationOn η (Icc a b) ≠ ∞ := by
      simpa [uIcc_of_le hab, BoundedVariationOn] using hη.boundedVariationOn
    rw [← h3, eVariationOn.eq_of_eqOn h1, eVariationOn.eq_of_eqOn h2, eVariationOn_arc _ _ _ hbd,
      ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal]
    · simp [hd]
    · have := hθ.2
      have : 0 ≤ d - b := by linarith
      positivity
  rw [hac.rectifiableSignedArea_eq_signedArea (hab.trans hbd), ← signedArea_add hac1 hac2,
    signedArea_congr hab h1, signedArea_congr hbd h2, signedArea_arc, hlen] at key
  refine le_of_eq_of_le ?_ key
  congr 2
  rw [show 1 * d + (θ - 1 * b) = 2 * π by simp [hd]; ring,
    show 1 * b + (θ - 1 * b) = θ by ring, Real.sin_two_pi, hd]
  ring

/-- **The problem of Dido.** A curve from `0` to `arc c θ` with `θ ∈ [0, 2π]` whose signed area is
at least that of the arc is at least as long as the arc. -/
theorem length_ge_arc {c : ℂ} {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) (hab : a ≤ b)
    (hη : AbsolutelyContinuousOnInterval η a b) (ha : η a = 0) (hb : η b = arc c θ)
    (h : ‖c‖ ^ 2 / 2 * (θ - Real.sin θ) ≤ signedArea η a b) :
    ‖c‖ * θ ≤ (eVariationOn η (Icc a b)).toReal := by
  have key := isoperimetric_arc_completion hθ hab hη ha hb
  have hL : 0 ≤ (eVariationOn η (Icc a b)).toReal := ENNReal.toReal_nonneg
  have h1 : 0 ≤ ‖c‖ * (2 * π - θ) := mul_nonneg (norm_nonneg _) (by linarith [hθ.2])
  have h2 : (2 * π * ‖c‖) ^ 2 ≤
      ((eVariationOn η (Icc a b)).toReal + ‖c‖ * (2 * π - θ)) ^ 2 := by
    refine le_trans ?_ key
    have := le_abs_self (π * ‖c‖ ^ 2 - (‖c‖ ^ 2 / 2 * (θ - Real.sin θ) - signedArea η a b))
    have h3 : π * ‖c‖ ^ 2 ≤ |π * ‖c‖ ^ 2 -
      (‖c‖ ^ 2 / 2 * (θ - Real.sin θ) - signedArea η a b)| := by linarith
    calc (2 * π * ‖c‖) ^ 2 = 4 * π * (π * ‖c‖ ^ 2) := by ring
      _ ≤ _ := by gcongr
  have h3 := abs_le_of_sq_le_sq h2 (by positivity)
  linarith [le_abs_self (2 * π * ‖c‖)]

/-- **The isoperimetric inequality for curves with a chord.** The signed area of a curve that starts
in `0` is at most `L² / (2π)`; there is equality for half circles. -/
theorem two_pi_mul_abs_signedArea_le (hab : a ≤ b) (hη : AbsolutelyContinuousOnInterval η a b)
    (ha : η a = 0) :
    2 * π * |signedArea η a b| ≤ (eVariationOn η (Icc a b)).toReal ^ 2 := by
  -- The curve is completed by its image under the half turn about the midpoint of the chord.
  set w := η b with hw
  set d := b + (b - a) with hd
  have hbd : b ≤ d := by linarith
  set ζ : ℝ → ℂ := fun t => w - η (1 * t + (a - b)) with hζ
  set Λ : ℝ → ℂ := fun t => if t ≤ b then η t else ζ t with hΛ
  have h1 : EqOn Λ η (Icc a b) := fun t ht => by rw [hΛ]; exact ite_eq_left ht.2
  have h2 : EqOn Λ ζ (Icc b d) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · simp [hΛ, hζ, ha, hw]
    · simp [hΛ, h.not_ge]
  have hac1 : AbsolutelyContinuousOnInterval Λ a b := hη.congr (by rwa [uIcc_of_le hab, eqOn_comm])
  have himage : (fun t => 1 * t + (a - b)) '' Icc b d = Icc a b := by
    simp only [one_mul, image_add_const_Icc]
    rw [hd]
    congr 1 <;> ring
  have h3 : AbsolutelyContinuousOnInterval (fun t => η (1 * t + (a - b))) b d := by
    refine AbsolutelyContinuousOnInterval.comp_mul_add ?_
    rwa [show 1 * b + (a - b) = a by ring, show 1 * d + (a - b) = b by rw [hd]; ring]
  have hζac : AbsolutelyContinuousOnInterval ζ b d :=
    Isometry.absolutelyContinuousOnInterval_comp_iff (IsometryEquiv.subLeft w).isometry |>.2 h3
  have hac2 : AbsolutelyContinuousOnInterval Λ b d :=
    hζac.congr (by rwa [uIcc_of_le hbd, eqOn_comm])
  have hac := hac1.trans hac2
  have hcont : ContinuousOn Λ (Icc a d) := by
    simpa [uIcc_of_le (hab.trans hbd)] using hac.continuousOn
  have hclosed : Λ a = Λ d := by
    rw [h1 (left_mem_Icc.2 hab), h2 (right_mem_Icc.2 hbd), ha, hζ]
    simp only
    rw [show 1 * d + (a - b) = b by rw [hd]; ring, hw, sub_self]
  have key := four_pi_mul_abs_rectifiableSignedArea_le hcont hclosed
  -- The two halves have the same length.
  have hfin : eVariationOn η (Icc a b) ≠ ∞ := by
    simpa [uIcc_of_le hab, BoundedVariationOn] using hη.boundedVariationOn
  have hlen : (eVariationOn Λ (Icc a d)).toReal = 2 * (eVariationOn η (Icc a b)).toReal := by
    have h4 := eVariationOn.Icc_add_Icc Λ hab hbd (mem_univ b)
    simp only [univ_inter] at h4
    have h5 : eVariationOn ζ (Icc b d) = eVariationOn η (Icc a b) := by
      have h6 := eVariationOn.comp_eq_of_monotoneOn η (t := Icc b d) (fun t => 1 * t + (a - b))
        (fun s _ t _ hst => by simpa using hst)
      rw [himage] at h6
      rw [← h6]
      simp [eVariationOn, hζ, edist_sub_left]
    rw [← h4, eVariationOn.eq_of_eqOn h1, eVariationOn.eq_of_eqOn h2, h5,
      ENNReal.toReal_add hfin hfin]
    ring
  -- The two halves have the same signed area.
  have harea : signedArea ζ b d = signedArea η a b := by
    have hint := hη.intervalIntegrable_deriv_of_finiteDimensional
    have hFTC := hη.integral_deriv_eq_sub_of_finiteDimensional
    rw [ha, sub_zero, ← hw] at hFTC
    have hre : ∫ t in a..b, (deriv η t).re = w.re := by
      rw [← hFTC]
      exact (reCLM.intervalIntegral_comp_comm hint)
    have him : ∫ t in a..b, (deriv η t).im = w.im := by
      rw [← hFTC]
      exact (imCLM.intervalIntegral_comp_comm hint)
    have hintre : IntervalIntegrable (fun t => (deriv η t).re) volume a b :=
      ⟨reCLM.integrable_comp hint.1, reCLM.integrable_comp hint.2⟩
    have hintim : IntervalIntegrable (fun t => (deriv η t).im) volume a b :=
      ⟨imCLM.integrable_comp hint.1, imCLM.integrable_comp hint.2⟩
    have hA := intervalIntegrable_signedArea hη
    have hderiv (t : ℝ) : deriv ζ t = -deriv η (t + (a - b)) := by
      simp only [hζ, one_mul]
      rw [deriv_const_sub, deriv_comp_add_const]
    have hF (t : ℝ) : (ζ t).re * (deriv ζ t).im - (ζ t).im * (deriv ζ t).re =
        (fun s => (η s).re * (deriv η s).im - (η s).im * (deriv η s).re -
          (w.re * (deriv η s).im - w.im * (deriv η s).re)) (t + (a - b)) := by
      rw [hderiv]
      simp only [hζ, one_mul, sub_re, sub_im, neg_re, neg_im]
      ring
    rw [signedArea_def, signedArea_def]
    simp only [hF]
    rw [intervalIntegral.integral_comp_add_right (fun s => (η s).re * (deriv η s).im -
        (η s).im * (deriv η s).re - (w.re * (deriv η s).im - w.im * (deriv η s).re)),
      show b + (a - b) = a by ring, show d + (a - b) = b by rw [hd]; ring,
      intervalIntegral.integral_sub hA ((hintim.const_mul _).sub (hintre.const_mul _)),
      intervalIntegral.integral_sub (hintim.const_mul _) (hintre.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hre, him]
    ring
  rw [hac.rectifiableSignedArea_eq_signedArea (hab.trans hbd), ← signedArea_add hac1 hac2,
    signedArea_congr hab h1, signedArea_congr hbd h2, harea, hlen, ← two_mul, abs_mul, abs_two]
    at key
  nlinarith

/-! ### The case of equality -/

/-- A curve of unit speed on `[0, L]` whose end points have the distance `L` is a segment. -/
theorem eq_smul_of_hasUnitSpeedOn {L : ℝ} (hL : 0 < L) (hη : HasUnitSpeedOn η (Icc 0 L))
    (h0 : η 0 = 0) (h : ‖η L‖ = L) : ∀ t ∈ Icc 0 L, η t = (t / L) • η L := by
  intro t ht
  have hlip : LipschitzOnWith 1 η (Icc 0 L) := hη.lipschitzOnWith
  have h1 : ‖η t‖ ≤ t := by
    have := hlip.dist_le_mul t ht 0 (left_mem_Icc.2 hL.le)
    simpa [h0, abs_of_nonneg ht.1] using this
  have h2 : ‖η L - η t‖ ≤ L - t := by
    have := hlip.dist_le_mul L (right_mem_Icc.2 hL.le) t ht
    rwa [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, abs_of_nonneg (by linarith [ht.2])]
      at this
  have h3 : ‖η L‖ ≤ ‖η t‖ + ‖η L - η t‖ := by
    simpa using norm_add_le (η t) (η L - η t)
  -- The point is determined by its distances from the end points.
  have h4 : ‖η t‖ = t := by linarith
  have h5 : ‖η L - η t‖ = L - t := by linarith
  have h6 : (0 : ℝ) ≤ t / L := div_nonneg ht.1 hL.le
  have := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (x := (0 : ℂ)) (y := η t) (z := η L) (r := t / L)
    (by rw [dist_zero_left, dist_zero_left, h, h4]; field_simp)
    (by rw [dist_comm, dist_eq_norm, dist_zero_left, h, h5]; field_simp)
  rw [this, AffineMap.lineMap_apply]
  simp

/-- **Equality in the problem of Dido.** Let `η` be a curve of unit speed on `[0, |c| θ]` with
`0 < θ ≤ 2π`, with the end points and the signed area of the arc `arc c` on `[0, θ]`. Then `η` is an
arc of a circle of the radius `|c|`. If `θ < 2π`, then the circle has the centre `c`
(`arc_injective`). -/
theorem eq_arc_of_hasUnitSpeedOn {c : ℂ} (hc : c ≠ 0) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 2 * π)
    (hη : HasUnitSpeedOn η (Icc 0 (‖c‖ * θ))) (h0 : η 0 = 0) (h1 : η (‖c‖ * θ) = arc c θ)
    (harea : signedArea η 0 (‖c‖ * θ) = ‖c‖ ^ 2 / 2 * (θ - Real.sin θ)) :
    ∃ c' : ℂ, ‖c'‖ = ‖c‖ ∧ ∀ t ∈ Icc 0 (‖c‖ * θ), η t = arc c' (t / ‖c‖) := by
  have hr : 0 < ‖c‖ := norm_pos_iff.2 hc
  set r := ‖c‖ with hrdef
  set b := r * θ with hb
  set T := 2 * π * r with hT
  have hb0 : 0 ≤ b := by positivity
  have hbT : b ≤ T := by rw [hb, hT]; nlinarith
  have hT0 : 0 < T := by positivity
  set Λ := completion η b c r⁻¹ θ
  have e1 : EqOn Λ η (Icc 0 b) := completion_eqOn_left η b c r⁻¹ θ
  have e2 : EqOn Λ (fun t => arc c (r⁻¹ * t + (θ - r⁻¹ * b))) (Icc b T) :=
    completion_eqOn_right h1 _ T
  have hk : ‖c‖ * |r⁻¹| = 1 := by rw [abs_of_pos (inv_pos.2 hr), ← hrdef]; field_simp
  have hs1 : HasUnitSpeedOn Λ (Icc 0 b) := fun s hs t ht => by
    rw [eVariationOn.eq_of_eqOn (e1.mono inter_subset_left)]; exact hη hs ht
  have hs2 : HasUnitSpeedOn Λ (Icc b T) := fun s hs t ht => by
    rw [eVariationOn.eq_of_eqOn (e2.mono inter_subset_left)]
    exact hasConstantSpeedOnWith_arc hk _ _ ordConnected_Icc hs ht
  have hs : HasUnitSpeedOn Λ (Icc 0 T) := HasUnitSpeedOn.Icc_Icc hs1 hs2
  have hclosed : Λ 0 = Λ T := by
    rw [e1 (left_mem_Icc.2 hb0), e2 (right_mem_Icc.2 hbT), h0]
    simp only
    rw [show r⁻¹ * T + (θ - r⁻¹ * b) = 2 * π by rw [hT, hb]; field_simp; ring, arc_two_pi]
  have hac {u v : ℝ} (huv : u ≤ v) (h : HasUnitSpeedOn Λ (Icc u v)) :
      AbsolutelyContinuousOnInterval Λ u v :=
    LipschitzOnWith.absolutelyContinuousOnInterval (K := 1)
      (by rw [uIcc_of_le huv]; exact h.lipschitzOnWith)
  have hA : signedArea Λ 0 T = π * r ^ 2 := by
    rw [← signedArea_add (hac hb0 hs1) (hac hbT hs2), signedArea_congr hb0 e1,
      signedArea_congr hbT e2, harea, signedArea_arc,
      show r⁻¹ * T + (θ - r⁻¹ * b) = 2 * π by rw [hT, hb]; field_simp; ring,
      show r⁻¹ * b + (θ - r⁻¹ * b) = θ by ring, Real.sin_two_pi,
      show r⁻¹ * (T - b) = 2 * π - θ by rw [hT, hb]; field_simp]
    ring
  have hlen : (eVariationOn Λ (Icc 0 T)).toReal = T := by
    have := hs (left_mem_Icc.2 hT0.le) (right_mem_Icc.2 hT0.le)
    rw [inter_self] at this
    rw [this]
    simp [hT0.le]
  have key := (hs.eVariationOn_toReal_sq_eq_four_pi_mul_abs_signedArea_iff hT0.le hclosed).1
    (by rw [hlen, hA, abs_of_pos (by positivity), hT]; ring)
  -- In both cases the curve is an arc with angular speed `k = ± 1 / r`.
  obtain ⟨c', k, hk', hc'⟩ : ∃ (c' : ℂ) (k : ℝ), (k = r⁻¹ ∨ k = -r⁻¹) ∧
      ∀ t ∈ Icc 0 T, Λ t = arc c' (k * t + 0) := by
    have hΛ0 : Λ 0 = 0 := (e1 (left_mem_Icc.2 hb0)).trans h0
    obtain ⟨c₁, w, h | h⟩ := key
    · refine ⟨c₁, r⁻¹, .inl rfl, fun t ht => ?_⟩
      have h2 := h 0 (left_mem_Icc.2 hT0.le)
      have hw : w = -c₁ := by
        rw [hΛ0] at h2
        simp only [ofReal_zero, mul_zero, zero_div, exp_zero, mul_one] at h2
        linear_combination -h2
      rw [h t ht, hw, arc]
      have : 2 * (π : ℂ) * I * t / ((T : ℝ) - (0 : ℝ)) = ((r⁻¹ * t + 0 : ℝ) : ℂ) * I := by
        have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
        have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
        rw [hT]
        push_cast
        field_simp
        ring
      rw [this]
      ring
    · refine ⟨c₁, -r⁻¹, .inr rfl, fun t ht => ?_⟩
      have h2 := h 0 (left_mem_Icc.2 hT0.le)
      have hw : w = -c₁ := by
        rw [hΛ0] at h2
        simp only [ofReal_zero, mul_zero, zero_div, neg_zero, exp_zero, mul_one] at h2
        linear_combination -h2
      rw [h t ht, hw, arc]
      have : -(2 * (π : ℂ) * I * t / ((T : ℝ) - (0 : ℝ))) = ((-r⁻¹ * t + 0 : ℝ) : ℂ) * I := by
        have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
        have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
        rw [hT]
        push_cast
        field_simp
        ring
      rw [this]
      ring
  have hA' : signedArea Λ 0 T = ‖c'‖ ^ 2 / 2 * (k * T) := by
    rw [signedArea_congr hT0.le hc', signedArea_arc]
    have : Real.sin (k * T + 0) = 0 := by
      rcases hk' with rfl | rfl
      · rw [show r⁻¹ * T + 0 = 2 * π by rw [hT]; field_simp; ring, Real.sin_two_pi]
      · rw [show -r⁻¹ * T + 0 = -(2 * π) by rw [hT]; field_simp; ring, Real.sin_neg,
          Real.sin_two_pi, neg_zero]
    rw [this]
    simp
  rw [hA] at hA'
  have hpos : 0 < π * r ^ 2 := by positivity
  rcases hk' with rfl | rfl
  · refine ⟨c', ?_, fun t ht => ?_⟩
    · have h2 : ‖c'‖ ^ 2 = r ^ 2 := by
        rw [show r⁻¹ * T = 2 * π by rw [hT]; field_simp] at hA'
        have : π * (‖c'‖ ^ 2 - r ^ 2) = 0 := by linear_combination -hA'
        have := (mul_eq_zero.1 this).resolve_left Real.pi_ne_zero
        linarith
      exact (sq_eq_sq₀ (norm_nonneg _) hr.le).1 h2
    · rw [← e1 ht, hc' t ⟨ht.1, ht.2.trans hbT⟩]
      congr 1
      ring
  · exfalso
    rw [show -r⁻¹ * T = -(2 * π) by rw [hT]; field_simp] at hA'
    have : 0 ≤ ‖c'‖ ^ 2 * π := by positivity
    nlinarith

/-- For `0 < θ < 2π` the end point of an arc determines the centre. -/
theorem arc_injective {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * π) :
    Function.Injective fun c => arc c θ := by
  refine fun c c' h => mul_right_cancel₀ (b := 1 - exp (θ * I)) ?_ h
  rw [sub_ne_zero, ne_comm, Ne, exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have h2 : θ = n * (2 * π) := by
    have := congrArg im hn
    simpa using this
  have h3 : (0 : ℝ) < n := by
    by_contra h
    nlinarith [Real.pi_pos]
  have h4 : (n : ℝ) < 1 := by
    by_contra h
    nlinarith [Real.pi_pos]
  have h5 : 0 < n := by exact_mod_cast h3
  have h6 : n < 1 := by exact_mod_cast h4
  omega

end TopComb.HeisenbergGroup
