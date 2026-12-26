module

public import TopComb.HeisenbergGroup.Basic
public import TopComb.HeisenbergGroup.Dido
import TopComb.CarnotCaratheodory.Curves
import TopComb.MetricCurves.FinslerLength
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Carnot–Carathéodory distance of the Heisenberg group

The projection of an admissible curve to the plane has the same length, and the difference of the
heights of the end points is the signed area of the projection. So the distance of `1` and
`p = (w, h)` is the smallest length of a plane curve from `0` to `w` with the signed area `h`, and
this is the problem of Dido (`TopComb.HeisenbergGroup.Dido`).

## Main results

* `exists_planar_of_edist_lt`, `edist_mk_le`: the distance in terms of plane curves.
* `dist_one_eq_mul`: if `|w| = |c (1 - e^{iθ})|` and `|h| = (|c|² / 2) (θ - sin θ)` with
  `θ ∈ [0, 2π]`, then the distance of `1` and `(w, h)` is `|c| θ`; every point with `h ≠ 0` has
  this form (`exists_arc`), and for `h = 0` the distance is `|w|` (`dist_one_of_height_eq_zero`).
* `dist_one_eq_of_planar_eq_zero`: the distance of `1` and `(0, h)` is `2 √(π |h|)`.
* `norm_planar_le_dist_one`, `two_pi_mul_abs_height_le`, `dist_one_le_add_sqrt`: **the comparison
  with a homogeneous gauge**, `max(|w|, √(2π |h|)) ≤ d(1, (w, h)) ≤ |w| + 2 √(π |h|)`.
* `arc_length_le_dist_add`: how the distance depends on the height.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 5.4.3.
-/

@[expose] public section

open Set MeasureTheory TauCeti Complex TopComb.CarnotCaratheodory TopComb.LengthStructures
open scoped Real ENNReal NNReal ComplexConjugate

namespace TopComb.HeisenbergGroup

/-- If the derivative of `f` is the integrand of the signed area of `η`, then the signed area is the
difference of the values of `f`. -/
theorem signedArea_eq_sub {η : ℝ → ℂ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (h : ∀ᵐ t, t ∈ uIoc a b →
      HasDerivAt f (((η t).re * (deriv η t).im - (η t).im * (deriv η t).re) / 2) t) :
    signedArea η a b = f b - f a := by
  rw [← hf.integral_eq_sub_of_ae_hasDerivAt h, signedArea_def, intervalIntegral.integral_div]

namespace Heis

/-! ### Admissible curves and their projections -/

/-- The projection `(x, y, z) ↦ x + i y` as a linear map. -/
noncomputable def planarCLM : ℝ × ℝ × ℝ →L[ℝ] ℂ :=
  (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

theorem planarCLM_apply (u : ℝ × ℝ × ℝ) : planarCLM u = ⟨u.1, u.2.1⟩ := rfl

@[simp] theorem planarCLM_coords (p : Heis) : planarCLM (coords p) = planar p := rfl

/-- **The projection of an admissible curve.** If the distance of `p` and `q` is less than `r`, then
there is a plane curve from `planar p` to `planar q` that is shorter than `r` and whose signed area
is the difference of the heights. -/
theorem exists_planar_of_edist_lt {p q : Heis} {r : ℝ≥0∞} (h : edist p q < r) :
    ∃ (η : ℝ → ℂ) (a b : ℝ), a ≤ b ∧ AbsolutelyContinuousOnInterval η a b ∧ η a = planar p ∧
      η b = planar q ∧ signedArea η a b = height q - height p ∧ eVariationOn η (Icc a b) < r := by
  obtain ⟨γ, a, b, hγ, h1, h2, h3⟩ := edist_lt_iff.1 h
  have hab : a ≤ b := hγ.le
  have hη : IsPiecewiseC1 (fun t => planarCLM (γ t)) a b := hγ.clm_comp planarCLM
  have hγac := absolutelyContinuousOnInterval_of_isPiecewiseC1 hγ
  -- The curve is admissible at almost all times.
  have hadm : ∀ᵐ t, t ∈ Ioc a b → (deriv γ t).2.2 = (γ t).1 * (deriv γ t).2.1 := by
    have hm : AEMeasurable (fun t => controlNorm leftFields (γ t) (deriv γ t))
        (volume.restrict (Ioc a b)) :=
      aemeasurable_controlNorm (U := univ)
        (fun i => (contDiff_leftFields (n := 0) i).continuous.continuousOn) measurableSet_Ioc
        (hγ.continuousOn.mono Ioc_subset_Icc_self) (mapsTo_univ _ _) (measurable_deriv γ)
    have h4 := ae_lt_top' hm (h3.trans_le le_top).ne
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 h4] with t ht htI
    by_contra h5
    exact (ht htI).ne (controlNorm_leftFields_of_ne h5)
  have hd := ae_differentiableAt_of_absolutelyContinuous hγac
  have hderiv {t : ℝ} (ht : DifferentiableAt ℝ γ t) :
      deriv (fun t => planarCLM (γ t)) t = ⟨(deriv γ t).1, (deriv γ t).2.1⟩ :=
    (planarCLM.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
  refine ⟨fun t => planarCLM (γ t), a, b, hab, absolutelyContinuousOnInterval_of_isPiecewiseC1 hη,
    by simp [h1], by simp [h2], ?_, ?_⟩
  · set f : ℝ → ℝ := fun t => (γ t).2.2 - (γ t).1 * (γ t).2.1 / 2 with hf
    have hfac : AbsolutelyContinuousOnInterval f a b :=
      hγac.comp_of_contDiffAt (φ := fun u : ℝ × ℝ × ℝ => u.2.2 - u.1 * u.2.1 / 2)
        fun x _ => by fun_prop
    rw [signedArea_eq_sub hfac, hf, height, height, ← h1, ← h2]
    filter_upwards [hadm, hd] with t h4 h5 ht
    rw [uIoc_of_le hab] at ht
    have h6 := (h5 (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self ht)).hasDerivAt
    have hx : HasDerivAt (fun t => (γ t).1) (deriv γ t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h6
    have hyz : HasDerivAt (fun t => (γ t).2) (deriv γ t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h6
    have hy : HasDerivAt (fun t => (γ t).2.1) (deriv γ t).2.1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hyz
    have hz : HasDerivAt (fun t => (γ t).2.2) (deriv γ t).2.2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hyz
    refine (hz.sub ((hx.mul hy).div_const 2)).congr_deriv ?_
    rw [hderiv h6.differentiableAt, planarCLM_apply, h4 ht]
    simp only
    ring
  · refine lt_of_eq_of_lt ?_ h3
    rw [hη.eVariationOn_eq]
    refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
    filter_upwards [hadm, hd] with t h4 h5 ht
    rw [controlNorm_leftFields_of_eq (h4 ht),
      hderiv (h5 (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self ht))]

/-- **The lift of a plane curve.** For a continuously differentiable plane curve `η` on `[a, b]` the
distance of the points `(η a, h)` and `(η b, h + A)` is at most the length of `η`, if `A` is the
signed area of `η`. -/
theorem edist_mk_le {η : ℝ → ℂ} (hη : ContDiff ℝ 1 η) {a b : ℝ} (hab : a ≤ b) (h : ℝ) :
    edist (mk (η a) h) (mk (η b) (h + signedArea η a b)) ≤ eVariationOn η (Icc a b) := by
  have hc : Continuous (deriv η) := hη.continuous_deriv le_rfl
  set g : ℝ → ℝ := fun t => ((η t).re * (deriv η t).im - (η t).im * (deriv η t).re) / 2 with hg
  have hgc : Continuous g := by
    have := hη.continuous
    fun_prop
  have hA (t : ℝ) : HasDerivAt (fun t => signedArea η a t) (g t) t := by
    have h1 : (fun t => signedArea η a t) = fun t => ∫ s in a..t, g s := by
      ext t
      rw [signedArea_def, ← intervalIntegral.integral_div]
    rw [h1]
    exact hgc.integral_hasStrictDerivAt a t |>.hasDerivAt
  have hA1 : ContDiff ℝ 1 fun t => signedArea η a t := by
    refine contDiff_one_iff_deriv.2 ⟨fun t => (hA t).differentiableAt, ?_⟩
    rwa [show deriv (fun t => signedArea η a t) = g from funext fun t => (hA t).deriv]
  set γ : ℝ → ℝ × ℝ × ℝ := fun t =>
    ((η t).re, (η t).im, h + signedArea η a t + (η t).re * (η t).im / 2) with hγ
  have hre : ContDiff ℝ 1 fun t => (η t).re := reCLM.contDiff.comp hη
  have him : ContDiff ℝ 1 fun t => (η t).im := imCLM.contDiff.comp hη
  have hγ1 : ContDiff ℝ 1 γ :=
    hre.prodMk (him.prodMk ((contDiff_const.add hA1).add ((hre.mul him).div_const 2)))
  have hηp : IsPiecewiseC1 η a b := .of hab hη.contDiffOn
  refine le_of_forall_gt fun r hr => edist_lt_iff.2 ⟨γ, a, b, .of hab hγ1.contDiffOn, ?_, ?_, ?_⟩
  · simp [hγ, coords_mk]
  · simp [hγ, coords_mk]
  · refine lt_of_eq_of_lt ?_ hr
    rw [hηp.eVariationOn_eq]
    refine lintegral_congr fun t => ?_
    have h1 : HasDerivAt η (deriv η t) t := (hη.differentiable one_ne_zero t).hasDerivAt
    have h2 : HasDerivAt (fun t => (η t).re) (deriv η t).re t :=
      reCLM.hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun t => (η t).im) (deriv η t).im t :=
      imCLM.hasFDerivAt.comp_hasDerivAt t h1
    have h4 : HasDerivAt γ ((deriv η t).re, (deriv η t).im,
        g t + ((deriv η t).re * (η t).im + (η t).re * (deriv η t).im) / 2) t :=
      h2.prodMk (h3.prodMk (((hA t).const_add h).add ((h2.mul h3).div_const 2)))
    rw [h4.deriv, controlNorm_leftFields_of_eq]
    · simp only [hγ, hg]
      ring

/-! ### The distance from the identity -/

/-- The projection of a curve from the identity to `p`. -/
theorem exists_planar_of_dist_lt {p : Heis} {r : ℝ} (h : dist 1 p < r) :
    ∃ (η : ℝ → ℂ) (a b : ℝ), a ≤ b ∧ AbsolutelyContinuousOnInterval η a b ∧ η a = 0 ∧
      η b = planar p ∧ signedArea η a b = height p ∧
        (eVariationOn η (Icc a b)).toReal < r := by
  have hr : 0 < r := dist_nonneg.trans_lt h
  obtain ⟨η, a, b, h1, h2, h3, h4, h5, h6⟩ :=
    exists_planar_of_edist_lt (p := 1) (q := p) (r := ENNReal.ofReal r)
      (by rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr])
  refine ⟨η, a, b, h1, h2, by simpa using h3, h4, by simpa using h5, ?_⟩
  rwa [← ENNReal.lt_ofReal_iff_toReal_lt (h6.trans ENNReal.ofReal_lt_top).ne]

/-- The projection to the plane does not increase distances. -/
theorem norm_planar_le_dist_one (p : Heis) : ‖planar p‖ ≤ dist 1 p := by
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨η, a, b, h1, h2, h3, h4, -, h6⟩ := exists_planar_of_dist_lt hr
  refine lt_of_le_of_lt ?_ h6
  have hfin : eVariationOn η (Icc a b) ≠ ∞ := by
    simpa [uIcc_of_le h1, BoundedVariationOn] using h2.boundedVariationOn
  have := eVariationOn.edist_le η (left_mem_Icc.2 h1) (right_mem_Icc.2 h1)
  rw [h3, h4, edist_dist, dist_zero_left] at this
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 this

theorem dist_planar_le (p q : Heis) : dist (planar p) (planar q) ≤ dist p q := by
  rw [dist_eq_dist_one p q, dist_comm, dist_eq_norm, ← planar_inv_mul]
  exact norm_planar_le_dist_one _

theorem lipschitzWith_planar : LipschitzWith 1 planar :=
  LipschitzWith.of_dist_le_mul fun p q => by simpa using dist_planar_le p q

/-- **The height and the distance**: `2π |h| ≤ d(1, (w, h))²`. -/
theorem two_pi_mul_abs_height_le (p : Heis) : 2 * π * |height p| ≤ dist 1 p ^ 2 := by
  have key : ∀ r, dist 1 p < r → √(2 * π * |height p|) ≤ r := fun r hr => by
    obtain ⟨η, a, b, h1, h2, h3, -, h5, h6⟩ := exists_planar_of_dist_lt hr
    have h7 := two_pi_mul_abs_signedArea_le h1 h2 h3
    rw [h5] at h7
    exact ((Real.sqrt_le_sqrt h7).trans_eq (Real.sqrt_sq ENNReal.toReal_nonneg)).trans h6.le
  have := le_of_forall_gt_imp_ge_of_dense key
  rwa [Real.sqrt_le_left dist_nonneg] at this

/-- **How the distance depends on the height.** Let the projection of `p` be the end point of an arc
of the circle with centre `c` through `0` with the angle `θ ∈ [0, 2π]`. If the height of `p` is by
`v` smaller than the signed area of the arc, then the length of the arc is at most
`d(1, p) + 2 v / |c|`. -/
theorem arc_length_le_dist_add {p : Heis} {c : ℂ} (hc : c ≠ 0) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π))
    (hp : planar p = arc c θ) {v : ℝ} (hv : 0 ≤ v)
    (h : ‖c‖ ^ 2 / 2 * (θ - Real.sin θ) - height p ≤ v) :
    ‖c‖ * θ ≤ dist 1 p + 2 * v / ‖c‖ := by
  refine le_of_forall_gt_imp_ge_of_dense fun r' hr' => ?_
  have hr : dist 1 p < r' - 2 * v / ‖c‖ := by linarith
  obtain ⟨η, a, b, h1, h2, h3, h4, h5, h6⟩ := exists_planar_of_dist_lt hr
  have key := isoperimetric_arc_completion hθ h1 h2 h3 (h4.trans hp)
  rw [h5] at key
  set L := (eVariationOn η (Icc a b)).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hR : 0 < ‖c‖ := norm_pos_iff.2 hc
  set R := ‖c‖
  have hX : 0 ≤ L + R * (2 * π - θ) :=
    add_nonneg hL (mul_nonneg hR.le (by linarith [hθ.2]))
  suffices h7 : 2 * π * R - 2 * v / R ≤ L + R * (2 * π - θ) by linarith
  by_cases h8 : 2 * π * R - 2 * v / R ≤ 0
  · exact h8.trans hX
  push Not at h8
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ hX)
  refine le_trans ?_ key
  have h9 : v ≤ π * R ^ 2 := by
    have : 2 * v / R < 2 * π * R := by linarith
    rw [div_lt_iff₀ hR] at this
    nlinarith
  have h10 := le_abs_self (π * R ^ 2 - (R ^ 2 / 2 * (θ - Real.sin θ) - height p))
  have h11 : 4 * π * (π * R ^ 2 - v) ≤
      4 * π * |π * R ^ 2 - (R ^ 2 / 2 * (θ - Real.sin θ) - height p)| := by
    gcongr
    linarith
  refine le_trans ?_ h11
  have h12 : (2 * π * R - 2 * v / R) ^ 2 =
      4 * π * (π * R ^ 2 - v) - 4 * v / R ^ 2 * (π * R ^ 2 - v) := by
    field_simp
    ring
  rw [h12]
  have : 0 ≤ 4 * v / R ^ 2 * (π * R ^ 2 - v) := mul_nonneg (by positivity) (by linarith)
  linarith

/-- The end point of an arc: the point over `arc c θ` whose height is the signed area. -/
theorem dist_one_arc_le (c : ℂ) {θ : ℝ} (hθ : 0 ≤ θ) :
    dist 1 (mk (arc c θ) (‖c‖ ^ 2 / 2 * (θ - Real.sin θ))) ≤ ‖c‖ * θ := by
  have h := edist_mk_le (contDiff_arc c 1 0) hθ 0
  have h1 : mk (arc c (1 * 0 + 0)) 0 = 1 := by ext1 <;> simp
  rw [h1, signedArea_arc, eVariationOn_arc _ _ _ hθ, edist_dist] at h
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  simpa using h2

/-- **The distance in terms of arcs.** If `p` has the projection `arc c θ` and the height
`(|c|² / 2) (θ - sin θ)` with `θ ∈ [0, 2π]`, then the distance of `1` and `p` is the length `|c| θ`
of the arc. -/
theorem dist_one_eq_of_arc {p : Heis} {c : ℂ} {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π))
    (hp : planar p = arc c θ) (hh : height p = ‖c‖ ^ 2 / 2 * (θ - Real.sin θ)) :
    dist 1 p = ‖c‖ * θ := by
  refine le_antisymm ?_ ?_
  · rw [← mk_planar_height p, hp, hh]
    exact dist_one_arc_le c hθ.1
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simpa using arc_length_le_dist_add hc hθ hp le_rfl (by linarith)

/-- The distance of `1` and a point `(w, 0)` is `|w|`. -/
theorem dist_one_of_height_eq_zero {p : Heis} (h : height p = 0) : dist 1 p = ‖planar p‖ := by
  refine le_antisymm ?_ (norm_planar_le_dist_one p)
  set w := planar p with hw
  have hη : ContDiff ℝ 1 fun t : ℝ => (t : ℂ) * w := ofRealCLM.contDiff.mul contDiff_const
  have hd (t : ℝ) : deriv (fun t : ℝ => (t : ℂ) * w) t = w := by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const w).deriv
  have h1 := edist_mk_le hη zero_le_one 0
  have h2 : signedArea (fun t : ℝ => (t : ℂ) * w) 0 1 = 0 := by
    have (t : ℝ) : ((t : ℂ) * w).re * w.im - ((t : ℂ) * w).im * w.re = 0 := by
      simp
      ring
    simp only [signedArea_def, hd, this]
    simp
  have h3 : eVariationOn (fun t : ℝ => (t : ℂ) * w) (Icc 0 1) = ENNReal.ofReal ‖w‖ := by
    have : IsPiecewiseC1 (fun t : ℝ => (t : ℂ) * w) 0 1 := .of zero_le_one hη.contDiffOn
    rw [this.eVariationOn_eq]
    simp [hd]
  have h4 : mk (((0 : ℝ) : ℂ) * w) 0 = 1 := by ext1 <;> simp
  have h5 : mk (((1 : ℝ) : ℂ) * w) 0 = p := by ext1 <;> simp [h, hw]
  rw [h2, h3, add_zero, h4, h5, edist_dist] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h1

/-- **The distance of two points of a vertical line**: the distance of `1` and `(0, h)` is
`2 √(π |h|)`, the length of a circle that encloses the area `|h|`. -/
theorem dist_one_eq_of_planar_eq_zero {p : Heis} (h : planar p = 0) :
    dist 1 p = 2 * √(π * |height p|) := by
  wlog hh : 0 ≤ height p generalizing p
  · have := this (p := reflection p) (by simp [h]) (by simp; linarith)
    rwa [dist_one_reflection, height_reflection, abs_neg] at this
  set r := √(height p / π) with hr
  have h1 : r ^ 2 = height p / π := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  rw [dist_one_eq_of_arc (c := (r : ℂ)) (θ := 2 * π) ⟨by positivity, le_rfl⟩ (by simp [h]) ?_]
  · rw [norm_real, Real.norm_of_nonneg hr0, abs_of_nonneg hh]
    have h2 : √(π * height p) = π * r := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      calc π * height p = π ^ 2 * (height p / π) := by field_simp
        _ = π * r * (π * r) := by rw [← h1]; ring
    rw [h2]
    ring
  · rw [norm_real, Real.norm_of_nonneg hr0, h1]
    simp
    field_simp

/-- **The upper estimate by a homogeneous gauge**: `d(1, (w, h)) ≤ |w| + 2 √(π |h|)`. -/
theorem dist_one_le_add_sqrt (p : Heis) : dist 1 p ≤ ‖planar p‖ + 2 * √(π * |height p|) := by
  have h1 : p = mk (planar p) 0 * mk 0 (height p) := by
    ext1 <;> simp [height_mul]
  have h2 := dist_one_mul_le (mk (planar p) 0) (mk 0 (height p))
  rwa [← h1, dist_one_of_height_eq_zero (height_mk _ _),
    dist_one_eq_of_planar_eq_zero (planar_mk _ _), planar_mk, height_mk] at h2

/-! ### Every point is the end point of an arc -/

/-- For every ratio there is an arc: the function `(1 - cos θ) / (θ - sin θ)` takes all
nonnegative values on `(0, 2π]`. -/
theorem exists_angle {A h : ℝ} (hA : 0 ≤ A) (hh : 0 < h) :
    ∃ θ ∈ Ioc 0 (2 * π), A * (θ - Real.sin θ) = 4 * h * (1 - Real.cos θ) := by
  set f : ℝ → ℝ := fun θ => A * (θ - Real.sin θ) - 4 * h * (1 - Real.cos θ) with hf
  -- For small angles the function is negative.
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ A * δ ≤ h :=
    ⟨min 1 (h / (A + 1)), by positivity, min_le_left _ _, by
      calc A * min 1 (h / (A + 1)) ≤ A * (h / (A + 1)) := by gcongr; exact min_le_right _ _
        _ ≤ h := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith⟩
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_four
  have h1 : f δ ≤ 0 := by
    have h2 : δ - Real.sin δ ≤ δ ^ 3 / 4 := by
      have := Real.sin_gt_sub_cube hδ0
      have : 0 < δ ^ 3 := by positivity
      linarith
    have h3 : δ ^ 2 / 8 ≤ 1 - Real.cos δ := by
      have h4 : 2 / π * (δ / 2) ≤ Real.sin (δ / 2) :=
        Real.mul_le_sin (by positivity) (by linarith)
      have h5 : δ / 4 ≤ Real.sin (δ / 2) := by
        refine le_trans ?_ h4
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h6 : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
        have h7 := Real.cos_two_mul (δ / 2)
        rw [mul_div_cancel₀ δ two_ne_zero] at h7
        linarith [Real.cos_sq_add_sin_sq (δ / 2)]
      nlinarith
    have h7 : A * (δ - Real.sin δ) ≤ A * (δ ^ 3 / 4) := by gcongr
    have h8 : 4 * h * (δ ^ 2 / 8) ≤ 4 * h * (1 - Real.cos δ) := by gcongr
    have h9 : A * (δ ^ 3 / 4) ≤ 4 * h * (δ ^ 2 / 8) := by nlinarith [sq_nonneg δ]
    simp only [hf]
    linarith
  have h2 : 0 ≤ f (2 * π) := by simp [hf]; positivity
  obtain ⟨θ, hθ, h3⟩ := intermediate_value_Icc (by linarith : δ ≤ 2 * π)
    (f := f) (by fun_prop) ⟨h1, h2⟩
  exact ⟨θ, ⟨hδ0.trans_le hθ.1, hθ.2⟩, by simp only [hf] at h3; linarith⟩

theorem sub_sin_pos {θ : ℝ} (h : 0 < θ) : 0 < θ - Real.sin θ := sub_pos.2 (Real.sin_lt h)

/-- A point `w` with `|w|² = 2 r² (1 - cos θ)` is the end point of an arc of the radius `r` with the
angle `θ`. -/
theorem exists_center {w : ℂ} {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc 0 (2 * π))
    (hw : ‖w‖ ^ 2 = 2 * r ^ 2 * (1 - Real.cos θ)) : ∃ c : ℂ, ‖c‖ = r ∧ w = arc c θ := by
  have hr' : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_of_nonneg hr]
  rcases hθ.1.eq_or_lt with rfl | h0
  · exact ⟨r, hr', by simpa using hw⟩
  rcases hθ.2.eq_or_lt with rfl | hlt
  · exact ⟨r, hr', by simpa using hw⟩
  have hne : (1 : ℂ) - exp (θ * I) ≠ 0 := fun h => by
    have := arc_injective h0 hlt (a₁ := 0) (a₂ := 1) (by simp [arc, h])
    exact zero_ne_one this
  set c := w / (1 - exp (θ * I)) with hc
  have hwc : w = arc c θ := by rw [arc, hc, div_mul_cancel₀ _ hne]
  have h2 : 0 < 1 - Real.cos θ := by
    have h3 := norm_arc_sq 1 θ
    have h4 : 0 < ‖arc 1 θ‖ ^ 2 := by
      have : arc 1 θ ≠ 0 := by simpa [arc] using hne
      positivity
    rw [h3] at h4
    simpa using h4
  refine ⟨c, ?_, hwc⟩
  have h4 := norm_arc_sq c θ
  rw [← hwc, hw] at h4
  have h5 : r ^ 2 = ‖c‖ ^ 2 := by
    have : (r ^ 2 - ‖c‖ ^ 2) * (1 - Real.cos θ) = 0 := by linear_combination h4 / 2
    linarith [(mul_eq_zero.1 this).resolve_right h2.ne']
  exact ((sq_eq_sq₀ hr (norm_nonneg _)).1 h5).symm

/-- **The parameters of a point.** For a point `(w, h)` with `h ≠ 0` there are a radius `r > 0` and
an angle `θ ∈ (0, 2π]` with `|w|² = 2 r² (1 - cos θ)` and `|h| = (r² / 2) (θ - sin θ)`. -/
theorem exists_radius_angle {p : Heis} (hp : height p ≠ 0) : ∃ r θ : ℝ, 0 < r ∧
    θ ∈ Ioc 0 (2 * π) ∧ ‖planar p‖ ^ 2 = 2 * r ^ 2 * (1 - Real.cos θ) ∧
      |height p| = r ^ 2 / 2 * (θ - Real.sin θ) := by
  have hp' := abs_pos.2 hp
  obtain ⟨θ, hθ, h⟩ := exists_angle (sq_nonneg ‖planar p‖) hp'
  have h1 := sub_sin_pos hθ.1
  have hr2 : √(2 * |height p| / (θ - Real.sin θ)) ^ 2 = 2 * |height p| / (θ - Real.sin θ) :=
    Real.sq_sqrt (by positivity)
  have hh : |height p| = √(2 * |height p| / (θ - Real.sin θ)) ^ 2 / 2 * (θ - Real.sin θ) := by
    rw [hr2]
    field_simp
  refine ⟨√(2 * |height p| / (θ - Real.sin θ)), θ, Real.sqrt_pos.2 (by positivity), hθ, ?_, hh⟩
  set r := √(2 * |height p| / (θ - Real.sin θ))
  have : (‖planar p‖ ^ 2 - 2 * r ^ 2 * (1 - Real.cos θ)) * (θ - Real.sin θ) = 0 := by
    linear_combination h + (-4) * (1 - Real.cos θ) * hh.symm
  linarith [(mul_eq_zero.1 this).resolve_right h1.ne']

/-- **Every point with positive height is the end point of an arc** of a circle through `0`, with an
angle in `(0, 2π]`, whose signed area is the height. -/
theorem exists_arc {p : Heis} (hp : 0 < height p) : ∃ (c : ℂ) (θ : ℝ), c ≠ 0 ∧ θ ∈ Ioc 0 (2 * π) ∧
    planar p = arc c θ ∧ height p = ‖c‖ ^ 2 / 2 * (θ - Real.sin θ) := by
  obtain ⟨r, θ, hr, hθ, h1, h2⟩ := exists_radius_angle hp.ne'
  obtain ⟨c, rfl, h3⟩ := exists_center hr.le ⟨hθ.1.le, hθ.2⟩ h1
  exact ⟨c, θ, norm_pos_iff.1 hr, hθ, h3, by rw [← h2, abs_of_pos hp]⟩

/-- **The formula for the distance.** If `|w|² = 2 r² (1 - cos θ)` and `|h| = (r² / 2) (θ - sin θ)`
with `r ≥ 0` and `θ ∈ [0, 2π]`, then the distance of `1` and `(w, h)` is `r θ`. -/
theorem dist_one_eq_mul {p : Heis} {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc 0 (2 * π))
    (h1 : ‖planar p‖ ^ 2 = 2 * r ^ 2 * (1 - Real.cos θ))
    (h2 : |height p| = r ^ 2 / 2 * (θ - Real.sin θ)) : dist 1 p = r * θ := by
  wlog hh : 0 ≤ height p generalizing p
  · have := this (p := reflection p) (by simpa using h1) (by simpa using h2) (by simp; linarith)
    rwa [dist_one_reflection] at this
  obtain ⟨c, rfl, h3⟩ := exists_center hr hθ h1
  exact dist_one_eq_of_arc hθ h3 (by rw [← h2, abs_of_nonneg hh])

/-- The distance of `1` and `(w, h)` depends only on `|w|` and `|h|`. -/
theorem dist_one_congr {p q : Heis} (h1 : ‖planar p‖ = ‖planar q‖)
    (h2 : |height p| = |height q|) : dist 1 p = dist 1 q := by
  rcases eq_or_ne (height p) 0 with h0 | h0
  · have h3 : height q = 0 := by simpa [h0] using h2.symm
    rw [dist_one_of_height_eq_zero h0, dist_one_of_height_eq_zero h3, h1]
  · obtain ⟨r, θ, hr, hθ, h3, h4⟩ := exists_radius_angle h0
    have hθ' : θ ∈ Icc 0 (2 * π) := ⟨hθ.1.le, hθ.2⟩
    rw [dist_one_eq_mul hr.le hθ' h3 h4, dist_one_eq_mul hr.le hθ' (h1 ▸ h3) (h2 ▸ h4)]

/-- **How the distance depends on the height.** For two points over the same point of the plane,
`d(1, q) ≤ d(1, p) + 4π |h(p) - h(q)| / d(1, q)`. -/
theorem dist_one_le_add_div {p q : Heis} (h : planar p = planar q) :
    dist 1 q ≤ dist 1 p + 4 * π * |height p - height q| / dist 1 q := by
  wlog hh : 0 ≤ height q generalizing p q
  · have h1 := this (p := reflection p) (q := reflection q) (by simp [h]) (by simp; linarith)
    simp only [dist_one_reflection, height_reflection] at h1
    rwa [show -height p - -height q = -(height p - height q) by ring, abs_neg] at h1
  rcases hh.eq_or_lt with h0 | h0
  · rw [dist_one_of_height_eq_zero (p := q) h0.symm, ← h]
    exact (norm_planar_le_dist_one p).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨c, θ, hc, hθ, h1, h2⟩ := exists_arc h0
  have hR : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hθ' : θ ∈ Icc 0 (2 * π) := ⟨hθ.1.le, hθ.2⟩
  have h3 : dist 1 q = ‖c‖ * θ := dist_one_eq_of_arc hθ' h1 h2
  have h4 := arc_length_le_dist_add hc hθ' (h.trans h1) (abs_nonneg (height p - height q))
    (by rw [← h2, abs_sub_comm]; exact le_abs_self _)
  rw [← h3] at h4
  refine h4.trans (add_le_add le_rfl ?_)
  have h5 : 0 < dist 1 q := by rw [h3]; exact mul_pos hR hθ.1
  rw [div_le_div_iff₀ hR h5, h3]
  calc 2 * |height p - height q| * (‖c‖ * θ) ≤ 2 * |height p - height q| * (‖c‖ * (2 * π)) := by
        gcongr
        exact hθ.2
    _ = 4 * π * |height p - height q| * ‖c‖ := by ring

/-! ### The formula with the half angle -/

/-- The function `φ / sin φ` is strictly increasing on `(0, π)`. -/
theorem div_sin_lt_div_sin {φ ψ : ℝ} (h0 : 0 < φ) (h1 : φ < ψ) (h2 : ψ < π) :
    φ / Real.sin φ < ψ / Real.sin ψ := by
  have hφ := Real.sin_pos_of_pos_of_lt_pi h0 (h1.trans h2)
  have hψ := Real.sin_pos_of_pos_of_lt_pi (h0.trans h1) h2
  have hψ0 : 0 < ψ := h0.trans h1
  rw [div_lt_div_iff₀ hφ hψ]
  have h3 := strictConcaveOn_sin_Icc.2 (left_mem_Icc.2 Real.pi_pos.le) ⟨hψ0.le, h2.le⟩ hψ0.ne
    (sub_pos.2 ((div_lt_one hψ0).2 h1)) (div_pos h0 hψ0) (sub_add_cancel 1 (φ / ψ))
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at h3
  rw [div_mul_cancel₀ _ hψ0.ne', div_mul_eq_mul_div, div_lt_iff₀ hψ0] at h3
  linarith

/-- **The explicit formula for the distance.** If `w ≠ 0` and `h ≠ 0`, then the distance of `1` and
`(w, h)` is `|w| φ / sin φ`, where `φ ∈ (0, π)` is determined by
`4 |h| sin² φ = |w|² (φ - sin φ cos φ)` (`existsUnique_halfAngle`). -/
theorem dist_one_eq_mul_div_sin {p : Heis} {φ : ℝ} (hφ : φ ∈ Ioo 0 π)
    (h : 4 * |height p| * Real.sin φ ^ 2 =
      ‖planar p‖ ^ 2 * (φ - Real.sin φ * Real.cos φ)) :
    dist 1 p = ‖planar p‖ * (φ / Real.sin φ) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have h1 := Real.sin_sq_add_cos_sq φ
  rw [dist_one_eq_mul (r := ‖planar p‖ / (2 * Real.sin φ)) (θ := 2 * φ) (by positivity)
    ⟨by linarith [hφ.1], by linarith [hφ.2]⟩]
  · field_simp
  · rw [Real.cos_two_mul]
    field_simp
    linear_combination (2 * ‖planar p‖ ^ 2) * h1
  · rw [Real.sin_two_mul]
    field_simp
    linear_combination h

theorem existsUnique_halfAngle {p : Heis} (hw : planar p ≠ 0) (hh : height p ≠ 0) :
    ∃! φ : ℝ, φ ∈ Ioo 0 π ∧
      4 * |height p| * Real.sin φ ^ 2 = ‖planar p‖ ^ 2 * (φ - Real.sin φ * Real.cos φ) := by
  have hw' : 0 < ‖planar p‖ := norm_pos_iff.2 hw
  obtain ⟨θ, hθ, h⟩ := exists_angle (sq_nonneg ‖planar p‖) (abs_pos.2 hh)
  have hθ' : θ < 2 * π := by
    refine hθ.2.lt_of_ne fun h0 => ?_
    rw [h0] at h
    simp [Real.pi_ne_zero, hw] at h
  refine ⟨θ / 2, ⟨⟨by linarith [hθ.1], by linarith⟩, ?_⟩, fun φ ⟨hφ, h1⟩ => ?_⟩
  · have h2 := Real.sin_two_mul (θ / 2)
    have h3 := Real.cos_two_mul (θ / 2)
    have h4 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero] at h2 h3
    rw [h2, h3] at h
    linear_combination (-1 / 2) * h + 4 * |height p| * h4
  · -- Both angles give the same distance.
    have key : 4 * |height p| * Real.sin (θ / 2) ^ 2 =
        ‖planar p‖ ^ 2 * (θ / 2 - Real.sin (θ / 2) * Real.cos (θ / 2)) := by
      have h2 := Real.sin_two_mul (θ / 2)
      have h3 := Real.cos_two_mul (θ / 2)
      have h4 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [mul_div_cancel₀ θ two_ne_zero] at h2 h3
      rw [h2, h3] at h
      linear_combination (-1 / 2) * h + 4 * |height p| * h4
    have hI : θ / 2 ∈ Ioo 0 π := ⟨by linarith [hθ.1], by linarith⟩
    have h2 := (dist_one_eq_mul_div_sin hφ h1).symm.trans (dist_one_eq_mul_div_sin hI key)
    have h3 := mul_left_cancel₀ hw'.ne' h2
    rcases lt_trichotomy φ (θ / 2) with h4 | h4 | h4
    · exact absurd h3 (div_sin_lt_div_sin hφ.1 h4 hI.2).ne
    · exact h4
    · exact absurd h3 (div_sin_lt_div_sin hI.1 h4 hφ.2).ne'

end Heis

end TopComb.HeisenbergGroup
