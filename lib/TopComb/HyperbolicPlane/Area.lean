module

public import TopComb.HyperbolicPlane.PolarCoordinates
public import TopComb.MetricVolume.HausdorffVolume
public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Distance
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.GaussBonnet
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Area in the hyperbolic plane

The area is the two-dimensional Hausdorff measure `μHE[2]`, normalized by the unit square of the
Euclidean plane. On the upper half-plane it is the measure with the density `1 / y²`, on the disc of
curvature `-1` the measure with the density `4 / (1 - |z|²)²`. The scaled space `ScaledSpace c ℍ` is
the hyperbolic plane of curvature `-1 / c²`.

## Main results

* `volume_eq_euclideanHausdorffMeasure`: the area of `ℍ` is Mathlib's measure on `ℍ`.
* `euclideanHausdorffMeasure_image_toScaled`: areas in scaled spaces.
* `euclideanHausdorffMeasure_disc_eq_lintegral`: the density `4 / (1 - |z|²)²` of the disc.
* `volume_ball_upperHalfPlane`: a disc of radius `r` has the area `2 π (cosh r - 1)`.
* `gaussBonnet_triangle`, `gaussBonnet_convexPolygon`: `k S = α + β + γ - π` for triangles in the
  plane of curvature `k = -1 / c²`, and the formula for convex polygons, also with vertices at
  infinity.
* `area_triangle_lt`, `area_convexPolygon_three_eq_iff`: the area of a triangle is less than
  `π / |k|`; the bound is attained exactly if all vertices are at infinity.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS 2001, Sections 5.3.1 and
  5.3.5, Theorem 5.3.32, Exercises 5.3.33 and 5.3.34.
-/

@[expose] public section

open Set Filter Complex TauCeti MeasureTheory Measure TopComb.MetricConvergence
  TopComb.MetricVolume
open scoped UpperHalfPlane ComplexConjugate ENNReal NNReal Manifold

noncomputable section

namespace TopComb.HyperbolicPlane

/-! ### The measure of the upper half-plane -/

/-- **The area of the hyperbolic plane.** The two-dimensional Hausdorff measure of the hyperbolic
distance is the measure with the density `1 / y²`. -/
theorem volume_eq_euclideanHausdorffMeasure : (volume : Measure ℍ) = μHE[2] := by
  rw [← UpperHalfPlane.riemannianVolume_eq_volume, riemannianVolume_eq_euclideanHausdorffMeasure,
    Complex.finrank_real_complex]

theorem euclideanHausdorffMeasure_upperHalfPlane_eq_lintegral (s : Set ℍ) :
    μHE[2] s = ∫⁻ z in ((↑) : ℍ → ℂ) '' s, ENNReal.ofReal (1 / z.im ^ 2) := by
  rw [← volume_eq_euclideanHausdorffMeasure, UpperHalfPlane.volume_eq_lintegral]
  refine lintegral_congr fun z ↦ ?_
  rw [← sq_abs, ← Real.norm_eq_abs, ← coe_nnNorm, ← ENNReal.ofReal_coe_nnreal]
  congr 1
  push_cast
  rw [div_pow, one_pow]

/-! ### Scaling -/

section Scaling

/-- The Borel sets of a scaled space. -/
instance {c : ℝ} {X : Type*} [PseudoMetricSpace X] : MeasurableSpace (ScaledSpace c X) := borel _

instance {c : ℝ} {X : Type*} [PseudoMetricSpace X] : BorelSpace (ScaledSpace c X) := ⟨rfl⟩

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {c : ℝ}

/-- Multiplying all distances by `c` multiplies the `d`-dimensional volume by `|c| ^ d`. -/
theorem euclideanHausdorffMeasure_image_toScaled [NeZero c] (d : ℕ) (s : Set X) :
    μHE[d] (toScaled c '' s) = ENNReal.ofReal |c| ^ d * μHE[d] s := by
  have hc : c ≠ 0 := NeZero.ne c
  have h0 : ENNReal.ofReal |c| = ((‖c‖₊ : ℝ≥0) : ℝ≥0∞) := by
    rw [← Real.norm_eq_abs, ofReal_norm, eNorm_eq_nnNorm]
  have h1 : (‖c‖₊ : ℝ≥0∞) ≠ 0 := by simpa using hc
  rw [h0]
  apply le_antisymm
  · have := euclideanHausdorffMeasure_image_le_image (K := ‖c‖₊) (f := toScaled c) (g := id)
      (s := s) (fun x _ y _ ↦ (edist_toScaled c x y).le) d
    rwa [image_id] at this
  · have h2 := euclideanHausdorffMeasure_image_le_image (K := ‖c‖₊⁻¹) (f := id) (g := toScaled c)
      (s := s) (fun x _ y _ ↦ by
        rw [edist_toScaled, ENNReal.coe_inv (by simpa using hc), eNorm_eq_nnNorm, ← mul_assoc,
          ENNReal.inv_mul_cancel h1 ENNReal.coe_ne_top, one_mul, id, id]) d
    rw [image_id, ENNReal.coe_inv (by simpa using hc)] at h2
    calc (‖c‖₊ : ℝ≥0∞) ^ d * μHE[d] s
        ≤ (‖c‖₊ : ℝ≥0∞) ^ d * (((‖c‖₊ : ℝ≥0∞)⁻¹) ^ d * μHE[d] (toScaled c '' s)) := by gcongr
      _ = μHE[d] (toScaled c '' s) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel h1 ENNReal.coe_ne_top, one_pow,
            one_mul]

end Scaling

/-! ### The measure of the disc -/

/-- **The area of the disc of curvature `-1`** has the density `4 / (1 - |z|²)²` with respect to the
Euclidean area. -/
theorem euclideanHausdorffMeasure_disc_eq_lintegral {s : Set (ScaledSpace 2 PoincareDisc)}
    (hs : MeasurableSet s) :
    μHE[2] s = ∫⁻ z in discCoe '' s, ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2) := by
  let t : Set ℍ := inversionIsometryEquiv ⁻¹' s
  have ht : MeasurableSet t := inversionIsometryEquiv.continuous.measurable hs
  have h1 : inversionIsometryEquiv '' t = s :=
    image_preimage_eq _ inversionIsometryEquiv.surjective
  have h2 : discCoe '' s = EuclideanGeometry.inversion (-I) √2 '' (((↑) : ℍ → ℂ) '' t) := by
    rw [← h1, image_image, image_image]
    exact image_congr fun z _ ↦ discCoe_inversionIsometryEquiv z
  have hne (z : ℍ) : (z : ℂ) ≠ -I := by
    intro h
    have h3 := congrArg Complex.im h
    rw [UpperHalfPlane.coe_im, neg_im, I_im] at h3
    linarith [z.im_pos]
  have ht' : MeasurableSet (((↑) : ℍ → ℂ) '' t) :=
    UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.2 ht
  rw [← h1, inversionIsometryEquiv.isometry.euclideanHausdorffMeasure_image,
    euclideanHausdorffMeasure_upperHalfPlane_eq_lintegral, h1, h2,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht'
      (f' := fun z ↦ (√2 / dist z (-I)) ^ 2 •
        ((Submodule.span ℝ {z - -I})ᗮ.reflection : ℂ →L[ℝ] ℂ))
      (by
        rintro _ ⟨z, -, rfl⟩
        exact (EuclideanGeometry.hasFDerivAt_inversion (hne z)).hasFDerivWithinAt)
      (EuclideanGeometry.inversion_injective _ (by positivity)).injOn]
  refine setLIntegral_congr_fun ht' ?_
  rintro _ ⟨z, -, rfl⟩
  beta_reduce
  have hd : 0 < dist (z : ℂ) (-I) := dist_pos.2 (hne z)
  have hdet : |((√2 / dist (z : ℂ) (-I)) ^ 2 •
      ((Submodule.span ℝ {(z : ℂ) - -I})ᗮ.reflection : ℂ →L[ℝ] ℂ)).det| =
      4 / dist (z : ℂ) (-I) ^ 4 := by
    have h3 : |LinearMap.det ((Submodule.span ℝ {(z : ℂ) - -I})ᗮ.reflection.toLinearMap)| = 1 := by
      rw [Submodule.det_reflection, abs_pow, abs_neg, abs_one, one_pow]
    have h4 : ((√2 / dist (z : ℂ) (-I)) ^ 2 •
        ((Submodule.span ℝ {(z : ℂ) - -I})ᗮ.reflection : ℂ →L[ℝ] ℂ)).det =
        ((√2 / dist (z : ℂ) (-I)) ^ 2) ^ 2 *
          LinearMap.det ((Submodule.span ℝ {(z : ℂ) - -I})ᗮ.reflection.toLinearMap) := by
      rw [← Complex.finrank_real_complex]
      exact LinearMap.det_smul _ _
    rw [h4, abs_mul, h3, mul_one, abs_of_nonneg (by positivity), div_pow, Real.sq_sqrt zero_le_two]
    ring
  have h5 : 1 - ‖EuclideanGeometry.inversion (-I) √2 (z : ℂ)‖ ^ 2 =
      4 * z.im / dist (z : ℂ) (-I) ^ 2 := by
    have h6 : dist (z : ℂ) (-I) ^ 2 = normSq ((z : ℂ) + I) := by
      rw [dist_eq_norm, sub_neg_eq_add, normSq_eq_norm_sq]
    have h7 : normSq ((z : ℂ) + I) ≠ 0 := by rw [← h6]; positivity
    rw [inversion_eq_quotient _ (hne z), ← normSq_eq_norm_sq, normSq_mul, normSq_neg, normSq_I,
      one_mul, normSq_conj, normSq_div, h6, eq_div_iff h7, sub_mul, div_mul_cancel₀ _ h7, one_mul]
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im, UpperHalfPlane.coe_im]
    ring
  rw [hdet, h5, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have := z.im_ne_zero
  rw [UpperHalfPlane.coe_im]
  field_simp

/-! ### The area of a disc -/

private theorem lintegral_radial {T : ℝ} (hT0 : 0 ≤ T) (hT : T < 1) :
    ∫⁻ z in Metric.ball (0 : ℂ) T, ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2) =
      ENNReal.ofReal (2 * Real.pi * (2 * T ^ 2 / (1 - T ^ 2))) := by
  have h1 : ∫⁻ s in Ioo 0 T, ENNReal.ofReal (4 * s / (1 - s ^ 2) ^ 2) =
      ENNReal.ofReal (2 * T ^ 2 / (1 - T ^ 2)) := by
    have hpos (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hc : ContinuousOn (fun s : ℝ ↦ 4 * s / (1 - s ^ 2) ^ 2) (Icc 0 T) :=
      (by fun_prop : ContinuousOn (fun s : ℝ ↦ 4 * s) (Icc 0 T)).div (by fun_prop)
        fun s hs ↦ (pow_pos (hpos s hs) 2).ne'
    have h2 : ∫ s in (0 : ℝ)..T, 4 * s / (1 - s ^ 2) ^ 2 = 2 * T ^ 2 / (1 - T ^ 2) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ 2 / (1 - s ^ 2))]
      · have := (hpos T (right_mem_Icc.2 hT0)).ne'
        field_simp
        ring
      · intro s hs
        rw [uIcc_of_le hT0] at hs
        have h3 := (hpos s hs).ne'
        refine (((hasDerivAt_const s (2 : ℝ)).div ((hasDerivAt_pow 2 s).const_sub 1)
          h3)).congr_deriv ?_
        push_cast
        ring
      · exact (by rwa [uIcc_of_le hT0] : ContinuousOn _ (uIcc 0 T)).intervalIntegrable
    rw [← h2, intervalIntegral.integral_of_le hT0, setLIntegral_congr Ioo_ae_eq_Ioc,
      ofReal_integral_eq_lintegral_ofReal]
    · exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun s hs ↦ ?_)
      have := hs.1.le
      positivity
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
    ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  have h4 : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • (Metric.ball (0 : ℂ) T).indicator
        (fun z ↦ ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2)) (Complex.polarCoord.symm p) =
      (Iio T).indicator (fun s ↦ ENNReal.ofReal (4 * s / (1 - s ^ 2) ^ 2)) p.1 * 1 := by
    rintro ⟨s, ρ⟩ ⟨hs, -⟩
    have hs' : 0 < s := hs
    have h5 : ‖Complex.polarCoord.symm (s, ρ)‖ = s := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hs']
    by_cases h6 : s < T
    · rw [indicator_of_mem (by rwa [mem_ball_zero_iff, h5]), indicator_of_mem (mem_Iio.2 h6), h5,
        smul_eq_mul, ← ENNReal.ofReal_mul hs'.le, mul_one]
      congr 1
      ring
    · rw [indicator_of_notMem (by rwa [mem_ball_zero_iff, h5]),
        indicator_of_notMem (by simpa using h6), smul_zero, zero_mul]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) h4, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod_mul (g := fun _ ↦ 1), lintegral_one,
    Measure.restrict_apply_univ,
    Real.volume_Ioo, setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi, h1, mul_comm,
    ← ENNReal.ofReal_mul (by linarith [Real.pi_pos])]
  · congr 1
    ring
  · refine (Measurable.indicator ?_ measurableSet_Iio).aemeasurable
    fun_prop
  · exact aemeasurable_const

/-- **The area of a disc.** A disc of radius `r` in the hyperbolic plane has the area
`2 π (cosh r - 1)`. -/
theorem volume_ball_upperHalfPlane (z : ℍ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball z r) = ENNReal.ofReal (2 * Real.pi * (Real.cosh r - 1)) := by
  let e := cayleyIsometryEquiv z
  have ho : discCoe (e z) = 0 := by rw [discCoe_cayleyIsometryEquiv, sub_self, zero_div]
  have hT0 : 0 ≤ Real.tanh (r / 2) := Real.tanh_nonneg (by positivity)
  have h1 : discCoe '' Metric.ball (e z) r = Metric.ball 0 (Real.tanh (r / 2)) := by
    ext w
    rw [mem_ball_zero_iff]
    have key (v : ScaledSpace 2 PoincareDisc) :
        dist v (e z) < r ↔ ‖discCoe v‖ < Real.tanh (r / 2) := by
      have h2 := norm_discCoe_lt_one v
      rw [dist_center_eq_artanh ho, ← lt_div_iff₀' two_pos, ← Real.artanh_tanh (r / 2),
        Real.artanh_lt_artanh_iff ⟨by linarith [norm_nonneg (discCoe v)], h2⟩
          ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩, Real.artanh_tanh]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (key v).1 hv
    · intro hw
      have h3 : w ∈ range discCoe := by
        rw [range_discCoe, mem_ball_zero_iff]
        exact hw.trans (Real.tanh_lt_one _)
      obtain ⟨v, rfl⟩ := h3
      exact ⟨v, (key v).2 hw, rfl⟩
  rw [volume_eq_euclideanHausdorffMeasure, ← e.isometry.euclideanHausdorffMeasure_image,
    e.image_ball, euclideanHausdorffMeasure_disc_eq_lintegral Metric.isOpen_ball.measurableSet, h1,
    lintegral_radial hT0 (Real.tanh_lt_one _)]
  congr 2
  have hc := (Real.cosh_pos (r / 2)).ne'
  have h4 := Real.cosh_two_mul (r / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h4
  rw [Real.one_sub_tanh_sq, h4, Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith [Real.cosh_sq_sub_sinh_sq (r / 2)]

/-! ### The Gauss-Bonnet formula -/

section GaussBonnet

open TauCeti.UpperHalfPlane UpperHalfPlane

variable {c : ℝ} [NeZero c]

private theorem toReal_area_image (s : Set ℍ) :
    (μHE[2] (toScaled c '' s)).toReal = c ^ 2 * (volume s).toReal := by
  rw [euclideanHausdorffMeasure_image_toScaled, volume_eq_euclideanHausdorffMeasure,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (abs_nonneg c), sq_abs]

/-- **The theorem on the area of a triangle, curvature `k = -1 / c²`.** The area `S` and the angles
of a triangle in the hyperbolic plane of curvature `k` satisfy `k S = α + β + γ - π`. The vertices
do not lie on one line. -/
theorem gaussBonnet_triangle {A B C : ℍ} (hAB : A ≠ B)
    (hC : C ∉ range (geodesicLine (geodesicBetween A B))) :
    -1 / c ^ 2 * (μHE[2] (toScaled c '' triangle A B C)).toReal =
      interiorAngle A B C + interiorAngle B C A + interiorAngle C A B - Real.pi := by
  have hc : c ≠ 0 := NeZero.ne c
  rw [toReal_area_image, volume_triangle hAB hC, ENNReal.toReal_ofReal
    (by linarith [interiorAngle_add_add_le_pi hAB hC])]
  field_simp
  ring

/-- **The theorem on the area of a convex polygon, curvature `k = -1 / c²`.** The area `S` of a
convex polygon with `n` vertices in the hyperbolic plane of curvature `k` satisfies
`k S = ∑ αᵢ - (n - 2) π`. Vertices at infinity are allowed; the angle there is `0`. -/
theorem gaussBonnet_convexPolygon {n : ℕ} [NeZero n] (P : ConvexPolygon n) :
    -1 / c ^ 2 * (μHE[2] (toScaled c '' P.carrier)).toReal =
      ∑ i, P.interiorAngle i - (n - 2) * Real.pi := by
  have hc : c ≠ 0 := NeZero.ne c
  rw [toReal_area_image, P.toReal_volume_carrier]
  field_simp
  ring

/-- The area of a triangle in the hyperbolic plane of curvature `-1 / c²` is less than `π c²`. -/
theorem area_triangle_lt {A B C : ℍ} (hAB : A ≠ B)
    (hC : C ∉ range (geodesicLine (geodesicBetween A B))) :
    μHE[2] (toScaled c '' triangle A B C) < ENNReal.ofReal (c ^ 2 * Real.pi) := by
  have hc : 0 < c ^ 2 := by have := NeZero.ne c; positivity
  have hAC : A ≠ C := fun h ↦ hC (h ▸ mem_range_geodesicLine_geodesicBetween_left A B)
  have h1 := ((interiorAngle_mem_Ioo_iff hAC).2 hC).1
  have h2 := interiorAngle_nonneg B C A
  have h3 := interiorAngle_nonneg C A B
  rw [euclideanHausdorffMeasure_image_toScaled, ← volume_eq_euclideanHausdorffMeasure,
    volume_triangle hAB hC, ← ENNReal.ofReal_pow (abs_nonneg c), sq_abs, ← ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  exact mul_lt_mul_of_pos_left (by linarith) hc

/-- The area of a triangle with vertices in the plane or at infinity is at most `π c²`. -/
theorem area_convexPolygon_three_le (P : ConvexPolygon 3) :
    μHE[2] (toScaled c '' P.carrier) ≤ ENNReal.ofReal (c ^ 2 * Real.pi) := by
  have h0 : 0 ≤ ∑ i, P.interiorAngle i := Finset.sum_nonneg fun i _ ↦ P.interiorAngle_nonneg i
  rw [euclideanHausdorffMeasure_image_toScaled, ← volume_eq_euclideanHausdorffMeasure,
    P.volume_carrier, ← ENNReal.ofReal_pow (abs_nonneg c), sq_abs,
    ← ENNReal.ofReal_mul (sq_nonneg c)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg c))
  push_cast
  linarith

/-- The area of a triangle is the largest possible one, `π c²`, if and only if all three vertices
are at infinity. -/
theorem area_convexPolygon_three_eq_iff (P : ConvexPolygon 3) :
    μHE[2] (toScaled c '' P.carrier) = ENNReal.ofReal (c ^ 2 * Real.pi) ↔
      ∀ i, (P.vertex i).isRight := by
  have hc : 0 < c ^ 2 := by have := NeZero.ne c; positivity
  have h1 : ((3 : ℕ) - 2 : ℝ) * Real.pi - ∑ i, P.interiorAngle i =
      Real.pi - ∑ i, P.interiorAngle i := by
    push_cast
    ring
  have h2 := P.sum_interiorAngle_le
  rw [euclideanHausdorffMeasure_image_toScaled, ← volume_eq_euclideanHausdorffMeasure,
    P.volume_carrier, ← ENNReal.ofReal_pow (abs_nonneg c), sq_abs,
    ← ENNReal.ofReal_mul (sq_nonneg c), ENNReal.ofReal_eq_ofReal_iff
      (mul_nonneg hc.le (sub_nonneg.2 h2)) (by positivity), mul_right_inj' hc.ne', h1,
    sub_eq_self, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ P.interiorAngle_nonneg i]
  simp

end GaussBonnet

end TopComb.HyperbolicPlane
