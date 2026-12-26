module

public import TopComb.MetricGluing.Folding
public import TopComb.MetricGluing.Homogeneous
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The cone and the cylinder as quotients of the plane

The space `ℝ³` is written as `WithLp 2 (ℂ × ℝ)`, with the Euclidean metric: the point `(w, h)` has
the coordinates `x + i y = w` and `z = h`. The surfaces have their intrinsic metrics.

* `coneIsometryEquiv`: the quotient of the plane by the group `{id, -id}` is isometric to the cone
  `x² + y² = z² / 3`, `z ≥ 0`. The isometry maps the class of `z : ℂ` to
  `(z² / (2 |z|), (√3 / 2) |z|)`.
* `cylinderIsometryEquiv`: the cylinder `x² + y² = 1` is isometric to the quotient of the plane by
  the translations by the vectors `(2 π n, 0)`. So the cylinder is homogeneous and flat
  (`isHomogeneous_cylinder`, `isFlat_cylinder`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Examples 3.3.3, 3.3.9.
-/

@[expose] public section

noncomputable section

open Set Filter TauCeti
open scoped ENNReal NNReal Topology

namespace TopComb.MetricGluing

/-- The Euclidean space `ℝ³` with the coordinates `x + i y` and `z`. -/
abbrev Space3 : Type := WithLp 2 (ℂ × ℝ)

/-- The point of `ℝ³` with the coordinates `x + i y = w` and `z = h`. -/
def point3 (w : ℂ) (h : ℝ) : Space3 := WithLp.toLp 2 (w, h)

@[simp] theorem point3_fst (w : ℂ) (h : ℝ) : (point3 w h).fst = w := rfl

@[simp] theorem point3_snd (w : ℂ) (h : ℝ) : (point3 w h).snd = h := rfl

theorem dist_space3_sq (p q : Space3) :
    dist p q ^ 2 = ‖p.fst - q.fst‖ ^ 2 + (p.snd - q.snd) ^ 2 := by
  rw [WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity), dist_eq_norm, Real.dist_eq, sq_abs]

/-! ### The cone -/

/-- The **cone** `x² + y² = c z²`, `z ≥ 0` in `ℝ³`. -/
def cone (c : ℝ) : Set Space3 := {p | ‖p.fst‖ ^ 2 = c * p.snd ^ 2 ∧ 0 ≤ p.snd}

/-- The map `z ↦ (z² / (2 |z|), (√3 / 2) |z|)` from the plane to the cone `x² + y² = z² / 3`. -/
def coneMap (z : ℂ) : cone (1 / 3) :=
  ⟨point3 (z ^ 2 / (2 * ‖z‖ : ℝ)) (√3 / 2 * ‖z‖), by
    constructor
    · rcases eq_or_ne z 0 with rfl | hz
      · simp
      · have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
        rw [point3_fst, point3_snd, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg
          (by positivity), mul_pow, div_pow √3, Real.sq_sqrt (by norm_num)]
        field_simp
    · rw [point3_snd]
      positivity⟩

theorem coneMap_neg (z : ℂ) : coneMap (-z) = coneMap z := by
  simp [coneMap]

private theorem dist_coneMap_zero (z : ℂ) : dist (coneMap 0) (coneMap z) = ‖z‖ := by
  refine (sq_eq_sq₀ dist_nonneg (norm_nonneg z)).1 ?_
  rw [Subtype.dist_eq, dist_space3_sq]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [coneMap]
  · have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    simp only [coneMap, point3_fst, point3_snd, norm_zero, mul_zero, zero_sub, norm_neg, neg_sq,
      zero_pow two_ne_zero, zero_div]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      div_pow √3, Real.sq_sqrt (by norm_num)]
    field_simp
    norm_num

/-- The distance in `ℝ³` of two points of the cone, where `t` is the scalar product of `z`, `w`. -/
private theorem dist_coneMap_sq {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    dist (coneMap z) (coneMap w) ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - ‖z‖ * ‖w‖ -
      (z.re * w.re + z.im * w.im) ^ 2 / (‖z‖ * ‖w‖) := by
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have hs : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hr2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hs2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [Subtype.dist_eq, dist_space3_sq]
  simp only [coneMap, point3_fst, point3_snd]
  have h1 : (√3 / 2 * ‖z‖ - √3 / 2 * ‖w‖) ^ 2 = 3 / 4 * (‖z‖ - ‖w‖) ^ 2 := by
    rw [← mul_sub, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h2 : ‖z ^ 2 / ((2 * ‖z‖ : ℝ) : ℂ) - w ^ 2 / ((2 * ‖w‖ : ℝ) : ℂ)‖ ^ 2 =
      ((z.re ^ 2 - z.im ^ 2) / (2 * ‖z‖) - (w.re ^ 2 - w.im ^ 2) / (2 * ‖w‖)) ^ 2 +
      (z.re * z.im / ‖z‖ - w.re * w.im / ‖w‖) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.div_ofReal_re, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.div_ofReal_im]
    simp only [sq, Complex.mul_re, Complex.mul_im]
    field_simp
    ring
  rw [h1, h2]
  have h3 : ((z.re ^ 2 - z.im ^ 2) / (2 * ‖z‖) - (w.re ^ 2 - w.im ^ 2) / (2 * ‖w‖)) ^ 2 +
      (z.re * z.im / ‖z‖ - w.re * w.im / ‖w‖) ^ 2 =
      (z.re ^ 2 + z.im ^ 2) ^ 2 / (4 * ‖z‖ ^ 2) + (w.re ^ 2 + w.im ^ 2) ^ 2 / (4 * ‖w‖ ^ 2) -
      (2 * (z.re * w.re + z.im * w.im) ^ 2 - (z.re ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2)) /
        (2 * (‖z‖ * ‖w‖)) := by
    field_simp
    ring
  rw [h3, ← hr2, ← hs2]
  field_simp
  ring

private theorem dist_sq_complex (z w : ℂ) :
    dist z w ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z.re * w.re + z.im * w.im) := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private theorem abs_scalar_le (z w : ℂ) : |z.re * w.re + z.im * w.im| ≤ ‖z‖ * ‖w‖ := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]

theorem lipschitzWith_coneMap : LipschitzWith 1 coneMap := by
  refine LipschitzWith.of_dist_le_mul fun z w => ?_
  rw [NNReal.coe_one, one_mul]
  rcases eq_or_ne z 0 with rfl | hz
  · rw [dist_coneMap_zero, dist_zero_left]
  rcases eq_or_ne w 0 with rfl | hw
  · rw [dist_comm, dist_coneMap_zero, dist_zero_right]
  refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
  rw [dist_coneMap_sq hz hw, dist_sq_complex]
  have hpos : 0 < ‖z‖ * ‖w‖ := mul_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hw)
  set t := z.re * w.re + z.im * w.im
  have h : 2 * t ≤ ‖z‖ * ‖w‖ + t ^ 2 / (‖z‖ * ‖w‖) := by
    rw [← sub_nonneg]
    have : ‖z‖ * ‖w‖ + t ^ 2 / (‖z‖ * ‖w‖) - 2 * t = (‖z‖ * ‖w‖ - t) ^ 2 / (‖z‖ * ‖w‖) := by
      field_simp
      ring
    rw [this]
    positivity
  linarith

theorem surjective_coneMap : Function.Surjective coneMap := by
  rintro ⟨p, hp1, hp2⟩
  have hw : ‖p.fst‖ = p.snd / √3 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [hp1, div_pow, Real.sq_sqrt (by norm_num)]
    ring
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq p.fst (n := 2) two_pos
  have hu2 : ‖u‖ ^ 2 = ‖p.fst‖ := by rw [← hu, norm_pow]
  refine ⟨((2 * ‖u‖ : ℝ) : ℂ) * u, Subtype.ext ?_⟩
  have hn : ‖((2 * ‖u‖ : ℝ) : ℂ) * u‖ = 2 * ‖p.fst‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← hu2]
    ring
  have h1 : (((2 * ‖u‖ : ℝ) : ℂ) * u) ^ 2 / (2 * ‖((2 * ‖u‖ : ℝ) : ℂ) * u‖ : ℝ) = p.fst := by
    rw [hn, mul_pow, hu, ← hu2]
    rcases eq_or_ne u 0 with rfl | h0
    · simp [← hu]
    · have h0' : (‖u‖ : ℂ) ≠ 0 := by simpa using h0
      push_cast
      field_simp
  have h2 : √3 / 2 * ‖((2 * ‖u‖ : ℝ) : ℂ) * u‖ = p.snd := by
    rw [hn, hw]
    field_simp
  change point3 _ _ = p
  rw [h1, h2]
  rfl

theorem coneMap_eq_iff {z w : ℂ} : coneMap z = coneMap w ↔ z = w ∨ z = -w := by
  constructor
  · intro h
    rcases eq_or_ne z 0 with rfl | hz
    · left
      have h1 := dist_coneMap_zero w
      rw [h, dist_self] at h1
      exact (norm_eq_zero.1 h1.symm).symm
    rcases eq_or_ne w 0 with rfl | hw
    · left
      have h1 := dist_coneMap_zero z
      rw [h, dist_self] at h1
      exact norm_eq_zero.1 h1.symm
    have h1 := dist_coneMap_sq hz hw
    have hpos : 0 < ‖z‖ * ‖w‖ := mul_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hw)
    have hnorm : ‖z‖ = ‖w‖ := by
      have h2 := congrArg (fun p : cone (1 / 3) => p.1.snd) h
      simp only [coneMap, point3_snd] at h2
      exact mul_left_cancel₀ (by positivity) h2
    rw [h, dist_self, zero_pow two_ne_zero] at h1
    have ht : (z.re * w.re + z.im * w.im) ^ 2 = (‖w‖ ^ 2) ^ 2 := by
      rw [hnorm] at h1 hpos
      field_simp at h1
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ht with h3 | h3
    · left
      refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
      rw [dist_sq_complex, h3, hnorm]
      ring
    · right
      refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
      rw [dist_sq_complex, norm_neg, Complex.neg_re, Complex.neg_im, hnorm]
      linarith
  · rintro (rfl | rfl)
    · rfl
    · exact coneMap_neg w

/-- Near each of its values the map to the cone is almost isometric. -/
theorem eventually_exists_coneMap_eq (z : ℂ) (C : ℝ≥0) (hC : 1 < C) :
    ∀ᶠ q in 𝓝 (coneMap z), ∃ w, coneMap w = q ∧ edist z w ≤ C * edist (coneMap z) q := by
  suffices H : ∀ᶠ q in 𝓝 (coneMap z), ∃ w, coneMap w = q ∧ dist z w ≤ C * dist (coneMap z) q by
    refine H.mono fun q ⟨w, hw, h⟩ => ⟨w, hw, ?_⟩
    rw [edist_nndist, edist_nndist, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    simpa using h
  have hC' : (1 : ℝ) < C := by exact_mod_cast hC
  rcases eq_or_ne z 0 with rfl | hz
  · refine .of_forall fun q => ?_
    obtain ⟨w, rfl⟩ := surjective_coneMap q
    refine ⟨w, rfl, ?_⟩
    rw [dist_coneMap_zero, dist_zero_left]
    exact le_mul_of_one_le_left (norm_nonneg w) hC'.le
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hC2 : 0 < (C : ℝ) ^ 2 - 1 := by nlinarith
  set δ : ℝ := min (‖z‖ / 2) (‖z‖ * √((C ^ 2 - 1) / 2))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [Metric.ball_mem_nhds _ hδ] with q hq
  -- Choose the preimage `w` of `q` whose scalar product with `z` is nonnegative.
  obtain ⟨w, rfl, ht⟩ : ∃ w, coneMap w = q ∧ 0 ≤ z.re * w.re + z.im * w.im := by
    obtain ⟨w, rfl⟩ := surjective_coneMap q
    rcases le_total 0 (z.re * w.re + z.im * w.im) with h | h
    · exact ⟨w, rfl, h⟩
    · refine ⟨-w, coneMap_neg w, ?_⟩
      rw [Complex.neg_re, Complex.neg_im]
      linarith
  refine ⟨w, rfl, ?_⟩
  rw [Metric.mem_ball, dist_comm] at hq
  set d := dist (coneMap z) (coneMap w)
  have hd0 : 0 ≤ d := dist_nonneg
  have hd1 : d < ‖z‖ / 2 := hq.trans_le (min_le_left _ _)
  have hd2 : d < ‖z‖ * √((C ^ 2 - 1) / 2) := hq.trans_le (min_le_right _ _)
  have hw : w ≠ 0 := by
    rintro rfl
    have h : d = ‖z‖ := (dist_comm _ _).trans (dist_coneMap_zero z)
    linarith
  have hs : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hformula : d ^ 2 = _ := dist_coneMap_sq hz hw
  set r := ‖z‖
  set s := ‖w‖
  set t := z.re * w.re + z.im * w.im
  have htle : t ≤ r * s := (le_abs_self t).trans (abs_scalar_le z w)
  have hrs : 0 < r * s := mul_pos hr hs
  have e1 : d ^ 2 = (r - s) ^ 2 + (r * s - t) + (r * s - t) * t / (r * s) := by
    rw [hformula]
    field_simp
    ring
  have h1 : 0 ≤ (r * s - t) * t / (r * s) :=
    div_nonneg (mul_nonneg (sub_nonneg.2 htle) ht) hrs.le
  have h2 : r * s - t ≤ d ^ 2 := by nlinarith [sq_nonneg (r - s)]
  have h3 : (r - s) ^ 2 ≤ d ^ 2 := by linarith
  have h4 : r / 2 ≤ s := by
    have := abs_le_of_sq_le_sq' h3 hd0
    linarith [this.2]
  have h5 : r ^ 2 / 2 ≤ r * s := by nlinarith
  have e2 : dist z w ^ 2 = d ^ 2 + (r * s - t) ^ 2 / (r * s) := by
    rw [dist_sq_complex, hformula]
    field_simp
    ring
  have h6 : (r * s - t) ^ 2 / (r * s) ≤ d ^ 2 * (C ^ 2 - 1) := by
    rw [div_le_iff₀ hrs]
    have h7 : d ^ 2 ≤ r ^ 2 * ((C ^ 2 - 1) / 2) := by
      have := pow_le_pow_left₀ hd0 hd2.le 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
    have h8 : d ^ 2 ≤ (C ^ 2 - 1) * (r * s) := by nlinarith
    calc (r * s - t) ^ 2 ≤ (d ^ 2) ^ 2 := pow_le_pow_left₀ (sub_nonneg.2 htle) h2 2
      _ = d ^ 2 * d ^ 2 := sq _
      _ ≤ d ^ 2 * ((C ^ 2 - 1) * (r * s)) := by gcongr
      _ = d ^ 2 * (C ^ 2 - 1) * (r * s) := by ring
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [e2, mul_pow]
  linarith

/-- **The quotient of the plane by `{id, -id}` is a cone** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Example 3.3.9): it is isometric to the cone `x² + y² = z² / 3`,
`z ≥ 0`, with the intrinsic metric. -/
def coneIsometryEquiv :
    MetricQuotient (smulRel (generatedGroup (IsometryEquiv.neg ℂ)) (X := ℂ)) ≃ᵢ
      IntrinsicSpace (cone (1 / 3)) :=
  quotientIsometryEquivIntrinsicSpace lipschitzWith_coneMap surjective_coneMap
    eventually_exists_coneMap_eq
    (fun _ _ h => coneMap_eq_iff.2 ((smulRel_generatedGroup_iff neg_neg).1 h))
    fun _ _ h => gluingEDist_eq_zero_of_rel
      ((smulRel_generatedGroup_iff neg_neg).2 (coneMap_eq_iff.1 h))

theorem coneIsometryEquiv_mk (z : ℂ) :
    coneIsometryEquiv (.mk _ z) = toIntrinsicSpace (coneMap z) := rfl

/-- The intrinsic distance of the cone `x² + y² = z² / 3`, `z ≥ 0`. -/
theorem intrinsicEDist_coneMap (z w : ℂ) :
    intrinsicEDist (coneMap z) (coneMap w) = min (edist z w) (edist z (-w)) := by
  rw [← edist_toIntrinsicSpace, ← coneIsometryEquiv_mk, ← coneIsometryEquiv_mk,
    coneIsometryEquiv.edist_eq, MetricQuotient.edist_mk, gluingEDist_involution neg_neg]
  rfl

/-! ### The cylinder -/

/-- The **cylinder** `x² + y² = 1` in `ℝ³`. -/
def cylinder : Set Space3 := {p | ‖p.fst‖ = 1}

/-- The map `(s, h) ↦ (cos s, sin s, h)` from the plane to the cylinder. -/
def cylinderMap (p : EuclideanSpace ℝ (Fin 2)) : cylinder :=
  ⟨point3 (Complex.exp (p 0 * Complex.I)) (p 1), Complex.norm_exp_ofReal_mul_I _⟩

private theorem dist_cylinderMap_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (cylinderMap p) (cylinderMap q) ^ 2 =
      ‖Complex.exp ((q 0 - p 0 : ℝ) * Complex.I) - 1‖ ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [Subtype.dist_eq, dist_space3_sq]
  simp only [cylinderMap, point3_fst, point3_snd]
  have h : Complex.exp (p 0 * Complex.I) - Complex.exp (q 0 * Complex.I) =
      -(Complex.exp (p 0 * Complex.I) * (Complex.exp ((q 0 - p 0 : ℝ) * Complex.I) - 1)) := by
    rw [mul_sub, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [h, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem dist_plane_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (q 0 - p 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs, ← neg_sub (q 0), neg_sq]

theorem lipschitzWith_cylinderMap : LipschitzWith 1 cylinderMap := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [NNReal.coe_one, one_mul]
  refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
  rw [dist_cylinderMap_sq, dist_plane_sq, ← sq_abs (q 0 - p 0)]
  gcongr
  rw [mul_comm]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (Real.norm_eq_abs _)

theorem surjective_cylinderMap : Function.Surjective cylinderMap := by
  rintro ⟨p, hp⟩
  have hp' : ‖p.fst‖ = 1 := hp
  refine ⟨!₂[p.fst.arg, p.snd], Subtype.ext ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I p.fst
  rw [hp', Complex.ofReal_one, one_mul] at h
  change point3 (Complex.exp (p.fst.arg * Complex.I)) p.snd = p
  rw [h]
  rfl

/-- The vector `(2 π, 0)`. -/
def periodVector : EuclideanSpace ℝ (Fin 2) := !₂[2 * Real.pi, 0]

theorem mem_zmultiples_periodVector {g : EuclideanSpace ℝ (Fin 2)} :
    g ∈ AddSubgroup.zmultiples periodVector ↔ (∃ n : ℤ, g 0 = n * (2 * Real.pi)) ∧ g 1 = 0 := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨⟨n, by simp [periodVector]⟩, by simp [periodVector]⟩
  · rintro ⟨⟨n, h0⟩, h1⟩
    refine ⟨n, ?_⟩
    ext i
    fin_cases i
    · simp [periodVector, h0]
    · simp [periodVector, h1]

instance : IsClosed (AddSubgroup.zmultiples periodVector : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h : (AddSubgroup.zmultiples periodVector : Set (EuclideanSpace ℝ (Fin 2))) =
      (fun g : EuclideanSpace ℝ (Fin 2) => g 0 / (2 * Real.pi)) ⁻¹' range ((↑) : ℤ → ℝ) ∩
        {g | g 1 = 0} := by
    ext g
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    simp only [SetLike.mem_coe, mem_zmultiples_periodVector, mem_inter_iff, mem_preimage, mem_range,
      mem_ofPred_eq, eq_div_iff hpi, eq_comm]
  rw [h]
  exact (Int.isClosedEmbedding_coe_real.isClosed_range.preimage (by fun_prop)).inter
    (isClosed_eq (by fun_prop) continuous_const)

theorem cylinderMap_eq_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    cylinderMap p = cylinderMap q ↔ vaddRel (AddSubgroup.zmultiples periodVector) p q := by
  have h1 : vaddRel (AddSubgroup.zmultiples periodVector) p q ↔
      p - q ∈ AddSubgroup.zmultiples periodVector := by
    constructor
    · rintro ⟨g, rfl⟩
      change (g : EuclideanSpace ℝ (Fin 2)) + q - q ∈ _
      rw [add_sub_cancel_right]
      exact g.2
    · exact fun h => ⟨⟨p - q, h⟩, sub_add_cancel p q⟩
  rw [h1, mem_zmultiples_periodVector]
  have h2 : cylinderMap p = cylinderMap q ↔
      Complex.exp (p 0 * Complex.I) = Complex.exp (q 0 * Complex.I) ∧ p 1 = q 1 := by
    constructor
    · exact fun h => ⟨congrArg (fun x : cylinder => x.1.fst) h,
        congrArg (fun x : cylinder => x.1.snd) h⟩
    · rintro ⟨h, h'⟩
      refine Subtype.ext ?_
      change point3 _ _ = point3 _ _
      rw [h, h']
  rw [h2, Complex.exp_eq_exp_iff_exists_int]
  refine and_congr (exists_congr fun n => ?_) ?_
  · have h3 : (p 0 * Complex.I = q 0 * Complex.I + n * (2 * Real.pi * Complex.I)) ↔
        ((p 0 : ℂ) = q 0 + n * (2 * Real.pi)) := by
      rw [show (q 0 : ℂ) * Complex.I + n * (2 * Real.pi * Complex.I) =
        (q 0 + n * (2 * Real.pi)) * Complex.I by ring]
      exact mul_left_inj' Complex.I_ne_zero
    rw [h3, PiLp.sub_apply, sub_eq_iff_eq_add']
    exact_mod_cast Iff.rfl
  · rw [PiLp.sub_apply, sub_eq_zero]

/-- Near each of its values the map to the cylinder is almost isometric. -/
theorem eventually_exists_cylinderMap_eq (p : EuclideanSpace ℝ (Fin 2)) (C : ℝ≥0) (hC : 1 < C) :
    ∀ᶠ q in 𝓝 (cylinderMap p), ∃ p', cylinderMap p' = q ∧
      edist p p' ≤ C * edist (cylinderMap p) q := by
  have hC' : (1 : ℝ) < C := by exact_mod_cast hC
  -- The logarithm is almost isometric near `1`.
  have hlog : ∀ᶠ u : ℂ in 𝓝 1, ‖Complex.log u‖ ≤ C * ‖u - 1‖ := by
    have h := (Complex.hasDerivAt_log Complex.one_mem_slitPlane).isLittleO.def (sub_pos.2 hC')
    filter_upwards [h] with u hu
    rw [Complex.log_one, sub_zero, inv_one, smul_eq_mul, mul_one] at hu
    calc ‖Complex.log u‖ = ‖(Complex.log u - (u - 1)) + (u - 1)‖ := by rw [sub_add_cancel]
      _ ≤ (C - 1) * ‖u - 1‖ + ‖u - 1‖ := (norm_add_le _ _).trans (by gcongr)
      _ = C * ‖u - 1‖ := by ring
  have hcont : Tendsto (fun q : cylinder => q.1.fst * Complex.exp (-(p 0 * Complex.I)))
      (𝓝 (cylinderMap p)) (𝓝 1) := by
    have h : Continuous fun q : cylinder => q.1.fst * Complex.exp (-(p 0 * Complex.I)) := by
      fun_prop
    have h1 := h.tendsto (cylinderMap p)
    simpa only [cylinderMap, point3_fst, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      using h1
  filter_upwards [hcont.eventually hlog] with q hq
  set u : ℂ := q.1.fst * Complex.exp (-(p 0 * Complex.I))
  have hu : ‖u‖ = 1 := by
    have h1 : ‖q.1.fst‖ = 1 := q.2
    have h2 : ‖Complex.exp (-(p 0 * Complex.I))‖ = 1 := by
      simpa using Complex.norm_exp_ofReal_mul_I (-(p 0))
    rw [norm_mul, h1, h2, one_mul]
  have hexp : Complex.exp (u.arg * Complex.I) = u := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rwa [hu, Complex.ofReal_one, one_mul] at h
  have hlogu : ‖Complex.log u‖ = |u.arg| := by
    rw [Complex.log, hu, Real.log_one, Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
  let p' : EuclideanSpace ℝ (Fin 2) := !₂[p 0 + u.arg, q.1.snd]
  have hp0 : p' 0 = p 0 + u.arg := rfl
  have hp1 : p' 1 = q.1.snd := rfl
  have hp' : cylinderMap p' = q := by
    refine Subtype.ext ?_
    change point3 (Complex.exp ((p 0 + u.arg : ℝ) * Complex.I)) q.1.snd = q.1
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, hexp, mul_left_comm, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, mul_one]
    rfl
  refine ⟨p', hp', ?_⟩
  suffices H : dist p p' ≤ C * dist (cylinderMap p) q by
    rw [edist_nndist, edist_nndist, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    simpa using H
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [← hp', mul_pow, dist_cylinderMap_sq, dist_plane_sq, hp0, add_sub_cancel_left, hexp, mul_add]
  rw [hlogu] at hq
  refine add_le_add ?_ ?_
  · rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hq 2
  · exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hC'.le)

/-- **The cylinder is a quotient of the plane.** The cylinder `x² + y² = 1` with the intrinsic
metric is isometric to the quotient of the plane by the translations by the vectors `(2 π n, 0)`. -/
def cylinderIsometryEquiv : EuclideanSpace ℝ (Fin 2) ⧸ AddSubgroup.zmultiples periodVector ≃ᵢ
    IntrinsicSpace cylinder :=
  (quotientIsometryEquiv _).symm.trans <|
    quotientIsometryEquivIntrinsicSpace lipschitzWith_cylinderMap surjective_cylinderMap
      eventually_exists_cylinderMap_eq (fun _ _ => cylinderMap_eq_iff.2)
      fun _ _ h => gluingEDist_eq_zero_of_rel (cylinderMap_eq_iff.1 h)

/-- **The cylinder is homogeneous** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Example 3.3.3). -/
theorem isHomogeneous_cylinder : IsHomogeneous (IntrinsicSpace cylinder) :=
  (isHomogeneous_of_seminormedAddCommGroup _).of_isometryEquiv cylinderIsometryEquiv

/-- **The cylinder is flat** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
after Definition 3.3.4). -/
theorem isFlat_cylinder : IsFlat (IntrinsicSpace cylinder) := by
  refine (isFlat_quotientAddGroup _ one_pos fun g hg h0 => ?_).of_isometryEquiv
    cylinderIsometryEquiv
  obtain ⟨⟨n, hn⟩, h1⟩ := mem_zmultiples_periodVector.1 hg
  have hn0 : n ≠ 0 := by
    rintro rfl
    refine h0 ?_
    ext i
    fin_cases i
    · simp [hn]
    · simp [h1]
  have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  refine le_trans ?_ (PiLp.norm_apply_le g 0)
  rw [hn, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
  nlinarith [Real.pi_gt_three]

end TopComb.MetricGluing
