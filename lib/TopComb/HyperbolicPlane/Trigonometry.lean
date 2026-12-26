module

public import TopComb.LengthSpaces.Angles
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.InteriorAngle
public import TauCeti.Analysis.Complex.UpperHalfPlane.Triangle
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer

/-!
# Trigonometry of the hyperbolic plane

For triangles in the upper half-plane `ℍ` this file proves the hyperbolic laws of cosines and of
sines, and the theorem that the angles determine the sides. The angle at `A` of the triangle `ABC`
is `TauCeti.UpperHalfPlane.interiorAngle A B C`; it is the angle of the velocities of the unit-speed
geodesics from `A` to `B` and from `A` to `C`.

## Main results

* `cosh_dist_geodesicLine`: the distance of two points on geodesics with a common starting point.
* `cosh_dist_eq`: `cosh BC = cosh AB cosh AC - sinh AB sinh AC cos α`, the law of cosines.
* `sin_interiorAngle_mul_sinh`: the law of sines.
* `cos_interiorAngle_eq`: `cos γ = - cos α cos β + sin α sin β cosh AB`, the law of cosines for the
  angles.
* `hasAngle_geodesicLine`, `interiorAngle_eq_compAngle`: the angle is the angle in the sense of
  metric geometry, and it is the comparison angle for the curvature `-1`.
* `interiorAngle_pos_iff`: the angle at `A` is strictly between `0` and `π` if and only if the
  points are not on a line.
* `dist_eq_of_interiorAngle_eq`: triangles with the same angles have the same sides.
* `interiorAngle_add_add_lt_pi`: the sum of the angles is less than `π`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS 2001, Section 5.3.
* J. Ratcliffe, *Foundations of Hyperbolic Manifolds*, third edition, Springer 2019, Section 3.5.
-/

public section

open Set Filter Real TopComb.LengthSpaces TauCeti.UpperHalfPlane UpperHalfPlane
open Matrix.SpecialLinearGroup (rotation dilation)
open scoped UpperHalfPlane Topology MatrixGroups

noncomputable section

namespace TopComb.HyperbolicPlane

/-! ### Two geodesics with a common starting point -/

/-- The points of the geodesics through `i`. -/
theorem re_im_geodesicLine_rotation (θ t : ℝ) :
    (geodesicLine (↑(rotation θ) : PSL(2, ℝ)) t).re =
      sin θ * cos θ * (1 - exp t ^ 2) / (cos θ ^ 2 + sin θ ^ 2 * exp t ^ 2) ∧
    (geodesicLine (↑(rotation θ) : PSL(2, ℝ)) t).im =
      exp t / (cos θ ^ 2 + sin θ ^ 2 * exp t ^ 2) := by
  have hD : 0 < cos θ ^ 2 + sin θ ^ 2 * exp t ^ 2 := by
    have h1 := cos_sq_add_sin_sq θ
    have h2 := exp_pos t
    rcases eq_or_ne (sin θ) 0 with h | h
    · rw [h] at h1 ⊢
      nlinarith
    · positivity
  have h1 : (geodesicLine (↑(rotation θ) : PSL(2, ℝ)) t : ℂ) =
      (⟨sin θ * cos θ * (1 - exp t ^ 2) / (cos θ ^ 2 + sin θ ^ 2 * exp t ^ 2),
        exp t / (cos θ ^ 2 + sin θ ^ 2 * exp t ^ 2)⟩ : ℂ) := by
    have h2 : (geodesicLine (↑(rotation θ) : PSL(2, ℝ)) t : ℂ) =
        (cos θ * (⟨0, exp t⟩ : ℂ) + sin θ) / (-sin θ * (⟨0, exp t⟩ : ℂ) + cos θ) := by
      rw [geodesicLine_def, pslMk_smul, coe_specialLinearGroup_apply]
      simp
    have h3 : (-sin θ * (⟨0, exp t⟩ : ℂ) + cos θ) ≠ 0 := by
      intro h
      have h4 := congrArg Complex.normSq h
      rw [Complex.normSq_apply, Complex.normSq_zero] at h4
      simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im] at h4
      nlinarith
    rw [h2, div_eq_iff h3]
    have hD' := hD.ne'
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, eq_div_iff hD']
      linear_combination sin θ * exp t ^ 2 * cos_sq_add_sin_sq θ
    · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD']
      linear_combination cos θ * exp t * cos_sq_add_sin_sq θ
  exact ⟨congrArg Complex.re h1, congrArg Complex.im h1⟩

theorem cos_sq_add_sin_sq_mul_exp_sq_pos (θ t : ℝ) :
    0 < cos θ ^ 2 + sin θ ^ 2 * exp t ^ 2 := by
  have h3 := (geodesicLine (↑(rotation θ) : PSL(2, ℝ)) t).im_pos
  rw [(re_im_geodesicLine_rotation θ t).2] at h3
  exact (div_pos_iff_of_pos_left (exp_pos t)).1 h3

/-- The square of the absolute value of the points of the geodesics through `i`. -/
theorem normSq_geodesicLine_rotation (θ t : ℝ) :
    Complex.normSq (geodesicLine (↑(rotation θ) : PSL(2, ℝ)) t : ℂ) =
      (sin θ ^ 2 + cos θ ^ 2 * exp t ^ 2) / (cos θ ^ 2 + sin θ ^ 2 * exp t ^ 2) := by
  have hD := cos_sq_add_sin_sq_mul_exp_sq_pos θ t
  obtain ⟨h1, h2⟩ := re_im_geodesicLine_rotation θ t
  rw [Complex.normSq_apply, coe_re, coe_im, h1, h2]
  field_simp
  linear_combination -exp t ^ 2 * (cos θ ^ 2 + sin θ ^ 2 + 1) * cos_sq_add_sin_sq θ

private theorem cosh_dist_geodesicLine_rotation (θ s t : ℝ) :
    cosh (dist (geodesicLine 1 s) (geodesicLine (↑(rotation θ) : PSL(2, ℝ)) t)) =
      cosh s * cosh t - sinh s * sinh t * cos (2 * θ) := by
  obtain ⟨h1, h2⟩ := re_im_geodesicLine_rotation θ t
  have hD := cos_sq_add_sin_sq_mul_exp_sq_pos θ t
  have h3 : (geodesicLine 1 s).re = 0 := by simp [geodesicLine_one_apply]
  have h4 : (geodesicLine 1 s).im = exp s := by simp [geodesicLine_one_apply]
  have h5 := normSq_geodesicLine_rotation θ t
  rw [Complex.normSq_apply, coe_re, coe_im, h1, h2] at h5
  have h6 : (0 - sin θ * cos θ * (1 - exp t ^ 2) / (cos θ ^ 2 + sin θ ^ 2 * exp t ^ 2)) ^ 2 +
      exp s ^ 2 + (exp t / (cos θ ^ 2 + sin θ ^ 2 * exp t ^ 2)) ^ 2 =
      (sin θ ^ 2 + cos θ ^ 2 * exp t ^ 2) / (cos θ ^ 2 + sin θ ^ 2 * exp t ^ 2) + exp s ^ 2 := by
    rw [← h5]; ring
  rw [cosh_dist', h1, h2, h3, h4, h6, cosh_eq, cosh_eq, sinh_eq, sinh_eq, cos_two_mul', exp_neg,
    exp_neg]
  have := exp_pos s
  have := exp_pos t
  field_simp
  linear_combination ((1 + exp s ^ 2) * (1 + exp t ^ 2)) * cos_sq_add_sin_sq θ

private theorem cos_geodesicAngle_one_rotation (θ : ℝ) :
    cos (geodesicAngle 1 (↑(rotation θ) : PSL(2, ℝ))) = cos (2 * θ) := by
  have h : (2 * θ * Complex.I : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h1 : (Complex.exp (2 * θ * Complex.I)).re = cos (2 * θ) := by
    rw [h, Complex.exp_ofReal_mul_I_re]
  have h2 : ‖Complex.exp (2 * θ * Complex.I)‖ = 1 := by
    rw [h, Complex.norm_exp_ofReal_mul_I]
  rw [geodesicAngle_def, velocity_one, velocity_rotation_zero, InnerProductGeometry.cos_angle,
    norm_mul, norm_mul, h2, Complex.inner, ← h1]
  simp

/-- **The distance between two geodesics from one point**: for unit-speed geodesics `γ₁`, `γ₂` with
`γ₁(0) = γ₂(0)` that form the angle `α`,
`cosh d(γ₁(s), γ₂(t)) = cosh s cosh t - sinh s sinh t cos α`. -/
theorem cosh_dist_geodesicLine {g₁ g₂ : PSL(2, ℝ)} (h : geodesicLine g₁ 0 = geodesicLine g₂ 0)
    (s t : ℝ) : cosh (dist (geodesicLine g₁ s) (geodesicLine g₂ t)) =
      cosh s * cosh t - sinh s * sinh t * cos (geodesicAngle g₁ g₂) := by
  have h1 : (g₁⁻¹ * g₂) • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [mul_smul, ← geodesicLine_zero, ← h, geodesicLine_zero, inv_smul_smul]
  obtain ⟨θ, hθ⟩ :=
    Matrix.ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I h1
  have h2 : g₂ = g₁ * ↑(rotation θ) := by rw [← hθ, mul_inv_cancel_left]
  have h3 : geodesicAngle g₁ g₂ = geodesicAngle 1 (↑(rotation θ) : PSL(2, ℝ)) := by
    rw [← geodesicAngle_mul g₁ 1, mul_one, ← h2]
    rw [geodesicLine_zero, geodesicLine_zero, one_smul, ← hθ, h1]
  have h4 : dist (geodesicLine g₁ s) (geodesicLine g₂ t) =
      dist (geodesicLine 1 s) (geodesicLine (↑(rotation θ) : PSL(2, ℝ)) t) := by
    rw [← dist_smul g₁ (geodesicLine 1 s), smul_geodesicLine, smul_geodesicLine, mul_one, ← h2]
  rw [h3, h4, cosh_dist_geodesicLine_rotation, cos_geodesicAngle_one_rotation]

/-! ### The laws of cosines and sines -/

/-- **The hyperbolic law of cosines**: `cosh BC = cosh AB cosh AC - sinh AB sinh AC cos α`. -/
theorem cosh_dist_eq (A B C : ℍ) : cosh (dist B C) =
    cosh (dist A B) * cosh (dist A C) -
      sinh (dist A B) * sinh (dist A C) * cos (interiorAngle A B C) := by
  have h := cosh_dist_geodesicLine (g₁ := geodesicBetween A B) (g₂ := geodesicBetween A C)
    (by simp only [geodesicLine_geodesicBetween_zero]) (dist A B) (dist A C)
  rwa [geodesicLine_geodesicBetween_dist, geodesicLine_geodesicBetween_dist,
    ← interiorAngle_def] at h

/-- `sinh AB sinh AC sin α` is the square root of
`1 + 2 cosh AB cosh AC cosh BC - cosh² AB - cosh² AC - cosh² BC`, which is symmetric in the three
points. -/
theorem sinh_mul_sinh_mul_sin_sq (A B C : ℍ) :
    (sinh (dist A B) * sinh (dist A C) * sin (interiorAngle A B C)) ^ 2 =
      1 + 2 * cosh (dist A B) * cosh (dist A C) * cosh (dist B C) - cosh (dist A B) ^ 2 -
        cosh (dist A C) ^ 2 - cosh (dist B C) ^ 2 := by
  rw [cosh_dist_eq A B C]
  have h1 := cosh_sq (dist A B)
  have h2 := cosh_sq (dist A C)
  have h3 := sin_sq_add_cos_sq (interiorAngle A B C)
  linear_combination (sinh (dist A B) ^ 2 * sinh (dist A C) ^ 2) * h3 +
    (1 - cosh (dist A C) ^ 2) * h1 - sinh (dist A B) ^ 2 * h2

private theorem sinh_mul_sin_nonneg (A B C : ℍ) :
    0 ≤ sinh (dist A B) * sinh (dist A C) * sin (interiorAngle A B C) :=
  mul_nonneg (mul_nonneg (sinh_nonneg_iff.2 dist_nonneg) (sinh_nonneg_iff.2 dist_nonneg))
    (sin_nonneg_of_nonneg_of_le_pi (interiorAngle_nonneg A B C) (interiorAngle_le_pi A B C))

private theorem sinh_mul_sin_rotate (A B C : ℍ) :
    sinh (dist A B) * sinh (dist A C) * sin (interiorAngle A B C) =
      sinh (dist A B) * sinh (dist B C) * sin (interiorAngle B C A) := by
  have h := sinh_mul_sin_nonneg B C A
  rw [mul_comm (sinh (dist B C)), dist_comm B A] at h
  refine (pow_left_inj₀ (sinh_mul_sin_nonneg A B C) h two_ne_zero).1 ?_
  have h1 := sinh_mul_sinh_mul_sin_sq B C A
  rw [mul_comm (sinh (dist B C)), dist_comm B A, dist_comm C A] at h1
  rw [sinh_mul_sinh_mul_sin_sq, h1]
  ring

private theorem sinh_dist_pos {A B : ℍ} (h : A ≠ B) : 0 < sinh (dist A B) :=
  sinh_pos_iff.2 (dist_pos.2 h)

/-- **The hyperbolic law of sines**: `sin α sinh AC = sin β sinh BC`. -/
theorem sin_interiorAngle_mul_sinh {A B : ℍ} (h : A ≠ B) (C : ℍ) :
    sin (interiorAngle A B C) * sinh (dist A C) = sin (interiorAngle B C A) * sinh (dist B C) := by
  refine mul_left_cancel₀ (sinh_dist_pos h).ne' ?_
  linear_combination sinh_mul_sin_rotate A B C

/-- **The hyperbolic law of sines** as an equality of quotients. -/
theorem sin_interiorAngle_div_sinh {A B C : ℍ} (hAB : A ≠ B) (hBC : B ≠ C) (hCA : C ≠ A) :
    sin (interiorAngle A B C) / sinh (dist B C) = sin (interiorAngle B C A) / sinh (dist C A) := by
  rw [div_eq_div_iff (sinh_dist_pos hBC).ne' (sinh_dist_pos hCA).ne', dist_comm C A,
    sin_interiorAngle_mul_sinh hAB]

/-- **The hyperbolic law of cosines for the angles**:
`cos γ = - cos α cos β + sin α sin β cosh AB`. -/
theorem cos_interiorAngle_eq {A B C : ℍ} (hAB : A ≠ B) (hBC : B ≠ C) (hCA : C ≠ A) :
    cos (interiorAngle C A B) = -cos (interiorAngle A B C) * cos (interiorAngle B C A) +
      sin (interiorAngle A B C) * sin (interiorAngle B C A) * cosh (dist A B) := by
  have h1 := cosh_dist_eq A B C
  have h2 := cosh_dist_eq B C A
  have h3 := cosh_dist_eq C A B
  have h4 := cosh_sq (dist A B)
  have h5 := sinh_mul_sinh_mul_sin_sq A B C
  have h6 := sinh_mul_sin_rotate A B C
  rw [dist_comm C A, dist_comm C B] at h3
  rw [dist_comm C A, dist_comm B A] at h2
  have p1 := (sinh_dist_pos hAB).ne'
  have p2 := (sinh_dist_pos hBC).ne'
  have p3 := (sinh_dist_pos hCA).ne'
  rw [dist_comm C A] at p3
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 p1) (mul_ne_zero p2 p3)) ?_
  linear_combination sinh (dist A B) ^ 2 * h3 +
    sinh (dist A B) * sinh (dist B C) * cos (interiorAngle B C A) * h1 +
    (cosh (dist A B) * cosh (dist A C) - cosh (dist B C)) * h2 -
    (cosh (dist A C) * cosh (dist B C) - cosh (dist A B)) * h4 -
    cosh (dist A B) * h5 + cosh (dist A B) * sinh (dist A B) * sinh (dist A C) *
      sin (interiorAngle A B C) * h6

/-! ### The angle in the sense of metric geometry -/

theorem curvatureCosine_neg_one (r : ℝ) : TauCeti.curvatureCosine (-1) r = cosh r := by
  rw [TauCeti.curvatureCosine_of_neg (by norm_num)]
  norm_num

theorem curvatureSine_neg_one (r : ℝ) : TauCeti.curvatureSine (-1) r = sinh r := by
  rw [TauCeti.curvatureSine_of_neg (by norm_num)]
  norm_num

/-- The solution of the law of cosines for the angle is the comparison angle for the
curvature `-1`. -/
theorem eq_compAngle_of_cosh_eq {a b c θ : ℝ} (ha : 0 < a) (hb : 0 < b) (h₁ : a ≤ b + c)
    (h₂ : b ≤ a + c) (h₃ : c ≤ a + b) (hθ : θ ∈ Icc 0 π)
    (h : cosh c = cosh a * cosh b - sinh a * sinh b * cos θ) : θ = compAngle (-1) a b c := by
  have h1 := (IsModelTriangle.of_nonpos (κ := -1) (by norm_num) h₁ h₂ h₃).cos_compAngle_of_ne_zero
    (by norm_num) ha hb
  simp only [curvatureCosine_neg_one, curvatureSine_neg_one] at h1
  refine injOn_cos hθ ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩ ?_
  have ha' := sinh_pos_iff.2 ha
  have hb' := sinh_pos_iff.2 hb
  refine mul_left_cancel₀ (mul_pos ha' hb').ne' ?_
  linarith

/-- The angle of a hyperbolic triangle is its comparison angle for the curvature `-1`. -/
theorem interiorAngle_eq_compAngle {A B C : ℍ} (hAB : A ≠ B) (hAC : A ≠ C) :
    interiorAngle A B C = compAngle (-1) (dist A B) (dist A C) (dist B C) :=
  eq_compAngle_of_cosh_eq (dist_pos.2 hAB) (dist_pos.2 hAC)
    (by rw [dist_comm B C]; exact dist_triangle A C B) (dist_triangle A B C)
    (by rw [dist_comm A B]; exact dist_triangle B A C)
    ⟨interiorAngle_nonneg A B C, interiorAngle_le_pi A B C⟩ (cosh_dist_eq A B C)

/-- Two unit-speed geodesics with a common starting point form the angle of their velocities. -/
theorem hasAngle_geodesicLine {g₁ g₂ : PSL(2, ℝ)} (h : geodesicLine g₁ 0 = geodesicLine g₂ 0) :
    HasAngle (geodesicLine g₁) (geodesicLine g₂) (geodesicAngle g₁ g₂) := by
  have hs (g : PSL(2, ℝ)) : IsShortestOn (geodesicLine g) (Icc 0 1) := fun u _ v _ ↦
    dist_geodesicLine g u v
  refine (tendsto_compAngleAt_iff (-1) one_pos one_pos (hs g₁) (hs g₂) h).1 ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with q hq
  have h1 : dist (geodesicLine g₁ 0) (geodesicLine g₁ q.1) = q.1 := by
    rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_pos hq.1]
  have h2 : dist (geodesicLine g₂ 0) (geodesicLine g₂ q.2) = q.2 := by
    rw [dist_geodesicLine, zero_sub, abs_neg, abs_of_pos hq.2]
  have t1 := dist_triangle (geodesicLine g₁ 0) (geodesicLine g₂ q.2) (geodesicLine g₁ q.1)
  have t2 := dist_triangle (geodesicLine g₂ 0) (geodesicLine g₁ q.1) (geodesicLine g₂ q.2)
  have t3 := dist_triangle_left (geodesicLine g₁ q.1) (geodesicLine g₂ q.2) (geodesicLine g₁ 0)
  rw [h, h2, ← h, h1, dist_comm (geodesicLine g₂ q.2)] at t1
  rw [h2, ← h, h1] at t2
  rw [h1, h, h2] at t3
  rw [compAngleAt, h1, h2]
  exact eq_compAngle_of_cosh_eq hq.1 hq.2 t1 t2 t3
    ⟨geodesicAngle_nonneg _ _, geodesicAngle_le_pi _ _⟩ (cosh_dist_geodesicLine h q.1 q.2)

/-! ### Collinear points -/

/-- The sine of the angle at `A` vanishes if and only if the three points are on a line. -/
theorem sin_interiorAngle_eq_zero_iff {A B C : ℍ} (hAC : A ≠ C) :
    sin (interiorAngle A B C) = 0 ↔ C ∈ range (geodesicLine (geodesicBetween A B)) := by
  have h0 : geodesicLine (geodesicBetween A B) 0 = geodesicLine (geodesicBetween A C) 0 := by
    simp only [geodesicLine_geodesicBetween_zero]
  have hC : geodesicLine (geodesicBetween A C) (dist A C) = C :=
    geodesicLine_geodesicBetween_dist A C
  have key (t : ℝ) := cosh_dist_geodesicLine h0 t (dist A C)
  rw [hC, ← interiorAngle_def] at key
  have hd := dist_pos.2 hAC
  constructor
  · intro h
    have h1 := sin_sq_add_cos_sq (interiorAngle A B C)
    rw [h] at h1
    have h2 : cos (interiorAngle A B C) = 1 ∨ cos (interiorAngle A B C) = -1 :=
      mul_self_eq_one_iff.1 (by rw [← sq]; linarith)
    have h3 (t : ℝ) (ht : cosh (dist (geodesicLine (geodesicBetween A B) t) C) = 1) :
        C ∈ range (geodesicLine (geodesicBetween A B)) :=
      ⟨t, dist_eq_zero.1 (by_contra fun h ↦ (one_lt_cosh.2 h).ne' ht)⟩
    have h4 := cosh_sq (dist A C)
    rcases h2 with h2 | h2
    · refine h3 (dist A C) ?_
      rw [key, h2]
      linear_combination h4
    · refine h3 (-dist A C) ?_
      rw [key, h2, cosh_neg, sinh_neg]
      linear_combination h4
  · rintro ⟨t, ht⟩
    have h1 : dist A C = |t| := by
      rw [← ht]
      nth_rw 1 [← geodesicLine_geodesicBetween_zero A B]
      rw [dist_geodesicLine, zero_sub, abs_neg]
    have h2 := key t
    rw [ht, dist_self, cosh_zero, h1, cosh_abs] at h2
    have h3 := cosh_sq t
    have h4 : sinh t ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 fun h ↦ ?_
      rw [sinh_eq_zero.1 h, abs_zero] at h1
      exact hd.ne' h1
    have h5 : sinh |t| ^ 2 = sinh t ^ 2 := by rw [← abs_sinh, sq_abs]
    have h6 : (sinh t * sinh |t| * cos (interiorAngle A B C)) ^ 2 = (sinh t ^ 2) ^ 2 :=
      congrArg (· ^ 2) (by linear_combination h3 + h2)
    have h7 : cos (interiorAngle A B C) ^ 2 = 1 := by
      refine mul_left_cancel₀ (pow_ne_zero 2 h4) ?_
      linear_combination h6 - sinh t ^ 2 * cos (interiorAngle A B C) ^ 2 * h5
    have h8 := sin_sq_add_cos_sq (interiorAngle A B C)
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)

/-- The angle at `A` is strictly between `0` and `π` if and only if the points are not on a
line. -/
theorem interiorAngle_mem_Ioo_iff {A B C : ℍ} (hAC : A ≠ C) :
    interiorAngle A B C ∈ Ioo 0 π ↔ C ∉ range (geodesicLine (geodesicBetween A B)) := by
  rw [← sin_interiorAngle_eq_zero_iff hAC]
  refine ⟨fun h ↦ (sin_pos_of_mem_Ioo h).ne', fun h ↦
    ⟨(interiorAngle_nonneg A B C).lt_of_ne' fun h1 ↦ h (by rw [h1, sin_zero]),
      (interiorAngle_le_pi A B C).lt_of_ne fun h1 ↦ h (by rw [h1, sin_pi])⟩⟩

theorem sin_interiorAngle_pos {A B C : ℍ} (hAC : A ≠ C)
    (hC : C ∉ range (geodesicLine (geodesicBetween A B))) : 0 < sin (interiorAngle A B C) :=
  sin_pos_of_mem_Ioo ((interiorAngle_mem_Ioo_iff hAC).2 hC)

private theorem ne_of_notMem {A B C : ℍ} (hC : C ∉ range (geodesicLine (geodesicBetween A B))) :
    A ≠ C ∧ B ≠ C :=
  ⟨fun h ↦ hC (h ▸ mem_range_geodesicLine_geodesicBetween_left A B),
    fun h ↦ hC (h ▸ mem_range_geodesicLine_geodesicBetween_right A B)⟩

private theorem sin_pos_pair {A B C : ℍ} (hC : C ∉ range (geodesicLine (geodesicBetween A B))) :
    0 < sin (interiorAngle A B C) ∧ 0 < sin (interiorAngle B C A) := by
  obtain ⟨h1, h2⟩ := ne_of_notMem hC
  refine ⟨sin_interiorAngle_pos h1 hC, ?_⟩
  rw [interiorAngle_comm]
  exact sin_interiorAngle_pos h2 (by rwa [range_geodesicLine_geodesicBetween_swap])

/-! ### Triangles with given angles -/

/-- The sum of the angles of a hyperbolic triangle is less than `π`. -/
theorem interiorAngle_add_add_lt_pi {A B C : ℍ} (hAB : A ≠ B)
    (hC : C ∉ range (geodesicLine (geodesicBetween A B))) :
    interiorAngle A B C + interiorAngle B C A + interiorAngle C A B < π := by
  obtain ⟨h1, h2⟩ := ne_of_notMem hC
  obtain ⟨h3, h4⟩ := sin_pos_pair hC
  have h5 := cos_interiorAngle_eq hAB h2 h1.symm
  have h6 : 1 < cosh (dist A B) := one_lt_cosh.2 (dist_pos.2 hAB).ne'
  have h7 := interiorAngle_add_add_le_pi hAB hC
  have h8 := interiorAngle_nonneg C A B
  have h9 : cos (π - (interiorAngle A B C + interiorAngle B C A)) < cos (interiorAngle C A B) := by
    rw [cos_pi_sub, cos_add, h5]
    nlinarith [mul_pos h3 h4]
  have h10 := (strictAntiOn_cos.lt_iff_gt
    ⟨by linarith, by linarith [interiorAngle_nonneg A B C, interiorAngle_nonneg B C A]⟩
    ⟨h8, interiorAngle_le_pi C A B⟩).1 h9
  linarith

/-- **Triangles with the same angles have the same sides.** -/
theorem dist_eq_of_interiorAngle_eq {A B C A' B' C' : ℍ} (hAB : A ≠ B)
    (hC : C ∉ range (geodesicLine (geodesicBetween A B))) (hAB' : A' ≠ B') (hBC' : B' ≠ C')
    (hCA' : C' ≠ A') (hα : interiorAngle A B C = interiorAngle A' B' C')
    (hβ : interiorAngle B C A = interiorAngle B' C' A')
    (hγ : interiorAngle C A B = interiorAngle C' A' B') : dist A B = dist A' B' := by
  obtain ⟨h1, h2⟩ := ne_of_notMem hC
  obtain ⟨h3, h4⟩ := sin_pos_pair hC
  have h5 := cos_interiorAngle_eq hAB h2 h1.symm
  have h6 := cos_interiorAngle_eq hAB' hBC' hCA'
  rw [← hα, ← hβ, ← hγ, h5] at h6
  exact cosh_strictMonoOn.injOn dist_nonneg dist_nonneg
    (mul_left_cancel₀ (mul_pos h3 h4).ne' (add_left_cancel h6))

end TopComb.HyperbolicPlane
