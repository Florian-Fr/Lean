module

public import TopComb.HyperbolicPlane.Lines
public import TopComb.HyperbolicPlane.ModelBridge
public import TopComb.IdealBoundary.Action
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation

/-!
# Rays, Busemann functions and horocycles of the hyperbolic plane

The rays of the upper half-plane `ℍ` are the halves `lineRay g : t ↦ geodesicLine g t`, `t ≥ 0`, of
the geodesic lines, for `g : PSL(2, ℝ)` (`exists_eq_lineRay`); the ray for `g = 1` is
`t ↦ i exp t`.

* `atBoundedDist_lineRay_iff`: two rays are asymptotic if and only if they have the same end point
  `g • ∞` in `ℝ ∪ {∞}`.
* `busemann_lineRay`: **the Busemann function of the vertical ray is `z ↦ -log (Im z)`**, and that
  of `lineRay g` is `z ↦ -log (Im (g⁻¹ • z))`. For the ray that ends at a real point `a` it is
  `log (|z - a|² / Im z)` up to a constant (`busemann_lineRay_real`).
* `horosphere_iff`: **the horocycles are the horizontal lines and the circles that are tangent to
  the real line**.
* `exists_tendsto_exp_mul_dist`: for two geodesic lines with the same end point the distance of the
  points with suitable parameters tends to `0` like `L exp (-t)`, and `L = 0` only if the lines are
  equal.
* `existsUnique_geodesicLine_asymptotic`: through every point there is exactly one line asymptotic
  to a given one.

Compare Section 5.3.3 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001).
-/

@[expose] public section

open Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.HadamardSpaces TopComb.HyperbolicPlane
  Topology TauCeti.UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup
open _root_.UpperHalfPlane (cosh_dist)
open scoped NNReal UpperHalfPlane MatrixGroups OnePoint

namespace TopComb.IdealBoundary

instance : IsCATZeroSpace ℍ :=
  isCATSpace_zero_iff.1 (IsCATSpace.mono_curvature (κ := -1) (by norm_num))

/-! ### Rays -/

/-- The half `t ≥ 0` of a geodesic line of the upper half-plane. -/
noncomputable def lineRay (g : PSL(2, ℝ)) (t : ℝ≥0) : ℍ := geodesicLine g t

theorem isometry_lineRay (g : PSL(2, ℝ)) : Isometry (lineRay g) :=
  (isometry_geodesicLine g).comp NNReal.isometry_coe

theorem smul_lineRay (h g : PSL(2, ℝ)) (t : ℝ≥0) : h • lineRay g t = lineRay (h * g) t :=
  smul_geodesicLine h g t

/-- **Every ray of the upper half-plane is a half of a geodesic line.** -/
theorem exists_eq_lineRay {γ : ℝ≥0 → ℍ} (hγ : Isometry γ) : ∃ g : PSL(2, ℝ), γ = lineRay g := by
  obtain ⟨g, hg⟩ := exists_eqOn_geodesicLine_of_isShortestOn
    (γ := fun t : ℝ => γ t.toNNReal) (s := Ici 0) (fun u hu v hv => by
      rw [hγ.dist_eq, NNReal.dist_eq, Real.coe_toNNReal u hu, Real.coe_toNNReal v hv])
  refine ⟨g, funext fun t => ?_⟩
  have h : γ (t : ℝ).toNNReal = geodesicLine g t := hg (mem_Ici.2 t.coe_nonneg)
  rwa [Real.toNNReal_coe] at h

theorem lineRay_injective : Function.Injective lineRay := fun g h hgh =>
  geodesicLine_eq_of_eq (s := 0) (t := 1) zero_ne_one (by simpa [lineRay] using congrFun hgh 0)
    (by simpa [lineRay] using congrFun hgh 1)

/-! ### Vertical lines -/

/-- The element `z ↦ exp s * z + a` of `PSL(2, ℝ)`, which fixes the point at infinity. -/
noncomputable def affineMotion (a s : ℝ) : PSL(2, ℝ) :=
  upperRightHom a * ↑(Matrix.SpecialLinearGroup.dilation s)

theorem affineMotion_smul_infty (a s : ℝ) : affineMotion a s • (∞ : OnePoint ℝ) = ∞ := by
  rw [affineMotion, mul_smul, dilation_smul_infty, upperRightHom_smul_infty]

theorem exists_eq_affineMotion {g : PSL(2, ℝ)} (hg : g • (∞ : OnePoint ℝ) = ∞) :
    ∃ a s : ℝ, g = affineMotion a s := exists_eq_upperRightHom_mul_dilation hg

/-- The motions that fix the point at infinity give vertical lines. -/
theorem coe_geodesicLine_affineMotion (a s t : ℝ) :
    (geodesicLine (affineMotion a s) t : ℂ) = a + Real.exp (s + t) * Complex.I := by
  rw [affineMotion, geodesicLine_mul_dilation, ← mul_one (upperRightHom a), ← smul_geodesicLine,
    upperRightHom_smul, _root_.UpperHalfPlane.coe_vadd, coe_geodesicLine_one]

theorem im_geodesicLine_affineMotion (a s t : ℝ) :
    (geodesicLine (affineMotion a s) t).im = Real.exp (s + t) := by
  rw [← _root_.UpperHalfPlane.coe_im, coe_geodesicLine_affineMotion, Complex.add_im,
    Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one]

theorem re_geodesicLine_affineMotion (a s t : ℝ) :
    (geodesicLine (affineMotion a s) t).re = a := by
  rw [← _root_.UpperHalfPlane.coe_re, coe_geodesicLine_affineMotion, Complex.add_re,
    Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

theorem re_geodesicLine_one (t : ℝ) : (geodesicLine 1 t).re = 0 := by
  rw [← _root_.UpperHalfPlane.coe_re, coe_geodesicLine_one, Complex.re_ofReal_mul, Complex.I_re,
    mul_zero]

theorem im_geodesicLine_one (t : ℝ) : (geodesicLine 1 t).im = Real.exp t := by
  rw [← _root_.UpperHalfPlane.coe_im, coe_geodesicLine_one, Complex.im_ofReal_mul, Complex.I_im,
    mul_one]

/-- **The distance of two vertical lines**, at points with the same height. -/
theorem dist_geodesicLine_affineMotion (a s t : ℝ) :
    dist (geodesicLine 1 t) (geodesicLine (affineMotion a s) (t - s)) =
      2 * Real.arsinh (|a| / 2 * Real.exp (-t)) := by
  rw [_root_.UpperHalfPlane.dist_eq, im_geodesicLine_affineMotion, im_geodesicLine_one,
    coe_geodesicLine_one, coe_geodesicLine_affineMotion, add_sub_cancel,
    Real.sqrt_mul_self (Real.exp_pos t).le, dist_comm, dist_eq_norm,
    add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs, Real.exp_neg]
  congr 2
  field_simp

private theorem dist_mul_affineMotion (g : PSL(2, ℝ)) (a s t : ℝ) :
    dist (geodesicLine g t) (geodesicLine (g * affineMotion a s) (t - s)) =
      2 * Real.arsinh (|a| / 2 * Real.exp (-t)) := by
  rw [← dist_geodesicLine_affineMotion a s t, ← smul_geodesicLine, ← mul_one g,
    ← smul_geodesicLine, mul_one, dist_smul]

private theorem exists_eq_mul_affineMotion {g h : PSL(2, ℝ)}
    (hgh : g • (∞ : OnePoint ℝ) = h • ∞) : ∃ a s : ℝ, h = g * affineMotion a s := by
  obtain ⟨a, s, has⟩ := exists_eq_affineMotion (g := g⁻¹ * h) (by
    rw [mul_smul, ← hgh, inv_smul_smul])
  exact ⟨a, s, by rw [← has, mul_inv_cancel_left]⟩

/-! ### Asymptotic lines -/

private theorem atBoundedDist_of_smul_infty {g h : PSL(2, ℝ)}
    (hgh : g • (∞ : OnePoint ℝ) = h • ∞) : AtBoundedDist (lineRay g) (lineRay h) := by
  obtain ⟨a, s, rfl⟩ := exists_eq_mul_affineMotion hgh
  refine ⟨2 * Real.arsinh (|a| / 2) + |s|, fun t => ?_⟩
  refine (dist_triangle _ (geodesicLine (g * affineMotion a s) (t - s)) _).trans
    (add_le_add ?_ ?_)
  · rw [lineRay, dist_mul_affineMotion]
    have h1 : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 t.coe_nonneg)
    have h2 : |a| / 2 * Real.exp (-(t : ℝ)) ≤ |a| / 2 := mul_le_of_le_one_right (by positivity) h1
    linarith [Real.arsinh_le_arsinh.2 h2]
  · rw [lineRay, (isometry_geodesicLine _).dist_eq, Real.dist_eq, sub_sub_cancel_left, abs_neg]

/-- **Two rays of the hyperbolic plane are asymptotic if and only if they have the same end point**
in `ℝ ∪ {∞}`. -/
theorem atBoundedDist_lineRay_iff {g h : PSL(2, ℝ)} :
    AtBoundedDist (lineRay g) (lineRay h) ↔ g • (∞ : OnePoint ℝ) = h • ∞ := by
  refine ⟨fun H => ?_, atBoundedDist_of_smul_infty⟩
  obtain ⟨k, hk0, hk⟩ := exists_geodesicLine_zero_eq_and_smul_infty_eq (geodesicLine g 0) (h • ∞)
  have h1 : lineRay g = lineRay k := ray_eq_of_atBoundedDist (isometry_lineRay g)
    (isometry_lineRay k) (H.trans (atBoundedDist_of_smul_infty hk.symm))
      (by simpa [lineRay] using hk0.symm)
  rw [lineRay_injective h1, hk]

/-- **Asymptotic lines approach each other exponentially**: if two geodesic lines have the same end
point for `t → ∞`, then for a suitable `t₀` the distance of the points with the parameters `t` and
`t + t₀` tends to `0`, and `exp t` times this distance has a finite limit `L`, which is positive
unless the lines are equal. -/
theorem exists_tendsto_exp_mul_dist {g h : PSL(2, ℝ)} (hgh : g • (∞ : OnePoint ℝ) = h • ∞) :
    ∃ t₀ L : ℝ, Tendsto (fun t => dist (geodesicLine g t) (geodesicLine h (t + t₀))) atTop (𝓝 0) ∧
      Tendsto (fun t => Real.exp t * dist (geodesicLine g t) (geodesicLine h (t + t₀))) atTop
        (𝓝 L) ∧ 0 ≤ L ∧ (L = 0 ↔ range (geodesicLine g) = range (geodesicLine h)) := by
  obtain ⟨a, s, rfl⟩ := exists_eq_mul_affineMotion hgh
  have hu : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_neg_atTop_nhds_zero,
      .of_forall fun t => (Real.exp_pos _).ne'⟩
  have hf : HasDerivAt (fun u : ℝ => 2 * Real.arsinh (|a| / 2 * u)) |a| 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul (|a| / 2)).arsinh).const_mul 2
    refine h1.congr_deriv ?_
    simp
    ring
  refine ⟨-s, |a|, ?_, ?_, abs_nonneg a, ?_⟩
  · simp only [← sub_eq_add_neg, dist_mul_affineMotion]
    have h1 := hf.continuousAt.tendsto.comp (hu.mono_right nhdsWithin_le_nhds)
    simp only [mul_zero, Real.arsinh_zero] at h1
    exact h1
  · simp only [← sub_eq_add_neg, dist_mul_affineMotion]
    refine (hf.tendsto_slope_zero.comp hu).congr fun t => ?_
    simp [Real.exp_neg]
  · rw [abs_eq_zero]
    constructor
    · rintro rfl
      rw [affineMotion, AddChar.map_zero_eq_one, one_mul, range_geodesicLine_mul_dilation]
    · intro h
      have h1 : geodesicLine g 0 ∈ range (geodesicLine g) := mem_range_self 0
      rw [h] at h1
      obtain ⟨t, ht⟩ := h1
      rw [← smul_geodesicLine, ← mul_one g, mul_one, ← mul_one g, ← smul_geodesicLine,
        mul_one, smul_left_cancel_iff] at ht
      have h2 := re_geodesicLine_affineMotion a s t
      rw [ht, re_geodesicLine_one] at h2
      exact h2.symm

/-- **Through every point there is exactly one line that is asymptotic to a given line**, with a
given orientation. -/
theorem existsUnique_geodesicLine_asymptotic (g : PSL(2, ℝ)) (p : ℍ) :
    ∃! h : PSL(2, ℝ), geodesicLine h 0 = p ∧ AtBoundedDist (lineRay g) (lineRay h) := by
  obtain ⟨h, h0, h1⟩ := exists_geodesicLine_zero_eq_and_smul_infty_eq p (g • ∞)
  refine ⟨h, ⟨h0, atBoundedDist_lineRay_iff.2 h1.symm⟩, fun k hk => ?_⟩
  exact eq_of_geodesicLine_zero_eq_of_smul_infty_eq (hk.1.trans h0.symm)
    ((atBoundedDist_lineRay_iff.1 hk.2).symm.trans h1.symm)

/-! ### Busemann functions -/

/-- **The Busemann function of the vertical ray `t ↦ i exp t`** is `z ↦ -log (Im z)`. -/
theorem busemann_lineRay_one (z : ℍ) : busemann (lineRay 1) z = -Real.log z.im := by
  have hz := z.im_pos
  have hγ := isometry_lineRay 1
  -- `exp (d(z, i exp t) - t)` tends to `1 / Im z`
  have h1 (t : ℝ≥0) : Real.exp (dist z (lineRay 1 t) - t) =
      1 / z.im + (z.re ^ 2 + z.im ^ 2) / z.im * Real.exp (-(2 * t)) -
        Real.exp (-(dist z (lineRay 1 t) - t) - 2 * t) := by
    have hre : (lineRay 1 t).re = 0 := re_geodesicLine_one t
    have him : (lineRay 1 t).im = Real.exp t := im_geodesicLine_one t
    have h2 := _root_.UpperHalfPlane.cosh_dist' z (lineRay 1 t)
    rw [hre, him, Real.cosh_eq, sub_zero, div_eq_div_iff two_ne_zero (by positivity)] at h2
    set d := dist z (lineRay 1 t)
    have e1 : Real.exp (d - t) = Real.exp d * Real.exp (-t) := by rw [← Real.exp_add]; rfl
    have e2 : Real.exp (-(d - t) - 2 * t) = Real.exp (-d) * Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e3 : Real.exp (-(2 * (t : ℝ))) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e4 : Real.exp (t : ℝ) * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    rw [e1, e2, e3]
    set u := Real.exp (-(t : ℝ))
    set w := Real.exp (t : ℝ)
    field_simp
    linear_combination (u ^ 2 / 2) * h2 +
      (Real.exp d * z.im * u + Real.exp (-d) * z.im * u - w * u - 1) * (-e4)
  have h3 : Tendsto (fun t : ℝ≥0 => Real.exp (-(2 * (t : ℝ)))) atTop (𝓝 0) := by
    have h4 : Tendsto (fun t : ℝ≥0 => 2 * (t : ℝ)) atTop atTop :=
      (NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop two_pos
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h4
  have h4 : Tendsto (fun t : ℝ≥0 => Real.exp (-(dist z (lineRay 1 t) - t) - 2 * t)) atTop
      (𝓝 0) := by
    have h5 := ((Real.continuous_exp.tendsto _).comp (tendsto_busemann hγ z).neg).mul h3
    rw [mul_zero] at h5
    refine h5.congr fun t => ?_
    rw [Function.comp_apply, ← Real.exp_add]
    rfl
  have h5 : Tendsto (fun t : ℝ≥0 => Real.exp (dist z (lineRay 1 t) - t)) atTop (𝓝 (1 / z.im)) := by
    simp only [h1]
    simpa using (tendsto_const_nhds.add (h3.const_mul _)).sub h4
  refine busemann_eq_of_tendsto ?_
  have h6 := h5.log (by positivity)
  simpa only [Real.log_exp, one_div, Real.log_inv] using h6

theorem im_affineMotion_smul (a s : ℝ) (z : ℍ) :
    (affineMotion a s • z).im = Real.exp s * z.im := by
  rw [affineMotion, mul_smul, upperRightHom_smul, _root_.UpperHalfPlane.vadd_im,
    _root_.UpperHalfPlane.pslMk_smul, ← _root_.UpperHalfPlane.coe_im, coe_dilation_smul,
    Complex.im_ofReal_mul, _root_.UpperHalfPlane.coe_im]

/-- **The motions `z ↦ exp s * z + a` of the half-plane that fix the point `∞`** change its Busemann
function by the constant `-s`. -/
theorem busemann_affineMotion_smul (a s : ℝ) (z : ℍ) :
    busemann (lineRay 1) (affineMotion a s • z) = busemann (lineRay 1) z - s := by
  rw [busemann_lineRay_one, busemann_lineRay_one, im_affineMotion_smul,
    Real.log_mul (Real.exp_pos s).ne' z.im_ne_zero, Real.log_exp]
  ring

/-- **The Busemann functions of the hyperbolic plane.** -/
theorem busemann_lineRay (g : PSL(2, ℝ)) (z : ℍ) :
    busemann (lineRay g) z = -Real.log (g⁻¹ • z).im := by
  have h1 : lineRay g = (g • ·) ∘ lineRay 1 := by
    funext t
    rw [Function.comp_apply, smul_lineRay, mul_one]
  have h2 := busemann_comp_isometry (isometry_smul ℍ g) (lineRay 1) (g⁻¹ • z)
  rw [← h1, smul_inv_smul, busemann_lineRay_one] at h2
  exact h2

/-- The motion that maps the vertical ray over `0` to the vertical ray over `a` with the other
orientation. -/
theorem im_inv_upperRightHom_mul_pslS_smul (a : ℝ) (z : ℍ) :
    ((upperRightHom a * pslS)⁻¹ • z).im = z.im / dist (z : ℂ) a ^ 2 := by
  have h1 : (upperRightHom a * pslS)⁻¹ • z = _root_.ModularGroup.S • upperRightHom (-a) • z := by
    rw [mul_inv_rev, pslS_inv, mul_smul, pslS_smul, AddChar.map_neg_eq_inv]
  rw [h1, _root_.UpperHalfPlane.modular_S_smul, _root_.UpperHalfPlane.mk_im, upperRightHom_smul,
    _root_.UpperHalfPlane.coe_vadd, Complex.inv_im, dist_eq_norm, Complex.sq_norm]
  congr 1
  · simp
  · rw [Complex.normSq_neg, Complex.ofReal_neg, neg_add_eq_sub]

theorem upperRightHom_mul_pslS_smul_infty (a : ℝ) :
    (upperRightHom a * pslS) • (∞ : OnePoint ℝ) = (a : OnePoint ℝ) := by
  rw [mul_smul, pslS_smul_infty, upperRightHom_smul_coe, zero_add]

/-- **The Busemann function of a ray that ends at the real point `a`** is, up to a constant,
`z ↦ log (|z - a|² / Im z)`. -/
theorem busemann_lineRay_real (a : ℝ) (z : ℍ) :
    busemann (lineRay (upperRightHom a * pslS)) z = Real.log (dist (z : ℂ) a ^ 2 / z.im) := by
  rw [busemann_lineRay, im_inv_upperRightHom_mul_pslS_smul, ← Real.log_inv, inv_div]

/-! ### Horocycles in the half-plane -/

private theorem log_eq_iff {x y : ℝ} (hx : 0 < x) : Real.log x = y ↔ x = Real.exp y := by
  rw [← Real.exp_eq_exp, Real.exp_log hx]

/-- **Horocycles at the point at infinity are the horizontal lines.** -/
theorem horosphere_lineRay_one (r : ℝ) : horosphere (lineRay 1) r = {z | z.im = Real.exp (-r)} := by
  ext z
  rw [mem_horosphere, busemann_lineRay_one, neg_eq_iff_eq_neg, mem_ofPred_eq,
    log_eq_iff z.im_pos]

theorem horoball_lineRay_one (r : ℝ) : horoball (lineRay 1) r = {z | Real.exp (-r) ≤ z.im} := by
  ext z
  rw [mem_horoball, busemann_lineRay_one, neg_le, mem_ofPred_eq, Real.le_log_iff_exp_le z.im_pos]

/-- For `R > 0` the equation `|z - a|² = 2 R Im z` describes the circle with radius `R` that is
tangent to the real line at `a`. -/
theorem dist_sq_eq_iff_dist_eq (a : ℝ) {R : ℝ} (hR : 0 < R) (z : ℂ) :
    dist z a ^ 2 = 2 * R * z.im ↔ dist z (a + R * Complex.I) = R := by
  rw [← sq_eq_sq₀ dist_nonneg hR.le, dist_eq_norm, dist_eq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im]
  constructor <;> intro h <;> linear_combination h

theorem dist_sq_le_iff_dist_le (a : ℝ) {R : ℝ} (hR : 0 < R) (z : ℂ) :
    dist z a ^ 2 ≤ 2 * R * z.im ↔ dist z (a + R * Complex.I) ≤ R := by
  rw [← sq_le_sq₀ dist_nonneg hR.le, dist_eq_norm, dist_eq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im]
  constructor <;> intro h <;> linear_combination h

/-- **Horocycles at a real point `a` are the circles that are tangent to the real line at `a`.** -/
theorem horosphere_lineRay_real (a r : ℝ) : horosphere (lineRay (upperRightHom a * pslS)) r =
    {z : ℍ | dist (z : ℂ) (a + (Real.exp r / 2 : ℝ) * Complex.I) = Real.exp r / 2} := by
  ext z
  have h0 : 0 < dist (z : ℂ) a := dist_pos.2 fun h => z.im_ne_zero (by
    rw [← _root_.UpperHalfPlane.coe_im, h, Complex.ofReal_im])
  rw [mem_horosphere, busemann_lineRay_real, mem_ofPred_eq,
    ← dist_sq_eq_iff_dist_eq a (by positivity), log_eq_iff (by positivity),
    div_eq_iff z.im_ne_zero, mul_div_cancel₀ _ two_ne_zero, _root_.UpperHalfPlane.coe_im]

theorem horoball_lineRay_real (a r : ℝ) : horoball (lineRay (upperRightHom a * pslS)) r =
    {z : ℍ | dist (z : ℂ) (a + (Real.exp r / 2 : ℝ) * Complex.I) ≤ Real.exp r / 2} := by
  ext z
  have h0 : 0 < dist (z : ℂ) a := dist_pos.2 fun h => z.im_ne_zero (by
    rw [← _root_.UpperHalfPlane.coe_im, h, Complex.ofReal_im])
  rw [mem_horoball, busemann_lineRay_real, mem_ofPred_eq,
    ← dist_sq_le_iff_dist_le a (by positivity), Real.log_le_iff_le_exp (by positivity),
    div_le_iff₀ z.im_pos, mul_div_cancel₀ _ two_ne_zero, _root_.UpperHalfPlane.coe_im]

/-- **The horocycles of the half-plane** are exactly the horizontal lines and the circles that are
tangent to the real line. -/
theorem horosphere_iff {S : Set ℍ} :
    (∃ (γ : ℝ≥0 → ℍ) (r : ℝ), Isometry γ ∧ S = horosphere γ r) ↔
      (∃ c : ℝ, 0 < c ∧ S = {z | z.im = c}) ∨
        ∃ a R : ℝ, 0 < R ∧ S = {z : ℍ | dist (z : ℂ) (a + R * Complex.I) = R} := by
  constructor
  · rintro ⟨γ, r, hγ, rfl⟩
    obtain ⟨g, rfl⟩ := exists_eq_lineRay hγ
    rcases h : g • (∞ : OnePoint ℝ) with _ | a
    · have h1 : AtBoundedDist (lineRay g) (lineRay 1) := by
        rw [atBoundedDist_lineRay_iff, h, one_smul]
        rfl
      rw [horosphere_eq_of_atBoundedDist (isometry_lineRay g) (isometry_lineRay 1) h1,
        horosphere_lineRay_one]
      exact Or.inl ⟨_, Real.exp_pos _, rfl⟩
    · have h1 : AtBoundedDist (lineRay g) (lineRay (upperRightHom a * pslS)) := by
        rw [atBoundedDist_lineRay_iff, h, upperRightHom_mul_pslS_smul_infty]
        rfl
      rw [horosphere_eq_of_atBoundedDist (isometry_lineRay g) (isometry_lineRay _) h1,
        horosphere_lineRay_real]
      exact Or.inr ⟨a, _, by positivity, rfl⟩
  · rintro (⟨c, hc, rfl⟩ | ⟨a, R, hR, rfl⟩)
    · refine ⟨lineRay 1, -Real.log c, isometry_lineRay 1, ?_⟩
      rw [horosphere_lineRay_one, neg_neg, Real.exp_log hc]
    · refine ⟨lineRay (upperRightHom a * pslS), Real.log (2 * R), isometry_lineRay _, ?_⟩
      rw [horosphere_lineRay_real, Real.exp_log (by positivity), mul_div_cancel_left₀ _ two_ne_zero]

/-! ### Closed balls -/

private theorem eq_of_mem_closedBall {τ t : ℝ} (z : ℍ) (hz : z.im = Real.exp τ)
    (h : dist z (geodesicLine 1 t) ≤ t - τ) : z = geodesicLine 1 τ := by
  have hd : 0 ≤ t - τ := dist_nonneg.trans h
  have h1 := Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hd] :
    |dist z (geodesicLine 1 t)| ≤ |t - τ|)
  rw [_root_.UpperHalfPlane.cosh_dist', re_geodesicLine_one, im_geodesicLine_one, hz, sub_zero,
    Real.cosh_eq, div_le_iff₀ (by positivity)] at h1
  have e1 : Real.exp (t - τ) * (Real.exp τ * Real.exp t) = Real.exp t ^ 2 := by
    rw [← mul_assoc, ← Real.exp_add, sub_add_cancel, sq]
  have e2 : Real.exp (-(t - τ)) * (Real.exp τ * Real.exp t) = Real.exp τ ^ 2 := by
    rw [mul_comm (Real.exp τ), ← mul_assoc, ← Real.exp_add, neg_sub, sub_add_cancel, sq]
  have h2 : z.re ^ 2 ≤ 0 := by linarith
  have h3 : z.re = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
  exact _root_.UpperHalfPlane.ext_re_im (h3.trans (re_geodesicLine_one τ).symm)
    (hz.trans (im_geodesicLine_one τ).symm)

/-- The Busemann function of a line is at most `d(z, γ t) - t` for every real parameter `t`. -/
theorem busemann_lineRay_le (g : PSL(2, ℝ)) (z : ℍ) (t : ℝ) :
    busemann (lineRay g) z ≤ dist z (geodesicLine g t) - t := by
  have h1 := _root_.UpperHalfPlane.dist_log_im_le (g⁻¹ • z) (geodesicLine 1 t)
  rw [im_geodesicLine_one, Real.log_exp, Real.dist_eq, ← dist_smul g, smul_inv_smul,
    smul_geodesicLine, mul_one] at h1
  rw [busemann_lineRay]
  linarith [neg_abs_le (Real.log (g⁻¹ • z).im - t)]

theorem busemann_lineRay_geodesicLine (g : PSL(2, ℝ)) (t : ℝ) :
    busemann (lineRay g) (geodesicLine g t) = -t := by
  rw [busemann_lineRay, smul_geodesicLine, inv_mul_cancel, im_geodesicLine_one, Real.log_exp]

/-- **Open horoballs as unions of balls**: the horoball `{B < -τ}` of a line `γ` is the union of the
open balls with the centres `γ t`, `t ≥ τ`, whose boundaries contain `γ τ`. -/
theorem iUnion_ball_geodesicLine (g : PSL(2, ℝ)) (τ : ℝ) :
    ⋃ t ≥ τ, ball (geodesicLine g t) (t - τ) = openHoroball (lineRay g) (-τ) := by
  refine Subset.antisymm (iUnion₂_subset fun t _ z hz => ?_) fun z hz => ?_
  · rw [mem_openHoroball]
    linarith [busemann_lineRay_le g z t, mem_ball.1 hz]
  · rw [openHoroball_eq_biUnion_ball (isometry_lineRay g) (-τ) τ.toNNReal] at hz
    simp only [mem_iUnion, exists_prop] at hz ⊢
    obtain ⟨t, ht, hz⟩ := hz
    exact ⟨t, Real.toNNReal_le_iff_le_coe.1 ht, hz⟩

/-- **Unions of closed balls**: in the hyperbolic plane the union of the closed balls with the
centres `γ t`, `t ≥ τ`, whose boundaries contain `γ τ` consists of the open horoball and the point
`γ τ`. So it is not the closed horoball. -/
theorem iUnion_closedBall_geodesicLine (g : PSL(2, ℝ)) (τ : ℝ) :
    ⋃ t ≥ τ, closedBall (geodesicLine g t) (t - τ) =
      insert (geodesicLine g τ) (openHoroball (lineRay g) (-τ)) := by
  refine Subset.antisymm (iUnion₂_subset fun t _ z hz => ?_) (insert_subset ?_ ?_)
  · have h1 : busemann (lineRay g) z ≤ -τ := by
      linarith [busemann_lineRay_le g z t, mem_closedBall.1 hz]
    rcases h1.lt_or_eq with h2 | h2
    · exact Or.inr h2
    left
    rw [busemann_lineRay, neg_inj] at h2
    have h3 : (g⁻¹ • z).im = Real.exp τ := by rw [← h2, Real.exp_log (g⁻¹ • z).im_pos]
    have h4 := eq_of_mem_closedBall (t := t) (g⁻¹ • z) h3 (by
      rw [← dist_smul g, smul_inv_smul, smul_geodesicLine, mul_one]
      exact hz)
    rw [inv_smul_eq_iff, smul_geodesicLine, mul_one] at h4
    exact h4
  · exact mem_iUnion₂.2 ⟨τ, le_rfl, by rw [mem_closedBall, dist_self, sub_self]⟩
  · rw [← iUnion_ball_geodesicLine]
    exact iUnion₂_mono fun t _ => ball_subset_closedBall

end TopComb.IdealBoundary
