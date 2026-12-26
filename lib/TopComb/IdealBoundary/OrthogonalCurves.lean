module

public import TopComb.IdealBoundary.HyperbolicHorocycles
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Horocycles as curves orthogonal to asymptotic lines

Let `c` be a differentiable curve in the upper half-plane.

* `hasDerivAt_busemann_comp`: the derivative of the Busemann function of `lineRay g` along `c` is
  minus the inner product of the velocity of `c` with the unit velocity of the line through the
  point that is asymptotic to `lineRay g`.
* `orthogonal_iff_forall_busemann_eq`: `c` is orthogonal to all lines asymptotic to `lineRay g` if
  and only if the Busemann function is constant along `c`.
* `orthogonal_and_meets_iff_exists_range_eq`: **`c` meets all these lines, and orthogonally, if and
  only if its image is a horocycle.**

`horocycle g r` is a parametrization of the horocycle on which the Busemann function has the value
`r`.

In the half-plane model the hyperbolic metric at `z` is the Euclidean one divided by `(Im z)²`; so
"orthogonal" has the same meaning for both.
-/

@[expose] public section

open Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.HadamardSpaces TopComb.HyperbolicPlane
  Topology TauCeti.UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup ComplexConjugate
open scoped NNReal UpperHalfPlane MatrixGroups OnePoint

namespace TopComb.IdealBoundary

/-- The velocity of a line has the hyperbolic length `1`. -/
theorem normSq_velocity (g : PSL(2, ℝ)) (t : ℝ) :
    Complex.normSq (velocity g t) = (geodesicLine g t).im ^ 2 := by
  have h1 : velocity g t = smulDeriv g (geodesicLine 1 t) * (Complex.I * Real.exp t) :=
    velocity_def g t
  have h2 : geodesicLine g t = g • geodesicLine 1 t := by rw [smul_geodesicLine, mul_one]
  rw [h1, h2]
  induction g using QuotientGroup.induction_on with | _ g =>
  have h3 : ((g : PSL(2, ℝ)) • geodesicLine 1 t) =
      (Matrix.SpecialLinearGroup.mapGL ℝ g) • geodesicLine 1 t := by
    rw [_root_.UpperHalfPlane.pslMk_smul]
    rfl
  rw [Matrix.SpecialLinearGroup.smulDeriv_coe, h3,
    _root_.UpperHalfPlane.im_smul_eq_div_normSq, im_geodesicLine_one]
  simp only [Complex.normSq_mul, Complex.normSq_inv, map_pow, Complex.normSq_I,
    Complex.normSq_ofReal, Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, abs_one]
  ring

/-- **The derivative of a Busemann function.** -/
theorem hasDerivAt_busemann_comp {c : ℝ → ℍ} {c' : ℂ} {s : ℝ}
    (hc : HasDerivAt (fun s => (c s : ℂ)) c' s) {g h : PSL(2, ℝ)} (h0 : geodesicLine h 0 = c s)
    (hgh : h • (∞ : OnePoint ℝ) = g • ∞) :
    HasDerivAt (fun s => busemann (lineRay g) (c s))
      (-((conj (velocity h 0) * c').re / (c s).im ^ 2)) s := by
  have h1 : (fun s => busemann (lineRay g) (c s)) =
      fun s => -Real.log (h⁻¹ • c s).im + busemann (lineRay g) (lineRay h 0) := by
    funext s
    rw [← busemann_lineRay, ← busemann_eq_add_of_atBoundedDist (isometry_lineRay g)
      (isometry_lineRay h) (atBoundedDist_lineRay_iff.2 hgh.symm)]
  -- the motion `h⁻¹` maps the point `c s` to `i`
  have h2 : h⁻¹ • c s = geodesicLine 1 0 := by
    rw [← h0, inv_smul_eq_iff, smul_geodesicLine, mul_one]
  have h3 : HasDerivAt (fun s => ((h⁻¹ • c s : ℍ) : ℂ)) (smulDeriv h⁻¹ (c s) * c') s := by
    have h4 := (hasStrictDerivAt_coe_smul h⁻¹ (c s)).hasDerivAt.comp s hc
    refine h4.congr_of_eventuallyEq (.of_forall fun u => ?_)
    rw [Function.comp_apply, _root_.UpperHalfPlane.ofComplex_apply]
  have h4 : HasDerivAt (fun s => (h⁻¹ • c s).im) (smulDeriv h⁻¹ (c s) * c').im s :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h3
  have h5 : (h⁻¹ • c s).im = 1 := by rw [h2, im_geodesicLine_one, Real.exp_zero]
  have h6 := ((h4.log (by rw [h5]; exact one_ne_zero)).neg).add_const
    (busemann (lineRay g) (lineRay h 0))
  rw [h1]
  refine h6.congr_deriv ?_
  -- the derivative of `h⁻¹` at `c s` is the inverse of the derivative of `h` at `i`
  have h7 : velocity h 0 = smulDeriv h (geodesicLine 1 0) * Complex.I := by
    rw [velocity_def, Real.exp_zero, Complex.ofReal_one, mul_one]
  have h8 : smulDeriv h⁻¹ (c s) = (smulDeriv h (geodesicLine 1 0))⁻¹ := by
    rw [← smulDeriv_inv, ← h2, smul_inv_smul]
  have h9 := normSq_velocity h 0
  rw [h0, h7, Complex.normSq_mul, Complex.normSq_I, mul_one] at h9
  rw [h5, h8, h7, div_one, ← h9, Complex.inv_def]
  simp only [map_mul, Complex.conj_I, Complex.mul_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im]
  ring

variable {c : ℝ → ℍ} {c' : ℝ → ℂ}

/-- **A differentiable curve is orthogonal to all lines asymptotic to `lineRay g`** if and only if
the Busemann function is constant along the curve. -/
theorem orthogonal_iff_forall_busemann_eq (hc : ∀ s, HasDerivAt (fun s => (c s : ℂ)) (c' s) s)
    (g : PSL(2, ℝ)) :
    (∀ (h : PSL(2, ℝ)) (s t : ℝ), h • (∞ : OnePoint ℝ) = g • ∞ → geodesicLine h t = c s →
        (conj (velocity h t) * c' s).re = 0) ↔
      ∀ s, busemann (lineRay g) (c s) = busemann (lineRay g) (c 0) := by
  constructor
  · intro H s
    refine is_const_of_deriv_eq_zero (f := fun s => busemann (lineRay g) (c s))
      (fun s => ?_) (fun s => ?_) s 0
    all_goals
      obtain ⟨h, h0, h1⟩ := exists_geodesicLine_zero_eq_and_smul_infty_eq (c s) (g • ∞)
      have h2 := hasDerivAt_busemann_comp (hc s) h0 h1
    · exact h2.differentiableAt
    · rw [h2.deriv, H h s 0 h1 h0, zero_div, neg_zero]
  · intro H h s t h1 h0
    have e1 : geodesicLine (h * ↑(Matrix.SpecialLinearGroup.dilation t)) 0 = c s := by
      rw [geodesicLine_mul_dilation, add_zero, h0]
    have e2 : (h * ↑(Matrix.SpecialLinearGroup.dilation t)) • (∞ : OnePoint ℝ) = g • ∞ := by
      rw [mul_smul, dilation_smul_infty, h1]
    have h2 := hasDerivAt_busemann_comp (hc s) e1 e2
    have h3 : (fun s => busemann (lineRay g) (c s)) = fun _ => busemann (lineRay g) (c 0) :=
      funext H
    rw [h3] at h2
    have h4 := h2.unique (hasDerivAt_const s _)
    rw [velocity_mul_dilation, add_zero, neg_eq_zero, div_eq_zero_iff] at h4
    exact h4.resolve_right (pow_ne_zero 2 (c s).im_ne_zero)

/-- **Horocycles are the curves that meet all lines of a class of asymptotic lines, at right
angles**: a differentiable curve `c` has this property for the lines asymptotic to `lineRay g` if
and only if the image of `c` is a horosphere of this ray. -/
theorem orthogonal_and_meets_iff_exists_range_eq
    (hc : ∀ s, HasDerivAt (fun s => (c s : ℂ)) (c' s) s) (g : PSL(2, ℝ)) :
    (∀ h : PSL(2, ℝ), h • (∞ : OnePoint ℝ) = g • ∞ →
        (∃ s t, geodesicLine h t = c s) ∧
          ∀ s t, geodesicLine h t = c s → (conj (velocity h t) * c' s).re = 0) ↔
      ∃ r, range c = horosphere (lineRay g) r := by
  have key (h : PSL(2, ℝ)) (h1 : h • (∞ : OnePoint ℝ) = g • ∞) (t : ℝ) :
      busemann (lineRay g) (geodesicLine h t) = -t + busemann (lineRay g) (lineRay h 0) := by
    rw [busemann_eq_add_of_atBoundedDist (isometry_lineRay g)
      (isometry_lineRay h) (atBoundedDist_lineRay_iff.2 h1.symm), busemann_lineRay,
      smul_geodesicLine, inv_mul_cancel, im_geodesicLine_one, Real.log_exp]
  constructor
  · intro H
    have h2 := (orthogonal_iff_forall_busemann_eq hc g).1 fun h s t h1 h0 => (H h h1).2 s t h0
    refine ⟨busemann (lineRay g) (c 0), Subset.antisymm ?_ fun p hp => ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact h2 s
    · obtain ⟨h, h0, h1⟩ := exists_geodesicLine_zero_eq_and_smul_infty_eq p (g • ∞)
      obtain ⟨s, t, hst⟩ := (H h h1).1
      have h3 := key h h1 t
      have h4 := key h h1 0
      rw [hst, h2 s] at h3
      rw [h0, mem_horosphere.1 hp] at h4
      have h5 : t = 0 := by linarith
      exact ⟨s, by rw [← hst, h5, h0]⟩
  · rintro ⟨r, hr⟩ h h1
    have h2 (s : ℝ) : busemann (lineRay g) (c s) = r := mem_horosphere.1 (hr ▸ mem_range_self s)
    refine ⟨?_, fun s t h0 => (orthogonal_iff_forall_busemann_eq hc g).2
      (fun s => (h2 s).trans (h2 0).symm) h s t h1 h0⟩
    have h3 : geodesicLine h (busemann (lineRay g) (lineRay h 0) - r) ∈ range c := by
      rw [hr, mem_horosphere, key h h1]
      ring
    obtain ⟨s, hs⟩ := h3
    exact ⟨s, _, hs.symm⟩

/-! ### Parametrized horocycles -/

/-- The horocycle `{busemann (lineRay g) = r}` as a curve: the image under `g` of the horizontal
line `s ↦ s + i exp (-r)`. -/
noncomputable def horocycle (g : PSL(2, ℝ)) (r s : ℝ) : ℍ :=
  g • _root_.UpperHalfPlane.mk ⟨s, Real.exp (-r)⟩ (Real.exp_pos (-r))

theorem range_horocycle (g : PSL(2, ℝ)) (r : ℝ) :
    range (horocycle g r) = horosphere (lineRay g) r := by
  ext z
  rw [mem_horosphere, busemann_lineRay, neg_eq_iff_eq_neg]
  constructor
  · rintro ⟨s, rfl⟩
    rw [horocycle, inv_smul_smul, _root_.UpperHalfPlane.mk_im, Real.log_exp]
  · intro h
    refine ⟨(g⁻¹ • z).re, ?_⟩
    rw [horocycle, smul_eq_iff_eq_inv_smul]
    refine _root_.UpperHalfPlane.ext_re_im rfl ?_
    rw [_root_.UpperHalfPlane.mk_im, ← h, Real.exp_log (g⁻¹ • z).im_pos]

theorem hasDerivAt_horocycle (g : PSL(2, ℝ)) (r s : ℝ) :
    HasDerivAt (fun s => (horocycle g r s : ℂ))
      (smulDeriv g (_root_.UpperHalfPlane.mk ⟨s, Real.exp (-r)⟩ (Real.exp_pos (-r)))) s := by
  have h1 : HasDerivAt (fun s : ℝ => (⟨s, Real.exp (-r)⟩ : ℂ)) 1 s := by
    have h2 : (fun s : ℝ => (⟨s, Real.exp (-r)⟩ : ℂ)) =
        fun s : ℝ => (s : ℂ) + (Real.exp (-r) : ℂ) * Complex.I :=
      funext fun s => Complex.mk_eq_add_mul_I _ _
    rw [h2]
    exact (Complex.ofRealCLM.hasDerivAt (x := s)).add_const _
  have h3 := (hasStrictDerivAt_coe_smul g
    (_root_.UpperHalfPlane.mk ⟨s, Real.exp (-r)⟩ (Real.exp_pos (-r)))).hasDerivAt.comp s h1
  rw [mul_one] at h3
  refine h3.congr_of_eventuallyEq (.of_forall fun u => ?_)
  change _ = ((g • _root_.UpperHalfPlane.ofComplex
    ((_root_.UpperHalfPlane.mk ⟨u, Real.exp (-r)⟩ (Real.exp_pos (-r)) : ℍ) : ℂ) : ℍ) : ℂ)
  rw [_root_.UpperHalfPlane.ofComplex_apply]
  rfl

end TopComb.IdealBoundary
