module

public import TopComb.HyperbolicPlane.GeodesicCurvature
public import TopComb.HyperbolicPlane.Motions
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
public import Mathlib.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer

/-!
# Curves of constant geodesic curvature in the hyperbolic plane

A curve with unit speed and constant geodesic curvature `k` is determined by `k` up to an
orientation-preserving isometry. For `|k| > 1` it runs around a circle of radius `r` with
`coth r = |k|`, for `|k| = 1` it is a horocycle, and for `|k| < 1` it stays at the distance
`artanh |k|` from a line. In particular the curve closes up if and only if `|k| > 1`.

## Main definitions

* `IsConstantCurvatureCurve k γ`: the curve `γ` is of class `C²`, has unit speed, and its geodesic
  curvature with respect to the normal on its left is the constant `k`.

## Main results

* `IsConstantCurvatureCurve.exists_smul_eq`: two curves of the same constant curvature are
  congruent.
* `isConstantCurvatureCurve_horizontal`, `isConstantCurvatureCurve_ray`,
  `isConstantCurvatureCurve_circle`: the model curves of curvature `1`, `cos α` and `coth r`.
* `isConstantCurvatureCurve_zero_iff`: the curves of curvature `0` are the lines.
* `IsConstantCurvatureCurve.exists_range_eq_sphere`,
  `IsConstantCurvatureCurve.exists_eq_smul_horizontal`,
  `IsConstantCurvatureCurve.exists_dist_geodesicLine_eq`: the cases `|k| > 1`, `k = 1`, `|k| < 1`.
* `IsConstantCurvatureCurve.exists_periodic_iff`: which of these curves close up.
* `tendsto_inv_tanh_atTop`: the curvature of circles tends to `1` as the radius grows.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 5.3.5.
-/

@[expose] public section

open Bundle Manifold CovariantDerivative Set
open scoped ContDiff Manifold UpperHalfPlane ComplexConjugate MatrixGroups

noncomputable section

namespace TopComb.HyperbolicPlane

open TauCeti TauCeti.Manifold TauCeti.UpperHalfPlane

/-- The curve `γ` is of class `C²`, has unit speed, and its geodesic curvature with respect to the
normal on its left is the constant `k`. -/
structure IsConstantCurvatureCurve (k : ℝ) (γ : ℝ → ℍ) : Prop where
  /-- The curve is of class `C²`. -/
  contDiff : ContDiff ℝ 2 fun t ↦ (γ t : ℂ)
  /-- The curve has unit speed. -/
  norm_curveVelocity : ∀ t, ‖curveVelocity 𝓘(ℝ, ℂ) γ t‖ = 1
  /-- The geodesic curvature is `k`. -/
  geodesicCurvature_eq : ∀ t, geodesicCurvature γ (leftNormal γ) t = k

variable {k : ℝ} {γ δ : ℝ → ℍ} {T S : ℝ → ℂ}

/-- The curve `γ` and its Euclidean unit tangent vector `T` satisfy the equations of a curve with
unit speed and curvature `k`. -/
private structure IsSol (k : ℝ) (γ : ℝ → ℍ) (T : ℝ → ℂ) : Prop where
  curve (t : ℝ) : HasDerivAt (fun s ↦ (γ s : ℂ)) ((γ t).im * T t) t
  tangent (t : ℝ) : HasDerivAt T (Complex.I * (k - (T t).re : ℝ) * T t) t
  norm (t : ℝ) : ‖T t‖ = 1

private theorem IsSol.isConstantCurvatureCurve (h : IsSol k γ T) :
    IsConstantCurvatureCurve k γ := by
  have him (t : ℝ) : HasDerivAt (fun s ↦ ((γ s).im : ℂ)) (((γ t).im * T t).im : ℝ) t :=
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (h.curve t))).ofReal_comp
  have hd1 : deriv (fun s ↦ (γ s : ℂ)) = fun t ↦ (γ t).im * T t := funext fun t ↦ (h.curve t).deriv
  have hd2 (t : ℝ) := (him t).mul (h.tangent t)
  have hd2' : deriv (deriv fun s ↦ (γ s : ℂ)) = fun t ↦
      (((γ t).im * T t).im : ℝ) * T t + (γ t).im * (Complex.I * (k - (T t).re : ℝ) * T t) := by
    rw [hd1]; exact funext fun t ↦ (hd2 t).deriv
  have hT : Continuous T := continuous_iff_continuousAt.2 fun t ↦ (h.tangent t).continuousAt
  have hγ : Continuous fun t ↦ (γ t).im :=
    Complex.continuous_im.comp (continuous_iff_continuousAt.2 fun t ↦ (h.curve t).continuousAt)
  have hc : ContDiff ℝ 2 fun t ↦ (γ t : ℂ) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (h.curve t).differentiableAt, by simp, contDiff_one_iff_deriv.2 ⟨?_, ?_⟩⟩
    · rw [hd1]; exact fun t ↦ (hd2 t).differentiableAt
    · rw [hd2']; fun_prop
  have hn (t : ℝ) : ‖deriv (fun s ↦ (γ s : ℂ)) t‖ = (γ t).im := by
    rw [hd1, norm_mul, h.norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (γ t).im_pos]
  refine ⟨hc, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [norm_curveVelocity_eq ((contMDiff_upperHalfPlane_iff.2 hc).mdifferentiable two_ne_zero t),
      hn, div_self (γ t).im_ne_zero]
  · rw [geodesicCurvature_leftNormal hc, hn, hd2', hd1]
    have hT1 : (T t).re * (T t).re + (T t).im * (T t).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h.norm, one_pow]
    have hy := (γ t).im_ne_zero
    rw [div_eq_iff (pow_ne_zero 3 hy)]
    simp
    linear_combination (γ t).im ^ 3 * (k - (T t).re) * hT1

private theorem IsConstantCurvatureCurve.exists_isSol (h : IsConstantCurvatureCurve k γ) :
    ∃ T, IsSol k γ T := by
  have hc := h.contDiff
  have hd := hc.differentiable two_ne_zero
  have hd' : Differentiable ℝ (deriv fun s ↦ (γ s : ℂ)) := hc.differentiable_deriv_two
  have hy (t : ℝ) := (γ t).im_ne_zero
  have hyc (t : ℝ) : ((γ t).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy t)
  have hn (t : ℝ) : ‖deriv (fun s ↦ (γ s : ℂ)) t‖ = (γ t).im := by
    have h1 := h.norm_curveVelocity t
    rwa [norm_curveVelocity_eq ((contMDiff_upperHalfPlane_iff.2 hc).mdifferentiable two_ne_zero t),
      div_eq_one_iff_eq (hy t)] at h1
  have him (t : ℝ) : HasDerivAt (fun s ↦ ((γ s).im : ℂ)) ((deriv (fun s ↦ (γ s : ℂ)) t).im : ℝ) t :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t).hasDerivAt).ofReal_comp
  have htan (t : ℝ) : (deriv (fun s ↦ (γ s : ℂ)) t).re * (deriv (deriv fun s ↦ (γ s : ℂ)) t).re +
      (deriv (fun s ↦ (γ s : ℂ)) t).im * (deriv (deriv fun s ↦ (γ s : ℂ)) t).im =
      (γ t).im * (deriv (fun s ↦ (γ s : ℂ)) t).im := by
    have h1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd' t).hasDerivAt).pow 2
    have h2 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd' t).hasDerivAt).pow 2
    have h3 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t).hasDerivAt).pow 2
    have h4 : (Complex.reCLM ∘ deriv fun s ↦ (γ s : ℂ)) ^ 2 +
        (Complex.imCLM ∘ deriv fun s ↦ (γ s : ℂ)) ^ 2 =
          (Complex.imCLM ∘ fun s ↦ (γ s : ℂ)) ^ 2 := by
      funext s
      have := hn s
      simp only [Pi.add_apply, Pi.pow_apply, Function.comp_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, UpperHalfPlane.coe_im]
      rw [← this, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h5 := h1.add h2
    rw [h4] at h5
    have h6 := h5.unique h3
    simp at h6
    linarith
  refine ⟨fun t ↦ deriv (fun s ↦ (γ s : ℂ)) t / (γ t).im, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [mul_div_cancel₀ _ (hyc t)]; exact (hd t).hasDerivAt
  · convert ((hd' t).hasDerivAt.div (him t) (hyc t)) using 1
    have hk := h.geodesicCurvature_eq t
    rw [geodesicCurvature_leftNormal hc, hn, div_eq_iff (pow_ne_zero 3 (hy t))] at hk
    have hs : (deriv (fun s ↦ (γ s : ℂ)) t).re * (deriv (fun s ↦ (γ s : ℂ)) t).re +
        (deriv (fun s ↦ (γ s : ℂ)) t).im * (deriv (fun s ↦ (γ s : ℂ)) t).im = (γ t).im ^ 2 := by
      rw [← hn t, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have ht := htan t
    generalize deriv (deriv fun s ↦ (γ s : ℂ)) t = a at *
    generalize deriv (fun s ↦ (γ s : ℂ)) t = v at *
    have hy' := hy t
    have hyc' := hyc t
    generalize (γ t).im = y at *
    rw [eq_div_iff (pow_ne_zero 2 hyc')]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hk
    have hk' : v.re * a.im - v.im * a.re = k * y ^ 2 - v.re * y := by
      apply mul_left_cancel₀ hy'
      linear_combination hk
    have hr : (v / (y : ℂ)).re = v.re / y := by simp
    have hr1 : v / (y : ℂ) * y ^ 2 = v * y := by field_simp
    rw [mul_assoc, hr1, hr]
    apply Complex.ext
    · simp
      field_simp
      apply mul_left_cancel₀ hy'
      linear_combination a.re * hs - v.re * ht + v.im * hk'
    · simp
      field_simp
      apply mul_left_cancel₀ hy'
      linear_combination a.im * hs - v.im * ht - v.re * hk'
  · rw [norm_div, hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (γ t).im_pos,
      div_self (hy t)]

/-! ### Uniqueness -/

private theorem abs_re_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : |z.re| ≤ 1 :=
  (Complex.abs_re_le_norm z).trans hz

private theorem IsSol.eq (h1 : IsSol k γ T) (h2 : IsSol k δ S) (h0 : γ 0 = δ 0)
    (h0' : T 0 = S 0) : γ = δ := by
  have hTS : T = S := by
    refine ODE_solution_unique_univ (K := ⟨|k| + 2, by positivity⟩)
      (v := fun _ z ↦ Complex.I * (k - z.re : ℝ) * z) (s := fun _ ↦ Metric.closedBall 0 1)
      (t₀ := 0) (fun _ ↦ LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ ?_)
      (fun t ↦ ⟨h1.tangent t, by simp [h1.norm t]⟩) (fun t ↦ ⟨h2.tangent t, by simp [h2.norm t]⟩)
      h0'
    rw [mem_closedBall_zero_iff] at hz hw
    rw [dist_eq_norm, dist_eq_norm]
    have e : Complex.I * (k - z.re : ℝ) * z - Complex.I * (k - w.re : ℝ) * w =
        Complex.I * ((k - z.re : ℝ) * (z - w) - ((z - w).re : ℝ) * w) := by
      push_cast [Complex.sub_re]; ring
    rw [e, norm_mul, Complex.norm_I, one_mul]
    have e1 : ‖((k - z.re : ℝ) : ℂ) * (z - w)‖ ≤ (|k| + 1) * ‖z - w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact (abs_sub _ _).trans (by gcongr; exact abs_re_le_one hz)
    have e2 : ‖(((z - w).re : ℝ) : ℂ) * w‖ ≤ ‖z - w‖ * 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact Complex.abs_re_le_norm _
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ (|k| + 1) * ‖z - w‖ + ‖z - w‖ * 1 := add_le_add e1 e2
      _ = (|k| + 2) * ‖z - w‖ := by ring
  subst hTS
  have h : (fun t ↦ (γ t : ℂ)) = fun t ↦ (δ t : ℂ) := by
    refine ODE_solution_unique_univ (K := 1) (v := fun t z ↦ (z.im : ℂ) * T t)
      (s := fun _ ↦ univ) (t₀ := 0) (fun t ↦ LipschitzOnWith.of_dist_le_mul fun z _ w _ ↦ ?_)
      (fun t ↦ ⟨h1.curve t, mem_univ _⟩) (fun t ↦ ⟨h2.curve t, mem_univ _⟩) (by rw [h0])
    rw [dist_eq_norm, dist_eq_norm, ← sub_mul, norm_mul, h1.norm, mul_one, ← Complex.ofReal_sub,
      ← Complex.sub_im, Complex.norm_real, Real.norm_eq_abs, NNReal.coe_one, one_mul]
    exact Complex.abs_im_le_norm _
  exact funext fun t ↦ UpperHalfPlane.coe_injective (congrFun h t)

/-! ### The action of the isometries -/

/-- The factor by which an element of `SL(2, ℝ)` rotates Euclidean unit vectors at `z`. -/
private def turn (g : SL(2, ℝ)) (z : ℍ) : ℂ :=
  conj ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

private theorem den_ne_zero (g : SL(2, ℝ)) (z : ℍ) : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp [z.im_ne_zero] at h1 h2
  have := g.det_coe
  rw [Matrix.det_fin_two, h1] at this
  simp [h1] at h2
  simp [h2] at this

private theorem coe_sl_smul (g : SL(2, ℝ)) (z : ℍ) : ((g • z : ℍ) : ℂ) =
    ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp

private theorem det_coe' (g : SL(2, ℝ)) :
    (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
  have := g.det_coe
  rw [Matrix.det_fin_two] at this
  exact_mod_cast this

private theorem norm_turn (g : SL(2, ℝ)) (z : ℍ) : ‖turn g z‖ = 1 := by
  rw [turn, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (den_ne_zero g z))]

private theorem turn_mul (g h : SL(2, ℝ)) (z : ℍ) :
    turn (g * h) z = turn g (h • z) * turn h z := by
  have hz := den_ne_zero h z
  have e : (((g * h) 1 0 : ℝ) : ℂ) * z + ((g * h) 1 1 : ℝ) =
      ((g 1 0 : ℂ) * (h • z : ℍ) + (g 1 1 : ℂ)) * ((h 1 0 : ℂ) * z + (h 1 1 : ℂ)) := by
    rw [coe_sl_smul]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    ring
  rw [turn, e, map_mul, mul_div_mul_comm, turn, turn]

private theorem im_smul_mul_turn (g : SL(2, ℝ)) (z : ℍ) :
    ((g • z : ℍ).im : ℂ) * turn g z = z.im / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2 := by
  have hz := den_ne_zero g z
  have hz' : conj ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ≠ 0 := (map_ne_zero _).2 hz
  have h1 : ((g • z : ℍ).im : ℂ) = z.im / (((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) *
      conj ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))) := by
    have h2 (w : ℂ) : (w.im : ℂ) = (w - conj w) / (2 * Complex.I) := by
      rw [Complex.sub_conj]; field_simp; push_cast; ring
    rw [← UpperHalfPlane.coe_im, ← UpperHalfPlane.coe_im, h2, h2 (z : ℂ), coe_sl_smul, map_div₀,
      div_sub_div _ _ hz hz', div_right_comm]
    congr 2
    simp only [map_add, map_mul, Complex.conj_ofReal]
    linear_combination ((z : ℂ) - conj (z : ℂ)) * det_coe' g
  rw [h1, turn]
  field_simp

private theorem IsSol.smul (h : IsSol k γ T) (g : SL(2, ℝ)) :
    IsSol k (fun t ↦ g • γ t) (fun t ↦ turn g (γ t) * T t) := by
  have hw (t : ℝ) : HasDerivAt (fun s ↦ (g 1 0 : ℂ) * (γ s : ℂ) + (g 1 1 : ℂ))
      ((g 1 0 : ℂ) * ((γ t).im * T t)) t := ((h.curve t).const_mul _).add_const _
  have hn (t : ℝ) : HasDerivAt (fun s ↦ (g 0 0 : ℂ) * (γ s : ℂ) + (g 0 1 : ℂ))
      ((g 0 0 : ℂ) * ((γ t).im * T t)) t := ((h.curve t).const_mul _).add_const _
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ by rw [norm_mul, norm_turn, h.norm, one_mul]⟩
  · have h1 := (hn t).div (hw t) (den_ne_zero g (γ t))
    rw [← mul_assoc, im_smul_mul_turn]
    convert h1 using 1
    · funext s; exact coe_sl_smul g (γ s)
    · have := den_ne_zero g (γ t)
      field_simp
      linear_combination -((γ t).im : ℂ) * T t * det_coe' g
  · have hc := den_ne_zero g (γ t)
    have hw' : HasDerivAt (fun s ↦ conj ((g 1 0 : ℂ) * (γ s : ℂ) + (g 1 1 : ℂ)))
      (conj ((g 1 0 : ℂ) * ((γ t).im * T t))) t :=
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hw t))
    have h1 := (hw'.div (hw t) hc).mul (h.tangent t)
    refine h1.congr_deriv (Eq.symm ?_)
    have hre (w : ℂ) : (w.re : ℂ) = (w + conj w) / 2 := by
      rw [Complex.add_conj]; push_cast; ring
    have hW : ((g 1 0 : ℂ) * (γ t : ℂ) + (g 1 1 : ℂ)) -
        conj ((g 1 0 : ℂ) * (γ t : ℂ) + (g 1 1 : ℂ)) =
        2 * Complex.I * ((g 1 0 : ℂ) * (γ t).im) := by
      rw [Complex.sub_conj]; simp; ring
    have hc' : conj ((g 1 0 : ℂ) * (γ t : ℂ) + (g 1 1 : ℂ)) ≠ 0 := (map_ne_zero _).2 hc
    change _ = _ + conj ((g 1 0 : ℂ) * (γ t : ℂ) + (g 1 1 : ℂ)) /
      ((g 1 0 : ℂ) * (γ t : ℂ) + (g 1 1 : ℂ)) * (Complex.I * (k - (T t).re : ℝ) * T t)
    rw [Complex.ofReal_sub, Complex.ofReal_sub, hre, hre (T t), map_mul conj (turn _ _), turn,
      map_div₀, Complex.conj_conj, map_mul conj (g 1 0 : ℂ), map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal]
    generalize conj ((g 1 0 : ℂ) * (γ t : ℂ) + (g 1 1 : ℂ)) = U at *
    generalize (g 1 0 : ℂ) * (γ t : ℂ) + (g 1 1 : ℂ) = W at *
    generalize conj (T t) = T' at *
    generalize T t = u at *
    generalize (g 1 0 : ℂ) = c at *
    generalize ((γ t).im : ℂ) = y at *
    field_simp
    linear_combination u * (u * U - T' * W) * Complex.I * hW +
      2 * c * y * u * (u * U - T' * W) * Complex.I_sq

private theorem exists_smul_I_turn (z : ℍ) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ g : SL(2, ℝ), g • UpperHalfPlane.I = z ∧ turn g UpperHalfPlane.I = u := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I z
  have h0 : turn g UpperHalfPlane.I ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_turn]; exact one_ne_zero)
  have h1 : ‖u / turn g UpperHalfPlane.I‖ = 1 := by rw [norm_div, hu, norm_turn, div_one]
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 h1
  refine ⟨g * Matrix.SpecialLinearGroup.rotation (θ / 2), ?_, ?_⟩
  · rw [mul_smul, rotation_smul_I, hg]
  · rw [turn_mul, rotation_smul_I]
    have e : turn (Matrix.SpecialLinearGroup.rotation (θ / 2)) UpperHalfPlane.I =
        Complex.exp (θ * Complex.I) := by
      have hw : (((Matrix.SpecialLinearGroup.rotation (θ / 2)) 1 0 : ℝ) : ℂ) *
          ((UpperHalfPlane.I : ℍ) : ℂ) +
          (((Matrix.SpecialLinearGroup.rotation (θ / 2)) 1 1 : ℝ) : ℂ) =
          Complex.exp (-(θ / 2 : ℝ) * Complex.I) := by
        rw [Complex.exp_mul_I]
        simp
        ring
      rw [turn, hw, ← Complex.exp_conj, ← Complex.exp_sub]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [e, hθ, mul_div_cancel₀ _ h0]

private theorem exists_smul_turn (z w : ℍ) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ g : SL(2, ℝ), g • z = w ∧ turn g z * u = v := by
  obtain ⟨g, hg, hgu⟩ := exists_smul_I_turn z hu
  obtain ⟨h, hh, hhv⟩ := exists_smul_I_turn w hv
  have hz : g⁻¹ • z = UpperHalfPlane.I := by rw [← hg, inv_smul_smul]
  refine ⟨h * g⁻¹, by rw [mul_smul, hz, hh], ?_⟩
  rw [← hgu, ← hg, ← turn_mul, inv_mul_cancel_right, hhv]

namespace IsConstantCurvatureCurve

/-- An orientation-preserving isometry maps a curve of constant curvature to a curve of the same
constant curvature. -/
theorem smul (h : IsConstantCurvatureCurve k γ) (g : PSL(2, ℝ)) :
    IsConstantCurvatureCurve k fun t ↦ g • γ t := by
  induction g using QuotientGroup.induction_on with | _ g =>
  obtain ⟨T, hT⟩ := h.exists_isSol
  simpa only [UpperHalfPlane.pslMk_smul] using (hT.smul g).isConstantCurvatureCurve

/-- **Curves of the same constant curvature are congruent.** For two curves with unit speed and the
same constant geodesic curvature there is an orientation-preserving isometry of the hyperbolic plane
that maps the first to the second, as parametrized curves. -/
theorem exists_smul_eq (h : IsConstantCurvatureCurve k γ) (h' : IsConstantCurvatureCurve k δ) :
    ∃ g : PSL(2, ℝ), ∀ t, g • γ t = δ t := by
  obtain ⟨T, hT⟩ := h.exists_isSol
  obtain ⟨S, hS⟩ := h'.exists_isSol
  obtain ⟨g, hg, hgT⟩ := exists_smul_turn (γ 0) (δ 0) (hT.norm 0) (hS.norm 0)
  refine ⟨(g : PSL(2, ℝ)), fun t ↦ ?_⟩
  rw [UpperHalfPlane.pslMk_smul]
  exact congrFun ((hT.smul g).eq hS hg hgT) t

/-- Reversing the direction changes the sign of the curvature. -/
theorem comp_neg (h : IsConstantCurvatureCurve k γ) :
    IsConstantCurvatureCurve (-k) fun t ↦ γ (-t) := by
  obtain ⟨T, hT⟩ := h.exists_isSol
  refine IsSol.isConstantCurvatureCurve (T := fun t ↦ -T (-t)) ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have := (hT.curve (-t)).scomp t (hasDerivAt_neg t)
    refine this.congr_deriv ?_
    simp
  · have := ((hT.tangent (-t)).scomp t (hasDerivAt_neg t)).neg
    refine this.congr_deriv ?_
    simp
    ring
  · rw [norm_neg, hT.norm]

end IsConstantCurvatureCurve

/-! ### The model curves -/

/-- The horizontal line `t ↦ t + i`, traversed to the right, has constant curvature `1`. -/
theorem isConstantCurvatureCurve_horizontal :
    IsConstantCurvatureCurve 1 fun t ↦ ⟨t + Complex.I, by simp⟩ := by
  refine IsSol.isConstantCurvatureCurve (T := fun _ ↦ 1) ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ by simp⟩
  · have := (Complex.ofRealCLM.hasDerivAt (x := t)).add_const Complex.I
    refine this.congr_deriv ?_
    simp
  · refine (hasDerivAt_const t (1 : ℂ)).congr_deriv ?_
    simp

/-- The ray `t ↦ e ^ (t sin α) e ^ (iα)` from the point `0` of the boundary has constant curvature
`cos α`. -/
theorem isConstantCurvatureCurve_ray {α : ℝ} (hα : α ∈ Ioo 0 Real.pi) :
    IsConstantCurvatureCurve (Real.cos α) fun t ↦
      ⟨(Real.exp (t * Real.sin α) : ℝ) * Complex.exp (α * Complex.I), by
        rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo hα)⟩ := by
  refine IsSol.isConstantCurvatureCurve (T := fun _ ↦ Complex.exp (α * Complex.I))
    ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ Complex.norm_exp_ofReal_mul_I α⟩
  · have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (s * Real.sin α))
        (Real.exp (t * Real.sin α) * (1 * Real.sin α)) t :=
      ((hasDerivAt_id t).mul_const _).exp
    refine (h1.ofReal_comp.mul_const _).congr_deriv ?_
    congr 1
    rw [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_mk, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, one_mul]
  · refine (hasDerivAt_const t _).congr_deriv ?_
    rw [Complex.exp_ofReal_mul_I_re, sub_self]; simp

/-- The circle of radius `r` about `i`, traversed counterclockwise with unit speed, has constant
curvature `coth r`. -/
theorem isConstantCurvatureCurve_circle {r : ℝ} (hr : 0 < r) :
    IsConstantCurvatureCurve (Real.tanh r)⁻¹ fun t ↦
      Matrix.SpecialLinearGroup.rotation (t / (2 * Real.sinh r)) • geodesicLine 1 r := by
  have hs : 0 < Real.sinh r := Real.sinh_pos_iff.2 hr
  have hsc : (Real.sinh r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  set ρ : ℝ := Real.exp r with hρ
  have hρ0 : ρ ≠ 0 := (Real.exp_pos r).ne'
  have hsinh : 2 * Real.sinh r * ρ = ρ ^ 2 - 1 := by
    rw [Real.sinh_eq, Real.exp_neg, ← hρ]; field_simp
  have hq : ((geodesicLine 1 r : ℍ) : ℂ) = ρ * Complex.I := coe_geodesicLine_one r
  have hqi : (geodesicLine 1 r).im = ρ := by rw [← UpperHalfPlane.coe_im, hq]; simp
  let φ : ℝ → ℝ := fun t ↦ t / (2 * Real.sinh r)
  have hφ (t : ℝ) : HasDerivAt φ (1 / (2 * Real.sinh r)) t := (hasDerivAt_id t).div_const _
  let N : ℝ → ℂ := fun t ↦ Real.cos (φ t) * (ρ * Complex.I) + Real.sin (φ t)
  let W : ℝ → ℂ := fun t ↦ -Real.sin (φ t) * (ρ * Complex.I) + Real.cos (φ t)
  have hc (t : ℝ) := ((hφ t).cos).ofReal_comp
  have hsd (t : ℝ) := ((hφ t).sin).ofReal_comp
  have hN (t : ℝ) : HasDerivAt N (W t / (2 * Real.sinh r)) t := by
    refine (((hc t).mul_const (ρ * Complex.I)).add (hsd t)).congr_deriv ?_
    simp only [W]; push_cast; ring
  have hW (t : ℝ) : HasDerivAt W (-N t / (2 * Real.sinh r)) t := by
    refine (((hsd t).neg.mul_const (ρ * Complex.I)).add (hc t)).congr_deriv ?_
    simp only [N]; push_cast; ring
  have hW' (t : ℝ) : HasDerivAt (fun s ↦ conj (W s)) (conj (-N t / (2 * Real.sinh r))) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hW t)
  have hden (t : ℝ) : (((Matrix.SpecialLinearGroup.rotation (φ t)) 1 0 : ℝ) : ℂ) *
      ((geodesicLine 1 r : ℍ) : ℂ) + (((Matrix.SpecialLinearGroup.rotation (φ t)) 1 1 : ℝ) : ℂ) =
      W t := by rw [hq]; simp [W]
  have hW0 (t : ℝ) : W t ≠ 0 := by rw [← hden]; exact den_ne_zero _ _
  have hsm (t : ℝ) : ((Matrix.SpecialLinearGroup.rotation (φ t) • geodesicLine 1 r : ℍ) : ℂ) =
      N t / W t := by rw [coe_sl_smul, hden, hq]; simp [N]
  have hturn (t : ℝ) : turn (Matrix.SpecialLinearGroup.rotation (φ t)) (geodesicLine 1 r) =
      conj (W t) / W t := by rw [turn, hden]
  have hcs (t : ℝ) : (Real.cos (φ t) : ℂ) ^ 2 + (Real.sin (φ t) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (φ t)
  have hsinh' : 2 * (Real.sinh r : ℂ) * ρ = ρ ^ 2 - 1 := by exact_mod_cast hsinh
  have hcosh' : (Real.cosh r : ℂ) = ρ - Real.sinh r := by
    rw [hρ, ← Real.cosh_add_sinh]; push_cast; ring
  have hconj (t : ℝ) : conj (W t) = Real.sin (φ t) * (ρ * Complex.I) + Real.cos (φ t) := by
    simp only [W, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
  have hconjN (t : ℝ) : conj (N t) = -Real.cos (φ t) * (ρ * Complex.I) + Real.sin (φ t) := by
    simp only [N, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  refine IsSol.isConstantCurvatureCurve
    (T := fun t ↦ -turn (Matrix.SpecialLinearGroup.rotation (φ t)) (geodesicLine 1 r))
    ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ by rw [norm_neg, norm_turn]⟩
  · have h1 := (hN t).div (hW t) (hW0 t)
    have h2 : (fun s ↦ ((Matrix.SpecialLinearGroup.rotation (φ s) • geodesicLine 1 r : ℍ) : ℂ)) =
      N / W := funext hsm
    change HasDerivAt (fun s ↦
      ((Matrix.SpecialLinearGroup.rotation (φ s) • geodesicLine 1 r : ℍ) : ℂ))
      (((Matrix.SpecialLinearGroup.rotation (φ t) • geodesicLine 1 r : ℍ).im : ℂ) *
        -turn (Matrix.SpecialLinearGroup.rotation (φ t)) (geodesicLine 1 r)) t
    rw [h2]
    refine h1.congr_deriv ?_
    rw [mul_neg, im_smul_mul_turn, hden, hqi]
    have := hW0 t
    have e : N t ^ 2 + W t ^ 2 = 1 - (ρ : ℂ) ^ 2 := by
      simp only [N, W]
      linear_combination (1 - (ρ : ℂ) ^ 2) * hcs t + (ρ : ℂ) ^ 2 * hcs t * (Complex.I ^ 2 + 1) +
        (ρ : ℂ) ^ 2 * Complex.I_sq
    field_simp
    linear_combination e + hsinh'
  · have h1 := ((hW' t).div (hW t) (hW0 t)).neg
    have h2 : (fun s ↦ -turn (Matrix.SpecialLinearGroup.rotation (φ s)) (geodesicLine 1 r)) =
      -((fun s ↦ conj (W s)) / W) := funext fun s ↦ congrArg Neg.neg (hturn s)
    rw [h2]
    refine h1.congr_deriv ?_
    have hre (w : ℂ) : (w.re : ℂ) = (w + conj w) / 2 := by
      rw [Complex.add_conj]; push_cast; ring
    have h3 := hW0 t
    have h4 : conj (W t) ≠ 0 := (map_ne_zero _).2 h3
    have h5 : conj (N t) * W t - conj (W t) * N t = -Complex.I *
        (2 * (Real.cosh r : ℂ) * (conj (W t) * W t) +
          (Real.sinh r : ℂ) * (conj (W t) ^ 2 + W t ^ 2)) := by
      rw [hconjN, hconj, hcosh']
      simp only [N, W]
      linear_combination -2 * Complex.I * (Real.sin (φ t) : ℂ) ^ 2 * ρ * Complex.I_sq +
        2 * Complex.I * (Real.sin (φ t) : ℂ) ^ 2 * ρ * Complex.I ^ 2 * hsinh'
    have h6 : conj (-N t / (2 * (Real.sinh r : ℂ))) = -conj (N t) / (2 * (Real.sinh r : ℂ)) := by
      rw [map_div₀, map_neg, map_mul, Complex.conj_ofReal, map_ofNat]
    have h7 : ((Real.tanh r)⁻¹ : ℂ) = Real.cosh r / Real.sinh r := by
      rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div, inv_div]
    rw [Complex.ofReal_sub, Complex.ofReal_inv, h7, hre, map_neg, hturn, map_div₀ conj (conj (W t)),
      Complex.conj_conj, h6]
    generalize conj (N t) = N' at *
    generalize conj (W t) = U at *
    generalize N t = n at *
    generalize W t = w at *
    field_simp
    linear_combination h5

/-! ### Classification -/

private theorem rotation_add_pi_smul (θ : ℝ) (z : ℍ) :
    Matrix.SpecialLinearGroup.rotation (θ + Real.pi) • z =
      Matrix.SpecialLinearGroup.rotation θ • z := by
  apply UpperHalfPlane.coe_injective
  rw [coe_sl_smul, coe_sl_smul]
  simp only [Matrix.SpecialLinearGroup.coe_rotation, Real.cos_add_pi, Real.sin_add_pi]
  rw [← neg_div_neg_eq]
  simp
  ring_nf

private theorem range_rotation_smul {r : ℝ} (hr : 0 < r) {a : ℝ} (ha : a ≠ 0) :
    range (fun t : ℝ ↦ Matrix.SpecialLinearGroup.rotation (t / a) • geodesicLine 1 r) =
      Metric.sphere UpperHalfPlane.I r := by
  have h0 : geodesicLine 1 0 = UpperHalfPlane.I := by
    apply UpperHalfPlane.coe_injective; rw [coe_geodesicLine_one]; simp
  have hd : dist (geodesicLine 1 r) UpperHalfPlane.I = r := by
    rw [← h0, (isometry_geodesicLine 1).dist_eq, Real.dist_eq, sub_zero, abs_of_pos hr]
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    rw [Metric.mem_sphere]
    nth_rw 1 [← rotation_smul_I (t / a)]
    rw [dist_smul, hd]
  · classical
    intro z hz
    rw [Metric.mem_sphere] at hz
    let f : ℍ → ℍ := fun w ↦ if w = UpperHalfPlane.I then UpperHalfPlane.I else z
    have hne : geodesicLine 1 r ≠ UpperHalfPlane.I := dist_pos.1 (by rw [hd]; exact hr)
    obtain ⟨g, hg⟩ := exists_smul_or_smul_J_of_dist_eq
      (A := {UpperHalfPlane.I, geodesicLine 1 r}) (f := f) (by
        rintro x (rfl | rfl) y (rfl | rfl) <;> simp [f, hne, hd, hz, dist_comm UpperHalfPlane.I])
    have hJ (s : ℝ) : UpperHalfPlane.J • geodesicLine 1 s = geodesicLine 1 s := by
      have hs : (geodesicLine 1 s).re = 0 := by
        rw [← UpperHalfPlane.coe_re, coe_geodesicLine_one]; simp
      apply UpperHalfPlane.ext_re_im
      · rw [re_J_smul, hs, neg_zero]
      · rw [im_J_smul]
    have hg' : g • UpperHalfPlane.I = UpperHalfPlane.I ∧ g • geodesicLine 1 r = z := by
      rcases hg with hg | hg
      · have h1 := hg UpperHalfPlane.I (by simp)
        have h2 := hg (geodesicLine 1 r) (by simp)
        simp only [f, ite_true, ite_eq_right hne] at h1 h2
        exact ⟨h1.symm, h2.symm⟩
      · have h1 := hg UpperHalfPlane.I (by simp)
        have h2 := hg (geodesicLine 1 r) (by simp)
        rw [← h0, hJ, h0] at h1
        rw [hJ] at h2
        simp only [f, ite_true, ite_eq_right hne] at h1 h2
        exact ⟨h1.symm, h2.symm⟩
    obtain ⟨θ, hθ⟩ :=
      Matrix.ProjectiveSpecialLinearGroup.exists_rotation_eq_of_smul_I_eq_I hg'.1
    refine ⟨θ * a, ?_⟩
    rw [← hg'.2, hθ, UpperHalfPlane.pslMk_smul]
    simp only [mul_div_cancel_right₀ _ ha]

/-- For `r > 0`, every circle of radius `r` in the hyperbolic plane is the image of a curve of
constant curvature `coth r`. -/
theorem exists_isConstantCurvatureCurve_range_eq_sphere (c : ℍ) {r : ℝ} (hr : 0 < r) :
    ∃ γ, IsConstantCurvatureCurve (Real.tanh r)⁻¹ γ ∧ range γ = Metric.sphere c r := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PSL(2, ℝ) UpperHalfPlane.I c
  refine ⟨_, (isConstantCurvatureCurve_circle hr).smul g, ?_⟩
  rw [range_comp' (g • ·) , range_rotation_smul hr
    (mul_ne_zero two_ne_zero (Real.sinh_pos_iff.2 hr).ne'), image_smul, Metric.smul_sphere, hg]

/-- The curvature `coth r` of the circle of radius `r` tends to `1` as `r → ∞`. -/
theorem tendsto_inv_tanh_atTop :
    Filter.Tendsto (fun r : ℝ ↦ (Real.tanh r)⁻¹) Filter.atTop (nhds 1) := by
  simpa using Real.tendsto_tanh_atTop.inv₀ one_ne_zero

namespace IsConstantCurvatureCurve

/-- The curves with unit speed and curvature `0` are the lines. -/
theorem _root_.TopComb.HyperbolicPlane.isConstantCurvatureCurve_zero_iff :
    IsConstantCurvatureCurve 0 γ ↔ ∃ g : PSL(2, ℝ), γ = geodesicLine g := by
  have h : IsConstantCurvatureCurve 0 (geodesicLine 1) := by
    have h1 := isConstantCurvatureCurve_ray (α := Real.pi / 2)
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [Real.cos_pi_div_two] at h1
    convert h1 using 2 with t
    apply UpperHalfPlane.coe_injective
    rw [coe_geodesicLine_one, UpperHalfPlane.coe_mk, Real.sin_pi_div_two, mul_one]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I]
  constructor
  · intro h'
    obtain ⟨g, hg⟩ := h.exists_smul_eq h'
    exact ⟨g, funext fun t ↦ by rw [← hg, smul_geodesicLine, mul_one]⟩
  · rintro ⟨g, rfl⟩
    have := h.smul g
    simpa only [smul_geodesicLine, mul_one] using this

private theorem circle_aux (h : IsConstantCurvatureCurve k γ) (hk : 1 < k) :
    ∃ c, range γ = Metric.sphere c (Real.artanh k⁻¹) ∧
      Function.Periodic γ (2 * Real.pi * Real.sinh (Real.artanh k⁻¹)) := by
  have hk0 : 0 < k := one_pos.trans hk
  have hk1 : k⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.2 hk0, inv_lt_one_of_one_lt₀ hk⟩
  set r := Real.artanh k⁻¹ with hr
  have hr0 : 0 < r := Real.artanh_pos hk1
  have hs := Real.sinh_pos_iff.2 hr0
  have h1 := isConstantCurvatureCurve_circle hr0
  rw [hr, Real.tanh_artanh ⟨by linarith [hk1.1], hk1.2⟩, inv_inv, ← hr] at h1
  obtain ⟨g, hg⟩ := h1.exists_smul_eq h
  have hγ : γ = fun t ↦ g • Matrix.SpecialLinearGroup.rotation (t / (2 * Real.sinh r)) •
      geodesicLine 1 r := funext fun t ↦ (hg t).symm
  refine ⟨g • UpperHalfPlane.I, ?_, fun t ↦ ?_⟩
  · rw [hγ, range_comp' (g • ·), range_rotation_smul hr0 (mul_ne_zero two_ne_zero hs.ne'),
      image_smul, Metric.smul_sphere]
  · rw [hγ]
    simp only
    rw [show (t + 2 * Real.pi * Real.sinh r) / (2 * Real.sinh r) =
      t / (2 * Real.sinh r) + Real.pi by field_simp, rotation_add_pi_smul]

/-- **Curvature greater than one: circles.** A curve with unit speed and constant curvature `k`,
`|k| > 1`, closes up: its image is a circle, the radius `r` satisfies `coth r = |k|`, and the
curve is periodic with the length `2π sinh r` of the circle as a period. -/
theorem exists_range_eq_sphere (h : IsConstantCurvatureCurve k γ) (hk : 1 < |k|) :
    ∃ c, range γ = Metric.sphere c (Real.artanh |k|⁻¹) ∧
      Function.Periodic γ (2 * Real.pi * Real.sinh (Real.artanh |k|⁻¹)) := by
  rcases le_total 0 k with h0 | h0
  · rw [abs_of_nonneg h0] at hk ⊢
    exact h.circle_aux hk
  · rw [abs_of_nonpos h0] at hk ⊢
    obtain ⟨c, hc, hp⟩ := h.comp_neg.circle_aux hk
    refine ⟨c, ?_, fun t ↦ ?_⟩
    · rw [← hc]
      exact ((Equiv.neg ℝ).surjective.range_comp γ).symm
    · have := hp (-t - 2 * Real.pi * Real.sinh (Real.artanh (-k)⁻¹))
      simp only [sub_add_cancel, neg_neg, neg_sub, sub_neg_eq_add] at this
      rw [this, add_comm]

/-- **Curvature one: horocycles.** A curve with unit speed and constant curvature `1` is the image
of the horizontal line `t ↦ t + i` under an orientation-preserving isometry. -/
theorem exists_eq_smul_horizontal (h : IsConstantCurvatureCurve 1 γ) :
    ∃ g : PSL(2, ℝ), ∀ t, γ t = g • UpperHalfPlane.mk (t + Complex.I) (by simp) := by
  obtain ⟨g, hg⟩ := isConstantCurvatureCurve_horizontal.exists_smul_eq h
  exact ⟨g, fun t ↦ (hg t).symm⟩

private theorem exists_smul_ray (h : IsConstantCurvatureCurve k γ) (hk : |k| < 1) :
    ∃ g : PSL(2, ℝ), ∀ t, ∃ z : ℍ, g • z = γ t ∧ z.re = Real.exp (t * √(1 - k ^ 2)) * k ∧
      z.im = Real.exp (t * √(1 - k ^ 2)) * √(1 - k ^ 2) := by
  obtain ⟨hk1, hk2⟩ := abs_lt.1 hk
  have h1 := isConstantCurvatureCurve_ray (α := Real.arccos k)
    ⟨Real.arccos_pos.2 hk2, Real.arccos_lt_pi.2 hk1⟩
  rw [Real.cos_arccos hk1.le hk2.le] at h1
  obtain ⟨g, hg⟩ := h1.exists_smul_eq h
  refine ⟨g, fun t ↦ ⟨_, hg t, ?_, ?_⟩⟩
  · rw [← UpperHalfPlane.coe_re, UpperHalfPlane.coe_mk, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Real.sin_arccos, Real.cos_arccos hk1.le hk2.le]
  · rw [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_mk, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, Real.sin_arccos]

/-- **Curvature less than one: equidistants.** A curve with unit speed and constant curvature `k`,
`|k| < 1`, stays at the constant distance `artanh |k|` from a line, and it moves along this line
with the speed `√(1 - k²)`. -/
theorem exists_dist_geodesicLine_eq (h : IsConstantCurvatureCurve k γ) (hk : |k| < 1) :
    ∃ g : PSL(2, ℝ), ∀ t, dist (γ t) (geodesicLine g (√(1 - k ^ 2) * t)) = Real.artanh |k| ∧
      Metric.infDist (γ t) (range (geodesicLine g)) = Real.artanh |k| := by
  obtain ⟨g, hg⟩ := h.exists_smul_ray hk
  have hs : 0 < √(1 - k ^ 2) := Real.sqrt_pos.2 (by rw [← sq_abs]; nlinarith [abs_nonneg k])
  have hd (t u : ℝ) : Real.cosh (dist (γ t) (geodesicLine g u)) =
      (Real.exp (t * √(1 - k ^ 2)) ^ 2 + Real.exp u ^ 2) /
        (2 * Real.exp (t * √(1 - k ^ 2)) * Real.exp u * √(1 - k ^ 2)) := by
    obtain ⟨z, hz, hzre, hzim⟩ := hg t
    rw [← hz, ← mul_one g, ← smul_geodesicLine, mul_one, dist_smul, UpperHalfPlane.cosh_dist',
      hzre, hzim, ← UpperHalfPlane.coe_re (geodesicLine 1 u),
      ← UpperHalfPlane.coe_im (geodesicLine 1 u), coe_geodesicLine_one]
    have h3 : √(1 - k ^ 2) ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (Real.sqrt_pos.1 hs).le
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_zero]
    congr 1
    · linear_combination Real.exp (t * √(1 - k ^ 2)) ^ 2 * h3
    · ring
  have hk' : |k| ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [abs_nonneg k], hk⟩
  have ha0 : 0 ≤ Real.artanh |k| := Real.artanh_nonneg (abs_nonneg k)
  have ha : Real.cosh (Real.artanh |k|) = 1 / √(1 - k ^ 2) := by
    rw [Real.cosh_artanh hk', sq_abs]
  have h1 (t : ℝ) : dist (γ t) (geodesicLine g (√(1 - k ^ 2) * t)) = Real.artanh |k| := by
    refine Real.cosh_strictMonoOn.injOn dist_nonneg ha0 ?_
    rw [hd, ha, mul_comm t]
    have := Real.exp_pos (√(1 - k ^ 2) * t)
    field_simp
    ring
  refine ⟨g, fun t ↦ ⟨h1 t, le_antisymm ?_ ?_⟩⟩
  · rw [← h1 t]; exact Metric.infDist_le_dist_of_mem (mem_range_self _)
  · refine (Metric.le_infDist (range_nonempty _)).2 ?_
    rintro _ ⟨u, rfl⟩
    refine (Real.cosh_strictMonoOn.le_iff_le ha0 dist_nonneg).1 ?_
    rw [hd, ha, div_le_div_iff₀ hs (by positivity)]
    nlinarith [mul_nonneg hs.le (sq_nonneg (Real.exp (t * √(1 - k ^ 2)) - Real.exp u))]

/-- A curve with unit speed and constant curvature at most one in absolute value does not
return to a point. -/
theorem injective (h : IsConstantCurvatureCurve k γ) (hk : |k| ≤ 1) : Function.Injective γ := by
  have h1 {γ : ℝ → ℍ} (h : IsConstantCurvatureCurve 1 γ) : Function.Injective γ := by
    obtain ⟨g, hg⟩ := h.exists_eq_smul_horizontal
    intro s t hst
    rw [hg, hg] at hst
    have := congrArg UpperHalfPlane.re (MulAction.injective g hst)
    simpa [← UpperHalfPlane.coe_re] using this
  rcases hk.lt_or_eq with hk | hk
  · obtain ⟨g, hg⟩ := h.exists_smul_ray hk
    intro s t hst
    obtain ⟨z, hz, -, hzim⟩ := hg s
    obtain ⟨w, hw, -, hwim⟩ := hg t
    rw [← hz, ← hw] at hst
    have hs : 0 < √(1 - k ^ 2) := Real.sqrt_pos.2 (by rw [← sq_abs]; nlinarith [abs_nonneg k])
    have := congrArg UpperHalfPlane.im (MulAction.injective g hst)
    rw [hzim, hwim] at this
    exact mul_right_cancel₀ hs.ne' (Real.exp_injective (mul_right_cancel₀ hs.ne' this))
  · rcases (abs_eq one_pos.le).1 hk with rfl | rfl
    · exact h1 h
    · have h2 := h.comp_neg
      rw [neg_neg] at h2
      intro s t hst
      have := h1 h2 (a₁ := -s) (a₂ := -t) (by simpa using hst)
      simpa using this

/-- A curve with unit speed and constant curvature `k` closes up if and only if `|k| > 1`. -/
theorem exists_periodic_iff (h : IsConstantCurvatureCurve k γ) :
    (∃ P > 0, Function.Periodic γ P) ↔ 1 < |k| := by
  constructor
  · rintro ⟨P, hP, hp⟩
    by_contra hk
    have := h.injective (not_lt.1 hk) (hp 0)
    linarith
  · intro hk
    obtain ⟨c, -, hp⟩ := h.exists_range_eq_sphere hk
    have hk0 : 0 < |k| := one_pos.trans hk
    exact ⟨_, mul_pos Real.two_pi_pos (Real.sinh_pos_iff.2 (Real.artanh_pos
      ⟨inv_pos.2 hk0, inv_lt_one_of_one_lt₀ hk⟩)), hp⟩

end IsConstantCurvatureCurve

end TopComb.HyperbolicPlane
