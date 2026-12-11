module

public import NonlinearLL.Phase
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-!
# Lifting a differentiable unit-circle curve to a real angle

The lift is built by integrating angular velocity. This avoids an additional
covering-space input and keeps the derivative estimate needed for Theorem 6.1.
-/

open Set MeasureTheory Filter
open scoped Topology ComplexConjugate

namespace NonlinearLL

/-- The derivative of a unit-circle curve is perpendicular to its radius. -/
theorem re_conj_mul_deriv_eq_zero {a b x : ℝ} {h h' : ℝ → ℂ}
    (hd : HasDerivAt h (h' x) x) (hx : x ∈ Ioo a b)
    (hunit : ∀ t ∈ Icc a b, ‖h t‖ = 1) :
    (conj (h x) * h' x).re = 0 := by
  have heq : (fun t => ‖h t‖ ^ 2) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
    rw [hunit t ht]
    norm_num
  have hzero : HasDerivAt (fun t => ‖h t‖ ^ 2) 0 x :=
    (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq heq
  have hder := hd.norm_sq.unique hzero
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply'] at hder
  change 2 * (conj (h x) * h' x).re = 0 at hder
  linarith

/-- Angular velocity of a complex-valued curve. -/
noncomputable def angularVelocity (h h' : ℝ → ℂ) (x : ℝ) : ℝ :=
  (conj (h x) * h' x).im

theorem abs_angularVelocity_le {x : ℝ} {h h' : ℝ → ℂ}
    (hunit : ‖h x‖ = 1) : |angularVelocity h h' x| ≤ ‖h' x‖ := by
  calc
    |angularVelocity h h' x| ≤ ‖conj (h x) * h' x‖ := Complex.abs_im_le_norm _
    _ = ‖h' x‖ := by rw [norm_mul, Complex.norm_conj, hunit, one_mul]

theorem deriv_eq_angularVelocity {a b x : ℝ} {h h' : ℝ → ℂ}
    (hd : HasDerivAt h (h' x) x) (hx : x ∈ Ioo a b)
    (hunit : ∀ t ∈ Icc a b, ‖h t‖ = 1) :
    h' x = h x * ((angularVelocity h h' x : ℂ) * Complex.I) := by
  have hre := re_conj_mul_deriv_eq_zero hd hx hunit
  have hpure : conj (h x) * h' x = (angularVelocity h h' x : ℂ) * Complex.I := by
    simpa [angularVelocity, hre] using (Complex.re_add_im (conj (h x) * h' x)).symm
  have hnorm : h x * conj (h x) = 1 := by
    rw [Complex.mul_conj', hunit x ⟨hx.1.le, hx.2.le⟩]
    norm_num
  calc
    h' x = (h x * conj (h x)) * h' x := by rw [hnorm, one_mul]
    _ = h x * (conj (h x) * h' x) := by ring
    _ = h x * ((angularVelocity h h' x : ℂ) * Complex.I) := by rw [hpure]

/-- Every C¹ unit-circle curve on an interval admits a differentiable real lift,
whose speed is bounded by the speed of the original curve. -/
theorem exists_angle_lift {a b : ℝ} (hab : a < b) (h h' : ℝ → ℂ)
    (hc : ContinuousOn h (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt h (h' x) x)
    (hc' : ContinuousOn h' (Icc a b))
    (hunit : ∀ x ∈ Icc a b, ‖h x‖ = 1) :
    ∃ g g' : ℝ → ℝ, ContinuousOn g (Icc a b) ∧
      (∀ x ∈ Ioo a b, HasDerivAt g (g' x) x) ∧
      ContinuousOn g' (Icc a b) ∧
      (∀ x ∈ Icc a b, Complex.exp ((g x : ℂ) * Complex.I) = h x) ∧
      ∀ x ∈ Icc a b, |g' x| ≤ ‖h' x‖ := by
  let g' : ℝ → ℝ := angularVelocity h h'
  let g : ℝ → ℝ := fun x => (h a).arg + ∫ t in a..x, g' t
  have hg'c : ContinuousOn g' (Icc a b) :=
    Complex.continuous_im.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn hc).mul hc')
  have hg'i : IntervalIntegrable g' volume a b := hg'c.intervalIntegrable_of_Icc hab.le
  have hgc : ContinuousOn g (Icc a b) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' hg'i left_mem_uIcc
    have hp' : ContinuousOn (fun x => ∫ t in a..x, g' t) (Icc a b) := by
      simpa only [uIcc_of_le hab.le] using hp
    exact continuousOn_const.add hp'
  have hgd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x := by
    intro x hx
    have hxi : IntervalIntegrable g' volume a x :=
      hg'i.mono_set (by simpa only [uIcc_of_le hab.le, uIcc_of_le hx.1.le] using
        (Icc_subset_Icc_right hx.2.le))
    have hmeas := (hg'c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo x hx
    exact (intervalIntegral.integral_hasDerivAt_right hxi hmeas
      (hg'c.continuousAt (Icc_mem_nhds hx.1 hx.2))).const_add _
  let F : ℝ → ℂ := fun x => h x * Complex.exp (-((g x : ℂ) * Complex.I))
  have hFc : ContinuousOn F (Icc a b) := by
    exact hc.mul (Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hgc).mul_const Complex.I).neg)
  have hFd : ∀ x ∈ Ioo a b, HasDerivAt F 0 x := by
    intro x hx
    have hder := (hd x hx).mul (((hgd x hx).ofReal_comp.mul_const Complex.I).neg.cexp)
    apply hder.congr_deriv
    rw [deriv_eq_angularVelocity (hd x hx) hx hunit]
    dsimp [g']
    ring
  have hFa : F a = 1 := by
    have harg : Complex.exp (((h a).arg : ℂ) * Complex.I) = h a := by
      simpa [hunit a ⟨le_rfl, hab.le⟩] using Complex.norm_mul_exp_arg_mul_I (h a)
    dsimp [F, g]
    simp only [intervalIntegral.integral_same, add_zero]
    conv_lhs => lhs; rw [← harg]
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hFx : ∀ x ∈ Icc a b, F x = 1 := by
    intro x hx
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hFc.mono (Icc_subset_Icc_right hx.2))
      (fun y hy => hFd y ⟨hy.1, hy.2.trans_le hx.2⟩)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume a x)
    simp only [intervalIntegral.integral_zero, hFa] at hFTC
    exact sub_eq_zero.mp hFTC.symm
  refine ⟨g, g', hgc, hgd, hg'c, ?_, ?_⟩
  · intro x hx
    calc
      Complex.exp ((g x : ℂ) * Complex.I) = F x * Complex.exp ((g x : ℂ) * Complex.I) := by
        rw [hFx x hx, one_mul]
      _ = h x := by
        dsimp [F]
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · intro x hx
    exact abs_angularVelocity_le (hunit x hx)

end NonlinearLL
