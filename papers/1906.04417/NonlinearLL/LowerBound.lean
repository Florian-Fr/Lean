module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# The analytic obstruction in Section 6

A continuous phase whose oscillation is at most `π` cannot have zero complex
average on a nondegenerate interval. This is the strict half-circle obstruction
underlying Theorem 6.1.
-/

open Set MeasureTheory

namespace NonlinearLL

/-- A continuous real function on a compact interval takes the midpoint of its
minimum and maximum. -/
theorem exists_midrange {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    ∃ u ∈ Icc a b, ∃ v ∈ Icc a b, ∃ c ∈ Icc a b,
      (∀ x ∈ Icc a b, g u ≤ g x) ∧
      (∀ x ∈ Icc a b, g x ≤ g v) ∧ g c = (g u + g v) / 2 := by
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hg
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hg
  have huv : g u ≤ g v := hmin hv
  obtain ⟨c, hc, hgc⟩ :=
    isPreconnected_Icc.intermediate_value hu hv hg
      (show (g u + g v) / 2 ∈ Icc (g u) (g v) by constructor <;> linarith)
  exact ⟨u, hu, v, hv, c, hc, hmin, hmax, hgc⟩

/-- If the range of a continuous phase has width at most `π`, the integral of
its unit complex exponential is nonzero. The inequality includes equality:
continuity rules out a measure supported at two antipodal values. -/
theorem integral_exp_mul_I_ne_zero_of_oscillation_le_pi {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (hosc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, g x - g y ≤ Real.pi) :
    (∫ x in a..b, Complex.exp ((g x : ℂ) * Complex.I)) ≠ 0 := by
  obtain ⟨u, hu, v, hv, c, hc, hmin, hmax, hgc⟩ := exists_midrange hab.le hg
  let m := (g u + g v) / 2
  have hwidth : g v - g u ≤ Real.pi := hosc v hv u hu
  have hcos : ContinuousOn (fun x => Real.cos (g x - m)) (Icc a b) :=
    Real.continuous_cos.comp_continuousOn (hg.sub continuousOn_const)
  have hnonneg : ∀ x ∈ Icc a b, 0 ≤ Real.cos (g x - m) := by
    intro x hx
    apply Real.cos_nonneg_of_mem_Icc
    have hxlo := hmin x hx
    have hxhi := hmax x hx
    dsimp [m]
    constructor <;> linarith
  have hpositive : 0 < ∫ x in a..b, Real.cos (g x - m) := by
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hab (continuousOn_const (c := (0 : ℝ))) hcos
      (fun x hx => hnonneg x (Ioc_subset_Icc_self hx))
      ⟨c, hc, by simp [m, hgc]⟩
    simpa using h
  have hexp : ContinuousOn (fun x => Complex.exp ((g x : ℂ) * Complex.I))
      (Icc a b) := Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn hg).mul continuousOn_const)
  have hrot : ContinuousOn (fun x =>
      Complex.exp (-(m : ℂ) * Complex.I) * Complex.exp ((g x : ℂ) * Complex.I))
      (Icc a b) := continuousOn_const.mul hexp
  have hre : ∀ x, (Complex.exp (-(m : ℂ) * Complex.I) *
      Complex.exp ((g x : ℂ) * Complex.I)).re = Real.cos (g x - m) := by
    intro x
    rw [← Complex.exp_add]
    have heq : -(m : ℂ) * Complex.I + (g x : ℂ) * Complex.I =
        ((g x - m : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.exp_ofReal_mul_I_re]
  intro hzero
  have hczero : (∫ x in a..b, Real.cos (g x - m)) = 0 := by
    simp_rw [← hre]
    change (∫ x in a..b, Complex.reCLM
      (Complex.exp (-(m : ℂ) * Complex.I) * Complex.exp ((g x : ℂ) * Complex.I))) = 0
    rw [Complex.reCLM.intervalIntegral_comp_comm
      (hrot.intervalIntegrable_of_Icc hab.le)]
    rw [intervalIntegral.integral_const_mul, hzero]
    simp
  linarith

/-- Every difference of values is bounded by the total variation estimated by
the integral of the derivative norm. Only interior derivatives are required. -/
theorem norm_sub_le_integral_norm_of_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → E}
    (hf : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hf' : IntervalIntegrable f' volume a b)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f x - f y‖ ≤ ∫ t in a..b, ‖f' t‖ := by
  suffices H : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      ‖f v - f u‖ ≤ ∫ t in a..b, ‖f' t‖ by
    rcases le_total x y with hxy | hyx
    · rw [norm_sub_rev]
      exact H x hx y hy hxy
    · exact H y hy x hx hyx
  intro u hu v hv huv
  have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv.2
  have hfi : IntervalIntegrable f' volume u v := by
    apply hf'.mono_set
    simpa [uIcc_of_le hab, uIcc_of_le huv] using hsub
  have hFTC : (∫ t in u..v, f' t) = f v - f u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv (hf.mono hsub)
      (fun t ht => hderiv t ⟨lt_of_le_of_lt hu.1 ht.1, lt_of_lt_of_le ht.2 hv.2⟩) hfi
  rw [← hFTC]
  exact (intervalIntegral.norm_integral_le_integral_norm huv).trans <|
    intervalIntegral.integral_mono_interval hu.1 huv hv.2
      (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hf'.norm

/-- A zero complex average forces strictly more than `π` total phase variation.
This is the local estimate that is added over the intervals in Theorem 6.1. -/
theorem pi_lt_integral_abs_of_zero_average {a b : ℝ} (hab : a < b)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hg' : IntervalIntegrable g' volume a b)
    (hzero : (∫ x in a..b, Complex.exp ((g x : ℂ) * Complex.I)) = 0) :
    Real.pi < ∫ x in a..b, |g' x| := by
  by_contra h
  have hle : (∫ x in a..b, |g' x|) ≤ Real.pi := le_of_not_gt h
  apply integral_exp_mul_I_ne_zero_of_oscillation_le_pi hab hg ?_ hzero
  intro x hx y hy
  have hv : |g x - g y| ≤ ∫ x in a..b, |g' x| := by
    simpa only [Real.norm_eq_abs] using
      norm_sub_le_integral_norm_of_hasDerivAt hab.le hg hderiv hg' hx hy
  exact (le_abs_self _).trans (hv.trans hle)

end NonlinearLL
