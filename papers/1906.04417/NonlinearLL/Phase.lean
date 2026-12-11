module

public import NonlinearLL.Spaces
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Monotone phases

The exponential map is 1-Lipschitz for the L¹ pseudometrics. Its `W^{1,1}`
norm on a nondecreasing smooth phase is exactly one plus the phase increment.
-/

open Set MeasureTheory
open scoped ContDiff

namespace NonlinearLL

/-- Addition of π generates the lifted action. -/
noncomputable def rho (g : SmoothMono) : SmoothMono :=
  ⟨fun x => g x + Real.pi, g.smooth.add contDiffOn_const,
    fun _ hx _ hy hxy => add_le_add (g.monotoneOn hx hy hxy) le_rfl⟩

@[simp] theorem rho_apply (g : SmoothMono) (x : ℝ) : rho g x = g x + Real.pi := rfl

theorem isometry_rho : Isometry rho := by
  apply Isometry.of_dist_eq
  intro g h
  change l1Dist (fun x => g x + Real.pi) (fun x => h x + Real.pi) = l1Dist g h
  simp only [l1Dist, add_sub_add_right_eq_sub]

theorem continuous_rho : Continuous rho := isometry_rho.continuous

theorem le_rho (g : SmoothMono) : g ≤ rho g :=
  fun _ _ => le_add_of_nonneg_right Real.pi_pos.le

theorem rho_le_rho_iff (g h : SmoothMono) : rho g ≤ rho h ↔ g ≤ h := by
  simp only [SmoothMono.le_def, rho_apply, add_le_add_iff_right]

@[simp] theorem rho_iterate_apply (n : ℕ) (g : SmoothMono) (x : ℝ) :
    (rho^[n] g) x = g x + n * Real.pi := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', rho_apply, ih]
    push_cast
    ring

/-- Projection of a monotone real phase to a smooth circle-valued map. -/
noncomputable def phase (g : SmoothMono) : SmoothCircleMap :=
  ⟨fun x => Complex.exp ((g x : ℂ) * Complex.I),
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn g.smooth).mul contDiffOn_const).cexp,
    fun x _ => Complex.norm_exp_ofReal_mul_I (g x)⟩

@[simp] theorem phase_apply (g : SmoothMono) (x : ℝ) :
    phase g x = Complex.exp ((g x : ℂ) * Complex.I) := rfl

theorem phase_rho (g : SmoothMono) : phase (rho g) = -phase g := by
  apply Subtype.ext
  funext x
  change Complex.exp (((g x + Real.pi : ℝ) : ℂ) * Complex.I) =
    -Complex.exp ((g x : ℂ) * Complex.I)
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem norm_phase_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ ‖a - b‖ := by
  have hid : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) *
        Complex.exp ((b : ℂ) * Complex.I) := by
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hid, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  simpa only [mul_comm] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b))

theorem dist_phase_le (g h : SmoothMono) : dist (phase g) (phase h) ≤ dist g h := by
  change l1Dist (phase g) (phase h) ≤ l1Dist g h
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact (((phase g).continuousOn.sub (phase h).continuousOn).norm).intervalIntegrable_of_Icc
      (by norm_num)
  · exact ((g.continuousOn.sub h.continuousOn).norm).intervalIntegrable_of_Icc (by norm_num)
  · intro x _
    exact norm_phase_sub_le (g x) (h x)

theorem lipschitzWith_phase : LipschitzWith 1 phase :=
  LipschitzWith.of_dist_le_mul (by simpa using dist_phase_le)

theorem continuous_phase : Continuous phase := lipschitzWith_phase.continuous

theorem derivWithin_phase (g : SmoothMono) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (phase g) (Icc 0 1) x =
      Complex.exp ((g x : ℂ) * Complex.I) *
        (((derivWithin (g : ℝ → ℝ) (Icc 0 1) x : ℝ) : ℂ) * Complex.I) := by
  have hg := (g.smooth.differentiableOn (by simp) x hx).hasDerivWithinAt
  exact ((hg.ofReal_comp.mul_const Complex.I).cexp).derivWithin
    (uniqueDiffOn_Icc_zero_one x hx)

theorem norm_derivWithin_phase (g : SmoothMono) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖derivWithin (phase g) (Icc 0 1) x‖ = derivWithin g (Icc 0 1) x := by
  rw [derivWithin_phase g hx, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg g.monotoneOn.derivWithin_nonneg]

theorem integral_derivWithin (g : SmoothMono) :
    (∫ x in (0 : ℝ)..1, derivWithin g (Icc 0 1) x) = g 1 - g 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) g.continuousOn
  · intro x hx
    exact (g.smooth.differentiableOn (by simp) x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  · have hc := g.smooth.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one (by simp)
    exact hc.intervalIntegrable_of_Icc (by norm_num)

/-- The exact norm identity used to obtain the sharp bound `1 + π n`. -/
theorem w11_phase (g : SmoothMono) : w11 (phase g) = 1 + (g 1 - g 0) := by
  rw [w11_eq_one_add]
  congr 1
  calc
    (∫ x in (0 : ℝ)..1, ‖derivWithin (phase g) (Icc 0 1) x‖) =
        ∫ x in (0 : ℝ)..1, derivWithin g (Icc 0 1) x := by
      apply intervalIntegral.integral_congr
      intro x hx
      exact norm_derivWithin_phase g (by simpa using hx)
    _ = g 1 - g 0 := integral_derivWithin g

theorem w11_phase_le {g : SmoothMono} {a b : ℝ}
    (ha : SmoothMono.const a ≤ g) (hb : g ≤ SmoothMono.const b) :
    w11 (phase g) ≤ 1 + (b - a) := by
  rw [w11_phase]
  have h₀ := ha 0 (by simp)
  have h₁ := hb 1 (by simp)
  change a ≤ g 0 at h₀
  change g 1 ≤ b at h₁
  linarith

end NonlinearLL
