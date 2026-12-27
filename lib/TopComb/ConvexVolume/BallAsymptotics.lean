module

public import TopComb.FinslerVolume.CubeVolumes

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The volume of the unit ball in high dimension

Let `α n` be the volume of the unit ball of an `n`-dimensional real inner product space.

* `TopComb.euclideanBallVolume_eq_prod`: `α n = π^⌊n/2⌋ / ∏ (n/2 - i)`, `0 ≤ i < ⌈n/2⌉`.
* `TopComb.abs_log_euclideanBallVolume_sub_le`: Stirling's formula for `α n`: the logarithm of `α n`
  differs from that of `(2 π e / n)^(n/2) / √(π n)` by at most `4 / n`.
* `TopComb.tendsto_euclideanBallVolume_mul`: `α n` is asymptotically equal to
  `(2 π e / n)^(n/2) / √(π n)`.
* `TopComb.euclideanBallVolume_le_rpow`: `α n ≤ (2 π e / n)^(n/2)` for all `n`.
* `TopComb.tendsto_unitVolumeRadius_div_sqrt`: the radius of the ball of volume one, divided by
  `√n`, tends to `1 / √(2 π e)`.
* `TopComb.tendsto_volume_section_unitVolumeBall`: the central hyperplane sections of the ball of
  volume one have volumes that tend to `√e`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.1.
-/

@[expose] public section

open MeasureTheory Metric Module Set Filter Topology Real

open TopComb.FinslerVolume

namespace TopComb

/-! ### Formulas -/

/-- The volume of the unit ball of an `n`-dimensional real inner product space. -/
theorem volume_real_closedBall_eq_euclideanBallVolume {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    volume.real (closedBall (0 : V) 1) = euclideanBallVolume (finrank ℝ V) := by
  rw [measureReal_def, Measure.addHaar_unitClosedBall_eq_addHaar_unitBall, ← measureReal_def,
    TauCeti.volume_real_unitBall, euclideanBallVolume_eq, pow_sqrt_eq_rpow pi_pos.le]

theorem euclideanBallVolume_zero : euclideanBallVolume 0 = 1 := by
  simp [euclideanBallVolume_eq]

theorem euclideanBallVolume_one : euclideanBallVolume 1 = 2 := by
  rw [euclideanBallVolume_eq, Nat.cast_one, Gamma_add_one (by norm_num), Gamma_one_half_eq, pow_one]
  field_simp

/-- **The product formula** for the volume of the unit ball:
`α n = π^⌊n/2⌋ / ∏ (n/2 - i)`, where the product is over `0 ≤ i < ⌈n/2⌉`. -/
theorem euclideanBallVolume_eq_prod (n : ℕ) :
    euclideanBallVolume n =
      π ^ (n / 2) / ∏ i ∈ Finset.range ((n + 1) / 2), ((n : ℝ) / 2 - i) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [euclideanBallVolume_zero]
  | one => rw [euclideanBallVolume_one]; norm_num
  | more n ih _ =>
    rw [euclideanBallVolume_add_two, ih, show (n + 2) / 2 = n / 2 + 1 by omega,
      show (n + 2 + 1) / 2 = (n + 1) / 2 + 1 by omega, Finset.prod_range_succ', pow_succ]
    have h (i : ℕ) : ((n + 2 : ℕ) : ℝ) / 2 - (i + 1 : ℕ) = n / 2 - i := by push_cast; ring
    simp_rw [h]
    set P := ∏ i ∈ Finset.range ((n + 1) / 2), ((n : ℝ) / 2 - i)
    rcases eq_or_ne P 0 with hP | hP
    · simp [hP]
    · push_cast
      have hn : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      rw [mul_zero, sub_zero, div_self hn]

/-! ### Stirling's formula -/

/-- **Stirling's formula for the volume of the unit ball.** The logarithm of the volume differs from
the logarithm of `(2 π e / n)^(n/2) / √(π n)` by at most `4 / n`. -/
theorem abs_log_euclideanBallVolume_sub_le {n : ℕ} (hn : 1 ≤ n) :
    |log (euclideanBallVolume n) - (n / 2 * log (2 * π * exp 1 / n) - log (π * n) / 2)| ≤
      4 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (0 : ℝ) < n / 2 := by positivity
  have hG : 0 < Gamma ((n : ℝ) / 2) := Gamma_pos_of_pos hx
  have h1 := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := ((n / 2 : ℝ) : ℂ)) (δ := π / 2)
    (by positivity) (by linarith [pi_pos])
    (by rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]; linarith [pi_pos])
    (by exact_mod_cast hx.ne')
  rw [Complex.Gamma_ofReal, Complex.norm_real, Complex.norm_real, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, cos_pi_div_two, norm_of_nonneg hG.le, norm_of_nonneg hx.le] at h1
  have h2 : log (euclideanBallVolume n) =
      n / 2 * log π - log ((n : ℝ) / 2) - log (Gamma ((n : ℝ) / 2)) := by
    rw [euclideanBallVolume_eq, Gamma_add_one hx.ne', log_div (by positivity) (by positivity),
      log_mul (by positivity) hG.ne', log_pow, log_sqrt pi_pos.le]
    ring
  have h3 : n / 2 * log (2 * π * exp 1 / n) - log (π * n) / 2 =
      n / 2 * log π - log ((n : ℝ) / 2) - ((n / 2 - 1 / 2) * log ((n : ℝ) / 2) - n / 2 +
        log (2 * π) / 2) := by
    rw [log_div (by positivity) hn0.ne', log_mul (by positivity) (exp_pos 1).ne', log_exp,
      log_mul two_ne_zero pi_ne_zero, log_mul pi_ne_zero hn0.ne', log_div hn0.ne' two_ne_zero]
    ring
  rw [h2, h3, abs_sub_comm]
  refine le_trans (le_of_eq (congrArg _ ?_)) (h1.trans (le_of_eq ?_))
  · ring
  · field_simp
    norm_num

/-- The difference in Stirling's formula tends to `0`. -/
theorem tendsto_log_euclideanBallVolume_sub :
    Tendsto (fun n : ℕ ↦ log (euclideanBallVolume n) -
      (n / 2 * log (2 * π * exp 1 / n) - log (π * n) / 2)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat 4)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact abs_log_euclideanBallVolume_sub_le hn

/-- **The volume of the unit ball** is asymptotically equal to `(2 π e / n)^(n/2) / √(π n)`. -/
theorem tendsto_euclideanBallVolume_mul :
    Tendsto (fun n : ℕ ↦ euclideanBallVolume n * √(π * n) * (n / (2 * π * exp 1)) ^ ((n : ℝ) / 2))
      atTop (𝓝 1) := by
  have h := (continuous_exp.tendsto 0).comp tendsto_log_euclideanBallVolume_sub
  rw [exp_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Function.comp_apply, rpow_def_of_pos (by positivity), sqrt_eq_rpow,
    rpow_def_of_pos (by positivity)]
  nth_rewrite 2 [← exp_log (euclideanBallVolume_pos n)]
  rw [← exp_add, ← exp_add, ← inv_div (2 * π * exp 1), log_inv]
  congr 1
  ring

/-- **An upper bound for the volume of the unit ball**: `α n ≤ (2 π e / n)^(n/2)` for all `n`. -/
theorem euclideanBallVolume_le_rpow (n : ℕ) :
    euclideanBallVolume n ≤ (2 * π * exp 1 / n) ^ ((n : ℝ) / 2) := by
  have hpi := pi_gt_three
  have hpi' := pi_lt_d2
  have he := exp_one_gt_d9
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [euclideanBallVolume_zero]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases lt_or_ge n 4 with h | h
  · refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [← rpow_natCast (_ ^ _), ← rpow_mul (by positivity), show (n : ℝ) / 2 * (2 : ℕ) = n by
      push_cast; ring, rpow_natCast]
    interval_cases n
    · rw [euclideanBallVolume_one]
      norm_num
      nlinarith
    · rw [euclideanBallVolume_two]
      refine pow_le_pow_left₀ pi_pos.le ?_ 2
      push_cast
      nlinarith
    · rw [euclideanBallVolume_three]
      have h1 : 5 ≤ 2 * π * exp 1 / 3 := by nlinarith
      have h2 : (5 : ℝ) ^ 3 ≤ (2 * π * exp 1 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      push_cast
      nlinarith
  · have h1 := (abs_le.1 (abs_log_euclideanBallVolume_sub_le hn)).2
    have h4 : (4 : ℝ) ≤ n := by exact_mod_cast h
    have h2 : 4 / (n : ℝ) ≤ 1 := by rwa [div_le_one hn0]
    have h3 : 2 ≤ log (π * n) := by
      rw [le_log_iff_exp_le (by positivity), show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      have := exp_one_lt_d9
      nlinarith
    rw [rpow_def_of_pos (by positivity), ← log_le_iff_le_exp (euclideanBallVolume_pos n)]
    linarith

/-! ### The ball of volume one -/

/-- The radius of the ball of volume one in an `n`-dimensional space. -/
noncomputable def unitVolumeRadius (n : ℕ) : ℝ := (euclideanBallVolume n)⁻¹ ^ (1 / (n : ℝ))

theorem unitVolumeRadius_pos (n : ℕ) : 0 < unitVolumeRadius n :=
  rpow_pos_of_pos (inv_pos.2 (euclideanBallVolume_pos n)) _

theorem log_unitVolumeRadius (n : ℕ) :
    log (unitVolumeRadius n) = -(log (euclideanBallVolume n) / n) := by
  rw [unitVolumeRadius, log_rpow (inv_pos.2 (euclideanBallVolume_pos n)), log_inv]
  ring

theorem unitVolumeRadius_pow {n : ℕ} (hn : 1 ≤ n) :
    unitVolumeRadius n ^ n = (euclideanBallVolume n)⁻¹ := by
  rw [unitVolumeRadius, one_div,
    rpow_inv_natCast_pow (inv_pos.2 (euclideanBallVolume_pos n)).le (by omega)]

/-- In a space of dimension `n ≥ 1` the ball of radius `r ≥ 0` has volume one if and only if
`r = unitVolumeRadius n`. -/
theorem volume_real_closedBall_eq_one_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (hn : 1 ≤ finrank ℝ V) (x : V)
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = 1 ↔ r = unitVolumeRadius (finrank ℝ V) := by
  rw [Measure.addHaar_real_closedBall' volume x hr, volume_real_closedBall_eq_euclideanBallVolume,
    ← eq_div_iff (euclideanBallVolume_pos _).ne', one_div, ← unitVolumeRadius_pow hn]
  exact pow_left_inj₀ hr (unitVolumeRadius_pos _).le (by omega)

private theorem tendsto_log_mul_div : Tendsto (fun n : ℕ ↦ log (π * n) / n) atTop (𝓝 0) := by
  have h1 := (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 := h1.add (tendsto_const_div_atTop_nhds_zero_nat (log π))
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply, id]
  rw [log_mul pi_ne_zero hn0.ne']
  ring

/-- **The radius of the ball of volume one**, divided by `√n`, tends to `1 / √(2 π e)`. -/
theorem tendsto_unitVolumeRadius_div_sqrt :
    Tendsto (fun n : ℕ ↦ unitVolumeRadius n / √n) atTop (𝓝 (1 / √(2 * π * exp 1))) := by
  have h1 : Tendsto (fun n : ℕ ↦ (log (euclideanBallVolume n) -
      (n / 2 * log (2 * π * exp 1 / n) - log (π * n) / 2)) * (1 / (n : ℝ))) atTop (𝓝 (0 * 0)) :=
    tendsto_log_euclideanBallVolume_sub.mul tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n : ℕ ↦ -log (2 * π * exp 1) / 2 + log (π * n) / n / 2 -
      (log (euclideanBallVolume n) -
        (n / 2 * log (2 * π * exp 1 / n) - log (π * n) / 2)) * (1 / (n : ℝ))) atTop
      (𝓝 (-log (2 * π * exp 1) / 2 + 0 / 2 - 0 * 0)) :=
    (tendsto_const_nhds.add (tendsto_log_mul_div.div_const 2)).sub h1
  have h3 := (continuous_exp.tendsto _).comp h2
  have h4 : exp (-log (2 * π * exp 1) / 2 + 0 / 2 - 0 * 0) = 1 / √(2 * π * exp 1) := by
    rw [one_div, sqrt_eq_rpow, ← rpow_neg (by positivity), rpow_def_of_pos (by positivity)]
    congr 1
    ring
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Function.comp_apply, ← exp_log (div_pos (unitVolumeRadius_pos n) (sqrt_pos.2 hn0)),
    log_div (unitVolumeRadius_pos n).ne' (sqrt_pos.2 hn0).ne', log_unitVolumeRadius,
    log_sqrt hn0.le, log_div (by positivity) hn0.ne']
  congr 1
  field_simp
  ring

/-! ### Central sections of the ball of volume one -/

/-- The volume of the section of the ball of radius `r` around the origin by a linear subspace. -/
theorem volume_real_section_closedBall {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (L : Submodule ℝ V) {r : ℝ}
    (hr : 0 ≤ r) : volume.real {x : L | (x : V) ∈ closedBall 0 r} =
      r ^ finrank ℝ L * euclideanBallVolume (finrank ℝ L) := by
  have h : {x : L | (x : V) ∈ closedBall 0 r} = closedBall (0 : L) r := by
    ext x
    simp
  rw [h, Measure.addHaar_real_closedBall' volume _ hr,
    volume_real_closedBall_eq_euclideanBallVolume]

/-- **Central sections of the ball of volume one.** The hyperplane sections through the centre of
the ball of volume one in dimension `n + 1` have the volume `ρ^n α n`, where `ρ` is the radius of
this ball, and these volumes tend to `√e`. -/
theorem tendsto_volume_section_unitVolumeBall :
    Tendsto (fun n : ℕ ↦ unitVolumeRadius (n + 1) ^ n * euclideanBallVolume n) atTop
      (𝓝 √(exp 1)) := by
  set d : ℕ → ℝ := fun n ↦ log (euclideanBallVolume n) -
      (n / 2 * log (2 * π * exp 1 / n) - log (π * n) / 2) with hd
  have hd0 : Tendsto d atTop (𝓝 0) := tendsto_log_euclideanBallVolume_sub
  have hd1 : Tendsto (fun n ↦ d (n + 1)) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).2 hd0
  have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n + 1)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
  have hlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * log (1 + 1 / n)) atTop (𝓝 1) :=
    (tendsto_mul_log_one_add_div_atTop 1).comp tendsto_natCast_atTop_atTop
  have hlog' : Tendsto (fun n : ℕ ↦ log (1 + 1 / (n : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h
    have h' := (continuousAt_log one_ne_zero).tendsto.comp h
    rwa [log_one] at h'
  have hpi : Tendsto (fun n : ℕ ↦ log (π * (n + 1 : ℕ)) / (n + 1 : ℕ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 tendsto_log_mul_div
  have key := ((((hlog.div_const 2).add (hlog'.div_const 2)).sub (hpi.div_const 2)).add hd0).sub
    (hr.mul hd1)
  have h1 := (continuous_exp.tendsto _).comp key
  have h2 : exp (1 / 2 + 0 / 2 - 0 / 2 + 0 - 1 * 0) = √(exp 1) := by
    rw [← exp_half]
    congr 1
    ring
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Function.comp_apply, ← exp_log (mul_pos (pow_pos (unitVolumeRadius_pos (n + 1)) n)
      (euclideanBallVolume_pos n)), log_mul (pow_pos (unitVolumeRadius_pos _) n).ne'
      (euclideanBallVolume_pos n).ne', log_pow, log_unitVolumeRadius]
  have h3 : log (1 + 1 / (n : ℝ)) = log (n + 1) - log n := by
    rw [← log_div (by positivity) hn0.ne']
    congr 1
    field_simp
  have h4 : 0 < (n : ℝ) + 1 := by positivity
  simp only [hd]
  rw [h3]
  push_cast
  rw [log_div (by positivity) hn0.ne', log_div (by positivity) h4.ne', log_mul pi_ne_zero hn0.ne',
    log_mul pi_ne_zero h4.ne']
  congr 1
  field_simp
  ring

end TopComb
