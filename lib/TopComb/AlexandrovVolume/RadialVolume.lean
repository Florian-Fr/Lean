module

public import TopComb.LengthSpaces.ModelFunctions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The volume of balls in the model spaces, up to a constant

`radialVolume κ n r` is the integral of `sn_κ(t) ^ (n - 1)` over the radii `t` from `0` to `r`,
where radii larger than `π / √κ` do not count for `κ > 0`. The volume of a ball of radius `r` in the
`n`-dimensional space of constant curvature `κ` is this number, multiplied by the area `n ω_n` of
the unit sphere in `ℝⁿ`; this is proved in `TopComb.AlexandrovVolume.ConeVolume`.

* `radialVolume_eq_integral`: the integral without the condition on `t`, for `√κ * r ≤ π`;
* `radialVolume_of_pi_le`: the value does not change for `r ≥ π / √κ`;
* `radialVolume_zero_curvature`: the value `r ^ n / n` for `κ = 0`.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces MeasureTheory
open scoped Topology

noncomputable section

namespace TopComb.AlexandrovVolume

variable {κ : ℝ} {n : ℕ} {r s : ℝ}

/-- The integral of `sn_κ(t) ^ (n - 1)` over `0 ≤ t ≤ r`, where for `κ > 0` only `t ≤ π / √κ`
counts. Up to the factor `n ω_n`, the area of the unit sphere, this is the volume of a ball of
radius `r` in the `n`-dimensional space of constant curvature `κ`. -/
def radialVolume (κ : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, {t | √κ * t ≤ π}.indicator (fun t => curvatureSine κ t ^ (n - 1)) t

theorem continuous_curvatureSine_pow (κ : ℝ) (n : ℕ) :
    Continuous fun t => curvatureSine κ t ^ n :=
  (contDiff_curvatureSine κ).continuous.pow n

private theorem intervalIntegrable_aux (κ : ℝ) (n : ℕ) (a b : ℝ) : IntervalIntegrable
    ({t | √κ * t ≤ π}.indicator fun t => curvatureSine κ t ^ (n - 1)) volume a b := by
  have h := (continuous_curvatureSine_pow κ (n - 1)).intervalIntegrable (μ := volume) a b
  have hm : MeasurableSet {t : ℝ | √κ * t ≤ π} :=
    (isClosed_le (continuous_const.mul continuous_id) continuous_const).measurableSet
  exact ⟨h.1.indicator hm, h.2.indicator hm⟩

private theorem indicator_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ {t | √κ * t ≤ π}.indicator (fun t => curvatureSine κ t ^ (n - 1)) t :=
  indicator_apply_nonneg fun h => pow_nonneg (sn_nonneg ht h) _

@[simp] theorem radialVolume_zero (κ : ℝ) (n : ℕ) : radialVolume κ n 0 = 0 := by
  simp [radialVolume]

theorem radialVolume_sub (κ : ℝ) (n : ℕ) (r s : ℝ) : radialVolume κ n s - radialVolume κ n r =
    ∫ t in r..s, {t | √κ * t ≤ π}.indicator (fun t => curvatureSine κ t ^ (n - 1)) t :=
  intervalIntegral.integral_interval_sub_left (intervalIntegrable_aux κ n _ _)
    (intervalIntegrable_aux κ n _ _)

/-- For radii up to `π / √κ` the number `radialVolume κ n r` is the integral of `sn ^ (n - 1)`. -/
theorem radialVolume_eq_integral (hr : 0 ≤ r) (hr' : √κ * r ≤ π) :
    radialVolume κ n r = ∫ t in (0 : ℝ)..r, curvatureSine κ t ^ (n - 1) := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hr] at ht
  exact indicator_of_mem ((mul_le_mul_of_nonneg_left ht.2 (sqrt_nonneg κ)).trans hr') _

theorem radialVolume_mono (hr : 0 ≤ r) (hrs : r ≤ s) :
    radialVolume κ n r ≤ radialVolume κ n s := by
  rw [← sub_nonneg, radialVolume_sub]
  exact intervalIntegral.integral_nonneg hrs fun t ht => indicator_nonneg (hr.trans ht.1)

theorem radialVolume_nonneg (hr : 0 ≤ r) : 0 ≤ radialVolume κ n r := by
  simpa using radialVolume_mono (κ := κ) (n := n) le_rfl hr

/-- Radii larger than `π / √κ` do not change the value. -/
theorem radialVolume_of_pi_le (hκ : 0 < κ) (hr : π ≤ √κ * r) :
    radialVolume κ n r = radialVolume κ n (π / √κ) := by
  have h := sqrt_pos.2 hκ
  have h1 : π / √κ ≤ r := by rwa [div_le_iff₀ h, mul_comm]
  rw [← sub_eq_zero, radialVolume_sub, intervalIntegral.integral_of_le h1]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => indicator_of_notMem ?_ _
  rw [mem_ofPred_eq, not_le, mul_comm, ← div_lt_iff₀ h]
  exact ht.1

theorem hasDerivAt_radialVolume (hs : 0 < s) (hs' : √κ * s < π) :
    HasDerivAt (radialVolume κ n) (curvatureSine κ s ^ (n - 1)) s := by
  have hc := continuous_curvatureSine_pow κ (n - 1)
  have h1 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 s)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ r in 𝓝 s, √κ * r < π :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt_const hs'
  filter_upwards [h2, lt_mem_nhds hs] with r hr hr0 using radialVolume_eq_integral hr0.le hr.le

theorem radialVolume_pos (hr : 0 < r) : 0 < radialVolume κ n r := by
  obtain ⟨s, hs, hsr, hsπ⟩ : ∃ s > 0, s ≤ r ∧ √κ * s < π := by
    refine ⟨min r (π / (√κ + 1)), by positivity, min_le_left _ _, ?_⟩
    calc √κ * min r (π / (√κ + 1)) ≤ √κ * (π / (√κ + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (sqrt_nonneg _)
      _ < π := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith [pi_pos]
  refine lt_of_lt_of_le ?_ (radialVolume_mono hs.le hsr)
  rw [radialVolume_eq_integral hs.le hsπ.le]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_curvatureSine_pow κ (n - 1)).intervalIntegrable _ _) (fun t ht => ?_) hs
  exact pow_pos (sn_pos ht.1 ((mul_le_mul_of_nonneg_left ht.2.le (sqrt_nonneg κ)).trans_lt hsπ)) _

theorem continuous_radialVolume (κ : ℝ) (n : ℕ) : Continuous (radialVolume κ n) :=
  intervalIntegral.continuous_primitive (fun _ _ => intervalIntegrable_aux κ n _ _) 0

/-- For `κ = 0` the value is `r ^ n / n`. -/
theorem radialVolume_zero_curvature (hn : n ≠ 0) (hr : 0 ≤ r) :
    radialVolume 0 n r = r ^ n / n := by
  rw [radialVolume_eq_integral hr (by simp [pi_pos.le])]
  simp only [curvatureSine_zero_left, integral_pow]
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn), zero_pow hn, sub_zero,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hn)]
  simp

/-- The increments of `radialVolume` at two radii `s'` and `s`, for lengths `l h` and `h` with
`l = sn s' / sn s`, have the ratio `l ^ n` up to a factor close to `1`. -/
theorem eventually_radialVolume_increment_le (hn : n ≠ 0) {s' : ℝ} (hs' : 0 < s')
    (hs'π : √κ * s' < π) (hs : 0 < s) (hsπ : √κ * s < π) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), (1 - ε) * (radialVolume κ n (s' + curvatureSine κ s' /
      curvatureSine κ s * h) - radialVolume κ n s') ≤ (curvatureSine κ s' / curvatureSine κ s) ^ n *
        (radialVolume κ n (s + h) - radialVolume κ n s) := by
  have h1 := sn_pos hs hsπ
  have h2 := sn_pos hs' hs'π
  set l := curvatureSine κ s' / curvatureSine κ s with hl'
  have hl : 0 < l := div_pos h2 h1
  have d1 : HasDerivAt (fun h => (1 - ε) * (radialVolume κ n (s' + l * h) - radialVolume κ n s'))
      ((1 - ε) * (curvatureSine κ s' ^ (n - 1) * l)) 0 := by
    have h3 : HasDerivAt (fun h => s' + l * h) l 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul l).const_add s'
    have h4 : HasDerivAt (radialVolume κ n) (curvatureSine κ s' ^ (n - 1)) (s' + l * 0) := by
      rw [mul_zero, add_zero]; exact hasDerivAt_radialVolume hs' hs'π
    exact ((h4.comp 0 h3).sub_const _).const_mul _
  have d2 : HasDerivAt (fun h => l ^ n * (radialVolume κ n (s + h) - radialVolume κ n s))
      (l ^ n * curvatureSine κ s ^ (n - 1)) 0 := by
    have h4 : HasDerivAt (radialVolume κ n) (curvatureSine κ s ^ (n - 1)) (s + 0) := by
      rw [add_zero]; exact hasDerivAt_radialVolume hs hsπ
    have h5 := h4.comp_const_add s 0
    exact (h5.sub_const _).const_mul _
  have hpos : 0 < l ^ n * curvatureSine κ s ^ (n - 1) := by positivity
  have heq : curvatureSine κ s' ^ (n - 1) * l = l ^ n * curvatureSine κ s ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ, show curvatureSine κ s' =
      l * curvatureSine κ s by rw [hl', div_mul_cancel₀ _ h1.ne'], mul_pow]
    ring
  have d3 := (d2.sub d1).hasDerivWithinAt (s := Ioi 0)
  have h6 := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl _)).1 d3
  have h7 : 0 < l ^ n * curvatureSine κ s ^ (n - 1) -
      (1 - ε) * (curvatureSine κ s' ^ (n - 1) * l) := by
    rw [heq]; nlinarith
  filter_upwards [h6.eventually_const_lt h7, self_mem_nhdsWithin] with h hh h0
  have h0 : 0 < h := h0
  simp only [slope_def_field, sub_zero, Pi.sub_apply, mul_zero, add_zero, sub_self] at hh
  have := (div_pos_iff_of_pos_right h0).1 hh
  linarith

end TopComb.AlexandrovVolume
