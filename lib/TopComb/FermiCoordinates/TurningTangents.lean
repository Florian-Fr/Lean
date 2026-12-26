module

public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan
public import TauCeti.Topology.JordanCurve.Basic
public import TopComb.FermiCoordinates.PlaneCurves
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Analysis.Contour.Winding.Number.Homotopy
import TauCeti.Analysis.Contour.Winding.Number.Jordan
import TauCeti.Analysis.Contour.Winding.Number.Periodic
import TauCeti.Analysis.Contour.Winding.Number.Reparam
import TauCeti.Analysis.Contour.Winding.Number.Scale
import TauCeti.Topology.JordanCurve.Interval

/-!
# The theorem of turning tangents and the length of equidistants

Let `γ` be a regular smooth simple closed curve in the complex plane with the period `L`. By the
**theorem of turning tangents** of Hopf the velocity `γ'` winds once around the origin, in the
direction in which `γ` goes around its inside (`windingNumber_deriv_eq_jordanSign`). So the total
curvature is `2 π` for the counterclockwise orientation
(`integral_geodesicCurvature_eq_jordanSign`), and the length of the equidistant curve at the
distance `ε` on the side of the inside is `ℓ - 2 π ε`, as long as `ε k ≤ 1`
(`integral_norm_deriv_equidistant_leftNormal`).

The proof follows Hopf: the chords `(γ(t + s) - γ(t)) / s` deform the velocity into the
difference of two loops on the curve, and this difference has the winding number of the curve about
a point of the inside, `TauCeti.Contour.windingNumber_sub_eq_of_isJordanCurve`.

## References

* H. Hopf, *Über die Drehung der Tangenten und Sehnen ebener Kurven*, Compositio Math. 2 (1935),
  50–62.
* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Exercise 6.3.6.
-/

public section

open Filter Manifold Set TauCeti TauCeti.Contour TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace TopComb.FermiCoordinates

variable {γ : ℝ → ℂ} {L : ℝ}

/-- The mean velocity on the interval from `t` to `t + s`. -/
private def chord (γ : ℝ → ℂ) (s t : ℝ) : ℂ := ∫ r in (0 : ℝ)..1, deriv γ (t + r * s)

private theorem chord_zero (γ : ℝ → ℂ) : chord γ 0 = deriv γ := by
  funext t
  simp [chord]

private theorem chord_of_ne_zero (hγ : ContDiff ℝ ∞ γ) {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    chord γ s t = (s : ℂ)⁻¹ * (γ (t + s) - γ t) := by
  have h1 : ∫ r in (0 : ℝ)..1, deriv γ (t + r * s) = s⁻¹ • ∫ r in t..(t + s), deriv γ r := by
    have h2 := intervalIntegral.integral_comp_add_mul (a := 0) (b := 1) (deriv γ) hs t
    simpa [mul_comm] using h2
  rw [chord, h1, intervalIntegral.integral_deriv_eq_sub
    (fun r _ ↦ hγ.differentiable (by simp) r)
    (((contDiff_infty_iff_deriv.1 hγ).2.continuous).intervalIntegrable _ _)]
  simp

private theorem continuous_chord (hγ : ContDiff ℝ ∞ γ) :
    Continuous (Function.uncurry (chord γ)) := by
  have h1 : Continuous (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2.continuous
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (z : ℝ × ℝ) r ↦ deriv γ (z.2 + r * z.1)) ?_ 0 1
  exact h1.comp (by fun_prop)

/-- **The theorem of turning tangents** (Hopf): the velocity of a regular smooth simple closed
curve winds once around the origin, in the direction in which the curve goes around its inside. -/
theorem windingNumber_deriv_eq_jordanSign (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ t, deriv γ t ≠ 0)
    (hL : 0 < L) (hper : Function.Periodic γ L) (hinj : InjOn γ (Ico 0 L)) :
    windingNumber (deriv γ) 0 L 0 = jordanSign γ 0 L := by
  have hsmooth (s : ℝ) : ContDiff ℝ 1 (chord γ s) := by
    rcases eq_or_ne s 0 with rfl | hs
    · rw [chord_zero]
      exact (contDiff_infty_iff_deriv.1 hγ).2.of_le (by simp)
    · have h1 : ContDiff ℝ ∞ fun t ↦ (s : ℂ)⁻¹ * (γ (t + s) - γ t) :=
        contDiff_const.mul ((hγ.comp (contDiff_id.add contDiff_const)).sub hγ)
      rw [funext (chord_of_ne_zero hγ hs)]
      exact h1.of_le (by simp)
  -- a chord of length less than the period does not vanish
  have hne {s : ℝ} (hs0 : 0 < s) (hsL : s < L) (t : ℝ) : γ (t + s) ≠ γ t := by
    intro he
    obtain ⟨a, ha, n, hn⟩ : ∃ a ∈ Ico 0 L, ∃ n : ℤ, t = a + n * L := by
      obtain ⟨n, hn, -⟩ := existsUnique_zsmul_near_of_pos' hL t
      refine ⟨t - n • L, hn, n, by simp⟩
    have h1 (u : ℝ) : γ (t + u) = γ (a + u) := by
      rw [hn, show a + n * L + u = a + u + n * L by ring]
      exact hper.int_mul n (a + u)
    have h2 : γ (a + s) = γ a := by
      rw [← h1 s, he, ← add_zero t, h1 0, add_zero]
    rcases lt_or_ge (a + s) L with h3 | h3
    · have := hinj ⟨by linarith [ha.1], h3⟩ ha h2
      linarith
    · have h4 : γ (a + s - L) = γ a := by rw [hper.sub_eq, h2]
      have := hinj ⟨by linarith, by linarith [ha.2]⟩ ha h4
      linarith
  have havoid : ∀ s ∈ Icc 0 (L / 2), ∀ t ∈ uIcc 0 L, chord γ s t ≠ 0 := by
    intro s hs t _
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [chord_zero]
      exact h0 t
    · rw [chord_of_ne_zero hγ hs0.ne']
      exact mul_ne_zero (inv_ne_zero (by exact_mod_cast hs0.ne'))
        (sub_ne_zero.2 (hne hs0 (by linarith [hs.2]) t))
  have hd : Function.Periodic (deriv γ) L := fun t ↦ by
    have h1 : (fun s ↦ γ (s + L)) = γ := funext hper
    rw [← deriv_comp_add_const, h1]
  have h1 : windingNumber (chord γ 0) 0 L 0 = windingNumber (chord γ (L / 2)) 0 L 0 := by
    refine windingNumber_eq_of_continuousOn_uncurry (S := Icc 0 (L / 2)) isPreconnected_Icc
      (continuous_chord hγ).continuousOn
      (fun s _ ↦ IsPiecewiseC1On.of_contDiffOn (hsmooth s).contDiffOn)
      (fun s _ ↦ ?_) havoid ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simpa [add_comm, add_left_comm] using (hd (r * s)).symm
  -- the difference of the loops `γ (t + L / 2)` and `γ t`
  have hL2 : ((L / 2 : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (by positivity : L / 2 ≠ 0))
  have hloop (c : ℝ) : γ (L * 1 + c) = γ (L * 0 + c) := by
    simpa [add_comm] using hper c
  let p (c : ℝ) : Path (γ (L * 0 + c)) (γ (L * 0 + c)) :=
    { toFun t := γ (L * t + c)
      continuous_toFun := hγ.continuous.comp (by fun_prop)
      source' := by simp
      target' := by simpa using hloop c }
  have hpe (c : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (p c).extend t = γ (L * t + c) :=
    (p c).extend_extends' ⟨t, ht⟩
  have hpC1 (c : ℝ) : IsPiecewiseC1On (p c).extend 0 1 := by
    refine IsPiecewiseC1On.congr (γ := fun t ↦ γ (L * t + c)) (.of_contDiffOn ?_) ?_
    · exact ((hγ.of_le (by simp)).comp
        ((contDiff_const.mul contDiff_id).add contDiff_const)).contDiffOn
    · intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact hpe c ht
  have hC : IsJordanCurve (γ '' Icc 0 L) :=
    isJordanCurve_image_Icc hL hγ.continuous.continuousOn (by simpa using (hper 0).symm) hinj
  have hclosed : γ 0 = γ L := by simpa using (hper 0).symm
  have hac : AbsolutelyContinuousOnInterval γ 0 L :=
    (IsPiecewiseC1On.of_contDiffOn (hγ.of_le (by simp)).contDiffOn).absolutelyContinuousOnInterval
  have hmem (u : ℝ) : γ u ∈ γ '' Icc 0 L := by
    obtain ⟨a, ha, he⟩ := hper.exists_mem_Ico₀ hL u
    exact ⟨a, Ico_subset_Icc_self ha, he.symm⟩
  obtain ⟨z, hz⟩ := hC.nonempty_filledHull_sdiff
  have hzγ (u : ℝ) : γ u ≠ z := fun h ↦ hz.2 (h ▸ hmem u)
  have h2 := windingNumber_sub_eq_of_isJordanCurve hC (p := p (L / 2)) (q := p 0)
    (fun t ↦ hmem _) (fun t ↦ hmem _) (fun t ↦ by
      change γ (L * t + L / 2) ≠ γ (L * t + 0)
      rw [add_zero]
      exact hne (by positivity) (by linarith) _) hz (hpC1 _) (hpC1 _)
  have h3 : windingNumber (p (L / 2)).extend 0 1 z = jordanSign γ 0 L := by
    rw [← hac.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff hL hclosed hinj
      (by rwa [uIcc_of_le hL.le])]
    have h4 := windingNumber_add_mul_eq_of_periodic (hγ.of_le (by simp)) hper hzγ 1 (L / 2) 0
    rw [Int.cast_one, one_mul, Int.cast_one, one_mul, zero_add] at h4
    rw [← h4]
    have h5 := windingNumber_comp_mul_add (γ := γ) (a := 0) (b := 1) (z₀ := z) (r := L)
      (s := (L / 2 : ℝ)) (fun u _ ↦ hγ.differentiable (by simp) u)
      (contDiff_infty_iff_deriv.1 hγ).2.continuous.continuousOn fun u _ ↦ hzγ u
    rw [mul_zero, zero_add, mul_one, add_comm L] at h5
    rw [← h5]
    refine windingNumber_congr_curve fun t ht ↦ ?_
    rw [uIoo_of_le zero_le_one] at ht
    exact hpe _ (Ioo_subset_Icc_self ht)
  have h6 : windingNumber (chord γ (L / 2)) 0 L 0 =
      windingNumber (fun t ↦ (p (L / 2)).extend t - (p 0).extend t) 0 1 0 := by
    have h7 := windingNumber_const_mul (γ := fun t : ℝ ↦ γ (t + L / 2) - γ t) (a := 0) (b := L)
      (z₀ := 0) hL2
    rw [mul_zero] at h7
    rw [funext (chord_of_ne_zero hγ (by positivity : L / 2 ≠ 0)), h7]
    have hdiff : ContDiff ℝ ∞ fun t ↦ γ (t + L / 2) - γ t :=
      (hγ.comp (contDiff_id.add contDiff_const)).sub hγ
    have h8 := windingNumber_comp_mul_add (γ := fun t : ℝ ↦ γ (t + L / 2) - γ t) (a := 0) (b := 1)
      (z₀ := 0) (r := L) (s := 0) (fun u _ ↦ hdiff.differentiable (by simp) u)
      (contDiff_infty_iff_deriv.1 hdiff).2.continuous.continuousOn
      fun u _ ↦ sub_ne_zero.2 (hne (by positivity) (by linarith) u)
    rw [mul_zero, zero_add, mul_one, add_zero] at h8
    rw [← h8]
    refine windingNumber_congr_curve fun t ht ↦ ?_
    rw [uIoo_of_le zero_le_one] at ht
    simp only [Function.comp_apply, hpe _ (Ioo_subset_Icc_self ht), add_zero]
  rw [← chord_zero, h1, h6, h2, h3]

/-- **The total curvature of a simple closed plane curve** with respect to the left normal is `2 π`
if the curve goes around its inside counterclockwise, and `-2 π` otherwise. -/
theorem integral_geodesicCurvature_eq_jordanSign (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ t, deriv γ t ≠ 0)
    (hL : 0 < L) (hper : Function.Periodic γ L) (hinj : InjOn γ (Ico 0 L)) :
    ∫ t in (0)..L, geodesicCurvature (I := 𝓘(ℝ, ℂ)) γ (leftNormal γ) t * ‖deriv γ t‖ =
      2 * Real.pi * jordanSign γ 0 L := by
  rw [integral_geodesicCurvature_eq_windingNumber hγ h0,
    windingNumber_deriv_eq_jordanSign hγ h0 hL hper hinj]
  simp

/-- **The length of the inner equidistants of a simple closed plane curve.** Let `σ = ±1` be the
orientation of the curve, so that `σ N` with the left normal `N` points into the inside. As long
as `ε σ k ≤ 1`, the equidistant curve `γ + ε σ N` has the length `ℓ - 2 π ε`, where `ℓ` is the
length of `γ`. -/
theorem integral_norm_deriv_equidistant_leftNormal (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ t, deriv γ t ≠ 0)
    (hL : 0 < L) (hper : Function.Periodic γ L) (hinj : InjOn γ (Ico 0 L)) {e : ℝ}
    (he : ∀ t ∈ Icc 0 L, e * jordanSign γ 0 L *
      geodesicCurvature (I := 𝓘(ℝ, ℂ)) γ (leftNormal γ) t ≤ 1) :
    ∫ t in (0)..L, ‖deriv (fun s ↦ γ s + (e * jordanSign γ 0 L) • leftNormal γ s) t‖ =
      (∫ t in (0)..L, ‖deriv γ t‖) - 2 * Real.pi * e := by
  have hclosed : γ 0 = γ L := by simpa using (hper 0).symm
  have hac : AbsolutelyContinuousOnInterval γ 0 L :=
    (IsPiecewiseC1On.of_contDiffOn (hγ.of_le (by simp)).contDiffOn).absolutelyContinuousOnInterval
  rw [(isCurveWithNormal_leftNormal hγ h0).integral_norm_deriv_equidistant
    Complex.finrank_real_complex hL.le (subset_univ _) he,
    integral_geodesicCurvature_eq_jordanSign hγ h0 hL hper hinj]
  rcases hac.jordanSign_eq_one_or_neg_one hL hclosed hinj with h | h <;> rw [h] <;> push_cast <;>
    ring

/-- The normal `σ N` in `integral_norm_deriv_equidistant_leftNormal` points into the inside of the
curve: for small `h > 0` the point `γ(t) + h σ N(t)` lies inside, and `γ(t) - h σ N(t)` does not. -/
theorem eventually_mem_filledHull_leftNormal (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ t, deriv γ t ≠ 0)
    (hper : Function.Periodic γ L) (hinj : InjOn γ (Ico 0 L)) {t : ℝ}
    (ht : t ∈ Ioo 0 L) : ∀ᶠ e : ℝ in 𝓝[>] 0,
      γ t + (e * jordanSign γ 0 L) • leftNormal γ t ∈
        filledHull (γ '' uIcc 0 L) \ (γ '' uIcc 0 L) ∧
      γ t - (e * jordanSign γ 0 L) • leftNormal γ t ∉ filledHull (γ '' uIcc 0 L) := by
  have hclosed : γ 0 = γ L := by simpa using (hper 0).symm
  have hac : AbsolutelyContinuousOnInterval γ 0 L :=
    (IsPiecewiseC1On.of_contDiffOn (hγ.of_le (by simp)).contDiffOn).absolutelyContinuousOnInterval
  have h1 := hac.eventually_mem_filledHull_sdiff_and_notMem_of_hasDerivAt hclosed hinj ht
    (hγ.differentiable (by simp) t).hasDerivAt (h0 t)
  have h2 : 0 < ‖deriv γ t‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (h0 t))
  have h3 : Tendsto (fun e : ℝ ↦ e * ‖deriv γ t‖⁻¹) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h4 : Continuous fun e : ℝ ↦ e * ‖deriv γ t‖⁻¹ := by fun_prop
      have h5 := h4.tendsto 0
      rw [zero_mul] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e he using mul_pos he h2
  filter_upwards [h3.eventually h1] with e he
  have h4 : (e * (jordanSign γ 0 L : ℝ)) • leftNormal γ t =
      (e * ‖deriv γ t‖⁻¹) • ((jordanSign γ 0 L : ℝ) • (Complex.I * deriv γ t)) := by
    rw [leftNormal_def, smul_smul, smul_smul]
    ring_nf
  rwa [h4]

end TopComb.FermiCoordinates
