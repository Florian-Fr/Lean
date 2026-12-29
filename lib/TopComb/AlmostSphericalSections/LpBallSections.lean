module

public import TopComb.AlmostSphericalSections.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Norm
import TopComb.AlmostSphericalSections.ConvexBodySections

/-!
# Almost spherical sections of the unit balls of `ℓ_p`

Let `B_p = {x ∈ ℝⁿ | |x₁|^p + ⋯ + |x_n|^p ≤ 1}` be the unit ball of the norm of `ℓ_p`, where `1 ≤ p
< ∞`, and let `0 < ε ≤ 1`. The ball `B_p` has `(1 + ε)`-almost spherical sections of dimension `k`
for all `k ≤ ε² n / 3500` if `p ≤ 2`, and for all `k ≤ ε² n^(2/p) / 3500` if `p ≥ 2`.

By the inequality between power means the norm of `ℓ_p` is at least `n^(1/p - 1)` times the norm of
`ℓ_1`, whose Gaussian mean is `n √(2 / π)`. So the Gaussian mean `M` of the norm of `ℓ_p` is at
least `n^(1/p) √(2 / π)`. On the other hand the norm of `ℓ_p` is at most `b` times the Euclidean
norm with `b = n^(1/p - 1/2)` for `p ≤ 2` and `b = 1` for `p ≥ 2`. The sections of dimension
proportional to `ε² (M / b)²` have the required dimension.

* `TopComb.isSymmetricBody_lpBall`, `TopComb.gauge_lpBall`: the ball and its norm.
* `TopComb.exists_isAlmostSpherical_section_lpBall_of_le_two`,
  `TopComb.exists_isAlmostSpherical_section_lpBall_of_two_le`: the sections.

## References

* T. Figiel, J. Lindenstrauss, V. D. Milman, *The dimension of almost spherical sections of convex
  bodies*, Acta Math. 139 (1977), 53–94.
* V. D. Milman, G. Schechtman, *Asymptotic Theory of Finite Dimensional Normed Spaces*, Lecture
  Notes in Math. 1200, Springer, 1986.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.6.
-/

public section

open MeasureTheory ProbabilityTheory Metric Module

namespace TopComb

variable {ι : Type*} [Fintype ι] {p : ℝ}

/-- The norm of `ℓ_p` as a seminorm on the Euclidean space. -/
private noncomputable def lpSeminorm (ι : Type*) [Fintype ι] (hp : 1 ≤ p) :
    Seminorm ℝ (EuclideanSpace ℝ ι) :=
  Seminorm.of (fun x => (∑ i, |x i| ^ p) ^ (1 / p))
    (fun x y => Real.Lp_add_le Finset.univ x y hp) fun c x => by
      have hp0 : 0 < p := by linarith
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      rw [← Finset.mul_sum, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul
        (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one, Real.norm_eq_abs]

private theorem lpSeminorm_apply (hp : 1 ≤ p) (x : EuclideanSpace ℝ ι) :
    lpSeminorm ι hp x = (∑ i, |x i| ^ p) ^ (1 / p) := rfl

private theorem setOf_eq (hp : 1 ≤ p) : {x : EuclideanSpace ℝ ι | ∑ i, |x i| ^ p ≤ 1} =
    {x | lpSeminorm ι hp x ≤ 1} := by
  have hp0 : 0 < 1 / p := by positivity
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, lpSeminorm_apply,
    ← Real.rpow_le_rpow_iff (by positivity) zero_le_one hp0, Real.one_rpow]

/-- The unit ball of `ℓ_p`, `1 ≤ p < ∞`, is a symmetric convex body. -/
theorem isSymmetricBody_lpBall (hp : 1 ≤ p) :
    IsSymmetricBody {x : EuclideanSpace ℝ ι | ∑ i, |x i| ^ p ≤ 1} := by
  have hp0 : 0 < p := by linarith
  rw [setOf_eq hp]
  refine isSymmetricBody_unitBall fun x hx => ?_
  rw [lpSeminorm_apply, Real.rpow_eq_zero_iff_of_nonneg (by positivity)] at hx
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 hx.1
  ext i
  have h2 := h1 i (Finset.mem_univ i)
  rw [Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _)] at h2
  exact abs_eq_zero.1 h2.1

/-- The norm with the unit ball of `ℓ_p`. -/
theorem gauge_lpBall (hp : 1 ≤ p) (x : EuclideanSpace ℝ ι) :
    gauge {x : EuclideanSpace ℝ ι | ∑ i, |x i| ^ p ≤ 1} x = (∑ i, |x i| ^ p) ^ (1 / p) := by
  rw [setOf_eq hp, gauge_unitBall, lpSeminorm_apply]

/-- The norm of `ℓ_p` is at least `n^(1/p - 1)` times the norm of `ℓ_1`. -/
theorem card_rpow_mul_sum_abs_le [Nonempty ι] (hp : 1 ≤ p) (x : ι → ℝ) :
    (Fintype.card ι : ℝ) ^ (1 / p - 1) * ∑ i, |x i| ≤ (∑ i, |x i| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ x hp
  rw [Finset.card_univ] at h1
  have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ 1 / p by positivity)
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn.le] at h2
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc, ← Real.rpow_add hn]
  have h3 : 1 / p - 1 + (p - 1) * (1 / p) = 0 := by
    field_simp
    ring
  rw [h3, Real.rpow_zero, one_mul]

/-- For `p ≤ 2` the norm of `ℓ_p` is at most `n^(1/p - 1/2)` times the Euclidean norm. -/
theorem lpNorm_le_card_rpow_mul_norm (hp : 1 ≤ p) (hp2 : p ≤ 2) (x : EuclideanSpace ℝ ι) :
    (∑ i, |x i| ^ p) ^ (1 / p) ≤ (Fintype.card ι : ℝ) ^ (1 / p - 1 / 2) * ‖x‖ := by
  have hp0 : 0 < p := by linarith
  have h1 := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun i => |x i| ^ p)
    (show 1 ≤ 2 / p by rw [one_le_div hp0]; exact hp2)
  have h2 : ∀ i, |(|x i| ^ p)| = |x i| ^ p := fun i => abs_of_nonneg (by positivity)
  have h3 : ∀ i, (|x i| ^ p) ^ (2 / p) = x i ^ 2 := fun i => by
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne', Real.rpow_two, sq_abs]
  simp only [h2, h3] at h1
  rw [Finset.card_univ, ← EuclideanSpace.real_norm_sq_eq] at h1
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ((∑ i, |x i| ^ p) ^ (1 / p)) ^ 2 = (∑ i, |x i| ^ p) ^ (2 / p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        push_cast
        ring
    _ ≤ _ := h1
    _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast ((Fintype.card ι : ℝ) ^ (1 / p - 1 / 2)),
          ← Real.rpow_mul (by positivity)]
        congr 2
        push_cast
        ring

/-- For `p ≥ 2` the norm of `ℓ_p` is at most the Euclidean norm. -/
theorem lpNorm_le_norm (hp2 : 2 ≤ p) (x : EuclideanSpace ℝ ι) :
    (∑ i, |x i| ^ p) ^ (1 / p) ≤ ‖x‖ := by
  have hp0 : 0 < p := by linarith
  have h1 : ∑ i, |x i| ^ p ≤ ‖x‖ ^ p := by
    have h2 : ∀ i, |x i| ^ p ≤ x i ^ 2 * ‖x‖ ^ (p - 2) := fun i => by
      have h3 : |x i| ^ p = x i ^ 2 * |x i| ^ (p - 2) := by
        rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_add_of_nonneg (abs_nonneg _) two_pos.le
          (by linarith)]
        congr 1
        ring
      rw [h3]
      have h4 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) h4 (by linarith))
        (sq_nonneg _)
    refine (Finset.sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq, ← Real.rpow_two,
      ← Real.rpow_add_of_nonneg (norm_nonneg _) two_pos.le (by linarith)]
    congr 1
    ring
  refine (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans (le_of_eq ?_)
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- The Gaussian mean of the norm of `ℓ_1` on `ℝⁿ` is `n √(2 / π)`. -/
theorem integral_sum_abs_stdGaussian :
    ∫ x, ∑ i, |x i| ∂stdGaussian (EuclideanSpace ℝ ι) = Fintype.card ι * √(2 / Real.pi) := by
  classical
  have h1 : ∀ i, Integrable (fun y : ι → ℝ => |y i|)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := fun i =>
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).integrable_comp_of_integrable
      (g := fun t => |t|) (show Integrable (fun t : ℝ => t) _ from
        IsGaussian.integrable_fun_id).abs
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop),
    integral_finsetSum _ fun i _ => h1 i]
  have h2 : ∀ i, ∫ y : ι → ℝ, |y i| ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      √(2 / Real.pi) := fun i => by
    have h3 := integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
      (f := fun t : ℝ => |t|) (by fun_prop)
    rw [h3, TauCeti.Probability.integral_abs_gaussianReal]
    simp
  refine (Finset.sum_congr rfl fun i _ => h2 i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The Gaussian mean of the norm of `ℓ_p`** on `ℝⁿ` is at least `n^(1/p) √(2 / π)`. -/
theorem card_rpow_mul_le_integral_lpNorm_stdGaussian [Nonempty ι] (hp : 1 ≤ p) :
    (Fintype.card ι : ℝ) ^ (1 / p) * √(2 / Real.pi) ≤
      ∫ x, (∑ i, |x i| ^ p) ^ (1 / p) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : Integrable (fun x : EuclideanSpace ℝ ι => ∑ i, |x i|) (stdGaussian _) := by
    have h2 := (lpSeminorm ι le_rfl).integrable_seminorm_stdGaussian
    refine h2.congr (.of_forall fun x => ?_)
    simp [lpSeminorm_apply]
  have h2 := integral_mono (h1.const_mul _) (lpSeminorm ι hp).integrable_seminorm_stdGaussian
    fun x => card_rpow_mul_sum_abs_le hp x
  rw [integral_const_mul, integral_sum_abs_stdGaussian, ← mul_assoc] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [Real.rpow_sub_one hn.ne', div_mul_cancel₀ _ hn.ne']

/-- Sections of the ball of `ℓ_p` in terms of a bound for the norm. -/
private theorem exists_section_of_le (hp : 1 ≤ p) {b : ℝ} (hb : Nonempty ι → 0 < b)
    (h : ∀ x : EuclideanSpace ℝ ι, (∑ i, |x i| ^ p) ^ (1 / p) ≤ b * ‖x‖) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {k : ℕ} (hk : 3500 * b ^ 2 * k ≤ ε ^ 2 * (Fintype.card ι : ℝ) ^ (2 / p))
    (hkn : k ≤ Fintype.card ι) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ ι), finrank ℝ L = k ∧
      IsAlmostSpherical (1 + ε)
        ((↑) ⁻¹' {x : EuclideanSpace ℝ ι | ∑ i, |x i| ^ p ≤ 1} : Set L) := by
  have hK := isSymmetricBody_lpBall (ι := ι) hp
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨⊥, finrank_bot ℝ _, 0, 1, one_pos, fun x _ => ?_, fun x _ => ?_⟩
    · rw [Subsingleton.elim x 0]
      exact hK.zero_mem
    · rw [Subsingleton.elim x 0]
      exact mem_closedBall_self (by linarith)
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (hk0.trans_le hkn)
  have hb0 := hb hne
  have hM := card_rpow_mul_le_integral_lpNorm_stdGaussian (ι := ι) hp
  simp only [← gauge_lpBall hp] at hM h
  obtain ⟨L, hL, r, hr, h1, h2⟩ := exists_section_closedBall_of_mul_le hK.convex
    hK.isCompact.isClosed hK.mem_nhds hb0 h hε hε1 (k := k) (by
      have h3 := pow_le_pow_left₀ (by positivity) hM 2
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
        (by positivity)] at h3
      have h4 : 1 / p * ((2 : ℕ) : ℝ) = 2 / p := by push_cast; ring
      rw [h4] at h3
      have h5 : (2178 : ℝ) / 3500 ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
        linarith [Real.pi_lt_d2]
      have h6 : 0 ≤ ε ^ 2 * (Fintype.card ι : ℝ) ^ (2 / p) := by positivity
      calc 2178 * b ^ 2 * k = 2178 / 3500 * (3500 * b ^ 2 * k) := by ring
        _ ≤ 2 / Real.pi * (ε ^ 2 * (Fintype.card ι : ℝ) ^ (2 / p)) := by gcongr
        _ = ε ^ 2 * ((Fintype.card ι : ℝ) ^ (2 / p) * (2 / Real.pi)) := by ring
        _ ≤ _ := by gcongr)
  exact ⟨L, hL, 0, r, hr, h1, h2⟩

/-- **Sections of the balls of `ℓ_p`, `1 ≤ p ≤ 2`** (J. Matoušek, *Lectures on Discrete Geometry*,
Section 14.6). For `0 < ε ≤ 1` and every `k ≤ ε² n / 3500` the unit ball of the norm of `ℓ_p` on
`ℝⁿ` has a `(1 + ε)`-almost spherical section of dimension `k`. -/
theorem exists_isAlmostSpherical_section_lpBall_of_le_two (hp : 1 ≤ p) (hp2 : p ≤ 2) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ} (hk : k ≤ ε ^ 2 * Fintype.card ι / 3500) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ ι), finrank ℝ L = k ∧
      IsAlmostSpherical (1 + ε)
        ((↑) ⁻¹' {x : EuclideanSpace ℝ ι | ∑ i, |x i| ^ p ≤ 1} : Set L) := by
  have hp0 : 0 < p := by linarith
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hn0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hkn : k ≤ Fintype.card ι := by
    have h1 : (k : ℝ) ≤ Fintype.card ι := hk.trans (by nlinarith)
    exact_mod_cast h1
  refine exists_section_of_le hp (fun h => ?_) (lpNorm_le_card_rpow_mul_norm hp hp2) hε hε1 ?_ hkn
  · have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    positivity
  · rcases hn0.eq_or_lt with hn | hn
    · have h1 : k = 0 := by
        have h2 : (k : ℝ) ≤ 0 := by simpa [← hn] using hk
        exact_mod_cast le_antisymm h2 (Nat.cast_nonneg k)
      rw [h1, Nat.cast_zero, mul_zero]
      positivity
    have h1 : ((Fintype.card ι : ℝ) ^ (1 / p - 1 / 2)) ^ 2 =
        (Fintype.card ι : ℝ) ^ (2 / p) / Fintype.card ι := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0, ← Real.rpow_sub_one hn.ne']
      congr 1
      push_cast
      ring
    rw [h1]
    rw [le_div_iff₀ (by norm_num)] at hk
    calc 3500 * ((Fintype.card ι : ℝ) ^ (2 / p) / Fintype.card ι) * k
        = (Fintype.card ι : ℝ) ^ (2 / p) / Fintype.card ι * (k * 3500) := by ring
      _ ≤ (Fintype.card ι : ℝ) ^ (2 / p) / Fintype.card ι * (ε ^ 2 * Fintype.card ι) := by gcongr
      _ = _ := by field_simp

/-- **Sections of the balls of `ℓ_p`, `p ≥ 2`** (J. Matoušek, *Lectures on Discrete Geometry*,
Section 14.6). For `0 < ε ≤ 1` and every `k ≤ ε² n^(2/p) / 3500` the unit ball of the norm of `ℓ_p`
on `ℝⁿ` has a `(1 + ε)`-almost spherical section of dimension `k`. -/
theorem exists_isAlmostSpherical_section_lpBall_of_two_le (hp2 : 2 ≤ p) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {k : ℕ} (hk : k ≤ ε ^ 2 * (Fintype.card ι : ℝ) ^ (2 / p) / 3500) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ ι), finrank ℝ L = k ∧
      IsAlmostSpherical (1 + ε)
        ((↑) ⁻¹' {x : EuclideanSpace ℝ ι | ∑ i, |x i| ^ p ≤ 1} : Set L) := by
  have hp0 : 0 < p := by linarith
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hkn : k ≤ Fintype.card ι := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn | hn
    · rw [hn, Nat.cast_zero, Real.zero_rpow (by positivity), mul_zero, zero_div] at hk
      have h1 : k = 0 := by exact_mod_cast le_antisymm hk (Nat.cast_nonneg k)
      omega
    have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    have h2 : (Fintype.card ι : ℝ) ^ (2 / p) ≤ (Fintype.card ι : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 ((div_le_one hp0).2 hp2)
    rw [Real.rpow_one] at h2
    have h3 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) ^ (2 / p) := by positivity
    have h4 : (k : ℝ) ≤ Fintype.card ι := hk.trans (by nlinarith)
    exact_mod_cast h4
  refine exists_section_of_le (by linarith) (fun _ => one_pos)
    (fun x => by simpa using lpNorm_le_norm hp2 x) hε hε1 ?_ hkn
  rw [le_div_iff₀ (by norm_num)] at hk
  linarith

end TopComb
