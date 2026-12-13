module

public import QuantifyingDiscontinuity.Tverberg
public import QuantifyingDiscontinuity.Normalization
public import QuantifyingDiscontinuity.ThicknessLemmas

/-!
# Discontinuity and thickness

Proposition 4.14 and Theorems 4.15 and 1.5 of arXiv:2511.07636. The normalization estimate,
the Euclidean product bound and the variance identity relate angular discontinuity to
thickness. The prime-power obstruction then gives the stated explicit constant.
-/

@[expose] public section

noncomputable section

open TopComb TopComb.Rips TopComb.Discontinuity
open scoped ENNReal

namespace QuantifyingDiscontinuity

/-- Proposition 4.14 of arXiv:2511.07636: thickness times angular discontinuity bounds
the ordinary modulus of discontinuity. -/
theorem proposition_4_14 {r N d : ℕ} (hr : 2 ≤ r)
    (f : Simplex N → EuclideanSpace ℝ (Fin d)) (hf : AlmostRInjective r f) :
    ENNReal.ofReal (Real.sqrt 2 * Real.sin ((alphaR f hf).toReal / 2) * kappaR r f) ≤
      modDisc f := by
  have hs : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < r))
  have hnorm := lemma_4_11 (confMap f) (confMap_ne_zero f hf)
  have hprod := lemma_4_12 (r := r) f
  have hvariance := lemma_4_13 (r := r) f
  have heq : Real.sqrt (r : ℝ) *
      (Real.sqrt 2 * Real.sin ((alphaR f hf).toReal / 2) * kappaR r f) =
      2 * Real.sin ((alphaR f hf).toReal / 2) * (⨅ x : X r N N, ‖confMap f x‖) := by
    calc
      _ = Real.sqrt 2 * Real.sin ((alphaR f hf).toReal / 2) *
          (Real.sqrt (r : ℝ) * kappaR r f) := by ring
      _ = Real.sqrt 2 * Real.sin ((alphaR f hf).toReal / 2) *
          (Real.sqrt 2 * (⨅ x : X r N N, ‖confMap f x‖)) := by rw [hvariance]
      _ = _ := by
        calc
          _ = (Real.sqrt 2) ^ 2 * Real.sin ((alphaR f hf).toReal / 2) *
              (⨅ x : X r N N, ‖confMap f x‖) := by ring
          _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hs).ne'
    ENNReal.ofReal_ne_top).mp
  rw [mul_comm _ (ENNReal.ofReal (Real.sqrt (r : ℝ))),
    mul_comm (modDisc f) (ENNReal.ofReal (Real.sqrt (r : ℝ)))]
  rw [← ENNReal.ofReal_mul hs.le, heq]
  exact hnorm.trans hprod

private theorem sqrt_two_mul_sin_half_tverbergAngle {r d : ℕ}
    (hr : 2 ≤ r) (hd : 1 ≤ d) :
    Real.sqrt 2 * Real.sin (tverbergAngle r d / 2) =
      Real.sqrt (1 + 1 / ((d * (r - 1) : ℕ) : ℝ)) := by
  have hm : (1 : ℝ) ≤ ((d * (r - 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr
      (Nat.mul_pos (by omega : 0 < d) (by omega : 0 < r - 1))
  have hmpos : (0 : ℝ) < ((d * (r - 1) : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hm
  have hlo : (-1 : ℝ) ≤ -1 / ((d * (r - 1) : ℕ) : ℝ) := by
    apply (le_div_iff₀ hmpos).mpr
    nlinarith
  have hhi : -1 / ((d * (r - 1) : ℕ) : ℝ) ≤ (1 : ℝ) :=
    (div_neg_of_neg_of_pos (by norm_num) hmpos).le.trans zero_le_one
  have hcos := Real.cos_arccos hlo hhi
  have hdouble := Real.cos_two_mul_eq_one_sub (tverbergAngle r d / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hdouble
  have hsin : 0 ≤ Real.sin (tverbergAngle r d / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (div_nonneg (Real.arccos_nonneg _) (by norm_num))
      (by have := Real.arccos_le_pi (-1 / ((d * (r - 1) : ℕ) : ℝ));
          unfold tverbergAngle; linarith [Real.pi_pos])
  have hrhs : 0 ≤ 1 + 1 / ((d * (r - 1) : ℕ) : ℝ) := by positivity
  have hleftsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hrightsq := Real.sq_sqrt hrhs
  have hsquare : (Real.sqrt 2 * Real.sin (tverbergAngle r d / 2)) ^ 2 =
      1 + 1 / ((d * (r - 1) : ℕ) : ℝ) := by
    rw [mul_pow, hleftsq]
    change Real.cos (tverbergAngle r d) = _ at hcos
    rw [hcos, neg_div] at hdouble
    nlinarith
  nlinarith [mul_nonneg (Real.sqrt_nonneg (2 : ℝ)) hsin,
    Real.sqrt_nonneg (1 + 1 / ((d * (r - 1) : ℕ) : ℝ))]

/-- Theorem 4.15 of arXiv:2511.07636: the prime-power thickness bound for every function. -/
theorem theorem_4_15 {r d : ℕ} (hpp : IsPrimePow r) (hd : 1 ≤ d)
    (f : Simplex ((r - 1) * (d + 1)) → EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (kappaR r f * Real.sqrt (1 + 1 / ((d * (r - 1) : ℕ) : ℝ))) ≤
      modDisc f := by
  by_cases hf : AlmostRInjective r f
  · have hbound := theorem_4_3 hpp hd f hf
    have hpi := modDisc_angSphere_le_pi (normalizedConfMap f hf)
    have hfinite : alphaR f hf ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpi
    have hlo : tverbergAngle r d ≤ (alphaR f hf).toReal := by
      have h := ENNReal.toReal_mono hfinite hbound
      simpa only [ENNReal.toReal_ofReal (tverbergAngle_pos hpp.one_lt hd).le] using h
    have hhi : (alphaR f hf).toReal ≤ Real.pi := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpi
      simpa only [alphaR, ENNReal.toReal_ofReal Real.pi_pos.le] using h
    have hs : Real.sin (tverbergAngle r d / 2) ≤ Real.sin ((alphaR f hf).toReal / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [tverbergAngle_pos hpp.one_lt hd, Real.pi_pos])
        (by linarith) (by linarith)
    apply le_trans _ (proposition_4_14 hpp.one_lt f hf)
    apply ENNReal.ofReal_le_ofReal
    rw [← sqrt_two_mul_sin_half_tverbergAngle hpp.one_lt hd]
    calc
      _ = Real.sqrt 2 * Real.sin (tverbergAngle r d / 2) * kappaR r f := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)) (kappaR_nonneg f)
  · simp only [kappaR_eq_zero_of_not_almostRInjective f hf, zero_mul,
      ENNReal.ofReal_zero, zero_le]

/-- Theorem 1.5 of arXiv:2511.07636, restating the prime-power thickness bound. -/
theorem theorem_1_5 {r d : ℕ} (hpp : IsPrimePow r) (hd : 1 ≤ d)
    (f : Simplex ((r - 1) * (d + 1)) → EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (kappaR r f * Real.sqrt (1 + 1 / ((d * (r - 1) : ℕ) : ℝ))) ≤
      modDisc f := theorem_4_15 hpp hd f

end QuantifyingDiscontinuity
