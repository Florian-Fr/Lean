module

public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Unit quaternions as exponentials, and conjugation by exponentials

* `TopComb.RankOne.exists_exp_eq_of_mem_unitary`: every unit quaternion is the exponential of a
  pure imaginary quaternion.
* `TopComb.RankOne.hasDerivAt_exp_mul_mul_exp_neg`: the derivative of
  `t ↦ exp (t u) * w * exp (-t u)` is `u z - z u`.
-/

@[expose] public section

noncomputable section

namespace TopComb.RankOne

open Quaternion NormedSpace

/-- **The derivative of a conjugation by exponentials**: the derivative of
`t ↦ exp (t u) * w * exp (-t u)` is `u z - z u` at `z = exp (t u) * w * exp (-t u)`. -/
theorem hasDerivAt_exp_mul_mul_exp_neg (u w : ℍ[ℝ]) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • u) * w * exp (s • -u))
      (u * (exp (t • u) * w * exp (t • -u)) - exp (t • u) * w * exp (t • -u) * u) t := by
  have h1 := HasDerivAt.mul (HasDerivAt.mul_const (hasDerivAt_exp_smul_const' u t) w)
    (hasDerivAt_exp_smul_const (-u) t)
  convert h1 using 1
  noncomm_ring

theorem normSq_eq_one_of_mem_unitary {q : ℍ[ℝ]} (hq : q ∈ unitary ℍ[ℝ]) : normSq q = 1 := by
  have h2 : star q * q = 1 := Unitary.star_mul_self_of_mem hq
  rw [star_mul_self] at h2
  simpa using congrArg QuaternionAlgebra.re h2

/-- `exp (π i) = -1`. -/
theorem exp_pi_smul_i : exp ((Real.pi : ℝ) • (⟨0, 1, 0, 0⟩ : ℍ[ℝ])) = -1 := by
  have hnorm : ‖(Real.pi : ℝ) • (⟨0, 1, 0, 0⟩ : ℍ[ℝ])‖ = Real.pi := by
    rw [norm_smul, Real.norm_of_nonneg Real.pi_pos.le]
    have : ‖(⟨0, 1, 0, 0⟩ : ℍ[ℝ])‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), sq, ← normSq_eq_norm_mul_self, normSq_def']
      simp
    rw [this, mul_one]
  rw [exp_of_re_eq_zero _ (by simp), hnorm, Real.cos_pi, Real.sin_pi, zero_div, zero_smul,
    add_zero]
  simp

/-- **Unit quaternions are exponentials of pure imaginary quaternions.** -/
theorem exists_exp_eq_of_mem_unitary {q : ℍ[ℝ]} (hq : q ∈ unitary ℍ[ℝ]) :
    ∃ u : ℍ[ℝ], u.re = 0 ∧ exp u = q := by
  have hn : q.re ^ 2 + ‖q.im‖ ^ 2 = 1 := by
    have h1 : normSq q = 1 := normSq_eq_one_of_mem_unitary hq
    rw [sq ‖q.im‖, ← normSq_eq_norm_mul_self]
    rw [normSq_def'] at h1
    rw [normSq_def']
    simp only [re_im, imI_im, imJ_im, imK_im]
    linarith
  set ν := ‖q.im‖ with hν
  have hre1 : -1 ≤ q.re ∧ q.re ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg ν, norm_nonneg q.im]
  by_cases hν0 : ν = 0
  · have him : q.im = 0 := norm_eq_zero.mp hν0
    have hre : q.re = 1 ∨ q.re = -1 := by
      rw [hν0] at hn
      have : (q.re - 1) * (q.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    have hqre : q = (q.re : ℍ[ℝ]) := by
      conv_lhs => rw [← re_add_im q]
      rw [him, add_zero]
    rcases hre with h | h
    · refine ⟨0, rfl, ?_⟩
      rw [exp_zero, hqre, h, coe_one]
    · refine ⟨(Real.pi : ℝ) • ⟨0, 1, 0, 0⟩, by simp, ?_⟩
      rw [exp_pi_smul_i, hqre, h]
      simp
  · set θ := Real.arccos q.re with hθ
    have hcos : Real.cos θ = q.re := Real.cos_arccos hre1.1 hre1.2
    have hsin : Real.sin θ = ν := by
      rw [hθ, Real.sin_arccos]
      have : ν ^ 2 = 1 - q.re ^ 2 := by linarith
      rw [← this, Real.sqrt_sq (norm_nonneg _)]
    have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
    have hνpos : 0 < ν := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hν0)
    have hθne : θ ≠ 0 := by
      intro h
      rw [h, Real.sin_zero] at hsin
      exact hν0 hsin.symm
    refine ⟨(θ / ν) • q.im, by simp, ?_⟩
    have hnorm : ‖(θ / ν) • q.im‖ = θ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hθ0 hνpos.le), ← hν,
        div_mul_cancel₀ _ hν0]
    rw [exp_of_re_eq_zero _ (by simp), hnorm, hcos, hsin, smul_smul,
      show ν / θ * (θ / ν) = 1 by field_simp, one_smul, re_add_im]

end TopComb.RankOne
