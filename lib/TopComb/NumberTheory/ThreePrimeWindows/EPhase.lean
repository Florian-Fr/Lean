module

public import TopComb.NumberTheory.ThreePrimeWindows.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Field.GeomSum

/-!
# The additive character `e(x) = exp(2πix)`

Basic facts on `ePhase` (defined in `TopComb.NumberTheory.ThreePrimeWindows.Basic`):

* `ePhase_add`, `ePhase_zero`, `ePhase_neg`, `norm_ePhase`: `e` is a character of `ℝ` with values
  on the unit circle;
* `ePhase_intCast`, `ePhase_add_intCast`: `e` has period `1`;
* `ePhase_eq_one_iff`: `e(x) = 1` exactly for integers `x`;
* `sum_range_ePhase`: `Σ_{0 ≤ b < m} e(b n / m)` is `m` if `m ∣ n` and `0` otherwise
  (orthogonality of the additive characters of `ℤ/mℤ`).

## References

* B. Green, T. Tao, *Restriction theory of the Selberg sieve, with applications*,
  arXiv:math/0405581 (notation `e(x)`).
-/

@[expose] public section

open Finset Real

namespace TopComb.NumberTheory.ThreePrimeWindows

theorem ePhase_add (x y : ℝ) : ePhase (x + y) = ePhase x * ePhase y := by
  simp only [ePhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem ePhase_zero : ePhase 0 = 1 := by simp [ePhase]

theorem ePhase_neg (x : ℝ) : ePhase (-x) = (ePhase x)⁻¹ := by
  simp only [ePhase, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

@[simp] theorem norm_ePhase (x : ℝ) : ‖ePhase x‖ = 1 := by
  have : 2 * (π : ℂ) * Complex.I * (x : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [ePhase, this, Complex.norm_exp_ofReal_mul_I]

theorem ePhase_ne_zero (x : ℝ) : ePhase x ≠ 0 := Complex.exp_ne_zero _

@[simp] theorem ePhase_intCast (n : ℤ) : ePhase n = 1 := by
  have : 2 * (π : ℂ) * Complex.I * ((n : ℝ) : ℂ) = n * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [ePhase, this, Complex.exp_int_mul_two_pi_mul_I]

@[simp] theorem ePhase_natCast (n : ℕ) : ePhase n = 1 := by
  exact_mod_cast ePhase_intCast n

theorem ePhase_add_intCast (x : ℝ) (n : ℤ) : ePhase (x + n) = ePhase x := by
  rw [ePhase_add, ePhase_intCast, mul_one]

theorem ePhase_sub_intCast (x : ℝ) (n : ℤ) : ePhase (x - n) = ePhase x := by
  rw [sub_eq_add_neg, ← Int.cast_neg, ePhase_add_intCast]

theorem ePhase_eq_one_iff (x : ℝ) : ePhase x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [ePhase, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : ((x : ℂ) - n) * (2 * π * Complex.I) = 0 := by linear_combination hn
    rcases mul_eq_zero.1 h with h | h
    · exact_mod_cast sub_eq_zero.1 h
    · exact absurd h (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

theorem ePhase_mul_natCast (x : ℝ) (k : ℕ) : ePhase (k * x) = ePhase x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ePhase_add, ih, pow_succ]

/-- Orthogonality: `Σ_{0 ≤ b < m} e(b n / m) = m` if `m ∣ n`, and `0` otherwise. -/
theorem sum_range_ePhase (m : ℕ) (hm : 0 < m) (n : ℤ) :
    ∑ b ∈ range m, ePhase (b * n / m) = if (m : ℤ) ∣ n then (m : ℂ) else 0 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hpow : ∀ b : ℕ, ePhase (b * n / m) = ePhase (n / m) ^ b := fun b => by
    rw [← ePhase_mul_natCast, mul_div_assoc]
  simp_rw [hpow]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have : ePhase (((m * k : ℤ) : ℝ) / m) = 1 := by
      rw [show (((m * k : ℤ) : ℝ) / m) = (k : ℝ) by push_cast; field_simp]
      exact ePhase_intCast k
    rw [this]
    simp
  · have h1 : ePhase (n / m) ≠ 1 := by
      rw [Ne, ePhase_eq_one_iff]
      rintro ⟨k, hk⟩
      apply h
      refine ⟨k, ?_⟩
      have : (n : ℝ) = m * k := by rw [← hk]; field_simp
      exact_mod_cast this
    rw [geom_sum_eq h1, ← ePhase_mul_natCast,
      show (m : ℝ) * (n / m) = (n : ℝ) by field_simp, ePhase_intCast, sub_self, zero_div]

end TopComb.NumberTheory.ThreePrimeWindows
