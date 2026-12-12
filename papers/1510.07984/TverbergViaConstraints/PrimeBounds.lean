module

public import TopComb.Tverberg.Number
public import TopComb.NumberTheory.BertrandSharp
public import Mathlib.NumberTheory.LSeries.WeakPNT

@[expose] public section

/-!
# Prime upper bounds for Tverberg numbers

Theorem 5.1 gives a bound from any prime power at least `r`. This file proves
the consequences stated after that theorem in arXiv:1510.07984, the bound
`(2r - 6)(d + 1)` and the asymptotic `(1 + ε)r(d + 1)` bound, uniformly in the
dimension `d`, and a variant from Mathlib's form of Bertrand's postulate.

The bound `(2r - 6)(d + 1)` uses Bertrand's postulate in its original form, a prime
in `(n, 2n - 3]` for `n ≥ 5`, proved in `TopComb.NumberTheory.BertrandSharp`; no
additional prime-gap hypothesis is assumed.
-/

open Filter TopComb

namespace TverbergViaConstraints

variable {r : ℕ}

/-- The upper bound obtained directly from Mathlib's Bertrand postulate. -/
theorem tverbergNumber_le_bertrand (hr : 2 ≤ r) (d : ℕ) :
    tverbergNumber r d ≤ (2 * r - 3) * d + (r - 1) := by
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (r - 1) (by omega)
  have hrp : r ≤ p := by omega
  have hpm : p - 1 ≤ 2 * r - 3 := by omega
  calc
    tverbergNumber r d ≤ (p - 1) * d + r - 1 :=
      tverbergNumber_le_of_le_isPrimePow (by omega) hp.isPrimePow hrp
    _ = (p - 1) * d + (r - 1) := by omega
    _ ≤ (2 * r - 3) * d + (r - 1) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right d hpm) (r - 1)

/-- The bound printed after Theorem 5.1, using a prime in `[r, 2r - 5]`. -/
theorem tverbergNumber_le_two_mul_sub_six (hr : 6 ≤ r) (d : ℕ) :
    tverbergNumber r d ≤ (2 * r - 6) * (d + 1) := by
  obtain ⟨p, hp, hrp, hpmax⟩ := exists_prime_ge_and_le_two_mul_sub_five hr
  have hpm : p - 1 ≤ 2 * r - 6 := by omega
  have hrm : r - 1 ≤ 2 * r - 6 := by omega
  calc
    tverbergNumber r d ≤ (p - 1) * d + r - 1 :=
      tverbergNumber_le_of_le_isPrimePow (by omega) hp.isPrimePow hrp
    _ = (p - 1) * d + (r - 1) := by omega
    _ ≤ (2 * r - 6) * d + (2 * r - 6) :=
      Nat.add_le_add (Nat.mul_le_mul_right d hpm) hrm
    _ = (2 * r - 6) * (d + 1) := by ring

/-- The asymptotic upper bound after Theorem 5.1. The threshold depends only
on `ε`, and the estimate holds simultaneously in every dimension. -/
theorem eventually_tverbergNumber_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ d : ℕ,
      (tverbergNumber r d : ℝ) ≤ (1 + ε) * r * (d + 1) := by
  have hprime :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop).eventually
      (Nat.eventually_exists_prime_mem_Ioc hε)
  filter_upwards [hprime, eventually_ge_atTop 1] with r hp hr
  obtain ⟨p, hp, hlo, hhi⟩ := hp
  have hrp : r ≤ p := by exact_mod_cast hlo.le
  intro d
  have hN : tverbergNumber r d ≤ p * (d + 1) := by
    calc
      tverbergNumber r d ≤ (p - 1) * d + r - 1 :=
        tverbergNumber_le_of_le_isPrimePow hr hp.isPrimePow hrp
      _ ≤ p * d + p := by
        have hmul := Nat.mul_le_mul_right d (Nat.sub_le p 1)
        omega
      _ = p * (d + 1) := by ring
  calc
    (tverbergNumber r d : ℝ) ≤ (p : ℝ) * (d + 1) := by exact_mod_cast hN
    _ ≤ (1 + ε) * r * (d + 1) :=
      mul_le_mul_of_nonneg_right hhi (by positivity)

end TverbergViaConstraints
