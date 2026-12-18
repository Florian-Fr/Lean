module

public import TopComb.Cohomology.Grassmann.ModTwoAlternant
import Mathlib.Algebra.MvPolynomial.Coeff

public section

/-!
# The regular rank-three lower bound in the mod-two alternant quotient

Write `m = 2^s`. Multiplying the staircase alternant by the sum of the roots to power
`2m - 1` leaves the coefficient of exponents `(m + 1, m, 1)` equal to one. The identity
`Δ₃ = e₁ e₂ + e₃` reduces this calculation modulo the truncation at `m + 2` to a single
coefficient in a Frobenius expansion.
-/

noncomputable section

namespace TopComb.Geometry.ModTwoAlternant

open MvPolynomial Finset TauCeti

local notation "x" => (X 0 : Roots 3)
local notation "y" => (X 1 : Roots 3)
local notation "z" => (X 2 : Roots 3)
local notation "S" => (∑ i, (X i : Roots 3))

private lemma staircase_three_eq :
    alternant (Fin 3) (ZMod 2) (fun i => 3 - 1 - i) =
      S * (x * y + x * z + y * z) + x * y * z := by
  rw [alternant_def, Matrix.det_fin_three, Fin.sum_univ_three]
  norm_num [CharTwo.sub_eq_add]
  have h : x * y * z + x * y * z = 0 := CharTwo.add_self_eq_zero _
  linear_combination -2 * h

private lemma coeff_pure (n : ℕ) :
    (S ^ n).coeff (Finsupp.single 1 n) = 1 := by
  rw [coeff_sum_X_pow_of_fintype, Finsupp.sum_single_index rfl,
      Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _),
      Finsupp.single_eq_pi_single, Nat.multinomial_single]
  simp

private lemma coeff_mixed (s : ℕ) :
    (S ^ (2 ^ (s + 1) - 1)).coeff
      (Finsupp.single 0 (2 ^ s) + Finsupp.single 1 (2 ^ s - 1)) = 1 := by
  have hp : 0 < 2 ^ s := pow_pos (by decide) _
  let d : Fin 3 →₀ ℕ := Finsupp.single 0 (2 ^ s) + Finsupp.single 1 (2 ^ s - 1)
  have he : 2 ^ (s + 1) - 1 = 2 ^ s + (2 ^ s - 1) := by rw [pow_succ]; omega
  change (S ^ _).coeff d = 1
  rw [he, pow_add, sum_pow_char_pow (p := 2), sum_mul, coeff_sum, Finset.sum_eq_single 0]
  · rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul, coeff_pure]
  · intro j _ hj
    have hlt : ¬ Finsupp.single j (2 ^ s) ≤ d := by
      rw [Finsupp.single_le_iff]
      fin_cases j <;> simp [d] at hj ⊢
    rw [X_pow_eq_monomial, coeff_monomial_mul', ite_eq_right hlt]
  · simp

/-- In rank three the power just below the next power of two survives whenever
`2^s + 2 ≤ n` and `s ≥ 2`. -/
theorem sum_X_pow_notMem_annihilator_three_regular (n s : ℕ) (hs : 2 ≤ s)
    (hn : 2 ^ s + 2 ≤ n) :
    S ^ (2 ^ (s + 1) - 1) ∉ annihilator 3 n := by
  intro h
  have hm := mem_annihilator.mp h
  have ht : truncation 3 n ≤ truncation 3 (2 ^ s + 2) := by
    intro f hf
    refine mem_truncation.mpr fun d hd => ?_
    obtain ⟨i, hi⟩ := mem_truncation.mp hf d hd
    exact ⟨i, hn.trans hi⟩
  have hm' := ht hm
  have hp : 4 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have hbound : 2 ^ s + 2 ≤ 2 ^ (s + 1) := by rw [pow_succ]; omega
  rw [staircase_three_eq, mul_add, ← mul_assoc, ← pow_succ,
    Nat.sub_add_cancel Nat.one_le_two_pow] at hm'
  have htr := sum_X_pow_mem_truncation 3 (2 ^ s + 2) (s + 1) hbound
  have hz := (Ideal.add_mem_iff_right _ (Ideal.mul_mem_right _ _ htr)).mp hm'
  let d : Fin 3 →₀ ℕ := Finsupp.single 0 (2 ^ s) + Finsupp.single 1 (2 ^ s - 1) +
    Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  have hc : (S ^ (2 ^ (s + 1) - 1) * (x * y * z)).coeff d = 1 := by
    unfold d
    rw [← mul_assoc, ← mul_assoc, coeff_mul_X, coeff_mul_X, coeff_mul_X, coeff_mixed]
  obtain ⟨i, hi⟩ := mem_truncation.mp hz d (mem_support_iff.mpr (by rw [hc]; exact one_ne_zero))
  fin_cases i <;> simp [d] at hi
  omega

end TopComb.Geometry.ModTwoAlternant
