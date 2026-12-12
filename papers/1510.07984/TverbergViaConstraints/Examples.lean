module

public import TverbergViaConstraints.Results
public import TverbergViaConstraints.Section5

@[expose] public section

/-!
# Concrete consequences

These corollaries combine the paper's smallest counterexample with its
upper-bound and growth theorems. They also check the simplex/target dimension
conventions in a nontrivial instance.
-/

open TopComb

namespace TverbergViaConstraints

/-- The construction and Theorem 5.1 give `101 ≤ N₆(19) ≤ 119`. -/
theorem tverbergNumber_six_nineteen_bounds :
    101 ≤ tverbergNumber 6 19 ∧ tverbergNumber 6 19 ≤ 119 := by
  constructor
  · by_contra h
    have ht : TverbergAt 6 19 100 := tverbergNumber_le_iff.mp (by omega)
    exact (tverbergAt_iff_not_exists_isAlmostEmb.mp ht) counterexample_six_nineteen
  · have hp : Nat.Prime 7 := by norm_num
    simpa using tverbergNumber_le_of_le_isPrimePow (r := 6) (d := 19)
      (by omega) hp.isPrimePow (by omega)

/-- The six-fold excess at dimension 19 is between 1 and 19. -/
theorem beta_six_nineteen_bounds : 1 ≤ beta 6 19 ∧ beta 6 19 ≤ 19 := by
  have hl : (101 : ℤ) ≤ (tverbergNumber 6 19 : ℤ) := by
    exact_mod_cast tverbergNumber_six_nineteen_bounds.1
  have hu : (tverbergNumber 6 19 : ℤ) ≤ 119 := by
    exact_mod_cast tverbergNumber_six_nineteen_bounds.2
  norm_num [beta]
  omega

/-- Along dimensions `20k-1`, the excess is at least `k`. -/
theorem linear_failure_six {k : ℕ} (hk : 1 ≤ k) :
    (k : ℤ) ≤ beta 6 (20 * k - 1) := by
  have h := mul_beta_le (r := 6) (d := 19) hk
  have hbase := mul_le_mul_of_nonneg_left beta_six_nineteen_bounds.1
    (show (0 : ℤ) ≤ k by positivity)
  norm_num at h hbase
  simpa [Nat.mul_comm] using hbase.trans h

end TverbergViaConstraints
