module

public import Youden.GaussianBlocks
public import Youden.DavidCompressed
public import Youden.DavidRadial

/-! # Probability that a specified block lies below the Gaussian sample mean -/

@[expose] public section

noncomputable section

namespace Youden

open MeasureTheory Real

/-- The expected number of choices of the `k` unrestricted indices. All other
observations must fall strictly below the mean. -/
theorem fixedBlock_eq_prefactor_mul_simplex (d : ℕ) {k : ℕ} (hk : 0 < k) :
    ((d+1+k).choose k : ℝ) * (gaussSamples (d+1+k)).real
      {z | ∀ i : Fin (d+1), z (Fin.castAdd k i) < (∑ j, z j) / ((d+1+k:ℕ):ℝ)} =
      davidFixedPrefactor (d+1+k) k * simplexKernelExpectation k d := by
  rw [Measure.real, block_below_eq (d+1) k, compressed_lower_eq_orthant (d+1) k hk,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    orthantIntegral_eq_simplex d (k := (k:ℝ)) (by positivity), davidFixedPrefactor_eq_product d hk]
  ring

end Youden
