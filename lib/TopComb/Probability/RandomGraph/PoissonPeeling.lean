module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import TopComb.Probability.RandomGraph.SubcriticalPeeling

/-!
# Poisson-group witness probabilities

If the number of groups is Poisson with parameter `a`, and each group
independently succeeds with probability `u`, the conditional probability of
failure of all groups given their number `m` is `(1-u)^m`. Integrating this
weight against the actual Poisson measure gives `exp (-a*u)`. Taking `u=q^d`
for a group of `d` children yields the scalar witness recursion.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal Nat

namespace TopComb.RandomGraph

/-- The Poisson average of the conditional probability of no successful groups. -/
theorem integral_poisson_no_success (a : ℝ≥0) (u : ℝ) :
    (∫ m : ℕ, (1 - u) ^ m ∂(poissonMeasure a)) = Real.exp (-(↑a * u)) := by
  rw [integral_poissonMeasure]
  simp only [smul_eq_mul]
  calc
    _ = ∑' m : ℕ, Real.exp (-(a : ℝ)) * (((a : ℝ) * (1 - u)) ^ m / m !) := by
      congr with m
      rw [mul_pow]
      ring
    _ = Real.exp (-(a : ℝ)) * ∑' m : ℕ, ((a : ℝ) * (1 - u)) ^ m / m ! := tsum_mul_left
    _ = Real.exp (-(a : ℝ)) * Real.exp ((a : ℝ) * (1 - u)) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((a : ℝ) * (1 - u))).tsum_eq, exp_eq_exp_ℝ]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The probability-mixture update for the presence of a successful group of
`d` children equals the analytic peeling update. -/
theorem peelingStep_eq_poisson_mixture (d : ℕ) (a : ℝ≥0) (q : ℝ) :
    peelingStep d (a : ℝ) q =
      1 - ∫ m : ℕ, (1 - q ^ d) ^ m ∂(poissonMeasure a) := by
  rw [integral_poisson_no_success, peelingStep]

/-- Recursive Poisson mixture of the conditional failure weights. -/
def poissonPeelingProb (d : ℕ) (a : ℝ≥0) : ℕ → ℝ
  | 0 => 1
  | t + 1 => 1 - ∫ m : ℕ, (1 - poissonPeelingProb d a t ^ d) ^ m ∂(poissonMeasure a)

/-- The iterated Poisson mixture is exactly the scalar peeling recursion. -/
theorem poissonPeelingProb_eq (d : ℕ) (a : ℝ≥0) (t : ℕ) :
    poissonPeelingProb d a t = peelingProb d (a : ℝ) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [poissonPeelingProb, ih, ← peelingStep_eq_poisson_mixture, peelingProb_succ]

/-- The doubly exponential bound for the iterated Poisson mixture. -/
theorem poissonPeelingProb_double_exponential {d : ℕ} {a : ℝ≥0}
    (hd : 2 ≤ d) (ha : (a : ℝ) < peelingThreshold d) :
    ∃ N : ℕ, ∀ t : ℕ, poissonPeelingProb d a (N + t) ≤ (1 / 2 : ℝ) ^ (d ^ t) := by
  simpa only [poissonPeelingProb_eq] using
    peelingProb_double_exponential_of_lt_threshold hd a.coe_nonneg ha

end TopComb.RandomGraph
