module

public import TopComb.CliquePersistence.Diagram
public import TopComb.CliquePersistence.Lower
public import TopComb.CliquePersistence.Upper

/-!
# Maximal persistence in random clique complexes

Theorem 4.1 of A. Ababneh and M. Kahle, arXiv:2209.05713. The maximal multiplicative
persistence in rational homology has exponent `1/(k(k+1))` in every fixed degree `k ≥ 1`.
The two-sided power bounds imply convergence in probability on the logarithmic scale.
-/

@[expose] public section

noncomputable section

namespace TopComb.CliquePersistence

open Filter Topology

variable {k : ℕ} {ε : ℝ}

/-- Theorem 4.1 of arXiv:2209.05713, in the two-sided power form. The exponent is `1/(k(k+1))`,
as in the abstract and in the logarithmic form; the displayed power bounds print it with a minus
sign. -/
theorem maximalPersistence_bounds (hk : 1 ≤ k) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (law n).real
      {ω | (n : ℝ) ^ (exponent k - ε) ≤ maximalPersistence ℚ k ω ∧
        maximalPersistence ℚ k ω ≤ (n : ℝ) ^ (exponent k + ε)}) atTop (𝓝 1) :=
  ((highProb_lower ℚ hk hε).and (highProb_upper hk hε)).prob_tendsto_one

/-- Theorem 4.1 of arXiv:2209.05713, in the form of convergence in probability of
`log Mₖ(n) / log n` to `1/(k(k+1))`. Each sample size carries its own product law. -/
theorem log_maximalPersistence_tendsto (hk : 1 ≤ k) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (law n).real
      {ω | ε ≤ |Real.log (maximalPersistence ℚ k ω) / Real.log n - exponent k|})
      atTop (𝓝 0) := by
  have h := (highProb_lower ℚ hk (half_pos hε)).and (highProb_upper hk (half_pos hε))
  have h' : HighProb fun n ω =>
      |Real.log (maximalPersistence ℚ k ω) / Real.log n - exponent k| < ε := by
    refine h.mono ?_
    filter_upwards [eventually_gt_atTop 1] with n hn ω hω
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn'
    have hm := Real.rpow_pos_of_pos hn0 (exponent k - ε / 2)
    have hlo := Real.log_le_log hm hω.1
    have hhi := Real.log_le_log (hm.trans_le hω.1) hω.2
    rw [Real.log_rpow hn0] at hlo hhi
    have hl := (le_div_iff₀ (Real.log_pos hn')).mpr hlo
    have hu := (div_le_iff₀ (Real.log_pos hn')).mpr hhi
    rw [abs_lt]
    constructor <;> linarith
  simpa [HighProb] using h'

end TopComb.CliquePersistence
