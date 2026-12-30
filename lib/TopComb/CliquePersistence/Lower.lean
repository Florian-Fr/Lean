module

public import TopComb.CliquePersistence.Powers
public import TopComb.CliquePersistence.TwoTimes

/-!
# The lower bound for maximal persistence

An early cross-polytope cycle survives to a time whose ratio to the early time is at least
`n^(1/(k(k+1)) - ε)`. The construction works over an arbitrary field.
-/

@[expose] public section

noncomputable section

namespace TopComb.CliquePersistence

open RandomGraph Filter Topology

/-- The lower bound in Theorem 4.1 of arXiv:2209.05713 over any coefficient field, with the exponent
`1/(k(k+1))` of the logarithmic form. -/
theorem highProb_lower (K : Type) [Field K] {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    HighProb fun n ω => (n : ℝ) ^ (exponent k - ε) ≤ maximalPersistence K k ω := by
  obtain ⟨α, β, hb, hba, hlo, hhi, hi, ho, he⟩ := exists_lower_exponents hk hε
  have hc := highProb_persists K hb hba hlo hhi hi ho
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine (hc.and (highProb_early K hk (α := 2) (by linarith))).mono ?_
  filter_upwards [eventually_ge_atTop 1] with n hn ω h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha := hb.trans hba
  have hpq : pw α n ≤ pw β n := by
    change (pw α n : ℝ) ≤ (pw β n : ℝ)
    rw [pw_coe ha hn, pw_coe hb hn]
    exact Real.rpow_le_rpow_of_exponent_le hn' (neg_le_neg hba)
  have hbound := bddAbove_ratios (pw_pos (by norm_num : (0 : ℝ) ≤ 2) hn) h.2
  have hl := le_maximalPersistence (pw_pos ha hn) hpq h.1 hbound
  rw [pw_ratio ha hb hn] at hl
  exact (Real.rpow_le_rpow_of_exponent_le hn' he).trans hl

end TopComb.CliquePersistence
