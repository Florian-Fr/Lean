module

public import TopComb.CliquePersistence.Powers
public import TopComb.CliquePersistence.Dense

/-!
# The upper bound for maximal persistence

With high probability there is no homology up to `n^(-1/k-t)`. At the `k` times with
exponents `-i(1/(k(k+1))-t)`, for `1 ≤ i ≤ k`, homology also vanishes with high probability.
Every interval of larger ratio would contain a vanishing time.
-/

@[expose] public section

noncomputable section

namespace TopComb.CliquePersistence

open RandomGraph SetChain Finset Filter

/-- The upper bound in Theorem 4.1 of arXiv:2209.05713, with the exponent `1/(k(k+1))` of the
logarithmic form. The test times form a geometric progression, so this controls all pairs of times
on the same sample. -/
theorem highProb_upper {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    HighProb fun n ω => maximalPersistence ℚ k ω ≤ (n : ℝ) ^ (exponent k + ε) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨t, ht, ht'⟩ := exists_between
    (lt_min (exponent_pos hk) (div_pos hε (by positivity : 0 < (k : ℝ) + 1)))
  let a := 1 / (k : ℝ) + t
  let s := exponent k - t
  have hs : 0 < s := sub_pos.mpr (lt_min_iff.mp ht').1
  have he : 1 < a * k := by
    rw [show a * k = 1 + t * k by unfold a; rw [add_mul, div_mul_cancel₀ _ hk'.ne']]
    exact lt_add_of_pos_right _ (by positivity)
  have hl : HighProb fun n ω => ∀ i < k,
      HZero ℚ (cliqueFaces (graphAt ω (pw ((i + 1) * s) n)) univ) k := by
    refine HighProb.forall_lt (R := fun i n ω =>
      HZero ℚ (cliqueFaces (graphAt ω (pw ((i + 1) * s) n)) univ) k) k fun i hi => ?_
    refine HighProb.of_whp (whp_dense_vanishing hk (by positivity) ?_)
    have hi' : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    apply (lt_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mp
    calc ((i : ℝ) + 1) * s ≤ (k : ℝ) * s := mul_le_mul_of_nonneg_right hi' hs.le
      _ < (k : ℝ) * exponent k := mul_lt_mul_of_pos_left (sub_lt_self _ ht) hk'
      _ = _ := by rw [mul_comm, exponent_mul hk]
  have hB : a - k * s ≤ exponent k + ε := by
    have h := (lt_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mp (lt_min_iff.mp ht').2
    unfold a s
    linarith [exponent_eq hk, exponent_mul hk]
  refine ((highProb_early ℚ hk he).and hl).mono ?_
  filter_upwards [eventually_ge_atTop 1] with n hn ω h
  exact grid_bound hn (by unfold a; positivity) hs.le
    (by unfold s; linarith) hB h.1 h.2

end TopComb.CliquePersistence
