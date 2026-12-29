module

public import TopComb.KSets.LevelBounds
public import TopComb.KSets.MomentCurveLevels

/-!
# Chapter 11: Many k-facets in every dimension

J. Matoušek, *Lectures on Discrete Geometry*, Section 11.1, p. 267.

The number `maxKFacets d n k` is `KFAC_d(n, k)`, the largest number of `k`-facets of `n` points in
general position in `ℝ^d`.
-/

public section

open TopComb.KSets
open scoped Nat

namespace LecturesOnDiscreteGeometry

/-- **The lower bound for the number of `k`-facets** (p. 267). For `d ≥ 1`, `k ≤ n / 2` and
`k ≤ n - d` it is `KFAC_d(n, k) ≥ c n ^ ⌊d/2⌋ (k + 1) ^ (⌈d/2⌉ - 1)`, with the constant
`c = 1 / ((2 d) ^ ⌊d/2⌋ ⌊d/2⌋! (⌈d/2⌉ - 1)!)`. Together with the upper bound, which has one more
factor `k + 1`, this determines `KFAC_d(n, k)` up to a constant multiple of `k + 1`. -/
theorem page_267_lower_bound {d n k : ℕ} (hd : 1 ≤ d) (hk : k + d ≤ n) (hkn : 2 * k ≤ n) :
    n ^ (d / 2) * (k + 1) ^ ((d + 1) / 2 - 1) ≤
      (2 * d) ^ (d / 2) * (d / 2)! * ((d + 1) / 2 - 1)! * maxKFacets d n k ∧
    maxKFacets d n k ≤ 12 * (n ^ (d / 2) * (k + 1) ^ ((d + 1) / 2 - 1)) * (k + 1) := by
  refine ⟨pow_mul_pow_le_mul_maxKFacets hd hk hkn, (maxKFacets_le_pow d n k).trans_eq ?_⟩
  rw [show d - d / 2 = (d + 1) / 2 - 1 + 1 by omega, pow_succ]
  ring

/-- **The condition `k ≤ n - d`** (p. 267). There are no `k`-facets for `k > n - d`. If `n < 2 d`,
then this occurs for some `k ≤ n / 2`, for example for `d = n = 3` and `k = 1`. -/
theorem page_267_condition :
    (∀ d n k : ℕ, n < k + d → maxKFacets d n k = 0) ∧ maxKFacets 3 3 1 = 0 :=
  ⟨fun _ _ _ h => maxKFacets_eq_zero h, maxKFacets_eq_zero (by norm_num)⟩

end LecturesOnDiscreteGeometry
