module

public import TopComb.Convex.WeightedVariance

@[expose] public section

/-! Paper-facing names for the shared finite weighted-variance lemmas. -/

namespace OptimalBrouwer

export TopComb.Convex (
  weighted_sq_norm_sub
  weighted_variance
  weighted_parallel_axis
  weighted_pairwise_sq_dist
  weighted_variance_le_diameter
  inv_le_sum_sq_of_card_le
)

end OptimalBrouwer
