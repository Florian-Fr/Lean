module

public import TopComb.MetricThickening.CriticalSphere.RationalLowDegreeProducts
public import MetricReconstruction.RotationQuotientRationalFour

@[expose] public section

/-!
# Rational cup products of primitive classes

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/RationalLowDegreeProducts.lean`), where they are also
used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- A positive degree is primitive when each mixed field Künneth summand vanishes. -/
alias pull_mul_eq_projection_sum_of_noMixed :=
  TopComb.CriticalSphere.pull_mul_eq_projection_sum_of_noMixed
/-- The cup product of nonzero primitive classes in two distinct degrees is not primitive. -/
alias cup_not_primitive_of_primitive := TopComb.CriticalSphere.cup_not_primitive_of_primitive
/-- The cup product of nonzero primitive classes in two distinct degrees is nonzero. -/
alias cup_ne_zero_of_primitive := TopComb.CriticalSphere.cup_ne_zero_of_primitive
/-- The Betti number in the sum of two distinct positive primitive degrees is
positive when the two individual Betti numbers are positive. -/
alias finrank_fieldHomology_add_pos_of_unital_mul :=
  TopComb.CriticalSphere.finrank_fieldHomology_add_pos_of_unital_mul
/-- A nonzero primitive class in a positive even degree has nonzero square. -/
alias cup_square_ne_zero_of_even_primitive :=
  TopComb.CriticalSphere.cup_square_ne_zero_of_even_primitive
/-- A nonzero primitive class in a positive even degree has nonzero cube. -/
alias cup_cube_ne_zero_of_even_primitive :=
  TopComb.CriticalSphere.cup_cube_ne_zero_of_even_primitive
/-- A positive even primitive degree vanishes if either twice or three times
that degree has zero rational Betti number. -/
alias finrank_fieldHomology_eq_zero_of_even_unital_mul :=
  TopComb.CriticalSphere.finrank_fieldHomology_eq_zero_of_even_unital_mul
/-- For a unital multiplication with `b₀ = 1` and `b₁ = b₂ = b₄ = 0`,
nonzero third and fifth rational homology imply nonzero eighth rational homology. -/
alias finrank_fieldHomology_eight_pos_of_unital_mul :=
  TopComb.CriticalSphere.finrank_fieldHomology_eight_pos_of_unital_mul

end MetricReconstruction
