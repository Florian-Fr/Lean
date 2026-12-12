module

public import TopComb.Rips.Critical.CircleUpper
public import TopComb.Rips.Critical.SimplexThreshold
public import TopComb.Rips.Critical.ModulusBounds
public import TopComb.Rips.Critical.ProjectivePacking

@[expose] public section

/-!
# The critical scales of Definition 1.1, Theorems 1.3, 5.1, 5.2 and 7.9, Remark 5.6, Lemma 7.10

The critical scale `c_{n,k}` (`TopComb.Rips.cnk`, Definition 1.1), the modulus of discontinuity
(`TopComb.Rips.modDisc`) and the results of the paper about them listed below are proved in the
library `TopComb` (`lib/TopComb/Rips/Critical/`), where the Catalogue of Topological Bounds uses
them. This module restates them under the names of this package.
-/

namespace GHSpheres

/-- Theorem 5.1: both circle critical scales, `c_{1,2l} = c_{1,2l+1} = 2πl/(2l+1)`. -/
alias thm51 := TopComb.Rips.cnk_circle
/-- Theorem 5.1, odd degree. -/
alias cnk_circle_odd := TopComb.Rips.cnk_circle_odd
/-- Theorem 5.1, even degree. -/
alias cnk_circle_even := TopComb.Rips.cnk_circle_even
/-- Theorem 5.1, the odd-degree lower bound. -/
alias circleRadius_le_cnk_odd := TopComb.Rips.circleRadius_le_cnk_odd
/-- Theorem 5.1, the odd-degree upper bound from finite circle samples. -/
alias cnk_circle_odd_le_circleSample := TopComb.Rips.cnk_circle_odd_le_circleSample
/-- Theorem 5.1, the odd map of small modulus. -/
alias exists_odd_circle_modDisc_le := TopComb.Rips.exists_odd_circle_modDisc_le
/-- Theorem 5.2: both regular simplex thresholds. -/
alias thm52 := TopComb.Rips.cnk_simplex
/-- Theorem 5.2 in degree `n + 2`. -/
alias cnk_succ_succ_eq_simplexAngle := TopComb.Rips.cnk_succ_succ_eq_simplexAngle
/-- `c_{n,k} = 0` exactly when `k ≤ n`. -/
alias cnk_eq_zero_iff := TopComb.Rips.cnk_eq_zero_iff
/-- `c_{0,k} = π` for `k > 0`. -/
alias cnk_zero_target := TopComb.Rips.cnk_zero_target
/-- `c_{n,k} ≤ π` (§5). -/
alias cnk_le_pi := TopComb.Rips.cnk_le_pi
/-- Theorem 1.3. -/
alias cnk_le_modDisc := TopComb.Rips.cnk_le_modDisc
/-- Theorem 7.9, coindex form. -/
alias cnk_le_modDisc_of_coindex := TopComb.Rips.cnk_le_modDisc_of_coindex
/-- Theorem 7.9, connectivity form. -/
alias cnk_le_modDisc_of_connected := TopComb.Rips.cnk_le_modDisc_of_connected
/-- Remark 5.6, projective packing. -/
alias cnk_le_of_packed := TopComb.Rips.cnk_le_of_packed
/-- Remark 5.6: `c_{n,k} < π` for `n ≥ 1`. -/
alias cnk_lt_pi := TopComb.Rips.cnk_lt_pi
/-- Lemma 7.10(1). -/
alias modDiscAt_comp_le := TopComb.Rips.modDiscAt_comp_le
/-- Lemma 7.10(2). -/
alias modDisc_comp_le := TopComb.Rips.modDisc_comp_le

end GHSpheres
