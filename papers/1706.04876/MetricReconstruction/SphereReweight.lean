module

public import TopComb.MetricThickening.CriticalSphere.SphereReweight
public import MetricReconstruction.Circle
public import MetricReconstruction.Reweight

@[expose] public section

/-!
# The normalized barycenter homotopy for spherical thickenings

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/SphereReweight.lean`), where they are also used for
arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

alias continuous_sphereMean := TopComb.CriticalSphere.continuous_sphereMean
/-- The weight assigned to an atom before normalizing the reweighted law. -/
@[reducible] alias hemisphereWeight := TopComb.CriticalSphere.hemisphereWeight
alias hemisphereWeight_nonneg := TopComb.CriticalSphere.hemisphereWeight_nonneg
alias hemisphereWeight_le := TopComb.CriticalSphere.hemisphereWeight_le
alias abs_hemisphereWeight_sub_le := TopComb.CriticalSphere.abs_hemisphereWeight_sub_le
alias hemisphere_normalizer_pos := TopComb.CriticalSphere.hemisphere_normalizer_pos
/-- Reweight by the positive part of the inner product with the mean. -/
@[reducible] alias hemisphereReweight := TopComb.CriticalSphere.hemisphereReweight
alias continuous_hemisphereReweight := TopComb.CriticalSphere.continuous_hemisphereReweight
alias hemisphereReweight_support_subset := TopComb.CriticalSphere.hemisphereReweight_support_subset
alias inner_pos_of_mem_hemisphereReweight :=
  TopComb.CriticalSphere.inner_pos_of_mem_hemisphereReweight
alias dist_normalize_le_of_mem_hemisphereReweight :=
  TopComb.CriticalSphere.dist_normalize_le_of_mem_hemisphereReweight
/-- Concatenate the support reweighting and the segment to the normalized original mean. -/
@[reducible] alias hemisphereHomotopyEquiv := TopComb.CriticalSphere.hemisphereHomotopyEquiv
alias hemisphereReweight_union_dist_le := TopComb.CriticalSphere.hemisphereReweight_union_dist_le
/-- Proposition 5.3 for the closed thickening below the regular-simplex angle. -/
alias proposition_5_3_subcritical_le := TopComb.CriticalSphere.proposition_5_3_subcritical_le
/-- Proposition 5.3 for the open thickening through the regular-simplex angle. -/
alias proposition_5_3_through_critical_lt :=
  TopComb.CriticalSphere.proposition_5_3_through_critical_lt

end MetricReconstruction
