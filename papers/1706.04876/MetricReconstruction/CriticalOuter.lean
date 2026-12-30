module

public import TopComb.MetricThickening.CriticalSphere.CriticalOuter
public import MetricReconstruction.CriticalDisks

@[expose] public section

/-!
# Retraction of the superlevel set of the barycenter norm

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/CriticalOuter.lean`), where they are also used for
arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The superlevel set complementary to the interiors of the small regular simplex disks. -/
@[reducible] alias criticalOuterLaws := TopComb.CriticalSphere.criticalOuterLaws
alias sphereMean_dirac := TopComb.CriticalSphere.sphereMean_dirac
alias norm_le_norm_sphereMean_mix_of_inner :=
  TopComb.CriticalSphere.norm_le_norm_sphereMean_mix_of_inner
alias norm_sq_le_inner_dirac_normalize := TopComb.CriticalSphere.norm_sq_le_inner_dirac_normalize
/-- The reweighting homotopy restricts to the superlevel set. -/
@[reducible] alias criticalOuterHomotopyEquiv := TopComb.CriticalSphere.criticalOuterHomotopyEquiv
alias criticalOuterHomotopyEquiv_apply := TopComb.CriticalSphere.criticalOuterHomotopyEquiv_apply

end MetricReconstruction
