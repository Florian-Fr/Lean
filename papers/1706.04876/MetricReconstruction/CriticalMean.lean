module

public import TopComb.MetricThickening.CriticalSphere.CriticalMean
public import MetricReconstruction.SphereCritical

@[expose] public section

/-!
# Bounds on the mean at the critical diameter

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/CriticalMean.lean`), where they are also used for
arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- A point of the convex hull of a spherical set at the critical diameter has norm at least
the regular simplex inradius if the hull misses the origin. -/
alias regular_inradius_le_norm_of_mem_convexHull :=
  TopComb.CriticalSphere.regular_inradius_le_norm_of_mem_convexHull
alias inradius_le_norm_sphereMean_of_not_mem_regularSimplexLaws :=
  TopComb.CriticalSphere.inradius_le_norm_sphereMean_of_not_mem_regularSimplexLaws
alias norm_sq_le_inner_sphereMean_hemisphereReweight :=
  TopComb.CriticalSphere.norm_sq_le_inner_sphereMean_hemisphereReweight

end MetricReconstruction
