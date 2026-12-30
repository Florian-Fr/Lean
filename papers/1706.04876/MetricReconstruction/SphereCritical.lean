module

public import TopComb.MetricThickening.CriticalSphere.SphereCritical
public import MetricReconstruction.SphereReweight

@[expose] public section

/-!
# Equality at the spherical simplex angle

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/SphereCritical.lean`), where they are also used for
arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The angular diameter of an inscribed regular simplex. -/
@[reducible] alias regularSimplexAngle := TopComb.CriticalSphere.regularSimplexAngle
/-- The vertex set of an inscribed regular simplex of full dimension. -/
@[reducible] alias IsRegularSphereSimplex := TopComb.CriticalSphere.IsRegularSphereSimplex
alias isRegularSphereSimplex_of_zero_mem_convexHull :=
  TopComb.CriticalSphere.isRegularSphereSimplex_of_zero_mem_convexHull
alias sum_eq_zero_of_isRegularSphereSimplex :=
  TopComb.CriticalSphere.sum_eq_zero_of_isRegularSphereSimplex
alias zero_mem_convexHull_of_isRegularSphereSimplex :=
  TopComb.CriticalSphere.zero_mem_convexHull_of_isRegularSphereSimplex
/-- The critical faces whose convex hull misses zero. -/
@[reducible] alias criticalWithoutRegularSimplex :=
  TopComb.CriticalSphere.criticalWithoutRegularSimplex
alias critical_face_iff := TopComb.CriticalSphere.critical_face_iff
/-- The subset removed in the third clause of Proposition 5.3. -/
@[reducible] alias regularSimplexLaws := TopComb.CriticalSphere.regularSimplexLaws
/-- The complex encoding of the critical complement agrees with the complement as a subspace. -/
@[reducible] alias criticalComplementHomeomorph :=
  TopComb.CriticalSphere.criticalComplementHomeomorph
/-- Proposition 5.3 for the critical closed thickening with the open regular simplices removed. -/
alias proposition_5_3_critical := TopComb.CriticalSphere.proposition_5_3_critical

end MetricReconstruction
