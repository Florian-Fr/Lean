module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientThirdCore
public import MetricReconstruction.RotationQuotientGroupHomology
public import MetricReconstruction.RotationQuotientIntegralRank

@[expose] public section

/-!
# Third integral homology of the simplex rotation quotient

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/RotationQuotientThirdCore.lean`), where they are also
used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The third integral homology of the simplex rotation quotient. -/
alias rotationQuotientThirdHomology := TopComb.CriticalSphere.rotationQuotientThirdHomology
/-- In sphere dimensions at least four the rotation quotient has third integral homology
of rank one. -/
alias finrank_rotationQuotientThirdIntegralHomology :=
  TopComb.CriticalSphere.finrank_rotationQuotientThirdIntegralHomology
/-- At the degree one above the connectivity of the total space of a regular cover,
the classifying-space comparison is surjective on homology. -/
alias exists_quotientHomology_surjection_groupHomology :=
  TopComb.CriticalSphere.exists_quotientHomology_surjection_groupHomology
/-- The third integral homology surjects onto the third group homology of the
opposite binary simplex group. -/
alias exists_rotationQuotientThirdHomology_surjection_binaryGroup :=
  TopComb.CriticalSphere.exists_rotationQuotientThirdHomology_surjection_binaryGroup

end MetricReconstruction
