module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientIntegralRank
public import MetricReconstruction.RotationQuotientRationalSeven

@[expose] public section

/-!
# Integral ranks in codimension three

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/RotationQuotientIntegralRank.lean`), where they are
also used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The rank of integral singular homology is its rational Betti number. -/
alias finrank_singularHomology_int_eq_rat :=
  TopComb.CriticalSphere.finrank_singularHomology_int_eq_rat
/-- The integral homology of each rotation quotient for the four- through seven-spheres
has rank one in codimension three. -/
alias finrank_rotationQuotientCodimensionThreeIntegralHomology :=
  TopComb.CriticalSphere.finrank_rotationQuotientCodimensionThreeIntegralHomology

end MetricReconstruction
