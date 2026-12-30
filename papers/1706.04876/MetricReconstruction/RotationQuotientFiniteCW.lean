module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientFiniteCW
public import MetricReconstruction.SimplexModuli

@[expose] public section

/-!
# Finite CW type of the simplex rotation quotient

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/RotationQuotientFiniteCW.lean`), where they are also
used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The simplex rotation quotient has the homotopy type of a finite CW complex. -/
alias finiteCWType_simplexRotationQuotient :=
  TopComb.CriticalSphere.finiteCWType_simplexRotationQuotient
/-- Singular homology of the simplex rotation quotient with integral coefficients
is finitely generated in every degree. -/
alias finite_rotationQuotientIntegralHomology :=
  TopComb.CriticalSphere.finite_rotationQuotientIntegralHomology

end MetricReconstruction
