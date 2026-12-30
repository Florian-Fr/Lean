module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientHomology
public import MetricReconstruction.JoinSphereHomology

@[expose] public section

/-!
# Homology above the dimension of the simplex rotation quotient

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/RotationQuotientHomology.lean`), where they are also
used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- Charts on the simplex rotation quotient, obtained from its finite covering by `SO(n+1)`. -/
alias rotationQuotientChartedSpace := TopComb.CriticalSphere.rotationQuotientChartedSpace
/-- The integral homology of the simplex rotation quotient vanishes above the dimension of
`SO(n+1)`. -/
alias isZero_rotationQuotientHomology_of_dim_lt :=
  TopComb.CriticalSphere.isZero_rotationQuotientHomology_of_dim_lt
/-- The integral homology of the geodesic critical thickening vanishes above the dimension
of the rotation quotient plus the suspension shift of Remark 5.6. -/
alias isZero_criticalGeodesicSphereHomology_of_dim_lt :=
  TopComb.CriticalSphere.isZero_criticalGeodesicSphereHomology_of_dim_lt
/-- The integral homology of the chordal critical thickening vanishes above the dimension
of the rotation quotient plus the suspension shift of Remark 5.6. -/
alias isZero_criticalChordalSphereHomology_of_dim_lt :=
  TopComb.CriticalSphere.isZero_criticalChordalSphereHomology_of_dim_lt
/-- The quotient projection induces an isomorphism on rational singular homology in
every degree. -/
@[reducible] alias rotationQuotientRationalHomologyIso :=
  TopComb.CriticalSphere.rotationQuotientRationalHomologyIso

end MetricReconstruction
