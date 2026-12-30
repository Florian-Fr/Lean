module

public import TopComb.MetricThickening.CriticalSphere.TetrahedralFirstHomology
public import MetricReconstruction.TetrahedralAbelianization

@[expose] public section

/-!
# The first homology of the binary tetrahedral spherical space form

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/TetrahedralFirstHomology.lean`), where they are also
used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The spherical space form of the binary tetrahedral group. -/
alias BinaryTetrahedralSpace := TopComb.CriticalSphere.BinaryTetrahedralSpace
/-- The special unitary group of degree two is simply connected. -/
alias simplyConnectedSpace_specialUnitaryGroup_two :=
  TopComb.CriticalSphere.simplyConnectedSpace_specialUnitaryGroup_two
/-- The fundamental group of the binary tetrahedral spherical space form. -/
@[reducible] alias binaryTetrahedralFundamentalGroupMulEquiv :=
  TopComb.CriticalSphere.binaryTetrahedralFundamentalGroupMulEquiv
/-- First integral singular homology of the binary tetrahedral spherical space form. -/
@[reducible] alias binaryTetrahedralFirstHomologyAddEquiv :=
  TopComb.CriticalSphere.binaryTetrahedralFirstHomologyAddEquiv

end MetricReconstruction
