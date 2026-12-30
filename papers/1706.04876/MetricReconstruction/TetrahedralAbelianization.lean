module

public import TopComb.MetricThickening.CriticalSphere.TetrahedralAbelianization

@[expose] public section

/-!
# The abelianization of the binary tetrahedral group

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/TetrahedralAbelianization.lean`), where they are also
used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The commutator subgroup of the binary tetrahedral group is the quaternion subgroup. -/
alias commutator_binaryTetrahedralSubgroup :=
  TopComb.CriticalSphere.commutator_binaryTetrahedralSubgroup
/-- The abelianization of the binary tetrahedral group has order three. -/
alias natCard_abelianization_binaryTetrahedralSubgroup :=
  TopComb.CriticalSphere.natCard_abelianization_binaryTetrahedralSubgroup
/-- The abelianization of the binary tetrahedral group is isomorphic to the cyclic group of
order three. -/
@[reducible] alias binaryTetrahedralAbelianizationMulEquiv :=
  TopComb.CriticalSphere.binaryTetrahedralAbelianizationMulEquiv

end MetricReconstruction
