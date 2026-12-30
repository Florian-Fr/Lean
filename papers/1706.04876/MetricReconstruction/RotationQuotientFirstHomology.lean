module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientFirstHomology
public import MetricReconstruction.JoinSphereHomology

@[expose] public section

/-!
# The first integral homology of higher simplex rotation quotients

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/RotationQuotientFirstHomology.lean`), where they are
also used for arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The compact Spin covering written in matrix coordinates. -/
@[reducible] alias spinProjection := TopComb.CriticalSphere.spinProjection
/-- Applying the matrix-to-quadratic-form equivalence recovers the Clifford vector action. -/
alias spinProjection_toSpecialOrthogonal :=
  TopComb.CriticalSphere.spinProjection_toSpecialOrthogonal
/-- The inverse image of the simplex rotation group under the Spin covering. -/
alias SpinSimplexGroup := TopComb.CriticalSphere.SpinSimplexGroup
/-- An even permutation obtained by multiplying two transpositions. -/
@[reducible] alias doubleSwap := TopComb.CriticalSphere.doubleSwap
/-- The Spin covering restricted to the inverse image of the simplex rotation group. -/
@[reducible] alias spinSimplexProjection := TopComb.CriticalSphere.spinSimplexProjection
/-- The restricted Spin projection has the same underlying map as the full projection. -/
alias coe_spinSimplexProjection_apply := TopComb.CriticalSphere.coe_spinSimplexProjection_apply
/-- The compact Spin projection onto the rotation group is surjective. -/
alias spinProjection_surjective := TopComb.CriticalSphere.spinProjection_surjective
/-- Every simplex rotation has a lift to the binary simplex group. -/
alias spinSimplexProjection_surjective := TopComb.CriticalSphere.spinSimplexProjection_surjective
/-- The scalar `-1` in the binary simplex group. -/
@[reducible] alias spinSimplexNegOne := TopComb.CriticalSphere.spinSimplexNegOne
/-- The scalar `-1` of the binary simplex group has square one. -/
alias spinSimplexNegOne_sq := TopComb.CriticalSphere.spinSimplexNegOne_sq
/-- The scalar `-1` of the binary simplex group differs from the identity. -/
alias spinSimplexNegOne_ne_one := TopComb.CriticalSphere.spinSimplexNegOne_ne_one
/-- Every Spin lift of the product of two disjoint vertex transpositions squares to the
nontrivial element of the Spin kernel. -/
alias spinSimplex_sq_of_projection_doubleSwap :=
  TopComb.CriticalSphere.spinSimplex_sq_of_projection_doubleSwap
/-- The kernel of the binary simplex projection consists of the two central lifts
of the identity rotation. -/
alias mem_ker_spinSimplexProjection := TopComb.CriticalSphere.mem_ker_spinSimplexProjection
/-- The binary simplex group is perfect in sphere dimensions at least three. -/
alias commutator_spinSimplexGroup := TopComb.CriticalSphere.commutator_spinSimplexGroup
/-- The binary simplex subgroup of the compact Spin group is finite. -/
alias finite_spinSimplexGroup := TopComb.CriticalSphere.finite_spinSimplexGroup
/-- The Spin group covers the simplex rotation quotient with right deck action by the binary simplex
group. -/
alias spinSimplexQuotientCovering := TopComb.CriticalSphere.spinSimplexQuotientCovering
/-- The simplex rotation quotient has zero first integral homology from dimension three on. -/
alias isZero_rotationQuotientFirstHomology :=
  TopComb.CriticalSphere.isZero_rotationQuotientFirstHomology
/-- If `n ≥ 3`, the integral homology in degree `n + 2` of the geodesic critical thickening of
`Sⁿ` vanishes. -/
alias isZero_criticalGeodesicSphereHomology_shiftedFirst :=
  TopComb.CriticalSphere.isZero_criticalGeodesicSphereHomology_shiftedFirst
/-- If `n ≥ 3`, the integral homology in degree `n + 2` of the chordal critical thickening of
`Sⁿ` vanishes. -/
alias isZero_criticalChordalSphereHomology_shiftedFirst :=
  TopComb.CriticalSphere.isZero_criticalChordalSphereHomology_shiftedFirst

end MetricReconstruction
