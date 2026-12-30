module

public import TopComb.MetricThickening.CriticalSphere.CriticalJoin
public import MetricReconstruction.CriticalOuter
public import MetricReconstruction.DiskJoin
public import MetricReconstruction.SphereChordal

@[expose] public section

/-!
# The homotopy type of the critical thickening as a join

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/CriticalJoin.lean`), where they are also used for
arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The critical thickening is obtained by attaching the smaller simplex disks to the
superlevel set of the barycenter norm. -/
@[reducible] alias criticalJoinEquiv := TopComb.CriticalSphere.criticalJoinEquiv
/-- The chordal critical thickening has the same join model. -/
@[reducible] alias criticalChordalJoinEquiv := TopComb.CriticalSphere.criticalChordalJoinEquiv
alias SphereAmbient := TopComb.CriticalSphere.SphereAmbient
@[reducible] alias referenceSimplexVertex := TopComb.CriticalSphere.referenceSimplexVertex
alias referenceSimplexVertex_injective := TopComb.CriticalSphere.referenceSimplexVertex_injective
@[reducible] alias referenceSimplex := TopComb.CriticalSphere.referenceSimplex
alias isRegular_referenceSimplex := TopComb.CriticalSphere.isRegular_referenceSimplex
alias referenceSimplex_mem := TopComb.CriticalSphere.referenceSimplex_mem
/-- The point of the simplex parameter space coming from the reference simplex. -/
@[reducible] alias referenceUniformLaw := TopComb.CriticalSphere.referenceUniformLaw
/-- The angular critical thickening is homotopy equivalent to the join with the space of
uniform laws on regular simplices. -/
@[reducible] alias theorem_5_4_geodesic_moduli := TopComb.CriticalSphere.theorem_5_4_geodesic_moduli
/-- The chordal critical thickening is homotopy equivalent to the same join. -/
@[reducible] alias theorem_5_4_chordal_moduli := TopComb.CriticalSphere.theorem_5_4_chordal_moduli

end MetricReconstruction
