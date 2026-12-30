module

public import TopComb.MetricThickening.CriticalSphere.CriticalDisks
public import MetricReconstruction.CriticalMean

@[expose] public section

/-!
# Regular simplex disks in the critical thickening

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/CriticalDisks.lean`), where they are also used for
arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- The closed thickening at the regular simplex scale. -/
alias CriticalThickening := TopComb.CriticalSphere.CriticalThickening
/-- The simplex parameter space, represented by its uniform laws. -/
@[reducible] alias zeroMeanLaws := TopComb.CriticalSphere.zeroMeanLaws
alias isRegularSphereSimplex_of_mem_zeroMeanLaws :=
  TopComb.CriticalSphere.isRegularSphereSimplex_of_mem_zeroMeanLaws
/-- The zero-mean laws form a compact subspace of the critical thickening. -/
alias isCompact_zeroMeanLaws := TopComb.CriticalSphere.isCompact_zeroMeanLaws
/-- The scalar products with the vertices recover the weights of a law on a regular simplex. -/
alias weights_of_regular_support := TopComb.CriticalSphere.weights_of_regular_support
alias support_affineIndependent_of_regular :=
  TopComb.CriticalSphere.support_affineIndependent_of_regular
alias eq_of_inner_eq_regular := TopComb.CriticalSphere.eq_of_inner_eq_regular
/-- The closed unit ball used to parameterize every smaller simplex disk. -/
alias CriticalBall := TopComb.CriticalSphere.CriticalBall
/-- The radius of the smaller disk, half the inradius. -/
@[reducible] alias criticalDiskRadius := TopComb.CriticalSphere.criticalDiskRadius
/-- The low-mean closed subset of the critical thickening. -/
@[reducible] alias criticalDiskLaws := TopComb.CriticalSphere.criticalDiskLaws
alias criticalDiskRadius_pos := TopComb.CriticalSphere.criticalDiskRadius_pos
alias criticalDiskRadius_lt_inradius := TopComb.CriticalSphere.criticalDiskRadius_lt_inradius
alias norm_criticalBall_le := TopComb.CriticalSphere.norm_criticalBall_le
/-- Change the uniform law on a simplex to the law with prescribed small mean. -/
@[reducible] alias diskWeight := TopComb.CriticalSphere.diskWeight
alias diskWeight_bounds := TopComb.CriticalSphere.diskWeight_bounds
alias linearExt_diskWeight := TopComb.CriticalSphere.linearExt_diskWeight
/-- The unscaled disk chart, with its image in the ambient critical thickening. -/
@[reducible] alias diskChart := TopComb.CriticalSphere.diskChart
alias diskChart_weights := TopComb.CriticalSphere.diskChart_weights
alias diskChart_support := TopComb.CriticalSphere.diskChart_support
alias sphereMean_diskChart := TopComb.CriticalSphere.sphereMean_diskChart
alias continuous_diskChart := TopComb.CriticalSphere.continuous_diskChart
/-- The uniform law on a full regular simplex. -/
@[reducible] alias regularUniformLawOfFace := TopComb.CriticalSphere.regularUniformLawOfFace
alias weights_regularUniformLawOfFace := TopComb.CriticalSphere.weights_regularUniformLawOfFace
alias support_regularUniformLawOfFace := TopComb.CriticalSphere.support_regularUniformLawOfFace
/-- Uniformize a regular simplex law without changing its support. -/
@[reducible] alias regularUniformLaw := TopComb.CriticalSphere.regularUniformLaw
alias support_regularUniformLaw := TopComb.CriticalSphere.support_regularUniformLaw
alias regular_of_mem_criticalDiskLaws := TopComb.CriticalSphere.regular_of_mem_criticalDiskLaws
alias diskChart_mem := TopComb.CriticalSphere.diskChart_mem
alias diskChart_eq_of_mean_support_eq := TopComb.CriticalSphere.diskChart_eq_of_mean_support_eq
alias diskChart_injective := TopComb.CriticalSphere.diskChart_injective
alias diskChart_surjective := TopComb.CriticalSphere.diskChart_surjective
/-- A product chart for the family of small regular simplex disks. -/
@[reducible] alias criticalDiskHomeomorph := TopComb.CriticalSphere.criticalDiskHomeomorph
alias criticalDiskHomeomorph_val := TopComb.CriticalSphere.criticalDiskHomeomorph_val

end MetricReconstruction
