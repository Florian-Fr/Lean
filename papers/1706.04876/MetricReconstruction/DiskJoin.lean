module

public import TopComb.MetricThickening.CriticalSphere.DiskJoin
public import MetricReconstruction.CriticalDisks

@[expose] public section

/-!
# Attaching a ball times a parameter space along the boundary projection

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/DiskJoin.lean`), where they are also used for
arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

@[reducible] alias sphereToBall := TopComb.CriticalSphere.sphereToBall
alias continuous_sphereToBall := TopComb.CriticalSphere.continuous_sphereToBall
@[reducible] alias sphereProdToBall := TopComb.CriticalSphere.sphereProdToBall
alias isEmbedding_sphereProdToBall := TopComb.CriticalSphere.isEmbedding_sphereProdToBall
alias range_sphereProdToBall := TopComb.CriticalSphere.range_sphereProdToBall
alias hep_sphereProdToBall := TopComb.CriticalSphere.hep_sphereProdToBall
@[reducible] alias polarToBall := TopComb.CriticalSphere.polarToBall
alias polarToBall_surjective := TopComb.CriticalSphere.polarToBall_surjective
alias polarToBall_eq := TopComb.CriticalSphere.polarToBall_eq
/-- The product of the ball with the parameter space maps to the join in polar coordinates. -/
@[reducible] alias ballJoinMap := TopComb.CriticalSphere.ballJoinMap
alias ballJoinMap_polar := TopComb.CriticalSphere.ballJoinMap_polar
alias polarToBall_one := TopComb.CriticalSphere.polarToBall_one
/-- The join is the pushout of the boundary inclusion along the projection to the sphere. -/
alias isPushout_diskJoin := TopComb.CriticalSphere.isPushout_diskJoin

end MetricReconstruction
