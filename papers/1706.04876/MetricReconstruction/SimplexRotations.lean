module

public import TopComb.MetricThickening.CriticalSphere.SimplexRotations
public import MetricReconstruction.SimplexFrames

@[expose] public section

/-!
# The special orthogonal group and the alternating permutations of a regular simplex

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/SimplexRotations.lean`), where they are also used for
arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

alias RegularFrame.frameMap_ext := TopComb.CriticalSphere.RegularFrame.frameMap_ext
/-- The isometry that takes each labeled vertex to its prescribed partner. -/
@[reducible] alias RegularFrame.frameIsometry := TopComb.CriticalSphere.RegularFrame.frameIsometry
alias RegularFrame.Rotation := TopComb.CriticalSphere.RegularFrame.Rotation
@[reducible] alias RegularFrame.frameMatrix := TopComb.CriticalSphere.RegularFrame.frameMatrix
alias RegularFrame.toEuclideanLin_frameMatrix :=
  TopComb.CriticalSphere.RegularFrame.toEuclideanLin_frameMatrix
alias RegularFrame.frameMatrix_mem_orthogonal :=
  TopComb.CriticalSphere.RegularFrame.frameMatrix_mem_orthogonal
alias RegularFrame.det_frameMatrix := TopComb.CriticalSphere.RegularFrame.det_frameMatrix
alias RegularFrame.det_frameMatrix_eq := TopComb.CriticalSphere.RegularFrame.det_frameMatrix_eq
alias RegularFrame.toEuclideanLin_mul := TopComb.CriticalSphere.RegularFrame.toEuclideanLin_mul
alias RegularFrame.frameMatrix_mul := TopComb.CriticalSphere.RegularFrame.frameMatrix_mul
alias RegularFrame.frameMatrix_one := TopComb.CriticalSphere.RegularFrame.frameMatrix_one
/-- The alternating group acts by rotations on the reference simplex. -/
@[reducible] alias RegularFrame.alternatingRotation :=
  TopComb.CriticalSphere.RegularFrame.alternatingRotation
/-- The subgroup of rotations that permute the vertices of the reference simplex. -/
@[reducible] alias RegularFrame.simplexRotationGroup :=
  TopComb.CriticalSphere.RegularFrame.simplexRotationGroup
alias RegularFrame.alternatingRotation_injective :=
  TopComb.CriticalSphere.RegularFrame.alternatingRotation_injective

end MetricReconstruction
