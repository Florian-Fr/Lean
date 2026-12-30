module

public import TopComb.MetricThickening.CriticalSphere.SimplexModuli
public import MetricReconstruction.SimplexRotations

@[expose] public section

/-!
# The simplex parameter space as a homogeneous space

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/SimplexModuli.lean`), where they are also used for
arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

@[reducible] alias RegularFrame.rotationToOrthogonal :=
  TopComb.CriticalSphere.RegularFrame.rotationToOrthogonal
@[reducible] alias RegularFrame.rotationIsometry :=
  TopComb.CriticalSphere.RegularFrame.rotationIsometry
@[reducible] alias RegularFrame.rotatePoint := TopComb.CriticalSphere.RegularFrame.rotatePoint
alias RegularFrame.coe_rotatePoint := TopComb.CriticalSphere.RegularFrame.coe_rotatePoint
alias RegularFrame.rotatePoint_mul := TopComb.CriticalSphere.RegularFrame.rotatePoint_mul
alias RegularFrame.rotatePoint_one := TopComb.CriticalSphere.RegularFrame.rotatePoint_one
alias RegularFrame.continuous_rotatePoint_fixed :=
  TopComb.CriticalSphere.RegularFrame.continuous_rotatePoint_fixed
alias RegularFrame.sphereMean_rotatePoint :=
  TopComb.CriticalSphere.RegularFrame.sphereMean_rotatePoint
/-- A rotation maps uniform regular simplex laws to uniform regular simplex laws. -/
@[reducible] alias RegularFrame.rotateLaw := TopComb.CriticalSphere.RegularFrame.rotateLaw
alias RegularFrame.rotateLaw_mul := TopComb.CriticalSphere.RegularFrame.rotateLaw_mul
alias RegularFrame.rotateLaw_one := TopComb.CriticalSphere.RegularFrame.rotateLaw_one
alias RegularFrame.continuous_rotateLaw_fixed :=
  TopComb.CriticalSphere.RegularFrame.continuous_rotateLaw_fixed
/-- A zero-mean law is determined by its simplex support. -/
alias RegularFrame.zeroMean_eq_of_support_eq :=
  TopComb.CriticalSphere.RegularFrame.zeroMean_eq_of_support_eq
alias RegularFrame.support_rotateLaw := TopComb.CriticalSphere.RegularFrame.support_rotateLaw
/-- An enumeration of the support of a zero-mean law at the critical radius. -/
@[reducible] alias RegularFrame.lawLabel := TopComb.CriticalSphere.RegularFrame.lawLabel
alias RegularFrame.image_lawLabel := TopComb.CriticalSphere.RegularFrame.image_lawLabel
/-- Label any regular simplex by enumerating the support of its uniform law. -/
@[reducible] alias RegularFrame.frameOfLaw := TopComb.CriticalSphere.RegularFrame.frameOfLaw
alias RegularFrame.image_frameOfLaw := TopComb.CriticalSphere.RegularFrame.image_frameOfLaw
/-- Every full regular simplex is the rotation of the reference simplex. -/
alias RegularFrame.rotateLaw_reference_surjective :=
  TopComb.CriticalSphere.RegularFrame.rotateLaw_reference_surjective
alias RegularFrame.mem_simplexRotationGroup_iff :=
  TopComb.CriticalSphere.RegularFrame.mem_simplexRotationGroup_iff
alias RegularFrame.rotationOrbit_eq_iff := TopComb.CriticalSphere.RegularFrame.rotationOrbit_eq_iff
alias RegularFrame.compactSpace_rotation :=
  TopComb.CriticalSphere.RegularFrame.compactSpace_rotation
/-- (SO(n+1)/A_{n+2}), with the alternating group embedded by its action on the reference
simplex. -/
alias RegularFrame.SimplexRotationQuotient :=
  TopComb.CriticalSphere.RegularFrame.SimplexRotationQuotient
/-- The rotation quotient parameterizes the uniform laws on inscribed regular simplices. -/
@[reducible] alias RegularFrame.simplexModuliHomeomorph :=
  TopComb.CriticalSphere.RegularFrame.simplexModuliHomeomorph

end MetricReconstruction
