module

public import TopComb.MetricThickening.CriticalSphere.SimplexFrames
public import MetricReconstruction.CriticalJoin

@[expose] public section

/-!
# Linear isometries between labeled regular simplices

The results are proved in the library `TopComb`
(`lib/TopComb/MetricThickening/CriticalSphere/SimplexFrames.lean`), where they are also used for
arXiv:2612.10355. This module restates them under the names of this package.
-/

namespace MetricReconstruction

/-- A labeling of the vertices of a regular simplex. -/
@[reducible] alias RegularFrame := TopComb.CriticalSphere.RegularFrame
@[reducible] alias RegularFrame.mk := TopComb.CriticalSphere.RegularFrame.mk
alias RegularFrame.vertex := TopComb.CriticalSphere.RegularFrame.vertex
alias RegularFrame.injective_vertex := TopComb.CriticalSphere.RegularFrame.injective_vertex
alias RegularFrame.regular := TopComb.CriticalSphere.RegularFrame.regular
alias RegularFrame.Vertices := TopComb.CriticalSphere.RegularFrame.Vertices
@[reducible] alias RegularFrame.reference := TopComb.CriticalSphere.RegularFrame.reference
@[reducible] alias RegularFrame.ambient := TopComb.CriticalSphere.RegularFrame.ambient
alias RegularFrame.sum_ambient := TopComb.CriticalSphere.RegularFrame.sum_ambient
alias RegularFrame.inner_ambient := TopComb.CriticalSphere.RegularFrame.inner_ambient
alias RegularFrame.affineIndependent_ambient :=
  TopComb.CriticalSphere.RegularFrame.affineIndependent_ambient
/-- The homogeneous coordinates of the vertices are a basis of the ambient space with one
extra coordinate. -/
@[reducible] alias RegularFrame.augmentedBasis := TopComb.CriticalSphere.RegularFrame.augmentedBasis
alias RegularFrame.augmentedBasis_apply := TopComb.CriticalSphere.RegularFrame.augmentedBasis_apply
@[reducible] alias RegularFrame.augmentedChange :=
  TopComb.CriticalSphere.RegularFrame.augmentedChange
alias RegularFrame.augmentedChange_vertex :=
  TopComb.CriticalSphere.RegularFrame.augmentedChange_vertex
alias RegularFrame.augmentedChange_snd := TopComb.CriticalSphere.RegularFrame.augmentedChange_snd
alias RegularFrame.augmentedChange_vertical :=
  TopComb.CriticalSphere.RegularFrame.augmentedChange_vertical
/-- The change of coordinates between the vertices of two labeled regular simplices. -/
@[reducible] alias RegularFrame.frameMap := TopComb.CriticalSphere.RegularFrame.frameMap
alias RegularFrame.augmentedChange_eq_prodMap :=
  TopComb.CriticalSphere.RegularFrame.augmentedChange_eq_prodMap
alias RegularFrame.frameMap_vertex := TopComb.CriticalSphere.RegularFrame.frameMap_vertex
alias RegularFrame.inner_frameMap := TopComb.CriticalSphere.RegularFrame.inner_frameMap
alias RegularFrame.det_frameMap_perm := TopComb.CriticalSphere.RegularFrame.det_frameMap_perm

end MetricReconstruction
