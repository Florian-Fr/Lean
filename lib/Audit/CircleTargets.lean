module

import TopComb.EquivariantHopf.CircleTargets.Classification
import TopComb.EquivariantHopf.CircleTargets.FreePair
import TopComb.EquivariantHopf.CircleTargets.FundamentalClass
import TopComb.EquivariantHopf.CircleTargets.HurewiczTarget
import TopComb.EquivariantHopf.CircleTargets.Obstruction
import TopComb.EquivariantHopf.CircleTargets.Orientation
import TopComb.EquivariantHopf.CircleTargets.Suspension
import TopComb.EquivariantHopf.SuspensionMaps.Collapse
import TopComb.EquivariantHopf.SuspensionMaps.Cones
import TopComb.EquivariantHopf.SuspensionMaps.Degrees
import TopComb.EquivariantHopf.SuspensionMaps.RationalCongruence
import TopComb.EquivariantHopf.SuspensionMaps.Unreduced
import TopComb.EquivariantHopf.SuspensionMaps.WellPointed
import TopComb.EquivariantHopf.RepresentationSpheres.KernelSummands
import TopComb.EquivariantHopf.RepresentationSpheres.MarkSigns
import TopComb.EquivariantHopf.RepresentationSpheres.PowerMaps
import TopComb.EquivariantHopf.RepresentationSpheres.SingleOrbitType
import TopComb.EquivariantHopf.RepresentationSpheres.SphereDegrees
import TopComb.EquivariantHopf.RepresentationSpheres.UnitaryDegrees
import TopComb.EquivariantHopf.SimpleTargets.BoundaryValue
import TopComb.EquivariantHopf.SimpleTargets.HomologyValue
import TopComb.EquivariantHopf.SimpleTargets.ObstructionCochain
import TopComb.EquivariantHopf.SimpleTargets.PairValue
import TopComb.EquivariantHopf.SimpleTargets.SkeletonPairs
import TopComb.EquivariantHopf.SimpleTargets.SphereGenerator

/-! Axiom audit for the equivariant Hopf theorem with circles as targets, the suspension maps of
`G`-spaces, representation spheres and the obstruction theory of `n`-simple targets: each
`#print axioms` is guarded to list only Lean's three standard axioms. -/

#check @TopComb.HopfOrbit.cyclicPair
/--
info: 'TopComb.HopfOrbit.cyclicPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrbit.cyclicPair

#check @TopComb.HopfOrbit.degree_modEq_of_pos
/--
info: 'TopComb.HopfOrbit.degree_modEq_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrbit.degree_modEq_of_pos

#check @TopComb.HopfOrbit.exists_weylMap_of_pos
/--
info: 'TopComb.HopfOrbit.exists_weylMap_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrbit.exists_weylMap_of_pos

#check @TopComb.HopfOrbit.exists_homotopy_of_pos
/--
info: 'TopComb.HopfOrbit.exists_homotopy_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfOrbit.exists_homotopy_of_pos

#check @TopComb.HopfAssumptions.nonempty_target_of_pos
/--
info: 'TopComb.HopfAssumptions.nonempty_target_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.nonempty_target_of_pos

#check @TopComb.HopfAssumptions.nonempty_hopfOrientation
/--
info: 'TopComb.HopfAssumptions.nonempty_hopfOrientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.nonempty_hopfOrientation

#check @TopComb.HopfAssumptions.exists_degree_eq_of_family_of_pos
/--
info: 'TopComb.HopfAssumptions.exists_degree_eq_of_family_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.exists_degree_eq_of_family_of_pos

#check @TopComb.HopfAssumptions.exists_degree_eq_of_pos
/--
info: 'TopComb.HopfAssumptions.exists_degree_eq_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.exists_degree_eq_of_pos

#check @TopComb.HopfAssumptions.degree_modEq_of_pos
/--
info: 'TopComb.HopfAssumptions.degree_modEq_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.degree_modEq_of_pos

#check @TopComb.HopfAssumptions.degree_modEq_of_isGHomotopyOn_of_pos
/--
info: 'TopComb.HopfAssumptions.degree_modEq_of_isGHomotopyOn_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.degree_modEq_of_isGHomotopyOn_of_pos

#check @TopComb.HopfAssumptions.exists_isGHomotopyOn_of_pos
/--
info: 'TopComb.HopfAssumptions.exists_isGHomotopyOn_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.exists_isGHomotopyOn_of_pos

#check @TopComb.HopfAssumptions.isGHomotopic_iff_of_pos
/--
info: 'TopComb.HopfAssumptions.isGHomotopic_iff_of_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HopfAssumptions.isGHomotopic_iff_of_pos

#check @TopComb.CyclicPair.equivariantClass_difference
/--
info: 'TopComb.CyclicPair.equivariantClass_difference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPair.equivariantClass_difference

#check @TopComb.CyclicPair.degree_modEq
/--
info: 'TopComb.CyclicPair.degree_modEq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicPair.degree_modEq

#check @TopComb.RelGCWComplex.obstructionClass_comparison_succ
/--
info: 'TopComb.RelGCWComplex.obstructionClass_comparison_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.obstructionClass_comparison_succ

#check @TopComb.HurewiczTarget.primaryObstruction_eq_δ
/--
info: 'TopComb.HurewiczTarget.primaryObstruction_eq_δ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.primaryObstruction_eq_δ

#check @TopComb.HurewiczTarget.extension_iff_δ_eq_zero
/--
info: 'TopComb.HurewiczTarget.extension_iff_δ_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.extension_iff_δ_eq_zero

#check @TopComb.HurewiczTarget.homotopic_iff_pull
/--
info: 'TopComb.HurewiczTarget.homotopic_iff_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.homotopic_iff_pull

#check @TopComb.CyclicTarget.homotopic_iff_integralPullback
/--
info: 'TopComb.CyclicTarget.homotopic_iff_integralPullback' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicTarget.homotopic_iff_integralPullback

#check @TopComb.HurewiczTarget
/--
info: 'TopComb.HurewiczTarget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget

#check @TopComb.HurewiczTarget.of_connected
/--
info: 'TopComb.HurewiczTarget.of_connected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.of_connected

#check @TopComb.HurewiczTarget.one
/--
info: 'TopComb.HurewiczTarget.one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.one

#check @TopComb.HurewiczTarget.realize_difference_left
/--
info: 'TopComb.HurewiczTarget.realize_difference_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.realize_difference_left

#check @TopComb.HurewiczTarget.realize_difference_right
/--
info: 'TopComb.HurewiczTarget.realize_difference_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.realize_difference_right

#check @TopComb.HurewiczTarget.realize_difference
/--
info: 'TopComb.HurewiczTarget.realize_difference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.realize_difference

#check @TopComb.HurewiczTarget.exists_extend_iff
/--
info: 'TopComb.HurewiczTarget.exists_extend_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.exists_extend_iff

#check @TopComb.HurewiczTarget.obstructionClass_eq_zero_iff
/--
info: 'TopComb.HurewiczTarget.obstructionClass_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.obstructionClass_eq_zero_iff

#check @TopComb.HurewiczTarget.obstructionOnImage_exact
/--
info: 'TopComb.HurewiczTarget.obstructionOnImage_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.obstructionOnImage_exact

#check @TopComb.HurewiczTarget.obstructionOnRange_exact
/--
info: 'TopComb.HurewiczTarget.obstructionOnRange_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.obstructionOnRange_exact

#check @TopComb.HurewiczTarget.primaryObstruction_exact
/--
info: 'TopComb.HurewiczTarget.primaryObstruction_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.primaryObstruction_exact

#check @TopComb.HurewiczTarget.gamma_eq_of_eqOnBase
/--
info: 'TopComb.HurewiczTarget.gamma_eq_of_eqOnBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.gamma_eq_of_eqOnBase

#check @TopComb.HurewiczTarget.gamma_zero_iff
/--
info: 'TopComb.HurewiczTarget.gamma_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.gamma_zero_iff

#check @TopComb.HurewiczTarget.gammaExtended_eq_of_eqOnBase
/--
info: 'TopComb.HurewiczTarget.gammaExtended_eq_of_eqOnBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.gammaExtended_eq_of_eqOnBase

#check @TopComb.HurewiczTarget.gammaExtended_zero_iff
/--
info: 'TopComb.HurewiczTarget.gammaExtended_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.gammaExtended_zero_iff

#check @TopComb.HurewiczTarget.realize_gammaExtended
/--
info: 'TopComb.HurewiczTarget.realize_gammaExtended' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.realize_gammaExtended

#check @TopComb.HurewiczTarget.relativeDifference
/--
info: 'TopComb.HurewiczTarget.relativeDifference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.relativeDifference

#check @TopComb.HurewiczTarget.relativeDifference_eq
/--
info: 'TopComb.HurewiczTarget.relativeDifference_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.relativeDifference_eq

#check @TopComb.HurewiczTarget.relativeDifference_zero_iff
/--
info: 'TopComb.HurewiczTarget.relativeDifference_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.relativeDifference_zero_iff

#check @TopComb.HurewiczTarget.relativeDifference_add
/--
info: 'TopComb.HurewiczTarget.relativeDifference_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.relativeDifference_add

#check @TopComb.HurewiczTarget.exists_classification
/--
info: 'TopComb.HurewiczTarget.exists_classification' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HurewiczTarget.exists_classification

#check @TopComb.CyclicTarget
/--
info: 'TopComb.CyclicTarget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicTarget

#check @TopComb.CyclicTarget.of_homotopy
/--
info: 'TopComb.CyclicTarget.of_homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicTarget.of_homotopy

#check @TopComb.CyclicTarget.pull_orientationEvaluation
/--
info: 'TopComb.CyclicTarget.pull_orientationEvaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicTarget.pull_orientationEvaluation

#check @TopComb.CyclicTarget.nonempty_cohomologyOrientation
/--
info: 'TopComb.CyclicTarget.nonempty_cohomologyOrientation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicTarget.nonempty_cohomologyOrientation

#check @TopComb.CyclicTarget.isIso_orientationEvaluation
/--
info: 'TopComb.CyclicTarget.isIso_orientationEvaluation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CyclicTarget.isIso_orientationEvaluation

#check @TopComb.ne_one_of_simplyConnected
/--
info: 'TopComb.ne_one_of_simplyConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ne_one_of_simplyConnected

#check @TopComb.SuspensionHopf.ofSimplyConnected
/--
info: 'TopComb.SuspensionHopf.ofSimplyConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.ofSimplyConnected

#check @TopComb.GSuspension.collapse
/--
info: 'TopComb.GSuspension.collapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.collapse

#check @TopComb.GSuspension.collapseEquiv
/--
info: 'TopComb.GSuspension.collapseEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.collapseEquiv

#check @TopComb.GSuspension.simplyConnected_fixedPoints
/--
info: 'TopComb.GSuspension.simplyConnected_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.simplyConnected_fixedPoints

#check @TopComb.GSuspension.pathConnected_fixedPoints
/--
info: 'TopComb.GSuspension.pathConnected_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.pathConnected_fixedPoints

#check @TopComb.GUSuspension.simplyConnected_fixedPoints
/--
info: 'TopComb.GUSuspension.simplyConnected_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.simplyConnected_fixedPoints

#check @TopComb.GUSuspension.fixedSuspensionIso
/--
info: 'TopComb.GUSuspension.fixedSuspensionIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.fixedSuspensionIso

#check @TopComb.GUSuspension.fixedSuspensionIso_natural
/--
info: 'TopComb.GUSuspension.fixedSuspensionIso_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.fixedSuspensionIso_natural

#check @TopComb.simplyConnected_iteratedSuspension
/--
info: 'TopComb.simplyConnected_iteratedSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplyConnected_iteratedSuspension

#check @TopComb.bijective_forget_iteratedSuspension
/--
info: 'TopComb.bijective_forget_iteratedSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_forget_iteratedSuspension

#check @TopComb.iteratedSuspensionIso
/--
info: 'TopComb.iteratedSuspensionIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iteratedSuspensionIso

#check @TopComb.iteratedSuspensionIso_natural
/--
info: 'TopComb.iteratedSuspensionIso_natural' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iteratedSuspensionIso_natural

#check @TopComb.mapDegree_iteratedSuspension
/--
info: 'TopComb.mapDegree_iteratedSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapDegree_iteratedSuspension

#check @TopComb.exists_rational_congruence
/--
info: 'TopComb.exists_rational_congruence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rational_congruence

#check @TopComb.SuspensionHopf.exists_rational_congruence
/--
info: 'TopComb.SuspensionHopf.exists_rational_congruence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionHopf.exists_rational_congruence

#check @TopComb.GUSuspension.lift
/--
info: 'TopComb.GUSuspension.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.lift

#check @TopComb.GUSuspension.lift₂
/--
info: 'TopComb.GUSuspension.lift₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.lift₂

#check @TopComb.GUSuspension.height
/--
info: 'TopComb.GUSuspension.height' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.height

#check @TopComb.GUSuspension.map
/--
info: 'TopComb.GUSuspension.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.map

#check @TopComb.GWellPointing.isGCofibration
/--
info: 'TopComb.GWellPointing.isGCofibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GWellPointing.isGCofibration

#check @TopComb.GUSuspension.wellPointing
/--
info: 'TopComb.GUSuspension.wellPointing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GUSuspension.wellPointing

#check @TopComb.GSuspension.wellPointing
/--
info: 'TopComb.GSuspension.wellPointing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GSuspension.wellPointing

#check @TopComb.WellPointedGSpace.suspension
/--
info: 'TopComb.WellPointedGSpace.suspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.WellPointedGSpace.suspension

#check @TopComb.iteratedSuspensionMap
/--
info: 'TopComb.iteratedSuspensionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.iteratedSuspensionMap

#check @TopComb.suspensionMap
/--
info: 'TopComb.suspensionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspensionMap

#check @TopComb.homotopicWith_iff_isGHomotopic
/--
info: 'TopComb.homotopicWith_iff_isGHomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homotopicWith_iff_isGHomotopic

#check @TopComb.exists_isEquivariantHomotopyEquiv_iff
/--
info: 'TopComb.exists_isEquivariantHomotopyEquiv_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isEquivariantHomotopyEquiv_iff

#check @TopComb.UnitaryRep.gHomotopyEquivalent_partSphere
/--
info: 'TopComb.UnitaryRep.gHomotopyEquivalent_partSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.gHomotopyEquivalent_partSphere

#check @TopComb.UnitaryRep.exists_mark_eq_fixedDegree_of_basis
/--
info: 'TopComb.UnitaryRep.exists_mark_eq_fixedDegree_of_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_mark_eq_fixedDegree_of_basis

#check @TopComb.UnitaryRep.gHomotopyEquivalent_kernelPart
/--
info: 'TopComb.UnitaryRep.gHomotopyEquivalent_kernelPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.gHomotopyEquivalent_kernelPart

#check @TopComb.BurnsideRing.mark_modEq_one
/--
info: 'TopComb.BurnsideRing.mark_modEq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.mark_modEq_one

#check @TopComb.BurnsideRing.exists_unit_modEq_of_mark_eq_prod
/--
info: 'TopComb.BurnsideRing.exists_unit_modEq_of_mark_eq_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsideRing.exists_unit_modEq_of_mark_eq_prod

#check @TopComb.RadialMap.degree_pows
/--
info: 'TopComb.RadialMap.degree_pows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.degree_pows

#check @TopComb.diagonalRep
/--
info: 'TopComb.diagonalRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.diagonalRep

#check @TopComb.gHomotopyEquivalent_diagonalRep
/--
info: 'TopComb.gHomotopyEquivalent_diagonalRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gHomotopyEquivalent_diagonalRep

#check @TopComb.HomotopyRep.exists_degreeFunction_eq_of_stabilizer
/--
info: 'TopComb.HomotopyRep.exists_degreeFunction_eq_of_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_degreeFunction_eq_of_stabilizer

#check @TopComb.HomotopyRep.isGHomotopic_of_stabilizer
/--
info: 'TopComb.HomotopyRep.isGHomotopic_of_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.isGHomotopic_of_stabilizer

#check @TopComb.HomotopyRep.gHomotopyEquivalent_of_stabilizer
/--
info: 'TopComb.HomotopyRep.gHomotopyEquivalent_of_stabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.gHomotopyEquivalent_of_stabilizer

#check @TopComb.RadialMap.sphereMap_prod
/--
info: 'TopComb.RadialMap.sphereMap_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.sphereMap_prod

#check @TopComb.RadialMap.coneDegree_sphereMap
/--
info: 'TopComb.RadialMap.coneDegree_sphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RadialMap.coneDegree_sphereMap

#check @TopComb.UnitaryRep.exists_isometry_of_basis
/--
info: 'TopComb.UnitaryRep.exists_isometry_of_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_isometry_of_basis

#check @TopComb.UnitaryRep.powerMap
/--
info: 'TopComb.UnitaryRep.powerMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.powerMap

#check @TopComb.UnitaryRep.fixedDegree_powerMap
/--
info: 'TopComb.UnitaryRep.fixedDegree_powerMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedDegree_powerMap

#check @TopComb.UnitaryRep.exists_mark_eq_fixedDegree
/--
info: 'TopComb.UnitaryRep.exists_mark_eq_fixedDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_mark_eq_fixedDegree

#check @TopComb.UnitaryRep.exists_zpow_eq_of_ker_eq
/--
info: 'TopComb.UnitaryRep.exists_zpow_eq_of_ker_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.exists_zpow_eq_of_ker_eq

#check @TopComb.SimpleTarget.cubeValue
/--
info: 'TopComb.SimpleTarget.cubeValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.cubeValue

#check @TopComb.SimpleTarget.sum_faceValue_eq_zero
/--
info: 'TopComb.SimpleTarget.sum_faceValue_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.sum_faceValue_eq_zero

#check @TopComb.SimpleTarget.exists_homologyValue
/--
info: 'TopComb.SimpleTarget.exists_homologyValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.exists_homologyValue

#check @TopComb.SimpleTarget.valueMap
/--
info: 'TopComb.SimpleTarget.valueMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.valueMap

#check @TopComb.SimpleTarget.valueMap_sphereValue
/--
info: 'TopComb.SimpleTarget.valueMap_sphereValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.valueMap_sphereValue

#check @TopComb.SimpleTarget.homotopyRep
/--
info: 'TopComb.SimpleTarget.homotopyRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.homotopyRep

#check @TopComb.SimpleTarget.homotopyRep_ρ_sphereValue
/--
info: 'TopComb.SimpleTarget.homotopyRep_ρ_sphereValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.homotopyRep_ρ_sphereValue

#check @TopComb.RelGCWComplex.SkeletonGMap.attach
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.attach' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.attach

#check @TopComb.RelGCWComplex.SkeletonGMap.attach_smul
/--
info: 'TopComb.RelGCWComplex.SkeletonGMap.attach_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.SkeletonGMap.attach_smul

#check @TopComb.RelGCWComplex.simpleObstructionLinearMap
/--
info: 'TopComb.RelGCWComplex.simpleObstructionLinearMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionLinearMap

#check @TopComb.RelGCWComplex.simpleObstructionLinearMap_basis
/--
info: 'TopComb.RelGCWComplex.simpleObstructionLinearMap_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionLinearMap_basis

#check @TopComb.RelGCWComplex.simpleObstructionCochain
/--
info: 'TopComb.RelGCWComplex.simpleObstructionCochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionCochain

#check @TopComb.RelGCWComplex.simpleObstructionCochain_basis
/--
info: 'TopComb.RelGCWComplex.simpleObstructionCochain_basis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionCochain_basis

#check @TopComb.RelGCWComplex.simpleCochain_ext
/--
info: 'TopComb.RelGCWComplex.simpleCochain_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleCochain_ext

#check @TopComb.RelGCWComplex.simpleObstructionCochain_congr
/--
info: 'TopComb.RelGCWComplex.simpleObstructionCochain_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionCochain_congr

#check @TopComb.RelGCWComplex.simpleObstructionCochain_comp
/--
info: 'TopComb.RelGCWComplex.simpleObstructionCochain_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionCochain_comp

#check @TopComb.RelGCWComplex.simpleObstructionCochain_pairs
/--
info: 'TopComb.RelGCWComplex.simpleObstructionCochain_pairs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionCochain_pairs

#check @TopComb.RelGCWComplex.simpleObstructionCochain_isCocycle
/--
info: 'TopComb.RelGCWComplex.simpleObstructionCochain_isCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionCochain_isCocycle

#check @TopComb.RelGCWComplex.simpleObstructionCochain_mem_cycles
/--
info: 'TopComb.RelGCWComplex.simpleObstructionCochain_mem_cycles' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionCochain_mem_cycles

#check @TopComb.RelGCWComplex.simpleObstructionCochain_precomp
/--
info: 'TopComb.RelGCWComplex.simpleObstructionCochain_precomp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionCochain_precomp

#check @TopComb.RelGCWComplex.simpleObstructionCochain_eq_zero_iff_exists_extend
/--
info: 'TopComb.RelGCWComplex.simpleObstructionCochain_eq_zero_iff_exists_extend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.simpleObstructionCochain_eq_zero_iff_exists_extend

#check @TopComb.SimpleTarget.exists_pairValue
/--
info: 'TopComb.SimpleTarget.exists_pairValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.exists_pairValue

#check @TopComb.SimpleTarget.exists_sphereValue_eq_smul
/--
info: 'TopComb.SimpleTarget.exists_sphereValue_eq_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimpleTarget.exists_sphereValue_eq_smul
