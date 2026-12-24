module

import TopComb.EquivariantHomotopy.HomotopyRepLie.CoherentOrientations
import TopComb.EquivariantHomotopy.HomotopyRepLie.SphericalJoins

/-! Homotopy representations of compact Lie groups: the statements of
`TopComb/EquivariantHomotopy/HomotopyRepLie/`. Each `#print axioms` is guarded to list only Lean's
three standard axioms. -/

#check @TopComb.HomotopyRep.IsHomotopyRep.congr
/--
info: 'TopComb.HomotopyRep.IsHomotopyRep.congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.IsHomotopyRep.congr

#check @TopComb.HomotopyRep.IsHomotopyRep.hasDimensions
/--
info: 'TopComb.HomotopyRep.IsHomotopyRep.hasDimensions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.IsHomotopyRep.hasDimensions

#check @TopComb.finite_orbitTypes_subgroup
/--
info: 'TopComb.finite_orbitTypes_subgroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_orbitTypes_subgroup

#check @TopComb.HomotopyRep.Geometric.spherical
/--
info: 'TopComb.HomotopyRep.Geometric.spherical' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.Geometric.spherical

#check @TopComb.HomotopyRep.sphericalSpace_linear
/--
info: 'TopComb.HomotopyRep.sphericalSpace_linear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.sphericalSpace_linear

#check @TopComb.HomotopyRep.isLocallyConstant_dimension
/--
info: 'TopComb.HomotopyRep.isLocallyConstant_dimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.isLocallyConstant_dimension

#check @TopComb.HomotopyRep.classDim
/--
info: 'TopComb.HomotopyRep.classDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.classDim

#check @TopComb.HomotopyRep.classDim_of
/--
info: 'TopComb.HomotopyRep.classDim_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.classDim_of

#check @TopComb.HomotopyRep.ker_classDim
/--
info: 'TopComb.HomotopyRep.ker_classDim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.ker_classDim

#check @TopComb.HomotopyRep.generalizedRepTypes_le_continuousTypes
/--
info: 'TopComb.HomotopyRep.generalizedRepTypes_le_continuousTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.generalizedRepTypes_le_continuousTypes

#check @TopComb.HomotopyRep.linearTypes_le_continuousTypes
/--
info: 'TopComb.HomotopyRep.linearTypes_le_continuousTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.linearTypes_le_continuousTypes

#check @TopComb.HomotopyRep.IsHomotopyRep.exists_continuousMap
/--
info: 'TopComb.HomotopyRep.IsHomotopyRep.exists_continuousMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.IsHomotopyRep.exists_continuousMap

#check @TopComb.HomotopySphere.exists_homotopyEquiv_subtypeVal
/--
info: 'TopComb.HomotopySphere.exists_homotopyEquiv_subtypeVal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphere.exists_homotopyEquiv_subtypeVal

#check @TopComb.HomotopySphere.lt_of_inter
/--
info: 'TopComb.HomotopySphere.lt_of_inter' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphere.lt_of_inter

#check @TopComb.HomotopyRep.SphericalSpace.exists_homotopyEquiv_inclusion
/--
info: 'TopComb.HomotopyRep.SphericalSpace.exists_homotopyEquiv_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.SphericalSpace.exists_homotopyEquiv_inclusion

#check @TopComb.HomotopyRep.SphericalSpace.dim_sup
/--
info: 'TopComb.HomotopyRep.SphericalSpace.dim_sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.SphericalSpace.dim_sup

#check @TopComb.HomotopyRep.SphericalSpace.isGreatest_dimHull
/--
info: 'TopComb.HomotopyRep.SphericalSpace.isGreatest_dimHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.SphericalSpace.isGreatest_dimHull

#check @TopComb.HomotopyRep.SphericalSpace.isClosed_dimHull
/--
info: 'TopComb.HomotopyRep.SphericalSpace.isClosed_dimHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.SphericalSpace.isClosed_dimHull

#check @TopComb.HomotopyRep.SphericalSpace.exists_stabilizer_eq_dimHull
/--
info: 'TopComb.HomotopyRep.SphericalSpace.exists_stabilizer_eq_dimHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.SphericalSpace.exists_stabilizer_eq_dimHull

#check @TopComb.finite_stabilizers_ge
/--
info: 'TopComb.finite_stabilizers_ge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_stabilizers_ge

#check @TopComb.HomotopyRep.SphericalSpace.orientationBehaviour_of_pow
/--
info: 'TopComb.HomotopyRep.SphericalSpace.orientationBehaviour_of_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.SphericalSpace.orientationBehaviour_of_pow

#check @TopComb.HomotopyRep.SphericalSpace.orientationBehaviour_eq_one_iff
/--
info: 'TopComb.HomotopyRep.SphericalSpace.orientationBehaviour_eq_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.SphericalSpace.orientationBehaviour_eq_one_iff

#check @TopComb.HomotopyRep.exists_forall_orientationBehaviour_eq
/--
info: 'TopComb.HomotopyRep.exists_forall_orientationBehaviour_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_forall_orientationBehaviour_eq

#check @TopComb.HomotopyRep.SphericalSpace.orientationBehaviour_eq
/--
info: 'TopComb.HomotopyRep.SphericalSpace.orientationBehaviour_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.SphericalSpace.orientationBehaviour_eq

#check @TopComb.HomotopyRep.SphericalSpace.exists_coherentOrientations
/--
info: 'TopComb.HomotopyRep.SphericalSpace.exists_coherentOrientations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.SphericalSpace.exists_coherentOrientations

#check @TopComb.HomotopyRep.SphericalSpace.degreeFunction_of_eq_one
/--
info: 'TopComb.HomotopyRep.SphericalSpace.degreeFunction_of_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.SphericalSpace.degreeFunction_of_eq_one

#check @TopComb.HomotopyRep.SphericalSpace.degreeFunction_eq_of_le
/--
info: 'TopComb.HomotopyRep.SphericalSpace.degreeFunction_eq_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.SphericalSpace.degreeFunction_eq_of_le

#check @TopComb.HomotopyRep.SphericalSpace.degreeFunction_eq_of_conj
/--
info: 'TopComb.HomotopyRep.SphericalSpace.degreeFunction_eq_of_conj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.SphericalSpace.degreeFunction_eq_of_conj

#check @TopComb.HomotopyRep.SphericalSpace.continuousDegree
/--
info: 'TopComb.HomotopyRep.SphericalSpace.continuousDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.SphericalSpace.continuousDegree

#check @TopComb.HomotopyRep.SphericalSpace.continuousDegree_mk
/--
info: 'TopComb.HomotopyRep.SphericalSpace.continuousDegree_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.SphericalSpace.continuousDegree_mk

#check @TopComb.exists_complexApproximation
/--
info: 'TopComb.exists_complexApproximation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_complexApproximation

#check @TopComb.IsGENR.hasComplexType_of_compactSpace
/--
info: 'TopComb.IsGENR.hasComplexType_of_compactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.hasComplexType_of_compactSpace

#check @TopComb.exists_retraction_superlevel
/--
info: 'TopComb.exists_retraction_superlevel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_retraction_superlevel

#check @TopComb.exists_compact_isGENR_between
/--
info: 'TopComb.exists_compact_isGENR_between' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_compact_isGENR_between

#check @TopComb.IsGENR.hasComplexType
/--
info: 'TopComb.IsGENR.hasComplexType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.hasComplexType

#check @TopComb.hasCoveringDimLE_prod
/--
info: 'TopComb.hasCoveringDimLE_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_prod

#check @TopComb.IsGENR.pairJoin
/--
info: 'TopComb.IsGENR.pairJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGENR.pairJoin

#check @TopComb.HomotopySphere.HasIndex.le_of_hasCoveringDimLT
/--
info: 'TopComb.HomotopySphere.HasIndex.le_of_hasCoveringDimLT' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopySphere.HasIndex.le_of_hasCoveringDimLT

#check @TopComb.hasCoveringDimLT_pairJoin
/--
info: 'TopComb.hasCoveringDimLT_pairJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLT_pairJoin

#check @TopComb.HomotopyRep.SphericalSpace.join
/--
info: 'TopComb.HomotopyRep.SphericalSpace.join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.SphericalSpace.join

#check @TopComb.HomotopyRep.SphericalSpace.exists_continuousMap
/--
info: 'TopComb.HomotopyRep.SphericalSpace.exists_continuousMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.SphericalSpace.exists_continuousMap

#check @TopComb.HomotopyRep.retractRepTypes
/--
info: 'TopComb.HomotopyRep.retractRepTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.retractRepTypes

#check @TopComb.HomotopyRep.retractRepTypes_le_continuousTypes
/--
info: 'TopComb.HomotopyRep.retractRepTypes_le_continuousTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.retractRepTypes_le_continuousTypes

#check @TopComb.HomotopyRep.exists_complex_of_mem_retractRepTypes
/--
info: 'TopComb.HomotopyRep.exists_complex_of_mem_retractRepTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.exists_complex_of_mem_retractRepTypes

#check @TopComb.HomotopyRep.Geometric.mk_mem_retractRepTypes
/--
info: 'TopComb.HomotopyRep.Geometric.mk_mem_retractRepTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.Geometric.mk_mem_retractRepTypes

#check @TopComb.HomotopyRep.linearTypes_le_retractRepTypes
/--
info: 'TopComb.HomotopyRep.linearTypes_le_retractRepTypes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HomotopyRep.linearTypes_le_retractRepTypes
