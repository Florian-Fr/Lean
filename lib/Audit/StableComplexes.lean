module

import TopComb.EquivariantHomotopy.StableComplexes.CellComponents
import TopComb.EquivariantHomotopy.StableComplexes.ComponentBasis
import TopComb.EquivariantHomotopy.StableComplexes.ComponentDegree
import TopComb.EquivariantHomotopy.StableComplexes.DiscreteCone
import TopComb.EquivariantHomotopy.StableComplexes.FixedPointsAdd
import TopComb.EquivariantHomotopy.StableComplexes.FreeSpaces
import TopComb.EquivariantHomotopy.StableComplexes.Generation
import TopComb.EquivariantHomotopy.StableComplexes.Vanishing

/-! # Axiom audit of the stable groups `ω₀ᴳ(X⁺)` of `G`-complexes

Prints the definitions and results of `EquivariantHomotopy/StableComplexes/` (generators and bases
of the groups `ω₀ᴳ(X⁺)` for a finite group `G`, after T. tom Dieck, *Transformation Groups*,
II.(8.13), Exercises 6 and 7) and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/StableComplexes.lean`.
-/

#check @TopComb.RelGCWComplex.isClosed_of_joinedIn
/--
info: 'TopComb.RelGCWComplex.isClosed_of_joinedIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isClosed_of_joinedIn

#check @TopComb.RelGCWComplex.hasOpenFixedComponents
/--
info: 'TopComb.RelGCWComplex.hasOpenFixedComponents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.hasOpenFixedComponents

#check @TopComb.RelGCWComplex.t2Space_of_univ
/--
info: 'TopComb.RelGCWComplex.t2Space_of_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.t2Space_of_univ

#check @TopComb.pointClass_eq_of_joinedIn
/--
info: 'TopComb.pointClass_eq_of_joinedIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointClass_eq_of_joinedIn

#check @TopComb.pointClass_eq_of_ofPoint_eq
/--
info: 'TopComb.pointClass_eq_of_ofPoint_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointClass_eq_of_ofPoint_eq

#check @TopComb.ComponentClass.transferElement
/--
info: 'TopComb.ComponentClass.transferElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentClass.transferElement

#check @TopComb.ComponentClass.transferElement_ofPoint
/--
info: 'TopComb.ComponentClass.transferElement_ofPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentClass.transferElement_ofPoint

#check @TopComb.ComponentClass.transferElement_mk
/--
info: 'TopComb.ComponentClass.transferElement_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComponentClass.transferElement_mk

#check @TopComb.HasOpenFixedComponents
/--
info: 'TopComb.HasOpenFixedComponents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasOpenFixedComponents

#check @TopComb.isClopen_pathComponent
/--
info: 'TopComb.isClopen_pathComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClopen_pathComponent

#check @TopComb.ofPoint_eq_of_componentDegree_ne_zero
/--
info: 'TopComb.ofPoint_eq_of_componentDegree_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofPoint_eq_of_componentDegree_ne_zero

#check @TopComb.linearIndependent_transferElement
/--
info: 'TopComb.linearIndependent_transferElement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.linearIndependent_transferElement

#check @TopComb.componentBasis
/--
info: 'TopComb.componentBasis' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentBasis

#check @TopComb.componentBasis_apply
/--
info: 'TopComb.componentBasis_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentBasis_apply

#check @TopComb.OneGroup
/--
info: 'TopComb.OneGroup' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OneGroup

#check @TopComb.intStemEquiv
/--
info: 'TopComb.intStemEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intStemEquiv

#check @TopComb.unitDegree
/--
info: 'TopComb.unitDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitDegree

#check @TopComb.unitDegree_id
/--
info: 'TopComb.unitDegree_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitDegree_id

#check @TopComb.FixedCopy
/--
info: 'TopComb.FixedCopy' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FixedCopy

#check @TopComb.fixedCopyModel
/--
info: 'TopComb.fixedCopyModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedCopyModel

#check @TopComb.zeroSphereModel
/--
info: 'TopComb.zeroSphereModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zeroSphereModel

#check @TopComb.plusToPoint
/--
info: 'TopComb.plusToPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.plusToPoint

#check @TopComb.oneGroup_surjective
/--
info: 'TopComb.oneGroup_surjective' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.oneGroup_surjective

#check @TopComb.fixedCopy_smul_mem_iff
/--
info: 'TopComb.fixedCopy_smul_mem_iff' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedCopy_smul_mem_iff

#check @TopComb.fixedClass
/--
info: 'TopComb.fixedClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedClass

#check @TopComb.componentDegree
/--
info: 'TopComb.componentDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentDegree

#check @TopComb.componentDegree_congr
/--
info: 'TopComb.componentDegree_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentDegree_congr

#check @TopComb.componentDegree_empty
/--
info: 'TopComb.componentDegree_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentDegree_empty

#check @TopComb.componentDegree_union
/--
info: 'TopComb.componentDegree_union' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentDegree_union

#check @TopComb.componentDegree_eq
/--
info: 'TopComb.componentDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentDegree_eq

#check @TopComb.fixedCopyMap
/--
info: 'TopComb.fixedCopyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedCopyMap

#check @TopComb.componentDegree_plusHom
/--
info: 'TopComb.componentDegree_plusHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentDegree_plusHom

#check @TopComb.componentDegree_singleton
/--
info: 'TopComb.componentDegree_singleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentDegree_singleton

#check @TopComb.isOrbitPoint_of_mem_fixedPoints
/--
info: 'TopComb.isOrbitPoint_of_mem_fixedPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOrbitPoint_of_mem_fixedPoints

#check @TopComb.componentDegree_orbitUnit
/--
info: 'TopComb.componentDegree_orbitUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentDegree_orbitUnit

#check @TopComb.pointClass_eq_plusHom
/--
info: 'TopComb.pointClass_eq_plusHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointClass_eq_plusHom

#check @TopComb.componentDegree_pointClass_eq_zero
/--
info: 'TopComb.componentDegree_pointClass_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentDegree_pointClass_eq_zero

#check @TopComb.componentDegree_pointClass_pos
/--
info: 'TopComb.componentDegree_pointClass_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.componentDegree_pointClass_pos

#check @TopComb.DiscreteCopy
/--
info: 'TopComb.DiscreteCopy' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteCopy

#check @TopComb.DiscreteCopy.toSpace
/--
info: 'TopComb.DiscreteCopy.toSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DiscreteCopy.toSpace

#check @TopComb.PlusCone
/--
info: 'TopComb.PlusCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone

#check @TopComb.PlusCone.pt
/--
info: 'TopComb.PlusCone.pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.pt

#check @TopComb.PlusCone.lift
/--
info: 'TopComb.PlusCone.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.lift

#check @TopComb.PlusCone.continuous_lift
/--
info: 'TopComb.PlusCone.continuous_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.continuous_lift

#check @TopComb.PlusCone.induction
/--
info: 'TopComb.PlusCone.induction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.induction

#check @TopComb.PlusCone.height
/--
info: 'TopComb.PlusCone.height' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.height

#check @TopComb.PlusCone.height_cone
/--
info: 'TopComb.PlusCone.height_cone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.height_cone

#check @TopComb.PlusCone.height_incl
/--
info: 'TopComb.PlusCone.height_incl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.height_incl

#check @TopComb.PlusCone.height_pt
/--
info: 'TopComb.PlusCone.height_pt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.height_pt

#check @TopComb.PlusCone.height_eq_zero_iff
/--
info: 'TopComb.PlusCone.height_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.height_eq_zero_iff

#check @TopComb.PlusCone.shrink
/--
info: 'TopComb.PlusCone.shrink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.shrink

#check @TopComb.PlusCone.continuous_shrink
/--
info: 'TopComb.PlusCone.continuous_shrink' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.continuous_shrink

#check @TopComb.PlusCone.shrink_one_right
/--
info: 'TopComb.PlusCone.shrink_one_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.shrink_one_right

#check @TopComb.PlusCone.shrink_zero_right
/--
info: 'TopComb.PlusCone.shrink_zero_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.shrink_zero_right

#check @TopComb.PlusCone.shrink_zero_left
/--
info: 'TopComb.PlusCone.shrink_zero_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.shrink_zero_left

#check @TopComb.PlusCone.deform
/--
info: 'TopComb.PlusCone.deform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.deform

#check @TopComb.PlusCone.continuous_deform
/--
info: 'TopComb.PlusCone.continuous_deform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.continuous_deform

#check @TopComb.PlusCone.deform_smul
/--
info: 'TopComb.PlusCone.deform_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.deform_smul

#check @TopComb.PlusCone.ndrPair
/--
info: 'TopComb.PlusCone.ndrPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.ndrPair

#check @TopComb.PlusCone.hasHomotopyExtensionProperty
/--
info: 'TopComb.PlusCone.hasHomotopyExtensionProperty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.hasHomotopyExtensionProperty

#check @TopComb.PlusCone.pathConnectedSpace
/--
info: 'TopComb.PlusCone.pathConnectedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusCone.pathConnectedSpace

#check @TopComb.StableClasses.surjective_plusHom_of_discrete
/--
info: 'TopComb.StableClasses.surjective_plusHom_of_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.surjective_plusHom_of_discrete

#check @TopComb.fixedLine
/--
info: 'TopComb.fixedLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedLine

#check @TopComb.IsFixedRep.line
/--
info: 'TopComb.IsFixedRep.line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedRep.line

#check @TopComb.map_fixedLine_elim
/--
info: 'TopComb.map_fixedLine_elim' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_fixedLine_elim

#check @TopComb.map_complexPinch_left
/--
info: 'TopComb.map_complexPinch_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_complexPinch_left

#check @TopComb.map_complexPinch_right
/--
info: 'TopComb.map_complexPinch_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_complexPinch_right

#check @TopComb.IsFixedMap.pinchAdd
/--
info: 'TopComb.IsFixedMap.pinchAdd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFixedMap.pinchAdd

#check @TopComb.StableClasses.fixedPoints_add
/--
info: 'TopComb.StableClasses.fixedPoints_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.fixedPoints_add

#check @TopComb.StableClasses.fixedPointsHom
/--
info: 'TopComb.StableClasses.fixedPointsHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.fixedPointsHom

#check @TopComb.StableClasses.fixedPoints_classOfMap
/--
info: 'TopComb.StableClasses.fixedPoints_classOfMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.fixedPoints_classOfMap

#check @TopComb.orbitPathComponent
/--
info: 'TopComb.orbitPathComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitPathComponent

#check @TopComb.joined_orbit_iff
/--
info: 'TopComb.joined_orbit_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joined_orbit_iff

#check @TopComb.isOpen_pathComponent_orbits
/--
info: 'TopComb.isOpen_pathComponent_orbits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_pathComponent_orbits

#check @TopComb.zerothHomotopyEquivConnectedComponents
/--
info: 'TopComb.zerothHomotopyEquivConnectedComponents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zerothHomotopyEquivConnectedComponents

#check @TopComb.zerothHomotopyEquivConnectedComponents_mk
/--
info: 'TopComb.zerothHomotopyEquivConnectedComponents_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.zerothHomotopyEquivConnectedComponents_mk

#check @TopComb.hasOpenFixedComponents_of_free
/--
info: 'TopComb.hasOpenFixedComponents_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasOpenFixedComponents_of_free

#check @TopComb.bot_smul_eq
/--
info: 'TopComb.bot_smul_eq' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bot_smul_eq

#check @TopComb.exists_basis_of_free_of_map
/--
info: 'TopComb.exists_basis_of_free_of_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_of_free_of_map

#check @TopComb.exists_basis_of_free
/--
info: 'TopComb.exists_basis_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_of_free

#check @TopComb.equivariantHomotopic_prodMap_id
/--
info: 'TopComb.equivariantHomotopic_prodMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.equivariantHomotopic_prodMap_id

#check @TopComb.exists_basis_familyClassifyingSpace_prod
/--
info: 'TopComb.exists_basis_familyClassifyingSpace_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_familyClassifyingSpace_prod

#check @TopComb.exists_basis_classifying_prod
/--
info: 'TopComb.exists_basis_classifying_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_basis_classifying_prod

#check @TopComb.RelGCWComplex.isOpen_pathComponent
/--
info: 'TopComb.RelGCWComplex.isOpen_pathComponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.isOpen_pathComponent

#check @TopComb.smashSupport
/--
info: 'TopComb.smashSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashSupport

#check @TopComb.coe_mk_notMem_wedge
/--
info: 'TopComb.coe_mk_notMem_wedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_mk_notMem_wedge

#check @TopComb.finite_smashSupport
/--
info: 'TopComb.finite_smashSupport' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_smashSupport

#check @TopComb.StableClasses.collapseTo
/--
info: 'TopComb.StableClasses.collapseTo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.collapseTo

#check @TopComb.StableClasses.invariantInclusion
/--
info: 'TopComb.StableClasses.invariantInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.invariantInclusion

#check @TopComb.StableClasses.exists_finite_support
/--
info: 'TopComb.StableClasses.exists_finite_support' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.exists_finite_support

#check @TopComb.StableClasses.span_pointClass
/--
info: 'TopComb.StableClasses.span_pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.span_pointClass

#check @TopComb.piVanishBelow_of_subsingleton
/--
info: 'TopComb.piVanishBelow_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.piVanishBelow_of_subsingleton

#check @TopComb.pointedHomotopic_const_of_piVanishBelow
/--
info: 'TopComb.pointedHomotopic_const_of_piVanishBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointedHomotopic_const_of_piVanishBelow

#check @TopComb.StableClasses.eq_zero_of_pathConnected
/--
info: 'TopComb.StableClasses.eq_zero_of_pathConnected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.eq_zero_of_pathConnected

#check @TopComb.PlusClasses
/--
info: 'TopComb.PlusClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PlusClasses

#check @TopComb.plusHom
/--
info: 'TopComb.plusHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.plusHom

#check @TopComb.plusHom_apply
/--
info: 'TopComb.plusHom_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.plusHom_apply

#check @TopComb.plusHom_pointClass
/--
info: 'TopComb.plusHom_pointClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.plusHom_pointClass
