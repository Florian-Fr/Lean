module

import TopComb.EulerCharacteristicFibrations.CellPairs
import TopComb.EulerCharacteristicFibrations.ProperFibration
import TopComb.Mackey.CoefficientSystems.CharacterDual
import TopComb.Mackey.CoefficientSystems.CoefficientCohomology
import TopComb.Mackey.CoefficientSystems.CoefficientHomology
import TopComb.Mackey.CoefficientSystems.CohomologyClassification
import TopComb.Mackey.CoefficientSystems.CohomologyCocycles
import TopComb.Mackey.CoefficientSystems.CohomologyTransformation
import TopComb.Mackey.CoefficientSystems.ExcisiveMaps
import TopComb.Mackey.CoefficientSystems.FiltrationHomology
import TopComb.Mackey.CoefficientSystems.OrdinaryClassification
import TopComb.Mackey.CoefficientSystems.OrdinaryTransformation
import TopComb.Mackey.CoefficientSystems.SimplexClasses
import TopComb.Mackey.CoefficientSystems.SimplexPairs
import TopComb.Mackey.CoefficientSystems.SingularRealization
import TopComb.SerrePages.Borel
import TopComb.SerrePages.Connectivity
import TopComb.SerrePages.FibreClasses
import TopComb.SerrePages.LerayHirschBasis
import TopComb.SerrePages.PageRepresentatives
import TopComb.SerrePages.SecondPage

#check @TopComb.IsCellExtension
/-- info: 'TopComb.IsCellExtension' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellExtension

#check @TopComb.IsCellExtension.of_relCWComplex
/--
info: 'TopComb.IsCellExtension.of_relCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellExtension.of_relCWComplex

#check @TopComb.isHurewiczFibration_restrictPreimage_compl
/--
info: 'TopComb.isHurewiczFibration_restrictPreimage_compl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isHurewiczFibration_restrictPreimage_compl

#check @TopComb.Cech.eulerChar_of_isHurewiczFibration
/--
info: 'TopComb.Cech.eulerChar_of_isHurewiczFibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_of_isHurewiczFibration

#check @TopComb.exists_fibrewise_trivialization
/--
info: 'TopComb.exists_fibrewise_trivialization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_fibrewise_trivialization

#check @TopComb.Cech.cohomologyIsoOfProperFibrewise
/--
info: 'TopComb.Cech.cohomologyIsoOfProperFibrewise' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.cohomologyIsoOfProperFibrewise

#check @TopComb.Cech.eulerChar_onePoint_of_isHurewiczFibration
/--
info: 'TopComb.Cech.eulerChar_onePoint_of_isHurewiczFibration' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eulerChar_onePoint_of_isHurewiczFibration

#check @TopComb.EquivariantCohomologyTheory.characterDual
/--
info: 'TopComb.EquivariantCohomologyTheory.characterDual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.characterDual

#check @TopComb.EquivariantCohomologyTheory.exists_simplexClass
/--
info: 'TopComb.EquivariantCohomologyTheory.exists_simplexClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.exists_simplexClass

#check @TopComb.EquivariantCohomologyTheory.cellClass
/--
info: 'TopComb.EquivariantCohomologyTheory.cellClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.cellClass

#check @TopComb.EquivariantCohomologyTheory.simplexSetCobd
/--
info: 'TopComb.EquivariantCohomologyTheory.simplexSetCobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.simplexSetCobd

#check @TopComb.CoefficientSystem.val
/--
info: 'TopComb.CoefficientSystem.val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientSystem.val

#check @TopComb.CoefficientSystem.cochainMk
/--
info: 'TopComb.CoefficientSystem.cochainMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientSystem.cochainMk

#check @TopComb.CoefficientSystem.gen
/--
info: 'TopComb.CoefficientSystem.gen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientSystem.gen

#check @TopComb.CoefficientSystem.chainLift
/--
info: 'TopComb.CoefficientSystem.chainLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientSystem.chainLift

#check @TopComb.CoefficientCohom.bijective_unit
/--
info: 'TopComb.CoefficientCohom.bijective_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientCohom.bijective_unit

#check @TopComb.CoefficientCohom.transformation_eq_unit
/--
info: 'TopComb.CoefficientCohom.transformation_eq_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientCohom.transformation_eq_unit

#check @TopComb.CoefficientCohom.classify
/--
info: 'TopComb.CoefficientCohom.classify' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientCohom.classify

#check @TopComb.CoefficientCohom.bijective_classify
/--
info: 'TopComb.CoefficientCohom.bijective_classify' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientCohom.bijective_classify

#check @TopComb.EquivariantCohomologyTheory.Transformation.eq_of_finite
/--
info: 'TopComb.EquivariantCohomologyTheory.Transformation.eq_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.Transformation.eq_of_finite

#check @TopComb.EquivariantCohomologyTheory.IsRepresented
/--
info: 'TopComb.EquivariantCohomologyTheory.IsRepresented' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.IsRepresented

#check @TopComb.EquivariantCohomologyTheory.IsRepresented.pull
/--
info: 'TopComb.EquivariantCohomologyTheory.IsRepresented.pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.IsRepresented.pull

#check @TopComb.EquivariantCohomologyTheory.exists_isRepresented
/--
info: 'TopComb.EquivariantCohomologyTheory.exists_isRepresented' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.exists_isRepresented

#check @TopComb.EquivariantCohomologyTheory.IsRepresented.cobd_eq_zero
/--
info: 'TopComb.EquivariantCohomologyTheory.IsRepresented.cobd_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.IsRepresented.cobd_eq_zero

#check @TopComb.EquivariantCohomologyTheory.IsRepresented.eq_cobd
/--
info: 'TopComb.EquivariantCohomologyTheory.IsRepresented.eq_cobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantCohomologyTheory.IsRepresented.eq_cobd

#check @TopComb.CoefficientCohom.cochain
/--
info: 'TopComb.CoefficientCohom.cochain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientCohom.cochain

#check @TopComb.CoefficientCohom.transformation
/--
info: 'TopComb.CoefficientCohom.transformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientCohom.transformation

#check @TopComb.ExcisiveMaps
/-- info: 'TopComb.ExcisiveMaps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExcisiveMaps

#check @TopComb.ExcisiveMaps.of_relativeHomeo
/--
info: 'TopComb.ExcisiveMaps.of_relativeHomeo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExcisiveMaps.of_relativeHomeo

#check @TopComb.EquivariantHomologyTheory.subBd
/--
info: 'TopComb.EquivariantHomologyTheory.subBd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.subBd

#check @TopComb.EquivariantHomologyTheory.exact_sub_middle
/--
info: 'TopComb.EquivariantHomologyTheory.exact_sub_middle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.exact_sub_middle

#check @TopComb.EquivariantHomologyTheory.exact_sub_right
/--
info: 'TopComb.EquivariantHomologyTheory.exact_sub_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.exact_sub_right

#check @TopComb.EquivariantHomologyTheory.exact_sub_left
/--
info: 'TopComb.EquivariantHomologyTheory.exact_sub_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.exact_sub_left

#check @TopComb.EquivariantHomologyTheory.injective_push_of_discrete
/--
info: 'TopComb.EquivariantHomologyTheory.injective_push_of_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.injective_push_of_discrete

#check @TopComb.EquivariantHomologyTheory.subsingleton_of_finite_discrete
/--
info: 'TopComb.EquivariantHomologyTheory.subsingleton_of_finite_discrete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.subsingleton_of_finite_discrete

#check @TopComb.EquivariantHomologyTheory.cellClass
/--
info: 'TopComb.EquivariantHomologyTheory.cellClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.cellClass

#check @TopComb.EquivariantHomologyTheory.subBd_cellClass
/--
info: 'TopComb.EquivariantHomologyTheory.subBd_cellClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.subBd_cellClass

#check @TopComb.EquivariantHomologyTheory.lift_cellClass_unique
/--
info: 'TopComb.EquivariantHomologyTheory.lift_cellClass_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.lift_cellClass_unique

#check @TopComb.EquivariantHomologyTheory.exists_lift_cellClass
/--
info: 'TopComb.EquivariantHomologyTheory.exists_lift_cellClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.exists_lift_cellClass

#check @TopComb.CoefficientHom.transformation
/--
info: 'TopComb.CoefficientHom.transformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientHom.transformation

#check @TopComb.CoefficientHom.transformation_unit
/--
info: 'TopComb.CoefficientHom.transformation_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientHom.transformation_unit

#check @TopComb.CoefficientHom.bijective_transformation_of_finite
/--
info: 'TopComb.CoefficientHom.bijective_transformation_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientHom.bijective_transformation_of_finite

#check @TopComb.EquivariantHomologyTheory.TransformationOn
/--
info: 'TopComb.EquivariantHomologyTheory.TransformationOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.TransformationOn

#check @TopComb.CoefficientHom.classify
/--
info: 'TopComb.CoefficientHom.classify' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientHom.classify

#check @TopComb.EquivariantHomologyTheory.Transformation.eq_of_finite
/--
info: 'TopComb.EquivariantHomologyTheory.Transformation.eq_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.Transformation.eq_of_finite

#check @TopComb.CoefficientHom.chainClass
/--
info: 'TopComb.CoefficientHom.chainClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientHom.chainClass

#check @TopComb.CoefficientHom.Represents
/--
info: 'TopComb.CoefficientHom.Represents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientHom.Represents

#check @TopComb.CoefficientHom.Represents.map
/--
info: 'TopComb.CoefficientHom.Represents.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientHom.Represents.map

#check @TopComb.CoefficientHom.exists_represents
/--
info: 'TopComb.CoefficientHom.exists_represents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientHom.exists_represents

#check @TopComb.CoefficientHom.Represents.eq_zero_of_boundary
/--
info: 'TopComb.CoefficientHom.Represents.eq_zero_of_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientHom.Represents.eq_zero_of_boundary

#check @TopComb.CoefficientHom.exists_represents_bd
/--
info: 'TopComb.CoefficientHom.exists_represents_bd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CoefficientHom.exists_represents_bd

#check @TopComb.EquivariantHomologyTheory.simplexBd_simplexSusp
/--
info: 'TopComb.EquivariantHomologyTheory.simplexBd_simplexSusp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.simplexBd_simplexSusp

#check @TopComb.EquivariantHomologyTheory.simplexClass
/--
info: 'TopComb.EquivariantHomologyTheory.simplexClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantHomologyTheory.simplexClass

#check @TopComb.ExcisiveMaps.of_simplexPair
/--
info: 'TopComb.ExcisiveMaps.of_simplexPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExcisiveMaps.of_simplexPair

#check @TopComb.ExcisiveMaps.facePairMap
/--
info: 'TopComb.ExcisiveMaps.facePairMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExcisiveMaps.facePairMap

#check @TopComb.simplexCollapse
/--
info: 'TopComb.simplexCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexCollapse

#check @TopComb.simplexContraction
/--
info: 'TopComb.simplexContraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexContraction

#check @TopComb.ExcisiveMaps.characteristicMap
/--
info: 'TopComb.ExcisiveMaps.characteristicMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ExcisiveMaps.characteristicMap

#check @TopComb.SerrePages.borelTower
/--
info: 'TopComb.SerrePages.borelTower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SerrePages.borelTower

#check @TopComb.SerrePages.exists_secondPageEquiv_borelTower
/--
info: 'TopComb.SerrePages.exists_secondPageEquiv_borelTower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SerrePages.exists_secondPageEquiv_borelTower

#check @TopComb.SerrePages.surjective_fiber_iff_columnDegenerates
/--
info: 'TopComb.SerrePages.surjective_fiber_iff_columnDegenerates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SerrePages.surjective_fiber_iff_columnDegenerates

#check @TopComb.SerrePages.surjective_fiber_iff_degenerates
/--
info: 'TopComb.SerrePages.surjective_fiber_iff_degenerates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SerrePages.surjective_fiber_iff_degenerates

#check @TopComb.SerrePages.exists_basis_borelPair_of_surjective
/--
info: 'TopComb.SerrePages.exists_basis_borelPair_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SerrePages.exists_basis_borelPair_of_surjective

#check @TopComb.SerrePages.isNConnected_of_range_eq_preimage
/--
info: 'TopComb.SerrePages.isNConnected_of_range_eq_preimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SerrePages.isNConnected_of_range_eq_preimage

#check @TopComb.SerrePages.bijective_restrict_skeletonStage
/--
info: 'TopComb.SerrePages.bijective_restrict_skeletonStage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SerrePages.bijective_restrict_skeletonStage

#check @TopComb.SerrePages.exists_extension_oneSkeleton
/--
info: 'TopComb.SerrePages.exists_extension_oneSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SerrePages.exists_extension_oneSkeleton

#check @TopComb.SerrePages.isInvariantClass_of_joinedIn
/--
info: 'TopComb.SerrePages.isInvariantClass_of_joinedIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SerrePages.isInvariantClass_of_joinedIn

#check @TopComb.SerrePages.restrict_zeroSkeleton_eq_zero
/--
info: 'TopComb.SerrePages.restrict_zeroSkeleton_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SerrePages.restrict_zeroSkeleton_eq_zero

#check @TopComb.SerrePages.exists_basis_pairPullbackModule
/--
info: 'TopComb.SerrePages.exists_basis_pairPullbackModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SerrePages.exists_basis_pairPullbackModule

#check @TopComb.SerrePages.exists_basis_borelPair
/--
info: 'TopComb.SerrePages.exists_basis_borelPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SerrePages.exists_basis_borelPair

#check @TopComb.RestrictionTower.exists_pageHom
/--
info: 'TopComb.RestrictionTower.exists_pageHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.exists_pageHom

#check @TopComb.RestrictionTower.exists_secondPageEquiv
/--
info: 'TopComb.RestrictionTower.exists_secondPageEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.exists_secondPageEquiv

#check @TopComb.RestrictionTower.columnDegenerates_zero_of_lifts
/--
info: 'TopComb.RestrictionTower.columnDegenerates_zero_of_lifts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RestrictionTower.columnDegenerates_zero_of_lifts
