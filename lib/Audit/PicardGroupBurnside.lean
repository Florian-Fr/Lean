module

import TopComb.Algebra.ConductorSquare.ConductorModules
import TopComb.Algebra.ConductorSquare.PicardSequence
import TopComb.Algebra.ConductorSquare.PrincipalIdealRings
import TopComb.BurnsideRing.PicardGroup.InvertibleModules
import TopComb.KTheory.EquivariantMapDegrees.CohomotopyIntegerGrading
import TopComb.KTheory.EquivariantMapDegrees.ConeProjection
import TopComb.KTheory.EquivariantMapDegrees.GradingComparison
import TopComb.KTheory.EquivariantMapDegrees.IntegerGradedK
import TopComb.KTheory.EquivariantMapDegrees.IntegerGradings
import TopComb.KTheory.EquivariantMapDegrees.PointedCharacters
import TopComb.KTheory.EquivariantMapDegrees.PointedCoefficients
import TopComb.KTheory.EquivariantMapDegrees.UnitTransitions

/-! The Picard group of the Burnside ring of a finite group, theories graded over `ℤ`, and the
K-theory degrees of pointed equivariant maps of representation spheres; tom Dieck, *Transformation
Groups*, II (10.24), p. 175, II (6.8), p. 145, and II (5.2), (5.3), p. 134. Each `#print axioms` is
guarded to list only Lean's three standard axioms. -/

#check @TopComb.conductorMap
/--
info: 'TopComb.conductorMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conductorMap

#check @TopComb.conductorBase
/--
info: 'TopComb.conductorBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conductorBase

#check @TopComb.mem_conductorBase
/--
info: 'TopComb.mem_conductorBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_conductorBase

#check @TopComb.conductorBaseUnits
/--
info: 'TopComb.conductorBaseUnits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conductorBaseUnits

#check @TopComb.conductorCoverUnits
/--
info: 'TopComb.conductorCoverUnits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conductorCoverUnits

#check @TopComb.normal_conductorUnits
/--
info: 'TopComb.normal_conductorUnits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normal_conductorUnits

#check @TopComb.mem_conductorBaseUnits
/--
info: 'TopComb.mem_conductorBaseUnits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_conductorBaseUnits

#check @TopComb.conductorModule
/--
info: 'TopComb.conductorModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conductorModule

#check @TopComb.mem_conductorModule
/--
info: 'TopComb.mem_conductorModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_conductorModule

#check @TopComb.mem_conductorModule_of_mem
/--
info: 'TopComb.mem_conductorModule_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_conductorModule_of_mem

#check @TopComb.mem_conductorModule_self
/--
info: 'TopComb.mem_conductorModule_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_conductorModule_self

#check @TopComb.exists_algebraMap_eq
/--
info: 'TopComb.exists_algebraMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_algebraMap_eq

#check @TopComb.conductorModule_one
/--
info: 'TopComb.conductorModule_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conductorModule_one

#check @TopComb.conductorModule_mul
/--
info: 'TopComb.conductorModule_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conductorModule_mul

#check @TopComb.conductorUnits
/--
info: 'TopComb.conductorUnits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conductorUnits

#check @TopComb.coe_conductorUnits
/--
info: 'TopComb.coe_conductorUnits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_conductorUnits

#check @TopComb.invertible_conductorModule
/--
info: 'TopComb.invertible_conductorModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.invertible_conductorModule

#check @TopComb.exists_unit_iff
/--
info: 'TopComb.exists_unit_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_unit_iff

#check @TopComb.conductorToPic
/--
info: 'TopComb.conductorToPic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conductorToPic

#check @TopComb.conductorToPic_apply
/--
info: 'TopComb.conductorToPic_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conductorToPic_apply

#check @TopComb.nonempty_conductorToPic_equiv
/--
info: 'TopComb.nonempty_conductorToPic_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_conductorToPic_equiv

#check @TopComb.ker_conductorToPic
/--
info: 'TopComb.ker_conductorToPic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ker_conductorToPic

#check @TopComb.reducedSubmodule
/--
info: 'TopComb.reducedSubmodule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedSubmodule

#check @TopComb.mem_reducedSubmodule
/--
info: 'TopComb.mem_reducedSubmodule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_reducedSubmodule

#check @TopComb.reducedSubmodule_one
/--
info: 'TopComb.reducedSubmodule_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedSubmodule_one

#check @TopComb.reducedSubmodule_mul
/--
info: 'TopComb.reducedSubmodule_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedSubmodule_mul

#check @TopComb.reducedUnits
/--
info: 'TopComb.reducedUnits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedUnits

#check @TopComb.reducedSubmodule_conductorModule
/--
info: 'TopComb.reducedSubmodule_conductorModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.reducedSubmodule_conductorModule

#check @TopComb.mem_of_mem_ideal
/--
info: 'TopComb.mem_of_mem_ideal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_of_mem_ideal

#check @TopComb.eq_of_reducedSubmodule_eq
/--
info: 'TopComb.eq_of_reducedSubmodule_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_reducedSubmodule_eq

#check @TopComb.unitsToPic_reducedUnits
/--
info: 'TopComb.unitsToPic_reducedUnits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.unitsToPic_reducedUnits

#check @TopComb.range_conductorToPic
/--
info: 'TopComb.range_conductorToPic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_conductorToPic

#check @TopComb.conductorKernelEquiv
/--
info: 'TopComb.conductorKernelEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conductorKernelEquiv

#check @TopComb.coe_conductorKernelEquiv_mk
/--
info: 'TopComb.coe_conductorKernelEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coe_conductorKernelEquiv_mk

#check @TopComb.conductorToPic_surjective
/--
info: 'TopComb.conductorToPic_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conductorToPic_surjective

#check @TopComb.conductorPicEquiv
/--
info: 'TopComb.conductorPicEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conductorPicEquiv

#check @TopComb.conductorPicEquiv_mk
/--
info: 'TopComb.conductorPicEquiv_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conductorPicEquiv_mk

#check @TopComb.subsingleton_pic_conductorBase
/--
info: 'TopComb.subsingleton_pic_conductorBase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_pic_conductorBase

#check @TopComb.nonempty_linearEquiv_of_isPrincipalIdealRing
/--
info: 'TopComb.nonempty_linearEquiv_of_isPrincipalIdealRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_linearEquiv_of_isPrincipalIdealRing

#check @TopComb.subsingleton_pic_of_isPrincipalIdealRing
/--
info: 'TopComb.subsingleton_pic_of_isPrincipalIdealRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subsingleton_pic_of_isPrincipalIdealRing

#check @TopComb.BurnsidePicard.ghostAlgebra
/--
info: 'TopComb.BurnsidePicard.ghostAlgebra' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.ghostAlgebra

#check @TopComb.BurnsidePicard.algebraMap_eq
/--
info: 'TopComb.BurnsidePicard.algebraMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.algebraMap_eq

#check @TopComb.BurnsidePicard.smul_eq
/--
info: 'TopComb.BurnsidePicard.smul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.smul_eq

#check @TopComb.BurnsidePicard.faithfulSMul_ghost
/--
info: 'TopComb.BurnsidePicard.faithfulSMul_ghost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.faithfulSMul_ghost

#check @TopComb.BurnsidePicard.exists_algebraMap_eq_of_mem
/--
info: 'TopComb.BurnsidePicard.exists_algebraMap_eq_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.exists_algebraMap_eq_of_mem

#check @TopComb.BurnsidePicard.finite_ghostQuotient
/--
info: 'TopComb.BurnsidePicard.finite_ghostQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.finite_ghostQuotient

#check @TopComb.BurnsidePicard.subsingleton_pic_ghost
/--
info: 'TopComb.BurnsidePicard.subsingleton_pic_ghost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.subsingleton_pic_ghost

#check @TopComb.BurnsidePicard.subsingleton_pic_burnsideQuotient
/--
info: 'TopComb.BurnsidePicard.subsingleton_pic_burnsideQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.subsingleton_pic_burnsideQuotient

#check @TopComb.BurnsidePicard.units_eq
/--
info: 'TopComb.BurnsidePicard.units_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.units_eq

#check @TopComb.BurnsidePicard.degreeModule
/--
info: 'TopComb.BurnsidePicard.degreeModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.degreeModule

#check @TopComb.BurnsidePicard.mem_degreeModule
/--
info: 'TopComb.BurnsidePicard.mem_degreeModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.mem_degreeModule

#check @TopComb.BurnsidePicard.self_mem_degreeModule
/--
info: 'TopComb.BurnsidePicard.self_mem_degreeModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.self_mem_degreeModule

#check @TopComb.BurnsidePicard.degreeModule_one
/--
info: 'TopComb.BurnsidePicard.degreeModule_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.degreeModule_one

#check @TopComb.BurnsidePicard.degreeModule_mul
/--
info: 'TopComb.BurnsidePicard.degreeModule_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.degreeModule_mul

#check @TopComb.BurnsidePicard.invertible_degreeModule
/--
info: 'TopComb.BurnsidePicard.invertible_degreeModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.invertible_degreeModule

#check @TopComb.BurnsidePicard.burnsidePicEquiv
/--
info: 'TopComb.BurnsidePicard.burnsidePicEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.burnsidePicEquiv

#check @TopComb.BurnsidePicard.burnsidePicEquiv_picardClass
/--
info: 'TopComb.BurnsidePicard.burnsidePicEquiv_picardClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.burnsidePicEquiv_picardClass

#check @TopComb.BurnsidePicard.exists_linearEquiv_degreeModule
/--
info: 'TopComb.BurnsidePicard.exists_linearEquiv_degreeModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.exists_linearEquiv_degreeModule

#check @TopComb.BurnsidePicard.nonempty_linearEquiv_degreeModule_iff
/--
info: 'TopComb.BurnsidePicard.nonempty_linearEquiv_degreeModule_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.nonempty_linearEquiv_degreeModule_iff

#check @TopComb.BurnsidePicard.free_degreeModule_iff
/--
info: 'TopComb.BurnsidePicard.free_degreeModule_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BurnsidePicard.free_degreeModule_iff

#check @TopComb.exists_rep_without_fixed
/--
info: 'TopComb.exists_rep_without_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rep_without_fixed

#check @TopComb.StableClasses.classOfMap_ne_zero
/--
info: 'TopComb.StableClasses.classOfMap_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.classOfMap_ne_zero

#check @TopComb.StableClasses.smashZeroModel
/--
info: 'TopComb.StableClasses.smashZeroModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.smashZeroModel

#check @TopComb.StableClasses.eq_zero_of_trivialRep
/--
info: 'TopComb.StableClasses.eq_zero_of_trivialRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.eq_zero_of_trivialRep

#check @TopComb.stableCohomotopy_eq_zero
/--
info: 'TopComb.stableCohomotopy_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableCohomotopy_eq_zero

#check @TopComb.nontrivial_stableCohomotopy
/--
info: 'TopComb.nontrivial_stableCohomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nontrivial_stableCohomotopy

#check @TopComb.exists_stableCohomotopy_not_iso
/--
info: 'TopComb.exists_stableCohomotopy_not_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stableCohomotopy_not_iso

#check @TopComb.ker_gradingToInt_of_subsingleton
/--
info: 'TopComb.ker_gradingToInt_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ker_gradingToInt_of_subsingleton

#check @TopComb.exists_integerGrading_stableCohomotopy_iff
/--
info: 'TopComb.exists_integerGrading_stableCohomotopy_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_integerGrading_stableCohomotopy_iff

#check @TopComb.tendsto_onePoint_infty_of_norm
/--
info: 'TopComb.tendsto_onePoint_infty_of_norm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tendsto_onePoint_infty_of_norm

#check @TopComb.tendsto_sphereAdd_infty
/--
info: 'TopComb.tendsto_sphereAdd_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tendsto_sphereAdd_infty

#check @TopComb.norm_poleFun
/--
info: 'TopComb.norm_poleFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_poleFun

#check @TopComb.inv_norm_smul_mem_sphere
/--
info: 'TopComb.inv_norm_smul_mem_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inv_norm_smul_mem_sphere

#check @TopComb.poleProj
/--
info: 'TopComb.poleProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleProj

#check @TopComb.poleProj_of_ne
/--
info: 'TopComb.poleProj_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleProj_of_ne

#check @TopComb.poleFun_poleProj
/--
info: 'TopComb.poleFun_poleProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleFun_poleProj

#check @TopComb.poleProj_poleFun
/--
info: 'TopComb.poleProj_poleFun' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleProj_poleFun

#check @TopComb.continuousOn_poleProj
/--
info: 'TopComb.continuousOn_poleProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_poleProj

#check @TopComb.poleProj_isometryCone
/--
info: 'TopComb.poleProj_isometryCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleProj_isometryCone

#check @TopComb.poleProj_poleRadialMap
/--
info: 'TopComb.poleProj_poleRadialMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleProj_poleRadialMap

#check @TopComb.eq_of_poleFun_eq_neg
/--
info: 'TopComb.eq_of_poleFun_eq_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_poleFun_eq_neg

#check @TopComb.eq_zero_of_poleFun_eq_neg
/--
info: 'TopComb.eq_zero_of_poleFun_eq_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_poleFun_eq_neg

#check @TopComb.poleFun_infty_ne_neg
/--
info: 'TopComb.poleFun_infty_ne_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleFun_infty_ne_neg

#check @TopComb.poleSegment
/--
info: 'TopComb.poleSegment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleSegment

#check @TopComb.poleSegment_zero
/--
info: 'TopComb.poleSegment_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleSegment_zero

#check @TopComb.poleSegment_one
/--
info: 'TopComb.poleSegment_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleSegment_one

#check @TopComb.poleSegment_map
/--
info: 'TopComb.poleSegment_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleSegment_map

#check @TopComb.segment_ne_zero
/--
info: 'TopComb.segment_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.segment_ne_zero

#check @TopComb.continuous_poleSegment
/--
info: 'TopComb.continuous_poleSegment' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_poleSegment

#check @TopComb.coneReal
/--
info: 'TopComb.coneReal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneReal

#check @TopComb.continuous_coneReal
/--
info: 'TopComb.continuous_coneReal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_coneReal

#check @TopComb.norm_sq_eq_coneReal
/--
info: 'TopComb.norm_sq_eq_coneReal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_eq_coneReal

#check @TopComb.capHeight
/--
info: 'TopComb.capHeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.capHeight

#check @TopComb.capHeight_of_eq
/--
info: 'TopComb.capHeight_of_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.capHeight_of_eq

#check @TopComb.capHeight_of_ne
/--
info: 'TopComb.capHeight_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.capHeight_of_ne

#check @TopComb.capHeight_congr
/--
info: 'TopComb.capHeight_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.capHeight_congr

#check @TopComb.norm_sq_capHeight
/--
info: 'TopComb.norm_sq_capHeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_sq_capHeight

#check @TopComb.tendsto_capHeight_infty
/--
info: 'TopComb.tendsto_capHeight_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tendsto_capHeight_infty

#check @TopComb.tendsto_capHeight
/--
info: 'TopComb.tendsto_capHeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tendsto_capHeight

#check @TopComb.prodLp
/--
info: 'TopComb.prodLp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.prodLp

#check @TopComb.coneProjection
/--
info: 'TopComb.coneProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneProjection

#check @TopComb.continuous_coneProjection
/--
info: 'TopComb.continuous_coneProjection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_coneProjection

#check @TopComb.coneProjection_isometry
/--
info: 'TopComb.coneProjection_isometry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneProjection_isometry

#check @TopComb.coneProjection_suspMap
/--
info: 'TopComb.coneProjection_suspMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneProjection_suspMap

#check @TopComb.coneUnit
/--
info: 'TopComb.coneUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneUnit

#check @TopComb.poleShift
/--
info: 'TopComb.poleShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleShift

#check @TopComb.continuous_poleShift
/--
info: 'TopComb.continuous_poleShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_poleShift

#check @TopComb.norm_coneUnit
/--
info: 'TopComb.norm_coneUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.norm_coneUnit

#check @TopComb.poleFun_poleShift_ne
/--
info: 'TopComb.poleFun_poleShift_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleFun_poleShift_ne

#check @TopComb.poleFun_coneProjection_ne
/--
info: 'TopComb.poleFun_coneProjection_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.poleFun_coneProjection_ne

#check @TopComb.ShiftSystem
/--
info: 'TopComb.ShiftSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShiftSystem

#check @TopComb.ShiftSystem.p_congr
/--
info: 'TopComb.ShiftSystem.p_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShiftSystem.p_congr

#check @TopComb.ShiftSystem.p_add_app
/--
info: 'TopComb.ShiftSystem.p_add_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShiftSystem.p_add_app

#check @TopComb.ShiftSystem.exists_common
/--
info: 'TopComb.ShiftSystem.exists_common' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShiftSystem.exists_common

#check @TopComb.ShiftSystem.transition
/--
info: 'TopComb.ShiftSystem.transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShiftSystem.transition

#check @TopComb.ShiftSystem.transition_comp
/--
info: 'TopComb.ShiftSystem.transition_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShiftSystem.transition_comp

#check @TopComb.ShiftSystem.transition_comp_app
/--
info: 'TopComb.ShiftSystem.transition_comp_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShiftSystem.transition_comp_app

#check @TopComb.ShiftSystem.transitionMaps
/--
info: 'TopComb.ShiftSystem.transitionMaps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ShiftSystem.transitionMaps

#check @TopComb.StableCohomologyTheory.Comparison
/--
info: 'TopComb.StableCohomologyTheory.Comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.Comparison

#check @TopComb.StableCohomologyTheory.σ_eqToHom
/--
info: 'TopComb.StableCohomologyTheory.σ_eqToHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.σ_eqToHom

#check @TopComb.StableCohomologyTheory.σRep_eqToHom
/--
info: 'TopComb.StableCohomologyTheory.σRep_eqToHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.σRep_eqToHom

#check @TopComb.StableCohomologyTheory.Comparison.map_eq
/--
info: 'TopComb.StableCohomologyTheory.Comparison.map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.Comparison.map_eq

#check @TopComb.StableCohomologyTheory.Comparison.transition
/--
info: 'TopComb.StableCohomologyTheory.Comparison.transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.Comparison.transition

#check @TopComb.StableCohomologyTheory.Comparison.transition_app_comp
/--
info: 'TopComb.StableCohomologyTheory.Comparison.transition_app_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.Comparison.transition_app_comp

#check @TopComb.StableCohomologyTheory.Comparison.transitions
/--
info: 'TopComb.StableCohomologyTheory.Comparison.transitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.Comparison.transitions

#check @TopComb.StableCohomologyTheory.Transitions.pushforward
/--
info: 'TopComb.StableCohomologyTheory.Transitions.pushforward' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.Transitions.pushforward

#check @TopComb.StableCohomologyTheory.Transitions.comparison
/--
info: 'TopComb.StableCohomologyTheory.Transitions.comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.Transitions.comparison

#check @TopComb.StableCohomologyTheory.exists_comparison_iff
/--
info: 'TopComb.StableCohomologyTheory.exists_comparison_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.exists_comparison_iff

#check @TopComb.StableHomologyTheory.Comparison
/--
info: 'TopComb.StableHomologyTheory.Comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.Comparison

#check @TopComb.StableHomologyTheory.σ_eqToHom
/--
info: 'TopComb.StableHomologyTheory.σ_eqToHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.σ_eqToHom

#check @TopComb.StableHomologyTheory.σRep_eqToHom
/--
info: 'TopComb.StableHomologyTheory.σRep_eqToHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.σRep_eqToHom

#check @TopComb.StableHomologyTheory.Comparison.map_eq
/--
info: 'TopComb.StableHomologyTheory.Comparison.map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.Comparison.map_eq

#check @TopComb.StableHomologyTheory.Comparison.transition
/--
info: 'TopComb.StableHomologyTheory.Comparison.transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.Comparison.transition

#check @TopComb.StableHomologyTheory.Comparison.transition_app_comp
/--
info: 'TopComb.StableHomologyTheory.Comparison.transition_app_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.Comparison.transition_app_comp

#check @TopComb.StableHomologyTheory.Comparison.transitions
/--
info: 'TopComb.StableHomologyTheory.Comparison.transitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.Comparison.transitions

#check @TopComb.StableHomologyTheory.Transitions.pushforward
/--
info: 'TopComb.StableHomologyTheory.Transitions.pushforward' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.Transitions.pushforward

#check @TopComb.StableHomologyTheory.Transitions.comparison
/--
info: 'TopComb.StableHomologyTheory.Transitions.comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.Transitions.comparison

#check @TopComb.StableHomologyTheory.exists_comparison_iff
/--
info: 'TopComb.StableHomologyTheory.exists_comparison_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exists_comparison_iff

#check @TopComb.EquivariantStable.integralK
/--
info: 'TopComb.EquivariantStable.integralK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.integralK

#check @TopComb.EquivariantStable.stableK_h
/--
info: 'TopComb.EquivariantStable.stableK_h' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.stableK_h

#check @TopComb.EquivariantStable.line_sub_two_mem
/--
info: 'TopComb.EquivariantStable.line_sub_two_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.line_sub_two_mem

#check @TopComb.EquivariantStable.evenHom
/--
info: 'TopComb.EquivariantStable.evenHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.evenHom

#check @TopComb.EquivariantStable.evenHom_snd
/--
info: 'TopComb.EquivariantStable.evenHom_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.evenHom_snd

#check @TopComb.EquivariantStable.snd_sub_mem
/--
info: 'TopComb.EquivariantStable.snd_sub_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.snd_sub_mem

#check @TopComb.EquivariantStable.periodicityTransitions
/--
info: 'TopComb.EquivariantStable.periodicityTransitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.periodicityTransitions

#check @TopComb.EquivariantStable.stableKTransitions
/--
info: 'TopComb.EquivariantStable.stableKTransitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.stableKTransitions

#check @TopComb.EquivariantStable.stableKThomSystem
/--
info: 'TopComb.EquivariantStable.stableKThomSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.stableKThomSystem

#check @TopComb.EquivariantStable.exists_integerGrading_stableK
/--
info: 'TopComb.EquivariantStable.exists_integerGrading_stableK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantStable.exists_integerGrading_stableK

#check @TopComb.thomShift
/--
info: 'TopComb.thomShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.thomShift

#check @TopComb.thomShift_mk
/--
info: 'TopComb.thomShift_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.thomShift_mk

#check @TopComb.thomShift_injective
/--
info: 'TopComb.thomShift_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.thomShift_injective

#check @TopComb.gradingToInt_apply
/--
info: 'TopComb.gradingToInt_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradingToInt_apply

#check @TopComb.thomShift_mem_ker
/--
info: 'TopComb.thomShift_mem_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.thomShift_mem_ker

#check @TopComb.exists_thomShift_sub
/--
info: 'TopComb.exists_thomShift_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_thomShift_sub

#check @TopComb.StableCohomologyTheory.ThomSystem
/--
info: 'TopComb.StableCohomologyTheory.ThomSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.ThomSystem

#check @TopComb.StableCohomologyTheory.ThomSystem.transitions
/--
info: 'TopComb.StableCohomologyTheory.ThomSystem.transitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.ThomSystem.transitions

#check @TopComb.StableCohomologyTheory.ThomSystem.thomDegree_eq
/--
info: 'TopComb.StableCohomologyTheory.ThomSystem.thomDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.ThomSystem.thomDegree_eq

#check @TopComb.StableCohomologyTheory.ThomSystem.thomIso
/--
info: 'TopComb.StableCohomologyTheory.ThomSystem.thomIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.ThomSystem.thomIso

#check @TopComb.StableCohomologyTheory.ThomSystem.thomIso_comp
/--
info: 'TopComb.StableCohomologyTheory.ThomSystem.thomIso_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.ThomSystem.thomIso_comp

#check @TopComb.StableCohomologyTheory.ThomSystem.thomIso_naturality
/--
info: 'TopComb.StableCohomologyTheory.ThomSystem.thomIso_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.ThomSystem.thomIso_naturality

#check @TopComb.StableCohomologyTheory.Transitions.thomSystem
/--
info: 'TopComb.StableCohomologyTheory.Transitions.thomSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.Transitions.thomSystem

#check @TopComb.StableCohomologyTheory.exists_integerGrading_iff
/--
info: 'TopComb.StableCohomologyTheory.exists_integerGrading_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.exists_integerGrading_iff

#check @TopComb.StableHomologyTheory.ThomSystem
/--
info: 'TopComb.StableHomologyTheory.ThomSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.ThomSystem

#check @TopComb.StableHomologyTheory.ThomSystem.transitions
/--
info: 'TopComb.StableHomologyTheory.ThomSystem.transitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.ThomSystem.transitions

#check @TopComb.StableHomologyTheory.ThomSystem.thomDegree_eq
/--
info: 'TopComb.StableHomologyTheory.ThomSystem.thomDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.ThomSystem.thomDegree_eq

#check @TopComb.StableHomologyTheory.ThomSystem.thomIso
/--
info: 'TopComb.StableHomologyTheory.ThomSystem.thomIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.ThomSystem.thomIso

#check @TopComb.StableHomologyTheory.ThomSystem.thomIso_comp
/--
info: 'TopComb.StableHomologyTheory.ThomSystem.thomIso_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.ThomSystem.thomIso_comp

#check @TopComb.StableHomologyTheory.ThomSystem.thomIso_naturality
/--
info: 'TopComb.StableHomologyTheory.ThomSystem.thomIso_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.ThomSystem.thomIso_naturality

#check @TopComb.StableHomologyTheory.Transitions.thomSystem
/--
info: 'TopComb.StableHomologyTheory.Transitions.thomSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.Transitions.thomSystem

#check @TopComb.StableHomologyTheory.exists_integerGrading_iff
/--
info: 'TopComb.StableHomologyTheory.exists_integerGrading_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.exists_integerGrading_iff

#check @TopComb.EquivariantThom.pull_eq_of_not_antipodal
/--
info: 'TopComb.EquivariantThom.pull_eq_of_not_antipodal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_eq_of_not_antipodal

#check @TopComb.EquivariantThom.pointedBottCoefficient_summand
/--
info: 'TopComb.EquivariantThom.pointedBottCoefficient_summand' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pointedBottCoefficient_summand

#check @TopComb.UnitaryRep.onePointEquivariantHom
/--
info: 'TopComb.UnitaryRep.onePointEquivariantHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.onePointEquivariantHom

#check @TopComb.UnitaryRep.continuous_onePointEquivariantHom
/--
info: 'TopComb.UnitaryRep.continuous_onePointEquivariantHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.continuous_onePointEquivariantHom

#check @TopComb.UnitaryRep.onePointCoefficient
/--
info: 'TopComb.UnitaryRep.onePointCoefficient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.onePointCoefficient

#check @TopComb.UnitaryRep.pull_onePointCoefficient
/--
info: 'TopComb.UnitaryRep.pull_onePointCoefficient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.pull_onePointCoefficient

#check @TopComb.UnitaryRep.onePointCoefficient_comp
/--
info: 'TopComb.UnitaryRep.onePointCoefficient_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.onePointCoefficient_comp

#check @TopComb.UnitaryRep.onePointCoefficient_res
/--
info: 'TopComb.UnitaryRep.onePointCoefficient_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.onePointCoefficient_res

#check @TopComb.UnitaryRep.onePointCoefficient_mul_lambda
/--
info: 'TopComb.UnitaryRep.onePointCoefficient_mul_lambda' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.onePointCoefficient_mul_lambda

#check @TopComb.UnitaryRep.coneProjectionHom
/--
info: 'TopComb.UnitaryRep.coneProjectionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.coneProjectionHom

#check @TopComb.UnitaryRep.continuous_coneProjectionHom
/--
info: 'TopComb.UnitaryRep.continuous_coneProjectionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.continuous_coneProjectionHom

#check @TopComb.UnitaryRep.poleShiftHom
/--
info: 'TopComb.UnitaryRep.poleShiftHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.poleShiftHom

#check @TopComb.UnitaryRep.continuous_poleShiftHom
/--
info: 'TopComb.UnitaryRep.continuous_poleShiftHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.continuous_poleShiftHom

#check @TopComb.UnitaryRep.pull_coneProjectionHom
/--
info: 'TopComb.UnitaryRep.pull_coneProjectionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.pull_coneProjectionHom

#check @TopComb.UnitaryRep.bottCoefficient_suspMap
/--
info: 'TopComb.UnitaryRep.bottCoefficient_suspMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.bottCoefficient_suspMap

#check @TopComb.UnitaryRep.onePointCoefficient_degreeEquation
/--
info: 'TopComb.UnitaryRep.onePointCoefficient_degreeEquation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.onePointCoefficient_degreeEquation

#check @TopComb.UnitaryRep.onePointCoefficient_of_trivial
/--
info: 'TopComb.UnitaryRep.onePointCoefficient_of_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.onePointCoefficient_of_trivial

#check @TopComb.UnitaryRep.map_mem_fixed_orthogonal
/--
info: 'TopComb.UnitaryRep.map_mem_fixed_orthogonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.map_mem_fixed_orthogonal

#check @TopComb.UnitaryRep.complementRep
/--
info: 'TopComb.UnitaryRep.complementRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.complementRep

#check @TopComb.UnitaryRep.onePointInclHom
/--
info: 'TopComb.UnitaryRep.onePointInclHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.onePointInclHom

#check @TopComb.UnitaryRep.continuous_onePointInclHom
/--
info: 'TopComb.UnitaryRep.continuous_onePointInclHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.continuous_onePointInclHom

#check @TopComb.UnitaryRep.pull_onePointIncl_repBottK
/--
info: 'TopComb.UnitaryRep.pull_onePointIncl_repBottK' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.pull_onePointIncl_repBottK

#check @TopComb.UnitaryRep.character_lambda_complementRep
/--
info: 'TopComb.UnitaryRep.character_lambda_complementRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.character_lambda_complementRep

#check @TopComb.UnitaryRep.isOnePointEquivariant_fixed
/--
info: 'TopComb.UnitaryRep.isOnePointEquivariant_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.isOnePointEquivariant_fixed

#check @TopComb.UnitaryRep.fixedOnePointMap_infty
/--
info: 'TopComb.UnitaryRep.fixedOnePointMap_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.fixedOnePointMap_infty

#check @TopComb.UnitaryRep.res_onePointCoefficient_mul_lambda
/--
info: 'TopComb.UnitaryRep.res_onePointCoefficient_mul_lambda' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.res_onePointCoefficient_mul_lambda

#check @TopComb.onePointSmash
/--
info: 'TopComb.onePointSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointSmash

#check @TopComb.onePointSmash_sphereAdd
/--
info: 'TopComb.onePointSmash_sphereAdd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.onePointSmash_sphereAdd

#check @TopComb.continuous_onePointSmash
/--
info: 'TopComb.continuous_onePointSmash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_onePointSmash

#check @TopComb.EquivariantThom.exists_pointedBottCoefficient
/--
info: 'TopComb.EquivariantThom.exists_pointedBottCoefficient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.exists_pointedBottCoefficient

#check @TopComb.EquivariantThom.pointedBottCoefficient
/--
info: 'TopComb.EquivariantThom.pointedBottCoefficient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pointedBottCoefficient

#check @TopComb.EquivariantThom.pull_pointedBottCoefficient
/--
info: 'TopComb.EquivariantThom.pull_pointedBottCoefficient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_pointedBottCoefficient

#check @TopComb.EquivariantThom.pointedBottCoefficient_eq
/--
info: 'TopComb.EquivariantThom.pointedBottCoefficient_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pointedBottCoefficient_eq

#check @TopComb.EquivariantThom.pointedBottCoefficient_congr
/--
info: 'TopComb.EquivariantThom.pointedBottCoefficient_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pointedBottCoefficient_congr

#check @TopComb.EquivariantThom.pointedBottCoefficient_id
/--
info: 'TopComb.EquivariantThom.pointedBottCoefficient_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pointedBottCoefficient_id

#check @TopComb.EquivariantThom.pointedBottCoefficient_infty
/--
info: 'TopComb.EquivariantThom.pointedBottCoefficient_infty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pointedBottCoefficient_infty

#check @TopComb.EquivariantThom.pointedBottCoefficient_comp
/--
info: 'TopComb.EquivariantThom.pointedBottCoefficient_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pointedBottCoefficient_comp

#check @TopComb.EquivariantThom.pointedBottCoefficient_homotopic
/--
info: 'TopComb.EquivariantThom.pointedBottCoefficient_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pointedBottCoefficient_homotopic

#check @TopComb.EquivariantThom.pointedBottCoefficient_linSphereHom
/--
info: 'TopComb.EquivariantThom.pointedBottCoefficient_linSphereHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pointedBottCoefficient_linSphereHom

#check @TopComb.EquivariantThom.pointedBottCoefficient_mul_lambda
/--
info: 'TopComb.EquivariantThom.pointedBottCoefficient_mul_lambda' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pointedBottCoefficient_mul_lambda

#check @TopComb.EquivariantThom.pointedBottCoefficient_mul_lambda_eq_zero
/--
info: 'TopComb.EquivariantThom.pointedBottCoefficient_mul_lambda_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pointedBottCoefficient_mul_lambda_eq_zero

#check @TopComb.EquivariantThom.pointedBottCoefficient_of_smash
/--
info: 'TopComb.EquivariantThom.pointedBottCoefficient_of_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pointedBottCoefficient_of_smash

#check @TopComb.EquivariantThom.onePointSmash_smul
/--
info: 'TopComb.EquivariantThom.onePointSmash_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.onePointSmash_smul

#check @TopComb.EquivariantThom.onePointSmashHom
/--
info: 'TopComb.EquivariantThom.onePointSmashHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.onePointSmashHom

#check @TopComb.EquivariantThom.continuous_onePointSmashHom
/--
info: 'TopComb.EquivariantThom.continuous_onePointSmashHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.continuous_onePointSmashHom

#check @TopComb.EquivariantThom.pointedBottCoefficient_smash
/--
info: 'TopComb.EquivariantThom.pointedBottCoefficient_smash' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pointedBottCoefficient_smash

#check @TopComb.EquivariantThom.pointedBottCoefficient_res
/--
info: 'TopComb.EquivariantThom.pointedBottCoefficient_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pointedBottCoefficient_res

#check @TopComb.EquivariantThom.pull_complexBottK_pointed
/--
info: 'TopComb.EquivariantThom.pull_complexBottK_pointed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.EquivariantThom.pull_complexBottK_pointed

#check @TopComb.UnitaryRep.pointedBottCoefficient_onePointHom
/--
info: 'TopComb.UnitaryRep.pointedBottCoefficient_onePointHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.UnitaryRep.pointedBottCoefficient_onePointHom

#check @TopComb.StableCohomologyTheory.unitOf
/--
info: 'TopComb.StableCohomologyTheory.unitOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.unitOf

#check @TopComb.StableCohomologyTheory.unitOf_self
/--
info: 'TopComb.StableCohomologyTheory.unitOf_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.unitOf_self

#check @TopComb.StableCohomologyTheory.unitOf_mul
/--
info: 'TopComb.StableCohomologyTheory.unitOf_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.unitOf_mul

#check @TopComb.StableCohomologyTheory.unitOf_congr
/--
info: 'TopComb.StableCohomologyTheory.unitOf_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.unitOf_congr

#check @TopComb.StableCohomologyTheory.unitHom
/--
info: 'TopComb.StableCohomologyTheory.unitHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.unitHom

#check @TopComb.StableCohomologyTheory.sign_unitOf
/--
info: 'TopComb.StableCohomologyTheory.sign_unitOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.sign_unitOf

#check @TopComb.StableCohomologyTheory.unit_action_of
/--
info: 'TopComb.StableCohomologyTheory.unit_action_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.unit_action_of

#check @TopComb.StableCohomologyTheory.unitTransitions
/--
info: 'TopComb.StableCohomologyTheory.unitTransitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.unitTransitions
