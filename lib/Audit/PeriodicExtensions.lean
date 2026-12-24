module

import TopComb.Cohomology.PeriodicExtensions.BorelPairLocalization
import TopComb.Cohomology.PeriodicExtensions.CocycleClass
import TopComb.Cohomology.PeriodicExtensions.CoverModel
import TopComb.Cohomology.PeriodicExtensions.CoverModelRing
import TopComb.Cohomology.PeriodicExtensions.CyclicFamilies
import TopComb.Cohomology.PeriodicExtensions.CyclicInduction
import TopComb.Cohomology.PeriodicExtensions.CyclicPeriodicity
import TopComb.Cohomology.PeriodicExtensions.CyclicScalars
import TopComb.Cohomology.PeriodicExtensions.EulerExtension
import TopComb.Cohomology.PeriodicExtensions.ExtGroupCohomology
import TopComb.Cohomology.PeriodicExtensions.ExtensionCocycle
import TopComb.Cohomology.PeriodicExtensions.ExteriorPolynomial
import TopComb.Cohomology.PeriodicExtensions.FreeQuotientComparison
import TopComb.Cohomology.PeriodicExtensions.GradedLocalization
import TopComb.Cohomology.PeriodicExtensions.GysinLinear
import TopComb.Cohomology.PeriodicExtensions.HighDegreeRestriction
import TopComb.Cohomology.PeriodicExtensions.InvariantSpecialization
import TopComb.Cohomology.PeriodicExtensions.SemidirectBorel
import TopComb.Cohomology.PeriodicExtensions.SemidirectCoefficients
import TopComb.Cohomology.PeriodicExtensions.SemidirectCohomologyRing
import TopComb.Cohomology.PeriodicExtensions.SemidirectGrading
import TopComb.Cohomology.PeriodicExtensions.SemidirectQuotient
import TopComb.Cohomology.PeriodicExtensions.SemidirectSpecialization
import TopComb.Cohomology.PeriodicExtensions.TransferInvariants
import TopComb.Cohomology.PeriodicExtensions.TrivialPowerAction
import TopComb.Cohomology.PeriodicExtensions.YonedaClass

/-! # Axiom audit of periodic extensions and of high degrees for finite cyclic groups

Prints the definitions and main results of `Cohomology/PeriodicExtensions/` (the class of the
cellular chain complex of a free sphere in `Ext`, the cohomology of a semidirect product of cyclic
groups and its specialization, and the localization and periodicity theorems for pairs of spaces
with an action of a finite cyclic group, after T. tom Dieck, *Transformation Groups*, Section III.4)
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run
with `lake env lean -DwarningAsError=true Audit/PeriodicExtensions.lean`.
-/

#check @TopComb.PeriodicExtensions.borelInclusion
/--
info: 'TopComb.PeriodicExtensions.borelInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.borelInclusion

#check @TopComb.PeriodicExtensions.IsBorelTautSubset
/--
info: 'TopComb.PeriodicExtensions.IsBorelTautSubset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.IsBorelTautSubset

#check @TopComb.PeriodicExtensions.absoluteLocalIso
/--
info: 'TopComb.PeriodicExtensions.absoluteLocalIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.absoluteLocalIso

#check @TopComb.PeriodicExtensions.relLocalIso
/--
info: 'TopComb.PeriodicExtensions.relLocalIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.relLocalIso

#check @TopComb.PeriodicExtensions.pairLocalIso
/--
info: 'TopComb.PeriodicExtensions.pairLocalIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.pairLocalIso

#check @TopComb.PeriodicExtensions.cocycleClass_surjective
/--
info: 'TopComb.PeriodicExtensions.cocycleClass_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.cocycleClass_surjective

#check @TopComb.PeriodicExtensions.tateClass_augmentation
/--
info: 'TopComb.PeriodicExtensions.tateClass_augmentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.tateClass_augmentation

#check @TopComb.PeriodicExtensions.CoverModel.injective_res
/--
info: 'TopComb.PeriodicExtensions.CoverModel.injective_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.CoverModel.injective_res

#check @TopComb.PeriodicExtensions.CoverModel.mem_range_res_iff
/--
info: 'TopComb.PeriodicExtensions.CoverModel.mem_range_res_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.CoverModel.mem_range_res_iff

#check @TopComb.PeriodicExtensions.CoverModel.average_cup
/--
info: 'TopComb.PeriodicExtensions.CoverModel.average_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.CoverModel.average_cup

#check @TopComb.PeriodicExtensions.CoverModel.resRing
/--
info: 'TopComb.PeriodicExtensions.CoverModel.resRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.CoverModel.resRing

#check @TopComb.PeriodicExtensions.CoverModel.actRing
/--
info: 'TopComb.PeriodicExtensions.CoverModel.actRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.CoverModel.actRing

#check @TopComb.PeriodicExtensions.CoverModel.averageRing
/--
info: 'TopComb.PeriodicExtensions.CoverModel.averageRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.CoverModel.averageRing

#check @TopComb.PeriodicExtensions.nsmul_cyclicClass_eq_zero
/--
info: 'TopComb.PeriodicExtensions.nsmul_cyclicClass_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.nsmul_cyclicClass_eq_zero

#check @TopComb.PeriodicExtensions.IsFiniteInvertibleType
/--
info: 'TopComb.PeriodicExtensions.IsFiniteInvertibleType' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.IsFiniteInvertibleType

#check @TopComb.PeriodicExtensions.singularIsotropy
/--
info: 'TopComb.PeriodicExtensions.singularIsotropy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.singularIsotropy

#check @TopComb.PeriodicExtensions.cyclic_restriction
/--
info: 'TopComb.PeriodicExtensions.cyclic_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.cyclic_restriction

#check @TopComb.PeriodicExtensions.cyclic_restriction_of_vanishing
/--
info: 'TopComb.PeriodicExtensions.cyclic_restriction_of_vanishing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.cyclic_restriction_of_vanishing

#check @TopComb.PeriodicExtensions.isUnit_natCast_center
/--
info: 'TopComb.PeriodicExtensions.isUnit_natCast_center' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.isUnit_natCast_center

#check @TopComb.PeriodicExtensions.borelPart
/--
info: 'TopComb.PeriodicExtensions.borelPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.borelPart

#check @TopComb.PeriodicExtensions.rel_eq_of_homotopicWith
/--
info: 'TopComb.PeriodicExtensions.rel_eq_of_homotopicWith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.rel_eq_of_homotopicWith

#check @TopComb.PeriodicExtensions.circleOrbit
/--
info: 'TopComb.PeriodicExtensions.circleOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.circleOrbit

#check @TopComb.PeriodicExtensions.inducedPart
/--
info: 'TopComb.PeriodicExtensions.inducedPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.inducedPart

#check @TopComb.PeriodicExtensions.inductionMap
/--
info: 'TopComb.PeriodicExtensions.inductionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.inductionMap

#check @TopComb.PeriodicExtensions.bijective_inductionMap
/--
info: 'TopComb.PeriodicExtensions.bijective_inductionMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.bijective_inductionMap

#check @TopComb.PeriodicExtensions.inductionEquiv
/--
info: 'TopComb.PeriodicExtensions.inductionEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.inductionEquiv

#check @TopComb.PeriodicExtensions.cyclicGenerator
/--
info: 'TopComb.PeriodicExtensions.cyclicGenerator' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.cyclicGenerator

#check @TopComb.PeriodicExtensions.cyclicMul
/--
info: 'TopComb.PeriodicExtensions.cyclicMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.cyclicMul

#check @TopComb.PeriodicExtensions.cyclic_high_degree
/--
info: 'TopComb.PeriodicExtensions.cyclic_high_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.cyclic_high_degree

#check @TopComb.PeriodicExtensions.CyclicLocalized
/--
info: 'TopComb.PeriodicExtensions.CyclicLocalized' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.CyclicLocalized

#check @TopComb.PeriodicExtensions.cyclic_high_degree_localization
/--
info: 'TopComb.PeriodicExtensions.cyclic_high_degree_localization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.cyclic_high_degree_localization

#check @TopComb.PeriodicExtensions.exists_class_one
/--
info: 'TopComb.PeriodicExtensions.exists_class_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.exists_class_one

#check @TopComb.PeriodicExtensions.exists_class_two
/--
info: 'TopComb.PeriodicExtensions.exists_class_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.exists_class_two

#check @TopComb.PeriodicExtensions.extClassifying
/--
info: 'TopComb.PeriodicExtensions.extClassifying' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.extClassifying

#check @TopComb.PeriodicExtensions.extClassifying_extensionClass
/--
info: 'TopComb.PeriodicExtensions.extClassifying_extensionClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.extClassifying_extensionClass

#check @TopComb.PeriodicExtensions.extClassifying_topCocycle
/--
info: 'TopComb.PeriodicExtensions.extClassifying_topCocycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.extClassifying_topCocycle

#check @TopComb.PeriodicExtensions.exact_sequence
/--
info: 'TopComb.PeriodicExtensions.exact_sequence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.exact_sequence

#check @TopComb.PeriodicExtensions.PartialMap.topCocycle_unique
/--
info: 'TopComb.PeriodicExtensions.PartialMap.topCocycle_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.PartialMap.topCocycle_unique

#check @TopComb.PeriodicExtensions.cellularExtension
/--
info: 'TopComb.PeriodicExtensions.cellularExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.cellularExtension

#check @TopComb.PeriodicExtensions.extClassifying_cellularExtension
/--
info: 'TopComb.PeriodicExtensions.extClassifying_cellularExtension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.extClassifying_cellularExtension

#check @TopComb.PeriodicExtensions.groupClass_surjective
/--
info: 'TopComb.PeriodicExtensions.groupClass_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.groupClass_surjective

#check @TopComb.PeriodicExtensions.extGroupCohomology
/--
info: 'TopComb.PeriodicExtensions.extGroupCohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.extGroupCohomology

#check @TopComb.PeriodicExtensions.extGroupCohomology_extMk
/--
info: 'TopComb.PeriodicExtensions.extGroupCohomology_extMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.extGroupCohomology_extMk

#check @TopComb.PeriodicExtensions.extMk_augmentation
/--
info: 'TopComb.PeriodicExtensions.extMk_augmentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.extMk_augmentation

#check @TopComb.PeriodicExtensions.IsExteriorPolynomial
/--
info: 'TopComb.PeriodicExtensions.IsExteriorPolynomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.IsExteriorPolynomial

#check @TopComb.PeriodicExtensions.IsExteriorPolynomial.toPolynomial
/--
info: 'TopComb.PeriodicExtensions.IsExteriorPolynomial.toPolynomial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.IsExteriorPolynomial.toPolynomial

#check @TopComb.PeriodicExtensions.IsExteriorPolynomial.isNilpotent_iff
/--
info: 'TopComb.PeriodicExtensions.IsExteriorPolynomial.isNilpotent_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.IsExteriorPolynomial.isNilpotent_iff

#check @TopComb.PeriodicExtensions.IsExteriorPolynomial.adjoin_eq_top
/--
info: 'TopComb.PeriodicExtensions.IsExteriorPolynomial.adjoin_eq_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.IsExteriorPolynomial.adjoin_eq_top

#check @TopComb.PeriodicExtensions.isWeakHomotopyEquivalence_borelMap
/--
info: 'TopComb.PeriodicExtensions.isWeakHomotopyEquivalence_borelMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.isWeakHomotopyEquivalence_borelMap

#check @TopComb.PeriodicExtensions.bijective_cohomology_quotients
/--
info: 'TopComb.PeriodicExtensions.bijective_cohomology_quotients' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.bijective_cohomology_quotients

#check @TopComb.PeriodicExtensions.shiftEnd
/--
info: 'TopComb.PeriodicExtensions.shiftEnd' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.shiftEnd

#check @TopComb.PeriodicExtensions.shiftIter
/--
info: 'TopComb.PeriodicExtensions.shiftIter' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.shiftIter

#check @TopComb.PeriodicExtensions.endLocalIso_degreeMap
/--
info: 'TopComb.PeriodicExtensions.endLocalIso_degreeMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.endLocalIso_degreeMap

#check @TopComb.PeriodicExtensions.localIso_high_degree
/--
info: 'TopComb.PeriodicExtensions.localIso_high_degree' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.localIso_high_degree

#check @TopComb.PeriodicExtensions.gysinMap_absCup
/--
info: 'TopComb.PeriodicExtensions.gysinMap_absCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.gysinMap_absCup

#check @TopComb.PeriodicExtensions.moduleGysin_absCup
/--
info: 'TopComb.PeriodicExtensions.moduleGysin_absCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.moduleGysin_absCup

#check @TopComb.PeriodicExtensions.relativeGysin_relCup
/--
info: 'TopComb.PeriodicExtensions.relativeGysin_relCup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.relativeGysin_relCup

#check @TopComb.PeriodicExtensions.injective_relProj_of_chern
/--
info: 'TopComb.PeriodicExtensions.injective_relProj_of_chern' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.injective_relProj_of_chern

#check @TopComb.PeriodicExtensions.injective_relCup_total
/--
info: 'TopComb.PeriodicExtensions.injective_relCup_total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.injective_relCup_total

#check @TopComb.PeriodicExtensions.injective_cyclicMul_of_dvd
/--
info: 'TopComb.PeriodicExtensions.injective_cyclicMul_of_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.injective_cyclicMul_of_dvd

#check @TopComb.PeriodicExtensions.cyclic_restriction_prime
/--
info: 'TopComb.PeriodicExtensions.cyclic_restriction_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.cyclic_restriction_prime

#check @TopComb.PeriodicExtensions.InvariantAlgebra
/--
info: 'TopComb.PeriodicExtensions.InvariantAlgebra' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.InvariantAlgebra

#check @TopComb.PeriodicExtensions.InvariantAlgebra.surjective_comp
/--
info: 'TopComb.PeriodicExtensions.InvariantAlgebra.surjective_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.InvariantAlgebra.surjective_comp

#check @TopComb.PeriodicExtensions.InvariantAlgebra.comp_eq_zero_of_mem
/--
info: 'TopComb.PeriodicExtensions.InvariantAlgebra.comp_eq_zero_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.InvariantAlgebra.comp_eq_zero_of_mem

#check @TopComb.PeriodicExtensions.baseModel
/--
info: 'TopComb.PeriodicExtensions.baseModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.baseModel

#check @TopComb.PeriodicExtensions.borelModel
/--
info: 'TopComb.PeriodicExtensions.borelModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.borelModel

#check @TopComb.PeriodicExtensions.act_pull_base
/--
info: 'TopComb.PeriodicExtensions.act_pull_base' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.act_pull_base

#check @TopComb.PeriodicExtensions.sum_scalar_pow
/--
info: 'TopComb.PeriodicExtensions.sum_scalar_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.sum_scalar_pow

#check @TopComb.PeriodicExtensions.sum_pow_scalar
/--
info: 'TopComb.PeriodicExtensions.sum_pow_scalar' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.sum_pow_scalar

#check @TopComb.PeriodicExtensions.act_one_eq
/--
info: 'TopComb.PeriodicExtensions.act_one_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.act_one_eq

#check @TopComb.PeriodicExtensions.act_two_eq
/--
info: 'TopComb.PeriodicExtensions.act_two_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.act_two_eq

#check @TopComb.PeriodicExtensions.act_tPow
/--
info: 'TopComb.PeriodicExtensions.act_tPow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.act_tPow

#check @TopComb.PeriodicExtensions.act_tPow_cup
/--
info: 'TopComb.PeriodicExtensions.act_tPow_cup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.act_tPow_cup

#check @TopComb.PeriodicExtensions.isExteriorPolynomial_of_classes
/--
info: 'TopComb.PeriodicExtensions.isExteriorPolynomial_of_classes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.isExteriorPolynomial_of_classes

#check @TopComb.PeriodicExtensions.mem_range_aeval_iff
/--
info: 'TopComb.PeriodicExtensions.mem_range_aeval_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.mem_range_aeval_iff

#check @TopComb.PeriodicExtensions.evalOne_eq_zero
/--
info: 'TopComb.PeriodicExtensions.evalOne_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.evalOne_eq_zero

#check @TopComb.PeriodicExtensions.isExteriorPolynomial_semidirect
/--
info: 'TopComb.PeriodicExtensions.isExteriorPolynomial_semidirect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.isExteriorPolynomial_semidirect

#check @TopComb.PeriodicExtensions.gradedPart
/--
info: 'TopComb.PeriodicExtensions.gradedPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.gradedPart

#check @TopComb.PeriodicExtensions.mem_gradedPart_iff_exists
/--
info: 'TopComb.PeriodicExtensions.mem_gradedPart_iff_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.mem_gradedPart_iff_exists

#check @TopComb.PeriodicExtensions.isQuotientCoveringMap_orbLift
/--
info: 'TopComb.PeriodicExtensions.isQuotientCoveringMap_orbLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.isQuotientCoveringMap_orbLift

#check @TopComb.PeriodicExtensions.semidirectEta
/--
info: 'TopComb.PeriodicExtensions.semidirectEta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.semidirectEta

#check @TopComb.PeriodicExtensions.semidirectSpecialization
/--
info: 'TopComb.PeriodicExtensions.semidirectSpecialization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.semidirectSpecialization

#check @TopComb.PeriodicExtensions.semidirectSpecializationEquiv
/--
info: 'TopComb.PeriodicExtensions.semidirectSpecializationEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.semidirectSpecializationEquiv

#check @TopComb.PeriodicExtensions.map_transfer
/--
info: 'TopComb.PeriodicExtensions.map_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.map_transfer

#check @TopComb.PeriodicExtensions.transfer_map
/--
info: 'TopComb.PeriodicExtensions.transfer_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.transfer_map

#check @TopComb.PeriodicExtensions.mem_range_map_iff
/--
info: 'TopComb.PeriodicExtensions.mem_range_map_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.mem_range_map_iff

#check @TopComb.PeriodicExtensions.PowerCircle
/--
info: 'TopComb.PeriodicExtensions.PowerCircle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.PowerCircle

#check @TopComb.PeriodicExtensions.chern_powerMap
/--
info: 'TopComb.PeriodicExtensions.chern_powerMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.chern_powerMap

#check @TopComb.PeriodicExtensions.injective_rel_powerProj
/--
info: 'TopComb.PeriodicExtensions.injective_rel_powerProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.injective_rel_powerProj

#check @TopComb.PeriodicExtensions.injective_mulT_power
/--
info: 'TopComb.PeriodicExtensions.injective_mulT_power' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.injective_mulT_power

#check @TopComb.PeriodicExtensions.injective_mulT_trivial
/--
info: 'TopComb.PeriodicExtensions.injective_mulT_trivial' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.injective_mulT_trivial

#check @TopComb.PeriodicExtensions.injective_mulT_of_roots
/--
info: 'TopComb.PeriodicExtensions.injective_mulT_of_roots' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.injective_mulT_of_roots

#check @TopComb.PeriodicExtensions.extensionClass
/--
info: 'TopComb.PeriodicExtensions.extensionClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.extensionClass

#check @TopComb.PeriodicExtensions.PartialMap.extensionClass_eq
/--
info: 'TopComb.PeriodicExtensions.PartialMap.extensionClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.PartialMap.extensionClass_eq

#check @TopComb.PeriodicExtensions.PartialMap.euler_eq
/--
info: 'TopComb.PeriodicExtensions.PartialMap.euler_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.PartialMap.euler_eq

#check @TopComb.PeriodicExtensions.PartialMap.nonempty
/--
info: 'TopComb.PeriodicExtensions.PartialMap.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.PartialMap.nonempty
