module

import TopComb.CechBorel.PullbackIdentities
import TopComb.BorelCech.CircleExamples.FreeOutside
import TopComb.BorelCech.CircleExamples.OddClasses
import TopComb.BorelCech.CircleExamples.EquivariantEmbeddings
import TopComb.BorelCech.CircleExamples.SphereFactors
import TopComb.BorelCech.CircleExamples.WeightSpheres
import TopComb.BorelCech.CircleExamples.OrbitRestriction
import TopComb.BorelCech.CircleExamples.SpecialUnitaryConjugation
import TopComb.BorelCech.CircleExamples.SphereProductAction
import TopComb.BorelCech.CircleExamples.SphereProductClasses
import TopComb.BorelCech.CircleExamples.SphereProductExtension
import TopComb.BorelCech.CircleExamples.SphereProductEquivalence
import TopComb.BorelCech.CircleExamples.SphereProductConstruction
import TopComb.BorelCech.CircleExamples.OddSphereProductFibre
import TopComb.BorelCech.CircleExamples.AntipodalMap
import TopComb.BorelCech.CircleExamples.DegreeOneMap
import TopComb.BorelCech.CircleExamples.OrthogonalSphereBundle
import TopComb.BorelCech.CircleExamples.TangentRotation
import TopComb.BorelCech.CircleExamples.TangentRotationRanks
import TopComb.BorelCech.CircleExamples.RationalSphereProducts
import TopComb.BorelCech.CircleExamples.TangentRotationExample
import TopComb.BorelCech.CircleExamples.TangentRotationProducts

/-! # Axiom audit of the library: circle actions on products of spheres and on `SU(3)`

Prints the statements on the examples of circle actions of Bredon, *Introduction to Compact
Transformation Groups*, Section VII.10 (pp. 422, 425) and Exercises VII.14 and VII.17 (p. 430),
and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CircleExamples.lean`. -/

#check TopComb.BorelCech.isBijectiveOver_toOrbitsOver_of_free
/-- info: 'TopComb.BorelCech.isBijectiveOver_toOrbitsOver_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.isBijectiveOver_toOrbitsOver_of_free

#check TopComb.BorelCech.bijective_fromOrbits_circle_of_free
/-- info: 'TopComb.BorelCech.bijective_fromOrbits_circle_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_fromOrbits_circle_of_free

#check TopComb.BorelCech.exists_tPow_eq_zero_of_forall_free
/-- info: 'TopComb.BorelCech.exists_tPow_eq_zero_of_forall_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_tPow_eq_zero_of_forall_free

#check TopComb.BorelCech.exists_tPow_eq_zero_of_free
/-- info: 'TopComb.BorelCech.exists_tPow_eq_zero_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_tPow_eq_zero_of_free

#check TopComb.BorelCech.surjective_restrict_of_free
/-- info: 'TopComb.BorelCech.surjective_restrict_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.surjective_restrict_of_free

#check TopComb.BorelCech.toFibre_pull
/-- info: 'TopComb.BorelCech.toFibre_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toFibre_pull

#check TopComb.BorelCech.pull_tMul
/-- info: 'TopComb.BorelCech.pull_tMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.pull_tMul

#check TopComb.BorelCech.pull_pull
/-- info: 'TopComb.BorelCech.pull_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.pull_pull

#check TopComb.BorelCech.pull_id
/-- info: 'TopComb.BorelCech.pull_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.pull_id

#check TopComb.BorelCech.toFibre_ofFibre
/-- info: 'TopComb.BorelCech.toFibre_ofFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toFibre_ofFibre

#check TopComb.BorelCech.pull_ofFibre
/-- info: 'TopComb.BorelCech.pull_ofFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.pull_ofFibre

#check TopComb.BorelCech.bijective_pull_homeomorph
/-- info: 'TopComb.BorelCech.bijective_pull_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_pull_homeomorph

#check TopComb.BorelCech.exists_eq_tMul
/-- info: 'TopComb.BorelCech.exists_eq_tMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_eq_tMul

#check TopComb.BorelCech.toFibre_tMul
/-- info: 'TopComb.BorelCech.toFibre_tMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toFibre_tMul

#check TopComb.BorelCech.injective_toFibre
/-- info: 'TopComb.BorelCech.injective_toFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_toFibre

#check TopComb.BorelCech.injective_tMul
/-- info: 'TopComb.BorelCech.injective_tMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_tMul

#check TopComb.BorelCech.tMul_tPowClass
/-- info: 'TopComb.BorelCech.tMul_tPowClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.tMul_tPowClass

#check TopComb.BorelCech.eq_zero_of_smul_tPowClass
/-- info: 'TopComb.BorelCech.eq_zero_of_smul_tPowClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eq_zero_of_smul_tPowClass

#check TopComb.BorelCech.exists_eq_smul_tPowClass
/-- info: 'TopComb.BorelCech.exists_eq_smul_tPowClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_eq_smul_tPowClass

#check TopComb.BorelCech.surjective_toFibre_of_odd
/-- info: 'TopComb.BorelCech.surjective_toFibre_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.surjective_toFibre_of_odd

#check TopComb.BorelCech.injective_toFibre_of_odd
/-- info: 'TopComb.BorelCech.injective_toFibre_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_toFibre_of_odd

#check TopComb.BorelCech.injective_tMul_of_trivial
/-- info: 'TopComb.BorelCech.injective_tMul_of_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_tMul_of_trivial

#check TopComb.BorelCech.eq_ofFibre_one
/-- info: 'TopComb.BorelCech.eq_ofFibre_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eq_ofFibre_one

#check TopComb.BorelCech.exists_eq_three
/-- info: 'TopComb.BorelCech.exists_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_eq_three

#check TopComb.BorelCech.tMul_ofFibre_injective
/-- info: 'TopComb.BorelCech.tMul_ofFibre_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.tMul_ofFibre_injective

#check TopComb.BorelCech.TrivialSpace.smul_eq
/-- info: 'TopComb.BorelCech.TrivialSpace.smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TrivialSpace.smul_eq

#check TopComb.BorelCech.TrivialSpace.fibre_oneTensor
/-- info: 'TopComb.BorelCech.TrivialSpace.fibre_oneTensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TrivialSpace.fibre_oneTensor

#check TopComb.BorelCech.TrivialSpace.map_smul
/-- info: 'TopComb.BorelCech.TrivialSpace.map_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TrivialSpace.map_smul

#check TopComb.BorelCech.TrivialSpace.pull_oneTensor
/-- info: 'TopComb.BorelCech.TrivialSpace.pull_oneTensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TrivialSpace.pull_oneTensor

#check TopComb.BorelCech.TrivialSpace.fibre_tMul
/-- info: 'TopComb.BorelCech.TrivialSpace.fibre_tMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TrivialSpace.fibre_tMul

#check TopComb.BorelCech.TrivialSpace.injective_tMul
/-- info: 'TopComb.BorelCech.TrivialSpace.injective_tMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TrivialSpace.injective_tMul

#check TopComb.BorelCech.TrivialSpace.exists_eq_three
/-- info: 'TopComb.BorelCech.TrivialSpace.exists_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TrivialSpace.exists_eq_three

#check TopComb.BorelCech.TrivialSpace.oneTensor_add_tMul_inj
/-- info: 'TopComb.BorelCech.TrivialSpace.oneTensor_add_tMul_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TrivialSpace.oneTensor_add_tMul_inj

#check TopComb.BorelCech.TrivialSpace.eq_of_oneTensor_add_eq_tMul
/-- info: 'TopComb.BorelCech.TrivialSpace.eq_of_oneTensor_add_eq_tMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TrivialSpace.eq_of_oneTensor_add_eq_tMul

#check TopComb.BorelCech.TrivialSpace.injective_tMul_oneTensor
/-- info: 'TopComb.BorelCech.TrivialSpace.injective_tMul_oneTensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TrivialSpace.injective_tMul_oneTensor

#check TopComb.BorelCech.surjective_pull_of_free
/-- info: 'TopComb.BorelCech.surjective_pull_of_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.surjective_pull_of_free

#check TopComb.BorelCech.exists_toFibre_ringCup
/-- info: 'TopComb.BorelCech.exists_toFibre_ringCup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_toFibre_ringCup

#check TopComb.BorelCech.toFibre_powPull
/-- info: 'TopComb.BorelCech.toFibre_powPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.toFibre_powPull

#check TopComb.BorelCech.powPull_tMul
/-- info: 'TopComb.BorelCech.powPull_tMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.powPull_tMul

#check TopComb.BorelCech.powPull_ofFibre
/-- info: 'TopComb.BorelCech.powPull_ofFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.powPull_ofFibre

#check TopComb.BorelCech.pull_powPull
/-- info: 'TopComb.BorelCech.pull_powPull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.pull_powPull

#check TopComb.BorelCech.powPull_pull
/-- info: 'TopComb.BorelCech.powPull_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.powPull_pull

#check TopComb.BorelCech.powPull_oneTensor
/-- info: 'TopComb.BorelCech.powPull_oneTensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.powPull_oneTensor

#check TopComb.BorelCech.powCoeff_one
/-- info: 'TopComb.BorelCech.powCoeff_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.powCoeff_one

#check TopComb.BorelCech.natAbs_powCoeff
/-- info: 'TopComb.BorelCech.natAbs_powCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.natAbs_powCoeff

#check TopComb.Cech.groupMap_const
/-- info: 'TopComb.Cech.groupMap_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_const

#check TopComb.Cech.groupMap_congr
/-- info: 'TopComb.Cech.groupMap_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_congr

#check TopComb.Cech.groupMap_groupMap
/-- info: 'TopComb.Cech.groupMap_groupMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_groupMap

#check TopComb.Cech.groupMap_eq_self
/-- info: 'TopComb.Cech.groupMap_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_eq_self

#check TopComb.Cech.groupMap_slice_left
/-- info: 'TopComb.Cech.groupMap_slice_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_slice_left

#check TopComb.Cech.groupMap_slice_right
/-- info: 'TopComb.Cech.groupMap_slice_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_slice_right

#check TopComb.Cech.crossMap_lof
/-- info: 'TopComb.Cech.crossMap_lof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.crossMap_lof

#check TopComb.Cech.mem_of_surjective_crossMap
/-- info: 'TopComb.Cech.mem_of_surjective_crossMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_of_surjective_crossMap

#check TopComb.Cech.groupMap_crossClass
/-- info: 'TopComb.Cech.groupMap_crossClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_crossClass

#check TopComb.Cech.IsGenerator.map
/-- info: 'TopComb.Cech.IsGenerator.map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsGenerator.map

#check TopComb.Cech.IsGenerator.of_map
/-- info: 'TopComb.Cech.IsGenerator.of_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsGenerator.of_map

#check TopComb.Cech.crossClass_mem
/-- info: 'TopComb.Cech.crossClass_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.crossClass_mem

#check TopComb.Cech.eq_zero_of_smul_crossClass
/-- info: 'TopComb.Cech.eq_zero_of_smul_crossClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.eq_zero_of_smul_crossClass

#check TopComb.Cech.IsRoundSphere.of_homeomorph
/-- info: 'TopComb.Cech.IsRoundSphere.of_homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.of_homeomorph

#check TopComb.Cech.IsRoundSphere.sphere
/-- info: 'TopComb.Cech.IsRoundSphere.sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.sphere

#check TopComb.Cech.IsRoundSphere.isIntCohomologySphere
/-- info: 'TopComb.Cech.IsRoundSphere.isIntCohomologySphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.isIntCohomologySphere

#check TopComb.Cech.IsRoundSphere.surjective_smul_one
/-- info: 'TopComb.Cech.IsRoundSphere.surjective_smul_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.surjective_smul_one

#check TopComb.Cech.IsRoundSphere.subsingleton
/-- info: 'TopComb.Cech.IsRoundSphere.subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.subsingleton

#check TopComb.Cech.IsRoundSphere.nonempty_topEquiv
/-- info: 'TopComb.Cech.IsRoundSphere.nonempty_topEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.nonempty_topEquiv

#check TopComb.Cech.IsRoundSphere.induction_prod
/-- info: 'TopComb.Cech.IsRoundSphere.induction_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.induction_prod

#check TopComb.Cech.IsRoundSphere.exists_eq_add
/-- info: 'TopComb.Cech.IsRoundSphere.exists_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.exists_eq_add

#check TopComb.Cech.IsRoundSphere.bijective_fst
/-- info: 'TopComb.Cech.IsRoundSphere.bijective_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.bijective_fst

#check TopComb.Cech.IsRoundSphere.bijective_snd
/-- info: 'TopComb.Cech.IsRoundSphere.bijective_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.bijective_snd

#check TopComb.Cech.IsRoundSphere.subsingleton_prod
/-- info: 'TopComb.Cech.IsRoundSphere.subsingleton_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.subsingleton_prod

#check TopComb.Cech.IsRoundSphere.eq_zero_of_zsmul_cross
/-- info: 'TopComb.Cech.IsRoundSphere.eq_zero_of_zsmul_cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.eq_zero_of_zsmul_cross

#check TopComb.BorelCech.normSq_coeComplex
/-- info: 'TopComb.BorelCech.normSq_coeComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.normSq_coeComplex

#check TopComb.BorelCech.continuous_quaternion_mk
/-- info: 'TopComb.BorelCech.continuous_quaternion_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.continuous_quaternion_mk

#check TopComb.BorelCech.continuous_coeComplex
/-- info: 'TopComb.BorelCech.continuous_coeComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.continuous_coeComplex

#check TopComb.BorelCech.coe_circleQuaternion
/-- info: 'TopComb.BorelCech.coe_circleQuaternion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.coe_circleQuaternion

#check TopComb.BorelCech.continuous_circleQuaternion
/-- info: 'TopComb.BorelCech.continuous_circleQuaternion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.continuous_circleQuaternion

#check TopComb.BorelCech.injective_circleQuaternion
/-- info: 'TopComb.BorelCech.injective_circleQuaternion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_circleQuaternion

#check TopComb.BorelCech.mem_range_circleQuaternion
/-- info: 'TopComb.BorelCech.mem_range_circleQuaternion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.mem_range_circleQuaternion

#check TopComb.BorelCech.turn_one
/-- info: 'TopComb.BorelCech.turn_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.turn_one

#check TopComb.BorelCech.turn_mul
/-- info: 'TopComb.BorelCech.turn_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.turn_mul

#check TopComb.BorelCech.normSq_turn
/-- info: 'TopComb.BorelCech.normSq_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.normSq_turn

#check TopComb.BorelCech.turn_mem_unitary
/-- info: 'TopComb.BorelCech.turn_mem_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.turn_mem_unitary

#check Continuous.quaternionTurn
/-- info: 'Continuous.quaternionTurn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Continuous.quaternionTurn

#check TopComb.BorelCech.circle_conj_eq_turn
/-- info: 'TopComb.BorelCech.circle_conj_eq_turn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circle_conj_eq_turn

#check TopComb.BorelCech.WeightSphere.ext
/-- info: 'TopComb.BorelCech.WeightSphere.ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.WeightSphere.ext

#check TopComb.BorelCech.WeightSphere.continuous_val
/-- info: 'TopComb.BorelCech.WeightSphere.continuous_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.WeightSphere.continuous_val

#check TopComb.BorelCech.WeightSphere.continuous_mk
/-- info: 'TopComb.BorelCech.WeightSphere.continuous_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.WeightSphere.continuous_mk

#check TopComb.BorelCech.WeightSphere.val_smul
/-- info: 'TopComb.BorelCech.WeightSphere.val_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.WeightSphere.val_smul

#check TopComb.BorelCech.WeightSphere.isRoundSphere_unitary
/-- info: 'TopComb.BorelCech.WeightSphere.isRoundSphere_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.WeightSphere.isRoundSphere_unitary

#check TopComb.BorelCech.WeightSphere.isRoundSphere
/-- info: 'TopComb.BorelCech.WeightSphere.isRoundSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.WeightSphere.isRoundSphere

#check TopComb.BorelCech.WeightSphere.isRoundSphere_circle
/-- info: 'TopComb.BorelCech.WeightSphere.isRoundSphere_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.WeightSphere.isRoundSphere_circle

#check TopComb.BorelCech.WeightSphere.smul_circle
/-- info: 'TopComb.BorelCech.WeightSphere.smul_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.WeightSphere.smul_circle

#check TopComb.BorelCech.WeightSphere.inclCircle_smul
/-- info: 'TopComb.BorelCech.WeightSphere.inclCircle_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.WeightSphere.inclCircle_smul

#check TopComb.BorelCech.WeightSphere.free_of_notMem
/-- info: 'TopComb.BorelCech.WeightSphere.free_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.WeightSphere.free_of_notMem

#check TopComb.BorelCech.WeightSphere.bijective_fibre
/-- info: 'TopComb.BorelCech.WeightSphere.bijective_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.WeightSphere.bijective_fibre

#check TopComb.BorelCech.WeightSphere.surjective_pull_inclCircle
/-- info: 'TopComb.BorelCech.WeightSphere.surjective_pull_inclCircle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.WeightSphere.surjective_pull_inclCircle

#check TopComb.BorelCech.WeightSphere.exists_eq_tMul_oneTensor
/-- info: 'TopComb.BorelCech.WeightSphere.exists_eq_tMul_oneTensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.WeightSphere.exists_eq_tMul_oneTensor

#check TopComb.BorelCech.WeightSphere.exists_equiv
/-- info: 'TopComb.BorelCech.WeightSphere.exists_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.WeightSphere.exists_equiv

#check TopComb.BorelCech.eq_groupMap_fst_of_slice
/-- info: 'TopComb.BorelCech.eq_groupMap_fst_of_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eq_groupMap_fst_of_slice

#check TopComb.BorelCech.bijective_boundary_three
/-- info: 'TopComb.BorelCech.bijective_boundary_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_boundary_three

#check TopComb.BorelCech.bijective_groupMap_zero
/-- info: 'TopComb.BorelCech.bijective_groupMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_groupMap_zero

#check TopComb.BorelCech.bijective_groupMap_orbit
/-- info: 'TopComb.BorelCech.bijective_groupMap_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_groupMap_orbit

#check TopComb.BorelCech.bijective_groupMap_quaternionBlock
/-- info: 'TopComb.BorelCech.bijective_groupMap_quaternionBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_groupMap_quaternionBlock

#check TopComb.BorelCech.conjWeight_mul_star
/-- info: 'TopComb.BorelCech.conjWeight_mul_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.conjWeight_mul_star

#check TopComb.BorelCech.conjWeight_mul
/-- info: 'TopComb.BorelCech.conjWeight_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.conjWeight_mul

#check TopComb.BorelCech.conj_mem
/-- info: 'TopComb.BorelCech.conj_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.conj_mem

#check TopComb.BorelCech.circleConj_apply
/-- info: 'TopComb.BorelCech.circleConj_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleConj_apply

#check TopComb.BorelCech.continuousSMul_circleConj
/-- info: 'TopComb.BorelCech.continuousSMul_circleConj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.continuousSMul_circleConj

#check TopComb.BorelCech.block_of_smul_eq
/-- info: 'TopComb.BorelCech.block_of_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.block_of_smul_eq

#check TopComb.BorelCech.smul_eq_of_block
/-- info: 'TopComb.BorelCech.smul_eq_of_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.smul_eq_of_block

#check TopComb.BorelCech.circleConj_free
/-- info: 'TopComb.BorelCech.circleConj_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.circleConj_free

#check TopComb.BorelCech.coe_quaternionBlock
/-- info: 'TopComb.BorelCech.coe_quaternionBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.coe_quaternionBlock

#check TopComb.BorelCech.coe_upperBlock
/-- info: 'TopComb.BorelCech.coe_upperBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.coe_upperBlock

#check TopComb.BorelCech.coe_upperBlock_circle
/-- info: 'TopComb.BorelCech.coe_upperBlock_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.coe_upperBlock_circle

#check TopComb.BorelCech.upperBlock_mul
/-- info: 'TopComb.BorelCech.upperBlock_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.upperBlock_mul

#check TopComb.BorelCech.upperBlock_one
/-- info: 'TopComb.BorelCech.upperBlock_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.upperBlock_one

#check TopComb.BorelCech.continuous_upperBlock
/-- info: 'TopComb.BorelCech.continuous_upperBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.continuous_upperBlock

#check TopComb.BorelCech.bijective_groupMap_upperBlock
/-- info: 'TopComb.BorelCech.bijective_groupMap_upperBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_groupMap_upperBlock

#check TopComb.BorelCech.upperSphere_smul
/-- info: 'TopComb.BorelCech.upperSphere_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.upperSphere_smul

#check TopComb.BorelCech.conjFixedMap_apply
/-- info: 'TopComb.BorelCech.conjFixedMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.conjFixedMap_apply

#check TopComb.BorelCech.conjFixedMap_block
/-- info: 'TopComb.BorelCech.conjFixedMap_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.conjFixedMap_block

#check TopComb.BorelCech.conjFixedMap_smul
/-- info: 'TopComb.BorelCech.conjFixedMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.conjFixedMap_smul

#check TopComb.BorelCech.conjFixedMap_zero
/-- info: 'TopComb.BorelCech.conjFixedMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.conjFixedMap_zero

#check TopComb.BorelCech.injective_conjFixedMap
/-- info: 'TopComb.BorelCech.injective_conjFixedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.injective_conjFixedMap

#check TopComb.BorelCech.range_conjFixedMap
/-- info: 'TopComb.BorelCech.range_conjFixedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.range_conjFixedMap

#check TopComb.BorelCech.conjFixedHomeomorph
/-- info: 'TopComb.BorelCech.conjFixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.conjFixedHomeomorph

#check TopComb.BorelCech.cohomology_specialUnitary_three
/-- info: 'TopComb.BorelCech.cohomology_specialUnitary_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.cohomology_specialUnitary_three

#check TopComb.BorelCech.bijective_toFibre_specialUnitary
/-- info: 'TopComb.BorelCech.bijective_toFibre_specialUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.bijective_toFibre_specialUnitary

#check TopComb.BorelCech.pull_circleSlice
/-- info: 'TopComb.BorelCech.pull_circleSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.pull_circleSlice

#check TopComb.BorelCech.continuous_conjFixedMap
/-- info: 'TopComb.BorelCech.continuous_conjFixedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.continuous_conjFixedMap

#check TopComb.BorelCech.groupMap_conjFixedMap
/-- info: 'TopComb.BorelCech.groupMap_conjFixedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.groupMap_conjFixedMap

#check TopComb.BorelCech.exists_equiv_specialUnitary
/-- info: 'TopComb.BorelCech.exists_equiv_specialUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_equiv_specialUnitary

#check TopComb.BorelCech.exists_generators_specialUnitary
/-- info: 'TopComb.BorelCech.exists_generators_specialUnitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_generators_specialUnitary

#check TopComb.BorelCech.WeightSphere.smul_two
/-- info: 'TopComb.BorelCech.WeightSphere.smul_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.WeightSphere.smul_two

#check TopComb.BorelCech.TwistedProduct.mk_fst_snd
/-- info: 'TopComb.BorelCech.TwistedProduct.mk_fst_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.mk_fst_snd

#check TopComb.BorelCech.TwistedProduct.continuous_fst
/-- info: 'TopComb.BorelCech.TwistedProduct.continuous_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.continuous_fst

#check TopComb.BorelCech.TwistedProduct.continuous_snd
/-- info: 'TopComb.BorelCech.TwistedProduct.continuous_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.continuous_snd

#check TopComb.BorelCech.TwistedProduct.continuous_mk
/-- info: 'TopComb.BorelCech.TwistedProduct.continuous_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.continuous_mk

#check TopComb.BorelCech.TwistedProduct.smul_mk
/-- info: 'TopComb.BorelCech.TwistedProduct.smul_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.smul_mk

#check TopComb.BorelCech.TwistedProduct.homeomorph
/-- info: 'TopComb.BorelCech.TwistedProduct.homeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.homeomorph

#check TopComb.BorelCech.TwistedProduct.homeomorph_smul
/-- info: 'TopComb.BorelCech.TwistedProduct.homeomorph_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.homeomorph_smul

#check TopComb.BorelCech.TwistedProduct.smul_eq_iff
/-- info: 'TopComb.BorelCech.TwistedProduct.smul_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.smul_eq_iff

#check TopComb.BorelCech.TwistedProduct.fixedMap_apply
/-- info: 'TopComb.BorelCech.TwistedProduct.fixedMap_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.fixedMap_apply

#check TopComb.BorelCech.TwistedProduct.fixedMap_smul
/-- info: 'TopComb.BorelCech.TwistedProduct.fixedMap_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.fixedMap_smul

#check TopComb.BorelCech.TwistedProduct.injective_fixedMap
/-- info: 'TopComb.BorelCech.TwistedProduct.injective_fixedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.injective_fixedMap

#check TopComb.BorelCech.TwistedProduct.mem_range_of_commute_I
/-- info: 'TopComb.BorelCech.TwistedProduct.mem_range_of_commute_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.mem_range_of_commute_I

#check TopComb.BorelCech.TwistedProduct.range_fixedMap
/-- info: 'TopComb.BorelCech.TwistedProduct.range_fixedMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.range_fixedMap

#check TopComb.BorelCech.TwistedProduct.fixedHomeomorph
/-- info: 'TopComb.BorelCech.TwistedProduct.fixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.fixedHomeomorph

#check TopComb.BorelCech.TwistedProduct.forall_smul_eq_iff
/-- info: 'TopComb.BorelCech.TwistedProduct.forall_smul_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.forall_smul_eq_iff

#check TopComb.Cech.groupMap_toSpanSingleton_one
/-- info: 'TopComb.Cech.groupMap_toSpanSingleton_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_toSpanSingleton_one

#check TopComb.Cech.IsRoundSphere.surjective_smul_one_prod
/-- info: 'TopComb.Cech.IsRoundSphere.surjective_smul_one_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.surjective_smul_one_prod

#check TopComb.Cech.groupMap_mul_unitQuaternion
/-- info: 'TopComb.Cech.groupMap_mul_unitQuaternion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_mul_unitQuaternion

#check TopComb.BorelCech.TwistedProduct.continuous_quot
/-- info: 'TopComb.BorelCech.TwistedProduct.continuous_quot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.continuous_quot

#check TopComb.BorelCech.TwistedProduct.prodHomeomorph_apply
/-- info: 'TopComb.BorelCech.TwistedProduct.prodHomeomorph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.prodHomeomorph_apply

#check TopComb.BorelCech.TwistedProduct.subsingleton_cohomology
/-- info: 'TopComb.BorelCech.TwistedProduct.subsingleton_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.subsingleton_cohomology

#check TopComb.BorelCech.TwistedProduct.surjective_smul_one
/-- info: 'TopComb.BorelCech.TwistedProduct.surjective_smul_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.surjective_smul_one

#check TopComb.BorelCech.TwistedProduct.groupMap_prodHomeomorph_add
/-- info: 'TopComb.BorelCech.TwistedProduct.groupMap_prodHomeomorph_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.groupMap_prodHomeomorph_add

#check TopComb.BorelCech.TwistedProduct.exists_eq_add
/-- info: 'TopComb.BorelCech.TwistedProduct.exists_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.exists_eq_add

#check TopComb.BorelCech.TwistedProduct.eq_and_eq_of_add_eq_add
/-- info: 'TopComb.BorelCech.TwistedProduct.eq_and_eq_of_add_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.eq_and_eq_of_add_eq_add

#check TopComb.BorelCech.TwistedProduct.groupMap_snd
/-- info: 'TopComb.BorelCech.TwistedProduct.groupMap_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.groupMap_snd

#check TopComb.BorelCech.TwistedProduct.bijective_toFibre
/-- info: 'TopComb.BorelCech.TwistedProduct.bijective_toFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.bijective_toFibre

#check TopComb.BorelCech.TwistedProduct.toTrivial_smul
/-- info: 'TopComb.BorelCech.TwistedProduct.toTrivial_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.toTrivial_smul

#check TopComb.BorelCech.TwistedProduct.toWeight_smul
/-- info: 'TopComb.BorelCech.TwistedProduct.toWeight_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.toWeight_smul

#check TopComb.BorelCech.TwistedProduct.toFibre_firstClass
/-- info: 'TopComb.BorelCech.TwistedProduct.toFibre_firstClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.toFibre_firstClass

#check TopComb.BorelCech.TwistedProduct.toFibre_secondClass
/-- info: 'TopComb.BorelCech.TwistedProduct.toFibre_secondClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.toFibre_secondClass

#check TopComb.BorelCech.TwistedProduct.exists_equiv
/-- info: 'TopComb.BorelCech.TwistedProduct.exists_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.exists_equiv

#check TopComb.BorelCech.TwistedProduct.injective_tMul
/-- info: 'TopComb.BorelCech.TwistedProduct.injective_tMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.injective_tMul

#check TopComb.Cech.IsGenerator.eq_zero_of_zsmul
/-- info: 'TopComb.Cech.IsGenerator.eq_zero_of_zsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsGenerator.eq_zero_of_zsmul

#check TopComb.BorelCech.TwistedProduct.eq_zero_of_zsmul_generator
/-- info: 'TopComb.BorelCech.TwistedProduct.eq_zero_of_zsmul_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.eq_zero_of_zsmul_generator

#check TopComb.BorelCech.TwistedProduct.exists_eq_zsmul_add
/-- info: 'TopComb.BorelCech.TwistedProduct.exists_eq_zsmul_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.exists_eq_zsmul_add

#check TopComb.BorelCech.TwistedProduct.eq_and_eq_of_zsmul
/-- info: 'TopComb.BorelCech.TwistedProduct.eq_and_eq_of_zsmul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.eq_and_eq_of_zsmul

#check TopComb.BorelCech.exists_eq_zsmul_add_zsmul_tMul
/-- info: 'TopComb.BorelCech.exists_eq_zsmul_add_zsmul_tMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_eq_zsmul_add_zsmul_tMul

#check TopComb.BorelCech.TwistedProduct.exists_eq_or_eq_neg
/-- info: 'TopComb.BorelCech.TwistedProduct.exists_eq_or_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.exists_eq_or_eq_neg

#check TopComb.BorelCech.TwistedProduct.exists_eq_of_eq_or_eq_neg
/-- info: 'TopComb.BorelCech.TwistedProduct.exists_eq_of_eq_or_eq_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.exists_eq_of_eq_or_eq_neg

#check TopComb.BorelCech.TwistedProduct.zsmul_add_zsmul_eq
/-- info: 'TopComb.BorelCech.TwistedProduct.zsmul_add_zsmul_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.zsmul_add_zsmul_eq

#check TopComb.Cech.IsGenerator.neg
/-- info: 'TopComb.Cech.IsGenerator.neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsGenerator.neg

#check TopComb.BorelCech.TwistedProduct.Extension.isRoundSphere
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.isRoundSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.isRoundSphere

#check TopComb.BorelCech.TwistedProduct.Extension.injective_incl
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.injective_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.injective_incl

#check TopComb.BorelCech.TwistedProduct.Extension.incl_smul
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.incl_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.incl_smul

#check TopComb.BorelCech.TwistedProduct.Extension.snd_incl
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.snd_incl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.snd_incl

#check TopComb.BorelCech.TwistedProduct.Extension.free
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.free

#check TopComb.BorelCech.TwistedProduct.Extension.fixedIncl_smul
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.fixedIncl_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.fixedIncl_smul

#check TopComb.BorelCech.TwistedProduct.Extension.range_fixedIncl
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.range_fixedIncl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.range_fixedIncl

#check TopComb.BorelCech.TwistedProduct.Extension.subsingleton_cohomology
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.subsingleton_cohomology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.subsingleton_cohomology

#check TopComb.BorelCech.TwistedProduct.Extension.surjective_smul_one
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.surjective_smul_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.surjective_smul_one

#check TopComb.BorelCech.TwistedProduct.Extension.continuous_proj
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.continuous_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.continuous_proj

#check TopComb.BorelCech.TwistedProduct.Extension.bijective_proj
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.bijective_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.bijective_proj

#check TopComb.BorelCech.TwistedProduct.Extension.nonempty_topEquiv_five
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.nonempty_topEquiv_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.nonempty_topEquiv_five

#check TopComb.BorelCech.TwistedProduct.Extension.bijective_toFibre
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.bijective_toFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.bijective_toFibre

#check TopComb.BorelCech.TwistedProduct.Extension.surjective_toFibre_five
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.surjective_toFibre_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.surjective_toFibre_five

#check TopComb.BorelCech.TwistedProduct.Extension.exists_pull_eq_add
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.exists_pull_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.exists_pull_eq_add

#check TopComb.BorelCech.TwistedProduct.Extension.surjective_pull_five
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.surjective_pull_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.surjective_pull_five

#check TopComb.BorelCech.TwistedProduct.Extension.exists_pull_five
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.exists_pull_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.exists_pull_five

#check TopComb.BorelCech.TwistedProduct.Extension.exists_generators
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.exists_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.exists_generators

#check TopComb.Cech.IsRoundSphere.subsingleton_four_of_isClosed
/-- info: 'TopComb.Cech.IsRoundSphere.subsingleton_four_of_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.subsingleton_four_of_isClosed

#check TopComb.BorelCech.exists_ringCup_eq_zero
/-- info: 'TopComb.BorelCech.exists_ringCup_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.exists_ringCup_eq_zero

#check TopComb.BorelCech.eq_zero_of_ringCup_zsmul_eq_zero
/-- info: 'TopComb.BorelCech.eq_zero_of_ringCup_zsmul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.eq_zero_of_ringCup_zsmul_eq_zero

#check TopComb.BorelCech.oneTensor_add_ne
/-- info: 'TopComb.BorelCech.oneTensor_add_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.oneTensor_add_ne

#check TopComb.BorelCech.TwistedProduct.Extension.exists_isGenerator_pull
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.exists_isGenerator_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.exists_isGenerator_pull

#check TopComb.BorelCech.TwistedProduct.Extension.not_exists_equiv_prod
/-- info: 'TopComb.BorelCech.TwistedProduct.Extension.not_exists_equiv_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.TwistedProduct.Extension.not_exists_equiv_prod

#check TopComb.BorelCech.coe_unitVector
/-- info: 'TopComb.BorelCech.coe_unitVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.coe_unitVector

#check TopComb.BorelCech.unitVector_mul
/-- info: 'TopComb.BorelCech.unitVector_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.unitVector_mul

#check TopComb.BorelCech.unitVector_coe
/-- info: 'TopComb.BorelCech.unitVector_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.unitVector_coe

#check TopComb.BorelCech.unitVector_star
/-- info: 'TopComb.BorelCech.unitVector_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.unitVector_star

#check TopComb.BorelCech.continuousAt_unitVector
/-- info: 'TopComb.BorelCech.continuousAt_unitVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.continuousAt_unitVector

#check TopComb.BorelCech.FiveSphere.normSq_add
/-- info: 'TopComb.BorelCech.FiveSphere.normSq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FiveSphere.normSq_add

#check TopComb.BorelCech.FiveSphere.continuous_quat
/-- info: 'TopComb.BorelCech.FiveSphere.continuous_quat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FiveSphere.continuous_quat

#check TopComb.BorelCech.FiveSphere.continuous_comp
/-- info: 'TopComb.BorelCech.FiveSphere.continuous_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FiveSphere.continuous_comp

#check TopComb.BorelCech.FiveSphere.isRoundSphere
/-- info: 'TopComb.BorelCech.FiveSphere.isRoundSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FiveSphere.isRoundSphere

#check TopComb.BorelCech.FiveSphere.quat_smul
/-- info: 'TopComb.BorelCech.FiveSphere.quat_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FiveSphere.quat_smul

#check TopComb.BorelCech.FiveSphere.comp_smul
/-- info: 'TopComb.BorelCech.FiveSphere.comp_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FiveSphere.comp_smul

#check TopComb.BorelCech.FiveSphere.comp_smul_ne_zero
/-- info: 'TopComb.BorelCech.FiveSphere.comp_smul_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FiveSphere.comp_smul_ne_zero

#check TopComb.BorelCech.FiveSphere.normSq_comp_smul
/-- info: 'TopComb.BorelCech.FiveSphere.normSq_comp_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FiveSphere.normSq_comp_smul

#check TopComb.BorelCech.FiveSphere.continuous_vector
/-- info: 'TopComb.BorelCech.FiveSphere.continuous_vector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FiveSphere.continuous_vector

#check TopComb.BorelCech.FiveSphere.vector_eq
/-- info: 'TopComb.BorelCech.FiveSphere.vector_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FiveSphere.vector_eq

#check TopComb.BorelCech.FiveSphere.vector_ne_zero
/-- info: 'TopComb.BorelCech.FiveSphere.vector_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FiveSphere.vector_ne_zero

#check TopComb.BorelCech.FiveSphere.unitVector_circle_mul
/-- info: 'TopComb.BorelCech.FiveSphere.unitVector_circle_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FiveSphere.unitVector_circle_mul

#check TopComb.BorelCech.FiveSphere.cocycle_of_eq_zero
/-- info: 'TopComb.BorelCech.FiveSphere.cocycle_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FiveSphere.cocycle_of_eq_zero

#check TopComb.BorelCech.FiveSphere.cocycle_of_ne_zero
/-- info: 'TopComb.BorelCech.FiveSphere.cocycle_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FiveSphere.cocycle_of_ne_zero

#check TopComb.BorelCech.FiveSphere.cocycle_of_le
/-- info: 'TopComb.BorelCech.FiveSphere.cocycle_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FiveSphere.cocycle_of_le

#check TopComb.BorelCech.FiveSphere.cocycle_one
/-- info: 'TopComb.BorelCech.FiveSphere.cocycle_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FiveSphere.cocycle_one

#check TopComb.BorelCech.FiveSphere.cocycle_mul
/-- info: 'TopComb.BorelCech.FiveSphere.cocycle_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FiveSphere.cocycle_mul

#check TopComb.BorelCech.FiveSphere.continuous_cocycle
/-- info: 'TopComb.BorelCech.FiveSphere.continuous_cocycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.FiveSphere.continuous_cocycle

#check TopComb.BorelCech.ExtendedProduct.smul_mk
/-- info: 'TopComb.BorelCech.ExtendedProduct.smul_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.ExtendedProduct.smul_mk

#check TopComb.BorelCech.ExtendedProduct.extension
/-- info: 'TopComb.BorelCech.ExtendedProduct.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.ExtendedProduct.extension

#check TopComb.Cech.of_mem_comap_component
/-- info: 'TopComb.Cech.of_mem_comap_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.of_mem_comap_component

#check TopComb.Cech.mem_of_isOddSphereProduct
/-- info: 'TopComb.Cech.mem_of_isOddSphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.mem_of_isOddSphereProduct

#check TopComb.Cech.IsOddSphereProduct.low_degrees
/-- info: 'TopComb.Cech.IsOddSphereProduct.low_degrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOddSphereProduct.low_degrees

#check TopComb.BorelCech.totallyNonhomologous_of_isOddSphereProduct
/-- info: 'TopComb.BorelCech.totallyNonhomologous_of_isOddSphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.BorelCech.totallyNonhomologous_of_isOddSphereProduct

#check TopComb.Cech.groupMap_eq_neg_of_exchange
/-- info: 'TopComb.Cech.groupMap_eq_neg_of_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_eq_neg_of_exchange

#check TopComb.Cech.signSphere_apply
/-- info: 'TopComb.Cech.signSphere_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.signSphere_apply

#check TopComb.Cech.groupMap_signSphere_singleton
/-- info: 'TopComb.Cech.groupMap_signSphere_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_signSphere_singleton

#check TopComb.Cech.groupMap_signSphere
/-- info: 'TopComb.Cech.groupMap_signSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_signSphere

#check TopComb.Cech.groupMap_antipode
/-- info: 'TopComb.Cech.groupMap_antipode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.groupMap_antipode

#check TopComb.Cech.exists_surjective_groupMap_sphere
/-- info: 'TopComb.Cech.exists_surjective_groupMap_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_surjective_groupMap_sphere

#check TopComb.Cech.IsGenerator.nonempty_linearEquiv
/-- info: 'TopComb.Cech.IsGenerator.nonempty_linearEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsGenerator.nonempty_linearEquiv

#check TopComb.Cech.exists_isGenerator_of_equiv
/-- info: 'TopComb.Cech.exists_isGenerator_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_isGenerator_of_equiv

#check TopComb.Cech.crossClass_smul_smul
/-- info: 'TopComb.Cech.crossClass_smul_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.crossClass_smul_smul

#check TopComb.Cech.crossClass_zero_left
/-- info: 'TopComb.Cech.crossClass_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.crossClass_zero_left

#check TopComb.Cech.crossClass_zero_right
/-- info: 'TopComb.Cech.crossClass_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.crossClass_zero_right

#check TopComb.Cech.crossClass_smul_one_left
/-- info: 'TopComb.Cech.crossClass_smul_one_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.crossClass_smul_one_left

#check TopComb.Cech.crossClass_smul_one_right
/-- info: 'TopComb.Cech.crossClass_smul_one_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.crossClass_smul_one_right

#check TopComb.Cech.nonempty_equiv_int_of_crossMap
/-- info: 'TopComb.Cech.nonempty_equiv_int_of_crossMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.nonempty_equiv_int_of_crossMap

#check TopComb.Cech.IsRoundSphere.isLocallyEuclideanAt
/-- info: 'TopComb.Cech.IsRoundSphere.isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.isLocallyEuclideanAt

#check TopComb.Cech.IsRoundSphere.isLocallyEuclidean_prod
/-- info: 'TopComb.Cech.IsRoundSphere.isLocallyEuclidean_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.isLocallyEuclidean_prod

#check TopComb.Cech.IsRoundSphere.nonempty_zeroEquiv
/-- info: 'TopComb.Cech.IsRoundSphere.nonempty_zeroEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.nonempty_zeroEquiv

#check TopComb.Cech.IsRoundSphere.nonempty_equiv_prod_add
/-- info: 'TopComb.Cech.IsRoundSphere.nonempty_equiv_prod_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.nonempty_equiv_prod_add

#check TopComb.Cech.IsRoundSphere.nonempty_topEquiv_prod
/-- info: 'TopComb.Cech.IsRoundSphere.nonempty_topEquiv_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.nonempty_topEquiv_prod

#check TopComb.Cech.IsRoundSphere.nonempty_equiv_prod
/-- info: 'TopComb.Cech.IsRoundSphere.nonempty_equiv_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.nonempty_equiv_prod

#check TopComb.Cech.IsRoundSphere.exists_bijective_prod
/-- info: 'TopComb.Cech.IsRoundSphere.exists_bijective_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsRoundSphere.exists_bijective_prod

#check TopComb.Cech.OrthogonalSphereBundle.continuous_inner_section
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.continuous_inner_section' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.continuous_inner_section

#check TopComb.Cech.OrthogonalSphereBundle.isClosed_half
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.isClosed_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.isClosed_half

#check TopComb.Cech.OrthogonalSphereBundle.segment_ne_zero
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.segment_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.segment_ne_zero

#check TopComb.Cech.OrthogonalSphereBundle.half_opposite
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.half_opposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.half_opposite

#check TopComb.Cech.OrthogonalSphereBundle.half_union
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.half_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.half_union

#check TopComb.Cech.OrthogonalSphereBundle.mem_inter_iff
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.mem_inter_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.mem_inter_iff

#check TopComb.Cech.OrthogonalSphereBundle.interHomeomorph
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.interHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.interHomeomorph

#check TopComb.Cech.OrthogonalSphereBundle.continuous_halfProj
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.continuous_halfProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.continuous_halfProj

#check TopComb.Cech.OrthogonalSphereBundle.groupMap_halfSection
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.groupMap_halfSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.groupMap_halfSection

#check TopComb.Cech.OrthogonalSphereBundle.groupMap_halfProj
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.groupMap_halfProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.groupMap_halfProj

#check TopComb.Cech.OrthogonalSphereBundle.eq_zero_of_restrict
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.eq_zero_of_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.eq_zero_of_restrict

#check TopComb.Cech.OrthogonalSphereBundle.exists_eq_sub
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.exists_eq_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.exists_eq_sub

#check TopComb.Cech.OrthogonalSphereBundle.continuous_interProj
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.continuous_interProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.continuous_interProj

#check TopComb.Cech.OrthogonalSphereBundle.mvFromProd_eq
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.mvFromProd_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.mvFromProd_eq

#check TopComb.Cech.OrthogonalSphereBundle.surjective_interProj
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.surjective_interProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.surjective_interProj

#check TopComb.Cech.OrthogonalSphereBundle.injective_interProj
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.injective_interProj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.injective_interProj

#check TopComb.Cech.OrthogonalSphereBundle.groupMap_proj_eq
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.groupMap_proj_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.groupMap_proj_eq

#check TopComb.Cech.OrthogonalSphereBundle.surjective_proj
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.surjective_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.surjective_proj

#check TopComb.Cech.OrthogonalSphereBundle.bijective_proj
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.bijective_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.bijective_proj

#check TopComb.Cech.OrthogonalSphereBundle.nonempty_equiv
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.nonempty_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.nonempty_equiv

#check TopComb.Cech.OrthogonalSphereBundle.groupMap_opposite
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.groupMap_opposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.groupMap_opposite

#check TopComb.Cech.OrthogonalSphereBundle.two_smul_proj_eq_zero
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.two_smul_proj_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.two_smul_proj_eq_zero

#check TopComb.Cech.OrthogonalSphereBundle.two_smul_eq_zero
/-- info: 'TopComb.Cech.OrthogonalSphereBundle.two_smul_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.OrthogonalSphereBundle.two_smul_eq_zero

#check TopComb.Cech.planeRotation_one
/-- info: 'TopComb.Cech.planeRotation_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.planeRotation_one

#check TopComb.Cech.inner_planeRotation_left
/-- info: 'TopComb.Cech.inner_planeRotation_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.inner_planeRotation_left

#check TopComb.Cech.inner_planeRotation_right
/-- info: 'TopComb.Cech.inner_planeRotation_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.inner_planeRotation_right

#check TopComb.Cech.planeRotation_mul
/-- info: 'TopComb.Cech.planeRotation_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.planeRotation_mul

#check TopComb.Cech.norm_planeRotation
/-- info: 'TopComb.Cech.norm_planeRotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_planeRotation

#check TopComb.Cech.planeRotation_eq_self_iff
/-- info: 'TopComb.Cech.planeRotation_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.planeRotation_eq_self_iff

#check TopComb.Cech.inner_addZero
/-- info: 'TopComb.Cech.inner_addZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.inner_addZero

#check TopComb.Cech.inner_lastVector
/-- info: 'TopComb.Cech.inner_lastVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.inner_lastVector

#check TopComb.Cech.dropLast_addZero
/-- info: 'TopComb.Cech.dropLast_addZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.dropLast_addZero

#check TopComb.Cech.addZero_dropLast
/-- info: 'TopComb.Cech.addZero_dropLast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.addZero_dropLast

#check TopComb.Cech.norm_addZero
/-- info: 'TopComb.Cech.norm_addZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_addZero

#check TopComb.Cech.norm_lastVector
/-- info: 'TopComb.Cech.norm_lastVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.norm_lastVector

#check TopComb.Cech.inner_addZero_lastVector
/-- info: 'TopComb.Cech.inner_addZero_lastVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.inner_addZero_lastVector

#check TopComb.Cech.continuous_addZero
/-- info: 'TopComb.Cech.continuous_addZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_addZero

#check TopComb.Cech.continuous_dropLast
/-- info: 'TopComb.Cech.continuous_dropLast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.continuous_dropLast

#check TopComb.Cech.RotatedProduct.norm_normal
/-- info: 'TopComb.Cech.RotatedProduct.norm_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RotatedProduct.norm_normal

#check TopComb.Cech.RotatedProduct.smul_eq
/-- info: 'TopComb.Cech.RotatedProduct.smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RotatedProduct.smul_eq

#check TopComb.Cech.RotatedProduct.smul_eq_iff
/-- info: 'TopComb.Cech.RotatedProduct.smul_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RotatedProduct.smul_eq_iff

#check TopComb.Cech.RotatedProduct.mem_fixedPoints_iff
/-- info: 'TopComb.Cech.RotatedProduct.mem_fixedPoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RotatedProduct.mem_fixedPoints_iff

#check TopComb.Cech.RotatedProduct.free_of_notMem
/-- info: 'TopComb.Cech.RotatedProduct.free_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RotatedProduct.free_of_notMem

#check TopComb.Cech.RotatedProduct.fixedHomeomorph
/-- info: 'TopComb.Cech.RotatedProduct.fixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RotatedProduct.fixedHomeomorph

#check TopComb.Cech.isRoundSphere_self
/-- info: 'TopComb.Cech.isRoundSphere_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isRoundSphere_self

#check TopComb.Cech.SphereThreeFive.nonempty_equiv_threeFive
/-- info: 'TopComb.Cech.SphereThreeFive.nonempty_equiv_threeFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.SphereThreeFive.nonempty_equiv_threeFive

#check TopComb.Cech.SphereThreeFive.subsingleton_threeFive
/-- info: 'TopComb.Cech.SphereThreeFive.subsingleton_threeFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.SphereThreeFive.subsingleton_threeFive

#check TopComb.Cech.SphereThreeFive.bijective_crossMap_eight
/-- info: 'TopComb.Cech.SphereThreeFive.bijective_crossMap_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.SphereThreeFive.bijective_crossMap_eight

#check TopComb.Cech.SphereThreeFive.crossClass_zero_mem
/-- info: 'TopComb.Cech.SphereThreeFive.crossClass_zero_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.SphereThreeFive.crossClass_zero_mem

#check TopComb.Cech.SphereThreeFive.surjective_snd_eight
/-- info: 'TopComb.Cech.SphereThreeFive.surjective_snd_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.SphereThreeFive.surjective_snd_eight

#check TopComb.Cech.SphereThreeFive.crossClass_mem_range_fst
/-- info: 'TopComb.Cech.SphereThreeFive.crossClass_mem_range_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.SphereThreeFive.crossClass_mem_range_fst

#check TopComb.Cech.SphereThreeFive.exists_eq_add_eight
/-- info: 'TopComb.Cech.SphereThreeFive.exists_eq_add_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.SphereThreeFive.exists_eq_add_eight

#check TopComb.Cech.SphereThreeFive.nonempty_equiv_eight
/-- info: 'TopComb.Cech.SphereThreeFive.nonempty_equiv_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.SphereThreeFive.nonempty_equiv_eight

#check TopComb.Cech.SphereThreeFive.two_eq_zero_of_add
/-- info: 'TopComb.Cech.SphereThreeFive.two_eq_zero_of_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.SphereThreeFive.two_eq_zero_of_add

#check TopComb.Cech.SphereThreeFive.detects
/-- info: 'TopComb.Cech.SphereThreeFive.detects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.SphereThreeFive.detects

#check TopComb.Cech.SphereThreeFive.nonempty_equiv_bundle
/-- info: 'TopComb.Cech.SphereThreeFive.nonempty_equiv_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.SphereThreeFive.nonempty_equiv_bundle

#check TopComb.Cech.SphereThreeFive.two_smul_bundle
/-- info: 'TopComb.Cech.SphereThreeFive.two_smul_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.SphereThreeFive.two_smul_bundle

#check TopComb.Cech.SphereThreeFive.subsingleton_bundle
/-- info: 'TopComb.Cech.SphereThreeFive.subsingleton_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.SphereThreeFive.subsingleton_bundle

#check TopComb.Cech.SphereThreeFive.rank_bundle
/-- info: 'TopComb.Cech.SphereThreeFive.rank_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.SphereThreeFive.rank_bundle

#check TopComb.Cech.SphereThreeFive.tsum_rank_bundle
/-- info: 'TopComb.Cech.SphereThreeFive.tsum_rank_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.SphereThreeFive.tsum_rank_bundle

#check TopComb.Cech.SphereThreeFive.not_isOddSphereProduct_bundle
/-- info: 'TopComb.Cech.SphereThreeFive.not_isOddSphereProduct_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.SphereThreeFive.not_isOddSphereProduct_bundle

#check TopComb.Cech.hasSphereBasis_of_rank
/-- info: 'TopComb.Cech.hasSphereBasis_of_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hasSphereBasis_of_rank

#check TopComb.Cech.hasSphereBasis_rat_sphere
/-- info: 'TopComb.Cech.hasSphereBasis_rat_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.hasSphereBasis_rat_sphere

#check TopComb.Cech.IsOddSphereProduct.sphere_prod_rat
/-- info: 'TopComb.Cech.IsOddSphereProduct.sphere_prod_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.IsOddSphereProduct.sphere_prod_rat

#check TopComb.Cech.RotatedProduct.exists_bijective
/-- info: 'TopComb.Cech.RotatedProduct.exists_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RotatedProduct.exists_bijective

#check TopComb.Cech.RotatedProduct.odd_dimensions
/-- info: 'TopComb.Cech.RotatedProduct.odd_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RotatedProduct.odd_dimensions

#check TopComb.Cech.RotatedProduct.productHomeomorph
/-- info: 'TopComb.Cech.RotatedProduct.productHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RotatedProduct.productHomeomorph

#check TopComb.Cech.RotatedProduct.isOddSphereProduct
/-- info: 'TopComb.Cech.RotatedProduct.isOddSphereProduct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RotatedProduct.isOddSphereProduct

#check TopComb.Cech.RotatedProduct.rank_fixedPoints
/-- info: 'TopComb.Cech.RotatedProduct.rank_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RotatedProduct.rank_fixedPoints

#check TopComb.Cech.RotatedProduct.subsingleton_fixedPoints
/-- info: 'TopComb.Cech.RotatedProduct.subsingleton_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RotatedProduct.subsingleton_fixedPoints

#check TopComb.Cech.RotatedProduct.ringCup_fixedPoints_eq_zero
/-- info: 'TopComb.Cech.RotatedProduct.ringCup_fixedPoints_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RotatedProduct.ringCup_fixedPoints_eq_zero

#check TopComb.Cech.RotatedProduct.not_isOddSphereProduct_fixedPoints
/-- info: 'TopComb.Cech.RotatedProduct.not_isOddSphereProduct_fixedPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RotatedProduct.not_isOddSphereProduct_fixedPoints

#check TopComb.Cech.RotatedProduct.not_totallyNonhomologous
/-- info: 'TopComb.Cech.RotatedProduct.not_totallyNonhomologous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RotatedProduct.not_totallyNonhomologous

#check TopComb.Cech.ringCup_restrict_ne_zero
/-- info: 'TopComb.Cech.ringCup_restrict_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ringCup_restrict_ne_zero

#check TopComb.Cech.exists_eq_smul_of_rank_eq_one
/-- info: 'TopComb.Cech.exists_eq_smul_of_rank_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_eq_smul_of_rank_eq_one

#check TopComb.Cech.subsingleton_rat
/-- info: 'TopComb.Cech.subsingleton_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_rat

#check TopComb.Cech.rank_rat_eq_one
/-- info: 'TopComb.Cech.rank_rat_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rank_rat_eq_one

#check TopComb.Cech.crossClass_ne_zero_of_rank
/-- info: 'TopComb.Cech.crossClass_ne_zero_of_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.crossClass_ne_zero_of_rank

#check TopComb.Cech.exists_crossClass_ne_zero
/-- info: 'TopComb.Cech.exists_crossClass_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_crossClass_ne_zero

#check TopComb.Cech.ringCup_snd_ne_zero
/-- info: 'TopComb.Cech.ringCup_snd_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.ringCup_snd_ne_zero

#check TopComb.Cech.subsingleton_half
/-- info: 'TopComb.Cech.subsingleton_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_half

#check TopComb.Cech.RotatedProduct.halvesHomeomorph
/-- info: 'TopComb.Cech.RotatedProduct.halvesHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RotatedProduct.halvesHomeomorph

#check TopComb.Cech.RotatedProduct.ringCup_fixedPoints_ne_zero_aux
/-- info: 'TopComb.Cech.RotatedProduct.ringCup_fixedPoints_ne_zero_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RotatedProduct.ringCup_fixedPoints_ne_zero_aux

#check TopComb.Cech.RotatedProduct.ringCup_fixedPoints_ne_zero
/-- info: 'TopComb.Cech.RotatedProduct.ringCup_fixedPoints_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.RotatedProduct.ringCup_fixedPoints_ne_zero
