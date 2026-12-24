module

import TopComb.EquivariantHomotopy.CohomotopyModules.ActionDegrees
import TopComb.EquivariantHomotopy.CohomotopyModules.CohomotopyRing
import TopComb.EquivariantHomotopy.CohomotopyModules.IdentityElement
import TopComb.EquivariantHomotopy.CohomotopyModules.Operators
import TopComb.EquivariantHomotopy.CohomotopyModules.SmashSpace
import TopComb.EquivariantHomotopy.CohomotopyModules.SphereFunctors
import TopComb.EquivariantHomotopy.CohomotopyModules.TheoryModules
import TopComb.EquivariantHomotopy.CohomotopyModules.TotalFunctors
import TopComb.EquivariantHomotopy.CohomotopyModules.UnstableMaps
import TopComb.Cohomology.RestrictionSurjectivity.CirclePowers
import TopComb.Cohomology.RestrictionSurjectivity.Counterexample
import TopComb.Cohomology.RestrictionSurjectivity.TautContraction
import TopComb.Cohomology.RestrictionSurjectivity.Torsion
import TopComb.Cohomology.RestrictionSurjectivity.TripleCollapse
import TopComb.TransformationGroups.InverseBundleExample.BorsukUlamSpace
import TopComb.TransformationGroups.InverseBundleExample.DoubleCoverLineBundle
import TopComb.TransformationGroups.InverseBundleExample.NumerableNotInvertible

/-! # Axiom audit: modules over stable cohomotopy, the restriction to the singular set, inverse
bundles

Prints the main definitions and results of `EquivariantHomotopy/CohomotopyModules/` (the graded ring
of stable equivariant cohomotopy of a point and the module structures on stable homology and
cohomology theories), `Cohomology/RestrictionSurjectivity/` (the surjectivity of the restriction to
the singular set in high degrees) and `TransformationGroups/InverseBundleExample/` (a numerable line
bundle of finite type without inverse bundle), after T. tom Dieck, *Transformation Groups*, Sections
III.3, III.4 and I.9, and checks that each depends on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/CohomotopyModules.lean`.
-/

#check @TopComb.SuspensionFunctor.op_line
/--
info: 'TopComb.SuspensionFunctor.op_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.op_line

#check @TopComb.StableHomologyTheory.smul_ofDegree
/--
info: 'TopComb.StableHomologyTheory.smul_ofDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.smul_ofDegree

#check @TopComb.StableHomologyTheory.lineSusp_smul
/--
info: 'TopComb.StableHomologyTheory.lineSusp_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.lineSusp_smul

#check @TopComb.StableCohomologyTheory.smul_ofDegree
/--
info: 'TopComb.StableCohomologyTheory.smul_ofDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.smul_ofDegree

#check @TopComb.StableCohomologyTheory.lineShift_smul
/--
info: 'TopComb.StableCohomologyTheory.lineShift_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.lineShift_smul

#check @TopComb.CohomotopyRing.integralSubring
/--
info: 'TopComb.CohomotopyRing.integralSubring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRing.integralSubring

#check @TopComb.CohomotopyRing.ofDegree_mem_integralSubring
/--
info: 'TopComb.CohomotopyRing.ofDegree_mem_integralSubring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRing.ofDegree_mem_integralSubring

#check @TopComb.CohomotopyRing
/--
info: 'TopComb.CohomotopyRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRing

#check @TopComb.CohomotopyRing.ofDegree
/--
info: 'TopComb.CohomotopyRing.ofDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRing.ofDegree

#check @TopComb.CohomotopyRing.ofPair
/--
info: 'TopComb.CohomotopyRing.ofPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRing.ofPair

#check @TopComb.CohomotopyRing.lift
/--
info: 'TopComb.CohomotopyRing.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRing.lift

#check @TopComb.SuspensionFunctor.action
/--
info: 'TopComb.SuspensionFunctor.action' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.action

#check @TopComb.SuspensionFunctor.action_mul
/--
info: 'TopComb.SuspensionFunctor.action_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.action_mul

#check @TopComb.CohomotopyRing.ofPair_mul
/--
info: 'TopComb.CohomotopyRing.ofPair_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRing.ofPair_mul

#check @TopComb.CohomotopyRing.ofDegree_mul
/--
info: 'TopComb.CohomotopyRing.ofDegree_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRing.ofDegree_mul

#check @TopComb.degreeClass
/--
info: 'TopComb.degreeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.degreeClass

#check @TopComb.sph_degreeClass
/--
info: 'TopComb.sph_degreeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sph_degreeClass

#check @TopComb.op_degreeClass_id
/--
info: 'TopComb.op_degreeClass_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.op_degreeClass_id

#check @TopComb.SuspensionFunctor.extension
/--
info: 'TopComb.SuspensionFunctor.extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.extension

#check @TopComb.SuspensionFunctor.op
/--
info: 'TopComb.SuspensionFunctor.op' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.op

#check @TopComb.SuspensionFunctor.op_add
/--
info: 'TopComb.SuspensionFunctor.op_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.op_add

#check @TopComb.SuspensionFunctor.op_naturality
/--
info: 'TopComb.SuspensionFunctor.op_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.op_naturality

#check @TopComb.SuspensionFunctor.op_compose
/--
info: 'TopComb.SuspensionFunctor.op_compose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.op_compose

#check @TopComb.SuspensionFunctor.op_rep
/--
info: 'TopComb.SuspensionFunctor.op_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.op_rep

#check @TopComb.SuspensionFunctor.op_transition
/--
info: 'TopComb.SuspensionFunctor.op_transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.op_transition

#check @TopComb.smashSpace
/--
info: 'TopComb.smashSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smashSpace

#check @TopComb.StableClasses.smashSpace
/--
info: 'TopComb.StableClasses.smashSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.smashSpace

#check @TopComb.StableClasses.smashSpace_compose
/--
info: 'TopComb.StableClasses.smashSpace_compose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.smashSpace_compose

#check @TopComb.StableClasses.smashSpace_shift
/--
info: 'TopComb.StableClasses.smashSpace_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.smashSpace_shift

#check @TopComb.StableClasses.map_smashSpace
/--
info: 'TopComb.StableClasses.map_smashSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.map_smashSpace

#check @TopComb.SuspensionFunctor
/--
info: 'TopComb.SuspensionFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor

#check @TopComb.SuspensionFunctor.sph
/--
info: 'TopComb.SuspensionFunctor.sph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.sph

#check @TopComb.SuspensionFunctor.sph_sum
/--
info: 'TopComb.SuspensionFunctor.sph_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctor.sph_sum

#check @TopComb.CohomotopyRing.ofSphereMap
/--
info: 'TopComb.CohomotopyRing.ofSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRing.ofSphereMap

#check @TopComb.StableHomologyTheory.cohomotopyModule
/--
info: 'TopComb.StableHomologyTheory.cohomotopyModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.cohomotopyModule

#check @TopComb.StableHomologyTheory.smul_ofSphereMap_stem
/--
info: 'TopComb.StableHomologyTheory.smul_ofSphereMap_stem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.smul_ofSphereMap_stem

#check @TopComb.StableCohomologyTheory.cohomotopyModule
/--
info: 'TopComb.StableCohomologyTheory.cohomotopyModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.cohomotopyModule

#check @TopComb.StableCohomologyTheory.smul_ofSphereMap
/--
info: 'TopComb.StableCohomologyTheory.smul_ofSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.smul_ofSphereMap

#check @TopComb.StableCohomologyTheory.smul_ofSphereMap_stem
/--
info: 'TopComb.StableCohomologyTheory.smul_ofSphereMap_stem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.smul_ofSphereMap_stem

#check @TopComb.StableHomologyTheory.totalFunctor
/--
info: 'TopComb.StableHomologyTheory.totalFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.totalFunctor

#check @TopComb.StableHomologyTheory.totalSuspension
/--
info: 'TopComb.StableHomologyTheory.totalSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheory.totalSuspension

#check @TopComb.StableCohomologyTheory.totalFunctor
/--
info: 'TopComb.StableCohomologyTheory.totalFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.totalFunctor

#check @TopComb.StableCohomologyTheory.totalSuspension
/--
info: 'TopComb.StableCohomologyTheory.totalSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheory.totalSuspension

#check @TopComb.StableClasses.suspend_classOfMap
/--
info: 'TopComb.StableClasses.suspend_classOfMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.suspend_classOfMap

#check @TopComb.StableClasses.suspend_stableClass_eq_classOfMap
/--
info: 'TopComb.StableClasses.suspend_stableClass_eq_classOfMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.suspend_stableClass_eq_classOfMap

#check @TopComb.StableClasses.smashSpace_zeroSphere
/--
info: 'TopComb.StableClasses.smashSpace_zeroSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClasses.smashSpace_zeroSphere

#check @TopComb.DegreePair.exists_shift_eq_classOfMap
/--
info: 'TopComb.DegreePair.exists_shift_eq_classOfMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair.exists_shift_eq_classOfMap

#check @TopComb.CirclePower.power
/--
info: 'TopComb.CirclePower.power' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePower.power

#check @TopComb.CirclePower.map_power
/--
info: 'TopComb.CirclePower.map_power' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePower.map_power

#check @TopComb.CirclePower.powerProd
/--
info: 'TopComb.CirclePower.powerProd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePower.powerProd

#check @TopComb.CirclePower.pull_power_prod
/--
info: 'TopComb.CirclePower.pull_power_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePower.pull_power_prod

#check @TopComb.CirclePower.exists_prod_class
/--
info: 'TopComb.CirclePower.exists_prod_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePower.exists_prod_class

#check @TopComb.TripleCollapse.zeroSet
/--
info: 'TopComb.TripleCollapse.zeroSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TripleCollapse.zeroSet

#check @TopComb.TripleCollapse.singularIsotropy_eq
/--
info: 'TopComb.TripleCollapse.singularIsotropy_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TripleCollapse.singularIsotropy_eq

#check @TopComb.TripleCollapse.isBorelTautSubset_zeroSet
/--
info: 'TopComb.TripleCollapse.isBorelTautSubset_zeroSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TripleCollapse.isBorelTautSubset_zeroSet

#check @TopComb.TripleCollapse.finite_type
/--
info: 'TopComb.TripleCollapse.finite_type' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TripleCollapse.finite_type

#check @TopComb.TripleCollapse.not_subsingleton_zeroSet
/--
info: 'TopComb.TripleCollapse.not_subsingleton_zeroSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TripleCollapse.not_subsingleton_zeroSet

#check @TopComb.TripleCollapse.not_surjective_restriction
/--
info: 'TopComb.TripleCollapse.not_surjective_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TripleCollapse.not_surjective_restriction

#check @TopComb.TripleCollapse.exists_not_surjective
/--
info: 'TopComb.TripleCollapse.exists_not_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TripleCollapse.exists_not_surjective

#check @TopComb.PeriodicExtensions.pull_eq_of_equivariantHomotopy
/--
info: 'TopComb.PeriodicExtensions.pull_eq_of_equivariantHomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.pull_eq_of_equivariantHomotopy

#check @TopComb.PeriodicExtensions.isBorelTautSubset_of_deformation
/--
info: 'TopComb.PeriodicExtensions.isBorelTautSubset_of_deformation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.isBorelTautSubset_of_deformation

#check @TopComb.PeriodicExtensions.isBorelTautSubset_of_isEmpty
/--
info: 'TopComb.PeriodicExtensions.isBorelTautSubset_of_isEmpty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.isBorelTautSubset_of_isEmpty

#check @TopComb.PeriodicExtensions.nsmul_cyclicMul_eq_zero
/--
info: 'TopComb.PeriodicExtensions.nsmul_cyclicMul_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.nsmul_cyclicMul_eq_zero

#check @TopComb.PeriodicExtensions.injective_cyclicMul_of_surjective
/--
info: 'TopComb.PeriodicExtensions.injective_cyclicMul_of_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.injective_cyclicMul_of_surjective

#check @TopComb.PeriodicExtensions.cyclic_surjective_iff
/--
info: 'TopComb.PeriodicExtensions.cyclic_surjective_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.cyclic_surjective_iff

#check @TopComb.PeriodicExtensions.cyclic_not_surjective_of_torsion
/--
info: 'TopComb.PeriodicExtensions.cyclic_not_surjective_of_torsion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PeriodicExtensions.cyclic_not_surjective_of_torsion

#check @TopComb.CirclePairRestriction.circle_surjective_iff
/--
info: 'TopComb.CirclePairRestriction.circle_surjective_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CirclePairRestriction.circle_surjective_iff

#check @TopComb.isZero_of_restrictions
/--
info: 'TopComb.isZero_of_restrictions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isZero_of_restrictions

#check @TopComb.TripleCollapse
/--
info: 'TopComb.TripleCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TripleCollapse

#check @TopComb.TripleCollapse.subsingleton_cohomology
/--
info: 'TopComb.TripleCollapse.subsingleton_cohomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TripleCollapse.subsingleton_cohomology

#check @TopComb.DoubleCover.no_odd_map
/--
info: 'TopComb.DoubleCover.no_odd_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleCover.no_odd_map

#check @TopComb.DoubleCover.lineBundle
/--
info: 'TopComb.DoubleCover.lineBundle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleCover.lineBundle

#check @TopComb.DoubleCover.isTrivialOver
/--
info: 'TopComb.DoubleCover.isTrivialOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleCover.isTrivialOver

#check @TopComb.DoubleCover.exists_odd_of_isInverse
/--
info: 'TopComb.DoubleCover.exists_odd_of_isInverse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleCover.exists_odd_of_isInverse

#check @TopComb.DoubleCover.exists_numerable_finiteType_not_invertible
/--
info: 'TopComb.DoubleCover.exists_numerable_finiteType_not_invertible' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DoubleCover.exists_numerable_finiteType_not_invertible
