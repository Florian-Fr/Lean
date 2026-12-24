module

import TopComb.EquivariantHomotopy.CohomotopyProductsLie.CapClasses
import TopComb.EquivariantHomotopy.CohomotopyProductsLie.FiniteComparison
import TopComb.EquivariantHomotopy.CohomotopyProductsLie.GradedMaps
import TopComb.EquivariantHomotopy.CohomotopyProductsLie.LineSigns
import TopComb.EquivariantHomotopy.CohomotopyProductsLie.SpaceRings
import TopComb.EquivariantHomotopy.CohomotopyProductsLie.SpecialCases
import TopComb.EquivariantHomotopy.CohomotopyProductsLie.SphereElements
import TopComb.EquivariantHomotopy.CohomotopyProductsLie.StableOperators
import TopComb.EquivariantHomotopy.CohomotopyProductsLie.SuspensionFunctors
import TopComb.EquivariantHomotopy.CohomotopyProductsLie.TheoryModules
import TopComb.EquivariantHomotopy.CohomotopyProductsLie.TheoryPairs
import TopComb.EquivariantHomotopy.CohomotopyProductsLie.TotalFunctors

/-! # Axiom audit: stable cohomotopy and its modules over a class of representations

Prints the documented definitions and results of `EquivariantHomotopy/CohomotopyProductsLie/`: the
graded ring of the stable maps of spheres and the graded ring of the stable cohomotopy of a
`G`-space over a class of complex representations, for example the class of the continuous
representations of a compact Lie group, their actions on stable homology and cohomology theories and
on the groups of pairs, the sign in the compatibility with the suspension isomorphism of the line,
the exact sequence of a pair, and the comparison with the rings of a finite group, after T. tom
Dieck, *Transformation Groups*, Section III.3. Checks that each depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/CohomotopyProductsLie.lean`.
-/

#check @TopComb.capMap_pointed_comp_counit
/--
info: 'TopComb.capMap_pointed_comp_counit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.capMap_pointed_comp_counit

#check @TopComb.StableClassesOver.exists_common_stableClassOver
/--
info: 'TopComb.StableClassesOver.exists_common_stableClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.exists_common_stableClassOver

#check @TopComb.StableClassesOver.capSystemHom
/--
info: 'TopComb.StableClassesOver.capSystemHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.capSystemHom

#check @TopComb.StableClassesOver.cap
/--
info: 'TopComb.StableClassesOver.cap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.cap

#check @TopComb.StableClassesOver.cap_stableClassOver
/--
info: 'TopComb.StableClassesOver.cap_stableClassOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.cap_stableClassOver

#check @TopComb.StableClassesOver.toStableClasses_cap
/--
info: 'TopComb.StableClassesOver.toStableClasses_cap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.toStableClasses_cap

#check @TopComb.StableClassesOver.inclusion_cap
/--
info: 'TopComb.StableClassesOver.inclusion_cap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.inclusion_cap

#check @TopComb.StableClassesOver.cap_shift
/--
info: 'TopComb.StableClassesOver.cap_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.cap_shift

#check @TopComb.StableClassesOver.cap_comp
/--
info: 'TopComb.StableClassesOver.cap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.cap_comp

#check @TopComb.StableClassesOver.mapHom_cap
/--
info: 'TopComb.StableClassesOver.mapHom_cap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_cap

#check @TopComb.StableClassesOver.cap_counit
/--
info: 'TopComb.StableClassesOver.cap_counit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.cap_counit

#check @TopComb.StableClassesOver.mapHom_counit_cap
/--
info: 'TopComb.StableClassesOver.mapHom_counit_cap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_counit_cap

#check @TopComb.StableClassesOver.mapHom_twistMap_cap
/--
info: 'TopComb.StableClassesOver.mapHom_twistMap_cap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_twistMap_cap

#check @TopComb.StableClassesOver.cap_ofMap
/--
info: 'TopComb.StableClassesOver.cap_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.cap_ofMap

#check @TopComb.StableClassesOver.mapHom_left_eq_comp
/--
info: 'TopComb.StableClassesOver.mapHom_left_eq_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_left_eq_comp

#check @TopComb.StableClassesOver.mapHom_right_eq_comp
/--
info: 'TopComb.StableClassesOver.mapHom_right_eq_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_right_eq_comp

#check @TopComb.GradedRepOver.zero
/--
info: 'TopComb.GradedRepOver.zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedRepOver.zero

#check @TopComb.GradedRepOver.degree_sum
/--
info: 'TopComb.GradedRepOver.degree_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedRepOver.degree_sum

#check @TopComb.GradedRepOver.exists_mk_add_eq
/--
info: 'TopComb.GradedRepOver.exists_mk_add_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedRepOver.exists_mk_add_eq

#check @TopComb.GradedRepOver.nonempty_sumIso
/--
info: 'TopComb.GradedRepOver.nonempty_sumIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GradedRepOver.nonempty_sumIso

#check @TopComb.DegreePairOver.exists_composable₃
/--
info: 'TopComb.DegreePairOver.exists_composable₃' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.exists_composable₃

#check @TopComb.DegreePairOver.exists_composable
/--
info: 'TopComb.DegreePairOver.exists_composable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.exists_composable

#check @TopComb.ClassSumOver
/--
info: 'TopComb.ClassSumOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver

#check @TopComb.ClassSumOver.ofDegree
/--
info: 'TopComb.ClassSumOver.ofDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.ofDegree

#check @TopComb.ClassSumOver.degreeClass
/--
info: 'TopComb.ClassSumOver.degreeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.degreeClass

#check @TopComb.ClassSumOver.degreeClass_transition
/--
info: 'TopComb.ClassSumOver.degreeClass_transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.degreeClass_transition

#check @TopComb.DegreePairOver.shift_comp
/--
info: 'TopComb.DegreePairOver.shift_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.shift_comp

#check @TopComb.DegreePairOver.exists_common_triple
/--
info: 'TopComb.DegreePairOver.exists_common_triple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.exists_common_triple

#check @TopComb.DegreePairOver.degreeClass_comp_transition
/--
info: 'TopComb.DegreePairOver.degreeClass_comp_transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.degreeClass_comp_transition

#check @TopComb.DegreePairOver.idClass
/--
info: 'TopComb.DegreePairOver.idClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.idClass

#check @TopComb.DegreePairOver.degreeClass_idClass
/--
info: 'TopComb.DegreePairOver.degreeClass_idClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.degreeClass_idClass

#check @TopComb.ClassSumOver.lift
/--
info: 'TopComb.ClassSumOver.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.lift

#check @TopComb.ClassSumOver.lift_degreeClass
/--
info: 'TopComb.ClassSumOver.lift_degreeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.lift_degreeClass

#check @TopComb.ClassSumOver.compSource
/--
info: 'TopComb.ClassSumOver.compSource' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.compSource

#check @TopComb.ClassSumOver.compMiddle
/--
info: 'TopComb.ClassSumOver.compMiddle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.compMiddle

#check @TopComb.ClassSumOver.compTarget
/--
info: 'TopComb.ClassSumOver.compTarget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.compTarget

#check @TopComb.ClassSumOver.pairComp
/--
info: 'TopComb.ClassSumOver.pairComp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.pairComp

#check @TopComb.ClassSumOver.comp
/--
info: 'TopComb.ClassSumOver.comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.comp

#check @TopComb.ClassSumOver.comp_degreeClass
/--
info: 'TopComb.ClassSumOver.comp_degreeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.comp_degreeClass

#check @TopComb.ClassSumOver.induction₂
/--
info: 'TopComb.ClassSumOver.induction₂' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.induction₂

#check @TopComb.ClassSumOver.comp_assoc
/--
info: 'TopComb.ClassSumOver.comp_assoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.comp_assoc

#check @TopComb.ClassSumOver.id
/--
info: 'TopComb.ClassSumOver.id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.id

#check @TopComb.ClassSumOver.pairPull
/--
info: 'TopComb.ClassSumOver.pairPull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.pairPull

#check @TopComb.ClassSumOver.push
/--
info: 'TopComb.ClassSumOver.push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.push

#check @TopComb.ClassSumOver.pull
/--
info: 'TopComb.ClassSumOver.pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.pull

#check @TopComb.ClassSumOver.addHom_ext
/--
info: 'TopComb.ClassSumOver.addHom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.addHom_ext

#check @TopComb.DegreePairOver.sign
/--
info: 'TopComb.DegreePairOver.sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.sign

#check @TopComb.ClassSumOver.sign
/--
info: 'TopComb.ClassSumOver.sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.sign

#check @TopComb.ClassSumOver.sign_comp
/--
info: 'TopComb.ClassSumOver.sign_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.sign_comp

#check @TopComb.CohomotopyRingOver
/--
info: 'TopComb.CohomotopyRingOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver

#check @TopComb.CohomotopyRingOver.Maps
/--
info: 'TopComb.CohomotopyRingOver.Maps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.Maps

#check @TopComb.CohomotopyRingOver.ofDegree
/--
info: 'TopComb.CohomotopyRingOver.ofDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.ofDegree

#check @TopComb.CohomotopyRingOver.ofPair
/--
info: 'TopComb.CohomotopyRingOver.ofPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.ofPair

#check @TopComb.CohomotopyRingOver.ofPair_mul
/--
info: 'TopComb.CohomotopyRingOver.ofPair_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.ofPair_mul

#check @TopComb.CohomotopyRingOver.one_eq
/--
info: 'TopComb.CohomotopyRingOver.one_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.one_eq

#check @TopComb.CohomotopyRingOver.exists_ofPair_mul
/--
info: 'TopComb.CohomotopyRingOver.exists_ofPair_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.exists_ofPair_mul

#check @TopComb.CohomotopyRingOver.integralSubring
/--
info: 'TopComb.CohomotopyRingOver.integralSubring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.integralSubring

#check @TopComb.CohomotopyRingOver.ofPair_mem_integralSubring
/--
info: 'TopComb.CohomotopyRingOver.ofPair_mem_integralSubring' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.ofPair_mem_integralSubring

#check @TopComb.DegreePairOver.cap
/--
info: 'TopComb.DegreePairOver.cap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.cap

#check @TopComb.ClassSumOver.capSum
/--
info: 'TopComb.ClassSumOver.capSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.capSum

#check @TopComb.ClassSumOver.capSum_comp
/--
info: 'TopComb.ClassSumOver.capSum_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.capSum_comp

#check @TopComb.ClassSumOver.pull_capSum
/--
info: 'TopComb.ClassSumOver.pull_capSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.pull_capSum

#check @TopComb.ClassSumOver.capSum_pointMap_id
/--
info: 'TopComb.ClassSumOver.capSum_pointMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.capSum_pointMap_id

#check @TopComb.ClassSumOver.capSum_pointMap_mul
/--
info: 'TopComb.ClassSumOver.capSum_pointMap_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.capSum_pointMap_mul

#check @TopComb.ClassSumOver.capSum_pull_counit
/--
info: 'TopComb.ClassSumOver.capSum_pull_counit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.capSum_pull_counit

#check @TopComb.ClassSumOver.push_counit_capSum
/--
info: 'TopComb.ClassSumOver.push_counit_capSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.push_counit_capSum

#check @TopComb.SpaceCohomotopyOver
/--
info: 'TopComb.SpaceCohomotopyOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopyOver

#check @TopComb.SpaceCohomotopyOver.Maps
/--
info: 'TopComb.SpaceCohomotopyOver.Maps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopyOver.Maps

#check @TopComb.SpaceCohomotopyOver.ofPair
/--
info: 'TopComb.SpaceCohomotopyOver.ofPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopyOver.ofPair

#check @TopComb.SpaceCohomotopyOver.along
/--
info: 'TopComb.SpaceCohomotopyOver.along' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopyOver.along

#check @TopComb.SpaceCohomotopyOver.mulHom
/--
info: 'TopComb.SpaceCohomotopyOver.mulHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopyOver.mulHom

#check @TopComb.SpaceCohomotopyOver.along_mul
/--
info: 'TopComb.SpaceCohomotopyOver.along_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopyOver.along_mul

#check @TopComb.SpaceCohomotopyOver.ofPair_mul
/--
info: 'TopComb.SpaceCohomotopyOver.ofPair_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopyOver.ofPair_mul

#check @TopComb.SpaceCohomotopyOver.exists_ofPair_mul
/--
info: 'TopComb.SpaceCohomotopyOver.exists_ofPair_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopyOver.exists_ofPair_mul

#check @TopComb.SpaceCohomotopyOver.along_self_pull
/--
info: 'TopComb.SpaceCohomotopyOver.along_self_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopyOver.along_self_pull

#check @TopComb.SpaceCohomotopyOver.restrict
/--
info: 'TopComb.SpaceCohomotopyOver.restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopyOver.restrict

#check @TopComb.SpaceCohomotopyOver.ofPoint
/--
info: 'TopComb.SpaceCohomotopyOver.ofPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopyOver.ofPoint

#check @TopComb.SpaceCohomotopyOver.bijective_ofPoint
/--
info: 'TopComb.SpaceCohomotopyOver.bijective_ofPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopyOver.bijective_ofPoint

#check @TopComb.SpaceCohomotopyOver.sign
/--
info: 'TopComb.SpaceCohomotopyOver.sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopyOver.sign

#check @TopComb.CohomotopyRingOver.sign
/--
info: 'TopComb.CohomotopyRingOver.sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.sign

#check @TopComb.IsGradedActionStable
/--
info: 'TopComb.IsGradedActionStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable

#check @TopComb.isGradedActionStable_top
/--
info: 'TopComb.isGradedActionStable_top' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGradedActionStable_top

#check @TopComb.IsTransferStable.isGradedActionStable
/--
info: 'TopComb.IsTransferStable.isGradedActionStable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsTransferStable.isGradedActionStable

#check @TopComb.IsGradedActionStable.lineObj
/--
info: 'TopComb.IsGradedActionStable.lineObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.lineObj

#check @TopComb.IsGradedActionStable.lineHom
/--
info: 'TopComb.IsGradedActionStable.lineHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.lineHom

#check @TopComb.IsSuspensionStableOver.repObj
/--
info: 'TopComb.IsSuspensionStableOver.repObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSuspensionStableOver.repObj

#check @TopComb.IsSuspensionStableOver.map
/--
info: 'TopComb.IsSuspensionStableOver.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSuspensionStableOver.map

#check @TopComb.IsSuspensionStableOver.sumHom
/--
info: 'TopComb.IsSuspensionStableOver.sumHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSuspensionStableOver.sumHom

#check @TopComb.SuspensionFunctorOver
/--
info: 'TopComb.SuspensionFunctorOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver

#check @TopComb.IsGradedActionStable.sph_mem
/--
info: 'TopComb.IsGradedActionStable.sph_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.sph_mem

#check @TopComb.IsGradedActionStable.sph
/--
info: 'TopComb.IsGradedActionStable.sph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.sph

#check @TopComb.IsGradedActionStable.sphHom
/--
info: 'TopComb.IsGradedActionStable.sphHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.sphHom

#check @TopComb.IsGradedActionStable.sphPush
/--
info: 'TopComb.IsGradedActionStable.sphPush' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.sphPush

#check @TopComb.IsGradedActionStable.repRelabelHom
/--
info: 'TopComb.IsGradedActionStable.repRelabelHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.repRelabelHom

#check @TopComb.IsGradedActionStable.linePushHom
/--
info: 'TopComb.IsGradedActionStable.linePushHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.linePushHom

#check @TopComb.IsGradedActionStable.twistHom
/--
info: 'TopComb.IsGradedActionStable.twistHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.twistHom

#check @TopComb.IsGradedActionStable.repPushHom
/--
info: 'TopComb.IsGradedActionStable.repPushHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.repPushHom

#check @TopComb.SuspensionFunctorOver.sphAux
/--
info: 'TopComb.SuspensionFunctorOver.sphAux' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.sphAux

#check @TopComb.SuspensionFunctorOver.sph
/--
info: 'TopComb.SuspensionFunctorOver.sph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.sph

#check @TopComb.SuspensionFunctorOver.rep_sph_push
/--
info: 'TopComb.SuspensionFunctorOver.rep_sph_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.rep_sph_push

#check @TopComb.SuspensionFunctorOver.sph_sum
/--
info: 'TopComb.SuspensionFunctorOver.sph_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.sph_sum

#check @TopComb.DegreePairOver.ofReps
/--
info: 'TopComb.DegreePairOver.ofReps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.ofReps

#check @TopComb.stableOfMapOver
/--
info: 'TopComb.stableOfMapOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableOfMapOver

#check @TopComb.ClassSumOver.ofMap
/--
info: 'TopComb.ClassSumOver.ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.ofMap

#check @TopComb.SuspensionFunctorOver.extension
/--
info: 'TopComb.SuspensionFunctorOver.extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.extension

#check @TopComb.SuspensionFunctorOver.sph_rep_twist
/--
info: 'TopComb.SuspensionFunctorOver.sph_rep_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.sph_rep_twist

#check @TopComb.SuspensionFunctorOver.sph_onStable_suspend
/--
info: 'TopComb.SuspensionFunctorOver.sph_onStable_suspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.sph_onStable_suspend

#check @TopComb.SuspensionFunctorOver.stableMap
/--
info: 'TopComb.SuspensionFunctorOver.stableMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.stableMap

#check @TopComb.SuspensionFunctorOver.stableMap_add
/--
info: 'TopComb.SuspensionFunctorOver.stableMap_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.stableMap_add

#check @TopComb.SuspensionFunctorOver.stableMap_map
/--
info: 'TopComb.SuspensionFunctorOver.stableMap_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.stableMap_map

#check @TopComb.SuspensionFunctorOver.stableMap_comp
/--
info: 'TopComb.SuspensionFunctorOver.stableMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.stableMap_comp

#check @TopComb.SuspensionFunctorOver.stableMap_shift
/--
info: 'TopComb.SuspensionFunctorOver.stableMap_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.stableMap_shift

#check @TopComb.SuspensionFunctorOver.stableMap_ofMap
/--
info: 'TopComb.SuspensionFunctorOver.stableMap_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.stableMap_ofMap

#check @TopComb.SuspensionFunctorOver.stableMap_transition
/--
info: 'TopComb.SuspensionFunctorOver.stableMap_transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.stableMap_transition

#check @TopComb.SuspensionFunctorOver.stableMap_id
/--
info: 'TopComb.SuspensionFunctorOver.stableMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.stableMap_id

#check @TopComb.SuspensionFunctorOver.sph_sph_twist
/--
info: 'TopComb.SuspensionFunctorOver.sph_sph_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.sph_sph_twist

#check @TopComb.SuspensionFunctorOver.total
/--
info: 'TopComb.SuspensionFunctorOver.total' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.total

#check @TopComb.SuspensionFunctorOver.total_comp
/--
info: 'TopComb.SuspensionFunctorOver.total_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.total_comp

#check @TopComb.SuspensionFunctorOver.along
/--
info: 'TopComb.SuspensionFunctorOver.along' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.along

#check @TopComb.SuspensionFunctorOver.along_comp
/--
info: 'TopComb.SuspensionFunctorOver.along_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.along_comp

#check @TopComb.SuspensionFunctorOver.map_along
/--
info: 'TopComb.SuspensionFunctorOver.map_along' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.map_along

#check @TopComb.SuspensionFunctorOver.along_pointMap_mul
/--
info: 'TopComb.SuspensionFunctorOver.along_pointMap_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.along_pointMap_mul

#check @TopComb.SuspensionFunctorOver.map_along_pointMap
/--
info: 'TopComb.SuspensionFunctorOver.map_along_pointMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.map_along_pointMap

#check @TopComb.SuspensionFunctorOver.along_ofPoint
/--
info: 'TopComb.SuspensionFunctorOver.along_ofPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.along_ofPoint

#check @TopComb.SuspensionFunctorOver.markedHom
/--
info: 'TopComb.SuspensionFunctorOver.markedHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.markedHom

#check @TopComb.SuspensionFunctorOver.cap_stableOfMapOver
/--
info: 'TopComb.SuspensionFunctorOver.cap_stableOfMapOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.cap_stableOfMapOver

#check @TopComb.SuspensionFunctorOver.along_of_cap_eq_ofMap
/--
info: 'TopComb.SuspensionFunctorOver.along_of_cap_eq_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.along_of_cap_eq_ofMap

#check @TopComb.SuspensionFunctorOver.along_ofMap
/--
info: 'TopComb.SuspensionFunctorOver.along_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.along_ofMap

#check @TopComb.SuspensionFunctorOver.DegreeRelation
/--
info: 'TopComb.SuspensionFunctorOver.DegreeRelation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.DegreeRelation

#check @TopComb.SuspensionFunctorOver.DegreeRelation.deg
/--
info: 'TopComb.SuspensionFunctorOver.DegreeRelation.deg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.DegreeRelation.deg

#check @TopComb.SuspensionFunctorOver.DegreeRelation.has_stableMap
/--
info: 'TopComb.SuspensionFunctorOver.DegreeRelation.has_stableMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.DegreeRelation.has_stableMap

#check @TopComb.StableClassesOver.stableClassOver_neg
/--
info: 'TopComb.StableClassesOver.stableClassOver_neg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.stableClassOver_neg

#check @TopComb.StableClassesOver.ofMap_twist_line
/--
info: 'TopComb.StableClassesOver.ofMap_twist_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.ofMap_twist_line

#check @TopComb.IsGradedActionStable.lineTwistHom
/--
info: 'TopComb.IsGradedActionStable.lineTwistHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.lineTwistHom

#check @TopComb.SuspensionFunctorOver.map_twist_line
/--
info: 'TopComb.SuspensionFunctorOver.map_twist_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.map_twist_line

#check @TopComb.SuspensionFunctorOver.line_onStable_suspend
/--
info: 'TopComb.SuspensionFunctorOver.line_onStable_suspend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.line_onStable_suspend

#check @TopComb.SuspensionFunctorOver.lineSphTwist
/--
info: 'TopComb.SuspensionFunctorOver.lineSphTwist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.lineSphTwist

#check @TopComb.SuspensionFunctorOver.sphLineTwist
/--
info: 'TopComb.SuspensionFunctorOver.sphLineTwist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.sphLineTwist

#check @TopComb.SuspensionFunctorOver.line_sph_twist
/--
info: 'TopComb.SuspensionFunctorOver.line_sph_twist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.line_sph_twist

#check @TopComb.SuspensionFunctorOver.line_stableMap
/--
info: 'TopComb.SuspensionFunctorOver.line_stableMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.line_stableMap

#check @TopComb.SuspensionFunctorOver.line_along
/--
info: 'TopComb.SuspensionFunctorOver.line_along' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.line_along

#check @TopComb.SuspensionFunctorOver.sph_along
/--
info: 'TopComb.SuspensionFunctorOver.sph_along' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.sph_along

#check @TopComb.SuspensionFunctorOver.rep_along
/--
info: 'TopComb.SuspensionFunctorOver.rep_along' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.rep_along

#check @TopComb.StableHomologyTheoryOver.totalFunctor
/--
info: 'TopComb.StableHomologyTheoryOver.totalFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.totalFunctor

#check @TopComb.StableHomologyTheoryOver.repShift
/--
info: 'TopComb.StableHomologyTheoryOver.repShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.repShift

#check @TopComb.StableHomologyTheoryOver.repShift_eq_susp
/--
info: 'TopComb.StableHomologyTheoryOver.repShift_eq_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.repShift_eq_susp

#check @TopComb.StableHomologyTheoryOver.lineShift
/--
info: 'TopComb.StableHomologyTheoryOver.lineShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.lineShift

#check @TopComb.StableHomologyTheoryOver.push_sumHom_repShift
/--
info: 'TopComb.StableHomologyTheoryOver.push_sumHom_repShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.push_sumHom_repShift

#check @TopComb.StableHomologyTheoryOver.repShift_lineShift
/--
info: 'TopComb.StableHomologyTheoryOver.repShift_lineShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.repShift_lineShift

#check @TopComb.StableHomologyTheoryOver.totalSuspension
/--
info: 'TopComb.StableHomologyTheoryOver.totalSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.totalSuspension

#check @TopComb.StableHomologyTheoryOver.totalFunctor_isHalfExact
/--
info: 'TopComb.StableHomologyTheoryOver.totalFunctor_isHalfExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.totalFunctor_isHalfExact

#check @TopComb.StableCohomologyTheoryOver.totalFunctor
/--
info: 'TopComb.StableCohomologyTheoryOver.totalFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.totalFunctor

#check @TopComb.StableCohomologyTheoryOver.repShift
/--
info: 'TopComb.StableCohomologyTheoryOver.repShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.repShift

#check @TopComb.StableCohomologyTheoryOver.repShift_eq_susp
/--
info: 'TopComb.StableCohomologyTheoryOver.repShift_eq_susp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.repShift_eq_susp

#check @TopComb.StableCohomologyTheoryOver.lineShift
/--
info: 'TopComb.StableCohomologyTheoryOver.lineShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.lineShift

#check @TopComb.StableCohomologyTheoryOver.res_sumHom_repShift
/--
info: 'TopComb.StableCohomologyTheoryOver.res_sumHom_repShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.res_sumHom_repShift

#check @TopComb.StableCohomologyTheoryOver.lineShift_repShift
/--
info: 'TopComb.StableCohomologyTheoryOver.lineShift_repShift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.lineShift_repShift

#check @TopComb.StableCohomologyTheoryOver.repShiftIso
/--
info: 'TopComb.StableCohomologyTheoryOver.repShiftIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.repShiftIso

#check @TopComb.StableCohomologyTheoryOver.lineShiftIso
/--
info: 'TopComb.StableCohomologyTheoryOver.lineShiftIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.lineShiftIso

#check @TopComb.StableCohomologyTheoryOver.totalSuspension
/--
info: 'TopComb.StableCohomologyTheoryOver.totalSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.totalSuspension

#check @TopComb.StableCohomologyTheoryOver.totalFunctor_isHalfExact
/--
info: 'TopComb.StableCohomologyTheoryOver.totalFunctor_isHalfExact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.totalFunctor_isHalfExact

#check @TopComb.SphereMap.stableOver
/--
info: 'TopComb.SphereMap.stableOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereMap.stableOver

#check @TopComb.SphereMap.stableOver_congr
/--
info: 'TopComb.SphereMap.stableOver_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereMap.stableOver_congr

#check @TopComb.CohomotopyRingOver.ofSphereMap
/--
info: 'TopComb.CohomotopyRingOver.ofSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.ofSphereMap

#check @TopComb.CohomotopyRingOver.ofSphereMap_comp
/--
info: 'TopComb.CohomotopyRingOver.ofSphereMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.ofSphereMap_comp

#check @TopComb.CohomotopyRingOver.ofSphereMap_congr
/--
info: 'TopComb.CohomotopyRingOver.ofSphereMap_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.ofSphereMap_congr

#check @TopComb.IsGradedActionStable.sphereHom
/--
info: 'TopComb.IsGradedActionStable.sphereHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.sphereHom

#check @TopComb.cap_pointMap_stableOver
/--
info: 'TopComb.cap_pointMap_stableOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cap_pointMap_stableOver

#check @TopComb.SuspensionFunctorOver.along_ofSphereMap
/--
info: 'TopComb.SuspensionFunctorOver.along_ofSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.along_ofSphereMap

#check @TopComb.suspendSmash_pointMap
/--
info: 'TopComb.suspendSmash_pointMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.suspendSmash_pointMap

#check @TopComb.StableCohomologyTheoryOver.degreeHom
/--
info: 'TopComb.StableCohomologyTheoryOver.degreeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.degreeHom

#check @TopComb.StableCohomologyTheoryOver.degreeRelation
/--
info: 'TopComb.StableCohomologyTheoryOver.degreeRelation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.degreeRelation

#check @TopComb.StableCohomologyTheoryOver.capProduct
/--
info: 'TopComb.StableCohomologyTheoryOver.capProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.capProduct

#check @TopComb.StableCohomologyTheoryOver.capProduct_comp
/--
info: 'TopComb.StableCohomologyTheoryOver.capProduct_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.capProduct_comp

#check @TopComb.StableCohomologyTheoryOver.res_capProduct
/--
info: 'TopComb.StableCohomologyTheoryOver.res_capProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.res_capProduct

#check @TopComb.StableCohomologyTheoryOver.repShift_capProduct_ofMap
/--
info: 'TopComb.StableCohomologyTheoryOver.repShift_capProduct_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.repShift_capProduct_ofMap

#check @TopComb.StableCohomologyTheoryOver.capProduct_ofPair
/--
info: 'TopComb.StableCohomologyTheoryOver.capProduct_ofPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.capProduct_ofPair

#check @TopComb.StableCohomologyTheoryOver.lineShift_capProduct
/--
info: 'TopComb.StableCohomologyTheoryOver.lineShift_capProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.lineShift_capProduct

#check @TopComb.StableCohomologyTheoryOver.repShift_capProduct
/--
info: 'TopComb.StableCohomologyTheoryOver.repShift_capProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.repShift_capProduct

#check @TopComb.StableCohomologyTheoryOver.cohomotopyAction
/--
info: 'TopComb.StableCohomologyTheoryOver.cohomotopyAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.cohomotopyAction

#check @TopComb.StableCohomologyTheoryOver.cohomotopyModule
/--
info: 'TopComb.StableCohomologyTheoryOver.cohomotopyModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.cohomotopyModule

#check @TopComb.StableCohomologyTheoryOver.res_smul
/--
info: 'TopComb.StableCohomologyTheoryOver.res_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.res_smul

#check @TopComb.StableCohomologyTheoryOver.repShift_smul
/--
info: 'TopComb.StableCohomologyTheoryOver.repShift_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.repShift_smul

#check @TopComb.StableCohomologyTheoryOver.lineShift_smul_sign
/--
info: 'TopComb.StableCohomologyTheoryOver.lineShift_smul_sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.lineShift_smul_sign

#check @TopComb.StableCohomologyTheoryOver.smul_ofPair
/--
info: 'TopComb.StableCohomologyTheoryOver.smul_ofPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.smul_ofPair

#check @TopComb.StableCohomologyTheoryOver.smul_ofDegree
/--
info: 'TopComb.StableCohomologyTheoryOver.smul_ofDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.smul_ofDegree

#check @TopComb.StableCohomologyTheoryOver.repShift_smul_ofSphereMap
/--
info: 'TopComb.StableCohomologyTheoryOver.repShift_smul_ofSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.repShift_smul_ofSphereMap

#check @TopComb.StableCohomologyTheoryOver.smul_ofSphereMap
/--
info: 'TopComb.StableCohomologyTheoryOver.smul_ofSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.smul_ofSphereMap

#check @TopComb.StableCohomologyTheoryOver.smul_eq_euler
/--
info: 'TopComb.StableCohomologyTheoryOver.smul_eq_euler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.smul_eq_euler

#check @TopComb.StableCohomologyTheoryOver.smul_ofSphereMap_stem
/--
info: 'TopComb.StableCohomologyTheoryOver.smul_ofSphereMap_stem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.smul_ofSphereMap_stem

#check @TopComb.StableCohomologyTheoryOver.spaceAction
/--
info: 'TopComb.StableCohomologyTheoryOver.spaceAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.spaceAction

#check @TopComb.StableCohomologyTheoryOver.spaceModule
/--
info: 'TopComb.StableCohomologyTheoryOver.spaceModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.spaceModule

#check @TopComb.StableCohomologyTheoryOver.res_spaceModule_smul
/--
info: 'TopComb.StableCohomologyTheoryOver.res_spaceModule_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.res_spaceModule_smul

#check @TopComb.StableCohomologyTheoryOver.res_spaceModule_smul_id
/--
info: 'TopComb.StableCohomologyTheoryOver.res_spaceModule_smul_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.res_spaceModule_smul_id

#check @TopComb.StableCohomologyTheoryOver.spaceModule_ofPoint
/--
info: 'TopComb.StableCohomologyTheoryOver.spaceModule_ofPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.spaceModule_ofPoint

#check @TopComb.StableHomologyTheoryOver.degreeHom
/--
info: 'TopComb.StableHomologyTheoryOver.degreeHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.degreeHom

#check @TopComb.StableHomologyTheoryOver.degreeRelation
/--
info: 'TopComb.StableHomologyTheoryOver.degreeRelation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.degreeRelation

#check @TopComb.StableHomologyTheoryOver.capProduct
/--
info: 'TopComb.StableHomologyTheoryOver.capProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.capProduct

#check @TopComb.StableHomologyTheoryOver.capProduct_comp
/--
info: 'TopComb.StableHomologyTheoryOver.capProduct_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.capProduct_comp

#check @TopComb.StableHomologyTheoryOver.capProduct_push
/--
info: 'TopComb.StableHomologyTheoryOver.capProduct_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.capProduct_push

#check @TopComb.StableHomologyTheoryOver.repShift_capProduct_ofMap
/--
info: 'TopComb.StableHomologyTheoryOver.repShift_capProduct_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.repShift_capProduct_ofMap

#check @TopComb.StableHomologyTheoryOver.capProduct_ofPair
/--
info: 'TopComb.StableHomologyTheoryOver.capProduct_ofPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.capProduct_ofPair

#check @TopComb.StableHomologyTheoryOver.lineShift_capProduct
/--
info: 'TopComb.StableHomologyTheoryOver.lineShift_capProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.lineShift_capProduct

#check @TopComb.StableHomologyTheoryOver.repShift_capProduct
/--
info: 'TopComb.StableHomologyTheoryOver.repShift_capProduct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.repShift_capProduct

#check @TopComb.StableHomologyTheoryOver.cohomotopyAction
/--
info: 'TopComb.StableHomologyTheoryOver.cohomotopyAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.cohomotopyAction

#check @TopComb.StableHomologyTheoryOver.cohomotopyModule
/--
info: 'TopComb.StableHomologyTheoryOver.cohomotopyModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.cohomotopyModule

#check @TopComb.StableHomologyTheoryOver.push_smul
/--
info: 'TopComb.StableHomologyTheoryOver.push_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.push_smul

#check @TopComb.StableHomologyTheoryOver.repShift_smul
/--
info: 'TopComb.StableHomologyTheoryOver.repShift_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.repShift_smul

#check @TopComb.StableHomologyTheoryOver.lineShift_smul_sign
/--
info: 'TopComb.StableHomologyTheoryOver.lineShift_smul_sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.lineShift_smul_sign

#check @TopComb.StableHomologyTheoryOver.smul_ofPair
/--
info: 'TopComb.StableHomologyTheoryOver.smul_ofPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.smul_ofPair

#check @TopComb.StableHomologyTheoryOver.smul_ofDegree
/--
info: 'TopComb.StableHomologyTheoryOver.smul_ofDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.smul_ofDegree

#check @TopComb.StableHomologyTheoryOver.repShift_smul_ofSphereMap
/--
info: 'TopComb.StableHomologyTheoryOver.repShift_smul_ofSphereMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.repShift_smul_ofSphereMap

#check @TopComb.StableHomologyTheoryOver.smul_eq_euler
/--
info: 'TopComb.StableHomologyTheoryOver.smul_eq_euler' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.smul_eq_euler

#check @TopComb.StableHomologyTheoryOver.smul_ofSphereMap_stem
/--
info: 'TopComb.StableHomologyTheoryOver.smul_ofSphereMap_stem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.smul_ofSphereMap_stem

#check @TopComb.StableHomologyTheoryOver.spaceAction
/--
info: 'TopComb.StableHomologyTheoryOver.spaceAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.spaceAction

#check @TopComb.StableHomologyTheoryOver.spaceModule
/--
info: 'TopComb.StableHomologyTheoryOver.spaceModule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.spaceModule

#check @TopComb.StableHomologyTheoryOver.push_spaceModule_smul
/--
info: 'TopComb.StableHomologyTheoryOver.push_spaceModule_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.push_spaceModule_smul

#check @TopComb.StableHomologyTheoryOver.spaceModule_ofPoint
/--
info: 'TopComb.StableHomologyTheoryOver.spaceModule_ofPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.spaceModule_ofPoint

#check @TopComb.exact_mapHom
/--
info: 'TopComb.exact_mapHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exact_mapHom

#check @TopComb.PointedGSpace.coneToLine_comp_suspension_homotopic
/--
info: 'TopComb.PointedGSpace.coneToLine_comp_suspension_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PointedGSpace.coneToLine_comp_suspension_homotopic

#check @TopComb.IsGradedActionStable.coneObj
/--
info: 'TopComb.IsGradedActionStable.coneObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.coneObj

#check @TopComb.IsGradedActionStable.coneInclHom
/--
info: 'TopComb.IsGradedActionStable.coneInclHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.coneInclHom

#check @TopComb.IsGradedActionStable.coneToLineHom
/--
info: 'TopComb.IsGradedActionStable.coneToLineHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.coneToLineHom

#check @TopComb.GTopPair.IsPairIn.subObj
/--
info: 'TopComb.GTopPair.IsPairIn.subObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.IsPairIn.subObj

#check @TopComb.GTopPair.IsPairIn.spaceObj
/--
info: 'TopComb.GTopPair.IsPairIn.spaceObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.IsPairIn.spaceObj

#check @TopComb.GTopPair.IsPairIn.inclHom
/--
info: 'TopComb.GTopPair.IsPairIn.inclHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GTopPair.IsPairIn.inclHom

#check @TopComb.IsGradedActionStable.pairObj
/--
info: 'TopComb.IsGradedActionStable.pairObj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.pairObj

#check @TopComb.IsGradedActionStable.pairObjMap
/--
info: 'TopComb.IsGradedActionStable.pairObjMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.pairObjMap

#check @TopComb.IsGradedActionStable.pairIncl
/--
info: 'TopComb.IsGradedActionStable.pairIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.pairIncl

#check @TopComb.IsGradedActionStable.pairCollapse
/--
info: 'TopComb.IsGradedActionStable.pairCollapse' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGradedActionStable.pairCollapse

#check @TopComb.StableCohomologyTheoryOver.exact_res_coneIncl
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_res_coneIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_res_coneIncl

#check @TopComb.StableCohomologyTheoryOver.exact_res_coneToLine
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_res_coneToLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_res_coneToLine

#check @TopComb.StableCohomologyTheoryOver.exact_res_lineHom
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_res_lineHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_res_lineHom

#check @TopComb.StableCohomologyTheoryOver.pairDelta
/--
info: 'TopComb.StableCohomologyTheoryOver.pairDelta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.pairDelta

#check @TopComb.StableCohomologyTheoryOver.pairDelta_of
/--
info: 'TopComb.StableCohomologyTheoryOver.pairDelta_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.pairDelta_of

#check @TopComb.StableCohomologyTheoryOver.pairDelta_naturality
/--
info: 'TopComb.StableCohomologyTheoryOver.pairDelta_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.pairDelta_naturality

#check @TopComb.StableCohomologyTheoryOver.exact_pairDelta_res
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_pairDelta_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_pairDelta_res

#check @TopComb.StableCohomologyTheoryOver.exact_res_res
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_res_res' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_res_res

#check @TopComb.StableCohomologyTheoryOver.exact_res_pairDelta
/--
info: 'TopComb.StableCohomologyTheoryOver.exact_res_pairDelta' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exact_res_pairDelta

#check @TopComb.StableCohomologyTheoryOver.pairDelta_smul
/--
info: 'TopComb.StableCohomologyTheoryOver.pairDelta_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.pairDelta_smul

#check @TopComb.StableCohomologyTheoryOver.spaceModule_subDiagonal
/--
info: 'TopComb.StableCohomologyTheoryOver.spaceModule_subDiagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.spaceModule_subDiagonal

#check @TopComb.StableHomologyTheoryOver.exact_push_coneIncl
/--
info: 'TopComb.StableHomologyTheoryOver.exact_push_coneIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exact_push_coneIncl

#check @TopComb.StableHomologyTheoryOver.exact_push_coneToLine
/--
info: 'TopComb.StableHomologyTheoryOver.exact_push_coneToLine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exact_push_coneToLine

#check @TopComb.StableHomologyTheoryOver.exact_push_lineHom
/--
info: 'TopComb.StableHomologyTheoryOver.exact_push_lineHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exact_push_lineHom

#check @TopComb.StableHomologyTheoryOver.pairConnecting
/--
info: 'TopComb.StableHomologyTheoryOver.pairConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.pairConnecting

#check @TopComb.StableHomologyTheoryOver.lineShift_pairConnecting
/--
info: 'TopComb.StableHomologyTheoryOver.lineShift_pairConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.lineShift_pairConnecting

#check @TopComb.StableHomologyTheoryOver.exact_push_push
/--
info: 'TopComb.StableHomologyTheoryOver.exact_push_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exact_push_push

#check @TopComb.StableHomologyTheoryOver.exact_push_pairConnecting
/--
info: 'TopComb.StableHomologyTheoryOver.exact_push_pairConnecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exact_push_pairConnecting

#check @TopComb.StableHomologyTheoryOver.exact_pairConnecting_push
/--
info: 'TopComb.StableHomologyTheoryOver.exact_pairConnecting_push' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exact_pairConnecting_push

#check @TopComb.StableHomologyTheoryOver.pairConnecting_smul
/--
info: 'TopComb.StableHomologyTheoryOver.pairConnecting_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.pairConnecting_smul

#check @TopComb.StableHomologyTheoryOver.spaceModule_subDiagonal
/--
info: 'TopComb.StableHomologyTheoryOver.spaceModule_subDiagonal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.spaceModule_subDiagonal

#check @TopComb.DegreeHomOver.toStableClasses_shift
/--
info: 'TopComb.DegreeHomOver.toStableClasses_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreeHomOver.toStableClasses_shift

#check @TopComb.DegreePairOver.degree_toPair_congr
/--
info: 'TopComb.DegreePairOver.degree_toPair_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.degree_toPair_congr

#check @TopComb.DegreePairOver.toStableClasses_transition
/--
info: 'TopComb.DegreePairOver.toStableClasses_transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.toStableClasses_transition

#check @TopComb.ClassSumOver.toClassSum
/--
info: 'TopComb.ClassSumOver.toClassSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.toClassSum

#check @TopComb.ClassSumOver.toClassSum_comp
/--
info: 'TopComb.ClassSumOver.toClassSum_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.toClassSum_comp

#check @TopComb.ClassSumOver.toClassSum_capSum
/--
info: 'TopComb.ClassSumOver.toClassSum_capSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.toClassSum_capSum

#check @TopComb.ClassSumOver.toClassSum_pull
/--
info: 'TopComb.ClassSumOver.toClassSum_pull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.toClassSum_pull

#check @TopComb.ClassSumOver.toClassSum_sign
/--
info: 'TopComb.ClassSumOver.toClassSum_sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.toClassSum_sign

#check @TopComb.DegreePair.toTop
/--
info: 'TopComb.DegreePair.toTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePair.toTop

#check @TopComb.ClassSumOver.topClass
/--
info: 'TopComb.ClassSumOver.topClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.topClass

#check @TopComb.ClassSumOver.ofClassSum
/--
info: 'TopComb.ClassSumOver.ofClassSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.ofClassSum

#check @TopComb.ClassSumOver.bijective_toClassSum
/--
info: 'TopComb.ClassSumOver.bijective_toClassSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.bijective_toClassSum

#check @TopComb.CohomotopyRingOver.toCohomotopyRing
/--
info: 'TopComb.CohomotopyRingOver.toCohomotopyRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.toCohomotopyRing

#check @TopComb.CohomotopyRingOver.finiteEquiv
/--
info: 'TopComb.CohomotopyRingOver.finiteEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.finiteEquiv

#check @TopComb.SpaceCohomotopyOver.toSpaceCohomotopy
/--
info: 'TopComb.SpaceCohomotopyOver.toSpaceCohomotopy' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopyOver.toSpaceCohomotopy

#check @TopComb.SpaceCohomotopyOver.toSpaceCohomotopy_restrict
/--
info: 'TopComb.SpaceCohomotopyOver.toSpaceCohomotopy_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopyOver.toSpaceCohomotopy_restrict

#check @TopComb.SpaceCohomotopyOver.toSpaceCohomotopy_ofPoint
/--
info: 'TopComb.SpaceCohomotopyOver.toSpaceCohomotopy_ofPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopyOver.toSpaceCohomotopy_ofPoint

#check @TopComb.SpaceCohomotopyOver.finiteEquiv
/--
info: 'TopComb.SpaceCohomotopyOver.finiteEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpaceCohomotopyOver.finiteEquiv
