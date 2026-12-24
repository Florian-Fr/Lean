module

import TopComb.EquivariantHomotopy.TheoryGradingsLie.CohomotopyGradings
import TopComb.EquivariantHomotopy.TheoryGradingsLie.EvenUnits
import TopComb.EquivariantHomotopy.TheoryGradingsLie.FiniteComparison
import TopComb.EquivariantHomotopy.TheoryGradingsLie.GradedCommutativity
import TopComb.EquivariantHomotopy.TheoryGradingsLie.GradingComparison
import TopComb.EquivariantHomotopy.TheoryGradingsLie.IdentityElement
import TopComb.EquivariantHomotopy.TheoryGradingsLie.IntegerGradings
import TopComb.EquivariantHomotopy.TheoryGradingsLie.PushGradings
import TopComb.EquivariantHomotopy.TheoryGradingsLie.RealGradings
import TopComb.EquivariantHomotopy.TheoryGradingsLie.RealRepresentations
import TopComb.EquivariantHomotopy.TheoryGradingsLie.Regrading
import TopComb.EquivariantHomotopy.TheoryGradingsLie.SemisimpleRepresentations
import TopComb.EquivariantHomotopy.TheoryGradingsLie.SingleGradings

/-! # Axiom audit: gradings of stable equivariant theories over `RO(G)` and `ℤ`

Prints the documented definitions and results of `EquivariantHomotopy/TheoryGradingsLie/`: the
graded commutativity of the ring of the stable maps of spheres over a class of complex
representations, its units over the kernel of `R(G) × ℤ → RO(G)` for a compact group `G`, the
theories graded over `RO(G)` and `ℤ` with the same groups as a theory graded over `R(G) × ℤ`, the
systems of Thom isomorphisms, and the example of stable cohomotopy of a compact Lie group, after
T. tom Dieck, *Transformation Groups*, Section II.6, p. 145. Checks that each depends on no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/TheoryGradingsLie.lean`.
-/

#check @TopComb.AdmissibleReps.classHom_injective
/--
info: 'TopComb.AdmissibleReps.classHom_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.classHom_injective

#check @TopComb.AdmissibleReps.exists_thomShiftOver_sub
/--
info: 'TopComb.AdmissibleReps.exists_thomShiftOver_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.exists_thomShiftOver_sub

#check @TopComb.AdmissibleReps.intGrading
/--
info: 'TopComb.AdmissibleReps.intGrading' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.intGrading

#check @TopComb.AdmissibleReps.intGrading_apply
/--
info: 'TopComb.AdmissibleReps.intGrading_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.intGrading_apply

#check @TopComb.AdmissibleReps.intGrading_classOf
/--
info: 'TopComb.AdmissibleReps.intGrading_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.intGrading_classOf

#check @TopComb.AdmissibleReps.intGrading_int
/--
info: 'TopComb.AdmissibleReps.intGrading_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.intGrading_int

#check @TopComb.AdmissibleReps.thomShiftOver
/--
info: 'TopComb.AdmissibleReps.thomShiftOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.thomShiftOver

#check @TopComb.AdmissibleReps.thomShiftOver_injective
/--
info: 'TopComb.AdmissibleReps.thomShiftOver_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.thomShiftOver_injective

#check @TopComb.AdmissibleReps.thomShiftOver_mem_ker
/--
info: 'TopComb.AdmissibleReps.thomShiftOver_mem_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.thomShiftOver_mem_ker

#check @TopComb.AdmissibleReps.thomShiftOver_mk
/--
info: 'TopComb.AdmissibleReps.thomShiftOver_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AdmissibleReps.thomShiftOver_mk

#check @TopComb.ClassSumOver.capSum_pointMap_self
/--
info: 'TopComb.ClassSumOver.capSum_pointMap_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.capSum_pointMap_self

#check @TopComb.ClassSumOver.classesMap_surjective
/--
info: 'TopComb.ClassSumOver.classesMap_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.classesMap_surjective

#check @TopComb.ClassSumOver.collapseClasses
/--
info: 'TopComb.ClassSumOver.collapseClasses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.collapseClasses

#check @TopComb.ClassSumOver.collapseClasses_classesMap
/--
info: 'TopComb.ClassSumOver.collapseClasses_classesMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.collapseClasses_classesMap

#check @TopComb.ClassSumOver.degreeClass_of_pushSum
/--
info: 'TopComb.ClassSumOver.degreeClass_of_pushSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.degreeClass_of_pushSum

#check @TopComb.ClassSumOver.lineShift_degreeClass
/--
info: 'TopComb.ClassSumOver.lineShift_degreeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.lineShift_degreeClass

#check @TopComb.ClassSumOver.repShift_degreeClass
/--
info: 'TopComb.ClassSumOver.repShift_degreeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.repShift_degreeClass

#check @TopComb.ClassSumOver.sph_degreeClass
/--
info: 'TopComb.ClassSumOver.sph_degreeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.sph_degreeClass

#check @TopComb.ClassSumOver.stableMap_id
/--
info: 'TopComb.ClassSumOver.stableMap_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.stableMap_id

#check @TopComb.ClassSumOver.theory_push_degreeClass
/--
info: 'TopComb.ClassSumOver.theory_push_degreeClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.theory_push_degreeClass

#check @TopComb.ClassSumOver.total_id
/--
info: 'TopComb.ClassSumOver.total_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClassSumOver.total_id

#check @TopComb.CohomotopyRingOver.EvenUnitHom
/--
info: 'TopComb.CohomotopyRingOver.EvenUnitHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.EvenUnitHom

#check @TopComb.CohomotopyRingOver.EvenUnitHom.exists_unit_eq
/--
info: 'TopComb.CohomotopyRingOver.EvenUnitHom.exists_unit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.EvenUnitHom.exists_unit_eq

#check @TopComb.CohomotopyRingOver.EvenUnitHom.ofFree
/--
info: 'TopComb.CohomotopyRingOver.EvenUnitHom.ofFree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.EvenUnitHom.ofFree

#check @TopComb.CohomotopyRingOver.EvenUnitHom.sign_unit
/--
info: 'TopComb.CohomotopyRingOver.EvenUnitHom.sign_unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.EvenUnitHom.sign_unit

#check @TopComb.CohomotopyRingOver.EvenUnitHom.toHom
/--
info: 'TopComb.CohomotopyRingOver.EvenUnitHom.toHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.EvenUnitHom.toHom

#check @TopComb.CohomotopyRingOver.EvenUnitHom.unit
/--
info: 'TopComb.CohomotopyRingOver.EvenUnitHom.unit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.EvenUnitHom.unit

#check @TopComb.CohomotopyRingOver.EvenUnitHom.unit_congr
/--
info: 'TopComb.CohomotopyRingOver.EvenUnitHom.unit_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.EvenUnitHom.unit_congr

#check @TopComb.CohomotopyRingOver.EvenUnitHom.unit_mul
/--
info: 'TopComb.CohomotopyRingOver.EvenUnitHom.unit_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.EvenUnitHom.unit_mul

#check @TopComb.CohomotopyRingOver.EvenUnitHom.unit_self
/--
info: 'TopComb.CohomotopyRingOver.EvenUnitHom.unit_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.EvenUnitHom.unit_self

#check @TopComb.CohomotopyRingOver.IsEvenUnit
/--
info: 'TopComb.CohomotopyRingOver.IsEvenUnit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.IsEvenUnit

#check @TopComb.CohomotopyRingOver.IsEvenUnit.inv
/--
info: 'TopComb.CohomotopyRingOver.IsEvenUnit.inv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.IsEvenUnit.inv

#check @TopComb.CohomotopyRingOver.IsEvenUnit.mul
/--
info: 'TopComb.CohomotopyRingOver.IsEvenUnit.mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.IsEvenUnit.mul

#check @TopComb.CohomotopyRingOver.IsEvenUnit.one
/--
info: 'TopComb.CohomotopyRingOver.IsEvenUnit.one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.IsEvenUnit.one

#check @TopComb.CohomotopyRingOver.commute_of_sign_eq
/--
info: 'TopComb.CohomotopyRingOver.commute_of_sign_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.commute_of_sign_eq

#check @TopComb.CohomotopyRingOver.contRealUnitHom
/--
info: 'TopComb.CohomotopyRingOver.contRealUnitHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.contRealUnitHom

#check @TopComb.CohomotopyRingOver.evenUnits
/--
info: 'TopComb.CohomotopyRingOver.evenUnits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.evenUnits

#check @TopComb.CohomotopyRingOver.exists_evenUnitHom
/--
info: 'TopComb.CohomotopyRingOver.exists_evenUnitHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.exists_evenUnitHom

#check @TopComb.CohomotopyRingOver.exists_isEvenUnit_of_mem_ker
/--
info: 'TopComb.CohomotopyRingOver.exists_isEvenUnit_of_mem_ker' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.exists_isEvenUnit_of_mem_ker

#check @TopComb.CohomotopyRingOver.exists_isEvenUnit_of_realIso
/--
info: 'TopComb.CohomotopyRingOver.exists_isEvenUnit_of_realIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.exists_isEvenUnit_of_realIso

#check @TopComb.CohomotopyRingOver.mul_ofPair
/--
info: 'TopComb.CohomotopyRingOver.mul_ofPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.mul_ofPair

#check @TopComb.CohomotopyRingOver.ofDegree_mul_comm
/--
info: 'TopComb.CohomotopyRingOver.ofDegree_mul_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.ofDegree_mul_comm

#check @TopComb.CohomotopyRingOver.ofPair_mul_comm
/--
info: 'TopComb.CohomotopyRingOver.ofPair_mul_comm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.ofPair_mul_comm

#check @TopComb.CohomotopyRingOver.ofRealIso
/--
info: 'TopComb.CohomotopyRingOver.ofRealIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.ofRealIso

#check @TopComb.CohomotopyRingOver.ofRealIso_symm_mul
/--
info: 'TopComb.CohomotopyRingOver.ofRealIso_symm_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.ofRealIso_symm_mul

#check @TopComb.CohomotopyRingOver.pointedAction_id
/--
info: 'TopComb.CohomotopyRingOver.pointedAction_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.pointedAction_id

#check @TopComb.CohomotopyRingOver.pointedAction_injective
/--
info: 'TopComb.CohomotopyRingOver.pointedAction_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.pointedAction_injective

#check @TopComb.CohomotopyRingOver.sign_iterate_iterate
/--
info: 'TopComb.CohomotopyRingOver.sign_iterate_iterate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.sign_iterate_iterate

#check @TopComb.CohomotopyRingOver.sign_iterate_ofPair
/--
info: 'TopComb.CohomotopyRingOver.sign_iterate_ofPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.sign_iterate_ofPair

#check @TopComb.CohomotopyRingOver.sign_sign
/--
info: 'TopComb.CohomotopyRingOver.sign_sign' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CohomotopyRingOver.sign_sign

#check @TopComb.ComplexRepClass.dimension
/--
info: 'TopComb.ComplexRepClass.dimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ComplexRepClass.dimension

#check @TopComb.ContinuousReps.abelianContFDRep
/--
info: 'TopComb.ContinuousReps.abelianContFDRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ContinuousReps.abelianContFDRep

#check @TopComb.ContinuousReps.class_eq_add
/--
info: 'TopComb.ContinuousReps.class_eq_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ContinuousReps.class_eq_add

#check @TopComb.ContinuousReps.free_contRepRing
/--
info: 'TopComb.ContinuousReps.free_contRepRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ContinuousReps.free_contRepRing

#check @TopComb.ContinuousReps.injective_repLinearMap
/--
info: 'TopComb.ContinuousReps.injective_repLinearMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ContinuousReps.injective_repLinearMap

#check @TopComb.ContinuousReps.isFiniteSemisimpleCategory
/--
info: 'TopComb.ContinuousReps.isFiniteSemisimpleCategory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ContinuousReps.isFiniteSemisimpleCategory

#check @TopComb.ContinuousReps.nonempty_iso_of_class_eq
/--
info: 'TopComb.ContinuousReps.nonempty_iso_of_class_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ContinuousReps.nonempty_iso_of_class_eq

#check @TopComb.ContinuousReps.repHom
/--
info: 'TopComb.ContinuousReps.repHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ContinuousReps.repHom

#check @TopComb.ContinuousReps.repHom_ext
/--
info: 'TopComb.ContinuousReps.repHom_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ContinuousReps.repHom_ext

#check @TopComb.ContinuousReps.repLinearMap
/--
info: 'TopComb.ContinuousReps.repLinearMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ContinuousReps.repLinearMap

#check @TopComb.ContinuousReps.repLinearMap_comp
/--
info: 'TopComb.ContinuousReps.repLinearMap_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ContinuousReps.repLinearMap_comp

#check @TopComb.ContinuousReps.repLinearMap_repHom
/--
info: 'TopComb.ContinuousReps.repLinearMap_repHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ContinuousReps.repLinearMap_repHom

#check @TopComb.ContinuousReps.repLinearMap_smul
/--
info: 'TopComb.ContinuousReps.repLinearMap_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ContinuousReps.repLinearMap_smul

#check @TopComb.ContinuousReps.splitMonoCategory
/--
info: 'TopComb.ContinuousReps.splitMonoCategory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ContinuousReps.splitMonoCategory

#check @TopComb.ContinuousReps.surjective_repLinearMap
/--
info: 'TopComb.ContinuousReps.surjective_repLinearMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ContinuousReps.surjective_repLinearMap

#check @TopComb.DegreePairOver.exists_shift_eq_ofMap
/--
info: 'TopComb.DegreePairOver.exists_shift_eq_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.exists_shift_eq_ofMap

#check @TopComb.DegreePairOver.sign_eq_one_of_realEquiv
/--
info: 'TopComb.DegreePairOver.sign_eq_one_of_realEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DegreePairOver.sign_eq_one_of_realEquiv

#check @TopComb.StableClassesOver.eq_zero_of_trivialRep
/--
info: 'TopComb.StableClassesOver.eq_zero_of_trivialRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.eq_zero_of_trivialRep

#check @TopComb.StableClassesOver.mapHom_ofMap
/--
info: 'TopComb.StableClassesOver.mapHom_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_ofMap

#check @TopComb.StableClassesOver.mapHom_relabel_suspendHom
/--
info: 'TopComb.StableClassesOver.mapHom_relabel_suspendHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.mapHom_relabel_suspendHom

#check @TopComb.StableClassesOver.suspendHom_stableClassOver_eq_ofMap
/--
info: 'TopComb.StableClassesOver.suspendHom_stableClassOver_eq_ofMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableClassesOver.suspendHom_stableClassOver_eq_ofMap

#check @TopComb.StableCohomologyTheoryOver.Comparison
/--
info: 'TopComb.StableCohomologyTheoryOver.Comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.Comparison

#check @TopComb.StableCohomologyTheoryOver.Comparison.map_eq
/--
info: 'TopComb.StableCohomologyTheoryOver.Comparison.map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.Comparison.map_eq

#check @TopComb.StableCohomologyTheoryOver.Comparison.transition
/--
info: 'TopComb.StableCohomologyTheoryOver.Comparison.transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.Comparison.transition

#check @TopComb.StableCohomologyTheoryOver.Comparison.transition_app_comp
/--
info: 'TopComb.StableCohomologyTheoryOver.Comparison.transition_app_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.Comparison.transition_app_comp

#check @TopComb.StableCohomologyTheoryOver.Comparison.transitions
/--
info: 'TopComb.StableCohomologyTheoryOver.Comparison.transitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.Comparison.transitions

#check @TopComb.StableCohomologyTheoryOver.ThomSystem
/--
info: 'TopComb.StableCohomologyTheoryOver.ThomSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.ThomSystem

#check @TopComb.StableCohomologyTheoryOver.ThomSystem.thomDegree_eq
/--
info: 'TopComb.StableCohomologyTheoryOver.ThomSystem.thomDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.ThomSystem.thomDegree_eq

#check @TopComb.StableCohomologyTheoryOver.ThomSystem.thomIso
/--
info: 'TopComb.StableCohomologyTheoryOver.ThomSystem.thomIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.ThomSystem.thomIso

#check @TopComb.StableCohomologyTheoryOver.ThomSystem.thomIso_comp
/--
info: 'TopComb.StableCohomologyTheoryOver.ThomSystem.thomIso_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.ThomSystem.thomIso_comp

#check @TopComb.StableCohomologyTheoryOver.ThomSystem.thomIso_naturality
/--
info: 'TopComb.StableCohomologyTheoryOver.ThomSystem.thomIso_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.ThomSystem.thomIso_naturality

#check @TopComb.StableCohomologyTheoryOver.ThomSystem.transitions
/--
info: 'TopComb.StableCohomologyTheoryOver.ThomSystem.transitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.ThomSystem.transitions

#check @TopComb.StableCohomologyTheoryOver.Transitions
/--
info: 'TopComb.StableCohomologyTheoryOver.Transitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.Transitions

#check @TopComb.StableCohomologyTheoryOver.Transitions.comparison
/--
info: 'TopComb.StableCohomologyTheoryOver.Transitions.comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.Transitions.comparison

#check @TopComb.StableCohomologyTheoryOver.Transitions.pushforward
/--
info: 'TopComb.StableCohomologyTheoryOver.Transitions.pushforward' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.Transitions.pushforward

#check @TopComb.StableCohomologyTheoryOver.Transitions.thomSystem
/--
info: 'TopComb.StableCohomologyTheoryOver.Transitions.thomSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.Transitions.thomSystem

#check @TopComb.StableCohomologyTheoryOver.compareSpheres
/--
info: 'TopComb.StableCohomologyTheoryOver.compareSpheres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.compareSpheres

#check @TopComb.StableCohomologyTheoryOver.compareSpheres_naturality
/--
info: 'TopComb.StableCohomologyTheoryOver.compareSpheres_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.compareSpheres_naturality

#check @TopComb.StableCohomologyTheoryOver.contRealTransitions
/--
info: 'TopComb.StableCohomologyTheoryOver.contRealTransitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.contRealTransitions

#check @TopComb.StableCohomologyTheoryOver.exists_comparison_iff
/--
info: 'TopComb.StableCohomologyTheoryOver.exists_comparison_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exists_comparison_iff

#check @TopComb.StableCohomologyTheoryOver.exists_integerGrading_iff
/--
info: 'TopComb.StableCohomologyTheoryOver.exists_integerGrading_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exists_integerGrading_iff

#check @TopComb.StableCohomologyTheoryOver.exists_realGrading
/--
info: 'TopComb.StableCohomologyTheoryOver.exists_realGrading' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.exists_realGrading

#check @TopComb.StableCohomologyTheoryOver.pushGrading
/--
info: 'TopComb.StableCohomologyTheoryOver.pushGrading' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.pushGrading

#check @TopComb.StableCohomologyTheoryOver.regrade
/--
info: 'TopComb.StableCohomologyTheoryOver.regrade' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.regrade

#check @TopComb.StableCohomologyTheoryOver.regrade_σ
/--
info: 'TopComb.StableCohomologyTheoryOver.regrade_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.regrade_σ

#check @TopComb.StableCohomologyTheoryOver.regrade_σRep
/--
info: 'TopComb.StableCohomologyTheoryOver.regrade_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.regrade_σRep

#check @TopComb.StableCohomologyTheoryOver.regrade_σRep_eqToHom
/--
info: 'TopComb.StableCohomologyTheoryOver.regrade_σRep_eqToHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.regrade_σRep_eqToHom

#check @TopComb.StableCohomologyTheoryOver.regrade_σ_eqToHom
/--
info: 'TopComb.StableCohomologyTheoryOver.regrade_σ_eqToHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.regrade_σ_eqToHom

#check @TopComb.StableCohomologyTheoryOver.unitTransitionHom
/--
info: 'TopComb.StableCohomologyTheoryOver.unitTransitionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.unitTransitionHom

#check @TopComb.StableCohomologyTheoryOver.unitTransitionHom_naturality
/--
info: 'TopComb.StableCohomologyTheoryOver.unitTransitionHom_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.unitTransitionHom_naturality

#check @TopComb.StableCohomologyTheoryOver.unitTransitionHom_self
/--
info: 'TopComb.StableCohomologyTheoryOver.unitTransitionHom_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.unitTransitionHom_self

#check @TopComb.StableCohomologyTheoryOver.unitTransitionHom_trans
/--
info: 'TopComb.StableCohomologyTheoryOver.unitTransitionHom_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.unitTransitionHom_trans

#check @TopComb.StableCohomologyTheoryOver.unitTransitionHom_σ
/--
info: 'TopComb.StableCohomologyTheoryOver.unitTransitionHom_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.unitTransitionHom_σ

#check @TopComb.StableCohomologyTheoryOver.unitTransitionHom_σRep
/--
info: 'TopComb.StableCohomologyTheoryOver.unitTransitionHom_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.unitTransitionHom_σRep

#check @TopComb.StableCohomologyTheoryOver.unitTransitions
/--
info: 'TopComb.StableCohomologyTheoryOver.unitTransitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.unitTransitions

#check @TopComb.StableCohomologyTheoryOver.unit_action_of
/--
info: 'TopComb.StableCohomologyTheoryOver.unit_action_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.unit_action_of

#check @TopComb.StableCohomologyTheoryOver.ι_eq
/--
info: 'TopComb.StableCohomologyTheoryOver.ι_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.ι_eq

#check @TopComb.StableCohomologyTheoryOver.ρ_eq
/--
info: 'TopComb.StableCohomologyTheoryOver.ρ_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.ρ_eq

#check @TopComb.StableCohomologyTheoryOver.σRep_eqToHom
/--
info: 'TopComb.StableCohomologyTheoryOver.σRep_eqToHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.σRep_eqToHom

#check @TopComb.StableCohomologyTheoryOver.σ_eqToHom
/--
info: 'TopComb.StableCohomologyTheoryOver.σ_eqToHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableCohomologyTheoryOver.σ_eqToHom

#check @TopComb.StableHomologyTheoryOver.Comparison
/--
info: 'TopComb.StableHomologyTheoryOver.Comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.Comparison

#check @TopComb.StableHomologyTheoryOver.Comparison.map_eq
/--
info: 'TopComb.StableHomologyTheoryOver.Comparison.map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.Comparison.map_eq

#check @TopComb.StableHomologyTheoryOver.Comparison.transition
/--
info: 'TopComb.StableHomologyTheoryOver.Comparison.transition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.Comparison.transition

#check @TopComb.StableHomologyTheoryOver.Comparison.transition_app_comp
/--
info: 'TopComb.StableHomologyTheoryOver.Comparison.transition_app_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.Comparison.transition_app_comp

#check @TopComb.StableHomologyTheoryOver.Comparison.transitions
/--
info: 'TopComb.StableHomologyTheoryOver.Comparison.transitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.Comparison.transitions

#check @TopComb.StableHomologyTheoryOver.ThomSystem
/--
info: 'TopComb.StableHomologyTheoryOver.ThomSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.ThomSystem

#check @TopComb.StableHomologyTheoryOver.ThomSystem.thomDegree_eq
/--
info: 'TopComb.StableHomologyTheoryOver.ThomSystem.thomDegree_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.ThomSystem.thomDegree_eq

#check @TopComb.StableHomologyTheoryOver.ThomSystem.thomIso
/--
info: 'TopComb.StableHomologyTheoryOver.ThomSystem.thomIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.ThomSystem.thomIso

#check @TopComb.StableHomologyTheoryOver.ThomSystem.thomIso_comp
/--
info: 'TopComb.StableHomologyTheoryOver.ThomSystem.thomIso_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.ThomSystem.thomIso_comp

#check @TopComb.StableHomologyTheoryOver.ThomSystem.thomIso_naturality
/--
info: 'TopComb.StableHomologyTheoryOver.ThomSystem.thomIso_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.ThomSystem.thomIso_naturality

#check @TopComb.StableHomologyTheoryOver.ThomSystem.transitions
/--
info: 'TopComb.StableHomologyTheoryOver.ThomSystem.transitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.ThomSystem.transitions

#check @TopComb.StableHomologyTheoryOver.Transitions
/--
info: 'TopComb.StableHomologyTheoryOver.Transitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.Transitions

#check @TopComb.StableHomologyTheoryOver.Transitions.comparison
/--
info: 'TopComb.StableHomologyTheoryOver.Transitions.comparison' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.Transitions.comparison

#check @TopComb.StableHomologyTheoryOver.Transitions.pushforward
/--
info: 'TopComb.StableHomologyTheoryOver.Transitions.pushforward' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.Transitions.pushforward

#check @TopComb.StableHomologyTheoryOver.Transitions.thomSystem
/--
info: 'TopComb.StableHomologyTheoryOver.Transitions.thomSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.Transitions.thomSystem

#check @TopComb.StableHomologyTheoryOver.compareSpheres
/--
info: 'TopComb.StableHomologyTheoryOver.compareSpheres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.compareSpheres

#check @TopComb.StableHomologyTheoryOver.compareSpheres_naturality
/--
info: 'TopComb.StableHomologyTheoryOver.compareSpheres_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.compareSpheres_naturality

#check @TopComb.StableHomologyTheoryOver.contRealTransitions
/--
info: 'TopComb.StableHomologyTheoryOver.contRealTransitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.contRealTransitions

#check @TopComb.StableHomologyTheoryOver.exists_comparison_iff
/--
info: 'TopComb.StableHomologyTheoryOver.exists_comparison_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exists_comparison_iff

#check @TopComb.StableHomologyTheoryOver.exists_integerGrading_iff
/--
info: 'TopComb.StableHomologyTheoryOver.exists_integerGrading_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exists_integerGrading_iff

#check @TopComb.StableHomologyTheoryOver.exists_realGrading
/--
info: 'TopComb.StableHomologyTheoryOver.exists_realGrading' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.exists_realGrading

#check @TopComb.StableHomologyTheoryOver.pushGrading
/--
info: 'TopComb.StableHomologyTheoryOver.pushGrading' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.pushGrading

#check @TopComb.StableHomologyTheoryOver.regrade
/--
info: 'TopComb.StableHomologyTheoryOver.regrade' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.regrade

#check @TopComb.StableHomologyTheoryOver.regrade_σ
/--
info: 'TopComb.StableHomologyTheoryOver.regrade_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.regrade_σ

#check @TopComb.StableHomologyTheoryOver.regrade_σRep
/--
info: 'TopComb.StableHomologyTheoryOver.regrade_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.regrade_σRep

#check @TopComb.StableHomologyTheoryOver.regrade_σRep_eqToHom
/--
info: 'TopComb.StableHomologyTheoryOver.regrade_σRep_eqToHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.regrade_σRep_eqToHom

#check @TopComb.StableHomologyTheoryOver.regrade_σ_eqToHom
/--
info: 'TopComb.StableHomologyTheoryOver.regrade_σ_eqToHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.regrade_σ_eqToHom

#check @TopComb.StableHomologyTheoryOver.unitTransitionHom
/--
info: 'TopComb.StableHomologyTheoryOver.unitTransitionHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.unitTransitionHom

#check @TopComb.StableHomologyTheoryOver.unitTransitionHom_naturality
/--
info: 'TopComb.StableHomologyTheoryOver.unitTransitionHom_naturality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.unitTransitionHom_naturality

#check @TopComb.StableHomologyTheoryOver.unitTransitionHom_self
/--
info: 'TopComb.StableHomologyTheoryOver.unitTransitionHom_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.unitTransitionHom_self

#check @TopComb.StableHomologyTheoryOver.unitTransitionHom_trans
/--
info: 'TopComb.StableHomologyTheoryOver.unitTransitionHom_trans' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.unitTransitionHom_trans

#check @TopComb.StableHomologyTheoryOver.unitTransitionHom_σ
/--
info: 'TopComb.StableHomologyTheoryOver.unitTransitionHom_σ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.unitTransitionHom_σ

#check @TopComb.StableHomologyTheoryOver.unitTransitionHom_σRep
/--
info: 'TopComb.StableHomologyTheoryOver.unitTransitionHom_σRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.unitTransitionHom_σRep

#check @TopComb.StableHomologyTheoryOver.unitTransitions
/--
info: 'TopComb.StableHomologyTheoryOver.unitTransitions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.unitTransitions

#check @TopComb.StableHomologyTheoryOver.unit_action_of
/--
info: 'TopComb.StableHomologyTheoryOver.unit_action_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.unit_action_of

#check @TopComb.StableHomologyTheoryOver.ι_eq
/--
info: 'TopComb.StableHomologyTheoryOver.ι_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.ι_eq

#check @TopComb.StableHomologyTheoryOver.ρ_eq
/--
info: 'TopComb.StableHomologyTheoryOver.ρ_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.ρ_eq

#check @TopComb.StableHomologyTheoryOver.σRep_eqToHom
/--
info: 'TopComb.StableHomologyTheoryOver.σRep_eqToHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.σRep_eqToHom

#check @TopComb.StableHomologyTheoryOver.σ_eqToHom
/--
info: 'TopComb.StableHomologyTheoryOver.σ_eqToHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableHomologyTheoryOver.σ_eqToHom

#check @TopComb.SuspensionFunctorOver.line_pointedAction
/--
info: 'TopComb.SuspensionFunctorOver.line_pointedAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.line_pointedAction

#check @TopComb.SuspensionFunctorOver.map_pointedAction
/--
info: 'TopComb.SuspensionFunctorOver.map_pointedAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.map_pointedAction

#check @TopComb.SuspensionFunctorOver.onStable_pointedAction
/--
info: 'TopComb.SuspensionFunctorOver.onStable_pointedAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.onStable_pointedAction

#check @TopComb.SuspensionFunctorOver.pointedAction
/--
info: 'TopComb.SuspensionFunctorOver.pointedAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.pointedAction

#check @TopComb.SuspensionFunctorOver.pointedAction_mul
/--
info: 'TopComb.SuspensionFunctorOver.pointedAction_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.pointedAction_mul

#check @TopComb.SuspensionFunctorOver.pointedAction_ofPair
/--
info: 'TopComb.SuspensionFunctorOver.pointedAction_ofPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.pointedAction_ofPair

#check @TopComb.SuspensionFunctorOver.rep_pointedAction
/--
info: 'TopComb.SuspensionFunctorOver.rep_pointedAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.rep_pointedAction

#check @TopComb.SuspensionFunctorOver.sph_pointedAction
/--
info: 'TopComb.SuspensionFunctorOver.sph_pointedAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.sph_pointedAction

#check @TopComb.SuspensionFunctorOver.stableMap_pointedAction
/--
info: 'TopComb.SuspensionFunctorOver.stableMap_pointedAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SuspensionFunctorOver.stableMap_pointedAction

#check @TopComb.classOf_prod_degree
/--
info: 'TopComb.classOf_prod_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.classOf_prod_degree

#check @TopComb.contGradingToReal
/--
info: 'TopComb.contGradingToReal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contGradingToReal

#check @TopComb.contGradingToReal_degree
/--
info: 'TopComb.contGradingToReal_degree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contGradingToReal_degree

#check @TopComb.contGradingToReal_fst
/--
info: 'TopComb.contGradingToReal_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contGradingToReal_fst

#check @TopComb.contGradingToReal_snd
/--
info: 'TopComb.contGradingToReal_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contGradingToReal_snd

#check @TopComb.contRealClass
/--
info: 'TopComb.contRealClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRealClass

#check @TopComb.contRealClass_congr
/--
info: 'TopComb.contRealClass_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRealClass_congr

#check @TopComb.contRealClass_prod
/--
info: 'TopComb.contRealClass_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRealClass_prod

#check @TopComb.contRealClass_trivialRep
/--
info: 'TopComb.contRealClass_trivialRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRealClass_trivialRep

#check @TopComb.contRealDimension
/--
info: 'TopComb.contRealDimension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRealDimension

#check @TopComb.contRealDimension_contGradingToReal
/--
info: 'TopComb.contRealDimension_contGradingToReal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRealDimension_contGradingToReal

#check @TopComb.contRealDimension_contRealClass
/--
info: 'TopComb.contRealDimension_contRealClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRealDimension_contRealClass

#check @TopComb.contRealInt
/--
info: 'TopComb.contRealInt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRealInt

#check @TopComb.contRealRep
/--
info: 'TopComb.contRealRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRealRep

#check @TopComb.contRealification
/--
info: 'TopComb.contRealification' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRealification

#check @TopComb.contRealification_classOf
/--
info: 'TopComb.contRealification_classOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRealification_classOf

#check @TopComb.contRealifyFunctor
/--
info: 'TopComb.contRealifyFunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRealifyFunctor

#check @TopComb.contRepRingToRepRing_contRealClass
/--
info: 'TopComb.contRepRingToRepRing_contRealClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.contRepRingToRepRing_contRealClass

#check @TopComb.continuousSMul_gradedRep
/--
info: 'TopComb.continuousSMul_gradedRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousSMul_gradedRep

#check @TopComb.exists_continuousRep_without_fixed
/--
info: 'TopComb.exists_continuousRep_without_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_continuousRep_without_fixed

#check @TopComb.exists_integerGrading_stableCohomotopyOver_iff
/--
info: 'TopComb.exists_integerGrading_stableCohomotopyOver_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_integerGrading_stableCohomotopyOver_iff

#check @TopComb.exists_iso_of_contRealClass_eq
/--
info: 'TopComb.exists_iso_of_contRealClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_iso_of_contRealClass_eq

#check @TopComb.exists_realIso_of_contDegree
/--
info: 'TopComb.exists_realIso_of_contDegree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_realIso_of_contDegree

#check @TopComb.exists_stableCohomotopyOver_not_iso
/--
info: 'TopComb.exists_stableCohomotopyOver_not_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_stableCohomotopyOver_not_iso

#check @TopComb.free_addSubgroup_degrees
/--
info: 'TopComb.free_addSubgroup_degrees' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.free_addSubgroup_degrees

#check @TopComb.free_repGroup
/--
info: 'TopComb.free_repGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.free_repGroup

#check @TopComb.gradingToInt_toRepRing
/--
info: 'TopComb.gradingToInt_toRepRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradingToInt_toRepRing

#check @TopComb.gradingToReal_toRepRing
/--
info: 'TopComb.gradingToReal_toRepRing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradingToReal_toRepRing

#check @TopComb.isContinuous_realifyRep
/--
info: 'TopComb.isContinuous_realifyRep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isContinuous_realifyRep

#check @TopComb.ker_contGradingToReal_le
/--
info: 'TopComb.ker_contGradingToReal_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ker_contGradingToReal_le

#check @TopComb.ker_intGrading_of_subsingleton
/--
info: 'TopComb.ker_intGrading_of_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ker_intGrading_of_subsingleton

#check @TopComb.nontrivial_stableCohomotopyOver
/--
info: 'TopComb.nontrivial_stableCohomotopyOver' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nontrivial_stableCohomotopyOver

#check @TopComb.realifyRep_ρ_apply
/--
info: 'TopComb.realifyRep_ρ_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.realifyRep_ρ_apply

#check @TopComb.stableCohomotopyOver_eq_zero
/--
info: 'TopComb.stableCohomotopyOver_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stableCohomotopyOver_eq_zero
