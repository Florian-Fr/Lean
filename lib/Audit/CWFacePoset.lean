import TopComb.AcyclicCat.NerveJoin
import TopComb.CW.FacePosetExamples
import TopComb.Trisp.CWComplex

/-! Regular CW complexes, their face posets, realizations of simplicial sets as CW complexes, and
nerves of stacks: public statements and their transitive axioms. -/

#check TopComb.CW.IsRegularCW
/--
info: 'TopComb.CW.IsRegularCW' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.IsRegularCW

#check TopComb.CW.closedCell_injective
/--
info: 'TopComb.CW.closedCell_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.closedCell_injective

#check TopComb.CW.openCell_subset_closedCell_of_mem
/--
info: 'TopComb.CW.openCell_subset_closedCell_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.openCell_subset_closedCell_of_mem

#check TopComb.CW.closedCell_subset_closedCell_of_mem
/--
info: 'TopComb.CW.closedCell_subset_closedCell_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.closedCell_subset_closedCell_of_mem

#check TopComb.CW.FacePoset
/--
info: 'TopComb.CW.FacePoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.FacePoset

#check TopComb.CW.FacePoset.cellEquiv
/--
info: 'TopComb.CW.FacePoset.cellEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.FacePoset.cellEquiv

#check TopComb.CW.FacePoset.finite_iff
/--
info: 'TopComb.CW.FacePoset.finite_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.FacePoset.finite_iff

#check TopComb.CW.FacePoset.map
/--
info: 'TopComb.CW.FacePoset.map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.FacePoset.map

#check TopComb.CW.FacePoset.map_id
/--
info: 'TopComb.CW.FacePoset.map_id' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.FacePoset.map_id

#check TopComb.CW.FacePoset.map_comp
/--
info: 'TopComb.CW.FacePoset.map_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.FacePoset.map_comp

#check TopComb.CW.FacePoset.mem_iff_carrier_le
/--
info: 'TopComb.CW.FacePoset.mem_iff_carrier_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.FacePoset.mem_iff_carrier_le

#check TopComb.CW.FacePoset.realizationHomeomorph
/--
info: 'TopComb.CW.FacePoset.realizationHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.FacePoset.realizationHomeomorph

#check TopComb.CW.FacePoset.realizationHomeomorph_mem_iff
/--
info: 'TopComb.CW.FacePoset.realizationHomeomorph_mem_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.FacePoset.realizationHomeomorph_mem_iff

#check TopComb.CW.FacePoset.realizationHomeomorph_vertex
/--
info: 'TopComb.CW.FacePoset.realizationHomeomorph_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.FacePoset.realizationHomeomorph_vertex

#check TopComb.instT2SpaceRealization
/--
info: 'TopComb.instT2SpaceRealization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.instT2SpaceRealization

#check TopComb.instCWComplexRealization
/--
info: 'TopComb.instCWComplexRealization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.instCWComplexRealization

#check TopComb.closedCell_realization
/--
info: 'TopComb.closedCell_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closedCell_realization

#check TopComb.openCell_realization
/--
info: 'TopComb.openCell_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.openCell_realization

#check TopComb.finite_realization_iff
/--
info: 'TopComb.finite_realization_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_realization_iff

#check TopComb.instIsRegularCWRealization
/--
info: 'TopComb.instIsRegularCWRealization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.instIsRegularCWRealization

#check TopComb.simplicesOrderIsoFacePoset
/--
info: 'TopComb.simplicesOrderIsoFacePoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicesOrderIsoFacePoset

#check TopComb.simplicesOrderIsoFacePoset_apply
/--
info: 'TopComb.simplicesOrderIsoFacePoset_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplicesOrderIsoFacePoset_apply

#check TopComb.image_closedCells_realization
/--
info: 'TopComb.image_closedCells_realization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.image_closedCells_realization

#check TopComb.CW.isRegularCW_simplicialRealization
/--
info: 'TopComb.CW.isRegularCW_simplicialRealization' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.isRegularCW_simplicialRealization

#check TopComb.CW.realizationFaceOrderIso
/--
info: 'TopComb.CW.realizationFaceOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.realizationFaceOrderIso

#check TopComb.CW.orderComplexProperSubsetsHomeomorphSphere
/--
info: 'TopComb.CW.orderComplexProperSubsetsHomeomorphSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.orderComplexProperSubsetsHomeomorphSphere

#check TopComb.CW.isRegularCW_hemispheres
/--
info: 'TopComb.CW.isRegularCW_hemispheres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.isRegularCW_hemispheres

#check TopComb.CW.twoPointLevelsOrderIso
/--
info: 'TopComb.CW.twoPointLevelsOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.twoPointLevelsOrderIso

#check TopComb.CW.orderComplexTwoPointLevelsHomeomorphSphere
/--
info: 'TopComb.CW.orderComplexTwoPointLevelsHomeomorphSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CW.orderComplexTwoPointLevelsHomeomorphSphere

#check TopComb.AcyclicCat.nerveJoinIso
/--
info: 'TopComb.AcyclicCat.nerveJoinIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveJoinIso

#check TopComb.AcyclicCat.nerveMap_inclLeft_nerveJoinIso
/--
info: 'TopComb.AcyclicCat.nerveMap_inclLeft_nerveJoinIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveMap_inclLeft_nerveJoinIso

#check TopComb.AcyclicCat.nerveMap_inclRight_nerveJoinIso
/--
info: 'TopComb.AcyclicCat.nerveMap_inclRight_nerveJoinIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveMap_inclRight_nerveJoinIso

#check TopComb.AcyclicCat.nerveLinkCatIso
/--
info: 'TopComb.AcyclicCat.nerveLinkCatIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveLinkCatIso

#check TopComb.AcyclicCat.nerveStarCatIso
/--
info: 'TopComb.AcyclicCat.nerveStarCatIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nerveStarCatIso
