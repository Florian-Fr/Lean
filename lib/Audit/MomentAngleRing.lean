module

import TopComb.MomentAngleRing.Overview

/-! The cohomology ring of moment-angle complexes, and flag complexes.
Each `#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TopComb.MomentAngleRing.cohomologyPart
/--
info: 'TopComb.MomentAngleRing.cohomologyPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.cohomologyPart

#check @TopComb.MomentAngleRing.isInternal_cohomologyPart
/--
info: 'TopComb.MomentAngleRing.isInternal_cohomologyPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.isInternal_cohomologyPart

#check @TopComb.MomentAngleRing.momentAnglePartEquiv
/--
info: 'TopComb.MomentAngleRing.momentAnglePartEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.momentAnglePartEquiv

#check @TopComb.MomentAngleRing.realMomentAnglePartEquiv
/--
info: 'TopComb.MomentAngleRing.realMomentAnglePartEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.realMomentAnglePartEquiv

#check @TopComb.MomentAngleRing.momentAnglePartEquiv_restrictPart
/--
info: 'TopComb.MomentAngleRing.momentAnglePartEquiv_restrictPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.momentAnglePartEquiv_restrictPart

#check @TopComb.MomentAngleRing.realMomentAnglePartEquiv_restrictPart
/--
info: 'TopComb.MomentAngleRing.realMomentAnglePartEquiv_restrictPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.realMomentAnglePartEquiv_restrictPart

#check @TopComb.MomentAngleRing.nonempty_momentAngleComplex_splitting
/--
info: 'TopComb.MomentAngleRing.nonempty_momentAngleComplex_splitting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.nonempty_momentAngleComplex_splitting

#check @TopComb.MomentAngleRing.nonempty_realMomentAngleComplex_splitting
/--
info: 'TopComb.MomentAngleRing.nonempty_realMomentAngleComplex_splitting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.nonempty_realMomentAngleComplex_splitting

#check @TopComb.MomentAngleRing.AugmentedCohomology
/--
info: 'TopComb.MomentAngleRing.AugmentedCohomology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.AugmentedCohomology

#check @TopComb.MomentAngleRing.mul_mem_cohomologyPart
/--
info: 'TopComb.MomentAngleRing.mul_mem_cohomologyPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.mul_mem_cohomologyPart

#check @TopComb.MomentAngleRing.mul_eq_zero_of_not_disjoint
/--
info: 'TopComb.MomentAngleRing.mul_eq_zero_of_not_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.mul_eq_zero_of_not_disjoint

#check @TopComb.MomentAngleRing.reducedProduct
/--
info: 'TopComb.MomentAngleRing.reducedProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.reducedProduct

#check @TopComb.MomentAngleRing.cohomologyOf_mul_cohomologyOf_eq
/--
info: 'TopComb.MomentAngleRing.cohomologyOf_mul_cohomologyOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.cohomologyOf_mul_cohomologyOf_eq

#check @TopComb.MomentAngleRing.augmentedMap_reducedProduct
/--
info: 'TopComb.MomentAngleRing.augmentedMap_reducedProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.augmentedMap_reducedProduct

#check @TopComb.MomentAngleRing.reducedProduct_eq_partialJoin
/--
info: 'TopComb.MomentAngleRing.reducedProduct_eq_partialJoin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.reducedProduct_eq_partialJoin

#check @TopComb.MomentAngleRing.joinTensorEquiv
/--
info: 'TopComb.MomentAngleRing.joinTensorEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.joinTensorEquiv

#check @TopComb.MomentAngleRing.ringPull_joinTensorEquiv
/--
info: 'TopComb.MomentAngleRing.ringPull_joinTensorEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.ringPull_joinTensorEquiv

#check @TopComb.MomentAngleRing.cohomologyPart_mul_eq_bot_iff
/--
info: 'TopComb.MomentAngleRing.cohomologyPart_mul_eq_bot_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.cohomologyPart_mul_eq_bot_iff

#check @TopComb.MomentAngleRing.forall_mul_eq_zero_iff
/--
info: 'TopComb.MomentAngleRing.forall_mul_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.forall_mul_eq_zero_iff

#check @TopComb.MomentAngleRing.exists_mul_ne_zero_polygon
/--
info: 'TopComb.MomentAngleRing.exists_mul_ne_zero_polygon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.exists_mul_ne_zero_polygon

#check @TopComb.MomentAngleRing.mul_eq_zero_skeleton_top
/--
info: 'TopComb.MomentAngleRing.mul_eq_zero_skeleton_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.mul_eq_zero_skeleton_top

#check @TopComb.MomentAngleRing.mul_eq_zero_of_concentrated
/--
info: 'TopComb.MomentAngleRing.mul_eq_zero_of_concentrated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.mul_eq_zero_of_concentrated

#check @TopComb.MomentAngleRing.isAspherical_realMomentAngleComplex
/--
info: 'TopComb.MomentAngleRing.isAspherical_realMomentAngleComplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.isAspherical_realMomentAngleComplex

#check @TopComb.MomentAngleRing.eq_one_of_isOfFinOrder_realMomentAngleComplex
/--
info: 'TopComb.MomentAngleRing.eq_one_of_isOfFinOrder_realMomentAngleComplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.eq_one_of_isOfFinOrder_realMomentAngleComplex

#check @TopComb.MomentAngleRing.isEilenbergMacLaneSpaceOne_commutator
/--
info: 'TopComb.MomentAngleRing.isEilenbergMacLaneSpaceOne_commutator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.isEilenbergMacLaneSpaceOne_commutator

#check @TopComb.MomentAngleRing.nonempty_fundamentalGroup_equiv_commutator
/--
info: 'TopComb.MomentAngleRing.nonempty_fundamentalGroup_equiv_commutator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.nonempty_fundamentalGroup_equiv_commutator

#check @TopComb.MomentAngleRing.isQuotientCoveringMap_davis
/--
info: 'TopComb.MomentAngleRing.isQuotientCoveringMap_davis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.isQuotientCoveringMap_davis

#check @TopComb.MomentAngleRing.davisCellOrderIso
/--
info: 'TopComb.MomentAngleRing.davisCellOrderIso' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.davisCellOrderIso

#check @TopComb.MomentAngleRing.finiteIndex_and_torsionFree_commutator
/--
info: 'TopComb.MomentAngleRing.finiteIndex_and_torsionFree_commutator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.finiteIndex_and_torsionFree_commutator

#check @TopComb.MomentAngleRing.degreePart_momentAngleComplex_eq_bot
/--
info: 'TopComb.MomentAngleRing.degreePart_momentAngleComplex_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.degreePart_momentAngleComplex_eq_bot

#check @TopComb.MomentAngleRing.coxeterSign
/--
info: 'TopComb.MomentAngleRing.coxeterSign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.coxeterSign

#check @TopComb.MomentAngleRing.eq_one_of_coxeterSign_eq_one
/--
info: 'TopComb.MomentAngleRing.eq_one_of_coxeterSign_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.eq_one_of_coxeterSign_eq_one

#check @TopComb.MomentAngleRing.ker_coxeterSign_eq_commutator
/--
info: 'TopComb.MomentAngleRing.ker_coxeterSign_eq_commutator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.ker_coxeterSign_eq_commutator

#check @TopComb.MomentAngleRing.exists_augmentedMap_ne_zero_polygon
/--
info: 'TopComb.MomentAngleRing.exists_augmentedMap_ne_zero_polygon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.exists_augmentedMap_ne_zero_polygon

#check @TopComb.MomentAngleRing.map_cohomologyPart_inclusion
/--
info: 'TopComb.MomentAngleRing.map_cohomologyPart_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.map_cohomologyPart_inclusion

#check @TopComb.MomentAngleRing.mul_mem_map_cohomologyPart
/--
info: 'TopComb.MomentAngleRing.mul_mem_map_cohomologyPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.mul_mem_map_cohomologyPart

#check @TopComb.MomentAngleRing.cohomologyPart_mul_cohomologyPart
/--
info: 'TopComb.MomentAngleRing.cohomologyPart_mul_cohomologyPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.cohomologyPart_mul_cohomologyPart

#check @TopComb.MomentAngleRing.injective_crossMap
/--
info: 'TopComb.MomentAngleRing.injective_crossMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.injective_crossMap

#check @TopComb.MomentAngleRing.mul_ne_zero_of_mem_cohomologyPart
/--
info: 'TopComb.MomentAngleRing.mul_ne_zero_of_mem_cohomologyPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.mul_ne_zero_of_mem_cohomologyPart

#check @TopComb.MomentAngleRing.commutingComplex
/--
info: 'TopComb.MomentAngleRing.commutingComplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.commutingComplex

#check @TopComb.MomentAngleRing.mem_davisCells_iff
/--
info: 'TopComb.MomentAngleRing.mem_davisCells_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.mem_davisCells_iff

#check @TopComb.MomentAngleRing.isEilenbergMacLaneSpaceOne_realMomentAngleComplex
/--
info: 'TopComb.MomentAngleRing.isEilenbergMacLaneSpaceOne_realMomentAngleComplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.isEilenbergMacLaneSpaceOne_realMomentAngleComplex

#check @TopComb.MomentAngleRing.signCubes
/--
info: 'TopComb.MomentAngleRing.signCubes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.signCubes

#check @TopComb.MomentAngleRing.signCubesHomeomorph
/--
info: 'TopComb.MomentAngleRing.signCubesHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.signCubesHomeomorph

#check @TopComb.MomentAngleRing.subsingleton_homotopyGroup_realMomentAngleComplex
/--
info: 'TopComb.MomentAngleRing.subsingleton_homotopyGroup_realMomentAngleComplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.subsingleton_homotopyGroup_realMomentAngleComplex

#check @TopComb.MomentAngleRing.pathConnectedSpace_realMomentAngleComplex
/--
info: 'TopComb.MomentAngleRing.pathConnectedSpace_realMomentAngleComplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.pathConnectedSpace_realMomentAngleComplex

#check @TopComb.MomentAngleRing.partialJoin
/--
info: 'TopComb.MomentAngleRing.partialJoin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.partialJoin

#check @TopComb.MomentAngleRing.mem_fullSubcomplexOn_partialJoin_iff
/--
info: 'TopComb.MomentAngleRing.mem_fullSubcomplexOn_partialJoin_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.mem_fullSubcomplexOn_partialJoin_iff

#check @TopComb.MomentAngleRing.mul_mem_map_partialJoin
/--
info: 'TopComb.MomentAngleRing.mul_mem_map_partialJoin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.mul_mem_map_partialJoin

#check @TopComb.MomentAngleRing.mul_eq_zero_of_augmentedMap_eq_zero
/--
info: 'TopComb.MomentAngleRing.mul_eq_zero_of_augmentedMap_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.mul_eq_zero_of_augmentedMap_eq_zero

#check @TopComb.MomentAngleRing.cohomologyPart_mul_eq_map
/--
info: 'TopComb.MomentAngleRing.cohomologyPart_mul_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.cohomologyPart_mul_eq_map

#check @TopComb.MomentAngleRing.ResetClosed
/--
info: 'TopComb.MomentAngleRing.ResetClosed' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.ResetClosed

#check @TopComb.MomentAngleRing.coordinateSection
/--
info: 'TopComb.MomentAngleRing.coordinateSection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.coordinateSection

#check @TopComb.MomentAngleRing.cohomologyPartEquiv
/--
info: 'TopComb.MomentAngleRing.cohomologyPartEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.cohomologyPartEquiv

#check @TopComb.MomentAngleRing.pull_mul_pull_eq
/--
info: 'TopComb.MomentAngleRing.pull_mul_pull_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.pull_mul_pull_eq

#check @TopComb.MomentAngleRing.negPart
/--
info: 'TopComb.MomentAngleRing.negPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.negPart

#check @TopComb.MomentAngleRing.signProduct
/--
info: 'TopComb.MomentAngleRing.signProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.signProduct

#check @TopComb.MomentAngleRing.contractibleSpace_negPart
/--
info: 'TopComb.MomentAngleRing.contractibleSpace_negPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.contractibleSpace_negPart

#check @TopComb.MomentAngleRing.linkPartHomotopyEquiv
/--
info: 'TopComb.MomentAngleRing.linkPartHomotopyEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.linkPartHomotopyEquiv

#check @TopComb.MomentAngleRing.degPull
/--
info: 'TopComb.MomentAngleRing.degPull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.degPull

#check @TopComb.MomentAngleRing.connectingMap
/--
info: 'TopComb.MomentAngleRing.connectingMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.connectingMap

#check @TopComb.MomentAngleRing.connectingMap_eq_zero_iff
/--
info: 'TopComb.MomentAngleRing.connectingMap_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.connectingMap_eq_zero_iff

#check @TopComb.MomentAngleRing.exists_connectingMap_eq_iff
/--
info: 'TopComb.MomentAngleRing.exists_connectingMap_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.exists_connectingMap_eq_iff

#check @TopComb.MomentAngleRing.connectingMap_degPull
/--
info: 'TopComb.MomentAngleRing.connectingMap_degPull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.connectingMap_degPull

#check @TopComb.MomentAngleRing.eq_zero_of_degPull_eq_zero
/--
info: 'TopComb.MomentAngleRing.eq_zero_of_degPull_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.eq_zero_of_degPull_eq_zero

#check @TopComb.MomentAngleRing.exists_mem_setPart_eq
/--
info: 'TopComb.MomentAngleRing.exists_mem_setPart_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.exists_mem_setPart_eq

#check @TopComb.MomentAngleRing.cohomologyPart_mul_polygon_ne_bot
/--
info: 'TopComb.MomentAngleRing.cohomologyPart_mul_polygon_ne_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.cohomologyPart_mul_polygon_ne_bot

#check @TopComb.MomentAngleRing.isFlag_polygon
/--
info: 'TopComb.MomentAngleRing.isFlag_polygon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.isFlag_polygon

#check @TopComb.MomentAngleRing.mul_eq_zero_triangle
/--
info: 'TopComb.MomentAngleRing.mul_eq_zero_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.mul_eq_zero_triangle

#check @TopComb.MomentAngleRing.degreePart
/--
info: 'TopComb.MomentAngleRing.degreePart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.degreePart

#check @TopComb.MomentAngleRing.ReducedCohomologyGroup
/--
info: 'TopComb.MomentAngleRing.ReducedCohomologyGroup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.ReducedCohomologyGroup

#check @TopComb.MomentAngleRing.signProductPartEquiv
/--
info: 'TopComb.MomentAngleRing.signProductPartEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.signProductPartEquiv

#check @TopComb.MomentAngleRing.signProductPartZeroEquiv
/--
info: 'TopComb.MomentAngleRing.signProductPartZeroEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.signProductPartZeroEquiv

#check @TopComb.MomentAngleRing.signTopEquiv
/--
info: 'TopComb.MomentAngleRing.signTopEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.signTopEquiv

#check @TopComb.MomentAngleRing.augmentedMap_signTopEquiv
/--
info: 'TopComb.MomentAngleRing.augmentedMap_signTopEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.augmentedMap_signTopEquiv

#check @TopComb.MomentAngleRing.reducedPull_ne_zero_of_separating
/--
info: 'TopComb.MomentAngleRing.reducedPull_ne_zero_of_separating' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.reducedPull_ne_zero_of_separating

#check @TopComb.MomentAngleRing.cohomologyPart_mul_ne_bot_of_separating
/--
info: 'TopComb.MomentAngleRing.cohomologyPart_mul_ne_bot_of_separating' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.cohomologyPart_mul_ne_bot_of_separating

#check @TopComb.MomentAngleRing.setPart
/--
info: 'TopComb.MomentAngleRing.setPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.setPart

#check @TopComb.MomentAngleRing.isInternal_setPart
/--
info: 'TopComb.MomentAngleRing.isInternal_setPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.isInternal_setPart

#check @TopComb.MomentAngleRing.surjective_and_ker_signCover
/--
info: 'TopComb.MomentAngleRing.surjective_and_ker_signCover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.surjective_and_ker_signCover

#check @TopComb.MomentAngleRing.signCube
/--
info: 'TopComb.MomentAngleRing.signCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.signCube

#check @TopComb.MomentAngleRing.hasFlagLinks_signCubes
/--
info: 'TopComb.MomentAngleRing.hasFlagLinks_signCubes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.hasFlagLinks_signCubes

#check @TopComb.MomentAngleRing.subsingleton_augmentedCohomology_of_isConnBelow
/--
info: 'TopComb.MomentAngleRing.subsingleton_augmentedCohomology_of_isConnBelow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.subsingleton_augmentedCohomology_of_isConnBelow

#check @TopComb.MomentAngleRing.subsingleton_augmentedCohomology_of_card_le
/--
info: 'TopComb.MomentAngleRing.subsingleton_augmentedCohomology_of_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.subsingleton_augmentedCohomology_of_card_le

#check @TopComb.MomentAngleRing.isSpherical_iff_isCommuting
/--
info: 'TopComb.MomentAngleRing.isSpherical_iff_isCommuting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.isSpherical_iff_isCommuting

#check @TopComb.MomentAngleRing.bijective_mulPart
/--
info: 'TopComb.MomentAngleRing.bijective_mulPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.bijective_mulPart

#check @TopComb.MomentAngleRing.realTopEquiv
/--
info: 'TopComb.MomentAngleRing.realTopEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.realTopEquiv

#check @TopComb.MomentAngleRing.complexTopEquiv
/--
info: 'TopComb.MomentAngleRing.complexTopEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.complexTopEquiv

#check @TopComb.MomentAngleRing.augmentedMap_complexTopEquiv
/--
info: 'TopComb.MomentAngleRing.augmentedMap_complexTopEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.augmentedMap_complexTopEquiv

#check @TopComb.MomentAngleRing.mul_eq_zero_of_isOpen_cover
/--
info: 'TopComb.MomentAngleRing.mul_eq_zero_of_isOpen_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.mul_eq_zero_of_isOpen_cover

#check @TopComb.MomentAngleRing.nerve_eq_commutingComplex
/--
info: 'TopComb.MomentAngleRing.nerve_eq_commutingComplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MomentAngleRing.nerve_eq_commutingComplex
