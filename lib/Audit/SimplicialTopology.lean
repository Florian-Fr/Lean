module

import TopComb.SimplicialTopology.Overview

/-! Basic topology of simplicial complexes: spaces, partially ordered sets, homology and
connectivity. Each `#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TopComb.SimplicialTopology.subspaceSetoid
/--
info: 'TopComb.SimplicialTopology.subspaceSetoid' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.subspaceSetoid

#check @TopComb.SimplicialTopology.SubspaceQuotient
/--
info: 'TopComb.SimplicialTopology.SubspaceQuotient' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.SubspaceQuotient

#check @TopComb.SimplicialTopology.SubspaceQuotient.mk
/--
info: 'TopComb.SimplicialTopology.SubspaceQuotient.mk' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.SubspaceQuotient.mk

#check @TopComb.SimplicialTopology.SubspaceQuotient.isQuotientMap_mk
/--
info: 'TopComb.SimplicialTopology.SubspaceQuotient.isQuotientMap_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.SubspaceQuotient.isQuotientMap_mk

#check @TopComb.SimplicialTopology.SubspaceQuotient.mk_eq_mk_iff
/--
info: 'TopComb.SimplicialTopology.SubspaceQuotient.mk_eq_mk_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.SubspaceQuotient.mk_eq_mk_iff

#check @TopComb.SimplicialTopology.ballBoundary
/--
info: 'TopComb.SimplicialTopology.ballBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.ballBoundary

#check @TopComb.SimplicialTopology.ballQuotientMap
/--
info: 'TopComb.SimplicialTopology.ballQuotientMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.ballQuotientMap

#check @TopComb.SimplicialTopology.isHomeomorph_ballQuotientMap
/--
info: 'TopComb.SimplicialTopology.isHomeomorph_ballQuotientMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.isHomeomorph_ballQuotientMap

#check @TopComb.SimplicialTopology.ballQuotientHomeomorph
/--
info: 'TopComb.SimplicialTopology.ballQuotientHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.ballQuotientHomeomorph

#check @TopComb.SimplicialTopology.ballQuotientHomeomorph_mk
/--
info: 'TopComb.SimplicialTopology.ballQuotientHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.ballQuotientHomeomorph_mk

#check @TopComb.SimplicialTopology.realizationHomeomorphOfEquiv
/--
info: 'TopComb.SimplicialTopology.realizationHomeomorphOfEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.realizationHomeomorphOfEquiv

#check @TopComb.SimplicialTopology.realizationHomeomorphOfEquiv_apply
/--
info: 'TopComb.SimplicialTopology.realizationHomeomorphOfEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.realizationHomeomorphOfEquiv_apply

#check @TopComb.SimplicialTopology.mem_join_relabel
/--
info: 'TopComb.SimplicialTopology.mem_join_relabel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.mem_join_relabel

#check @TopComb.SimplicialTopology.joinRelabelHomeomorph
/--
info: 'TopComb.SimplicialTopology.joinRelabelHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joinRelabelHomeomorph

#check @TopComb.SimplicialTopology.joinCoordinates
/--
info: 'TopComb.SimplicialTopology.joinCoordinates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joinCoordinates

#check @TopComb.SimplicialTopology.joinCoordinates_inl
/--
info: 'TopComb.SimplicialTopology.joinCoordinates_inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joinCoordinates_inl

#check @TopComb.SimplicialTopology.joinCoordinates_inr
/--
info: 'TopComb.SimplicialTopology.joinCoordinates_inr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joinCoordinates_inr

#check @TopComb.SimplicialTopology.joinPoint
/--
info: 'TopComb.SimplicialTopology.joinPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joinPoint

#check @TopComb.SimplicialTopology.joinPoint_inl
/--
info: 'TopComb.SimplicialTopology.joinPoint_inl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joinPoint_inl

#check @TopComb.SimplicialTopology.joinPoint_inr
/--
info: 'TopComb.SimplicialTopology.joinPoint_inr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joinPoint_inr

#check @TopComb.SimplicialTopology.joinPoint_eq_iff
/--
info: 'TopComb.SimplicialTopology.joinPoint_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joinPoint_eq_iff

#check @TopComb.SimplicialTopology.continuous_joinPoint
/--
info: 'TopComb.SimplicialTopology.continuous_joinPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.continuous_joinPoint

#check @TopComb.SimplicialTopology.mem_join_sumComm
/--
info: 'TopComb.SimplicialTopology.mem_join_sumComm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.mem_join_sumComm

#check @TopComb.SimplicialTopology.joinSwapHomeomorph
/--
info: 'TopComb.SimplicialTopology.joinSwapHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joinSwapHomeomorph

#check @TopComb.SimplicialTopology.continuous_joinPoint_right
/--
info: 'TopComb.SimplicialTopology.continuous_joinPoint_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.continuous_joinPoint_right

#check @TopComb.SimplicialTopology.joinPoint_surjective
/--
info: 'TopComb.SimplicialTopology.joinPoint_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joinPoint_surjective

#check @TopComb.SimplicialTopology.isQuotientMap_joinPoint
/--
info: 'TopComb.SimplicialTopology.isQuotientMap_joinPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.isQuotientMap_joinPoint

#check @TopComb.SimplicialTopology.joinMap
/--
info: 'TopComb.SimplicialTopology.joinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joinMap

#check @TopComb.SimplicialTopology.isHomeomorph_joinMap
/--
info: 'TopComb.SimplicialTopology.isHomeomorph_joinMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.isHomeomorph_joinMap

#check @TopComb.SimplicialTopology.joinRealizationHomeomorph
/--
info: 'TopComb.SimplicialTopology.joinRealizationHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joinRealizationHomeomorph

#check @TopComb.SimplicialTopology.joinRealizationHomeomorph_mk
/--
info: 'TopComb.SimplicialTopology.joinRealizationHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joinRealizationHomeomorph_mk

#check @TopComb.SimplicialTopology.joinRealizationHomeomorphRight
/--
info: 'TopComb.SimplicialTopology.joinRealizationHomeomorphRight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joinRealizationHomeomorphRight

#check @TopComb.SimplicialTopology.joinRealizationHomeomorphRight_mk
/--
info: 'TopComb.SimplicialTopology.joinRealizationHomeomorphRight_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joinRealizationHomeomorphRight_mk

#check @TopComb.SimplicialTopology.locallyCompactSpace_realization_of_finite_faces
/--
info: 'TopComb.SimplicialTopology.locallyCompactSpace_realization_of_finite_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.locallyCompactSpace_realization_of_finite_faces

#check @TopComb.SimplicialTopology.TopologicalCone
/--
info: 'TopComb.SimplicialTopology.TopologicalCone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.TopologicalCone

#check @TopComb.SimplicialTopology.coneToJoin
/--
info: 'TopComb.SimplicialTopology.coneToJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.coneToJoin

#check @TopComb.SimplicialTopology.isHomeomorph_coneToJoin
/--
info: 'TopComb.SimplicialTopology.isHomeomorph_coneToJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.isHomeomorph_coneToJoin

#check @TopComb.SimplicialTopology.coneHomeomorph
/--
info: 'TopComb.SimplicialTopology.coneHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.coneHomeomorph

#check @TopComb.SimplicialTopology.suspensionHeight
/--
info: 'TopComb.SimplicialTopology.suspensionHeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.suspensionHeight

#check @TopComb.SimplicialTopology.coe_suspensionHeight_zero
/--
info: 'TopComb.SimplicialTopology.coe_suspensionHeight_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.coe_suspensionHeight_zero

#check @TopComb.SimplicialTopology.coe_suspensionHeight_one
/--
info: 'TopComb.SimplicialTopology.coe_suspensionHeight_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.coe_suspensionHeight_one

#check @TopComb.SimplicialTopology.continuous_suspensionHeight
/--
info: 'TopComb.SimplicialTopology.continuous_suspensionHeight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.continuous_suspensionHeight

#check @TopComb.SimplicialTopology.suspensionHeight_surjective
/--
info: 'TopComb.SimplicialTopology.suspensionHeight_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.suspensionHeight_surjective

#check @TopComb.SimplicialTopology.suspension_mk_eq_iff
/--
info: 'TopComb.SimplicialTopology.suspension_mk_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.suspension_mk_eq_iff

#check @TopComb.SimplicialTopology.joinToSuspension
/--
info: 'TopComb.SimplicialTopology.joinToSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joinToSuspension

#check @TopComb.SimplicialTopology.isHomeomorph_joinToSuspension
/--
info: 'TopComb.SimplicialTopology.isHomeomorph_joinToSuspension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.isHomeomorph_joinToSuspension

#check @TopComb.SimplicialTopology.suspensionHomeomorph
/--
info: 'TopComb.SimplicialTopology.suspensionHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.suspensionHomeomorph

#check @TopComb.SimplicialTopology.coneRealizationHomeomorph
/--
info: 'TopComb.SimplicialTopology.coneRealizationHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.coneRealizationHomeomorph

#check @TopComb.SimplicialTopology.suspensionRealizationHomeomorph
/--
info: 'TopComb.SimplicialTopology.suspensionRealizationHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.suspensionRealizationHomeomorph

#check @TopComb.SimplicialTopology.nonempty_joinHomeomorph_range
/--
info: 'TopComb.SimplicialTopology.nonempty_joinHomeomorph_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.nonempty_joinHomeomorph_range

#check @TopComb.SimplicialTopology.nonempty_ballJoinSphere
/--
info: 'TopComb.SimplicialTopology.nonempty_ballJoinSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.nonempty_ballJoinSphere

#check @TopComb.SimplicialTopology.nonempty_ballJoinBall
/--
info: 'TopComb.SimplicialTopology.nonempty_ballJoinBall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.nonempty_ballJoinBall

#check @TopComb.SimplicialTopology.Ball
/--
info: 'TopComb.SimplicialTopology.Ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.Ball

#check @TopComb.SimplicialTopology.nonempty_ballJoinSphereHomeomorph
/--
info: 'TopComb.SimplicialTopology.nonempty_ballJoinSphereHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.nonempty_ballJoinSphereHomeomorph

#check @TopComb.SimplicialTopology.nonempty_ballJoinBallHomeomorph
/--
info: 'TopComb.SimplicialTopology.nonempty_ballJoinBallHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.nonempty_ballJoinBallHomeomorph

#check @TopComb.SimplicialTopology.not_injective_realization_skeleton
/--
info: 'TopComb.SimplicialTopology.not_injective_realization_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.not_injective_realization_skeleton

#check @TopComb.SimplicialTopology.IsPureOfRank
/--
info: 'TopComb.SimplicialTopology.IsPureOfRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.IsPureOfRank

#check @TopComb.SimplicialTopology.IsPureOfRank.finite
/--
info: 'TopComb.SimplicialTopology.IsPureOfRank.finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.IsPureOfRank.finite

#check @TopComb.SimplicialTopology.IsPureOfRank.length_le
/--
info: 'TopComb.SimplicialTopology.IsPureOfRank.length_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.IsPureOfRank.length_le

#check @TopComb.SimplicialTopology.IsPureOfRank.height_le
/--
info: 'TopComb.SimplicialTopology.IsPureOfRank.height_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.IsPureOfRank.height_le

#check @TopComb.SimplicialTopology.IsPureOfRank.bijOn_height
/--
info: 'TopComb.SimplicialTopology.IsPureOfRank.bijOn_height' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.IsPureOfRank.bijOn_height

#check @TopComb.SimplicialTopology.IsPureOfRank.nonempty
/--
info: 'TopComb.SimplicialTopology.IsPureOfRank.nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.IsPureOfRank.nonempty

#check @TopComb.SimplicialTopology.IsPureOfRank.krullDim_eq
/--
info: 'TopComb.SimplicialTopology.IsPureOfRank.krullDim_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.IsPureOfRank.krullDim_eq

#check @TopComb.SimplicialTopology.card_pos_of_mem
/--
info: 'TopComb.SimplicialTopology.card_pos_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.card_pos_of_mem

#check @TopComb.SimplicialTopology.height_face
/--
info: 'TopComb.SimplicialTopology.height_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.height_face

#check @TopComb.SimplicialTopology.krullDim_face_le_iff
/--
info: 'TopComb.SimplicialTopology.krullDim_face_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.krullDim_face_le_iff

#check @TopComb.SimplicialTopology.exists_card_eq_of_isMaxChain
/--
info: 'TopComb.SimplicialTopology.exists_card_eq_of_isMaxChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.exists_card_eq_of_isMaxChain

#check @TopComb.SimplicialTopology.isPureOfRank_face_iff
/--
info: 'TopComb.SimplicialTopology.isPureOfRank_face_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.isPureOfRank_face_iff

#check @TopComb.SimplicialTopology.FaceLattice
/--
info: 'TopComb.SimplicialTopology.FaceLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.FaceLattice

#check @TopComb.SimplicialTopology.coe_face_le_iff
/--
info: 'TopComb.SimplicialTopology.coe_face_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.coe_face_le_iff

#check @TopComb.SimplicialTopology.top_le_coe_face_iff
/--
info: 'TopComb.SimplicialTopology.top_le_coe_face_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.top_le_coe_face_iff

#check @TopComb.SimplicialTopology.exists_isGLB_faceLattice
/--
info: 'TopComb.SimplicialTopology.exists_isGLB_faceLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.exists_isGLB_faceLattice

#check @TopComb.SimplicialTopology.exists_isLUB_faceLattice
/--
info: 'TopComb.SimplicialTopology.exists_isLUB_faceLattice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.exists_isLUB_faceLattice

#check @TopComb.SimplicialTopology.continuous_orderComplexProdMap_symm
/--
info: 'TopComb.SimplicialTopology.continuous_orderComplexProdMap_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.continuous_orderComplexProdMap_symm

#check @TopComb.SimplicialTopology.orderComplexProdHomeomorphOfLocallyCompact
/--
info: 'TopComb.SimplicialTopology.orderComplexProdHomeomorphOfLocallyCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.orderComplexProdHomeomorphOfLocallyCompact

#check @TopComb.SimplicialTopology.orderComplexProdHomeomorphOfLocallyCompact_apply
/--
info: 'TopComb.SimplicialTopology.orderComplexProdHomeomorphOfLocallyCompact_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.orderComplexProdHomeomorphOfLocallyCompact_apply

#check @TopComb.SimplicialTopology.map_toLex_mem_orderComplex_iff
/--
info: 'TopComb.SimplicialTopology.map_toLex_mem_orderComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.map_toLex_mem_orderComplex_iff

#check @TopComb.SimplicialTopology.map_toDual_mem_orderComplex_iff
/--
info: 'TopComb.SimplicialTopology.map_toDual_mem_orderComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.map_toDual_mem_orderComplex_iff

#check @TopComb.SimplicialTopology.sumLexJoinHomeomorph
/--
info: 'TopComb.SimplicialTopology.sumLexJoinHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.sumLexJoinHomeomorph

#check @TopComb.SimplicialTopology.orderDualRealizationHomeomorph
/--
info: 'TopComb.SimplicialTopology.orderDualRealizationHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.orderDualRealizationHomeomorph

#check @TopComb.SimplicialTopology.equivalenceOfPoset
/--
info: 'TopComb.SimplicialTopology.equivalenceOfPoset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.equivalenceOfPoset

#check @TopComb.SimplicialTopology.joinEquivalenceSumLex
/--
info: 'TopComb.SimplicialTopology.joinEquivalenceSumLex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joinEquivalenceSumLex

#check @TopComb.SimplicialTopology.isTerminalOfForallLe
/--
info: 'TopComb.SimplicialTopology.isTerminalOfForallLe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.isTerminalOfForallLe

#check @TopComb.SimplicialTopology.isInitialOfForallLe
/--
info: 'TopComb.SimplicialTopology.isInitialOfForallLe' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.isInitialOfForallLe

#check @TopComb.SimplicialTopology.deletionIciEquivalence
/--
info: 'TopComb.SimplicialTopology.deletionIciEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.deletionIciEquivalence

#check @TopComb.SimplicialTopology.deletionProdIciEquivalence
/--
info: 'TopComb.SimplicialTopology.deletionProdIciEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.deletionProdIciEquivalence

#check @TopComb.SimplicialTopology.prodIoiHomeomorph
/--
info: 'TopComb.SimplicialTopology.prodIoiHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.prodIoiHomeomorph

#check @TopComb.SimplicialTopology.TwoPointPoset
/--
info: 'TopComb.SimplicialTopology.TwoPointPoset' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.TwoPointPoset

#check @TopComb.SimplicialTopology.twoPointEquiv
/--
info: 'TopComb.SimplicialTopology.twoPointEquiv' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.twoPointEquiv

#check @TopComb.SimplicialTopology.map_mem_orderComplex_twoPointPoset_iff
/--
info: 'TopComb.SimplicialTopology.map_mem_orderComplex_twoPointPoset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.map_mem_orderComplex_twoPointPoset_iff

#check @TopComb.SimplicialTopology.discreteEquivalence
/--
info: 'TopComb.SimplicialTopology.discreteEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.discreteEquivalence

#check @TopComb.SimplicialTopology.deletionIccEquivalence
/--
info: 'TopComb.SimplicialTopology.deletionIccEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.deletionIccEquivalence

#check @TopComb.SimplicialTopology.deletionProdIccEquivalence
/--
info: 'TopComb.SimplicialTopology.deletionProdIccEquivalence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.deletionProdIccEquivalence

#check @TopComb.SimplicialTopology.prodIooHomeomorph
/--
info: 'TopComb.SimplicialTopology.prodIooHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.prodIooHomeomorph

#check @TopComb.SimplicialTopology.singleton_mem_faces_augFaces
/--
info: 'TopComb.SimplicialTopology.singleton_mem_faces_augFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.singleton_mem_faces_augFaces

#check @TopComb.SimplicialTopology.componentSum
/--
info: 'TopComb.SimplicialTopology.componentSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.componentSum

#check @TopComb.SimplicialTopology.componentSum_single
/--
info: 'TopComb.SimplicialTopology.componentSum_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.componentSum_single

#check @TopComb.SimplicialTopology.componentSum_bd
/--
info: 'TopComb.SimplicialTopology.componentSum_bd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.componentSum_bd

#check @TopComb.SimplicialTopology.single_sub_single_mem_boundaries
/--
info: 'TopComb.SimplicialTopology.single_sub_single_mem_boundaries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.single_sub_single_mem_boundaries

#check @TopComb.SimplicialTopology.componentSection
/--
info: 'TopComb.SimplicialTopology.componentSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.componentSection

#check @TopComb.SimplicialTopology.componentSum_componentSection
/--
info: 'TopComb.SimplicialTopology.componentSum_componentSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.componentSum_componentSection

#check @TopComb.SimplicialTopology.supp_componentSection
/--
info: 'TopComb.SimplicialTopology.supp_componentSection' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.supp_componentSection

#check @TopComb.SimplicialTopology.sub_componentSection_mem_boundaries
/--
info: 'TopComb.SimplicialTopology.sub_componentSection_mem_boundaries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.sub_componentSection_mem_boundaries

#check @TopComb.SimplicialTopology.componentSum_eq_zero_iff
/--
info: 'TopComb.SimplicialTopology.componentSum_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.componentSum_eq_zero_iff

#check @TopComb.SimplicialTopology.coefficientSum
/--
info: 'TopComb.SimplicialTopology.coefficientSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.coefficientSum

#check @TopComb.SimplicialTopology.coefficientSum_single
/--
info: 'TopComb.SimplicialTopology.coefficientSum_single' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.coefficientSum_single

#check @TopComb.SimplicialTopology.bd_eq_coefficientSum
/--
info: 'TopComb.SimplicialTopology.bd_eq_coefficientSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.bd_eq_coefficientSum

#check @TopComb.SimplicialTopology.bd_eq_zero_iff_coefficientSum
/--
info: 'TopComb.SimplicialTopology.bd_eq_zero_iff_coefficientSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.bd_eq_zero_iff_coefficientSum

#check @TopComb.SimplicialTopology.ChainsModBoundaries
/--
info: 'TopComb.SimplicialTopology.ChainsModBoundaries' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.ChainsModBoundaries

#check @TopComb.SimplicialTopology.vertexChainClass
/--
info: 'TopComb.SimplicialTopology.vertexChainClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.vertexChainClass

#check @TopComb.SimplicialTopology.vertexComponentSum
/--
info: 'TopComb.SimplicialTopology.vertexComponentSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.vertexComponentSum

#check @TopComb.SimplicialTopology.vertexComponentSum_surjective
/--
info: 'TopComb.SimplicialTopology.vertexComponentSum_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.vertexComponentSum_surjective

#check @TopComb.SimplicialTopology.ker_vertexChainClass
/--
info: 'TopComb.SimplicialTopology.ker_vertexChainClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.ker_vertexChainClass

#check @TopComb.SimplicialTopology.chainsModBoundariesEquiv
/--
info: 'TopComb.SimplicialTopology.chainsModBoundariesEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.chainsModBoundariesEquiv

#check @TopComb.SimplicialTopology.cycleComponentSum
/--
info: 'TopComb.SimplicialTopology.cycleComponentSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.cycleComponentSum

#check @TopComb.SimplicialTopology.cycleComponentSum_surjective
/--
info: 'TopComb.SimplicialTopology.cycleComponentSum_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.cycleComponentSum_surjective

#check @TopComb.SimplicialTopology.ker_homClass_eq_ker_cycleComponentSum
/--
info: 'TopComb.SimplicialTopology.ker_homClass_eq_ker_cycleComponentSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.ker_homClass_eq_ker_cycleComponentSum

#check @TopComb.SimplicialTopology.redHomZeroEquiv
/--
info: 'TopComb.SimplicialTopology.redHomZeroEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.redHomZeroEquiv

#check @TopComb.SimplicialTopology.kerCoefficientSumProdEquiv
/--
info: 'TopComb.SimplicialTopology.kerCoefficientSumProdEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.kerCoefficientSumProdEquiv

#check @TopComb.SimplicialTopology.redHomZeroProdEquiv
/--
info: 'TopComb.SimplicialTopology.redHomZeroProdEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.redHomZeroProdEquiv

#check @TopComb.SimplicialTopology.nonempty_redHom_zero_equiv
/--
info: 'TopComb.SimplicialTopology.nonempty_redHom_zero_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.nonempty_redHom_zero_equiv

#check @TopComb.SimplicialTopology.finrank_redHom_zero_add_one
/--
info: 'TopComb.SimplicialTopology.finrank_redHom_zero_add_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.finrank_redHom_zero_add_one

#check @TopComb.SimplicialTopology.subsingleton_redHom_of_card_le
/--
info: 'TopComb.SimplicialTopology.subsingleton_redHom_of_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.subsingleton_redHom_of_card_le

#check @TopComb.SimplicialTopology.ReducedHomology
/--
info: 'TopComb.SimplicialTopology.ReducedHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.ReducedHomology

#check @TopComb.SimplicialTopology.reducedHomologyEquiv
/--
info: 'TopComb.SimplicialTopology.reducedHomologyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.reducedHomologyEquiv

#check @TopComb.SimplicialTopology.subsingleton_reducedHomology_zero
/--
info: 'TopComb.SimplicialTopology.subsingleton_reducedHomology_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.subsingleton_reducedHomology_zero

#check @TopComb.SimplicialTopology.subsingleton_reducedHomology_of_card_lt
/--
info: 'TopComb.SimplicialTopology.subsingleton_reducedHomology_of_card_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.subsingleton_reducedHomology_of_card_lt

#check @TopComb.SimplicialTopology.nonempty_reducedHomology_bot_zero
/--
info: 'TopComb.SimplicialTopology.nonempty_reducedHomology_bot_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.nonempty_reducedHomology_bot_zero

#check @TopComb.SimplicialTopology.isAcyclicBelow_iff_subsingleton_reducedHomology
/--
info: 'TopComb.SimplicialTopology.isAcyclicBelow_iff_subsingleton_reducedHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.isAcyclicBelow_iff_subsingleton_reducedHomology

#check @TopComb.SimplicialTopology.eq_bot_of_forall_notMem
/--
info: 'TopComb.SimplicialTopology.eq_bot_of_forall_notMem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.eq_bot_of_forall_notMem

#check @TopComb.SimplicialTopology.nonempty_reducedHomology_map_equiv
/--
info: 'TopComb.SimplicialTopology.nonempty_reducedHomology_map_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.nonempty_reducedHomology_map_equiv

#check @TopComb.SimplicialTopology.isZero_tor_one_of_flat_right
/--
info: 'TopComb.SimplicialTopology.isZero_tor_one_of_flat_right' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.isZero_tor_one_of_flat_right

#check @TopComb.SimplicialTopology.isZero_homologyTor
/--
info: 'TopComb.SimplicialTopology.isZero_homologyTor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.isZero_homologyTor

#check @TopComb.SimplicialTopology.nonempty_reducedHomology_join_equiv
/--
info: 'TopComb.SimplicialTopology.nonempty_reducedHomology_join_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.nonempty_reducedHomology_join_equiv

#check @TopComb.SimplicialTopology.nonempty_reducedHomology_join_addEquiv
/--
info: 'TopComb.SimplicialTopology.nonempty_reducedHomology_join_addEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.nonempty_reducedHomology_join_addEquiv

#check @TopComb.SimplicialTopology.vertexCellSum
/--
info: 'TopComb.SimplicialTopology.vertexCellSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.vertexCellSum

#check @TopComb.SimplicialTopology.vertexCellSum_eq_zero_iff
/--
info: 'TopComb.SimplicialTopology.vertexCellSum_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.vertexCellSum_eq_zero_iff

#check @TopComb.SimplicialTopology.vertexCellSum_surjective
/--
info: 'TopComb.SimplicialTopology.vertexCellSum_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.vertexCellSum_surjective

#check @TopComb.SimplicialTopology.nonempty_homology_zero_equiv
/--
info: 'TopComb.SimplicialTopology.nonempty_homology_zero_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.nonempty_homology_zero_equiv

#check @TopComb.SimplicialTopology.nonempty_homology_succ_equiv
/--
info: 'TopComb.SimplicialTopology.nonempty_homology_succ_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.nonempty_homology_succ_equiv

#check @TopComb.SimplicialTopology.nonempty_homology_zero_equiv_prod
/--
info: 'TopComb.SimplicialTopology.nonempty_homology_zero_equiv_prod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.nonempty_homology_zero_equiv_prod

#check @TopComb.SimplicialTopology.joined_of_support_subset
/--
info: 'TopComb.SimplicialTopology.joined_of_support_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joined_of_support_subset

#check @TopComb.SimplicialTopology.joined_vertex_of_mem_star
/--
info: 'TopComb.SimplicialTopology.joined_vertex_of_mem_star' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joined_vertex_of_mem_star

#check @TopComb.SimplicialTopology.joined_vertex_vertex
/--
info: 'TopComb.SimplicialTopology.joined_vertex_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.joined_vertex_vertex

#check @TopComb.SimplicialTopology.componentsEquiv
/--
info: 'TopComb.SimplicialTopology.componentsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.componentsEquiv

#check @TopComb.SimplicialTopology.connectedComponentsEquiv
/--
info: 'TopComb.SimplicialTopology.connectedComponentsEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.connectedComponentsEquiv

#check @TopComb.SimplicialTopology.nonempty_homology_equiv_of_homotopyEquiv
/--
info: 'TopComb.SimplicialTopology.nonempty_homology_equiv_of_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.nonempty_homology_equiv_of_homotopyEquiv

#check @TopComb.SimplicialTopology.nonempty_reducedHomology_equiv_of_homotopyEquiv
/--
info: 'TopComb.SimplicialTopology.nonempty_reducedHomology_equiv_of_homotopyEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.nonempty_reducedHomology_equiv_of_homotopyEquiv

#check @TopComb.SimplicialTopology.finrank_map_add_finrank_inf_ker_of_isDomain
/--
info: 'TopComb.SimplicialTopology.finrank_map_add_finrank_inf_ker_of_isDomain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.finrank_map_add_finrank_inf_ker_of_isDomain

#check @TopComb.SimplicialTopology.finrank_map_bd_eq_rank
/--
info: 'TopComb.SimplicialTopology.finrank_map_bd_eq_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.finrank_map_bd_eq_rank

#check @TopComb.SimplicialTopology.finrank_redHom_add
/--
info: 'TopComb.SimplicialTopology.finrank_redHom_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.finrank_redHom_add

#check @TopComb.SimplicialTopology.finrank_redHom_int
/--
info: 'TopComb.SimplicialTopology.finrank_redHom_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.finrank_redHom_int

#check @TopComb.SimplicialTopology.finrank_homology_int
/--
info: 'TopComb.SimplicialTopology.finrank_homology_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.finrank_homology_int

#check @TopComb.SimplicialTopology.subsingleton_homology_of_card_le
/--
info: 'TopComb.SimplicialTopology.subsingleton_homology_of_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.subsingleton_homology_of_card_le

#check @TopComb.SimplicialTopology.sum_card_faces_eq_sum_finrank_homology
/--
info: 'TopComb.SimplicialTopology.sum_card_faces_eq_sum_finrank_homology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.sum_card_faces_eq_sum_finrank_homology

#check @TopComb.SimplicialTopology.SphereMapsExtend
/--
info: 'TopComb.SimplicialTopology.SphereMapsExtend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.SphereMapsExtend

#check @TopComb.SimplicialTopology.sphereMapsExtend_iff
/--
info: 'TopComb.SimplicialTopology.sphereMapsExtend_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.sphereMapsExtend_iff

#check @TopComb.SimplicialTopology.sphereMapsExtend_zero_iff
/--
info: 'TopComb.SimplicialTopology.sphereMapsExtend_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.sphereMapsExtend_zero_iff

#check @TopComb.SimplicialTopology.sphereMapsExtend_one_iff
/--
info: 'TopComb.SimplicialTopology.sphereMapsExtend_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.sphereMapsExtend_one_iff

#check @TopComb.SimplicialTopology.sphereMapsExtend_iff_subsingleton
/--
info: 'TopComb.SimplicialTopology.sphereMapsExtend_iff_subsingleton' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.sphereMapsExtend_iff_subsingleton

#check @TopComb.SimplicialTopology.connGE_iff_forall_extension
/--
info: 'TopComb.SimplicialTopology.connGE_iff_forall_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.connGE_iff_forall_extension

#check @TopComb.SimplicialTopology.connGE_of_retract
/--
info: 'TopComb.SimplicialTopology.connGE_of_retract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.connGE_of_retract

#check @TopComb.SimplicialTopology.not_connGE_sphere
/--
info: 'TopComb.SimplicialTopology.not_connGE_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.not_connGE_sphere

#check @TopComb.SimplicialTopology.connGE_sphere_iff
/--
info: 'TopComb.SimplicialTopology.connGE_sphere_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.connGE_sphere_iff

#check @TopComb.SimplicialTopology.connGE_sphereWedge
/--
info: 'TopComb.SimplicialTopology.connGE_sphereWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.connGE_sphereWedge

#check @TopComb.SimplicialTopology.not_connGE_sphereWedge
/--
info: 'TopComb.SimplicialTopology.not_connGE_sphereWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.not_connGE_sphereWedge

#check @TopComb.SimplicialTopology.connGE_iff_homotopyEquiv_sphereWedge
/--
info: 'TopComb.SimplicialTopology.connGE_iff_homotopyEquiv_sphereWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.connGE_iff_homotopyEquiv_sphereWedge

#check @TopComb.SimplicialTopology.contractibleSpace_realization_iff_of_dim_le
/--
info: 'TopComb.SimplicialTopology.contractibleSpace_realization_iff_of_dim_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.contractibleSpace_realization_iff_of_dim_le

#check @TopComb.SimplicialTopology.isConnBelow_two_join_of_nonempty
/--
info: 'TopComb.SimplicialTopology.isConnBelow_two_join_of_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.isConnBelow_two_join_of_nonempty

#check @TopComb.SimplicialTopology.isConnBelow_join_of_infinite
/--
info: 'TopComb.SimplicialTopology.isConnBelow_join_of_infinite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.isConnBelow_join_of_infinite

#check @TopComb.SimplicialTopology.isZero_singularHomology_iff_subsingleton_reducedHomology
/--
info: 'TopComb.SimplicialTopology.isZero_singularHomology_iff_subsingleton_reducedHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.isZero_singularHomology_iff_subsingleton_reducedHomology

#check @TopComb.SimplicialTopology.isConnBelow_iff_isAcyclicBelow_int
/--
info: 'TopComb.SimplicialTopology.isConnBelow_iff_isAcyclicBelow_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.isConnBelow_iff_isAcyclicBelow_int

#check @TopComb.SimplicialTopology.contractibleSpace_iff_isAcyclicBelow_int
/--
info: 'TopComb.SimplicialTopology.contractibleSpace_iff_isAcyclicBelow_int' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.contractibleSpace_iff_isAcyclicBelow_int

#check @TopComb.SimplicialTopology.nonempty_homotopyEquiv_sphereWedge_of_reducedHomology
/--
info: 'TopComb.SimplicialTopology.nonempty_homotopyEquiv_sphereWedge_of_reducedHomology' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.nonempty_homotopyEquiv_sphereWedge_of_reducedHomology

#check @TopComb.SimplicialTopology.connGE_join_of_le_neg_two
/--
info: 'TopComb.SimplicialTopology.connGE_join_of_le_neg_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.connGE_join_of_le_neg_two

#check @TopComb.SimplicialTopology.connGE_join
/--
info: 'TopComb.SimplicialTopology.connGE_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.connGE_join

#check @TopComb.SimplicialTopology.exists_finite_connGE_not_homotopyEquiv_sphereWedge
/--
info: 'TopComb.SimplicialTopology.exists_finite_connGE_not_homotopyEquiv_sphereWedge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialTopology.exists_finite_connGE_not_homotopyEquiv_sphereWedge
