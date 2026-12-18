module

import TopComb.TransformationGroups.PalaisJoin

/-! # Axiom audit of the library: closed cones, the Palais join and Lemma II.9.4, Theorem II.9.5

Prints the results of `TopComb.TransformationGroups.ClosedCone`, `OrbitTypeSets`,
`UniversalSpace` and `PalaisJoin` (closed cones with an action, points of a given orbit type,
orbit spaces of invariant subspaces, the extension property of Theorem II.9.3, Lemma II.9.4, the
Palais join and Theorem II.9.5 of Bredon's *Introduction to Compact Transformation Groups*), and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/UniversalSpace.lean`.
-/

#check TopComb.coneSetoid
/-- info: 'TopComb.coneSetoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneSetoid

#check TopComb.ClosedCone
/-- info: 'TopComb.ClosedCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone

#check TopComb.instTopologicalSpaceClosedCone
/-- info: 'TopComb.instTopologicalSpaceClosedCone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.instTopologicalSpaceClosedCone

#check TopComb.ClosedCone.mk
/-- info: 'TopComb.ClosedCone.mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.mk

#check TopComb.ClosedCone.coneSetoid_iff
/-- info: 'TopComb.ClosedCone.coneSetoid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.coneSetoid_iff

#check TopComb.ClosedCone.mk_eq_mk_iff
/-- info: 'TopComb.ClosedCone.mk_eq_mk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.mk_eq_mk_iff

#check TopComb.ClosedCone.mk_zero
/-- info: 'TopComb.ClosedCone.mk_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.mk_zero

#check TopComb.ClosedCone.mk_surjective
/-- info: 'TopComb.ClosedCone.mk_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.mk_surjective

#check TopComb.ClosedCone.ind
/-- info: 'TopComb.ClosedCone.ind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.ind

#check TopComb.ClosedCone.coord
/-- info: 'TopComb.ClosedCone.coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.coord

#check TopComb.ClosedCone.coord_mk
/-- info: 'TopComb.ClosedCone.coord_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.coord_mk

#check TopComb.ClosedCone.base
/-- info: 'TopComb.ClosedCone.base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.base

#check TopComb.ClosedCone.base_mk_of_ne_zero
/-- info: 'TopComb.ClosedCone.base_mk_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.base_mk_of_ne_zero

#check TopComb.ClosedCone.mk_coord_base
/-- info: 'TopComb.ClosedCone.mk_coord_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.mk_coord_base

#check TopComb.ClosedCone.eq_of_coord_eq_zero
/-- info: 'TopComb.ClosedCone.eq_of_coord_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.eq_of_coord_eq_zero

#check TopComb.ClosedCone.isQuotientMap_mk
/-- info: 'TopComb.ClosedCone.isQuotientMap_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.isQuotientMap_mk

#check TopComb.ClosedCone.continuous_mk
/-- info: 'TopComb.ClosedCone.continuous_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.continuous_mk

#check TopComb.ClosedCone.continuous_coord
/-- info: 'TopComb.ClosedCone.continuous_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.continuous_coord

#check TopComb.ClosedCone.isOpen_setOf_coord_ne_zero
/-- info: 'TopComb.ClosedCone.isOpen_setOf_coord_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.isOpen_setOf_coord_ne_zero

#check TopComb.ClosedCone.continuousOn_base
/-- info: 'TopComb.ClosedCone.continuousOn_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.continuousOn_base

#check TopComb.ClosedCone.continuous_mk_comp
/-- info: 'TopComb.ClosedCone.continuous_mk_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.continuous_mk_comp

#check TopComb.ClosedCone.instT2Space
/-- info: 'TopComb.ClosedCone.instT2Space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.instT2Space

#check TopComb.ClosedCone.instSMul
/-- info: 'TopComb.ClosedCone.instSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.instSMul

#check TopComb.ClosedCone.smul_mk
/-- info: 'TopComb.ClosedCone.smul_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.smul_mk

#check TopComb.ClosedCone.instMulAction
/-- info: 'TopComb.ClosedCone.instMulAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.instMulAction

#check TopComb.ClosedCone.coord_smul
/-- info: 'TopComb.ClosedCone.coord_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.coord_smul

#check TopComb.ClosedCone.base_smul
/-- info: 'TopComb.ClosedCone.base_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.base_smul

#check TopComb.ClosedCone.stabilizer_mk_zero
/-- info: 'TopComb.ClosedCone.stabilizer_mk_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.stabilizer_mk_zero

#check TopComb.ClosedCone.stabilizer_mk_of_ne_zero
/-- info: 'TopComb.ClosedCone.stabilizer_mk_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.stabilizer_mk_of_ne_zero

#check TopComb.ClosedCone.stabilizer_eq_stabilizer_base
/-- info: 'TopComb.ClosedCone.stabilizer_eq_stabilizer_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.stabilizer_eq_stabilizer_base

#check TopComb.ClosedCone.instContinuousSMul
/-- info: 'TopComb.ClosedCone.instContinuousSMul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.instContinuousSMul

#check TopComb.orbitType_mk_le_mk_iff
/-- info: 'TopComb.orbitType_mk_le_mk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_mk_le_mk_iff

#check TopComb.orbitType_mk_mono
/-- info: 'TopComb.orbitType_mk_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_mk_mono

#check TopComb.map_conj_map_conj
/-- info: 'TopComb.map_conj_map_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_conj_map_conj

#check TopComb.isClosed_map_conj
/-- info: 'TopComb.isClosed_map_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_map_conj

#check TopComb.orbitType_mk_eq_of_le_of_le
/-- info: 'TopComb.orbitType_mk_eq_of_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitType_mk_eq_of_le_of_le

#check TopComb.pointsOfType
/-- info: 'TopComb.pointsOfType' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointsOfType

#check TopComb.pointsOfTypeLT
/-- info: 'TopComb.pointsOfTypeLT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointsOfTypeLT

#check TopComb.pointsOfTypeLE
/-- info: 'TopComb.pointsOfTypeLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointsOfTypeLE

#check TopComb.orbitTypeOf_eq_mk_iff_isOrbitOfType
/-- info: 'TopComb.orbitTypeOf_eq_mk_iff_isOrbitOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orbitTypeOf_eq_mk_iff_isOrbitOfType

#check TopComb.smul_mem_pointsOfType
/-- info: 'TopComb.smul_mem_pointsOfType' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_pointsOfType

#check TopComb.smul_mem_pointsOfTypeLT
/-- info: 'TopComb.smul_mem_pointsOfTypeLT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_pointsOfTypeLT

#check TopComb.smul_mem_pointsOfTypeLE
/-- info: 'TopComb.smul_mem_pointsOfTypeLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_pointsOfTypeLE

#check TopComb.mem_pointsOfTypeLE_iff
/-- info: 'TopComb.mem_pointsOfTypeLE_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_pointsOfTypeLE_iff

#check TopComb.pointsOfType_subset_pointsOfTypeLE
/-- info: 'TopComb.pointsOfType_subset_pointsOfTypeLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointsOfType_subset_pointsOfTypeLE

#check TopComb.disjoint_pointsOfType_pointsOfTypeLT
/-- info: 'TopComb.disjoint_pointsOfType_pointsOfTypeLT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.disjoint_pointsOfType_pointsOfTypeLT

#check TopComb.pointsOfType_eq_diff
/-- info: 'TopComb.pointsOfType_eq_diff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointsOfType_eq_diff

#check TopComb.isClosed_pointsOfTypeLE
/-- info: 'TopComb.isClosed_pointsOfTypeLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_pointsOfTypeLE

#check TopComb.isClosed_pointsOfTypeLT
/-- info: 'TopComb.isClosed_pointsOfTypeLT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_pointsOfTypeLT

#check TopComb.isEmbedding_orbitSpaceMap_subtype
/-- info: 'TopComb.isEmbedding_orbitSpaceMap_subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmbedding_orbitSpaceMap_subtype

#check TopComb.metrizableSpace_orbitRel_quotient_subtype
/-- info: 'TopComb.metrizableSpace_orbitRel_quotient_subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metrizableSpace_orbitRel_quotient_subtype

#check TopComb.hasCoveringDimLE_orbitRel_quotient_subtype
/-- info: 'TopComb.hasCoveringDimLE_orbitRel_quotient_subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.hasCoveringDimLE_orbitRel_quotient_subtype

#check TopComb.paracompactSpace_subtype
/-- info: 'TopComb.paracompactSpace_subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.paracompactSpace_subtype

#check TopComb.normalSpace_subtype
/-- info: 'TopComb.normalSpace_subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.normalSpace_subtype

#check TopComb.metrizableSpace_orbitRel_quotient_of_metrizableSpace
/-- info: 'TopComb.metrizableSpace_orbitRel_quotient_of_metrizableSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metrizableSpace_orbitRel_quotient_of_metrizableSpace

#check TopComb.HasTypeExtensionProperty
/-- info: 'TopComb.HasTypeExtensionProperty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HasTypeExtensionProperty

#check TopComb.IsOrthogonalNeighborhoodRetract
/-- info: 'TopComb.IsOrthogonalNeighborhoodRetract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsOrthogonalNeighborhoodRetract

#check TopComb.exists_invariant_extension
/-- info: 'TopComb.exists_invariant_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_extension

#check TopComb.exists_orthogonal_extension
/-- info: 'TopComb.exists_orthogonal_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_orthogonal_extension

#check TopComb.continuousOn_union_inter_of_isClosed
/-- info: 'TopComb.continuousOn_union_inter_of_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuousOn_union_inter_of_isClosed

#check TopComb.ClosedCone.equivariantMapOfCoord
/-- info: 'TopComb.ClosedCone.equivariantMapOfCoord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.equivariantMapOfCoord

#check TopComb.ClosedCone.equivariantMapOfCoord_apply
/-- info: 'TopComb.ClosedCone.equivariantMapOfCoord_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ClosedCone.equivariantMapOfCoord_apply

#check TopComb.exists_invariant_eq_zero_iff
/-- info: 'TopComb.exists_invariant_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_invariant_eq_zero_iff

#check TopComb.exists_coord_extension_of_retract
/-- info: 'TopComb.exists_coord_extension_of_retract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coord_extension_of_retract

#check TopComb.exists_closedCone_extension
/-- info: 'TopComb.exists_closedCone_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_closedCone_extension

#check TopComb.coneJoinSet
/-- info: 'TopComb.coneJoinSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneJoinSet

#check TopComb.smul_mem_coneJoinSet
/-- info: 'TopComb.smul_mem_coneJoinSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_mem_coneJoinSet

#check TopComb.mem_stabilizer_iff_forall_coord_ne_zero
/-- info: 'TopComb.mem_stabilizer_iff_forall_coord_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_stabilizer_iff_forall_coord_ne_zero

#check TopComb.palaisJoin
/-- info: 'TopComb.palaisJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.palaisJoin

#check TopComb.mem_palaisJoin_iff
/-- info: 'TopComb.mem_palaisJoin_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_palaisJoin_iff

#check TopComb.stabilizer_le_stabilizer_base
/-- info: 'TopComb.stabilizer_le_stabilizer_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.stabilizer_le_stabilizer_base

#check TopComb.isNUniversal_palaisJoin
/-- info: 'TopComb.isNUniversal_palaisJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isNUniversal_palaisJoin
