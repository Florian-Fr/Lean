module

import TopComb.Dimension.ManifoldDimension
import TopComb.TransformationGroups.StrataHomogeneous
import TopComb.TransformationGroups.StrataDimension
import TopComb.TransformationGroups.StrataComponents
import TopComb.TransformationGroups.StrataEstimates

/-! # Axiom audit of the library: dimensions of the orbit-type strata

Prints the results of `TopComb.Dimension.ManifoldDimension` (covering dimension of locally
Euclidean spaces, additive local-to-global and sum theorems),
`TopComb.TransformationGroups.StrataHomogeneous` (dimensions of homogeneous spaces of compact Lie
groups), `TopComb.TransformationGroups.StrataDimension` (local structure of the orbit-type strata
at linear slices), `TopComb.TransformationGroups.StrataComponents` (Lemma IV.3.4: finitely many
components of the strata near an orbit) and `TopComb.TransformationGroups.StrataEstimates`
(Section IV.3 of Bredon's *Introduction to Compact Transformation Groups*: Theorem IV.3.3,
Lemma IV.3.5, Theorem IV.3.6, Proposition IV.3.7, Theorem IV.3.8 and the estimates (3.10)) and
checks that each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/StrataDimension.lean`. -/

#check TopComb.IsLocallyEuclideanAt
/-- info: 'TopComb.IsLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyEuclideanAt

#check TopComb.ballHomeomorphEuclidean
/-- info: 'TopComb.ballHomeomorphEuclidean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ballHomeomorphEuclidean

#check TopComb.coveringDim_isOpen_euclideanSpace
/-- info: 'TopComb.coveringDim_isOpen_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_isOpen_euclideanSpace

#check TopComb.coveringDim_of_isOpenEmbedding
/-- info: 'TopComb.coveringDim_of_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_of_isOpenEmbedding

#check TopComb.coveringDim_range_of_isOpenEmbedding
/-- info: 'TopComb.coveringDim_range_of_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_range_of_isOpenEmbedding

#check TopComb.IsLocallyEuclideanAt.exists_subset
/-- info: 'TopComb.IsLocallyEuclideanAt.exists_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyEuclideanAt.exists_subset

#check TopComb.IsLocallyEuclideanAt.eq
/-- info: 'TopComb.IsLocallyEuclideanAt.eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyEuclideanAt.eq

#check TopComb.IsLocallyEuclideanAt.le_coveringDim
/-- info: 'TopComb.IsLocallyEuclideanAt.le_coveringDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyEuclideanAt.le_coveringDim

#check TopComb.IsLocallyEuclideanAt.le_coveringDim_of_isEmbedding
/-- info: 'TopComb.IsLocallyEuclideanAt.le_coveringDim_of_isEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyEuclideanAt.le_coveringDim_of_isEmbedding

#check TopComb.IsLocallyEuclideanAt.map
/-- info: 'TopComb.IsLocallyEuclideanAt.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyEuclideanAt.map

#check TopComb.IsLocallyEuclideanAt.of_map
/-- info: 'TopComb.IsLocallyEuclideanAt.of_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyEuclideanAt.of_map

#check TopComb.IsLocallyEuclideanAt.prod
/-- info: 'TopComb.IsLocallyEuclideanAt.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyEuclideanAt.prod

#check TopComb.isLocallyEuclideanAt_euclideanSpace
/-- info: 'TopComb.isLocallyEuclideanAt_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_euclideanSpace

#check TopComb.isLocallyEuclideanAt_finiteDimensional
/-- info: 'TopComb.isLocallyEuclideanAt_finiteDimensional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_finiteDimensional

#check TopComb.isLocallyEuclideanAt_of_chartedSpace
/-- info: 'TopComb.isLocallyEuclideanAt_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_of_chartedSpace

#check TopComb.finite_of_forall_isLocallyEuclideanAt_zero
/-- info: 'TopComb.finite_of_forall_isLocallyEuclideanAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_of_forall_isLocallyEuclideanAt_zero

#check TopComb.infinite_of_isLocallyEuclideanAt
/-- info: 'TopComb.infinite_of_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.infinite_of_isLocallyEuclideanAt

#check TopComb.locallyCompactSpace_of_forall_isLocallyEuclideanAt
/-- info: 'TopComb.locallyCompactSpace_of_forall_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.locallyCompactSpace_of_forall_isLocallyEuclideanAt

#check TopComb.metrizableSpace_of_forall_isLocallyEuclideanAt
/-- info: 'TopComb.metrizableSpace_of_forall_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metrizableSpace_of_forall_isLocallyEuclideanAt

#check TopComb.metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt
/-- info: 'TopComb.metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.metrizableSpace_of_compactSpace_of_forall_isLocallyEuclideanAt

#check TopComb.coveringDim_le_of_forall_exists_isOpen'
/-- info: 'TopComb.coveringDim_le_of_forall_exists_isOpen'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_le_of_forall_exists_isOpen'

#check TopComb.coveringDim_le_of_forall_exists_isOpen_of_metrizable
/-- info: 'TopComb.coveringDim_le_of_forall_exists_isOpen_of_metrizable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_le_of_forall_exists_isOpen_of_metrizable

#check TopComb.coveringDim_le_of_forall_isLocallyEuclideanAt
/-- info: 'TopComb.coveringDim_le_of_forall_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_le_of_forall_isLocallyEuclideanAt

#check TopComb.coveringDim_eq_of_forall_isLocallyEuclideanAt
/-- info: 'TopComb.coveringDim_eq_of_forall_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_eq_of_forall_isLocallyEuclideanAt

#check TopComb.coveringDim_eq_of_chartedSpace
/-- info: 'TopComb.coveringDim_eq_of_chartedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_eq_of_chartedSpace

#check TopComb.le_coveringDim_of_injOn
/-- info: 'TopComb.le_coveringDim_of_injOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_coveringDim_of_injOn

#check TopComb.coveringDim_prod_euclideanSpace_le
/-- info: 'TopComb.coveringDim_prod_euclideanSpace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_prod_euclideanSpace_le

#check TopComb.coveringDim_le_add_of_forall_exists_prod
/-- info: 'TopComb.coveringDim_le_add_of_forall_exists_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_le_add_of_forall_exists_prod

#check TopComb.withBot_add_natCast_le_iff
/-- info: 'TopComb.withBot_add_natCast_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.withBot_add_natCast_le_iff

#check TopComb.natCast_le_of_add_le
/-- info: 'TopComb.natCast_le_of_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCast_le_of_add_le

#check TopComb.coveringDim_add_le_of_forall_nat
/-- info: 'TopComb.coveringDim_add_le_of_forall_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_add_le_of_forall_nat

#check TopComb.coveringDim_add_le_of_forall_exists_isOpen
/-- info: 'TopComb.coveringDim_add_le_of_forall_exists_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_add_le_of_forall_exists_isOpen

#check TopComb.coveringDim_add_le_of_countable_isLocallyClosed_cover
/-- info: 'TopComb.coveringDim_add_le_of_countable_isLocallyClosed_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_add_le_of_countable_isLocallyClosed_cover

#check TopComb.coveringDim_add_le_of_isLocallyEuclideanAt
/-- info: 'TopComb.coveringDim_add_le_of_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_add_le_of_isLocallyEuclideanAt

#check TopComb.exists_isLocallyEuclideanAt_subgroup_quotient
/-- info: 'TopComb.exists_isLocallyEuclideanAt_subgroup_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLocallyEuclideanAt_subgroup_quotient

#check TopComb.coveringDim_quotient_map_conj
/-- info: 'TopComb.coveringDim_quotient_map_conj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_quotient_map_conj

#check TopComb.exists_coveringDim_quotient_eq
/-- info: 'TopComb.exists_coveringDim_quotient_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coveringDim_quotient_eq

#check TopComb.exists_coveringDim_subgroup_eq
/-- info: 'TopComb.exists_coveringDim_subgroup_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coveringDim_subgroup_eq

#check TopComb.subgroupOfHomeomorph
/-- info: 'TopComb.subgroupOfHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.subgroupOfHomeomorph

#check TopComb.exists_coveringDim_quotient_eq_add
/-- info: 'TopComb.exists_coveringDim_quotient_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coveringDim_quotient_eq_add

#check TopComb.coveringDim_quotient_eq_add
/-- info: 'TopComb.coveringDim_quotient_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_quotient_eq_add

#check TopComb.finite_quotient_iff_coveringDim_eq
/-- info: 'TopComb.finite_quotient_iff_coveringDim_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finite_quotient_iff_coveringDim_eq

#check TopComb.coveringDim_quotient_eq_finrank_sub
/-- info: 'TopComb.coveringDim_quotient_eq_finrank_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_quotient_eq_finrank_sub

#check TopComb.coveringDim_orbit
/-- info: 'TopComb.coveringDim_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_orbit

#check TopComb.quotientPointsOfType
/-- info: 'TopComb.quotientPointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientPointsOfType

#check TopComb.singularSet
/-- info: 'TopComb.singularSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.singularSet

#check TopComb.exceptionalSet
/-- info: 'TopComb.exceptionalSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exceptionalSet

#check TopComb.mem_pointsOfTypeSubMulAction
/-- info: 'TopComb.mem_pointsOfTypeSubMulAction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_pointsOfTypeSubMulAction

#check TopComb.pointsOfType_eq_of_mem
/-- info: 'TopComb.pointsOfType_eq_of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.pointsOfType_eq_of_mem

#check TopComb.mem_pointsOfType_stabilizer
/-- info: 'TopComb.mem_pointsOfType_stabilizer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_pointsOfType_stabilizer

#check TopComb.preimage_quotientPointsOfType
/-- info: 'TopComb.preimage_quotientPointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.preimage_quotientPointsOfType

#check TopComb.range_orbitSpaceMap_pointsOfType
/-- info: 'TopComb.range_orbitSpaceMap_pointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_orbitSpaceMap_pointsOfType

#check TopComb.closure_pointsOfType_subset
/-- info: 'TopComb.closure_pointsOfType_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.closure_pointsOfType_subset

#check TopComb.isLocallyClosed_pointsOfType
/-- info: 'TopComb.isLocallyClosed_pointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyClosed_pointsOfType

#check TopComb.IsSlice.stabilizer_eq_of_mem_pointsOfType
/-- info: 'TopComb.IsSlice.stabilizer_eq_of_mem_pointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.stabilizer_eq_of_mem_pointsOfType

#check TopComb.isLocallyEuclideanAt_of_forall_isOrbitOfType
/-- info: 'TopComb.isLocallyEuclideanAt_of_forall_isOrbitOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_of_forall_isOrbitOfType

#check TopComb.orthogonalFixed
/-- info: 'TopComb.orthogonalFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalFixed

#check TopComb.mem_orthogonalFixed
/-- info: 'TopComb.mem_orthogonalFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_orthogonalFixed

#check TopComb.inner_orthogonalOp_apply
/-- info: 'TopComb.inner_orthogonalOp_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.inner_orthogonalOp_apply

#check TopComb.orthogonalOp_mem_orthogonal
/-- info: 'TopComb.orthogonalOp_mem_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOp_mem_orthogonal

#check TopComb.eq_of_orthogonalOp_apply_eq
/-- info: 'TopComb.eq_of_orthogonalOp_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_of_orthogonalOp_apply_eq

#check TopComb.orthogonalOp_apply_add_eq_iff
/-- info: 'TopComb.orthogonalOp_apply_add_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOp_apply_add_eq_iff

#check TopComb.orthogonalOp_apply_eq_iff
/-- info: 'TopComb.orthogonalOp_apply_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOp_apply_eq_iff

#check TopComb.mem_pointsOfType_iff_mem_orthogonalFixed
/-- info: 'TopComb.mem_pointsOfType_iff_mem_orthogonalFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_pointsOfType_iff_mem_orthogonalFixed

#check TopComb.isLocallyEuclideanAt_pointsOfType_of_slice
/-- info: 'TopComb.isLocallyEuclideanAt_pointsOfType_of_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_pointsOfType_of_slice

#check TopComb.IsSlice.exists_coneMap
/-- info: 'TopComb.IsSlice.exists_coneMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.exists_coneMap

#check TopComb.IsSlice.exists_cone_le_coveringDim
/-- info: 'TopComb.IsSlice.exists_cone_le_coveringDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.exists_cone_le_coveringDim

#check TopComb.coveringDim_quotient_eq_of_mk_eq
/-- info: 'TopComb.coveringDim_quotient_eq_of_mk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_quotient_eq_of_mk_eq

#check TopComb.exists_local_strata
/-- info: 'TopComb.exists_local_strata' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_local_strata

#check TopComb.IsLocallySmooth.exists_isLocallyEuclideanAt
/-- info: 'TopComb.IsLocallySmooth.exists_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.exists_isLocallyEuclideanAt

#check TopComb.IsLocallySmooth.metrizableSpace
/-- info: 'TopComb.IsLocallySmooth.metrizableSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.metrizableSpace

#check TopComb.countable_range_orbitTypeOf
/-- info: 'TopComb.countable_range_orbitTypeOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.countable_range_orbitTypeOf

#check TopComb.isLocallyClosed_quotientPointsOfType
/-- info: 'TopComb.isLocallyClosed_quotientPointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyClosed_quotientPointsOfType

#check TopComb.coveringDim_add_le_of_forall_pointsOfType
/-- info: 'TopComb.coveringDim_add_le_of_forall_pointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_add_le_of_forall_pointsOfType

#check TopComb.coveringDim_add_le_of_forall_quotientPointsOfType
/-- info: 'TopComb.coveringDim_add_le_of_forall_quotientPointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_add_le_of_forall_quotientPointsOfType

#check TopComb.exists_isLocallyEuclideanAt_pointsOfType
/-- info: 'TopComb.exists_isLocallyEuclideanAt_pointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLocallyEuclideanAt_pointsOfType

#check TopComb.exists_isLocallyEuclideanAt_quotientPointsOfType
/-- info: 'TopComb.exists_isLocallyEuclideanAt_quotientPointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isLocallyEuclideanAt_quotientPointsOfType

#check TopComb.coveringDim_eq_iSup_inter_pointsOfType
/-- info: 'TopComb.coveringDim_eq_iSup_inter_pointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_eq_iSup_inter_pointsOfType

#check TopComb.coveringDim_eq_iSup_inter_quotientPointsOfType
/-- info: 'TopComb.coveringDim_eq_iSup_inter_quotientPointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_eq_iSup_inter_quotientPointsOfType

#check TopComb.coveringDim_closure_diff_add_one_le
/-- info: 'TopComb.coveringDim_closure_diff_add_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_closure_diff_add_one_le

#check TopComb.coveringDim_closure_diff_connectedComponentIn_add_one_le
/-- info: 'TopComb.coveringDim_closure_diff_connectedComponentIn_add_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_closure_diff_connectedComponentIn_add_one_le

#check TopComb.coveringDim_closure_diff_quotientPointsOfType_add_one_le
/-- info: 'TopComb.coveringDim_closure_diff_quotientPointsOfType_add_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_closure_diff_quotientPointsOfType_add_one_le

#check TopComb.coveringDim_singularSet_add_two_le
/-- info: 'TopComb.coveringDim_singularSet_add_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_singularSet_add_two_le

#check TopComb.coveringDim_exceptionalSet_add_one_le
/-- info: 'TopComb.coveringDim_exceptionalSet_add_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_exceptionalSet_add_one_le

#check TopComb.le_natCast_sub_of_add_le
/-- info: 'TopComb.le_natCast_sub_of_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_natCast_sub_of_add_le

#check TopComb.coveringDim_quotient_le_of_le
/-- info: 'TopComb.coveringDim_quotient_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_quotient_le_of_le

#check TopComb.coveringDim_orbit_le_of_isPrincipalIsotropy
/-- info: 'TopComb.coveringDim_orbit_le_of_isPrincipalIsotropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_orbit_le_of_isPrincipalIsotropy

#check TopComb.IsPrincipalIsotropy.isOpen_dense_pointsOfType
/-- info: 'TopComb.IsPrincipalIsotropy.isOpen_dense_pointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsPrincipalIsotropy.isOpen_dense_pointsOfType

#check TopComb.exists_local_principal
/-- info: 'TopComb.exists_local_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_local_principal

#check TopComb.not_mem_pointsOfType_of_mem_union
/-- info: 'TopComb.not_mem_pointsOfType_of_mem_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_mem_pointsOfType_of_mem_union

#check TopComb.isOpen_setOf_lt_coveringDim_orbit
/-- info: 'TopComb.isOpen_setOf_lt_coveringDim_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_setOf_lt_coveringDim_orbit

#check TopComb.coveringDim_quotientPointsOfType_principal
/-- info: 'TopComb.coveringDim_quotientPointsOfType_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_quotientPointsOfType_principal

#check TopComb.coveringDim_orbitSpace_add_eq
/-- info: 'TopComb.coveringDim_orbitSpace_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_orbitSpace_add_eq

#check TopComb.coveringDim_image_singularSet_union_exceptionalSet_add_le
/-- info: 'TopComb.coveringDim_image_singularSet_union_exceptionalSet_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_image_singularSet_union_exceptionalSet_add_le

#check TopComb.isClosed_setOf_not_isPrincipalOrbit_coveringDim_le
/-- info: 'TopComb.isClosed_setOf_not_isPrincipalOrbit_coveringDim_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_setOf_not_isPrincipalOrbit_coveringDim_le

#check TopComb.coveringDim_setOf_not_isPrincipalOrbit_coveringDim_le
/-- info: 'TopComb.coveringDim_setOf_not_isPrincipalOrbit_coveringDim_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_setOf_not_isPrincipalOrbit_coveringDim_le

#check TopComb.coveringDim_singularSet_add_two_le_and_union_add_one_le
/-- info: 'TopComb.coveringDim_singularSet_add_two_le_and_union_add_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_singularSet_add_two_le_and_union_add_one_le

#check TopComb.IsSpecialExceptionalOrbit
/-- info: 'TopComb.IsSpecialExceptionalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSpecialExceptionalOrbit

#check TopComb.mem_singularSet_iff
/-- info: 'TopComb.mem_singularSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_singularSet_iff

#check TopComb.mem_exceptionalSet_iff
/-- info: 'TopComb.mem_exceptionalSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_exceptionalSet_iff

#check TopComb.coveringDim_quotient_add_le_of_isExceptionalOrbit
/-- info: 'TopComb.coveringDim_quotient_add_le_of_isExceptionalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_quotient_add_le_of_isExceptionalOrbit

#check TopComb.finrank_orthogonalFixed_lt
/-- info: 'TopComb.finrank_orthogonalFixed_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.finrank_orthogonalFixed_lt

#check TopComb.coveringDim_exceptionalSet_diff_add_two_le
/-- info: 'TopComb.coveringDim_exceptionalSet_diff_add_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_exceptionalSet_diff_add_two_le

#check TopComb.coveringDim_image_exceptionalSet_diff_add_le
/-- info: 'TopComb.coveringDim_image_exceptionalSet_diff_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_image_exceptionalSet_diff_add_le

#check TopComb.IsFiniteUnionPreconnected
/-- info: 'TopComb.IsFiniteUnionPreconnected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFiniteUnionPreconnected

#check TopComb.isFiniteUnionPreconnected_of_isPreconnected
/-- info: 'TopComb.isFiniteUnionPreconnected_of_isPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteUnionPreconnected_of_isPreconnected

#check TopComb.IsFiniteUnionPreconnected.iUnion
/-- info: 'TopComb.IsFiniteUnionPreconnected.iUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFiniteUnionPreconnected.iUnion

#check TopComb.IsFiniteUnionPreconnected.biUnion
/-- info: 'TopComb.IsFiniteUnionPreconnected.biUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFiniteUnionPreconnected.biUnion

#check TopComb.IsFiniteUnionPreconnected.union
/-- info: 'TopComb.IsFiniteUnionPreconnected.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFiniteUnionPreconnected.union

#check TopComb.IsFiniteUnionPreconnected.image
/-- info: 'TopComb.IsFiniteUnionPreconnected.image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFiniteUnionPreconnected.image

#check TopComb.IsFiniteUnionPreconnected.prod
/-- info: 'TopComb.IsFiniteUnionPreconnected.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFiniteUnionPreconnected.prod

#check TopComb.isFiniteUnionPreconnected_of_subsingleton
/-- info: 'TopComb.isFiniteUnionPreconnected_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteUnionPreconnected_of_subsingleton

#check TopComb.isFiniteUnionPreconnected_univ
/-- info: 'TopComb.isFiniteUnionPreconnected_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteUnionPreconnected_univ

#check TopComb.IsFiniteUnionPreconnected.finite_connectedComponents
/-- info: 'TopComb.IsFiniteUnionPreconnected.finite_connectedComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsFiniteUnionPreconnected.finite_connectedComponents

#check TopComb.IsLinearSliceOfDim.isFiniteUnionPreconnected
/-- info: 'TopComb.IsLinearSliceOfDim.isFiniteUnionPreconnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLinearSliceOfDim.isFiniteUnionPreconnected

#check TopComb.isFiniteUnionPreconnected_orthogonal
/-- info: 'TopComb.isFiniteUnionPreconnected_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isFiniteUnionPreconnected_orthogonal

#check TopComb.IsLocallySmooth.exists_finite_connectedComponents
/-- info: 'TopComb.IsLocallySmooth.exists_finite_connectedComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.exists_finite_connectedComponents
