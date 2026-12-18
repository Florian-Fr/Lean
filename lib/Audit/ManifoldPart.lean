module

import TopComb.TransformationGroups.ManifoldPart

/-! # Axiom audit of the library: the manifold part of the orbit space

Prints the results of `TopComb.TransformationGroups.ConeModels` (open cones on a point, an arc and
a circle as manifolds with boundary), `TopComb.TransformationGroups.LinearOrbitSpace` (orbit spaces
of orthogonal representations in low codimension) and `TopComb.TransformationGroups.ManifoldPart`
(Lemmas IV.4.1, IV.4.2 and Theorem IV.4.3 of Bredon's *Introduction to Compact Transformation
Groups*) and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/ManifoldPart.lean`. -/

#check TopComb.isManifoldWithBoundaryOfDim_of_forall_exists_isOpen
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_of_forall_exists_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_of_forall_exists_isOpen

#check TopComb.isManifoldWithBoundaryOfDim_of_forall_mem_exists_isOpen
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_of_forall_mem_exists_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_of_forall_mem_exists_isOpen

#check TopComb.isManifoldWithBoundaryOfDim_of_forall_isOpenEmbedding
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_of_forall_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_of_forall_isOpenEmbedding

#check TopComb.isManifoldWithBoundaryOfDim_euclideanHalfSpace
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_euclideanHalfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_euclideanHalfSpace

#check TopComb.updateZero
/-- info: 'TopComb.updateZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.updateZero

#check TopComb.updateZero_apply_zero
/-- info: 'TopComb.updateZero_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.updateZero_apply_zero

#check TopComb.updateZero_updateZero
/-- info: 'TopComb.updateZero_updateZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.updateZero_updateZero

#check TopComb.continuous_updateZero
/-- info: 'TopComb.continuous_updateZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_updateZero

#check TopComb.exp_pos_updateZero
/-- info: 'TopComb.exp_pos_updateZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exp_pos_updateZero

#check TopComb.toOpenHalfSpace
/-- info: 'TopComb.toOpenHalfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toOpenHalfSpace

#check TopComb.homeomorphOpenHalfSpace
/-- info: 'TopComb.homeomorphOpenHalfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homeomorphOpenHalfSpace

#check TopComb.isManifoldWithBoundaryOfDim_euclideanSpace
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_euclideanSpace

#check TopComb.euclideanAppend
/-- info: 'TopComb.euclideanAppend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.euclideanAppend

#check TopComb.euclideanAppend_apply_zero
/-- info: 'TopComb.euclideanAppend_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.euclideanAppend_apply_zero

#check TopComb.euclideanHalfSpaceAppend
/-- info: 'TopComb.euclideanHalfSpaceAppend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.euclideanHalfSpaceAppend

#check TopComb.IsManifoldWithBoundaryOfDim.prod_euclideanSpace
/-- info: 'TopComb.IsManifoldWithBoundaryOfDim.prod_euclideanSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsManifoldWithBoundaryOfDim.prod_euclideanSpace

#check TopComb.OpenCone.map
/-- info: 'TopComb.OpenCone.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.map

#check TopComb.OpenCone.map_mk
/-- info: 'TopComb.OpenCone.map_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.map_mk

#check TopComb.OpenCone.continuous_map
/-- info: 'TopComb.OpenCone.continuous_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.continuous_map

#check TopComb.OpenCone.congr
/-- info: 'TopComb.OpenCone.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.congr

#check TopComb.OpenCone.congr_mk
/-- info: 'TopComb.OpenCone.congr_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.congr_mk

#check TopComb.OpenCone.isOpenEmbedding_mk_exp
/-- info: 'TopComb.OpenCone.isOpenEmbedding_mk_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.isOpenEmbedding_mk_exp

#check TopComb.OpenCone.homeomorphNNRealOfSubsingleton
/-- info: 'TopComb.OpenCone.homeomorphNNRealOfSubsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.homeomorphNNRealOfSubsingleton

#check TopComb.OpenCone.isHomeomorph_of_radius
/-- info: 'TopComb.OpenCone.isHomeomorph_of_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.isHomeomorph_of_radius

#check TopComb.nnrealHomeomorphEuclideanHalfSpace
/-- info: 'TopComb.nnrealHomeomorphEuclideanHalfSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nnrealHomeomorphEuclideanHalfSpace

#check TopComb.isManifoldWithBoundaryOfDim_openCone_of_subsingleton
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_openCone_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_openCone_of_subsingleton

#check TopComb.OpenCone.circleToComplex
/-- info: 'TopComb.OpenCone.circleToComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.circleToComplex

#check TopComb.OpenCone.circleToComplex_mk
/-- info: 'TopComb.OpenCone.circleToComplex_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.circleToComplex_mk

#check TopComb.OpenCone.isHomeomorph_circleToComplex
/-- info: 'TopComb.OpenCone.isHomeomorph_circleToComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.isHomeomorph_circleToComplex

#check TopComb.OpenCone.circleHomeomorph
/-- info: 'TopComb.OpenCone.circleHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.circleHomeomorph

#check TopComb.isManifoldWithBoundaryOfDim_openCone_of_homeomorph_circle
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_openCone_of_homeomorph_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_openCone_of_homeomorph_circle

#check TopComb.arcConePoint
/-- info: 'TopComb.arcConePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arcConePoint

#check TopComb.arcConePoint_zero
/-- info: 'TopComb.arcConePoint_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arcConePoint_zero

#check TopComb.arcConePoint_one
/-- info: 'TopComb.arcConePoint_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.arcConePoint_one

#check TopComb.OpenCone.arcToHalfPlane
/-- info: 'TopComb.OpenCone.arcToHalfPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.arcToHalfPlane

#check TopComb.sqrt_arcConePoint
/-- info: 'TopComb.sqrt_arcConePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sqrt_arcConePoint

#check TopComb.OpenCone.isHomeomorph_arcToHalfPlane
/-- info: 'TopComb.OpenCone.isHomeomorph_arcToHalfPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.isHomeomorph_arcToHalfPlane

#check TopComb.OpenCone.arcHomeomorph
/-- info: 'TopComb.OpenCone.arcHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.OpenCone.arcHomeomorph

#check TopComb.isManifoldWithBoundaryOfDim_openCone_of_homeomorph_icc
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_openCone_of_homeomorph_icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_openCone_of_homeomorph_icc

#check TopComb.isOpen_setOf_isLocallyEuclideanAt
/-- info: 'TopComb.isOpen_setOf_isLocallyEuclideanAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpen_setOf_isLocallyEuclideanAt

#check TopComb.dense_isLocallyEuclideanAt_of_isOpenEmbedding
/-- info: 'TopComb.dense_isLocallyEuclideanAt_of_isOpenEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dense_isLocallyEuclideanAt_of_isOpenEmbedding

#check TopComb.IsLocallyEuclideanAt.isOpen_singleton
/-- info: 'TopComb.IsLocallyEuclideanAt.isOpen_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyEuclideanAt.isOpen_singleton

#check TopComb.IsLocallyEuclideanAt.toConnectedComponentIn
/-- info: 'TopComb.IsLocallyEuclideanAt.toConnectedComponentIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallyEuclideanAt.toConnectedComponentIn

#check TopComb.coveringDim_connectedComponentIn_eq
/-- info: 'TopComb.coveringDim_connectedComponentIn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_connectedComponentIn_eq

#check TopComb.homeomorphOrbitRelQuotientOfTrivial
/-- info: 'TopComb.homeomorphOrbitRelQuotientOfTrivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.homeomorphOrbitRelQuotientOfTrivial

#check TopComb.IsSlice.exists_isOpenEmbedding_orbitSpace
/-- info: 'TopComb.IsSlice.exists_isOpenEmbedding_orbitSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.exists_isOpenEmbedding_orbitSpace

#check TopComb.isLocallyEuclideanAt_mk_of_isPrincipalOrbit
/-- info: 'TopComb.isLocallyEuclideanAt_mk_of_isPrincipalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isLocallyEuclideanAt_mk_of_isPrincipalOrbit

#check TopComb.dense_isLocallyEuclideanAt_of_isOpenEmbedding_prod
/-- info: 'TopComb.dense_isLocallyEuclideanAt_of_isOpenEmbedding_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dense_isLocallyEuclideanAt_of_isOpenEmbedding_prod

#check TopComb.isOpenEmbedding_orthogonal_ray
/-- info: 'TopComb.isOpenEmbedding_orthogonal_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isOpenEmbedding_orthogonal_ray

#check TopComb.eq_zero_of_isLocallyEuclideanAt_zero_orthogonal
/-- info: 'TopComb.eq_zero_of_isLocallyEuclideanAt_zero_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_zero_of_isLocallyEuclideanAt_zero_orthogonal

#check TopComb.dense_isPrincipalOrbit_orthogonalSphere
/-- info: 'TopComb.dense_isPrincipalOrbit_orthogonalSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dense_isPrincipalOrbit_orthogonalSphere

#check TopComb.isManifoldWithBoundaryOfDim_orthogonal_zero
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_orthogonal_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_orthogonal_zero

#check TopComb.orthogonalFixedComplRep
/-- info: 'TopComb.orthogonalFixedComplRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalFixedComplRep

#check TopComb.continuous_orthogonalFixedComplRep
/-- info: 'TopComb.continuous_orthogonalFixedComplRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_orthogonalFixedComplRep

#check TopComb.orthogonalFixedSplit
/-- info: 'TopComb.orthogonalFixedSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalFixedSplit

#check TopComb.orthogonalFixedSplit_apply
/-- info: 'TopComb.orthogonalFixedSplit_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalFixedSplit_apply

#check TopComb.orthogonalOp_orthogonalFixedSplit
/-- info: 'TopComb.orthogonalOp_orthogonalFixedSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalOp_orthogonalFixedSplit

#check TopComb.orthogonalFixedHomeomorph
/-- info: 'TopComb.orthogonalFixedHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonalFixedHomeomorph

#check TopComb.dense_isLocallyEuclideanAt_orbitSpace
/-- info: 'TopComb.dense_isLocallyEuclideanAt_orbitSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dense_isLocallyEuclideanAt_orbitSpace

#check TopComb.IsLocallySmooth.exists_isOpenEmbedding_orbitSpace
/-- info: 'TopComb.IsLocallySmooth.exists_isOpenEmbedding_orbitSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsLocallySmooth.exists_isOpenEmbedding_orbitSpace

#check TopComb.discreteTopology_orbitSpace_of_dense
/-- info: 'TopComb.discreteTopology_orbitSpace_of_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.discreteTopology_orbitSpace_of_dense

#check TopComb.isManifoldWithBoundaryOfDim_orbitSpace_of_dense_one
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_orbitSpace_of_dense_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_orbitSpace_of_dense_one

#check TopComb.isManifoldWithBoundaryOfDim_orthogonal_one
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_orthogonal_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_orthogonal_one

#check TopComb.isManifoldWithBoundaryOfDim_orthogonal_of_le
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_orthogonal_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_orthogonal_of_le

#check TopComb.natCast_le_add_one_of_not_add_le
/-- info: 'TopComb.natCast_le_add_one_of_not_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCast_le_add_one_of_not_add_le

#check TopComb.natCast_le_add_one_of_le_add_add
/-- info: 'TopComb.natCast_le_add_one_of_le_add_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.natCast_le_add_one_of_le_add_add

#check TopComb.lowDimComponents
/-- info: 'TopComb.lowDimComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.lowDimComponents

#check TopComb.mk_mem_lowDimComponents_iff
/-- info: 'TopComb.mk_mem_lowDimComponents_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_lowDimComponents_iff

#check TopComb.coveringDim_connectedComponentIn_quotientPointsOfType
/-- info: 'TopComb.coveringDim_connectedComponentIn_quotientPointsOfType' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_connectedComponentIn_quotientPointsOfType

#check TopComb.isClosed_lowDimComponents
/-- info: 'TopComb.isClosed_lowDimComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_lowDimComponents

#check TopComb.coveringDim_lowDimComponents_add_le
/-- info: 'TopComb.coveringDim_lowDimComponents_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coveringDim_lowDimComponents_add_le

#check TopComb.exists_isOpen_isManifoldWithBoundaryOfDim_orbitSpace
/-- info: 'TopComb.exists_isOpen_isManifoldWithBoundaryOfDim_orbitSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isOpen_isManifoldWithBoundaryOfDim_orbitSpace

#check TopComb.isManifoldWithBoundaryOfDim_orbitSpace_of_dense
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_orbitSpace_of_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_orbitSpace_of_dense

#check TopComb.isManifoldWithBoundaryOfDim_compl_lowDimComponents
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_compl_lowDimComponents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_compl_lowDimComponents
