import TopComb.PolytopeTverberg.Affine.PolytopalTheorem

/-! *The affine Tverberg theorem revisited* (arXiv:2609.12483): Theorems 1.1 and 2.1 and Lemma 3.3
in the polytopal case, Lemma 7.1, joins and deleted joins of polytopes, the topological core and the
claims of Section 5: public statements and their transitive axioms. The theorems
`exists_disjoint_proper_faces` and `zero_mem_image_deletedJoin` have no cited theorem and no lemma
as a hypothesis. In the intermediate statements `zero_mem_image_of_isIso_fibres`,
`zero_mem_image_deletedJoin_of_isIso_fibres` and `zero_mem_image_deletedJoin_of_acyclic` the
conclusions of Lemmas 3.2 and 3.3 are assumptions, and in `exists_disjoint_proper_faces_of_zero_mem`
the statement of Theorem 2.1 is an assumption. -/

#check TopComb.PolytopeTverberg.exists_disjoint_proper_faces
/--
info: 'TopComb.PolytopeTverberg.exists_disjoint_proper_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_disjoint_proper_faces

#check TopComb.PolytopeTverberg.zero_mem_image_deletedJoin
/--
info: 'TopComb.PolytopeTverberg.zero_mem_image_deletedJoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.zero_mem_image_deletedJoin

#check TopComb.PolytopeTverberg.isIso_pointCohomologyMap_fibre_contactSpace
/--
info: 'TopComb.PolytopeTverberg.isIso_pointCohomologyMap_fibre_contactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.isIso_pointCohomologyMap_fibre_contactSpace

#check TopComb.PolytopeTverberg.IsBadVertexTriangulation.exists_acyclic_space_eq
/--
info: 'TopComb.PolytopeTverberg.IsBadVertexTriangulation.exists_acyclic_space_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.IsBadVertexTriangulation.exists_acyclic_space_eq

#check TopComb.CellShelling.IsShelling.isAcyclicBelow_of_append
/--
info: 'TopComb.CellShelling.IsShelling.isAcyclicBelow_of_append' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellShelling.IsShelling.isAcyclicBelow_of_append

#check TopComb.CellShelling.IsShellable.isAcyclicBelow_iSup
/--
info: 'TopComb.CellShelling.IsShellable.isAcyclicBelow_iSup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.CellShelling.IsShellable.isAcyclicBelow_iSup

#check TopComb.GeometricPolyhedralComplex.isPureOfDim_of_convex
/--
info: 'TopComb.GeometricPolyhedralComplex.isPureOfDim_of_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GeometricPolyhedralComplex.isPureOfDim_of_convex

#check TopComb.PolytopeTverberg.mem_cells_fibreMaxComplex
/--
info: 'TopComb.PolytopeTverberg.mem_cells_fibreMaxComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.mem_cells_fibreMaxComplex

#check TopComb.PolytopeTverberg.isShellable_fibreMaxComplex
/--
info: 'TopComb.PolytopeTverberg.isShellable_fibreMaxComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.isShellable_fibreMaxComplex

#check TopComb.PolytopeTverberg.affineDim_eq_of_maximal_fibreMaxComplex
/--
info: 'TopComb.PolytopeTverberg.affineDim_eq_of_maximal_fibreMaxComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.affineDim_eq_of_maximal_fibreMaxComplex

#check TopComb.PolytopeTverberg.isFace_maxFace
/--
info: 'TopComb.PolytopeTverberg.isFace_maxFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.isFace_maxFace

#check TopComb.PolytopeTverberg.image_maxFace
/--
info: 'TopComb.PolytopeTverberg.image_maxFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.image_maxFace

#check TopComb.PolytopeTverberg.fibreMaxSet_eq_iUnion_maxFace
/--
info: 'TopComb.PolytopeTverberg.fibreMaxSet_eq_iUnion_maxFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.fibreMaxSet_eq_iUnion_maxFace

#check TopComb.Cech.subsingleton_cohomology_of_isIso_pointCohomologyMap
/--
info: 'TopComb.Cech.subsingleton_cohomology_of_isIso_pointCohomologyMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_cohomology_of_isIso_pointCohomologyMap

#check TopComb.Cech.isIso_pointCohomologyMap_of_contractibleSpace
/--
info: 'TopComb.Cech.isIso_pointCohomologyMap_of_contractibleSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_pointCohomologyMap_of_contractibleSpace

#check TopComb.Cech.isIso_pointCohomologyMap_of_homeo
/--
info: 'TopComb.Cech.isIso_pointCohomologyMap_of_homeo' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isIso_pointCohomologyMap_of_homeo

#check TopComb.PolytopeTverberg.mem_joinHull_iff_exists
/--
info: 'TopComb.PolytopeTverberg.mem_joinHull_iff_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.mem_joinHull_iff_exists

#check TopComb.PolytopeTverberg.isPolytope_joinHull
/--
info: 'TopComb.PolytopeTverberg.isPolytope_joinHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.isPolytope_joinHull

#check TopComb.PolytopeTverberg.isFace_joinHull_iff
/--
info: 'TopComb.PolytopeTverberg.isFace_joinHull_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.isFace_joinHull_iff

#check TopComb.PolytopeTverberg.joinHullFaceOrderIso
/--
info: 'TopComb.PolytopeTverberg.joinHullFaceOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.joinHullFaceOrderIso

#check TopComb.PolytopeTverberg.isFaceFamily_faces
/--
info: 'TopComb.PolytopeTverberg.isFaceFamily_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.isFaceFamily_faces

#check TopComb.PolytopeTverberg.isFaceFamily_insert_cells
/--
info: 'TopComb.PolytopeTverberg.isFaceFamily_insert_cells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.isFaceFamily_insert_cells

#check TopComb.PolytopeTverberg.IsFaceFamily.deletedJoinFaces
/--
info: 'TopComb.PolytopeTverberg.IsFaceFamily.deletedJoinFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.IsFaceFamily.deletedJoinFaces

#check TopComb.PolytopeTverberg.affineDim_joinPower
/--
info: 'TopComb.PolytopeTverberg.affineDim_joinPower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.affineDim_joinPower

#check TopComb.PolytopeTverberg.projDim_joinHull
/--
info: 'TopComb.PolytopeTverberg.projDim_joinHull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.projDim_joinHull

#check TopComb.PolytopeTverberg.projDim_joinHull_simplices
/--
info: 'TopComb.PolytopeTverberg.projDim_joinHull_simplices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.projDim_joinHull_simplices

#check TopComb.PolytopeTverberg.projDim_joinPower
/--
info: 'TopComb.PolytopeTverberg.projDim_joinPower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.projDim_joinPower

#check TopComb.PolytopeTverberg.sum_tensorTestMap
/--
info: 'TopComb.PolytopeTverberg.sum_tensorTestMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.sum_tensorTestMap

#check TopComb.PolytopeTverberg.exists_tensorTestVectors
/--
info: 'TopComb.PolytopeTverberg.exists_tensorTestVectors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_tensorTestVectors

#check TopComb.PolytopeTverberg.exists_disjoint_faces_of_zero_mem
/--
info: 'TopComb.PolytopeTverberg.exists_disjoint_faces_of_zero_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_disjoint_faces_of_zero_mem

#check TopComb.PolytopeTverberg.exists_nondegenerate_map
/--
info: 'TopComb.PolytopeTverberg.exists_nondegenerate_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_nondegenerate_map

#check TopComb.PolytopeTverberg.exists_disjoint_proper_faces_of_zero_mem
/--
info: 'TopComb.PolytopeTverberg.exists_disjoint_proper_faces_of_zero_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_disjoint_proper_faces_of_zero_mem

#check TopComb.PolytopeTverberg.contractibleSpace_halfSphere
/--
info: 'TopComb.PolytopeTverberg.contractibleSpace_halfSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.contractibleSpace_halfSphere

#check TopComb.PolytopeTverberg.bijective_cohomology_incidenceSpace
/--
info: 'TopComb.PolytopeTverberg.bijective_cohomology_incidenceSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.bijective_cohomology_incidenceSpace

#check TopComb.PolytopeTverberg.zero_mem_image_of_isIso_fibres
/--
info: 'TopComb.PolytopeTverberg.zero_mem_image_of_isIso_fibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.zero_mem_image_of_isIso_fibres

#check TopComb.PolytopeTverberg.isGreatest_fibreMax
/--
info: 'TopComb.PolytopeTverberg.isGreatest_fibreMax' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.isGreatest_fibreMax

#check TopComb.PolytopeTverberg.concaveOn_fibreMax
/--
info: 'TopComb.PolytopeTverberg.concaveOn_fibreMax' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.concaveOn_fibreMax

#check TopComb.PolytopeTverberg.continuousOn_fibreMax
/--
info: 'TopComb.PolytopeTverberg.continuousOn_fibreMax' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.continuousOn_fibreMax

#check TopComb.PolytopeTverberg.fibreMaxSet_eq_preimage
/--
info: 'TopComb.PolytopeTverberg.fibreMaxSet_eq_preimage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.fibreMaxSet_eq_preimage

#check TopComb.PolytopeTverberg.fibreMaxSet_eq_iUnion_isUpperFace
/--
info: 'TopComb.PolytopeTverberg.fibreMaxSet_eq_iUnion_isUpperFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.fibreMaxSet_eq_iUnion_isUpperFace

#check TopComb.PolytopeTverberg.fibreMaxSet_eq_iUnion_hasMajorant
/--
info: 'TopComb.PolytopeTverberg.fibreMaxSet_eq_iUnion_hasMajorant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.fibreMaxSet_eq_iUnion_hasMajorant

#check TopComb.PolytopeTverberg.isClosed_setOf_hasMajorant
/--
info: 'TopComb.PolytopeTverberg.isClosed_setOf_hasMajorant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.isClosed_setOf_hasMajorant

#check TopComb.PolytopeTverberg.affineDim_liftedImage
/--
info: 'TopComb.PolytopeTverberg.affineDim_liftedImage' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.affineDim_liftedImage

#check TopComb.PolytopeTverberg.affineDim_liftedImage_joinPower
/--
info: 'TopComb.PolytopeTverberg.affineDim_liftedImage_joinPower' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.affineDim_liftedImage_joinPower

#check TopComb.PolytopeTverberg.fibre_contactSpace_eq_iUnion
/--
info: 'TopComb.PolytopeTverberg.fibre_contactSpace_eq_iUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.fibre_contactSpace_eq_iUnion

#check TopComb.PolytopeTverberg.nonempty_fibre_contactSpace
/--
info: 'TopComb.PolytopeTverberg.nonempty_fibre_contactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.nonempty_fibre_contactSpace

#check TopComb.PolytopeTverberg.isClosed_contactSpace
/--
info: 'TopComb.PolytopeTverberg.isClosed_contactSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.isClosed_contactSpace

#check TopComb.PolytopeTverberg.contactSpace_subset_incidenceSpace
/--
info: 'TopComb.PolytopeTverberg.contactSpace_subset_incidenceSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.contactSpace_subset_incidenceSpace

#check TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_of_isIso_fibres
/--
info: 'TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_of_isIso_fibres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_of_isIso_fibres

#check TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_of_acyclic
/--
info: 'TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_of_acyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_of_acyclic
