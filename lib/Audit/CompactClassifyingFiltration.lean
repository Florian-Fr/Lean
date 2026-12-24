module

import TopComb.CompactClassifyingFiltration.BorelBaseThom
import TopComb.CompactClassifyingFiltration.FreeComplex

/-!
# Axiom audit for free complexes and Borel constructions of compact Lie groups

Free contractible complexes with finite skeleta and the theorems of Leray–Hirsch and Thom over the
Borel construction of a base. Every guarded axiom list is contained in
`[propext, Classical.choice, Quot.sound]`.
-/

/-! ### `NullSpheres` -/

#check @TopComb.SpheresNull
/--
info: 'TopComb.SpheresNull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpheresNull

#check @TopComb.isEmpty_sphere_zero
/--
info: 'TopComb.isEmpty_sphere_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_sphere_zero

#check @TopComb.exists_homeomorph_cube_ball
/--
info: 'TopComb.exists_homeomorph_cube_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_cube_ball

#check @TopComb.cubeSphereHomeomorph
/--
info: 'TopComb.cubeSphereHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubeSphereHomeomorph

#check @TopComb.SpheresNull.zero_iff
/--
info: 'TopComb.SpheresNull.zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpheresNull.zero_iff

#check @TopComb.SpheresNull.nullhomotopic_of_homeomorph
/--
info: 'TopComb.SpheresNull.nullhomotopic_of_homeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpheresNull.nullhomotopic_of_homeomorph

#check @TopComb.SpheresNull.nullhomotopic_euclidean
/--
info: 'TopComb.SpheresNull.nullhomotopic_euclidean' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpheresNull.nullhomotopic_euclidean

#check @TopComb.SpheresNull.exists_extension
/--
info: 'TopComb.SpheresNull.exists_extension' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpheresNull.exists_extension

#check @TopComb.SpheresNull.hasDiskLifting
/--
info: 'TopComb.SpheresNull.hasDiskLifting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpheresNull.hasDiskLifting

#check @TopComb.SpheresNull.of_hasDiskLifting
/--
info: 'TopComb.SpheresNull.of_hasDiskLifting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpheresNull.of_hasDiskLifting

#check @TopComb.SpheresNull.of_subsingleton_homotopyGroup
/--
info: 'TopComb.SpheresNull.of_subsingleton_homotopyGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpheresNull.of_subsingleton_homotopyGroup

#check @TopComb.cubeSuccBox
/--
info: 'TopComb.cubeSuccBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubeSuccBox

#check @TopComb.isClosed_cubeSuccBox
/--
info: 'TopComb.isClosed_cubeSuccBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosed_cubeSuccBox

#check @TopComb.cubeSuccBox_subset
/--
info: 'TopComb.cubeSuccBox_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubeSuccBox_subset

#check @TopComb.exists_glue_cubeSuccBoundary
/--
info: 'TopComb.exists_glue_cubeSuccBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_glue_cubeSuccBoundary

#check @TopComb.exists_homotopic_cubeSuccBoundary
/--
info: 'TopComb.exists_homotopic_cubeSuccBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homotopic_cubeSuccBoundary

#check @TopComb.cubeSuccBoxContraction
/--
info: 'TopComb.cubeSuccBoxContraction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubeSuccBoxContraction

#check @TopComb.cubeSuccBoxContraction_zero
/--
info: 'TopComb.cubeSuccBoxContraction_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubeSuccBoxContraction_zero

#check @TopComb.cubeSuccBoxContraction_one
/--
info: 'TopComb.cubeSuccBoxContraction_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubeSuccBoxContraction_one

#check @TopComb.IsNConnectedPair.exists_homotopic_mem
/--
info: 'TopComb.IsNConnectedPair.exists_homotopic_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsNConnectedPair.exists_homotopic_mem

#check @TopComb.cubeSuccBoundaryHomeomorph
/--
info: 'TopComb.cubeSuccBoundaryHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cubeSuccBoundaryHomeomorph

#check @TopComb.SpheresNull.of_isNConnectedPair
/--
info: 'TopComb.SpheresNull.of_isNConnectedPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpheresNull.of_isNConnectedPair

/-! ### `SimplexUnionExtension` -/

#check @TopComb.simplexFaceBoundary
/--
info: 'TopComb.simplexFaceBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexFaceBoundary

#check @TopComb.exists_homeomorph_simplexFace
/--
info: 'TopComb.exists_homeomorph_simplexFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_homeomorph_simplexFace

#check @TopComb.simplexBoundaryMap
/--
info: 'TopComb.simplexBoundaryMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexBoundaryMap

#check @TopComb.exists_extension_simplexFace_of_nullhomotopic
/--
info: 'TopComb.exists_extension_simplexFace_of_nullhomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_simplexFace_of_nullhomotopic

#check @TopComb.exists_extension_insert
/--
info: 'TopComb.exists_extension_insert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_insert

#check @TopComb.exists_extension_simplexUnion
/--
info: 'TopComb.exists_extension_simplexUnion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_simplexUnion

#check @TopComb.coneComplex
/--
info: 'TopComb.coneComplex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneComplex

#check @TopComb.card_eraseNone_add_one
/--
info: 'TopComb.card_eraseNone_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_eraseNone_add_one

#check @TopComb.coneComplex_face
/--
info: 'TopComb.coneComplex_face' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.coneComplex_face

#check @TopComb.conePoint
/--
info: 'TopComb.conePoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conePoint

#check @TopComb.continuous_conePoint
/--
info: 'TopComb.continuous_conePoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_conePoint

#check @TopComb.conePoint_mem
/--
info: 'TopComb.conePoint_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.conePoint_mem

#check @TopComb.comp_some_mem_simplexFace
/--
info: 'TopComb.comp_some_mem_simplexFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.comp_some_mem_simplexFace

#check @TopComb.exists_finite_obstruction_nullhomotopic
/--
info: 'TopComb.exists_finite_obstruction_nullhomotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_finite_obstruction_nullhomotopic

#check @TopComb.nullhomotopic_of_spheresNull
/--
info: 'TopComb.nullhomotopic_of_spheresNull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nullhomotopic_of_spheresNull

/-! ### `PolyhedralApproximation` -/

#check @TopComb.IsENR.exists_polyhedral_approximation
/--
info: 'TopComb.IsENR.exists_polyhedral_approximation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.exists_polyhedral_approximation

#check @TopComb.SpheresNull.nullhomotopic_of_isENR
/--
info: 'TopComb.SpheresNull.nullhomotopic_of_isENR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpheresNull.nullhomotopic_of_isENR

#check @TopComb.IsENR.exists_finite_spheres
/--
info: 'TopComb.IsENR.exists_finite_spheres' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsENR.exists_finite_spheres

/-! ### `FreeContraction` -/

#check @TopComb.isENR_cubeSphere
/--
info: 'TopComb.isENR_cubeSphere' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isENR_cubeSphere

#check @TopComb.MapsFromGroup
/--
info: 'TopComb.MapsFromGroup' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapsFromGroup

#check @TopComb.MapsFromGroup.eval
/--
info: 'TopComb.MapsFromGroup.eval' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapsFromGroup.eval

#check @TopComb.MapsFromGroup.continuous_eval
/--
info: 'TopComb.MapsFromGroup.continuous_eval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapsFromGroup.continuous_eval

#check @TopComb.MapsFromGroup.curry
/--
info: 'TopComb.MapsFromGroup.curry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapsFromGroup.curry

#check @TopComb.MapsFromGroup.eval_curry
/--
info: 'TopComb.MapsFromGroup.eval_curry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapsFromGroup.eval_curry

#check @TopComb.MapsFromGroup.ext
/--
info: 'TopComb.MapsFromGroup.ext' depends on axioms: [Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapsFromGroup.ext

#check @TopComb.SpheresNull.mapsFromGroup
/--
info: 'TopComb.SpheresNull.mapsFromGroup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SpheresNull.mapsFromGroup

#check @TopComb.MapsFromGroup.eval_smul
/--
info: 'TopComb.MapsFromGroup.eval_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MapsFromGroup.eval_smul

#check @TopComb.RelGCWComplex.exists_extend_of_free_of_spheresNull
/--
info: 'TopComb.RelGCWComplex.exists_extend_of_free_of_spheresNull' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_extend_of_free_of_spheresNull

#check @TopComb.RelGCWComplex.exists_extend_nonequivariant
/--
info: 'TopComb.RelGCWComplex.exists_extend_nonequivariant' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelGCWComplex.exists_extend_nonequivariant

#check @TopComb.GCWComplex.contractibleSpace_of_free
/--
info: 'TopComb.GCWComplex.contractibleSpace_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCWComplex.contractibleSpace_of_free

/-! ### `FreeStages` -/

#check @TopComb.GCellAttachment.compactSpace_of_finite
/--
info: 'TopComb.GCellAttachment.compactSpace_of_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCellAttachment.compactSpace_of_finite

#check @TopComb.FreeStage.exists_attach
/--
info: 'TopComb.FreeStage.exists_attach' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeStage.exists_attach

#check @TopComb.FreeStage.exists_next
/--
info: 'TopComb.FreeStage.exists_next' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeStage.exists_next

#check @TopComb.FreeStage.nonempty_zero
/--
info: 'TopComb.FreeStage.nonempty_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FreeStage.nonempty_zero

/-! ### `FreeComplex` -/

#check @TopComb.SequentialUnion.continuousSMul_of_locallyCompact
/--
info: 'TopComb.SequentialUnion.continuousSMul_of_locallyCompact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SequentialUnion.continuousSMul_of_locallyCompact

#check @TopComb.exists_contractible_free_complex_lie
/--
info: 'TopComb.exists_contractible_free_complex_lie' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_contractible_free_complex_lie

#check @TopComb.GCWComplex.isFamilyClassifying_of_free
/--
info: 'TopComb.GCWComplex.isFamilyClassifying_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GCWComplex.isFamilyClassifying_of_free

/-! ### `SimplexDecomposition` -/

#check @TopComb.IsSimplexDecomposition
/--
info: 'TopComb.IsSimplexDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSimplexDecomposition

#check @TopComb.IsSimplexDecomposition.exists_glue
/--
info: 'TopComb.IsSimplexDecomposition.exists_glue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSimplexDecomposition.exists_glue

#check @TopComb.IsSimplexDecomposition.eq_of_comp_eq
/--
info: 'TopComb.IsSimplexDecomposition.eq_of_comp_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSimplexDecomposition.eq_of_comp_eq

#check @TopComb.IsSimplexDecomposition.vanishesOn
/--
info: 'TopComb.IsSimplexDecomposition.vanishesOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSimplexDecomposition.vanishesOn

#check @TopComb.IsSimplexDecomposition.isRelCobd
/--
info: 'TopComb.IsSimplexDecomposition.isRelCobd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSimplexDecomposition.isRelCobd

#check @TopComb.IsSimplexDecomposition.simplexCobd_eq_zero
/--
info: 'TopComb.IsSimplexDecomposition.simplexCobd_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSimplexDecomposition.simplexCobd_eq_zero

#check @TopComb.IsSimplexDecomposition.pairClass_eq_zero
/--
info: 'TopComb.IsSimplexDecomposition.pairClass_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSimplexDecomposition.pairClass_eq_zero

#check @TopComb.IsSimplexDecomposition.exists_pairClass
/--
info: 'TopComb.IsSimplexDecomposition.exists_pairClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSimplexDecomposition.exists_pairClass

#check @TopComb.IsClassOfValues.map
/--
info: 'TopComb.IsClassOfValues.map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClassOfValues.map

#check @TopComb.IsClassOfValues.eq
/--
info: 'TopComb.IsClassOfValues.eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsClassOfValues.eq

#check @TopComb.IsSimplexDecomposition.class_eq_zero
/--
info: 'TopComb.IsSimplexDecomposition.class_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSimplexDecomposition.class_eq_zero

#check @TopComb.IsSimplexDecomposition.exists_class
/--
info: 'TopComb.IsSimplexDecomposition.exists_class' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSimplexDecomposition.exists_class

#check @TopComb.bijective_pairLerayHirsch_of_decomposition
/--
info: 'TopComb.bijective_pairLerayHirsch_of_decomposition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.bijective_pairLerayHirsch_of_decomposition

/-! ### `BorelBaseCharts` -/

#check @TopComb.joined_smul
/--
info: 'TopComb.joined_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.joined_smul

#check @TopComb.exists_singular_edge
/--
info: 'TopComb.exists_singular_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_singular_edge

#check @TopComb.JoinBorel.sndProj
/--
info: 'TopComb.JoinBorel.sndProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.sndProj

#check @TopComb.JoinBorel.prodSub
/--
info: 'TopComb.JoinBorel.prodSub' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.prodSub

#check @TopComb.JoinBorel.mem_prodSub
/--
info: 'TopComb.JoinBorel.mem_prodSub' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.mem_prodSub

#check @TopComb.JoinBorel.baseBorelMap
/--
info: 'TopComb.JoinBorel.baseBorelMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.baseBorelMap

#check @TopComb.JoinBorel.baseBorelMap_mem
/--
info: 'TopComb.JoinBorel.baseBorelMap_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.baseBorelMap_mem

#check @TopComb.JoinBorel.quotientHom
/--
info: 'TopComb.JoinBorel.quotientHom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.quotientHom

#check @TopComb.JoinBorel.baseChart
/--
info: 'TopComb.JoinBorel.baseChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.baseChart

#check @TopComb.JoinBorel.isPullback_baseChart
/--
info: 'TopComb.JoinBorel.isPullback_baseChart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isPullback_baseChart

#check @TopComb.JoinBorel.exists_valueClass_baseChart_eq
/--
info: 'TopComb.JoinBorel.exists_valueClass_baseChart_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_valueClass_baseChart_eq

#check @TopComb.JoinBorel.ComponentStabilizer
/--
info: 'TopComb.JoinBorel.ComponentStabilizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.ComponentStabilizer

#check @TopComb.JoinBorel.componentIncl
/--
info: 'TopComb.JoinBorel.componentIncl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.componentIncl

#check @TopComb.JoinBorel.baseChartSystem
/--
info: 'TopComb.JoinBorel.baseChartSystem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.baseChartSystem

#check @TopComb.JoinBorel.baseFiberAt
/--
info: 'TopComb.JoinBorel.baseFiberAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.baseFiberAt

#check @TopComb.JoinBorel.exists_isFibre_baseFiberAt
/--
info: 'TopComb.JoinBorel.exists_isFibre_baseFiberAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_isFibre_baseFiberAt

/-! ### `BorelBaseLerayHirsch` -/

#check @TopComb.JoinBorel.isSimplexDecomposition_induced
/--
info: 'TopComb.JoinBorel.isSimplexDecomposition_induced' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isSimplexDecomposition_induced

#check @TopComb.JoinBorel.componentOrbitSetoid
/--
info: 'TopComb.JoinBorel.componentOrbitSetoid' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.componentOrbitSetoid

#check @TopComb.JoinBorel.componentOrbitSub
/--
info: 'TopComb.JoinBorel.componentOrbitSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.componentOrbitSub

#check @TopComb.JoinBorel.exists_joined_componentOrbitSub
/--
info: 'TopComb.JoinBorel.exists_joined_componentOrbitSub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_joined_componentOrbitSub

#check @TopComb.JoinBorel.bijective_pairLerayHirsch_baseProjHom_of_joined
/--
info: 'TopComb.JoinBorel.bijective_pairLerayHirsch_baseProjHom_of_joined' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.bijective_pairLerayHirsch_baseProjHom_of_joined

#check @TopComb.JoinBorel.bijective_pairLerayHirsch_baseProjHom
/--
info: 'TopComb.JoinBorel.bijective_pairLerayHirsch_baseProjHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.bijective_pairLerayHirsch_baseProjHom

/-! ### `BorelBaseThom` -/

#check @TopComb.JoinBorel.bijective_pullbackCup_baseProjHom
/--
info: 'TopComb.JoinBorel.bijective_pullbackCup_baseProjHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.bijective_pullbackCup_baseProjHom

#check @TopComb.JoinBorel.basis_singleClass_nonzero
/--
info: 'TopComb.JoinBorel.basis_singleClass_nonzero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.basis_singleClass_nonzero

#check @TopComb.JoinBorel.nonzeroFiberAt
/--
info: 'TopComb.JoinBorel.nonzeroFiberAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.nonzeroFiberAt

#check @TopComb.JoinBorel.bijective_pullbackCup_nonzero
/--
info: 'TopComb.JoinBorel.bijective_pullbackCup_nonzero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.bijective_pullbackCup_nonzero

#check @TopComb.JoinBorel.exists_iso_nonzeroFiberAt
/--
info: 'TopComb.JoinBorel.exists_iso_nonzeroFiberAt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_iso_nonzeroFiberAt

#check @TopComb.JoinBorel.exists_generator_nonzero
/--
info: 'TopComb.JoinBorel.exists_generator_nonzero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_generator_nonzero

#check @TopComb.JoinBorel.discPairIncl
/--
info: 'TopComb.JoinBorel.discPairIncl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.discPairIncl

#check @TopComb.JoinBorel.exists_homotopyEquiv_unitSphere
/--
info: 'TopComb.JoinBorel.exists_homotopyEquiv_unitSphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_homotopyEquiv_unitSphere

#check @TopComb.JoinBorel.isIso_discPairIncl
/--
info: 'TopComb.JoinBorel.isIso_discPairIncl' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.isIso_discPairIncl

#check @TopComb.JoinBorel.discFiberAt
/--
info: 'TopComb.JoinBorel.discFiberAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.discFiberAt

#check @TopComb.JoinBorel.discFiberAt_comp
/--
info: 'TopComb.JoinBorel.discFiberAt_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.discFiberAt_comp

#check @TopComb.JoinBorel.span_discFiberAt_iff
/--
info: 'TopComb.JoinBorel.span_discFiberAt_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.span_discFiberAt_iff

#check @TopComb.JoinBorel.bijective_pullbackCup_disc
/--
info: 'TopComb.JoinBorel.bijective_pullbackCup_disc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.bijective_pullbackCup_disc

#check @TopComb.JoinBorel.exists_generator_disc
/--
info: 'TopComb.JoinBorel.exists_generator_disc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.JoinBorel.exists_generator_disc
