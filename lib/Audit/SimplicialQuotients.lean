import TopComb.Trisp.OrbitCWComplex
import TopComb.Trisp.QuotientComplex
import TopComb.Trisp.QuotientComplexExamples
import TopComb.Trisp.FixedSimplices
import TopComb.AcyclicCat.FixedCategory
import TopComb.AcyclicCat.QuotientBooleanLattice
import TopComb.AcyclicCat.QuotientRegular
import TopComb.AcyclicCat.QuotientExamples

/-! # Axiom audit of the quotients of simplicial complexes and of nerves

Prints the declarations of `Trisp/OrbitCWComplex.lean`, `QuotientComplex.lean`,
`QuotientComplexExamples.lean` and `FixedSimplices.lean`, and of `AcyclicCat/FixedCategory.lean`,
`QuotientBooleanLattice.lean`, `QuotientRegular.lean` and `QuotientExamples.lean`, and checks that
each depends on no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/SimplicialQuotients.lean`. -/

#check TopComb.IsCellularAction.CellOrbit
/--
info: 'TopComb.IsCellularAction.CellOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.CellOrbit

#check TopComb.IsCellularAction.cellOrbit
/--
info: 'TopComb.IsCellularAction.cellOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.cellOrbit

#check TopComb.IsCellularAction.cellOrbit_surjective
/--
info: 'TopComb.IsCellularAction.cellOrbit_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.cellOrbit_surjective

#check TopComb.IsCellularAction.cellOrbit_eq_iff
/--
info: 'TopComb.IsCellularAction.cellOrbit_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.cellOrbit_eq_iff

#check TopComb.IsCellularAction.rep
/--
info: 'TopComb.IsCellularAction.rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.rep

#check TopComb.IsCellularAction.cellOrbit_rep
/--
info: 'TopComb.IsCellularAction.cellOrbit_rep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.cellOrbit_rep

#check TopComb.IsCellularAction.orbitCharMap
/--
info: 'TopComb.IsCellularAction.orbitCharMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.orbitCharMap

#check TopComb.IsCellularAction.continuousOn_orbitCharMap
/--
info: 'TopComb.IsCellularAction.continuousOn_orbitCharMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.continuousOn_orbitCharMap

#check TopComb.IsCellularAction.orbitCharMap_eq
/--
info: 'TopComb.IsCellularAction.orbitCharMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.orbitCharMap_eq

#check TopComb.IsCellularAction.notMem_skeletonLT_of_mk_eq
/--
info: 'TopComb.IsCellularAction.notMem_skeletonLT_of_mk_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.notMem_skeletonLT_of_mk_eq

#check TopComb.IsCellularAction.mem_ball_of_orbitCharMap_eq
/--
info: 'TopComb.IsCellularAction.mem_ball_of_orbitCharMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.mem_ball_of_orbitCharMap_eq

#check TopComb.IsCellularAction.injOn_orbitCharMap
/--
info: 'TopComb.IsCellularAction.injOn_orbitCharMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.injOn_orbitCharMap

#check TopComb.IsCellularAction.orbitCellMap
/--
info: 'TopComb.IsCellularAction.orbitCellMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.orbitCellMap

#check TopComb.IsCellularAction.continuousOn_orbitCellMap_symm
/--
info: 'TopComb.IsCellularAction.continuousOn_orbitCellMap_symm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.continuousOn_orbitCellMap_symm

#check TopComb.IsCellularAction.image_mk_openCell_eq
/--
info: 'TopComb.IsCellularAction.image_mk_openCell_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.image_mk_openCell_eq

#check TopComb.IsCellularAction.image_mk_closedCell_eq
/--
info: 'TopComb.IsCellularAction.image_mk_closedCell_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.image_mk_closedCell_eq

#check TopComb.IsCellularAction.orbitCWComplex
/--
info: 'TopComb.IsCellularAction.orbitCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.orbitCWComplex

#check TopComb.IsCellularAction.openCell_orbitCWComplex
/--
info: 'TopComb.IsCellularAction.openCell_orbitCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.openCell_orbitCWComplex

#check TopComb.IsCellularAction.closedCell_orbitCWComplex
/--
info: 'TopComb.IsCellularAction.closedCell_orbitCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsCellularAction.closedCell_orbitCWComplex

#check TopComb.Smith.ConditionA.fixesInvariantFaces
/--
info: 'TopComb.Smith.ConditionA.fixesInvariantFaces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.ConditionA.fixesInvariantFaces

#check TopComb.SimplexOrbit
/--
info: 'TopComb.SimplexOrbit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexOrbit

#check TopComb.simplexOrbitMk
/--
info: 'TopComb.simplexOrbitMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexOrbitMk

#check TopComb.SimplexOrbit.translate
/--
info: 'TopComb.SimplexOrbit.translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexOrbit.translate

#check TopComb.SimplexOrbit.mk_surjective
/--
info: 'TopComb.SimplexOrbit.mk_surjective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexOrbit.mk_surjective

#check TopComb.SimplexOrbit.mk_eq_mk_iff
/--
info: 'TopComb.SimplexOrbit.mk_eq_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexOrbit.mk_eq_mk_iff

#check TopComb.SimplexOrbit.mk_translate
/--
info: 'TopComb.SimplexOrbit.mk_translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexOrbit.mk_translate

#check TopComb.SimplexOrbit.mem_translate
/--
info: 'TopComb.SimplexOrbit.mem_translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexOrbit.mem_translate

#check TopComb.SimplexOrbit.card_translate
/--
info: 'TopComb.SimplexOrbit.card_translate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexOrbit.card_translate

#check TopComb.SimplexOrbit.translate_mul
/--
info: 'TopComb.SimplexOrbit.translate_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexOrbit.translate_mul

#check TopComb.SimplexOrbit.translate_one
/--
info: 'TopComb.SimplexOrbit.translate_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexOrbit.translate_one

#check TopComb.SimplexOrbit.translate_mono
/--
info: 'TopComb.SimplexOrbit.translate_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexOrbit.translate_mono

#check TopComb.SimplexOrbit.card
/--
info: 'TopComb.SimplexOrbit.card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexOrbit.card

#check TopComb.SimplexOrbit.card_mk
/--
info: 'TopComb.SimplexOrbit.card_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexOrbit.card_mk

#check TopComb.SimplexOrbit.mk_mono
/--
info: 'TopComb.SimplexOrbit.mk_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexOrbit.mk_mono

#check TopComb.SimplexOrbit.le_mk_iff
/--
info: 'TopComb.SimplexOrbit.le_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexOrbit.le_mk_iff

#check TopComb.SimplexOrbit.mk_le_mk_iff
/--
info: 'TopComb.SimplexOrbit.mk_le_mk_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexOrbit.mk_le_mk_iff

#check TopComb.supportFace
/--
info: 'TopComb.supportFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.supportFace

#check TopComb.supportFace_smul
/--
info: 'TopComb.supportFace_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.supportFace_smul

#check TopComb.smul_openSimplex
/--
info: 'TopComb.smul_openSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_openSimplex

#check TopComb.exists_realizationOrbitCWComplex
/--
info: 'TopComb.exists_realizationOrbitCWComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_realizationOrbitCWComplex

#check TopComb.Smith.ConditionA'.eq_of_image_eq
/--
info: 'TopComb.Smith.ConditionA'.eq_of_image_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Smith.ConditionA'.eq_of_image_eq

#check TopComb.SimplexOrbit.vert
/--
info: 'TopComb.SimplexOrbit.vert' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexOrbit.vert

#check TopComb.SimplexOrbit.mem_vert_mk
/--
info: 'TopComb.SimplexOrbit.mem_vert_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexOrbit.mem_vert_mk

#check TopComb.SimplexOrbit.vert_mk
/--
info: 'TopComb.SimplexOrbit.vert_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplexOrbit.vert_mk

#check TopComb.quotientComplex
/--
info: 'TopComb.quotientComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientComplex

#check TopComb.cellPoint_quotientComplex_eq
/--
info: 'TopComb.cellPoint_quotientComplex_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cellPoint_quotientComplex_eq

#check TopComb.vertexProj
/--
info: 'TopComb.vertexProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertexProj

#check TopComb.vertexProj_bijective
/--
info: 'TopComb.vertexProj_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.vertexProj_bijective

#check TopComb.simplexToQuotient
/--
info: 'TopComb.simplexToQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.simplexToQuotient

#check TopComb.weights_map_vertexProj
/--
info: 'TopComb.weights_map_vertexProj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.weights_map_vertexProj

#check TopComb.continuous_simplexToQuotient
/--
info: 'TopComb.continuous_simplexToQuotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_simplexToQuotient

#check TopComb.toQuotientSpace
/--
info: 'TopComb.toQuotientSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toQuotientSpace

#check TopComb.toQuotientSpace_faceInclusion
/--
info: 'TopComb.toQuotientSpace_faceInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toQuotientSpace_faceInclusion

#check TopComb.continuous_toQuotientSpace
/--
info: 'TopComb.continuous_toQuotientSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_toQuotientSpace

#check TopComb.toQuotientSpace_smul
/--
info: 'TopComb.toQuotientSpace_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toQuotientSpace_smul

#check TopComb.exists_smul_eq_of_mapDomain_eq
/--
info: 'TopComb.exists_smul_eq_of_mapDomain_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_smul_eq_of_mapDomain_eq

#check TopComb.liftSimplexPoint
/--
info: 'TopComb.liftSimplexPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.liftSimplexPoint

#check TopComb.continuous_liftSimplexPoint
/--
info: 'TopComb.continuous_liftSimplexPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_liftSimplexPoint

#check TopComb.map_vertexProj_liftSimplexPoint
/--
info: 'TopComb.map_vertexProj_liftSimplexPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.map_vertexProj_liftSimplexPoint

#check TopComb.mapDomain_liftSimplexPoint
/--
info: 'TopComb.mapDomain_liftSimplexPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mapDomain_liftSimplexPoint

#check TopComb.exists_lift_cellPoint
/--
info: 'TopComb.exists_lift_cellPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lift_cellPoint

#check TopComb.ofQuotientSpace
/--
info: 'TopComb.ofQuotientSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofQuotientSpace

#check TopComb.ofQuotientSpace_cellPoint
/--
info: 'TopComb.ofQuotientSpace_cellPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ofQuotientSpace_cellPoint

#check TopComb.continuous_ofQuotientSpace
/--
info: 'TopComb.continuous_ofQuotientSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.continuous_ofQuotientSpace

#check TopComb.quotientComplexHomeomorph
/--
info: 'TopComb.quotientComplexHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientComplexHomeomorph

#check TopComb.quotientComplexHomeomorph_mk
/--
info: 'TopComb.quotientComplexHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.quotientComplexHomeomorph_mk

#check TopComb.image_quotientComplexHomeomorph
/--
info: 'TopComb.image_quotientComplexHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.image_quotientComplexHomeomorph

#check TopComb.isSimplicialAction_fullSimplex
/--
info: 'TopComb.isSimplicialAction_fullSimplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSimplicialAction_fullSimplex

#check TopComb.isSimplicialAction_simplexBoundaryUniv
/--
info: 'TopComb.isSimplicialAction_simplexBoundaryUniv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSimplicialAction_simplexBoundaryUniv

#check TopComb.not_fixesInvariantFaces_interval
/--
info: 'TopComb.not_fixesInvariantFaces_interval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_fixesInvariantFaces_interval

#check TopComb.interval_add_eq_one
/--
info: 'TopComb.interval_add_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.interval_add_eq_one

#check TopComb.interval_nonneg
/--
info: 'TopComb.interval_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.interval_nonneg

#check TopComb.interval_smul_apply
/--
info: 'TopComb.interval_smul_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.interval_smul_apply

#check TopComb.exists_intervalOrbitHomeomorph
/--
info: 'TopComb.exists_intervalOrbitHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_intervalOrbitHomeomorph

#check TopComb.intervalOrbitHomeomorph_eq_one_iff
/--
info: 'TopComb.intervalOrbitHomeomorph_eq_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalOrbitHomeomorph_eq_one_iff

#check TopComb.intervalOrbitHomeomorph_eq_zero_iff
/--
info: 'TopComb.intervalOrbitHomeomorph_eq_zero_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.intervalOrbitHomeomorph_eq_zero_iff

#check TopComb.fixesInvariantFaces_hollowTriangle
/--
info: 'TopComb.fixesInvariantFaces_hollowTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixesInvariantFaces_hollowTriangle

#check TopComb.not_conditionA_hollowTriangle
/--
info: 'TopComb.not_conditionA_hollowTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_conditionA_hollowTriangle

#check TopComb.injective_toTop_map
/--
info: 'TopComb.injective_toTop_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_toTop_map

#check TopComb.exists_face_of_toTop_map_eq
/--
info: 'TopComb.exists_face_of_toTop_map_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_face_of_toTop_map_eq

#check TopComb.isClosedEmbedding_toTop_map
/--
info: 'TopComb.isClosedEmbedding_toTop_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_toTop_map

#check TopComb.fixedSubcomplex
/--
info: 'TopComb.fixedSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSubcomplex

#check TopComb.mem_fixedSubcomplex
/--
info: 'TopComb.mem_fixedSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_fixedSubcomplex

#check TopComb.isClosedEmbedding_fixedSubcomplex
/--
info: 'TopComb.isClosedEmbedding_fixedSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isClosedEmbedding_fixedSubcomplex

#check TopComb.range_toTop_fixedSubcomplex
/--
info: 'TopComb.range_toTop_fixedSubcomplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.range_toTop_fixedSubcomplex

#check TopComb.fixedSubcomplexHomeomorph
/--
info: 'TopComb.fixedSubcomplexHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.fixedSubcomplexHomeomorph

#check TopComb.AcyclicCat.FixedCat
/--
info: 'TopComb.AcyclicCat.FixedCat' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.FixedCat

#check TopComb.AcyclicCat.FixedCat.mapArrow_comp
/--
info: 'TopComb.AcyclicCat.FixedCat.mapArrow_comp' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.FixedCat.mapArrow_comp

#check TopComb.AcyclicCat.FixedCat.inclusion
/--
info: 'TopComb.AcyclicCat.FixedCat.inclusion' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.FixedCat.inclusion

#check TopComb.AcyclicCat.FixedCat.inclusion_obj
/--
info: 'TopComb.AcyclicCat.FixedCat.inclusion_obj' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.FixedCat.inclusion_obj

#check TopComb.AcyclicCat.FixedCat.inclusion_map
/--
info: 'TopComb.AcyclicCat.FixedCat.inclusion_map' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.FixedCat.inclusion_map

#check TopComb.AcyclicCat.FixedCat.inclusion_comp
/--
info: 'TopComb.AcyclicCat.FixedCat.inclusion_comp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.FixedCat.inclusion_comp

#check TopComb.AcyclicCat.FixedCat.functor_ext
/--
info: 'TopComb.AcyclicCat.FixedCat.functor_ext' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.FixedCat.functor_ext

#check TopComb.AcyclicCat.FixedCat.lift
/--
info: 'TopComb.AcyclicCat.FixedCat.lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.FixedCat.lift

#check TopComb.AcyclicCat.FixedCat.lift_comp_inclusion
/--
info: 'TopComb.AcyclicCat.FixedCat.lift_comp_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.FixedCat.lift_comp_inclusion

#check TopComb.AcyclicCat.mono_nerveMap_inclusion
/--
info: 'TopComb.AcyclicCat.mono_nerveMap_inclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.mono_nerveMap_inclusion

#check TopComb.AcyclicCat.range_nerveMap_fixedInclusion
/--
info: 'TopComb.AcyclicCat.range_nerveMap_fixedInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.range_nerveMap_fixedInclusion

#check TopComb.AcyclicCat.fixedNerveIso
/--
info: 'TopComb.AcyclicCat.fixedNerveIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.fixedNerveIso

#check TopComb.AcyclicCat.fixedNerveIso_hom_ι
/--
info: 'TopComb.AcyclicCat.fixedNerveIso_hom_ι' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.fixedNerveIso_hom_ι

#check TopComb.AcyclicCat.isClosedEmbedding_nerveMap_fixedInclusion
/--
info: 'TopComb.AcyclicCat.isClosedEmbedding_nerveMap_fixedInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isClosedEmbedding_nerveMap_fixedInclusion

#check TopComb.AcyclicCat.range_toTop_nerveMap_fixedInclusion
/--
info: 'TopComb.AcyclicCat.range_toTop_nerveMap_fixedInclusion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.range_toTop_nerveMap_fixedInclusion

#check TopComb.AcyclicCat.fixedNerveHomeomorph
/--
info: 'TopComb.AcyclicCat.fixedNerveHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.fixedNerveHomeomorph

#check TopComb.AcyclicCat.fixedNerveHomeomorph_apply
/--
info: 'TopComb.AcyclicCat.fixedNerveHomeomorph_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.fixedNerveHomeomorph_apply

#check TopComb.AcyclicCat.obj_eq_of_hom_of_isPeriodicPt
/--
info: 'TopComb.AcyclicCat.obj_eq_of_hom_of_isPeriodicPt' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.obj_eq_of_hom_of_isPeriodicPt

#check TopComb.AcyclicCat.obj_eq_of_hom_of_injective
/--
info: 'TopComb.AcyclicCat.obj_eq_of_hom_of_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.obj_eq_of_hom_of_injective

#check TopComb.AcyclicCat.exists_hom_obj_ne
/--
info: 'TopComb.AcyclicCat.exists_hom_obj_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_hom_obj_ne

#check TopComb.permFinsetAction
/--
info: 'TopComb.permFinsetAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.permFinsetAction

#check TopComb.permFinsetAction_apply
/--
info: 'TopComb.permFinsetAction_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.permFinsetAction_apply

#check TopComb.mem_permFinsetAction
/--
info: 'TopComb.mem_permFinsetAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_permFinsetAction

#check TopComb.apply_mem_permFinsetAction
/--
info: 'TopComb.apply_mem_permFinsetAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.apply_mem_permFinsetAction

#check TopComb.card_permFinsetAction
/--
info: 'TopComb.card_permFinsetAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_permFinsetAction

#check TopComb.permFinsetAction_eq_of_le
/--
info: 'TopComb.permFinsetAction_eq_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.permFinsetAction_eq_of_le

#check TopComb.posetNerveAction_eq_nerveAction
/--
info: 'TopComb.posetNerveAction_eq_nerveAction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.posetNerveAction_eq_nerveAction

#check TopComb.mem_iff_lt_card_of_isLowerSet
/--
info: 'TopComb.mem_iff_lt_card_of_isLowerSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mem_iff_lt_card_of_isLowerSet

#check TopComb.exists_perm_mem_iff_lt_card
/--
info: 'TopComb.exists_perm_mem_iff_lt_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_perm_mem_iff_lt_card

#check TopComb.exists_permFinsetAction_eq
/--
info: 'TopComb.exists_permFinsetAction_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_permFinsetAction_eq

#check TopComb.cardOrderHom
/--
info: 'TopComb.cardOrderHom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.cardOrderHom

#check TopComb.booleanQuotientMap
/--
info: 'TopComb.booleanQuotientMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.booleanQuotientMap

#check TopComb.booleanQuotientMap_bijective
/--
info: 'TopComb.booleanQuotientMap_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.booleanQuotientMap_bijective

#check TopComb.booleanQuotientIso
/--
info: 'TopComb.booleanQuotientIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.booleanQuotientIso

#check TopComb.booleanQuotientIso_hom_app
/--
info: 'TopComb.booleanQuotientIso_hom_app' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.booleanQuotientIso_hom_app

#check TopComb.booleanQuotientHomeomorph
/--
info: 'TopComb.booleanQuotientHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.booleanQuotientHomeomorph

#check TopComb.toTopHomeo_toTopObjMk
/--
info: 'TopComb.toTopHomeo_toTopObjMk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.toTopHomeo_toTopObjMk

#check TopComb.booleanQuotientHomeomorph_mk
/--
info: 'TopComb.booleanQuotientHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.booleanQuotientHomeomorph_mk

#check TopComb.dualOrderAction
/--
info: 'TopComb.dualOrderAction' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dualOrderAction

#check Equiv.Perm.exists_eqOn_and_fix
/--
info: 'Equiv.Perm.exists_eqOn_and_fix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Equiv.Perm.exists_eqOn_and_fix

#check TopComb.AcyclicCat.permFinsetAction_eq_self_iff
/--
info: 'TopComb.AcyclicCat.permFinsetAction_eq_self_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.permFinsetAction_eq_self_iff

#check TopComb.AcyclicCat.permFinsetAction_eq_self_iff_existsUnique
/--
info: 'TopComb.AcyclicCat.permFinsetAction_eq_self_iff_existsUnique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.permFinsetAction_eq_self_iff_existsUnique

#check TopComb.AcyclicCat.permFinsetAction_congr
/--
info: 'TopComb.AcyclicCat.permFinsetAction_congr' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.permFinsetAction_congr

#check TopComb.AcyclicCat.actArrow_poset_eq
/--
info: 'TopComb.AcyclicCat.actArrow_poset_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.actArrow_poset_eq

#check TopComb.AcyclicCat.isStFamily_permFinset_orderDual
/--
info: 'TopComb.AcyclicCat.isStFamily_permFinset_orderDual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isStFamily_permFinset_orderDual

#check TopComb.AcyclicCat.isStFamily_permFinset
/--
info: 'TopComb.AcyclicCat.isStFamily_permFinset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isStFamily_permFinset

#check TopComb.AcyclicCat.forall_permFinsetAction_eq_self_iff
/--
info: 'TopComb.AcyclicCat.forall_permFinsetAction_eq_self_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.forall_permFinsetAction_eq_self_iff

#check TopComb.AcyclicCat.strongConditionSt_permFinset_orderDual_iff
/--
info: 'TopComb.AcyclicCat.strongConditionSt_permFinset_orderDual_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.strongConditionSt_permFinset_orderDual_iff

#check TopComb.AcyclicCat.strongConditionSt_permFinset_iff
/--
info: 'TopComb.AcyclicCat.strongConditionSt_permFinset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.strongConditionSt_permFinset_iff

#check TopComb.GluingData.isRegular_orbitGluing_iff
/--
info: 'TopComb.GluingData.isRegular_orbitGluing_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.GluingData.isRegular_orbitGluing_iff

#check TopComb.AcyclicCat.HasAntichainOrbits.act_eq_of_chain
/--
info: 'TopComb.AcyclicCat.HasAntichainOrbits.act_eq_of_chain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.HasAntichainOrbits.act_eq_of_chain

#check TopComb.AcyclicCat.fixesCommonVertices_nerveGluingAction_iff
/--
info: 'TopComb.AcyclicCat.fixesCommonVertices_nerveGluingAction_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.fixesCommonVertices_nerveGluingAction_iff

#check TopComb.AcyclicCat.isRegular_nerveGluing
/--
info: 'TopComb.AcyclicCat.isRegular_nerveGluing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isRegular_nerveGluing

#check TopComb.AcyclicCat.isRegular_orbitGluing_nerveGluingAction_iff
/--
info: 'TopComb.AcyclicCat.isRegular_orbitGluing_nerveGluingAction_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.isRegular_orbitGluing_nerveGluingAction_iff

#check TopComb.AcyclicCat.nonsingular_orbitSSet_nerveAction_iff
/--
info: 'TopComb.AcyclicCat.nonsingular_orbitSSet_nerveAction_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.nonsingular_orbitSSet_nerveAction_iff

#check TopComb.posetNerveRealizationHomeomorph_map
/--
info: 'TopComb.posetNerveRealizationHomeomorph_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.posetNerveRealizationHomeomorph_map

#check TopComb.AcyclicCat.levelVertexEquiv
/--
info: 'TopComb.AcyclicCat.levelVertexEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.levelVertexEquiv

#check TopComb.AcyclicCat.map_orderComplex_twoPointLevels
/--
info: 'TopComb.AcyclicCat.map_orderComplex_twoPointLevels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.map_orderComplex_twoPointLevels

#check TopComb.AcyclicCat.levelsCrosspolytopeHomeomorph
/--
info: 'TopComb.AcyclicCat.levelsCrosspolytopeHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.levelsCrosspolytopeHomeomorph

#check TopComb.AcyclicCat.levelsCrosspolytopeHomeomorph_val
/--
info: 'TopComb.AcyclicCat.levelsCrosspolytopeHomeomorph_val' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.levelsCrosspolytopeHomeomorph_val

#check TopComb.AcyclicCat.levelsNerveHomeomorph
/--
info: 'TopComb.AcyclicCat.levelsNerveHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.levelsNerveHomeomorph

#check TopComb.AcyclicCat.boolSwap
/--
info: 'TopComb.AcyclicCat.boolSwap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.boolSwap

#check TopComb.AcyclicCat.levelsNerveHomeomorph_swap
/--
info: 'TopComb.AcyclicCat.levelsNerveHomeomorph_swap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.levelsNerveHomeomorph_swap

#check TopComb.AcyclicCat.exists_levelsOrbitHomeomorph
/--
info: 'TopComb.AcyclicCat.exists_levelsOrbitHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.exists_levelsOrbitHomeomorph

#check TopComb.AcyclicCat.levelsQuotientHomeomorph
/--
info: 'TopComb.AcyclicCat.levelsQuotientHomeomorph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.levelsQuotientHomeomorph

#check TopComb.AcyclicCat.levelsQuotientHomeomorph_mk
/--
info: 'TopComb.AcyclicCat.levelsQuotientHomeomorph_mk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AcyclicCat.levelsQuotientHomeomorph_mk
