module

import TopComb.HW.FKTW8GP
import TopComb.HW.FKTW8Rel
import TopComb.HW.FKTW8RelMoved
import TopComb.HW.FKTW8Perturb
import TopComb.HW.FKTW8PerturbMain
import TopComb.HW.SBGenPosSit
import TopComb.HW.SBGenPos
import TopComb.HW.SBGenPosDouble
import TopComb.HW.SBProtect

/-! # Axiom audit of the library: Step B by the single ball, general position

Prints the principal statements and checks that each depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/HWSB4.lean`.
The file imports only the modules of the results it checks, not the root `TopComb`.

Step B of the PL Haefliger–Weber theorem (arXiv:2511.07636) by the single-ball proof, general
position: the modules `HW/FKTW8GP.lean`, `HW/FKTW8Rel.lean`, `HW/FKTW8RelMoved.lean`,
`HW/FKTW8Perturb.lean`, `HW/FKTW8PerturbMain.lean`, `HW/SBGenPos*.lean` and `HW/SBProtect*.lean`. -/

/-! ### The situation of one step (`HW/SBGenPosSit.lean`) -/

#check @TopComb.HW.GenPosAll

#check @TopComb.HW.Prop7Sit

#check @TopComb.HW.Prop7Sit.mem_openFace
/-- info: 'TopComb.HW.Prop7Sit.mem_openFace' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.Prop7Sit.mem_openFace

#check @TopComb.HW.Prop7Sit.exists_double
/-- info: 'TopComb.HW.Prop7Sit.exists_double' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.Prop7Sit.exists_double

#check @TopComb.HW.Prop7Sit.weberProp7Stmt_of
/-- info: 'TopComb.HW.Prop7Sit.weberProp7Stmt_of' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.Prop7Sit.weberProp7Stmt_of

/-! ### General position (`HW/FKTW8GP.lean`) -/

#check @TopComb.HW.GenPos

#check @TopComb.HW.GenPos.congr
/-- info: 'TopComb.HW.GenPos.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.GenPos.congr

#check @TopComb.HW.dimLE_iUnion_of_finite
/-- info: 'TopComb.HW.dimLE_iUnion_of_finite' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.dimLE_iUnion_of_finite

#check @TopComb.HW.affineIndependent_of_vertexGeneric
/-- info: 'TopComb.HW.affineIndependent_of_vertexGeneric' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.affineIndependent_of_vertexGeneric

#check @TopComb.HW.finrank_inf_le_of_vertexGeneric
/-- info: 'TopComb.HW.finrank_inf_le_of_vertexGeneric' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.finrank_inf_le_of_vertexGeneric

#check @TopComb.HW.mem_affineSpan_image_of_affOn
/-- info: 'TopComb.HW.mem_affineSpan_image_of_affOn' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.mem_affineSpan_image_of_affOn

#check @TopComb.HW.genPos_of_vertexGeneric
/-- info: 'TopComb.HW.genPos_of_vertexGeneric' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.genPos_of_vertexGeneric

#check @TopComb.HW.genPos_starMove_of_not
/-- info: 'TopComb.HW.genPos_starMove_of_not' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.genPos_starMove_of_not

#check @TopComb.HW.genPos_starMove_left
/-- info: 'TopComb.HW.genPos_starMove_left' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.genPos_starMove_left

#check @TopComb.HW.genPos_starMove_right
/-- info: 'TopComb.HW.genPos_starMove_right' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.genPos_starMove_right

/-! ### Relatively generic values (`HW/FKTW8Rel.lean`, `HW/FKTW8RelMoved.lean`) -/

#check @TopComb.HW.RelGeneric

#check @TopComb.HW.DimLE.union
/-- info: 'TopComb.HW.DimLE.union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.DimLE.union

#check @TopComb.HW.DimLE.biUnion_finset
/-- info: 'TopComb.HW.DimLE.biUnion_finset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.DimLE.biUnion_finset

#check @TopComb.HW.finrank_inf_le_of_vectorSpan_eq_top
/-- info: 'TopComb.HW.finrank_inf_le_of_vectorSpan_eq_top' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.finrank_inf_le_of_vectorSpan_eq_top

#check @TopComb.HW.RelGeneric.eq_zero_of_mem
/-- info: 'TopComb.HW.RelGeneric.eq_zero_of_mem' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.RelGeneric.eq_zero_of_mem

#check @TopComb.HW.RelGeneric.vectorSpan_eq_top
/-- info: 'TopComb.HW.RelGeneric.vectorSpan_eq_top' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.RelGeneric.vectorSpan_eq_top

#check @TopComb.HW.relGeneric_cases
/-- info: 'TopComb.HW.relGeneric_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.relGeneric_cases

#check @TopComb.HW.genPos_left_of_relGeneric
/-- info: 'TopComb.HW.genPos_left_of_relGeneric' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.genPos_left_of_relGeneric

#check @TopComb.HW.genPos_right_of_relGeneric
/-- info: 'TopComb.HW.genPos_right_of_relGeneric' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.genPos_right_of_relGeneric

#check @TopComb.HW.vectorSpan_eq_top_of_vertexGeneric
/-- info: 'TopComb.HW.vectorSpan_eq_top_of_vertexGeneric' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.vectorSpan_eq_top_of_vertexGeneric

#check @TopComb.HW.relGeneric_moved_cases
/-- info: 'TopComb.HW.relGeneric_moved_cases' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.relGeneric_moved_cases

#check @TopComb.HW.finrank_inf_le_of_relGeneric
/-- info: 'TopComb.HW.finrank_inf_le_of_relGeneric' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.finrank_inf_le_of_relGeneric

/-! ### The perturbation (`HW/FKTW8Perturb.lean`, `HW/FKTW8PerturbMain.lean`) -/

#check @TopComb.HW.exists_facet_of_isSubOf_minCone
/-- info: 'TopComb.HW.exists_facet_of_isSubOf_minCone' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_facet_of_isSubOf_minCone

#check @TopComb.HW.IsSubdiv.refine
/-- info: 'TopComb.HW.IsSubdiv.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.IsSubdiv.refine

#check @TopComb.HW.exists_subdiv_affOn_full
/-- info: 'TopComb.HW.exists_subdiv_affOn_full' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_subdiv_affOn_full

#check @TopComb.HW.exists_subdiv_affOn_full_cells
/-- info: 'TopComb.HW.exists_subdiv_affOn_full_cells' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_subdiv_affOn_full_cells

#check @TopComb.HW.exists_open_dense_linIndep_mod
/-- info: 'TopComb.HW.exists_open_dense_linIndep_mod' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_open_dense_linIndep_mod

#check @TopComb.HW.exists_linIndep_mod
/-- info: 'TopComb.HW.exists_linIndep_mod' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_linIndep_mod

#check @TopComb.HW.dense_relGeneric
/-- info: 'TopComb.HW.dense_relGeneric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.dense_relGeneric

#check @TopComb.HW.dense_relGeneric_vertexGeneric
/-- info: 'TopComb.HW.dense_relGeneric_vertexGeneric' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.dense_relGeneric_vertexGeneric

#check @TopComb.HW.weights_eq_of_eq
/-- info: 'TopComb.HW.weights_eq_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.weights_eq_of_eq

#check @TopComb.HW.eventually_injPair
/-- info: 'TopComb.HW.eventually_injPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eventually_injPair

#check @TopComb.HW.eventually_disjoint_image
/-- info: 'TopComb.HW.eventually_disjoint_image' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eventually_disjoint_image

#check @TopComb.HW.RelGeneric.mono
/-- info: 'TopComb.HW.RelGeneric.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.RelGeneric.mono

#check @TopComb.HW.exists_relGeneric_vertexGeneric_approx
/-- info: 'TopComb.HW.exists_relGeneric_vertexGeneric_approx' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_relGeneric_vertexGeneric_approx

#check @TopComb.HW.exists_relGeneric_approx
/-- info: 'TopComb.HW.exists_relGeneric_approx' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_relGeneric_approx

#check @TopComb.HW.genPos_of_ssubset
/-- info: 'TopComb.HW.genPos_of_ssubset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.genPos_of_ssubset

#check @TopComb.HW.exists_relGeneric_perturb_union
/-- info: 'TopComb.HW.exists_relGeneric_perturb_union' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_relGeneric_perturb_union

#check @TopComb.HW.exists_relGeneric_perturb
/-- info: 'TopComb.HW.exists_relGeneric_perturb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_relGeneric_perturb

/-! ### General position (`HW/SBGenPos.lean`, `HW/SBGenPosDouble.lean`) -/

#check @TopComb.HW.InjTestStmt

#check @TopComb.HW.eq_of_disjoint_images
/-- info: 'TopComb.HW.eq_of_disjoint_images' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eq_of_disjoint_images

#check @TopComb.HW.injTest
/-- info: 'TopComb.HW.injTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.injTest

#check @TopComb.HW.RelCoincDimStmt

#check @TopComb.HW.eq_of_forall_affOn_eq
/-- info: 'TopComb.HW.eq_of_forall_affOn_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eq_of_forall_affOn_eq

#check @TopComb.HW.relCoincDim
/-- info: 'TopComb.HW.relCoincDim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.relCoincDim

#check @TopComb.HW.clean_iff_injOn_union
/-- info: 'TopComb.HW.clean_iff_injOn_union' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.clean_iff_injOn_union

#check @TopComb.HW.GPPerturbStmt

#check @TopComb.HW.gpPerturb
/-- info: 'TopComb.HW.gpPerturb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.gpPerturb

#check @TopComb.HW.Convex.exists_subset_of_subset_biUnion
/-- info: 'TopComb.HW.Convex.exists_subset_of_subset_biUnion' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.Convex.exists_subset_of_subset_biUnion

#check @TopComb.HW.eq_zero_of_injOn_convexHull
/-- info: 'TopComb.HW.eq_zero_of_injOn_convexHull' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.eq_zero_of_injOn_convexHull

#check @TopComb.HW.dimLE_of_convex_inter_face
/-- info: 'TopComb.HW.dimLE_of_convex_inter_face' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.dimLE_of_convex_inter_face

#check @TopComb.HW.Prop7Sit.shape
/-- info: 'TopComb.HW.Prop7Sit.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.Prop7Sit.shape

#check @TopComb.HW.exists_doubleSet
/-- info: 'TopComb.HW.exists_doubleSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.exists_doubleSet

/-! ### The protected faces `X` and estimate (2) (`HW/SBProtect.lean`) -/

#check @TopComb.HW.protFaces

#check @TopComb.HW.protSet

#check @TopComb.HW.disjoint_protSet_openFace
/-- info: 'TopComb.HW.disjoint_protSet_openFace' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.disjoint_protSet_openFace

#check @TopComb.HW.disjoint_protSet_double
/-- info: 'TopComb.HW.disjoint_protSet_double' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.disjoint_protSet_double

#check @TopComb.HW.not_subset_of_mem_protFaces
/-- info: 'TopComb.HW.not_subset_of_mem_protFaces' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.not_subset_of_mem_protFaces

#check @TopComb.HW.dimLE_openFace_inter_protSet
/-- info: 'TopComb.HW.dimLE_openFace_inter_protSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.dimLE_openFace_inter_protSet

#check @TopComb.HW.isCompactPolyhedron_protSet
/-- info: 'TopComb.HW.isCompactPolyhedron_protSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HW.isCompactPolyhedron_protSet
