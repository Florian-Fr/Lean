module

import TopComb.TransformationGroups.CodimensionTwo

/-! # Axiom audit of the library: orbits of codimension two

Prints the results of `TopComb.TransformationGroups.CodimensionTwo` (the boundary of the orbit
space in codimension two, Proposition IV.8.3 of Bredon's *Introduction to Compact Transformation
Groups*) and checks that each depends on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`).
Run with `lake env lean -DwarningAsError=true Audit/CodimensionTwo.lean`. -/

#check TopComb.not_isOpenMap_circle
/-- info: 'TopComb.not_isOpenMap_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.not_isOpenMap_circle

#check TopComb.isEmpty_sphere_quotient_homeomorph_circle
/-- info: 'TopComb.isEmpty_sphere_quotient_homeomorph_circle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isEmpty_sphere_quotient_homeomorph_circle

#check TopComb.mk_zero_notMem_manifoldBoundary_of_trivial
/-- info: 'TopComb.mk_zero_notMem_manifoldBoundary_of_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_zero_notMem_manifoldBoundary_of_trivial

#check TopComb.dense_isLocallyEuclideanAt_one_orthogonalSphere
/-- info: 'TopComb.dense_isLocallyEuclideanAt_one_orthogonalSphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.dense_isLocallyEuclideanAt_one_orthogonalSphere

#check TopComb.orthogonal_codimTwo_cases
/-- info: 'TopComb.orthogonal_codimTwo_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orthogonal_codimTwo_cases

#check TopComb.three_le_of_not_finiteIndex
/-- info: 'TopComb.three_le_of_not_finiteIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.three_le_of_not_finiteIndex

#check TopComb.exists_ball_isSlice_orthogonal
/-- info: 'TopComb.exists_ball_isSlice_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_ball_isSlice_orthogonal

#check TopComb.IsSlice.exists_linearSlice_coe_symm
/-- info: 'TopComb.IsSlice.exists_linearSlice_coe_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.exists_linearSlice_coe_symm

#check TopComb.isPrincipalOrbit_sphere_of_forall_smul_eq
/-- info: 'TopComb.isPrincipalOrbit_sphere_of_forall_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isPrincipalOrbit_sphere_of_forall_smul_eq

#check TopComb.smul_eq_of_isPrincipalOrbit_sphere
/-- info: 'TopComb.smul_eq_of_isPrincipalOrbit_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.smul_eq_of_isPrincipalOrbit_sphere

#check TopComb.IsSlice.exists_homeomorph_zero
/-- info: 'TopComb.IsSlice.exists_homeomorph_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.exists_homeomorph_zero

#check TopComb.IsSlice.dense_and_mk_mem_manifoldBoundary_iff
/-- info: 'TopComb.IsSlice.dense_and_mk_mem_manifoldBoundary_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsSlice.dense_and_mk_mem_manifoldBoundary_iff

#check TopComb.eq_two_of_not_isSingularOrbit
/-- info: 'TopComb.eq_two_of_not_isSingularOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.eq_two_of_not_isSingularOrbit

#check TopComb.isManifoldWithBoundaryOfDim_orbitSpace_codimTwo
/-- info: 'TopComb.isManifoldWithBoundaryOfDim_orbitSpace_codimTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isManifoldWithBoundaryOfDim_orbitSpace_codimTwo

#check TopComb.mk_notMem_manifoldBoundary_of_isPrincipalOrbit
/-- info: 'TopComb.mk_notMem_manifoldBoundary_of_isPrincipalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_notMem_manifoldBoundary_of_isPrincipalOrbit

#check TopComb.mk_mem_manifoldBoundary_of_isSingularOrbit
/-- info: 'TopComb.mk_mem_manifoldBoundary_of_isSingularOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_manifoldBoundary_of_isSingularOrbit

#check TopComb.mk_mem_manifoldBoundary_of_isSpecialExceptionalOrbit
/-- info: 'TopComb.mk_mem_manifoldBoundary_of_isSpecialExceptionalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_manifoldBoundary_of_isSpecialExceptionalOrbit

#check TopComb.mk_mem_closure_of_isExceptionalOrbit
/-- info: 'TopComb.mk_mem_closure_of_isExceptionalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.mk_mem_closure_of_isExceptionalOrbit

#check TopComb.manifoldBoundary_eq_codimTwo
/-- info: 'TopComb.manifoldBoundary_eq_codimTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.manifoldBoundary_eq_codimTwo
