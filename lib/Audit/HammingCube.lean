import TopComb.Combinatorics.BinomialTail
import TopComb.Connectivity.CliqueDegree
import TopComb.Polytope.Cube
import TopComb.Index.CubeCarrier
import TopComb.Index.Subdivision
import TopComb.Rips.Hamming

/-! # Axiom audit of the library: cubes, Hamming Vietoris–Rips complexes and index bounds

Prints the main results of the library parts written for arXiv:2604.01510 (F. Frick,
K. Hosseini, A. Vasileuski, *A ℤ₂–Topological Framework for Sign-rank Lower Bounds*): the skeleta
of the cube and their connectivity, the equivariant carrier extension over cube skeleta, the
Vietoris–Rips complexes `VR(Q_n, k)` of the Hamming cube with Theorem 21, the connectivity of
clique complexes with few non-neighbours, the Chernoff bound for binomial coefficients, and index
upper bounds through barycentric subdivisions and order complexes. Checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/HammingCube.lean`. The file imports only the
modules of the results it checks, not the root `TopComb`. -/

-- Chernoff bound for binomial coefficients (Combinatorics/BinomialTail.lean).
#check TopComb.sum_choose_filter_le_exp_mul

/-- info: 'TopComb.sum_choose_filter_le_exp_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_choose_filter_le_exp_mul

#check TopComb.sum_choose_filter_le

/-- info: 'TopComb.sum_choose_filter_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_choose_filter_le

#check TopComb.sum_choose_Ioc_le

/-- info: 'TopComb.sum_choose_Ioc_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_choose_Ioc_le


-- Clique complexes with at most Δ non-neighbours per vertex are (⌈|W|/(2Δ)⌉ - 2)-connected
-- (Connectivity/CliqueDegree.lean).
#check TopComb.isConnBelow_cliqueCx_of_nonAdj_card_le

/-- info: 'TopComb.isConnBelow_cliqueCx_of_nonAdj_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_cliqueCx_of_nonAdj_card_le

#check TopComb.connGE_cliqueCx_of_nonAdj_card_le

/-- info: 'TopComb.connGE_cliqueCx_of_nonAdj_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.connGE_cliqueCx_of_nonAdj_card_le


-- The cube, its faces and skeleta; the r-skeleton is (r - 1)-connected, Lemma 18 of
-- arXiv:2604.01510 (Polytope/Cube.lean).
#check TopComb.Polytope.isPolytope_Icc

/-- info: 'TopComb.Polytope.isPolytope_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isPolytope_Icc

#check TopComb.Polytope.connGE_skeleton

/-- info: 'TopComb.Polytope.connGE_skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.connGE_skeleton

#check TopComb.Polytope.isPolytope_cube

/-- info: 'TopComb.Polytope.isPolytope_cube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isPolytope_cube

#check TopComb.Polytope.CubeFace.isFace_toSet

/-- info: 'TopComb.Polytope.CubeFace.isFace_toSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.CubeFace.isFace_toSet

#check TopComb.Polytope.CubeFace.affineDim_toSet

/-- info: 'TopComb.Polytope.CubeFace.affineDim_toSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.CubeFace.affineDim_toSet

#check TopComb.Polytope.CubeFace.toSet_ofPoint_subset

/-- info: 'TopComb.Polytope.CubeFace.toSet_ofPoint_subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.CubeFace.toSet_ofPoint_subset

#check TopComb.Polytope.CubeFace.image_param_closedBall

/-- info: 'TopComb.Polytope.CubeFace.image_param_closedBall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.CubeFace.image_param_closedBall

#check TopComb.Polytope.mem_skeleton_cube

/-- info: 'TopComb.Polytope.mem_skeleton_cube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.mem_skeleton_cube

#check TopComb.Polytope.mem_skeleton_cube_iff_exists

/-- info: 'TopComb.Polytope.mem_skeleton_cube_iff_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.mem_skeleton_cube_iff_exists

#check TopComb.Polytope.neg_ne_self_of_mem_skeleton_cube

/-- info: 'TopComb.Polytope.neg_ne_self_of_mem_skeleton_cube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.neg_ne_self_of_mem_skeleton_cube

#check TopComb.Polytope.connGE_skeleton_cube

/-- info: 'TopComb.Polytope.connGE_skeleton_cube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.connGE_skeleton_cube

#check TopComb.Polytope.connGE_skeleton_Icc

/-- info: 'TopComb.Polytope.connGE_skeleton_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.connGE_skeleton_Icc


-- Equivariant carrier extension over cube skeleta (Index/CubeCarrier.lean).
#check TopComb.exists_extension_closedBall_of_connGE

/-- info: 'TopComb.exists_extension_closedBall_of_connGE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_extension_closedBall_of_connGE

#check TopComb.Polytope.IsCubeCarrierMapOn.extend

/-- info: 'TopComb.Polytope.IsCubeCarrierMapOn.extend' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.IsCubeCarrierMapOn.extend

#check TopComb.Polytope.exists_equivariant_map_cubeSkeleton

/-- info: 'TopComb.Polytope.exists_equivariant_map_cubeSkeleton' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.exists_equivariant_map_cubeSkeleton

#check TopComb.Polytope.coindexGE_of_cubeCarrier

/-- info: 'TopComb.Polytope.coindexGE_of_cubeCarrier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.coindexGE_of_cubeCarrier


-- VR(Q_n, k), its carriers and Theorem 21 of arXiv:2604.01510 (Rips/Hamming.lean).
#check TopComb.HammingVR.connGE_vr_of_le

/-- info: 'TopComb.HammingVR.connGE_vr_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingVR.connGE_vr_of_le

#check TopComb.HammingVR.action_apply

/-- info: 'TopComb.HammingVR.action_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingVR.action_apply

#check TopComb.HammingVR.card_vertices

/-- info: 'TopComb.HammingVR.card_vertices' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingVR.card_vertices

#check TopComb.HammingVR.card_far_vertices

/-- info: 'TopComb.HammingVR.card_far_vertices' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingVR.card_far_vertices

#check TopComb.HammingVR.carrier_mono

/-- info: 'TopComb.HammingVR.carrier_mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingVR.carrier_mono

#check TopComb.HammingVR.image_action_carrier

/-- info: 'TopComb.HammingVR.image_action_carrier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingVR.image_action_carrier

#check TopComb.HammingVR.connGE_carrier

/-- info: 'TopComb.HammingVR.connGE_carrier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingVR.connGE_carrier

#check TopComb.HammingVR.connGE_carrier_of_dim_le

/-- info: 'TopComb.HammingVR.connGE_carrier_of_dim_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingVR.connGE_carrier_of_dim_le

#check TopComb.HammingVR.connGE_realization

/-- info: 'TopComb.HammingVR.connGE_realization' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingVR.connGE_realization

#check TopComb.HammingVR.connGE_realization_of_le

/-- info: 'TopComb.HammingVR.connGE_realization_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingVR.connGE_realization_of_le

#check TopComb.HammingVR.coindexGE_of_connGE_carrier

/-- info: 'TopComb.HammingVR.coindexGE_of_connGE_carrier' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingVR.coindexGE_of_connGE_carrier


-- Index bounds through subdivisions and order complexes, Lemma 28 of arXiv:2604.01510
-- (Index/Subdivision.lean).
#check TopComb.indexLE_realizationMap_of_free

/-- info: 'TopComb.indexLE_realizationMap_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indexLE_realizationMap_of_free

#check TopComb.barycentricSubdivisionRealizationMap_realizationMap

/-- info: 'TopComb.barycentricSubdivisionRealizationMap_realizationMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.barycentricSubdivisionRealizationMap_realizationMap

#check TopComb.indexLE_of_barycentricSubdivision

/-- info: 'TopComb.indexLE_of_barycentricSubdivision' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indexLE_of_barycentricSubdivision

#check TopComb.indexLE_orderComplex_of_free

/-- info: 'TopComb.indexLE_orderComplex_of_free' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indexLE_orderComplex_of_free

#check TopComb.orderComplexMap_comp_eq_of_commute

/-- info: 'TopComb.orderComplexMap_comp_eq_of_commute' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.orderComplexMap_comp_eq_of_commute

#check TopComb.indexLE_orderComplex_of_monotone

/-- info: 'TopComb.indexLE_orderComplex_of_monotone' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indexLE_orderComplex_of_monotone

#check TopComb.indexLE_realizationMap_of_faceMonotone

/-- info: 'TopComb.indexLE_realizationMap_of_faceMonotone' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.indexLE_realizationMap_of_faceMonotone

-- Faces of the cube are convex; every face extends to a face of any larger dimension
-- (Polytope/Cube.lean, Index/CubeCarrier.lean).
#check TopComb.Polytope.CubeFace.convex_toSet

/-- info: 'TopComb.Polytope.CubeFace.convex_toSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.CubeFace.convex_toSet
#check TopComb.Polytope.CubeFace.exists_le_dim_eq

/-- info: 'TopComb.Polytope.CubeFace.exists_le_dim_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.CubeFace.exists_le_dim_eq

-- Vertices as faces and intersections of faces through a common vertex (Rips/Hamming.lean).
#check TopComb.HammingVR.dim_pointFace

/-- info: 'TopComb.HammingVR.dim_pointFace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingVR.dim_pointFace
#check TopComb.HammingVR.mem_vertices_pointFace

/-- info: 'TopComb.HammingVR.mem_vertices_pointFace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingVR.mem_vertices_pointFace
#check TopComb.HammingVR.mem_vertices_meetFace

/-- info: 'TopComb.HammingVR.mem_vertices_meetFace' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingVR.mem_vertices_meetFace
#check TopComb.HammingVR.dim_meetFace_le

/-- info: 'TopComb.HammingVR.dim_meetFace_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.HammingVR.dim_meetFace_le
