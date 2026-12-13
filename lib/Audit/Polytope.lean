import TopComb.Barycenter.Constraint
import TopComb.Polytope.Skeleton
import TopComb.Polytope.Cells
import TopComb.Polytope.Connectivity
import TopComb.Polytope.Product
import TopComb.Polytope.Simplex
import TopComb.Polytope.Image
import TopComb.Barycenter.Config
import TopComb.Barycenter.Dobbins
import TopComb.Polytope.BoundaryCx
import TopComb.Polytope.Cyclic
import TopComb.Polytope.Neighborly

/-! # Axiom audit of the library: polytope skeleta and barycenters

Prints the main results on skeleta of polytopes and on barycenters in skeleta (Dobbins' theorem,
arXiv:1312.4411, by the constraint method of arXiv:1411.4417), and on boundary complexes, cyclic
and neighborly polytopes (Section 5 of arXiv:1607.01003), and checks that each depends on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/Polytope.lean`. The file imports only the modules
of the results it checks, not the root `TopComb`. -/

-- Constrained zero sums, arXiv:1411.4417, Theorem 5, for prime powers (Barycenter/Constraint.lean).
#check TopComb.exists_mem_forall_mem_of_constraint

/-- info: 'TopComb.exists_mem_forall_mem_of_constraint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_mem_forall_mem_of_constraint

-- The printed form, for tuples with sum zero (Barycenter/Constraint.lean).
#check TopComb.exists_sum_eq_zero_of_constraint

/-- info: 'TopComb.exists_sum_eq_zero_of_constraint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_sum_eq_zero_of_constraint

-- Membership in the k-skeleton through the minimal face (Polytope/Skeleton.lean).
#check TopComb.Polytope.mem_skeleton_iff

/-- info: 'TopComb.Polytope.mem_skeleton_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.mem_skeleton_iff

-- The relative frontier of a polytope is the union of its proper faces (Polytope/Skeleton.lean).
#check TopComb.Polytope.intrinsicFrontier_eq_sUnion

/-- info: 'TopComb.Polytope.intrinsicFrontier_eq_sUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.intrinsicFrontier_eq_sUnion

-- A polytope is a finite CW complex whose cells are its faces (Polytope/Cells.lean).
#check TopComb.Polytope.cwComplex
#check TopComb.Polytope.finite_cwComplex

/-- info: 'TopComb.Polytope.finite_cwComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.finite_cwComplex

-- Its skeleta are the skeleta of the polytope (Polytope/Cells.lean).
#check TopComb.Polytope.skeletonLT_cwComplex

/-- info: 'TopComb.Polytope.skeletonLT_cwComplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.skeletonLT_cwComplex

-- The (k+1)-skeleton of a nonempty polytope is k-connected (Polytope/Connectivity.lean).
#check TopComb.Polytope.isNConnected_skeleton

/-- info: 'TopComb.Polytope.isNConnected_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isNConnected_skeleton

-- The configuration polytope {x ∈ Pⁿ | ∑ xᵢ = n • p} (Barycenter/Config.lean).
#check TopComb.Polytope.isPolytope_config

/-- info: 'TopComb.Polytope.isPolytope_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isPolytope_config

-- The dimension count of arXiv:1411.4417, proof of Theorem 2 (Barycenter/Config.lean).
#check TopComb.Polytope.sum_affineDim_minimalFace_le

/-- info: 'TopComb.Polytope.sum_affineDim_minimalFace_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.sum_affineDim_minimalFace_le

-- Points of the (n−1)-skeleton of the configuration polytope (Barycenter/Config.lean).
#check TopComb.Polytope.exists_mem_skeleton_of_mem_skeleton_config

/-- info: 'TopComb.Polytope.exists_mem_skeleton_of_mem_skeleton_config' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.exists_mem_skeleton_of_mem_skeleton_config

-- Dobbins' theorem (arXiv:1312.4411; arXiv:1411.4417, Theorem 2; arXiv:1510.07984,
-- Theorem 2.1), sum form (Barycenter/Dobbins.lean).
#check TopComb.Polytope.exists_sum_mem_skeleton_eq

/-- info: 'TopComb.Polytope.exists_sum_mem_skeleton_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.exists_sum_mem_skeleton_eq

-- Barycenter form (Barycenter/Dobbins.lean).
#check TopComb.Polytope.exists_barycenter_mem_skeleton

/-- info: 'TopComb.Polytope.exists_barycenter_mem_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.exists_barycenter_mem_skeleton

-- Minkowski form n P = P^(k) + ⋯ + P^(k) of arXiv:1312.4411, Theorem 1 (Barycenter/Dobbins.lean).
#check TopComb.Polytope.smul_eq_nsmul_skeleton

/-- info: 'TopComb.Polytope.smul_eq_nsmul_skeleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.smul_eq_nsmul_skeleton

-- Skeleta of products of polytopes (Polytope/Product.lean).
#check TopComb.Polytope.mem_skeleton_prod_iff

/-- info: 'TopComb.Polytope.mem_skeleton_prod_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.mem_skeleton_prod_iff

-- The simplex is a polytope (Polytope/Simplex.lean).
#check TopComb.Polytope.isPolytope_simplex

/-- info: 'TopComb.Polytope.isPolytope_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isPolytope_simplex

-- The simplex Δ_N has dimension N (Polytope/Simplex.lean).
#check TopComb.Polytope.affineDim_simplex

/-- info: 'TopComb.Polytope.affineDim_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.affineDim_simplex

-- Minimal faces of points of the simplex (Polytope/Simplex.lean).
#check TopComb.Polytope.affineDim_minimalFace_simplex

/-- info: 'TopComb.Polytope.affineDim_minimalFace_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.affineDim_minimalFace_simplex

-- Skeleta of the simplex through supports (Polytope/Simplex.lean).
#check TopComb.Polytope.mem_skeleton_simplex_iff

/-- info: 'TopComb.Polytope.mem_skeleton_simplex_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.mem_skeleton_simplex_iff

-- The 0-skeleton of the simplex is its vertex set (Polytope/Simplex.lean).
#check TopComb.Polytope.mem_skeleton_zero_simplex_iff

/-- info: 'TopComb.Polytope.mem_skeleton_zero_simplex_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.mem_skeleton_zero_simplex_iff

-- Polytope skeleta of Δ_N are realizations of sk_m Δ_N (Polytope/Simplex.lean).
#check TopComb.Polytope.skeleton_simplex_eq

/-- info: 'TopComb.Polytope.skeleton_simplex_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.skeleton_simplex_eq

-- Affine images of polytopes (Polytope/Image.lean).
#check TopComb.Polytope.isPolytope_image_affineMap

/-- info: 'TopComb.Polytope.isPolytope_image_affineMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isPolytope_image_affineMap

-- Injective affine maps preserve dimension (Polytope/Image.lean).
#check TopComb.Polytope.affineDim_image_of_injective

/-- info: 'TopComb.Polytope.affineDim_image_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.affineDim_image_of_injective

-- Injective affine maps send faces to faces (Polytope/Image.lean).
#check TopComb.Polytope.isFace_image_of_injective

/-- info: 'TopComb.Polytope.isFace_image_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isFace_image_of_injective

-- Preimages of faces of an affine image are faces (Polytope/Image.lean).
#check TopComb.Polytope.isFace_inter_preimage

/-- info: 'TopComb.Polytope.isFace_inter_preimage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isFace_inter_preimage

-- Injective affine maps preserve skeleta (Polytope/Image.lean).
#check TopComb.Polytope.image_skeleton_of_injective

/-- info: 'TopComb.Polytope.image_skeleton_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.image_skeleton_of_injective

-- The boundary of a simplicial polytope is a sphere [1607.01003, §5].
#check TopComb.Polytope.image_bary_space
/-- info: 'TopComb.Polytope.image_bary_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.image_bary_space

#check TopComb.Polytope.injOn_bary_space
/-- info: 'TopComb.Polytope.injOn_bary_space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.injOn_bary_space

#check TopComb.Polytope.nonempty_homeomorph_sphere
/-- info: 'TopComb.Polytope.nonempty_homeomorph_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.nonempty_homeomorph_sphere

-- Neighborly polytopes are simplicial [1607.01003, §5].
#check TopComb.Polytope.isSimplicialConfig_of_isNeighborly
/-- info: 'TopComb.Polytope.isSimplicialConfig_of_isNeighborly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isSimplicialConfig_of_isNeighborly

-- Cyclic polytopes and their missing faces [1607.01003, §5].
#check TopComb.Polytope.gale_evenness
/-- info: 'TopComb.Polytope.gale_evenness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.gale_evenness

#check TopComb.Polytope.isNeighborly_cyclicPts
/-- info: 'TopComb.Polytope.isNeighborly_cyclicPts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isNeighborly_cyclicPts

#check TopComb.Polytope.isExactFace_cyclicPts_interval
/-- info: 'TopComb.Polytope.isExactFace_cyclicPts_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.isExactFace_cyclicPts_interval

#check TopComb.Polytope.not_mem_boundaryCx_cyclicPts_of_stable
/-- info: 'TopComb.Polytope.not_mem_boundaryCx_cyclicPts_of_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.not_mem_boundaryCx_cyclicPts_of_stable

#check TopComb.Polytope.mem_boundaryCx_cyclicPts_iff
/-- info: 'TopComb.Polytope.mem_boundaryCx_cyclicPts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.mem_boundaryCx_cyclicPts_iff

#check TopComb.Polytope.minNonfaces_boundaryCx_cyclicPts
/-- info: 'TopComb.Polytope.minNonfaces_boundaryCx_cyclicPts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.minNonfaces_boundaryCx_cyclicPts

-- Shemer's theorem [1607.01003, Lemma 5.2].
#check TopComb.Polytope.eq_zero_of_nonneg_off_face
/-- info: 'TopComb.Polytope.eq_zero_of_nonneg_off_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.eq_zero_of_nonneg_off_face

#check TopComb.Polytope.exists_affDep_of_not_mem_faces
/-- info: 'TopComb.Polytope.exists_affDep_of_not_mem_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.exists_affDep_of_not_mem_faces

#check TopComb.Polytope.card_eq_of_mem_minNonfaces
/-- info: 'TopComb.Polytope.card_eq_of_mem_minNonfaces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.card_eq_of_mem_minNonfaces
