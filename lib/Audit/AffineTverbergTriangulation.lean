import TopComb.PolytopeTverberg.Affine.LocalAcyclicity
import TopComb.PolytopeTverberg.Affine.SimplicialBalls

/-! The bad-vertex triangulation, local acyclicity and acyclicity of the deleted join (Lemmas
6.1, 6.2 and 3.2 of arXiv:2609.12483), the simplicial-ball case of Lemmas 3.2 and 3.3 and of Theorem
2.1 for `r ≥ 3`, and the simplicial-ball case of Theorem 1.1 for all `r ≥ 2`: public statements and
their transitive axioms. No statement has a cited theorem as a hypothesis. -/

#check TopComb.PolytopeTverberg.exists_isApexChoice
/--
info: 'TopComb.PolytopeTverberg.exists_isApexChoice'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_isApexChoice

#check TopComb.PolytopeTverberg.apexComplex
/--
info: 'TopComb.PolytopeTverberg.apexComplex'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.apexComplex

#check TopComb.PolytopeTverberg.space_restrict_apexComplex
/--
info: 'TopComb.PolytopeTverberg.space_restrict_apexComplex'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.space_restrict_apexComplex

#check TopComb.PolytopeTverberg.exists_isBadVertexTriangulation
/--
info: 'TopComb.PolytopeTverberg.exists_isBadVertexTriangulation'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_isBadVertexTriangulation

#check TopComb.PolytopeTverberg.IsBadVertexTriangulation.space_eq
/--
info: 'TopComb.PolytopeTverberg.IsBadVertexTriangulation.space_eq'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.IsBadVertexTriangulation.space_eq

#check TopComb.PolytopeTverberg.IsBadVertexTriangulation.space_goodComplex
/--
info: 'TopComb.PolytopeTverberg.IsBadVertexTriangulation.space_goodComplex'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.IsBadVertexTriangulation.space_goodComplex

#check TopComb.PolytopeTverberg.IsBadVertexTriangulation.space_goodComplex_univ
/--
info: 'TopComb.PolytopeTverberg.IsBadVertexTriangulation.space_goodComplex_univ'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.IsBadVertexTriangulation.space_goodComplex_univ

#check TopComb.PolytopeTverberg.IsBadVertexTriangulation.isAcyclicBelow_goodComplex
/--
info: 'TopComb.PolytopeTverberg.IsBadVertexTriangulation.isAcyclicBelow_goodComplex'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.IsBadVertexTriangulation.isAcyclicBelow_goodComplex

#check TopComb.PolytopeTverberg.IsBadVertexTriangulation.isAcyclicBelow_goodComplex_univ
/--
info: 'TopComb.PolytopeTverberg.IsBadVertexTriangulation.isAcyclicBelow_goodComplex_univ'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.IsBadVertexTriangulation.isAcyclicBelow_goodComplex_univ

#check TopComb.PolytopeTverberg.isIso_pointCohomologyMap_deletedJoin_inter
/--
info: 'TopComb.PolytopeTverberg.isIso_pointCohomologyMap_deletedJoin_inter'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.isIso_pointCohomologyMap_deletedJoin_inter

#check TopComb.PolytopeTverberg.isIso_pointCohomologyMap_deletedJoin
/--
info: 'TopComb.PolytopeTverberg.isIso_pointCohomologyMap_deletedJoin'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.isIso_pointCohomologyMap_deletedJoin

#check TopComb.nonempty_homeomorph_closedBall_of_convex
/--
info: 'TopComb.nonempty_homeomorph_closedBall_of_convex'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.nonempty_homeomorph_closedBall_of_convex

#check TopComb.isAcyclicBelow_link_of_convex_space
/--
info: 'TopComb.isAcyclicBelow_link_of_convex_space'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAcyclicBelow_link_of_convex_space

#check TopComb.isIso_pointCohomologyMap_of_space
/--
info: 'TopComb.isIso_pointCohomologyMap_of_space'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isIso_pointCohomologyMap_of_space

#check TopComb.IsGorensteinStar.isAcyclicBelow_of_free_facets
/--
info: 'TopComb.IsGorensteinStar.isAcyclicBelow_of_free_facets'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IsGorensteinStar.isAcyclicBelow_of_free_facets

#check TopComb.isGorensteinStar_toCx_of_space
/--
info: 'TopComb.isGorensteinStar_toCx_of_space'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isGorensteinStar_toCx_of_space

#check TopComb.exists_card_eq_of_space_homeomorph_sphere
/--
info: 'TopComb.exists_card_eq_of_space_homeomorph_sphere'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_card_eq_of_space_homeomorph_sphere

#check TopComb.isAcyclicBelow_of_free_facets_of_space
/--
info: 'TopComb.isAcyclicBelow_of_free_facets_of_space'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAcyclicBelow_of_free_facets_of_space

#check TopComb.isAcyclicBelow_partialTransversals
/--
info: 'TopComb.isAcyclicBelow_partialTransversals'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isAcyclicBelow_partialTransversals

#check TopComb.LocalHomology.isZero_closedBall_iff
/--
info: 'TopComb.LocalHomology.isZero_closedBall_iff'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.isZero_closedBall_iff

#check TopComb.LocalHomology.norm_eq_one_iff_of_support_eq
/--
info: 'TopComb.LocalHomology.norm_eq_one_iff_of_support_eq'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.norm_eq_one_iff_of_support_eq

#check TopComb.LocalHomology.ballBoundary
/--
info: 'TopComb.LocalHomology.ballBoundary'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.ballBoundary

#check TopComb.LocalHomology.mem_space_ballBoundary_iff
/--
info: 'TopComb.LocalHomology.mem_space_ballBoundary_iff'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.mem_space_ballBoundary_iff

#check TopComb.LocalHomology.nonempty_space_ballBoundary_homeomorph
/--
info: 'TopComb.LocalHomology.nonempty_space_ballBoundary_homeomorph'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LocalHomology.nonempty_space_ballBoundary_homeomorph

#check TopComb.PolytopeTverberg.nonempty_homeomorph_sUnion_joinFaces
/--
info: 'TopComb.PolytopeTverberg.nonempty_homeomorph_sUnion_joinFaces'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.nonempty_homeomorph_sUnion_joinFaces

#check TopComb.PolytopeTverberg.isFaceFamily_simplexFamily
/--
info: 'TopComb.PolytopeTverberg.isFaceFamily_simplexFamily'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.isFaceFamily_simplexFamily

#check TopComb.PolytopeTverberg.IsBadVertexTriangulation.isAcyclicBelow_goodComplex_of_sphere
/--
info: 'TopComb.PolytopeTverberg.IsBadVertexTriangulation.isAcyclicBelow_goodComplex_of_sphere'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.IsBadVertexTriangulation.isAcyclicBelow_goodComplex_of_sphere

#check TopComb.PolytopeTverberg.isIso_pointCohomologyMap_deletedJoin_of_sphere
/--
info: 'TopComb.PolytopeTverberg.isIso_pointCohomologyMap_deletedJoin_of_sphere'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.isIso_pointCohomologyMap_deletedJoin_of_sphere

#check TopComb.PolytopeTverberg.isIso_pointCohomologyMap_fibre_simplexIncidenceSpace
/--
info: 'TopComb.PolytopeTverberg.isIso_pointCohomologyMap_fibre_simplexIncidenceSpace'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.isIso_pointCohomologyMap_fibre_simplexIncidenceSpace

#check TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_of_sphere
/--
info: 'TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_of_sphere'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_of_sphere

#check TopComb.PolytopeTverberg.exists_standard_complex
/--
info: 'TopComb.PolytopeTverberg.exists_standard_complex'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_standard_complex

#check TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_sphere
/--
info: 'TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_sphere'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_sphere

#check TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_ballBoundary
/--
info: 'TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_ballBoundary'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.zero_mem_image_deletedJoin_ballBoundary

#check TopComb.PolytopeTverberg.exists_disjoint_faces_of_sphere
/--
info: 'TopComb.PolytopeTverberg.exists_disjoint_faces_of_sphere'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_disjoint_faces_of_sphere

#check TopComb.PolytopeTverberg.exists_disjoint_boundary_faces
/--
info: 'TopComb.PolytopeTverberg.exists_disjoint_boundary_faces'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_disjoint_boundary_faces

#check TopComb.PolytopeTverberg.exists_two_disjoint_faces_of_sphere
/--
info: 'TopComb.PolytopeTverberg.exists_two_disjoint_faces_of_sphere'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_two_disjoint_faces_of_sphere

#check TopComb.PolytopeTverberg.exists_two_disjoint_boundary_faces
/--
info: 'TopComb.PolytopeTverberg.exists_two_disjoint_boundary_faces'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolytopeTverberg.exists_two_disjoint_boundary_faces
