import TopComb.NearlyNeighborly.GruenbaumSreedharan
import TopComb.NearlyNeighborly.MissingFour
import TopComb.NearlyNeighborly.NeighborlyFamilies

/-! Public statements about missing faces of neighborly complexes and their transitive axioms. -/

#check @TopComb.NearlyNeighborly.subsetCount
/--
info: 'TopComb.NearlyNeighborly.subsetCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.subsetCount

#check @TopComb.NearlyNeighborly.supersetCount
/--
info: 'TopComb.NearlyNeighborly.supersetCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.supersetCount

#check @TopComb.NearlyNeighborly.family_bound
/--
info: 'TopComb.NearlyNeighborly.family_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.family_bound

#check @TopComb.NearlyNeighborly.missingFaceCount
/--
info: 'TopComb.NearlyNeighborly.missingFaceCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.missingFaceCount

#check @TopComb.NearlyNeighborly.goodmanBound
/--
info: 'TopComb.NearlyNeighborly.goodmanBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.goodmanBound

#check @TopComb.NearlyNeighborly.goodmanBound_le_missingFaceCount
/--
info: 'TopComb.NearlyNeighborly.goodmanBound_le_missingFaceCount' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.goodmanBound_le_missingFaceCount

#check @TopComb.NearlyNeighborly.goodmanBound_eq_missingFaceCount_iff
/--
info: 'TopComb.NearlyNeighborly.goodmanBound_eq_missingFaceCount_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.goodmanBound_eq_missingFaceCount_iff

#check @TopComb.NearlyNeighborly.goodman_le_card_cliqueFinset
/--
info: 'TopComb.NearlyNeighborly.goodman_le_card_cliqueFinset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.goodman_le_card_cliqueFinset

#check @TopComb.NearlyNeighborly.goodman_eq_card_cliqueFinset_iff
/--
info: 'TopComb.NearlyNeighborly.goodman_eq_card_cliqueFinset_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.goodman_eq_card_cliqueFinset_iff

#check @TopComb.NearlyNeighborly.exists_goodman_eq_iff
/--
info: 'TopComb.NearlyNeighborly.exists_goodman_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.exists_goodman_eq_iff

#check @TopComb.NearlyNeighborly.goodman_le_missingFaceCount_two
/--
info: 'TopComb.NearlyNeighborly.goodman_le_missingFaceCount_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.goodman_le_missingFaceCount_two

#check @TopComb.NearlyNeighborly.fanoComplex_equality
/--
info: 'TopComb.NearlyNeighborly.fanoComplex_equality' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.fanoComplex_equality

#check @TopComb.NearlyNeighborly.IsNeighborlyComplex
/--
info: 'TopComb.NearlyNeighborly.IsNeighborlyComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.IsNeighborlyComplex

#check @TopComb.NearlyNeighborly.IsEulerian
/--
info: 'TopComb.NearlyNeighborly.IsEulerian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.IsEulerian

#check @TopComb.NearlyNeighborly.faceCount_eq_cyclic_sub
/--
info: 'TopComb.NearlyNeighborly.faceCount_eq_cyclic_sub' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.faceCount_eq_cyclic_sub

#check @TopComb.NearlyNeighborly.le_missingFaceCount_of_isEulerian
/--
info: 'TopComb.NearlyNeighborly.le_missingFaceCount_of_isEulerian' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.le_missingFaceCount_of_isEulerian

#check @TopComb.NearlyNeighborly.le_missingFaceCount_two_of_isEulerianSphere_four
/--
info: 'TopComb.NearlyNeighborly.le_missingFaceCount_two_of_isEulerianSphere_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.le_missingFaceCount_two_of_isEulerianSphere_four

#check @TopComb.NearlyNeighborly.le_missingFaceCount_two_of_isEulerianSphere_five
/--
info: 'TopComb.NearlyNeighborly.le_missingFaceCount_two_of_isEulerianSphere_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.le_missingFaceCount_two_of_isEulerianSphere_five

#check @TopComb.NearlyNeighborly.faceCount_one_lt_of_isFlag_four
/--
info: 'TopComb.NearlyNeighborly.faceCount_one_lt_of_isFlag_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.faceCount_one_lt_of_isFlag_four

#check @TopComb.NearlyNeighborly.faceCount_one_lt_of_isFlag_five
/--
info: 'TopComb.NearlyNeighborly.faceCount_one_lt_of_isFlag_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.faceCount_one_lt_of_isFlag_five

#check @TopComb.NearlyNeighborly.IsSewable
/--
info: 'TopComb.NearlyNeighborly.IsSewable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.IsSewable

#check @TopComb.NearlyNeighborly.sewSet
/--
info: 'TopComb.NearlyNeighborly.sewSet' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.sewSet

#check @TopComb.NearlyNeighborly.sewComplex
/--
info: 'TopComb.NearlyNeighborly.sewComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.sewComplex

#check @TopComb.NearlyNeighborly.IsSewable.isBalancedPair
/--
info: 'TopComb.NearlyNeighborly.IsSewable.isBalancedPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.IsSewable.isBalancedPair

#check @TopComb.NearlyNeighborly.IsBalancedPair.isNeighborlyOn
/--
info: 'TopComb.NearlyNeighborly.IsBalancedPair.isNeighborlyOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.IsBalancedPair.isNeighborlyOn

#check @TopComb.NearlyNeighborly.IsBalancedPair.hasMissingFacesOfCard
/--
info: 'TopComb.NearlyNeighborly.IsBalancedPair.hasMissingFacesOfCard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.IsBalancedPair.hasMissingFacesOfCard

#check @TopComb.NearlyNeighborly.link_sewComplex
/--
info: 'TopComb.NearlyNeighborly.link_sewComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.link_sewComplex

#check @TopComb.NearlyNeighborly.IsSewable.sew
/--
info: 'TopComb.NearlyNeighborly.IsSewable.sew' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.IsSewable.sew

#check @TopComb.NearlyNeighborly.exists_boundary_ridge
/--
info: 'TopComb.NearlyNeighborly.exists_boundary_ridge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.exists_boundary_ridge

#check @TopComb.NearlyNeighborly.exists_beyond
/--
info: 'TopComb.NearlyNeighborly.exists_beyond' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.exists_beyond

#check @TopComb.NearlyNeighborly.isSimplicialFacetSystem_sewFacets
/--
info: 'TopComb.NearlyNeighborly.isSimplicialFacetSystem_sewFacets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.isSimplicialFacetSystem_sewFacets

#check @TopComb.NearlyNeighborly.facesOf_sewFacets
/--
info: 'TopComb.NearlyNeighborly.facesOf_sewFacets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.facesOf_sewFacets

#check @TopComb.NearlyNeighborly.exists_isSewable_option
/--
info: 'TopComb.NearlyNeighborly.exists_isSewable_option' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.exists_isSewable_option

#check @TopComb.NearlyNeighborly.isSimplicialFacetSystem_doubled
/--
info: 'TopComb.NearlyNeighborly.isSimplicialFacetSystem_doubled' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.isSimplicialFacetSystem_doubled

#check @TopComb.NearlyNeighborly.mem_facesOf_doubledFacets
/--
info: 'TopComb.NearlyNeighborly.mem_facesOf_doubledFacets' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.mem_facesOf_doubledFacets

#check @TopComb.NearlyNeighborly.exists_isSewable_doubled
/--
info: 'TopComb.NearlyNeighborly.exists_isSewable_doubled' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.exists_isSewable_doubled

#check @TopComb.NearlyNeighborly.isSimplicialFacetSystem_ninePoints
/--
info: 'TopComb.NearlyNeighborly.isSimplicialFacetSystem_ninePoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.isSimplicialFacetSystem_ninePoints

#check @TopComb.NearlyNeighborly.hasMissingFacesOfCard_ninePoints
/--
info: 'TopComb.NearlyNeighborly.hasMissingFacesOfCard_ninePoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.hasMissingFacesOfCard_ninePoints

#check @TopComb.NearlyNeighborly.isSewable_ninePoints
/--
info: 'TopComb.NearlyNeighborly.isSewable_ninePoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.isSewable_ninePoints

#check @TopComb.NearlyNeighborly.exists_support_momentPoint
/--
info: 'TopComb.NearlyNeighborly.exists_support_momentPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.exists_support_momentPoint

#check @TopComb.NearlyNeighborly.isSimplicialFacetSystem_doubled_momentPoint
/--
info: 'TopComb.NearlyNeighborly.isSimplicialFacetSystem_doubled_momentPoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.isSimplicialFacetSystem_doubled_momentPoint

#check @TopComb.NearlyNeighborly.exists_facetSystem_add
/--
info: 'TopComb.NearlyNeighborly.exists_facetSystem_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.exists_facetSystem_add

#check @TopComb.NearlyNeighborly.exists_neighborly_polytope_missing_dim_eq
/--
info: 'TopComb.NearlyNeighborly.exists_neighborly_polytope_missing_dim_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.exists_neighborly_polytope_missing_dim_eq

#check @TopComb.NearlyNeighborly.exists_neighborly_sphere_missingFaceCount_eq_zero
/--
info: 'TopComb.NearlyNeighborly.exists_neighborly_sphere_missingFaceCount_eq_zero' depends on
axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.exists_neighborly_sphere_missingFaceCount_eq_zero

#check @TopComb.NearlyNeighborly.ncard_isMissingFour_edgeSew
/--
info: 'TopComb.NearlyNeighborly.ncard_isMissingFour_edgeSew' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.ncard_isMissingFour_edgeSew

#check @TopComb.NearlyNeighborly.isOpenTriangle_edgeSew_iff
/--
info: 'TopComb.NearlyNeighborly.isOpenTriangle_edgeSew_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.isOpenTriangle_edgeSew_iff

#check @TopComb.NearlyNeighborly.HasEdgePair.sew_fst
/--
info: 'TopComb.NearlyNeighborly.HasEdgePair.sew_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.HasEdgePair.sew_fst

#check @TopComb.NearlyNeighborly.HasEdgePair.sew_snd
/--
info: 'TopComb.NearlyNeighborly.HasEdgePair.sew_snd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.HasEdgePair.sew_snd

#check @TopComb.NearlyNeighborly.exists_facetSystem_edgeSew
/--
info: 'TopComb.NearlyNeighborly.exists_facetSystem_edgeSew' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.exists_facetSystem_edgeSew

#check @TopComb.NearlyNeighborly.HasPair.add
/--
info: 'TopComb.NearlyNeighborly.HasPair.add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.HasPair.add

#check @TopComb.NearlyNeighborly.hasPair_firstPoints
/--
info: 'TopComb.NearlyNeighborly.hasPair_firstPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.hasPair_firstPoints

#check @TopComb.NearlyNeighborly.hasPair_secondPoints
/--
info: 'TopComb.NearlyNeighborly.hasPair_secondPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.hasPair_secondPoints

#check @TopComb.NearlyNeighborly.hasPair_thirdPoints
/--
info: 'TopComb.NearlyNeighborly.hasPair_thirdPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.hasPair_thirdPoints

#check @TopComb.NearlyNeighborly.hasPair_fourthPoints
/--
info: 'TopComb.NearlyNeighborly.hasPair_fourthPoints' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.hasPair_fourthPoints

#check @TopComb.NearlyNeighborly.exists_hasPair
/--
info: 'TopComb.NearlyNeighborly.exists_hasPair' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.exists_hasPair

#check @TopComb.NearlyNeighborly.exists_facetSystem_missing_four
/--
info: 'TopComb.NearlyNeighborly.exists_facetSystem_missing_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.exists_facetSystem_missing_four

#check @TopComb.NearlyNeighborly.missingFaceCount_three_boundaryComplex
/--
info: 'TopComb.NearlyNeighborly.missingFaceCount_three_boundaryComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.missingFaceCount_three_boundaryComplex

#check @TopComb.NearlyNeighborly.exists_neighborly_polytope_missing_four_eq
/--
info: 'TopComb.NearlyNeighborly.exists_neighborly_polytope_missing_four_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.exists_neighborly_polytope_missing_four_eq

#check @TopComb.NearlyNeighborly.exists_neighborly_sphere_missingFaceCount_three_eq
/--
info: 'TopComb.NearlyNeighborly.exists_neighborly_sphere_missingFaceCount_three_eq' depends on
axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.exists_neighborly_sphere_missingFaceCount_three_eq

#check @TopComb.NearlyNeighborly.exists_small_relation
/--
info: 'TopComb.NearlyNeighborly.exists_small_relation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.exists_small_relation

#check @TopComb.NearlyNeighborly.isSupportedOn_of_forall_erase
/--
info: 'TopComb.NearlyNeighborly.isSupportedOn_of_forall_erase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.isSupportedOn_of_forall_erase

#check @TopComb.NearlyNeighborly.isSupportedOn_erase_of_forall
/--
info: 'TopComb.NearlyNeighborly.isSupportedOn_erase_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.isSupportedOn_erase_of_forall

#check @TopComb.NearlyNeighborly.eventually_isExactOn
/--
info: 'TopComb.NearlyNeighborly.eventually_isExactOn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.eventually_isExactOn

#check @TopComb.NearlyNeighborly.exists_isGenericOn_of_isPolytopal
/--
info: 'TopComb.NearlyNeighborly.exists_isGenericOn_of_isPolytopal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.exists_isGenericOn_of_isPolytopal

#check @TopComb.NearlyNeighborly.Realizes.isMinimalNonFace_link_iff
/--
info: 'TopComb.NearlyNeighborly.Realizes.isMinimalNonFace_link_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.Realizes.isMinimalNonFace_link_iff

#check @TopComb.NearlyNeighborly.exists_realizes
/--
info: 'TopComb.NearlyNeighborly.exists_realizes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.exists_realizes

#check @TopComb.NearlyNeighborly.missingFaceCount_link_of_isPolytopal
/--
info: 'TopComb.NearlyNeighborly.missingFaceCount_link_of_isPolytopal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.missingFaceCount_link_of_isPolytopal

#check @TopComb.NearlyNeighborly.not_isPolytopal_of_missingFaceCount_link_ne
/--
info: 'TopComb.NearlyNeighborly.not_isPolytopal_of_missingFaceCount_link_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.not_isPolytopal_of_missingFaceCount_link_ne

#check @TopComb.NearlyNeighborly.not_isPolytopal_of_homeomorph_sphere
/--
info: 'TopComb.NearlyNeighborly.not_isPolytopal_of_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.not_isPolytopal_of_homeomorph_sphere

#check @TopComb.NearlyNeighborly.exists_isMinimalNonFace_link_of_isPolytopal
/--
info: 'TopComb.NearlyNeighborly.exists_isMinimalNonFace_link_of_isPolytopal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.exists_isMinimalNonFace_link_of_isPolytopal

#check @TopComb.NearlyNeighborly.not_isPolytopal_of_forall_card_eq
/--
info: 'TopComb.NearlyNeighborly.not_isPolytopal_of_forall_card_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.not_isPolytopal_of_forall_card_eq

#check @TopComb.NearlyNeighborly.isCombinatorialSphere_grunbaumSreedharan
/--
info: 'TopComb.NearlyNeighborly.isCombinatorialSphere_grunbaumSreedharan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.isCombinatorialSphere_grunbaumSreedharan

#check @TopComb.NearlyNeighborly.isNeighborlyComplex_grunbaumSreedharan
/--
info: 'TopComb.NearlyNeighborly.isNeighborlyComplex_grunbaumSreedharan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.isNeighborlyComplex_grunbaumSreedharan

#check @TopComb.NearlyNeighborly.missingFaceCount_link_grunbaumSreedharan
/--
info: 'TopComb.NearlyNeighborly.missingFaceCount_link_grunbaumSreedharan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.missingFaceCount_link_grunbaumSreedharan

#check @TopComb.NearlyNeighborly.not_isPolytopal_grunbaumSreedharan
/--
info: 'TopComb.NearlyNeighborly.not_isPolytopal_grunbaumSreedharan' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NearlyNeighborly.not_isPolytopal_grunbaumSreedharan
