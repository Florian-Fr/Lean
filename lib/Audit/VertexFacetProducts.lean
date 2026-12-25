import TopComb.Convex.VertexFacetProduct
import TopComb.Convex.HannerPolytopes

/-! # Axiom audit: the numbers of vertices and facets of polytopes

Prints main results and checks that each of them depends on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/VertexFacetProducts.lean`.

Source: T. Milo, *On the Figiel–Lindenstrauss–Milman inequality*, arXiv:2504.13571. -/

#check TopComb.card_signVec_inner_ge_le
#check TopComb.card_mul_sq_le_log_card
#check TopComb.sq_card_le_log_card_mul_log_card
#check TopComb.finite_polytopeFacets
#check TopComb.polytopeFacets_ncard_le
#check TopComb.extremePoints_polar_ncard_le
#check TopComb.sq_card_le_log_vertices_mul_log_facets
#check TopComb.HasBalancedPair.dual
#check TopComb.HasBalancedPair.prod
#check TopComb.HasBalancedPair.sum
#check TopComb.exists_polytope_log_card_vertices_facets
#check TopComb.exists_polytope_card_vertices_facets_le

/-- info: 'TopComb.card_signVec_inner_ge_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.card_signVec_inner_ge_le

/-- info: 'TopComb.card_mul_sq_le_log_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.card_mul_sq_le_log_card

/-- info: 'TopComb.sq_card_le_log_card_mul_log_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.sq_card_le_log_card_mul_log_card

/-- info: 'TopComb.finite_polytopeFacets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.finite_polytopeFacets

/-- info: 'TopComb.polytopeFacets_ncard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.polytopeFacets_ncard_le

/-- info: 'TopComb.extremePoints_polar_ncard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.extremePoints_polar_ncard_le

/-- info: 'TopComb.sq_card_le_log_vertices_mul_log_facets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.sq_card_le_log_vertices_mul_log_facets

/-- info: 'TopComb.HasBalancedPair.dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HasBalancedPair.dual

/-- info: 'TopComb.HasBalancedPair.prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HasBalancedPair.prod

/-- info: 'TopComb.HasBalancedPair.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.HasBalancedPair.sum

/-- info: 'TopComb.exists_polytope_log_card_vertices_facets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_polytope_log_card_vertices_facets

/-- info: 'TopComb.exists_polytope_card_vertices_facets_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.exists_polytope_card_vertices_facets_le
