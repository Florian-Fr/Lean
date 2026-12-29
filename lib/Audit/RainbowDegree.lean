import TopComb.Polytope.RainbowDegree

/-! # Axiom audit of the library: rainbow facets and vertex degrees of the boundary

Prints main results of the library and checks that each of them depends on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with
`lake env lean -DwarningAsError=true Audit/RainbowDegree.lean`. -/

#check TopComb.Pseudomanifold.exists_card_biUnion_add_card_filter_le
/-- info: 'TopComb.Pseudomanifold.exists_card_biUnion_add_card_filter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.exists_card_biUnion_add_card_filter_le

#check TopComb.Pseudomanifold.even_card_filter_odd
/-- info: 'TopComb.Pseudomanifold.even_card_filter_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.even_card_filter_odd

#check TopComb.Pseudomanifold.exists_stronglyConnected_subfamily
/-- info: 'TopComb.Pseudomanifold.exists_stronglyConnected_subfamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.exists_stronglyConnected_subfamily

#check TopComb.Pseudomanifold.ncard_rainbowFacet_superset_mod_two
/-- info: 'TopComb.Pseudomanifold.ncard_rainbowFacet_superset_mod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.ncard_rainbowFacet_superset_mod_two

#check TopComb.Pseudomanifold.odd_ncard_rainbowFacet_superset_iff
/-- info: 'TopComb.Pseudomanifold.odd_ncard_rainbowFacet_superset_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.odd_ncard_rainbowFacet_superset_iff

#check TopComb.Pseudomanifold.exists_numVertices_add_degree_le_rainbowColorSets
/-- info: 'TopComb.Pseudomanifold.exists_numVertices_add_degree_le_rainbowColorSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.exists_numVertices_add_degree_le_rainbowColorSets

#check TopComb.Pseudomanifold.numVertices_add_le_rainbowColorSets
/-- info: 'TopComb.Pseudomanifold.numVertices_add_le_rainbowColorSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Pseudomanifold.numVertices_add_le_rainbowColorSets

#check TopComb.Polytope.ncard_extremePoints_add_le_rainbowColorSets
/-- info: 'TopComb.Polytope.ncard_extremePoints_add_le_rainbowColorSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytope.ncard_extremePoints_add_le_rainbowColorSets

/-- info: 'TopComb.Pseudomanifold.card_le_mul_card_filter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopComb.Pseudomanifold.card_le_mul_card_filter
