import TopComb.Incidences.Overview

/-!
# Axiom audit: Incidences

Statements and transitive axiom checks for the crossing lemma, the theorem of Szemerédi and Trotter,
unit distances, sums and products, k-sets, and points in convex position.
-/

#check TopComb.Incidences.CrossingDrawing.card_le_add_ncard_crossingPairs

/-- info: 'TopComb.Incidences.CrossingDrawing.card_le_add_ncard_crossingPairs' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.CrossingDrawing.card_le_add_ncard_crossingPairs

#check TopComb.Incidences.CrossingDrawing.card_pow_three_le_of_multiplicity

/-- info: 'TopComb.Incidences.CrossingDrawing.card_pow_three_le_of_multiplicity' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.CrossingDrawing.card_pow_three_le_of_multiplicity

#check TopComb.Incidences.CrossingDrawing.card_pow_three_le

/-- info: 'TopComb.Incidences.CrossingDrawing.card_pow_three_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.CrossingDrawing.card_pow_three_le

#check TopComb.Incidences.CrossingDrawing.card_edgeSet_pow_three_le

/-- info: 'TopComb.Incidences.CrossingDrawing.card_edgeSet_pow_three_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.CrossingDrawing.card_edgeSet_pow_three_le

#check TopComb.Incidences.card_edgeSet_pow_three_le_segmentDrawing

/-- info: 'TopComb.Incidences.card_edgeSet_pow_three_le_segmentDrawing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.card_edgeSet_pow_three_le_segmentDrawing

#check TopComb.Incidences.ncard_crossingPairs_affMap

/-- info: 'TopComb.Incidences.ncard_crossingPairs_affMap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.ncard_crossingPairs_affMap

#check TopComb.Incidences.card_incidences_curves_le

/-- info: 'TopComb.Incidences.card_incidences_curves_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.card_incidences_curves_le

#check TopComb.Incidences.szemeredi_trotter

/-- info: 'TopComb.Incidences.szemeredi_trotter' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.szemeredi_trotter

#check TopComb.Incidences.card_richLines_le

/-- info: 'TopComb.Incidences.card_richLines_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.card_richLines_le

#check TopComb.Incidences.card_le_of_forall_le_card_lines

/-- info: 'TopComb.Incidences.card_le_of_forall_le_card_lines' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.card_le_of_forall_le_card_lines

#check TopComb.Incidences.card_distPairs_le

/-- info: 'TopComb.Incidences.card_distPairs_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.card_distPairs_le

#check TopComb.Incidences.card_sub_one_le_card_distances_mul

/-- info: 'TopComb.Incidences.card_sub_one_le_card_distances_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.card_sub_one_le_card_distances_mul

#check TopComb.Incidences.card_pow_five_le

/-- info: 'TopComb.Incidences.card_pow_five_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.card_pow_five_le

#check TopComb.Incidences.rpow_card_le_max

/-- info: 'TopComb.Incidences.rpow_card_le_max' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.rpow_card_le_max

#check TopComb.Incidences.exists_cup_or_cap

/-- info: 'TopComb.Incidences.exists_cup_or_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.exists_cup_or_cap

#check TopComb.Incidences.erdos_szekeres

/-- info: 'TopComb.Incidences.erdos_szekeres' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.erdos_szekeres

#check TopComb.Incidences.exists_no_cup_no_cap

/-- info: 'TopComb.Incidences.exists_no_cup_no_cap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.exists_no_cup_no_cap

#check TopComb.Incidences.exists_card_eq_two_pow_forall_card_lt

/-- info: 'TopComb.Incidences.exists_card_eq_two_pow_forall_card_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.exists_card_eq_two_pow_forall_card_lt

#check TopComb.Incidences.exists_convex_chains

/-- info: 'TopComb.Incidences.exists_convex_chains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.exists_convex_chains

#check TopComb.Incidences.exists_concave_chains

/-- info: 'TopComb.Incidences.exists_concave_chains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.exists_concave_chains

#check TopComb.Incidences.card_crossing_kEdges_le

/-- info: 'TopComb.Incidences.card_crossing_kEdges_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.card_crossing_kEdges_le

#check TopComb.Incidences.card_kEdge_pow_three_le

/-- info: 'TopComb.Incidences.card_kEdge_pow_three_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.card_kEdge_pow_three_le

#check TopComb.Incidences.card_directedKEdges_le

/-- info: 'TopComb.Incidences.card_directedKEdges_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.card_directedKEdges_le

#check TopComb.Incidences.card_kSets_le

/-- info: 'TopComb.Incidences.card_kSets_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.card_kSets_le

#check TopComb.Incidences.exists_convexIndependent_five

/-- info: 'TopComb.Incidences.exists_convexIndependent_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.exists_convexIndependent_five

#check TopComb.Incidences.exists_eight_points_no_five

/-- info: 'TopComb.Incidences.exists_eight_points_no_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.exists_eight_points_no_five
