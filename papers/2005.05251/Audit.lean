import BeyondPrimePowers
import TopComb.Volovikov.FreeRepresentation

/-!
# Statement and axiom audit for arXiv:2005.05251

The definitions of the package, its results, and the library results it cites for Lemmas 2.1,
2.2, Theorem 2.3 and the iterated join depend only on Lean's three standard axioms.
-/

#check BeyondPrimePowers.IsShiftInvariant
#check BeyondPrimePowers.IsIndependent
#check BeyondPrimePowers.joinCoords
#check BeyondPrimePowers.DiagonalProperty
#check BeyondPrimePowers.Theorem11
#check BeyondPrimePowers.graphSkeleton
#check BeyondPrimePowers.threeCycle
#check BeyondPrimePowers.Surrounds
#check BeyondPrimePowers.Corollary12
#check BeyondPrimePowers.Conjecture_6_3
#check BeyondPrimePowers.IsKnownCase
#check BeyondPrimePowers.linStablePre
#check BeyondPrimePowers.cycStablePre

#check BeyondPrimePowers.corollary_2_4
/--
info: 'BeyondPrimePowers.corollary_2_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.corollary_2_4

#check BeyondPrimePowers.diagonalProperty_of_isConnBelow
/--
info: 'BeyondPrimePowers.diagonalProperty_of_isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.diagonalProperty_of_isConnBelow

#check BeyondPrimePowers.theorem_3_1
/--
info: 'BeyondPrimePowers.theorem_3_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_3_1

#check BeyondPrimePowers.theorem_1_1_of_isPrimePow
/--
info: 'BeyondPrimePowers.theorem_1_1_of_isPrimePow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_1_1_of_isPrimePow

#check BeyondPrimePowers.theorem_1_1_of_isPrimePow_succ
/--
info: 'BeyondPrimePowers.theorem_1_1_of_isPrimePow_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_1_1_of_isPrimePow_succ

#check BeyondPrimePowers.theorem_1_1_of_prime
/--
info: 'BeyondPrimePowers.theorem_1_1_of_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_1_1_of_prime

#check BeyondPrimePowers.theorem_1_1_of_isKnownCase
/--
info: 'BeyondPrimePowers.theorem_1_1_of_isKnownCase' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_1_1_of_isKnownCase

#check BeyondPrimePowers.isKnownCase_of_le_33
/--
info: 'BeyondPrimePowers.isKnownCase_of_le_33' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.isKnownCase_of_le_33

#check BeyondPrimePowers.theorem_1_1_of_le_33
/--
info: 'BeyondPrimePowers.theorem_1_1_of_le_33' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_1_1_of_le_33

#check BeyondPrimePowers.lemma_4_1
/--
info: 'BeyondPrimePowers.lemma_4_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.lemma_4_1

#check BeyondPrimePowers.remark_4_2
/--
info: 'BeyondPrimePowers.remark_4_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.remark_4_2

#check BeyondPrimePowers.theorem_4_3
/--
info: 'BeyondPrimePowers.theorem_4_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_4_3

#check BeyondPrimePowers.exists_disjoint_shift
/--
info: 'BeyondPrimePowers.exists_disjoint_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.exists_disjoint_shift

#check BeyondPrimePowers.corollary_4_4
/--
info: 'BeyondPrimePowers.corollary_4_4' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.corollary_4_4

#check BeyondPrimePowers.theorem_4_5_le
/--
info: 'BeyondPrimePowers.theorem_4_5_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_4_5_le

#check BeyondPrimePowers.linStablePre_add
/--
info: 'BeyondPrimePowers.linStablePre_add' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.linStablePre_add

#check BeyondPrimePowers.linStablePre_eq_bot_or_isConnBelow
/--
info: 'BeyondPrimePowers.linStablePre_eq_bot_or_isConnBelow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.linStablePre_eq_bot_or_isConnBelow

#check BeyondPrimePowers.claim_5_2
/--
info: 'BeyondPrimePowers.claim_5_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.claim_5_2

#check BeyondPrimePowers.exists_stable_superset_card
/--
info: 'BeyondPrimePowers.exists_stable_superset_card' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.exists_stable_superset_card

#check BeyondPrimePowers.corollary_5_3
/--
info: 'BeyondPrimePowers.corollary_5_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.corollary_5_3

#check BeyondPrimePowers.claim_5_6
/--
info: 'BeyondPrimePowers.claim_5_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.claim_5_6

#check BeyondPrimePowers.theorem_6_1_of
/--
info: 'BeyondPrimePowers.theorem_6_1_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_6_1_of

#check BeyondPrimePowers.theorem_6_1
/--
info: 'BeyondPrimePowers.theorem_6_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_6_1

#check BeyondPrimePowers.theorem_6_2_of
/--
info: 'BeyondPrimePowers.theorem_6_2_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_6_2_of

#check BeyondPrimePowers.theorem_6_2
/--
info: 'BeyondPrimePowers.theorem_6_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.theorem_6_2

#check TopComb.isConnBelow_join
/--
info: 'TopComb.isConnBelow_join' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_join

#check TopComb.isConnBelow_poly_sup
/--
info: 'TopComb.isConnBelow_poly_sup' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_poly_sup

#check TopComb.exists_eq_zero_of_freeRepresentation
/--
info: 'TopComb.exists_eq_zero_of_freeRepresentation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_eq_zero_of_freeRepresentation

#check TopComb.isConnBelow_iJoin_const
/--
info: 'TopComb.isConnBelow_iJoin_const' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isConnBelow_iJoin_const

#check TopComb.exists_imagesMeet_of_cyclic
/--
info: 'TopComb.exists_imagesMeet_of_cyclic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_imagesMeet_of_cyclic

/-! ## Winding numbers for the planar drawing -/

#check BeyondPrimePowers.Birch.Drawing.isSimpleLoop_triangle
/--
info: 'BeyondPrimePowers.Birch.Drawing.isSimpleLoop_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Drawing.isSimpleLoop_triangle

#check BeyondPrimePowers.Birch.Drawing.dense_compl_trace
/--
info: 'BeyondPrimePowers.Birch.Drawing.dense_compl_trace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Drawing.dense_compl_trace

#check BeyondPrimePowers.Birch.Drawing.triangleIndex_eq_winding
/--
info: 'BeyondPrimePowers.Birch.Drawing.triangleIndex_eq_winding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Drawing.triangleIndex_eq_winding

#check BeyondPrimePowers.Birch.Drawing.triangleIndex_bound
/--
info: 'BeyondPrimePowers.Birch.Drawing.triangleIndex_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Drawing.triangleIndex_bound

#check BeyondPrimePowers.Birch.Drawing.triangleIndex_odd_iff
/--
info: 'BeyondPrimePowers.Birch.Drawing.triangleIndex_odd_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Drawing.triangleIndex_odd_iff

#check BeyondPrimePowers.Birch.Drawing.vertexTransport_square
/--
info: 'BeyondPrimePowers.Birch.Drawing.vertexTransport_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Drawing.vertexTransport_square

#check BeyondPrimePowers.Birch.Drawing.no_link_fiveCycle
/--
info: 'BeyondPrimePowers.Birch.Drawing.no_link_fiveCycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Drawing.no_link_fiveCycle

/-! ## Triangle packings and component labels -/

#check BeyondPrimePowers.Birch.TriangleConfig.hasChoice
/--
info: 'BeyondPrimePowers.Birch.TriangleConfig.hasChoice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.TriangleConfig.hasChoice

#check BeyondPrimePowers.Birch.EdgeLabel.choose_triangle_edge
/--
info: 'BeyondPrimePowers.Birch.EdgeLabel.choose_triangle_edge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.EdgeLabel.choose_triangle_edge

#check BeyondPrimePowers.Birch.EdgeLabel.exists_matchingFrame
/--
info: 'BeyondPrimePowers.Birch.EdgeLabel.exists_matchingFrame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.EdgeLabel.exists_matchingFrame

#check BeyondPrimePowers.Birch.Optimal.covered_subset
/--
info: 'BeyondPrimePowers.Birch.Optimal.covered_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Optimal.covered_subset

#check BeyondPrimePowers.Birch.Optimal.internal_label_zero
/--
info: 'BeyondPrimePowers.Birch.Optimal.internal_label_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Optimal.internal_label_zero

#check BeyondPrimePowers.Birch.Optimal.end_tip_zero
/--
info: 'BeyondPrimePowers.Birch.Optimal.end_tip_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Optimal.end_tip_zero

#check BeyondPrimePowers.Birch.MatchingFrame.exists_larger_oddPacking
/--
info: 'BeyondPrimePowers.Birch.MatchingFrame.exists_larger_oddPacking' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.MatchingFrame.exists_larger_oddPacking

#check BeyondPrimePowers.Birch.EdgeLabel.exists_switch_no_matching
/--
info: 'BeyondPrimePowers.Birch.EdgeLabel.exists_switch_no_matching' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.EdgeLabel.exists_switch_no_matching

#check BeyondPrimePowers.Birch.EdgeLabel.exists_componentLabels
/--
info: 'BeyondPrimePowers.Birch.EdgeLabel.exists_componentLabels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.EdgeLabel.exists_componentLabels

#check BeyondPrimePowers.Birch.ComponentLabels.deficit_on
/--
info: 'BeyondPrimePowers.Birch.ComponentLabels.deficit_on' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.ComponentLabels.deficit_on

#check BeyondPrimePowers.Birch.ComponentLabels.card_fiber_le
/--
info: 'BeyondPrimePowers.Birch.ComponentLabels.card_fiber_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.ComponentLabels.card_fiber_le

#check BeyondPrimePowers.Birch.Drawing.exists_viewpoint_labels
/--
info: 'BeyondPrimePowers.Birch.Drawing.exists_viewpoint_labels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Drawing.exists_viewpoint_labels

#check BeyondPrimePowers.Birch.exists_majority_color
/--
info: 'BeyondPrimePowers.Birch.exists_majority_color' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.exists_majority_color

#check BeyondPrimePowers.Birch.Drawing.exists_localRegion_ball
/--
info: 'BeyondPrimePowers.Birch.Drawing.exists_localRegion_ball' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Drawing.exists_localRegion_ball

#check BeyondPrimePowers.Birch.Drawing.Viewpoint.exists_pathBit_majority
/--
info: 'BeyondPrimePowers.Birch.Drawing.Viewpoint.exists_pathBit_majority' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Drawing.Viewpoint.exists_pathBit_majority

#check BeyondPrimePowers.Birch.Drawing.Viewpoint.majorityBit_cycle
/--
info: 'BeyondPrimePowers.Birch.Drawing.Viewpoint.majorityBit_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Drawing.Viewpoint.majorityBit_cycle

#check BeyondPrimePowers.Birch.Drawing.Viewpoint.majorityBit_eq_of_convex
/--
info: 'BeyondPrimePowers.Birch.Drawing.Viewpoint.majorityBit_eq_of_convex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Drawing.Viewpoint.majorityBit_eq_of_convex

#check BeyondPrimePowers.Birch.Drawing.Viewpoint.chordBit_cell
/--
info: 'BeyondPrimePowers.Birch.Drawing.Viewpoint.chordBit_cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Drawing.Viewpoint.chordBit_cell

#check BeyondPrimePowers.Birch.grid_boundary_sum_eq_zero
/--
info: 'BeyondPrimePowers.Birch.grid_boundary_sum_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.grid_boundary_sum_eq_zero

#check BeyondPrimePowers.Birch.Drawing.exists_diskMesh
/--
info: 'BeyondPrimePowers.Birch.Drawing.exists_diskMesh' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Drawing.exists_diskMesh

#check BeyondPrimePowers.Birch.Drawing.exists_mesh_boundary_sum_eq_zero
/--
info: 'BeyondPrimePowers.Birch.Drawing.exists_mesh_boundary_sum_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Drawing.exists_mesh_boundary_sum_eq_zero

#check BeyondPrimePowers.Birch.angleChange_movingDirection_polarBoundary
/--
info: 'BeyondPrimePowers.Birch.angleChange_movingDirection_polarBoundary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.angleChange_movingDirection_polarBoundary

#check BeyondPrimePowers.Birch.Drawing.polar_boundary_transport_sum
/--
info: 'BeyondPrimePowers.Birch.Drawing.polar_boundary_transport_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Drawing.polar_boundary_transport_sum

#check BeyondPrimePowers.Birch.Drawing.exists_inside_packing
/--
info: 'BeyondPrimePowers.Birch.Drawing.exists_inside_packing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.Birch.Drawing.exists_inside_packing

#check BeyondPrimePowers.corollary_1_2_strict
/--
info: 'BeyondPrimePowers.corollary_1_2_strict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.corollary_1_2_strict

#check BeyondPrimePowers.corollary_1_2
/--
info: 'BeyondPrimePowers.corollary_1_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.corollary_1_2

#check BeyondPrimePowers.planar_triples
/--
info: 'BeyondPrimePowers.planar_triples' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BeyondPrimePowers.planar_triples
