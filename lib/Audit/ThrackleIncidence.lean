import TopComb.Combinatorics.Fisher
import TopComb.Combinatorics.ProjectivePlane
import TopComb.Convex.Parabola
import TopComb.Convex.Trace

/-!
# Axiom audit: ThrackleIncidence

Statements and transitive axiom checks for the nonuniform Fisher inequality, finite projective
planes, planar convex position and convex-hull traces used by arXiv:1608.04279.
-/

#check TopComb.card_le_of_injective_pairwise_inter

/--
info: 'TopComb.card_le_of_injective_pairwise_inter' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_of_injective_pairwise_inter

#check TopComb.card_le_of_distinct_traces

/--
info: 'TopComb.card_le_of_distinct_traces' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_of_distinct_traces

#check TopComb.projectivePlane_line_nontrivial

/--
info: 'TopComb.projectivePlane_line_nontrivial' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projectivePlane_line_nontrivial

#check TopComb.projectivePlane_line_set_injective

/--
info: 'TopComb.projectivePlane_line_set_injective' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.projectivePlane_line_set_injective

#check TopComb.parabola_mem_convexHull_iff

/--
info: 'TopComb.parabola_mem_convexHull_iff' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.parabola_mem_convexHull_iff

#check TopComb.exists_convex_position_plane

/--
info: 'TopComb.exists_convex_position_plane' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_convex_position_plane

#check TopComb.convexHull_inter_eq_of_subset

/--
info: 'TopComb.convexHull_inter_eq_of_subset' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.convexHull_inter_eq_of_subset

#check TopComb.injective_convexHull_inter

/--
info: 'TopComb.injective_convexHull_inter' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_convexHull_inter
