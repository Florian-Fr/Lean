module

import TopComb.Polytopes.BlindMani

/-! The graph of a polytope: Balinski's theorem and the theorem of Blind and Mani.
Each `#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TopComb.Polytopes.sub_mem_hull_neighbors
/--
info: 'TopComb.Polytopes.sub_mem_hull_neighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.sub_mem_hull_neighbors

#check @TopComb.Polytopes.exists_adj_lt
/--
info: 'TopComb.Polytopes.exists_adj_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_adj_lt

#check @TopComb.Polytopes.affineDim_le_card_neighbors
/--
info: 'TopComb.Polytopes.affineDim_le_card_neighbors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.affineDim_le_card_neighbors

#check @TopComb.Polytopes.connected_graph
/--
info: 'TopComb.Polytopes.connected_graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.connected_graph

#check @TopComb.Polytopes.isVertexConnected_graph
/--
info: 'TopComb.Polytopes.isVertexConnected_graph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isVertexConnected_graph

#check @TopComb.Polytopes.isGood_iff
/--
info: 'TopComb.Polytopes.isGood_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.isGood_iff

#check @TopComb.Polytopes.IsSimpleFaceSystem.unique
/--
info: 'TopComb.Polytopes.IsSimpleFaceSystem.unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsSimpleFaceSystem.unique

#check @TopComb.Polytopes.IsSimple.exists_face
/--
info: 'TopComb.Polytopes.IsSimple.exists_face' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsSimple.exists_face

#check @TopComb.Polytopes.exists_orderIso_of_graph_iso
/--
info: 'TopComb.Polytopes.exists_orderIso_of_graph_iso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_orderIso_of_graph_iso
