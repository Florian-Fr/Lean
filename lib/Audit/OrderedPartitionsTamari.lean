module

import TopComb.Polytopes.Main

/-! Ordered partitions and the permutohedron; flips, the graph of the associahedron and the Tamari order.
Each `#print axioms` is guarded to list at most Lean's three standard axioms. -/

#check @TopComb.Polytopes.chainOrderedPartition
/--
info: 'TopComb.Polytopes.chainOrderedPartition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.chainOrderedPartition

#check @TopComb.Polytopes.orderedPartitionFaceOrderIso
/--
info: 'TopComb.Polytopes.orderedPartitionFaceOrderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.orderedPartitionFaceOrderIso

#check @TopComb.Polytopes.permPoint_mem_orderedPartitionFace_iff
/--
info: 'TopComb.Polytopes.permPoint_mem_orderedPartitionFace_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.permPoint_mem_orderedPartitionFace_iff

#check @TopComb.Polytopes.affineDim_orderedPartitionFace
/--
info: 'TopComb.Polytopes.affineDim_orderedPartitionFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.affineDim_orderedPartitionFace

#check @TopComb.Polytopes.permutohedron_eq_image_zonotope
/--
info: 'TopComb.Polytopes.permutohedron_eq_image_zonotope' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.permutohedron_eq_image_zonotope

#check @TopComb.Polytopes.TightSystem.isFace_segment_iff
/--
info: 'TopComb.Polytopes.TightSystem.isFace_segment_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.TightSystem.isFace_segment_iff

#check @TopComb.Polytopes.triangulationEquiv
/--
info: 'TopComb.Polytopes.triangulationEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.triangulationEquiv

#check @TopComb.Polytopes.graph_associahedron_adj_iff
/--
info: 'TopComb.Polytopes.graph_associahedron_adj_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.graph_associahedron_adj_iff

#check @TopComb.Polytopes.card_inter_add_one_iff
/--
info: 'TopComb.Polytopes.card_inter_add_one_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.card_inter_add_one_iff

#check @TopComb.Polytopes.IsUpFlip.lt
/--
info: 'TopComb.Polytopes.IsUpFlip.lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.IsUpFlip.lt
