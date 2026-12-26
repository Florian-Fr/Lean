import TopComb.ConnectedPartitions.Overview

/-! Axiom audit for partitions of graphs into connected parts (`TopComb.ConnectedPartitions`). -/

#check @TopComb.ConnectedPartitions.exists_rounding
/--
info: 'TopComb.ConnectedPartitions.exists_rounding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.exists_rounding

#check @TopComb.ConnectedPartitions.exists_eq_of_faces
/--
info: 'TopComb.ConnectedPartitions.exists_eq_of_faces' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.exists_eq_of_faces

#check @TopComb.ConnectedPartitions.apexGraph_adj_some
/--
info: 'TopComb.ConnectedPartitions.apexGraph_adj_some' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.apexGraph_adj_some

#check @TopComb.ConnectedPartitions.apexGraph_adj_none
/--
info: 'TopComb.ConnectedPartitions.apexGraph_adj_none' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.apexGraph_adj_none

#check @TopComb.ConnectedPartitions.apexGraph_mono
/--
info: 'TopComb.ConnectedPartitions.apexGraph_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.apexGraph_mono

#check @TopComb.ConnectedPartitions.isVertexReachable_apexGraph
/--
info: 'TopComb.ConnectedPartitions.isVertexReachable_apexGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.isVertexReachable_apexGraph

#check @TopComb.ConnectedPartitions.IsBranchMap.mono
/--
info: 'TopComb.ConnectedPartitions.IsBranchMap.mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.IsBranchMap.mono

#check @TopComb.ConnectedPartitions.exists_isBranchMap
/--
info: 'TopComb.ConnectedPartitions.exists_isBranchMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.exists_isBranchMap

#check @TopComb.ConnectedPartitions.IsBranchMap.eq_of_mem
/--
info: 'TopComb.ConnectedPartitions.IsBranchMap.eq_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.IsBranchMap.eq_of_mem

#check @TopComb.ConnectedPartitions.IsBranchMap.mem
/--
info: 'TopComb.ConnectedPartitions.IsBranchMap.mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.IsBranchMap.mem

#check @TopComb.ConnectedPartitions.IsBranchMap.reachable
/--
info: 'TopComb.ConnectedPartitions.IsBranchMap.reachable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.IsBranchMap.reachable

#check @TopComb.ConnectedPartitions.connected_of_mixed
/--
info: 'TopComb.ConnectedPartitions.connected_of_mixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.connected_of_mixed

#check @TopComb.ConnectedPartitions.isBranching_mono
/--
info: 'TopComb.ConnectedPartitions.isBranching_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.isBranching_mono

#check @TopComb.ConnectedPartitions.connected_apexGraph
/--
info: 'TopComb.ConnectedPartitions.connected_apexGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.connected_apexGraph

#check @TopComb.ConnectedPartitions.rank_apexGraph
/--
info: 'TopComb.ConnectedPartitions.rank_apexGraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.rank_apexGraph

#check @TopComb.ConnectedPartitions.treeCells_mono
/--
info: 'TopComb.ConnectedPartitions.treeCells_mono' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.treeCells_mono

#check @TopComb.ConnectedPartitions.isConnBelow_treeCells
/--
info: 'TopComb.ConnectedPartitions.isConnBelow_treeCells' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.isConnBelow_treeCells

#check @TopComb.ConnectedPartitions.exists_connected_map
/--
info: 'TopComb.ConnectedPartitions.exists_connected_map' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.exists_connected_map

#check @TopComb.ConnectedPartitions.exists_connected_partition
/--
info: 'TopComb.ConnectedPartitions.exists_connected_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.exists_connected_partition

#check @TopComb.ConnectedPartitions.exists_equitable_connected_partition
/--
info: 'TopComb.ConnectedPartitions.exists_equitable_connected_partition' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConnectedPartitions.exists_equitable_connected_partition
