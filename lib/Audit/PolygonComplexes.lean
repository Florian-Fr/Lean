import TopComb.PolygonComplexes.Overview

/-! Complexes of cycles in graphs. -/

#check @TopComb.PolygonComplexes.WalkHomotopic.refl
/--
info: 'TopComb.PolygonComplexes.WalkHomotopic.refl' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.WalkHomotopic.refl

#check @TopComb.PolygonComplexes.WalkHomotopic.symm
/--
info: 'TopComb.PolygonComplexes.WalkHomotopic.symm' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.WalkHomotopic.symm

#check @TopComb.PolygonComplexes.WalkHomotopic.trans
/--
info: 'TopComb.PolygonComplexes.WalkHomotopic.trans' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.WalkHomotopic.trans

#check @TopComb.PolygonComplexes.WalkHomotopic.mono
/--
info: 'TopComb.PolygonComplexes.WalkHomotopic.mono' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.WalkHomotopic.mono

#check @TopComb.PolygonComplexes.WalkHomotopic.append_left
/--
info: 'TopComb.PolygonComplexes.WalkHomotopic.append_left' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.WalkHomotopic.append_left

#check @TopComb.PolygonComplexes.WalkHomotopic.append_right
/--
info: 'TopComb.PolygonComplexes.WalkHomotopic.append_right' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.WalkHomotopic.append_right

#check @TopComb.PolygonComplexes.WalkHomotopic.append
/--
info: 'TopComb.PolygonComplexes.WalkHomotopic.append' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.WalkHomotopic.append

#check @TopComb.PolygonComplexes.homotopic_nil_of_mem
/--
info: 'TopComb.PolygonComplexes.homotopic_nil_of_mem' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.homotopic_nil_of_mem

#check @TopComb.PolygonComplexes.append_reverse_homotopic
/--
info: 'TopComb.PolygonComplexes.append_reverse_homotopic' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.append_reverse_homotopic

#check @TopComb.PolygonComplexes.WalkHomotopic.of_append_left
/--
info: 'TopComb.PolygonComplexes.WalkHomotopic.of_append_left' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.WalkHomotopic.of_append_left

#check @TopComb.PolygonComplexes.WalkHomotopic.of_append_right
/--
info: 'TopComb.PolygonComplexes.WalkHomotopic.of_append_right' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.WalkHomotopic.of_append_right

#check @TopComb.PolygonComplexes.homotopic_of_forall_adj
/--
info: 'TopComb.PolygonComplexes.homotopic_of_forall_adj' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.homotopic_of_forall_adj

#check @TopComb.PolygonComplexes.cellLoop_backtrack
/--
info: 'TopComb.PolygonComplexes.cellLoop_backtrack' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.cellLoop_backtrack

#check @TopComb.PolygonComplexes.cons_toSubgraph_le
/--
info: 'TopComb.PolygonComplexes.cons_toSubgraph_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.cons_toSubgraph_le

#check @TopComb.PolygonComplexes.append_toSubgraph_le
/--
info: 'TopComb.PolygonComplexes.append_toSubgraph_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.append_toSubgraph_le

#check @TopComb.PolygonComplexes.nil_toSubgraph_le
/--
info: 'TopComb.PolygonComplexes.nil_toSubgraph_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.nil_toSubgraph_le

#check @TopComb.PolygonComplexes.start_mem_of_toSubgraph_le
/--
info: 'TopComb.PolygonComplexes.start_mem_of_toSubgraph_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.start_mem_of_toSubgraph_le

#check @TopComb.PolygonComplexes.end_mem_of_toSubgraph_le
/--
info: 'TopComb.PolygonComplexes.end_mem_of_toSubgraph_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.end_mem_of_toSubgraph_le

#check @TopComb.PolygonComplexes.exists_walk_toSubgraph_le
/--
info: 'TopComb.PolygonComplexes.exists_walk_toSubgraph_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.exists_walk_toSubgraph_le

#check @TopComb.PolygonComplexes.take_succ_eq
/--
info: 'TopComb.PolygonComplexes.take_succ_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.take_succ_eq

#check @TopComb.PolygonComplexes.homotopic_of_le_cycle
/--
info: 'TopComb.PolygonComplexes.homotopic_of_le_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.homotopic_of_le_cycle

#check @TopComb.PolygonComplexes.isCycle_triangle
/--
info: 'TopComb.PolygonComplexes.isCycle_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.isCycle_triangle

#check @TopComb.PolygonComplexes.isCycle_square_iff
/--
info: 'TopComb.PolygonComplexes.isCycle_square_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.isCycle_square_iff

#check @TopComb.PolygonComplexes.exists_eq_triangle
/--
info: 'TopComb.PolygonComplexes.exists_eq_triangle' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.exists_eq_triangle

#check @TopComb.PolygonComplexes.exists_eq_square
/--
info: 'TopComb.PolygonComplexes.exists_eq_square' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.exists_eq_square

#check @TopComb.PolygonComplexes.homotopic_of_triangle
/--
info: 'TopComb.PolygonComplexes.homotopic_of_triangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.homotopic_of_triangle

#check @TopComb.PolygonComplexes.homotopic_of_square
/--
info: 'TopComb.PolygonComplexes.homotopic_of_square' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.homotopic_of_square

#check @TopComb.PolygonComplexes.vertexCell_le_iff
/--
info: 'TopComb.PolygonComplexes.vertexCell_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.vertexCell_le_iff

#check @TopComb.PolygonComplexes.edgeCell_le_iff
/--
info: 'TopComb.PolygonComplexes.edgeCell_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.edgeCell_le_iff

#check @TopComb.PolygonComplexes.Cell.connected
/--
info: 'TopComb.PolygonComplexes.Cell.connected' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.Cell.connected

#check @TopComb.PolygonComplexes.homotopic_of_le
/--
info: 'TopComb.PolygonComplexes.homotopic_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.homotopic_of_le

#check @TopComb.PolygonComplexes.eq_of_isCycle_of_le
/--
info: 'TopComb.PolygonComplexes.eq_of_isCycle_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.eq_of_isCycle_of_le

#check @TopComb.PolygonComplexes.mem_edgeComplex
/--
info: 'TopComb.PolygonComplexes.mem_edgeComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.mem_edgeComplex

#check @TopComb.PolygonComplexes.isCycleComplex_edgeComplex
/--
info: 'TopComb.PolygonComplexes.isCycleComplex_edgeComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.isCycleComplex_edgeComplex

#check @TopComb.PolygonComplexes.induce_singleton_eq
/--
info: 'TopComb.PolygonComplexes.induce_singleton_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.induce_singleton_eq

#check @TopComb.PolygonComplexes.induce_pair_eq
/--
info: 'TopComb.PolygonComplexes.induce_pair_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.induce_pair_eq

#check @TopComb.PolygonComplexes.nonempty_iio_orderIso
/--
info: 'TopComb.PolygonComplexes.nonempty_iio_orderIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.nonempty_iio_orderIso

#check @TopComb.PolygonComplexes.hasSphericalLowerIntervals_cell
/--
info: 'TopComb.PolygonComplexes.hasSphericalLowerIntervals_cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.hasSphericalLowerIntervals_cell

#check @TopComb.PolygonComplexes.exists_isRegularCW_cell
/--
info: 'TopComb.PolygonComplexes.exists_isRegularCW_cell' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.exists_isRegularCW_cell

#check @TopComb.PolygonComplexes.map_singletonSubgraph
/--
info: 'TopComb.PolygonComplexes.map_singletonSubgraph' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.map_singletonSubgraph

#check @TopComb.PolygonComplexes.map_subgraphOfAdj
/--
info: 'TopComb.PolygonComplexes.map_subgraphOfAdj' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.map_subgraphOfAdj

#check @TopComb.PolygonComplexes.map_le_map_iff
/--
info: 'TopComb.PolygonComplexes.map_le_map_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.map_le_map_iff

#check @TopComb.PolygonComplexes.nonempty_cellEmbeddingIso
/--
info: 'TopComb.PolygonComplexes.nonempty_cellEmbeddingIso' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.nonempty_cellEmbeddingIso

#check @TopComb.PolygonComplexes.isEdge_orderComplex_iff
/--
info: 'TopComb.PolygonComplexes.isEdge_orderComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.isEdge_orderComplex_iff

#check @TopComb.PolygonComplexes.isTriangle_orderComplex_iff
/--
info: 'TopComb.PolygonComplexes.isTriangle_orderComplex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.isTriangle_orderComplex_iff

#check @TopComb.PolygonComplexes.exists_max_of_isTriangle
/--
info: 'TopComb.PolygonComplexes.exists_max_of_isTriangle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.exists_max_of_isTriangle

#check @TopComb.PolygonComplexes.upClass_comp_upClass
/--
info: 'TopComb.PolygonComplexes.upClass_comp_upClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.upClass_comp_upClass

#check @TopComb.PolygonComplexes.downClass_comp_downClass
/--
info: 'TopComb.PolygonComplexes.downClass_comp_downClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.downClass_comp_downClass

#check @TopComb.PolygonComplexes.downClass_comp_upClass
/--
info: 'TopComb.PolygonComplexes.downClass_comp_upClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.downClass_comp_upClass

#check @TopComb.PolygonComplexes.upClass_comp_downClass
/--
info: 'TopComb.PolygonComplexes.upClass_comp_downClass' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.upClass_comp_downClass

#check @TopComb.PolygonComplexes.ofEdge_eq_of_le
/--
info: 'TopComb.PolygonComplexes.ofEdge_eq_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.ofEdge_eq_of_le

#check @TopComb.PolygonComplexes.walkClass_append
/--
info: 'TopComb.PolygonComplexes.walkClass_append' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.walkClass_append

#check @TopComb.PolygonComplexes.walkClass_eq_of_le
/--
info: 'TopComb.PolygonComplexes.walkClass_eq_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.walkClass_eq_of_le

#check @TopComb.PolygonComplexes.WalkHomotopic.walkClass_eq
/--
info: 'TopComb.PolygonComplexes.WalkHomotopic.walkClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.WalkHomotopic.walkClass_eq

#check @TopComb.PolygonComplexes.cellVertex_mem
/--
info: 'TopComb.PolygonComplexes.cellVertex_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.cellVertex_mem

#check @TopComb.PolygonComplexes.exists_edgeWalk
/--
info: 'TopComb.PolygonComplexes.exists_edgeWalk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.exists_edgeWalk

#check @TopComb.PolygonComplexes.edgeWalk_le
/--
info: 'TopComb.PolygonComplexes.edgeWalk_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.edgeWalk_le

#check @TopComb.PolygonComplexes.pathWalk_append
/--
info: 'TopComb.PolygonComplexes.pathWalk_append' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.pathWalk_append

#check @TopComb.PolygonComplexes.pathWalk_homotopic
/--
info: 'TopComb.PolygonComplexes.pathWalk_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.pathWalk_homotopic

#check @TopComb.PolygonComplexes.exists_pathWalk
/--
info: 'TopComb.PolygonComplexes.exists_pathWalk' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.exists_pathWalk

#check @TopComb.PolygonComplexes.homotopic_of_simplyConnectedSpace
/--
info: 'TopComb.PolygonComplexes.homotopic_of_simplyConnectedSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.homotopic_of_simplyConnectedSpace

#check @TopComb.PolygonComplexes.exists_walkClass_eq
/--
info: 'TopComb.PolygonComplexes.exists_walkClass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.exists_walkClass_eq

#check @TopComb.PolygonComplexes.simplyConnectedSpace_of_homotopic
/--
info: 'TopComb.PolygonComplexes.simplyConnectedSpace_of_homotopic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.simplyConnectedSpace_of_homotopic

#check @TopComb.PolygonComplexes.isConnBelow_two_cell_iff
/--
info: 'TopComb.PolygonComplexes.isConnBelow_two_cell_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolygonComplexes.isConnBelow_two_cell_iff
