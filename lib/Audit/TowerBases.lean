import TopComb.TowerBases.Inherited
import TopComb.TowerBases.TreeSolve
import TopComb.TowerBases.Lift
import TopComb.TowerBases.Splice

/-! # The graph presentation, forest solver and minimality for poset towers -/

#check TopComb.TowerBases.rad_eq
/-- info: 'TopComb.TowerBases.rad_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.rad_eq

#check TopComb.TowerBases.coord_rad
/-- info: 'TopComb.TowerBases.coord_rad' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.coord_rad

#check TopComb.TowerBases.Cover.count
/-- info: 'TopComb.TowerBases.Cover.count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Cover.count

#check TopComb.TowerBases.kernel_count
/-- info: 'TopComb.TowerBases.kernel_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.kernel_count

#check TopComb.TowerBases.Choice.cover
/-- info: 'TopComb.TowerBases.Choice.cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Choice.cover

#check TopComb.TowerBases.edges_span
/-- info: 'TopComb.TowerBases.edges_span' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.edges_span

#check TopComb.TowerBases.simplex_cover
/-- info: 'TopComb.TowerBases.simplex_cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.simplex_cover

#check TopComb.TowerBases.relation_cover
/-- info: 'TopComb.TowerBases.relation_cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.relation_cover

#check TopComb.TowerBases.reduce_cycles
/-- info: 'TopComb.TowerBases.reduce_cycles' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.reduce_cycles

#check TopComb.TowerBases.graphic
/-- info: 'TopComb.TowerBases.graphic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.graphic

#check TopComb.TowerBases.minimal_resolution
/-- info: 'TopComb.TowerBases.minimal_resolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.minimal_resolution

#check TopComb.TowerBases.simplex_image
/-- info: 'TopComb.TowerBases.simplex_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.simplex_image

#check TopComb.TowerBases.chain_resolution
/-- info: 'TopComb.TowerBases.chain_resolution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.chain_resolution

#check TopComb.TowerBases.incidence_iff
/-- info: 'TopComb.TowerBases.incidence_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.incidence_iff

#check TopComb.TowerBases.filtered_graph
/-- info: 'TopComb.TowerBases.filtered_graph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.filtered_graph

#check TopComb.TowerBases.solve_column
/-- info: 'TopComb.TowerBases.solve_column' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.solve_column

#check TopComb.TowerBases.lift_initial
/-- info: 'TopComb.TowerBases.lift_initial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.lift_initial

#check TopComb.TowerBases.liftData
/-- info: 'TopComb.TowerBases.liftData' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.liftData

#check TopComb.TowerBases.liftCorrection
/-- info: 'TopComb.TowerBases.liftCorrection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.liftCorrection

#check TopComb.TowerBases.lift_piRep
/-- info: 'TopComb.TowerBases.lift_piRep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.lift_piRep

#check TopComb.TowerBases.representative
/-- info: 'TopComb.TowerBases.representative' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.representative

#check TopComb.TowerBases.Representative.section_spec
/-- info: 'TopComb.TowerBases.Representative.section_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Representative.section_spec

#check TopComb.TowerBases.fresh_iff
/-- info: 'TopComb.TowerBases.fresh_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.fresh_iff

#check TopComb.TowerBases.Representative.generators
/-- info: 'TopComb.TowerBases.Representative.generators' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Representative.generators

#check TopComb.TowerBases.active_coherent
/-- info: 'TopComb.TowerBases.active_coherent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.active_coherent

#check TopComb.TowerBases.Representative.collapse
/-- info: 'TopComb.TowerBases.Representative.collapse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Representative.collapse

#check TopComb.TowerBases.Representative.identify
/-- info: 'TopComb.TowerBases.Representative.identify' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Representative.identify

#check TopComb.TowerBases.Representative.candidate_edge
/-- info: 'TopComb.TowerBases.Representative.candidate_edge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Representative.candidate_edge

#check TopComb.TowerBases.Representative.candidates_span
/-- info: 'TopComb.TowerBases.Representative.candidates_span' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Representative.candidates_span

#check TopComb.TowerBases.greedy_independent
/-- info: 'TopComb.TowerBases.greedy_independent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.greedy_independent

#check TopComb.TowerBases.greedy_span
/-- info: 'TopComb.TowerBases.greedy_span' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.greedy_span

#check TopComb.TowerBases.greedy_test
/-- info: 'TopComb.TowerBases.greedy_test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.greedy_test

#check TopComb.TowerBases.joined_span
/-- info: 'TopComb.TowerBases.joined_span' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.joined_span

#check TopComb.TowerBases.span_joined
/-- info: 'TopComb.TowerBases.span_joined' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.span_joined

#check TopComb.TowerBases.cycle_test
/-- info: 'TopComb.TowerBases.cycle_test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.cycle_test

#check TopComb.TowerBases.candidates_finite
/-- info: 'TopComb.TowerBases.candidates_finite' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.candidates_finite

#check TopComb.TowerBases.schedule_eq
/-- info: 'TopComb.TowerBases.schedule_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.schedule_eq

#check TopComb.TowerBases.scan_order
/-- info: 'TopComb.TowerBases.scan_order' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.scan_order

#check TopComb.TowerBases.scanned
/-- info: 'TopComb.TowerBases.scanned' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.scanned

#check TopComb.TowerBases.scanned_chain
/-- info: 'TopComb.TowerBases.scanned_chain' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.scanned_chain

#check TopComb.TowerBases.inherited_span
/-- info: 'TopComb.TowerBases.inherited_span' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.inherited_span

#check TopComb.TowerBases.edge_at_grade
/-- info: 'TopComb.TowerBases.edge_at_grade' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.edge_at_grade

#check TopComb.TowerBases.scan_test
/-- info: 'TopComb.TowerBases.scan_test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.scan_test

#check TopComb.TowerBases.Leaf.weight_le
/-- info: 'TopComb.TowerBases.Leaf.weight_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Leaf.weight_le

#check TopComb.TowerBases.Leaf.degree_sum
/-- info: 'TopComb.TowerBases.Leaf.degree_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Leaf.degree_sum

#check TopComb.TowerBases.Leaf.exists_leaf
/-- info: 'TopComb.TowerBases.Leaf.exists_leaf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Leaf.exists_leaf

#check TopComb.TowerBases.Leaf.schedule_exists
/-- info: 'TopComb.TowerBases.Leaf.schedule_exists' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Leaf.schedule_exists

#check TopComb.TowerBases.Leaf.refresh_queue
/-- info: 'TopComb.TowerBases.Leaf.refresh_queue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Leaf.refresh_queue

#check TopComb.TowerBases.Leaf.Schedule.single
/-- info: 'TopComb.TowerBases.Leaf.Schedule.single' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Leaf.Schedule.single

#check TopComb.TowerBases.Leaf.Schedule.solves
/-- info: 'TopComb.TowerBases.Leaf.Schedule.solves' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Leaf.Schedule.solves

#check TopComb.TowerBases.Leaf.tree_solve
/-- info: 'TopComb.TowerBases.Leaf.tree_solve' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Leaf.tree_solve

#check TopComb.TowerBases.Leaf.tree_coordinates
/-- info: 'TopComb.TowerBases.Leaf.tree_coordinates' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Leaf.tree_coordinates

#check TopComb.TowerBases.over
/-- info: 'TopComb.TowerBases.over' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.over

#check TopComb.TowerBases.homotopy
/-- info: 'TopComb.TowerBases.homotopy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.homotopy

#check TopComb.TowerBases.Minimal.onto
/-- info: 'TopComb.TowerBases.Minimal.onto' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Minimal.onto

#check TopComb.TowerBases.Minimal.graded_le
/-- info: 'TopComb.TowerBases.Minimal.graded_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Minimal.graded_le

#check TopComb.TowerBases.Minimal.summands
/-- info: 'TopComb.TowerBases.Minimal.summands' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Minimal.summands

#check TopComb.TowerBases.splice_minimal
/-- info: 'TopComb.TowerBases.splice_minimal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.splice_minimal

#check TopComb.TowerBases.Minimal.presentation
/-- info: 'TopComb.TowerBases.Minimal.presentation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.Minimal.presentation

#check TopComb.TowerBases.scanned_minimum
/-- info: 'TopComb.TowerBases.scanned_minimum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerBases.scanned_minimum
