import TopComb.TowerTraversal.Tower

/-! # Depth-first traversal in the projective representation algorithm -/

#check TopComb.TowerTraversal.mem_buckets
/-- info: 'TopComb.TowerTraversal.mem_buckets' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.mem_buckets

#check TopComb.TowerTraversal.volume_buckets
/-- info: 'TopComb.TowerTraversal.volume_buckets' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.volume_buckets

#check TopComb.TowerTraversal.State.budget_step
/-- info: 'TopComb.TowerTraversal.State.budget_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.State.budget_step

#check TopComb.TowerTraversal.State.Valid.step
/-- info: 'TopComb.TowerTraversal.State.Valid.step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.State.Valid.step

#check TopComb.TowerTraversal.State.Valid.run
/-- info: 'TopComb.TowerTraversal.State.Valid.run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.State.Valid.run

#check TopComb.TowerTraversal.search_done
/-- info: 'TopComb.TowerTraversal.search_done' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.search_done

#check TopComb.TowerTraversal.search_busy
/-- info: 'TopComb.TowerTraversal.search_busy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.search_busy

#check TopComb.TowerTraversal.State.log_spec
/-- info: 'TopComb.TowerTraversal.State.log_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.State.log_spec

#check TopComb.TowerTraversal.order_spec
/-- info: 'TopComb.TowerTraversal.order_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.order_spec

#check TopComb.TowerTraversal.table_totals
/-- info: 'TopComb.TowerTraversal.table_totals' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.table_totals

#check TopComb.TowerTraversal.Encodes.potential
/-- info: 'TopComb.TowerTraversal.Encodes.potential' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.Encodes.potential

#check TopComb.TowerTraversal.Grew.independent
/-- info: 'TopComb.TowerTraversal.Grew.independent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.Grew.independent

#check TopComb.TowerTraversal.Grew.paths
/-- info: 'TopComb.TowerTraversal.Grew.paths' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.Grew.paths

#check TopComb.TowerTraversal.Encodes.result
/-- info: 'TopComb.TowerTraversal.Encodes.result' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.Encodes.result

#check TopComb.TowerTraversal.mem_full
/-- info: 'TopComb.TowerTraversal.mem_full' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.mem_full

#check TopComb.TowerTraversal.pairAt_spec
/-- info: 'TopComb.TowerTraversal.pairAt_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.pairAt_spec

#check TopComb.TowerTraversal.traverse_spec
/-- info: 'TopComb.TowerTraversal.traverse_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.traverse_spec

#check TopComb.TowerTraversal.chosen_eq
/-- info: 'TopComb.TowerTraversal.chosen_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.chosen_eq

#check TopComb.TowerTraversal.walked_rebuild
/-- info: 'TopComb.TowerTraversal.walked_rebuild' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.walked_rebuild

#check TopComb.TowerTraversal.rebuilt_minimal
/-- info: 'TopComb.TowerTraversal.rebuilt_minimal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.rebuilt_minimal

#check TopComb.TowerTraversal.incoming_image
/-- info: 'TopComb.TowerTraversal.incoming_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.incoming_image

#check TopComb.TowerTraversal.same_label
/-- info: 'TopComb.TowerTraversal.same_label' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.same_label

#check TopComb.TowerTraversal.scan_with_labels
/-- info: 'TopComb.TowerTraversal.scan_with_labels' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.scan_with_labels

#check TopComb.TowerTraversal.measure_eq
/-- info: 'TopComb.TowerTraversal.measure_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.measure_eq

#check TopComb.TowerTraversal.traversals_eq
/-- info: 'TopComb.TowerTraversal.traversals_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.traversals_eq

#check TopComb.TowerTraversal.traversals_bound
/-- info: 'TopComb.TowerTraversal.traversals_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.traversals_bound

#check TopComb.TowerTraversal.searches_le
/-- info: 'TopComb.TowerTraversal.searches_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.searches_le

#check TopComb.TowerTraversal.first_bound
/-- info: 'TopComb.TowerTraversal.first_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.first_bound

#check TopComb.TowerTraversal.total_bound
/-- info: 'TopComb.TowerTraversal.total_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.total_bound

#check TopComb.TowerTraversal.presentation_cost
/-- info: 'TopComb.TowerTraversal.presentation_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.presentation_cost

#check TopComb.TowerTraversal.tower_cost
/-- info: 'TopComb.TowerTraversal.tower_cost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerTraversal.tower_cost
