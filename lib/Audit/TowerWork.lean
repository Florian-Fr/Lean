import TopComb.TowerWork.Table
import TopComb.TowerWork.Assembly

/-! # Component scans, operation counts and sparse matrices of poset towers -/

#check TopComb.TowerWork.same_iff
/-- info: 'TopComb.TowerWork.same_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.same_iff

#check TopComb.TowerWork.mark_test
/-- info: 'TopComb.TowerWork.mark_test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.mark_test

#check TopComb.TowerWork.rows_span
/-- info: 'TopComb.TowerWork.rows_span' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.rows_span

#check TopComb.TowerWork.inherited_edge
/-- info: 'TopComb.TowerWork.inherited_edge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.inherited_edge

#check TopComb.TowerWork.toRep
/-- info: 'TopComb.TowerWork.toRep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.toRep

#check TopComb.TowerWork.test
/-- info: 'TopComb.TowerWork.test' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.test

#check TopComb.TowerWork.marks
/-- info: 'TopComb.TowerWork.marks' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.marks

#check TopComb.TowerWork.label_eq
/-- info: 'TopComb.TowerWork.label_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.label_eq

#check TopComb.TowerWork.pass_eq
/-- info: 'TopComb.TowerWork.pass_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.pass_eq

#check TopComb.TowerWork.marked_scan
/-- info: 'TopComb.TowerWork.marked_scan' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.marked_scan

#check TopComb.TowerWork.dedup
/-- info: 'TopComb.TowerWork.dedup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.dedup

#check TopComb.TowerWork.compact_scan
/-- info: 'TopComb.TowerWork.compact_scan' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.compact_scan

#check TopComb.TowerWork.entry_bound
/-- info: 'TopComb.TowerWork.entry_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.entry_bound

#check TopComb.TowerWork.sent_bound
/-- info: 'TopComb.TowerWork.sent_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.sent_bound

#check TopComb.TowerWork.test_bound
/-- info: 'TopComb.TowerWork.test_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.test_bound

#check TopComb.TowerWork.visits_bound
/-- info: 'TopComb.TowerWork.visits_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.visits_bound

#check TopComb.TowerWork.tree_solver
/-- info: 'TopComb.TowerWork.tree_solver' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.tree_solver

#check TopComb.TowerWork.scans
/-- info: 'TopComb.TowerWork.scans' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.scans

#check TopComb.TowerWork.scans_inverse
/-- info: 'TopComb.TowerWork.scans_inverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.scans_inverse

#check TopComb.TowerWork.calls_bound
/-- info: 'TopComb.TowerWork.calls_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.calls_bound

#check TopComb.TowerWork.systems
/-- info: 'TopComb.TowerWork.systems' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.systems

#check TopComb.TowerWork.work_le
/-- info: 'TopComb.TowerWork.work_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.work_le

#check TopComb.TowerWork.degree_count
/-- info: 'TopComb.TowerWork.degree_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.degree_count

#check TopComb.TowerWork.degree_le
/-- info: 'TopComb.TowerWork.degree_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.degree_le

#check TopComb.TowerWork.target_le
/-- info: 'TopComb.TowerWork.target_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.target_le

#check TopComb.TowerWork.encoded_columns
/-- info: 'TopComb.TowerWork.encoded_columns' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.encoded_columns

#check TopComb.TowerWork.encoded_scans
/-- info: 'TopComb.TowerWork.encoded_scans' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.encoded_scans

#check TopComb.TowerWork.encoded_work
/-- info: 'TopComb.TowerWork.encoded_work' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.encoded_work

#check TopComb.TowerWork.dimensions
/-- info: 'TopComb.TowerWork.dimensions' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.dimensions

#check TopComb.TowerWork.side_le
/-- info: 'TopComb.TowerWork.side_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.side_le

#check TopComb.TowerWork.reduction_calls
/-- info: 'TopComb.TowerWork.reduction_calls' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.reduction_calls

#check TopComb.TowerWork.reduction_power
/-- info: 'TopComb.TowerWork.reduction_power' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.reduction_power

#check TopComb.TowerWork.per_column
/-- info: 'TopComb.TowerWork.per_column' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.per_column

#check TopComb.TowerWork.dense
/-- info: 'TopComb.TowerWork.dense' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.dense

#check TopComb.TowerWork.off_row
/-- info: 'TopComb.TowerWork.off_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.off_row

#check TopComb.TowerWork.first_entries
/-- info: 'TopComb.TowerWork.first_entries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.first_entries

#check TopComb.TowerWork.solve_entries
/-- info: 'TopComb.TowerWork.solve_entries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.solve_entries

#check TopComb.TowerWork.second_entries
/-- info: 'TopComb.TowerWork.second_entries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.second_entries

#check TopComb.TowerWork.solved_entries
/-- info: 'TopComb.TowerWork.solved_entries' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.solved_entries

#check TopComb.TowerWork.with_nodes
/-- info: 'TopComb.TowerWork.with_nodes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.with_nodes

#check TopComb.TowerWork.first_write
/-- info: 'TopComb.TowerWork.first_write' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.first_write

#check TopComb.TowerWork.second_write
/-- info: 'TopComb.TowerWork.second_write' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.second_write

#check TopComb.TowerWork.writes_le
/-- info: 'TopComb.TowerWork.writes_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.writes_le

#check TopComb.TowerWork.presentation_work
/-- info: 'TopComb.TowerWork.presentation_work' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.presentation_work

#check TopComb.TowerWork.relation_work
/-- info: 'TopComb.TowerWork.relation_work' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.relation_work

#check TopComb.TowerWork.assembled
/-- info: 'TopComb.TowerWork.assembled' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerWork.assembled
