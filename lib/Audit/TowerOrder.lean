import TopComb.TowerOrder.Main

/-! # Cost and correctness of the PiRep topological order -/

#check TopComb.TowerOrder.build_work
/-- info: 'TopComb.TowerOrder.build_work' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.build_work

#check TopComb.TowerOrder.mem_out
/-- info: 'TopComb.TowerOrder.mem_out' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.mem_out

#check TopComb.TowerOrder.out_unique
/-- info: 'TopComb.TowerOrder.out_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.out_unique

#check TopComb.TowerOrder.build_count
/-- info: 'TopComb.TowerOrder.build_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.build_count

#check TopComb.TowerOrder.build_total
/-- info: 'TopComb.TowerOrder.build_total' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.build_total

#check TopComb.TowerOrder.Hasse.length
/-- info: 'TopComb.TowerOrder.Hasse.length' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.Hasse.length

#check TopComb.TowerOrder.seed_count
/-- info: 'TopComb.TowerOrder.seed_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.seed_count

#check TopComb.TowerOrder.seed_ready
/-- info: 'TopComb.TowerOrder.seed_ready' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.seed_ready

#check TopComb.TowerOrder.seed_work
/-- info: 'TopComb.TowerOrder.seed_work' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.seed_work

#check TopComb.TowerOrder.visit_work
/-- info: 'TopComb.TowerOrder.visit_work' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.visit_work

#check TopComb.TowerOrder.visit_count
/-- info: 'TopComb.TowerOrder.visit_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.visit_count

#check TopComb.TowerOrder.visit_ready
/-- info: 'TopComb.TowerOrder.visit_ready' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.visit_ready

#check TopComb.TowerOrder.visit_unique
/-- info: 'TopComb.TowerOrder.visit_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.visit_unique

#check TopComb.TowerOrder.closed
/-- info: 'TopComb.TowerOrder.closed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.closed

#check TopComb.TowerOrder.pending_zero
/-- info: 'TopComb.TowerOrder.pending_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.pending_zero

#check TopComb.TowerOrder.pending_insert
/-- info: 'TopComb.TowerOrder.pending_insert' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.pending_insert

#check TopComb.TowerOrder.Hasse.out
/-- info: 'TopComb.TowerOrder.Hasse.out' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.Hasse.out

#check TopComb.TowerOrder.initial
/-- info: 'TopComb.TowerOrder.initial' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.initial

#check TopComb.TowerOrder.Valid.progress
/-- info: 'TopComb.TowerOrder.Valid.progress' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.Valid.progress

#check TopComb.TowerOrder.Valid.available
/-- info: 'TopComb.TowerOrder.Valid.available' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.Valid.available

#check TopComb.TowerOrder.Valid.blocked
/-- info: 'TopComb.TowerOrder.Valid.blocked' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.Valid.blocked

#check TopComb.TowerOrder.advance_count
/-- info: 'TopComb.TowerOrder.advance_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.advance_count

#check TopComb.TowerOrder.advance_ready
/-- info: 'TopComb.TowerOrder.advance_ready' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.advance_ready

#check TopComb.TowerOrder.Valid.step
/-- info: 'TopComb.TowerOrder.Valid.step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.Valid.step

#check TopComb.TowerOrder.scan_valid
/-- info: 'TopComb.TowerOrder.scan_valid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.scan_valid

#check TopComb.TowerOrder.final_work
/-- info: 'TopComb.TowerOrder.final_work' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.final_work

#check TopComb.TowerOrder.sort_spec
/-- info: 'TopComb.TowerOrder.sort_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.sort_spec

#check TopComb.TowerOrder.sort_order
/-- info: 'TopComb.TowerOrder.sort_order' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.sort_order

#check TopComb.TowerOrder.sort_bound
/-- info: 'TopComb.TowerOrder.sort_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.sort_bound

#check TopComb.TowerOrder.order_sequence
/-- info: 'TopComb.TowerOrder.order_sequence' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.order_sequence

#check TopComb.TowerOrder.linear_extension
/-- info: 'TopComb.TowerOrder.linear_extension' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerOrder.linear_extension
