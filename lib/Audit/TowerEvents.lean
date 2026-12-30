import TopComb.TowerEvents.Example
import TopComb.TowerEvents.Generators

/-! # Compact representation of simplicial towers -/

#check TopComb.TowerEvents.finite_events
/-- info: 'TopComb.TowerEvents.finite_events' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.finite_events

#check TopComb.TowerEvents.mem_generators
/-- info: 'TopComb.TowerEvents.mem_generators' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.mem_generators

#check TopComb.TowerEvents.mem_events
/-- info: 'TopComb.TowerEvents.mem_events' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.mem_events

#check TopComb.TowerEvents.step_eq
/-- info: 'TopComb.TowerEvents.step_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.step_eq

#check TopComb.TowerEvents.image_step
/-- info: 'TopComb.TowerEvents.image_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.image_step

#check TopComb.TowerEvents.scan_eq
/-- info: 'TopComb.TowerEvents.scan_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.scan_eq

#check TopComb.TowerEvents.reconstruct
/-- info: 'TopComb.TowerEvents.reconstruct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.reconstruct

#check TopComb.TowerEvents.follow_eq
/-- info: 'TopComb.TowerEvents.follow_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.follow_eq

#check TopComb.TowerEvents.transport_eq
/-- info: 'TopComb.TowerEvents.transport_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.transport_eq

#check TopComb.TowerEvents.vertices_eq
/-- info: 'TopComb.TowerEvents.vertices_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.vertices_eq

#check TopComb.TowerEvents.determined
/-- info: 'TopComb.TowerEvents.determined' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.determined

#check TopComb.TowerEvents.trim
/-- info: 'TopComb.TowerEvents.trim' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.trim

#check TopComb.TowerEvents.origin
/-- info: 'TopComb.TowerEvents.origin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.origin

#check TopComb.TowerEvents.has_origin
/-- info: 'TopComb.TowerEvents.has_origin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.has_origin

#check TopComb.TowerEvents.grade_bound
/-- info: 'TopComb.TowerEvents.grade_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.grade_bound

#check TopComb.TowerEvents.degree_bound
/-- info: 'TopComb.TowerEvents.degree_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.degree_bound

#check TopComb.TowerEvents.Code.recorded_bound
/-- info: 'TopComb.TowerEvents.Code.recorded_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.Code.recorded_bound

#check TopComb.TowerEvents.vertices_bound
/-- info: 'TopComb.TowerEvents.vertices_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.vertices_bound

#check TopComb.TowerEvents.column_cases
/-- info: 'TopComb.TowerEvents.column_cases' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.column_cases

#check TopComb.TowerEvents.column_iff
/-- info: 'TopComb.TowerEvents.column_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.column_iff

#check TopComb.TowerEvents.read_column
/-- info: 'TopComb.TowerEvents.read_column' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.read_column

#check TopComb.TowerEvents.read_zero
/-- info: 'TopComb.TowerEvents.read_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.read_zero

#check TopComb.TowerEvents.born_iff
/-- info: 'TopComb.TowerEvents.born_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.born_iff

#check TopComb.TowerEvents.stratumEquiv
/-- info: 'TopComb.TowerEvents.stratumEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.stratumEquiv

#check TopComb.TowerEvents.rowEquiv
/-- info: 'TopComb.TowerEvents.rowEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.rowEquiv

#check TopComb.TowerEvents.row_count
/-- info: 'TopComb.TowerEvents.row_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.row_count

#check TopComb.TowerEvents.row_bound
/-- info: 'TopComb.TowerEvents.row_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.row_bound

#check TopComb.TowerEvents.no_events_iff
/-- info: 'TopComb.TowerEvents.no_events_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.no_events_iff

#check TopComb.TowerEvents.example_events
/-- info: 'TopComb.TowerEvents.example_events' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.example_events

#check TopComb.TowerEvents.example_birth
/-- info: 'TopComb.TowerEvents.example_birth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.example_birth

#check TopComb.TowerEvents.example_generators
/-- info: 'TopComb.TowerEvents.example_generators' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.example_generators

#check TopComb.TowerEvents.example_size
/-- info: 'TopComb.TowerEvents.example_size' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.example_size

#check TopComb.TowerEvents.sharp_encoded
/-- info: 'TopComb.TowerEvents.sharp_encoded' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TowerEvents.sharp_encoded
