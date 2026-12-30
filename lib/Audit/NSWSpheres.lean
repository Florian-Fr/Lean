import TopComb.NSWSpheres.Counting
import TopComb.NSWSpheres.Vertices

/-! # Nevo–Santos–Wilson spheres and counts of labeled shellable spheres -/

#check TopComb.NSWSpheres.Block.unique
/-- info: 'TopComb.NSWSpheres.Block.unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.Block.unique

#check TopComb.NSWSpheres.cube_card
/-- info: 'TopComb.NSWSpheres.cube_card' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.cube_card

#check TopComb.NSWSpheres.potential_rise
/-- info: 'TopComb.NSWSpheres.potential_rise' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.potential_rise

#check TopComb.NSWSpheres.Tile.card
/-- info: 'TopComb.NSWSpheres.Tile.card' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.Tile.card

#check TopComb.NSWSpheres.Tile.ball_step
/-- info: 'TopComb.NSWSpheres.Tile.ball_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.Tile.ball_step

#check TopComb.NSWSpheres.Tile.ball_shellable
/-- info: 'TopComb.NSWSpheres.Tile.ball_shellable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.Tile.ball_shellable

#check TopComb.NSWSpheres.Tile.cap_step
/-- info: 'TopComb.NSWSpheres.Tile.cap_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.Tile.cap_step

#check TopComb.NSWSpheres.Tile.cap_shellable
/-- info: 'TopComb.NSWSpheres.Tile.cap_shellable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.Tile.cap_shellable

#check TopComb.NSWSpheres.Tile.sphere_step
/-- info: 'TopComb.NSWSpheres.Tile.sphere_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.Tile.sphere_step

#check TopComb.NSWSpheres.Tile.shellable
/-- info: 'TopComb.NSWSpheres.Tile.shellable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.Tile.shellable

#check TopComb.NSWSpheres.panel_iff
/-- info: 'TopComb.NSWSpheres.panel_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.panel_iff

#check TopComb.NSWSpheres.panel_cube
/-- info: 'TopComb.NSWSpheres.panel_cube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.panel_cube

#check TopComb.NSWSpheres.panel_wall
/-- info: 'TopComb.NSWSpheres.panel_wall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.panel_wall

#check TopComb.NSWSpheres.horizontal
/-- info: 'TopComb.NSWSpheres.horizontal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.horizontal

#check TopComb.NSWSpheres.line_incident
/-- info: 'TopComb.NSWSpheres.line_incident' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.line_incident

#check TopComb.NSWSpheres.node_double
/-- info: 'TopComb.NSWSpheres.node_double' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.node_double

#check TopComb.NSWSpheres.two_panels
/-- info: 'TopComb.NSWSpheres.two_panels' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.two_panels

#check TopComb.NSWSpheres.closed_weak
/-- info: 'TopComb.NSWSpheres.closed_weak' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.closed_weak

#check TopComb.NSWSpheres.shellable_sphere
/-- info: 'TopComb.NSWSpheres.shellable_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.shellable_sphere

#check TopComb.NSWSpheres.support_card
/-- info: 'TopComb.NSWSpheres.support_card' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.support_card

#check TopComb.NSWSpheres.switch_upper
/-- info: 'TopComb.NSWSpheres.switch_upper' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.switch_upper

#check TopComb.NSWSpheres.read_pattern
/-- info: 'TopComb.NSWSpheres.read_pattern' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.read_pattern

#check TopComb.NSWSpheres.suspend_shellable
/-- info: 'TopComb.NSWSpheres.suspend_shellable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.suspend_shellable

#check TopComb.NSWSpheres.extend_labels
/-- info: 'TopComb.NSWSpheres.extend_labels' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.extend_labels

#check TopComb.NSWSpheres.pad
/-- info: 'TopComb.NSWSpheres.pad' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.pad

#check TopComb.NSWSpheres.count_tests
/-- info: 'TopComb.NSWSpheres.count_tests' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.count_tests

#check TopComb.NSWSpheres.subgrid_bound
/-- info: 'TopComb.NSWSpheres.subgrid_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.subgrid_bound

#check TopComb.NSWSpheres.count_lower
/-- info: 'TopComb.NSWSpheres.count_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.count_lower

#check TopComb.NSWSpheres.total_witness
/-- info: 'TopComb.NSWSpheres.total_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.total_witness

#check TopComb.NSWSpheres.ap_iff
/-- info: 'TopComb.NSWSpheres.ap_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.ap_iff

#check TopComb.NSWSpheres.vertex_iff
/-- info: 'TopComb.NSWSpheres.vertex_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.vertex_iff

#check TopComb.NSWSpheres.vertices_card
/-- info: 'TopComb.NSWSpheres.vertices_card' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NSWSpheres.vertices_card
