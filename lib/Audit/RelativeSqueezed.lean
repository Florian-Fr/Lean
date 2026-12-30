import TopComb.RelativeSqueezed.Count
import TopComb.RelativeSqueezed.Edge
import TopComb.RelativeSqueezed.Ordinary
import TopComb.RelativeSqueezed.Distinct
import TopComb.RelativeSqueezed.Sewing

/-! # Relative squeezed balls and spheres -/

#check TopComb.RelativeSqueezed.below_iff
/-- info: 'TopComb.RelativeSqueezed.below_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.below_iff

#check TopComb.RelativeSqueezed.matching
/-- info: 'TopComb.RelativeSqueezed.matching' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.matching

#check TopComb.RelativeSqueezed.slide
/-- info: 'TopComb.RelativeSqueezed.slide' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.slide

#check TopComb.RelativeSqueezed.Lower.shell
/-- info: 'TopComb.RelativeSqueezed.Lower.shell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.Lower.shell

#check TopComb.RelativeSqueezed.Lower.ball
/-- info: 'TopComb.RelativeSqueezed.Lower.ball' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.Lower.ball

#check TopComb.RelativeSqueezed.Family.moved_family
/-- info: 'TopComb.RelativeSqueezed.Family.moved_family' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.Family.moved_family

#check TopComb.RelativeSqueezed.Family.mem_smaller
/-- info: 'TopComb.RelativeSqueezed.Family.mem_smaller' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.Family.mem_smaller

#check TopComb.RelativeSqueezed.Family.difference
/-- info: 'TopComb.RelativeSqueezed.Family.difference' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.Family.difference

#check TopComb.RelativeSqueezed.Witness.complement
/-- info: 'TopComb.RelativeSqueezed.Witness.complement' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.Witness.complement

#check TopComb.RelativeSqueezed.Witness.boundary
/-- info: 'TopComb.RelativeSqueezed.Witness.boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.Witness.boundary

#check TopComb.RelativeSqueezed.Extension.middle
/-- info: 'TopComb.RelativeSqueezed.Extension.middle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.Extension.middle

#check TopComb.RelativeSqueezed.Extension.moves
/-- info: 'TopComb.RelativeSqueezed.Extension.moves' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.Extension.moves

#check TopComb.RelativeSqueezed.Extension.advance
/-- info: 'TopComb.RelativeSqueezed.Extension.advance' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.Extension.advance

#check TopComb.RelativeSqueezed.seed
/-- info: 'TopComb.RelativeSqueezed.seed' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.seed

#check TopComb.RelativeSqueezed.sweep
/-- info: 'TopComb.RelativeSqueezed.sweep' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.sweep

#check TopComb.RelativeSqueezed.unique
/-- info: 'TopComb.RelativeSqueezed.unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.unique

#check TopComb.RelativeSqueezed.single
/-- info: 'TopComb.RelativeSqueezed.single' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.single

#check TopComb.RelativeSqueezed.stacked
/-- info: 'TopComb.RelativeSqueezed.stacked' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.stacked

#check TopComb.RelativeSqueezed.determined
/-- info: 'TopComb.RelativeSqueezed.determined' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.determined

#check TopComb.RelativeSqueezed.neighborly
/-- info: 'TopComb.RelativeSqueezed.neighborly' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.neighborly

#check TopComb.RelativeSqueezed.vertices
/-- info: 'TopComb.RelativeSqueezed.vertices' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.vertices

#check TopComb.RelativeSqueezed.edge_example
/-- info: 'TopComb.RelativeSqueezed.edge_example' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.edge_example

#check TopComb.RelativeSqueezed.boundary_sphere
/-- info: 'TopComb.RelativeSqueezed.boundary_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.boundary_sphere

#check TopComb.RelativeSqueezed.layer_count
/-- info: 'TopComb.RelativeSqueezed.layer_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.layer_count

#check TopComb.RelativeSqueezed.layer_faces
/-- info: 'TopComb.RelativeSqueezed.layer_faces' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.layer_faces

#check TopComb.RelativeSqueezed.count
/-- info: 'TopComb.RelativeSqueezed.count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.count

#check TopComb.RelativeSqueezed.Cut.witness
/-- info: 'TopComb.RelativeSqueezed.Cut.witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.Cut.witness

#check TopComb.RelativeSqueezed.separated
/-- info: 'TopComb.RelativeSqueezed.separated' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.separated

#check TopComb.RelativeSqueezed.slice_map
/-- info: 'TopComb.RelativeSqueezed.slice_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.slice_map

#check TopComb.RelativeSqueezed.separated_interval
/-- info: 'TopComb.RelativeSqueezed.separated_interval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.separated_interval

#check TopComb.RelativeSqueezed.translated_interval
/-- info: 'TopComb.RelativeSqueezed.translated_interval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.translated_interval

#check TopComb.RelativeSqueezed.ordinary
/-- info: 'TopComb.RelativeSqueezed.ordinary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.ordinary

#check TopComb.RelativeSqueezed.ordinary_neighbor
/-- info: 'TopComb.RelativeSqueezed.ordinary_neighbor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.ordinary_neighbor

#check TopComb.RelativeSqueezed.ordinary_boundary
/-- info: 'TopComb.RelativeSqueezed.ordinary_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.ordinary_boundary

#check TopComb.RelativeSqueezed.ball_injective
/-- info: 'TopComb.RelativeSqueezed.ball_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.ball_injective

#check TopComb.RelativeSqueezed.sphere_injective
/-- info: 'TopComb.RelativeSqueezed.sphere_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.sphere_injective

#check TopComb.RelativeSqueezed.sewing
/-- info: 'TopComb.RelativeSqueezed.sewing' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.RelativeSqueezed.sewing
