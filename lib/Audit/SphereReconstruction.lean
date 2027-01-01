import TopComb.SphereReconstruction.Costars
import TopComb.SphereReconstruction.LiftExample
import TopComb.SphereReconstruction.Main
import TopComb.SphereReconstruction.Counts

/-! # Reconstruction from facet-ridge graphs, arXiv:2401.04220 -/

#check TopComb.SphereReconstruction.twoFacets_of_homeomorph_sphere
/-- info: 'TopComb.SphereReconstruction.twoFacets_of_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.twoFacets_of_homeomorph_sphere

#check TopComb.SphereReconstruction.TwoFacets.isFacetGraph
/-- info: 'TopComb.SphereReconstruction.TwoFacets.isFacetGraph' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.TwoFacets.isFacetGraph

#check TopComb.SphereReconstruction.exists_shells
/-- info: 'TopComb.SphereReconstruction.exists_shells' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.exists_shells

#check TopComb.SphereReconstruction.Shells.good
/-- info: 'TopComb.SphereReconstruction.Shells.good' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Shells.good

#check TopComb.SphereReconstruction.Good.shells
/-- info: 'TopComb.SphereReconstruction.Good.shells' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Good.shells

#check TopComb.SphereReconstruction.IsFacetGraph.sinkWeight
/-- info: 'TopComb.SphereReconstruction.IsFacetGraph.sinkWeight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.IsFacetGraph.sinkWeight

#check TopComb.SphereReconstruction.Shells.minimum
/-- info: 'TopComb.SphereReconstruction.Shells.minimum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Shells.minimum

#check TopComb.SphereReconstruction.Good.principal_frames
/-- info: 'TopComb.SphereReconstruction.Good.principal_frames' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Good.principal_frames

#check TopComb.SphereReconstruction.IsFacetGraph.isStarSystem
/-- info: 'TopComb.SphereReconstruction.IsFacetGraph.isStarSystem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.IsFacetGraph.isStarSystem

#check TopComb.SphereReconstruction.IsStarSystem.isFrameSystem
/-- info: 'TopComb.SphereReconstruction.IsStarSystem.isFrameSystem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.IsStarSystem.isFrameSystem

#check TopComb.SphereReconstruction.Good.transfer
/-- info: 'TopComb.SphereReconstruction.Good.transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Good.transfer

#check TopComb.SphereReconstruction.Shells.transfer
/-- info: 'TopComb.SphereReconstruction.Shells.transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Shells.transfer

#check TopComb.SphereReconstruction.IsStarSystem.through_first
/-- info: 'TopComb.SphereReconstruction.IsStarSystem.through_first' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.IsStarSystem.through_first

#check TopComb.SphereReconstruction.IsStarSystem.eq_of_restrictions
/-- info: 'TopComb.SphereReconstruction.IsStarSystem.eq_of_restrictions' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.IsStarSystem.eq_of_restrictions

#check TopComb.SphereReconstruction.Prunable.eq_restriction
/-- info: 'TopComb.SphereReconstruction.Prunable.eq_restriction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Prunable.eq_restriction

#check TopComb.SphereReconstruction.Prunable.unique
/-- info: 'TopComb.SphereReconstruction.Prunable.unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Prunable.unique

#check TopComb.SphereReconstruction.IsFacetGraph.glue_colors
/-- info: 'TopComb.SphereReconstruction.IsFacetGraph.glue_colors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.IsFacetGraph.glue_colors

#check TopComb.SphereReconstruction.IsFacetGraph.cycle_colors
/-- info: 'TopComb.SphereReconstruction.IsFacetGraph.cycle_colors' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.IsFacetGraph.cycle_colors

#check TopComb.SphereReconstruction.IsStarSystem.constant_off_cycle
/-- info: 'TopComb.SphereReconstruction.IsStarSystem.constant_off_cycle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.IsStarSystem.constant_off_cycle

#check TopComb.SphereReconstruction.IsFacetGraph.eq_stars_low
/-- info: 'TopComb.SphereReconstruction.IsFacetGraph.eq_stars_low' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.IsFacetGraph.eq_stars_low

#check TopComb.SphereReconstruction.lifts_of_stars
/-- info: 'TopComb.SphereReconstruction.lifts_of_stars' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.lifts_of_stars

#check TopComb.SphereReconstruction.lifts_of_prunable
/-- info: 'TopComb.SphereReconstruction.lifts_of_prunable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.lifts_of_prunable

#check TopComb.SphereReconstruction.lifts_of_dimension_le_two
/-- info: 'TopComb.SphereReconstruction.lifts_of_dimension_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.lifts_of_dimension_le_two

#check TopComb.SphereReconstruction.Example.isShellingOrder_facet
/-- info: 'TopComb.SphereReconstruction.Example.isShellingOrder_facet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Example.isShellingOrder_facet

#check TopComb.SphereReconstruction.Example.two_incident
/-- info: 'TopComb.SphereReconstruction.Example.two_incident' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Example.two_incident

#check TopComb.SphereReconstruction.Example.isShellable
/-- info: 'TopComb.SphereReconstruction.Example.isShellable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Example.isShellable

#check TopComb.SphereReconstruction.Example.isClosedWeakPseudomanifold
/-- info: 'TopComb.SphereReconstruction.Example.isClosedWeakPseudomanifold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Example.isClosedWeakPseudomanifold

#check TopComb.SphereReconstruction.Example.nonempty_homeomorph_sphere
/-- info: 'TopComb.SphereReconstruction.Example.nonempty_homeomorph_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Example.nonempty_homeomorph_sphere

#check TopComb.SphereReconstruction.Example.restriction_edge
/-- info: 'TopComb.SphereReconstruction.Example.restriction_edge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Example.restriction_edge

#check TopComb.SphereReconstruction.Example.tail_and_star
/-- info: 'TopComb.SphereReconstruction.Example.tail_and_star' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Example.tail_and_star

#check TopComb.SphereReconstruction.Example.witness_spec
/-- info: 'TopComb.SphereReconstruction.Example.witness_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Example.witness_spec

#check TopComb.SphereReconstruction.Example.no_free_vertex
/-- info: 'TopComb.SphereReconstruction.Example.no_free_vertex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Example.no_free_vertex

#check TopComb.SphereReconstruction.Example.not_prunable
/-- info: 'TopComb.SphereReconstruction.Example.not_prunable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Example.not_prunable

#check TopComb.SphereReconstruction.Verified.correct
/-- info: 'TopComb.SphereReconstruction.Verified.correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Verified.correct

#check TopComb.SphereReconstruction.Verified.unique
/-- info: 'TopComb.SphereReconstruction.Verified.unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Verified.unique

#check TopComb.SphereReconstruction.Prunable.strip_eq
/-- info: 'TopComb.SphereReconstruction.Prunable.strip_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Prunable.strip_eq

#check TopComb.SphereReconstruction.Prunable.exists_verified
/-- info: 'TopComb.SphereReconstruction.Prunable.exists_verified' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Prunable.exists_verified

#check TopComb.SphereReconstruction.lifts_of_verified
/-- info: 'TopComb.SphereReconstruction.lifts_of_verified' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.lifts_of_verified

#check TopComb.SphereReconstruction.Example.reverse_shells
/-- info: 'TopComb.SphereReconstruction.Example.reverse_shells' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Example.reverse_shells

#check TopComb.SphereReconstruction.Example.schedule_correct
/-- info: 'TopComb.SphereReconstruction.Example.schedule_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Example.schedule_correct

#check TopComb.SphereReconstruction.Example.verified_table
/-- info: 'TopComb.SphereReconstruction.Example.verified_table' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Example.verified_table

#check TopComb.SphereReconstruction.Example.lifts
/-- info: 'TopComb.SphereReconstruction.Example.lifts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Example.lifts

#check TopComb.SphereReconstruction.Shells.last_star
/-- info: 'TopComb.SphereReconstruction.Shells.last_star' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Shells.last_star

#check TopComb.SphereReconstruction.Shells.eq_of_last_two
/-- info: 'TopComb.SphereReconstruction.Shells.eq_of_last_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.Shells.eq_of_last_two

#check TopComb.SphereReconstruction.ends_in_star
/-- info: 'TopComb.SphereReconstruction.ends_in_star' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.ends_in_star

#check TopComb.SphereReconstruction.lifts_of_shellable_deletions
/-- info: 'TopComb.SphereReconstruction.lifts_of_shellable_deletions' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SphereReconstruction.lifts_of_shellable_deletions
