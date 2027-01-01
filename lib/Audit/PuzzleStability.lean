import TopComb.PuzzleStability.Main
import TopComb.PuzzleStability.Shuffle

/-! # Stability of square configurations and their marked subspaces -/

#check TopComb.PuzzleStability.Fits.injective
/-- info: 'TopComb.PuzzleStability.Fits.injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.Fits.injective

#check TopComb.PuzzleStability.radius_continuous
/-- info: 'TopComb.PuzzleStability.radius_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.radius_continuous

#check TopComb.PuzzleStability.radius_pos
/-- info: 'TopComb.PuzzleStability.radius_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.radius_pos

#check TopComb.PuzzleStability.radius_gap
/-- info: 'TopComb.PuzzleStability.radius_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.radius_gap

#check TopComb.PuzzleStability.axis_inside
/-- info: 'TopComb.PuzzleStability.axis_inside' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.axis_inside

#check TopComb.PuzzleStability.axis_step
/-- info: 'TopComb.PuzzleStability.axis_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.axis_step

#check TopComb.PuzzleStability.motion_gap
/-- info: 'TopComb.PuzzleStability.motion_gap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.motion_gap

#check TopComb.PuzzleStability.motion_point
/-- info: 'TopComb.PuzzleStability.motion_point' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.motion_point

#check TopComb.PuzzleStability.motion_continuous
/-- info: 'TopComb.PuzzleStability.motion_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.motion_continuous

#check TopComb.PuzzleStability.motion_zero
/-- info: 'TopComb.PuzzleStability.motion_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.motion_zero

#check TopComb.PuzzleStability.motion_square
/-- info: 'TopComb.PuzzleStability.motion_square' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.motion_square

#check TopComb.PuzzleStability.boardEquiv
/-- info: 'TopComb.PuzzleStability.boardEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.boardEquiv

#check TopComb.PuzzleStability.Exchange.trans
/-- info: 'TopComb.PuzzleStability.Exchange.trans' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.Exchange.trans

#check TopComb.PuzzleStability.all_placements
/-- info: 'TopComb.PuzzleStability.all_placements' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.all_placements

#check TopComb.PuzzleStability.Transport.trans
/-- info: 'TopComb.PuzzleStability.Transport.trans' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.Transport.trans

#check TopComb.PuzzleStability.Transport.adjacent
/-- info: 'TopComb.PuzzleStability.Transport.adjacent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.Transport.adjacent

#check TopComb.PuzzleStability.vacancy
/-- info: 'TopComb.PuzzleStability.vacancy' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.vacancy

#check TopComb.PuzzleStability.two_vacancies
/-- info: 'TopComb.PuzzleStability.two_vacancies' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.two_vacancies

#check TopComb.PuzzleStability.four_moves
/-- info: 'TopComb.PuzzleStability.four_moves' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.four_moves

#check TopComb.PuzzleStability.around
/-- info: 'TopComb.PuzzleStability.around' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.around

#check TopComb.PuzzleStability.Grid.escape
/-- info: 'TopComb.PuzzleStability.Grid.escape' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.Grid.escape

#check TopComb.PuzzleStability.Grid.to_target
/-- info: 'TopComb.PuzzleStability.Grid.to_target' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.Grid.to_target

#check TopComb.PuzzleStability.Grid.pair
/-- info: 'TopComb.PuzzleStability.Grid.pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.Grid.pair

#check TopComb.PuzzleStability.Grid.wide
/-- info: 'TopComb.PuzzleStability.Grid.wide' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.Grid.wide

#check TopComb.PuzzleStability.Grid.connected
/-- info: 'TopComb.PuzzleStability.Grid.connected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.Grid.connected

#check TopComb.PuzzleStability.puzzle
/-- info: 'TopComb.PuzzleStability.puzzle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.puzzle

#check TopComb.PuzzleStability.straight
/-- info: 'TopComb.PuzzleStability.straight' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.straight

#check TopComb.PuzzleStability.agrees_swap
/-- info: 'TopComb.PuzzleStability.agrees_swap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.agrees_swap

#check TopComb.PuzzleStability.realize
/-- info: 'TopComb.PuzzleStability.realize' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.realize

#check TopComb.PuzzleStability.snap_step
/-- info: 'TopComb.PuzzleStability.snap_step' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.snap_step

#check TopComb.PuzzleStability.aligned
/-- info: 'TopComb.PuzzleStability.aligned' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.aligned

#check TopComb.PuzzleStability.rounded_injective
/-- info: 'TopComb.PuzzleStability.rounded_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.rounded_injective

#check TopComb.PuzzleStability.rounding
/-- info: 'TopComb.PuzzleStability.rounding' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.rounding

#check TopComb.PuzzleStability.connected
/-- info: 'TopComb.PuzzleStability.connected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.connected

#check TopComb.PuzzleStability.points_connected
/-- info: 'TopComb.PuzzleStability.points_connected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.points_connected

#check TopComb.PuzzleStability.zero
/-- info: 'TopComb.PuzzleStability.zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.zero

#check TopComb.PuzzleStability.zero_range
/-- info: 'TopComb.PuzzleStability.zero_range' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.zero_range

#check TopComb.PuzzleStability.stable
/-- info: 'TopComb.PuzzleStability.stable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.stable

#check TopComb.PuzzleStability.zero_enlarge
/-- info: 'TopComb.PuzzleStability.zero_enlarge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.zero_enlarge

#check TopComb.PuzzleStability.stable_enlarge
/-- info: 'TopComb.PuzzleStability.stable_enlarge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.stable_enlarge

#check TopComb.PuzzleStability.integral_zero
/-- info: 'TopComb.PuzzleStability.integral_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.integral_zero

#check TopComb.PuzzleStability.integral_one
/-- info: 'TopComb.PuzzleStability.integral_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.integral_one

#check TopComb.PuzzleStability.motion_marked
/-- info: 'TopComb.PuzzleStability.motion_marked' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.motion_marked

#check TopComb.PuzzleStability.right_face
/-- info: 'TopComb.PuzzleStability.right_face' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.right_face

#check TopComb.PuzzleStability.height_le
/-- info: 'TopComb.PuzzleStability.height_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.height_le

#check TopComb.PuzzleStability.markedEquiv
/-- info: 'TopComb.PuzzleStability.markedEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.markedEquiv

#check TopComb.PuzzleStability.push_continuous
/-- info: 'TopComb.PuzzleStability.push_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.push_continuous

#check TopComb.PuzzleStability.deform
/-- info: 'TopComb.PuzzleStability.deform' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.deform

#check TopComb.PuzzleStability.extend_injective
/-- info: 'TopComb.PuzzleStability.extend_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.extend_injective

#check TopComb.PuzzleStability.extend_continuous
/-- info: 'TopComb.PuzzleStability.extend_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.extend_continuous

#check TopComb.PuzzleStability.forget_insert
/-- info: 'TopComb.PuzzleStability.forget_insert' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.forget_insert

#check TopComb.PuzzleStability.shift_injective
/-- info: 'TopComb.PuzzleStability.shift_injective' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.shift_injective

#check TopComb.PuzzleStability.shift_continuous
/-- info: 'TopComb.PuzzleStability.shift_continuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.shift_continuous

#check TopComb.PuzzleStability.forgetEquiv
/-- info: 'TopComb.PuzzleStability.forgetEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.forgetEquiv

#check TopComb.PuzzleStability.freeEquiv
/-- info: 'TopComb.PuzzleStability.freeEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.freeEquiv

#check TopComb.PuzzleStability.marked_stable
/-- info: 'TopComb.PuzzleStability.marked_stable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.marked_stable

#check TopComb.PuzzleStability.forget_stable
/-- info: 'TopComb.PuzzleStability.forget_stable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.forget_stable

#check TopComb.PuzzleStability.free_stable
/-- info: 'TopComb.PuzzleStability.free_stable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.free_stable

#check TopComb.PuzzleStability.intersection
/-- info: 'TopComb.PuzzleStability.intersection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.intersection

#check TopComb.PuzzleStability.square_intersection
/-- info: 'TopComb.PuzzleStability.square_intersection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PuzzleStability.square_intersection
