import TopComb.FlagPseudomanifolds.Main
import TopComb.FlagPseudomanifolds.Attainment

/-! # Flag simplicial pseudomanifolds and spheres, arXiv:0807.4369 -/

#check TopComb.FlagPseudomanifolds.pseudomanifold
#check TopComb.FlagPseudomanifolds.connected
#check TopComb.FlagPseudomanifolds.subdivision
#check TopComb.FlagPseudomanifolds.face_count
#check TopComb.FlagPseudomanifolds.h_mono
#check TopComb.FlagPseudomanifolds.h_delete
#check TopComb.FlagPseudomanifolds.lower
#check TopComb.FlagPseudomanifolds.doubly_sphere
#check TopComb.FlagPseudomanifolds.sphere_lower
#check TopComb.FlagPseudomanifolds.cross_flag
#check TopComb.FlagPseudomanifolds.cross_sphere
#check TopComb.FlagPseudomanifolds.cross_number
#check TopComb.FlagPseudomanifolds.h_numbers
#check TopComb.FlagPseudomanifolds.sphere_numbers
#check TopComb.FlagPseudomanifolds.normal_connected
#check TopComb.FlagPseudomanifolds.skeleton

/-- info: 'TopComb.FlagPseudomanifolds.pseudomanifold' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagPseudomanifolds.pseudomanifold

/-- info: 'TopComb.FlagPseudomanifolds.connected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagPseudomanifolds.connected

/-- info: 'TopComb.FlagPseudomanifolds.subdivision' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagPseudomanifolds.subdivision

/-- info: 'TopComb.FlagPseudomanifolds.face_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagPseudomanifolds.face_count

/-- info: 'TopComb.FlagPseudomanifolds.h_mono' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagPseudomanifolds.h_mono

/-- info: 'TopComb.FlagPseudomanifolds.h_delete' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagPseudomanifolds.h_delete

/-- info: 'TopComb.FlagPseudomanifolds.lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagPseudomanifolds.lower

/-- info: 'TopComb.FlagPseudomanifolds.doubly_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagPseudomanifolds.doubly_sphere

/-- info: 'TopComb.FlagPseudomanifolds.sphere_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagPseudomanifolds.sphere_lower

/-- info: 'TopComb.FlagPseudomanifolds.cross_flag' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagPseudomanifolds.cross_flag

/-- info: 'TopComb.FlagPseudomanifolds.cross_sphere' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagPseudomanifolds.cross_sphere

/-- info: 'TopComb.FlagPseudomanifolds.cross_number' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagPseudomanifolds.cross_number

/-- info: 'TopComb.FlagPseudomanifolds.h_numbers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagPseudomanifolds.h_numbers

/-- info: 'TopComb.FlagPseudomanifolds.sphere_numbers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagPseudomanifolds.sphere_numbers

/-- info: 'TopComb.FlagPseudomanifolds.normal_connected' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagPseudomanifolds.normal_connected

/-- info: 'TopComb.FlagPseudomanifolds.skeleton' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FlagPseudomanifolds.skeleton
