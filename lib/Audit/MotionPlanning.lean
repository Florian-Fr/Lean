import TopComb.MotionPlanning.Theorem
import TopComb.MotionPlanning.BorsukUlam

/-! Axiom audit for lifted motion planning and Borsuk–Ulam. The Hobby–Rice theorem is audited in
`Audit/HobbyRice.lean`. -/

#check TopComb.MotionPlanning.LiftedSystem.exists_equivariant_sphere_map

/-- info: 'TopComb.MotionPlanning.LiftedSystem.exists_equivariant_sphere_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MotionPlanning.LiftedSystem.exists_equivariant_sphere_map

#check TopComb.MotionPlanning.exists_equivariant_sphere_map

/-- info: 'TopComb.MotionPlanning.exists_equivariant_sphere_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MotionPlanning.exists_equivariant_sphere_map

#check TopComb.MotionPlanning.exists_equivariant_sphere_map_of_full

/-- info: 'TopComb.MotionPlanning.exists_equivariant_sphere_map_of_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MotionPlanning.exists_equivariant_sphere_map_of_full

#check TopComb.MotionPlanning.exists_zero_of_continuous_odd_sphere_finrank

/-- info: 'TopComb.MotionPlanning.exists_zero_of_continuous_odd_sphere_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MotionPlanning.exists_zero_of_continuous_odd_sphere_finrank
