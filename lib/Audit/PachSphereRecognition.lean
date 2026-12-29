module

import TopComb.TopologicalPach.PachSphereRecognition

/-! # Axiom audit: nonsphere Pach bound in dimensions two and at least five. -/

#check TopComb.TopologicalPach.poincare_two_topological
/-- info: 'TopComb.TopologicalPach.poincare_two_topological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.poincare_two_topological

#check TopComb.TopologicalPach.sharp_pach_of_not_sphere_two
/-- info: 'TopComb.TopologicalPach.sharp_pach_of_not_sphere_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.sharp_pach_of_not_sphere_two

#check TopComb.TopologicalPach.sharp_pach_of_not_sphere_high_dim
/-- info: 'TopComb.TopologicalPach.sharp_pach_of_not_sphere_high_dim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.sharp_pach_of_not_sphere_high_dim

#check TopComb.TopologicalPach.sharp_pach_of_not_sphere_of_low_dim_poincare
/-- info: 'TopComb.TopologicalPach.sharp_pach_of_not_sphere_of_low_dim_poincare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.TopologicalPach.sharp_pach_of_not_sphere_of_low_dim_poincare
