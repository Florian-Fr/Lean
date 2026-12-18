module

import MetricReconstruction.KarcherEnergy

/-! Statements and transitive axioms for finite-law Karcher energy. -/

#check MetricReconstruction.exists_karcherMinimizer
/--
info: 'MetricReconstruction.exists_karcherMinimizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.exists_karcherMinimizer

#check MetricReconstruction.mem_ball_two_mul_of_karcherMinimizer
/--
info: 'MetricReconstruction.mem_ball_two_mul_of_karcherMinimizer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.mem_ball_two_mul_of_karcherMinimizer

#check MetricReconstruction.eq_of_karcherMinimizer_of_forall_support_sq_lt
/--
info: 'MetricReconstruction.eq_of_karcherMinimizer_of_forall_support_sq_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetricReconstruction.eq_of_karcherMinimizer_of_forall_support_sq_lt
