module

import TopComb.Cech.Floyd
import TopComb.Cech.FloydEuler

/-!
# Axiom audit for Floyd's inequality and Euler characteristics in Čech cohomology

`Cech/Floyd.lean`: the vanishing of the Smith groups and of the cohomology of the fixed point set
in large degrees, and Theorem III.7.9 of Bredon, *Introduction to Compact Transformation Groups*
(p. 144). `Cech/FloydEuler.lean`: Theorem III.7.10 (p. 145). Every guarded axiom list is
contained in `[propext, Classical.choice, Quot.sound]`.
-/

#check @TopComb.exists_forall_ge_eq_zero_of_tsum_Ici_lt_top

/--
info: 'TopComb.exists_forall_ge_eq_zero_of_tsum_Ici_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_forall_ge_eq_zero_of_tsum_Ici_lt_top

#check @TopComb.Cech.GCovering.subsingleton_smithCohomology_of_dimLE

/--
info: 'TopComb.Cech.GCovering.subsingleton_smithCohomology_of_dimLE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.subsingleton_smithCohomology_of_dimLE

#check @TopComb.Cech.GCovering.subsingleton_fixedCohomology_of_dimLE

/--
info: 'TopComb.Cech.GCovering.subsingleton_fixedCohomology_of_dimLE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.GCovering.subsingleton_fixedCohomology_of_dimLE

#check @TopComb.Cech.exists_toSmithCohomology_eq_of_finitistic

/--
info: 'TopComb.Cech.exists_toSmithCohomology_eq_of_finitistic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.exists_toSmithCohomology_eq_of_finitistic

#check @TopComb.Cech.isZero_smithCohomology_of_finitistic

/--
info: 'TopComb.Cech.isZero_smithCohomology_of_finitistic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.isZero_smithCohomology_of_finitistic

#check @TopComb.Cech.subsingleton_smithCohomology_of_finitistic

/--
info: 'TopComb.Cech.subsingleton_smithCohomology_of_finitistic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_smithCohomology_of_finitistic

#check @TopComb.Cech.subsingleton_fixedPointsCohomology_of_finitistic

/--
info: 'TopComb.Cech.subsingleton_fixedPointsCohomology_of_finitistic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.subsingleton_fixedPointsCohomology_of_finitistic

#check @TopComb.Cech.rank_smithCohomology_fixed_step

/--
info: 'TopComb.Cech.rank_smithCohomology_fixed_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.rank_smithCohomology_fixed_step

#check @TopComb.Cech.floyd_rank_inequality

/--
info: 'TopComb.Cech.floyd_rank_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.floyd_rank_inequality

#check @TopComb.Cech.floyd_rank_lt_top

/--
info: 'TopComb.Cech.floyd_rank_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.floyd_rank_lt_top

#check @TopComb.le_tsum_Ici

/--
info: 'TopComb.le_tsum_Ici' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.le_tsum_Ici

#check @TopComb.tsum_Ici_lt_top_of_tsum_lt_top

/--
info: 'TopComb.tsum_Ici_lt_top_of_tsum_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.tsum_Ici_lt_top_of_tsum_lt_top

#check @TopComb.gradedEulerChar_prod

/--
info: 'TopComb.gradedEulerChar_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.gradedEulerChar_prod

#check @TopComb.Cech.floyd_euler

/--
info: 'TopComb.Cech.floyd_euler' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.floyd_euler

#check @TopComb.Cech.floyd_euler_modEq

/--
info: 'TopComb.Cech.floyd_euler_modEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Cech.floyd_euler_modEq
