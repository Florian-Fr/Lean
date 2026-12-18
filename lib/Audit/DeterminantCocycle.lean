import TopComb.GroupTheory.DeterminantCocycle
import TopComb.GroupTheory.InflationTwo

/-! # Axiom audit of determinant classes and degree-two inflation -/

#check TopComb.determinantTwoCocycle_class_ne_zero

/-- info: 'TopComb.determinantTwoCocycle_class_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.determinantTwoCocycle_class_ne_zero

#check TopComb.determinantOfGroupCoordinates_eq_zero_of_mem_proper_subgroup

/-- info: 'TopComb.determinantOfGroupCoordinates_eq_zero_of_mem_proper_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.determinantOfGroupCoordinates_eq_zero_of_mem_proper_subgroup

#check TopComb.injective_explicitMap2_of_pow_eq_one_on_kernel

/-- info: 'TopComb.injective_explicitMap2_of_pow_eq_one_on_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.injective_explicitMap2_of_pow_eq_one_on_kernel
