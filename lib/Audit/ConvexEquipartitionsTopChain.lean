module

import TopComb.ConvexEquipartitions.BoundaryZeros

/-!
# Axiom audit: the chain of the maximal chains above a minimal cell of the configuration space

The statements of the main results on conical stratifications, on the boundary of the chain and the
binomial coefficients, and on the suspended form, and a check that they depend on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`.
-/

open TopComb.ConvexEquipartitions

#check @TopComb.ConvexEquipartitions.IsConeFan.combination_unique
/--
info: 'TopComb.ConvexEquipartitions.IsConeFan.combination_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.IsConeFan.combination_unique

#check @TopComb.ConvexEquipartitions.IsConeFan.exists_combination
/--
info: 'TopComb.ConvexEquipartitions.IsConeFan.exists_combination' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.IsConeFan.exists_combination

#check @TopComb.ConvexEquipartitions.IsConeFan.exists_fullChain
/--
info: 'TopComb.ConvexEquipartitions.IsConeFan.exists_fullChain' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.IsConeFan.exists_fullChain

#check @TopComb.ConvexEquipartitions.IsConeFan.sum_topCoeff_mul_cobdry
/--
info: 'TopComb.ConvexEquipartitions.IsConeFan.sum_topCoeff_mul_cobdry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.IsConeFan.sum_topCoeff_mul_cobdry

#check @TopComb.ConvexEquipartitions.IsConeFan.topCoeff_eq_one_or
/--
info: 'TopComb.ConvexEquipartitions.IsConeFan.topCoeff_eq_one_or' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.IsConeFan.topCoeff_eq_one_or

#check @TopComb.ConvexEquipartitions.isConeFan_cellOf
/--
info: 'TopComb.ConvexEquipartitions.isConeFan_cellOf' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.isConeFan_cellOf

#check @TopComb.ConvexEquipartitions.cellValue_smul
/--
info: 'TopComb.ConvexEquipartitions.cellValue_smul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.cellValue_smul

#check @TopComb.ConvexEquipartitions.exists_sum_topCoeff_mul_cobdry_eq
/--
info: 'TopComb.ConvexEquipartitions.exists_sum_topCoeff_mul_cobdry_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_sum_topCoeff_mul_cobdry_eq

#check @TopComb.ConvexEquipartitions.dvd_sum_topCoeff_mul_cobdry
/--
info: 'TopComb.ConvexEquipartitions.dvd_sum_topCoeff_mul_cobdry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.dvd_sum_topCoeff_mul_cobdry

#check @TopComb.ConvexEquipartitions.relFreeCx_suspComplex
/--
info: 'TopComb.ConvexEquipartitions.relFreeCx_suspComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.relFreeCx_suspComplex

#check @TopComb.ConvexEquipartitions.card_le_of_mem_suspComplex
/--
info: 'TopComb.ConvexEquipartitions.card_le_of_mem_suspComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.card_le_of_mem_suspComplex

#check @TopComb.ConvexEquipartitions.dvd_sum_suspCoeff_mul_cobdry
/--
info: 'TopComb.ConvexEquipartitions.dvd_sum_suspCoeff_mul_cobdry' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.dvd_sum_suspCoeff_mul_cobdry

#check @TopComb.ConvexEquipartitions.linMap_suspValue_ne_zero
/--
info: 'TopComb.ConvexEquipartitions.linMap_suspValue_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.linMap_suspValue_ne_zero

#check @TopComb.ConvexEquipartitions.sum_suspCoeff_mul_obs
/--
info: 'TopComb.ConvexEquipartitions.sum_suspCoeff_mul_obs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.sum_suspCoeff_mul_obs

#check @TopComb.ConvexEquipartitions.exists_suspValue
/--
info: 'TopComb.ConvexEquipartitions.exists_suspValue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_suspValue

#check @TopComb.ConvexEquipartitions.exists_eq_zero_of_suspComplex
/--
info: 'TopComb.ConvexEquipartitions.exists_eq_zero_of_suspComplex' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ConvexEquipartitions.exists_eq_zero_of_suspComplex
