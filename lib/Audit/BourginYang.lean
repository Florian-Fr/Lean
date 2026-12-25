import TopComb.Index.FadellHusseini.Additivity
import TopComb.Index.FadellHusseini.StiefelZeros

/-! # Axiom audit of the library: Additivity of the Fadell–Husseini index and Bourgin–Yang theorems

Checks that the results listed here depend on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`. Run with `lake env lean -DwarningAsError=true Audit/BourginYang.lean`. -/

-- Additivity of the index for a cover by two open invariant subsets
#check TopComb.FadellHusseini.index_mul_le_of_cover

/--
info: 'TopComb.FadellHusseini.index_mul_le_of_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FadellHusseini.index_mul_le_of_cover

-- The index form of the Bourgin–Yang theorem, for neighbourhoods of the zero set
#check TopComb.FadellHusseini.mul_euler_mem_index

/--
info: 'TopComb.FadellHusseini.mul_euler_mem_index' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FadellHusseini.mul_euler_mem_index

-- The genus of the zero set and the index
#check TopComb.FadellHusseini.prod_mul_euler_mem_index_of_genusLE

/--
info: 'TopComb.FadellHusseini.prod_mul_euler_mem_index_of_genusLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FadellHusseini.prod_mul_euler_mem_index_of_genusLE

-- The genus of zero sets of maps on products of spheres
#check TopComb.FadellHusseini.sum_lt_card_add_of_genusLE

/--
info: 'TopComb.FadellHusseini.sum_lt_card_add_of_genusLE' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FadellHusseini.sum_lt_card_add_of_genusLE

-- The dimension of zero sets of maps on products of spheres
#check TopComb.FadellHusseini.sum_le_card_add_coveringDim_zeros

/--
info: 'TopComb.FadellHusseini.sum_le_card_add_coveringDim_zeros' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FadellHusseini.sum_le_card_add_coveringDim_zeros

-- The dimension of zero sets of maps on products of spheres, for given multiplicities
#check TopComb.FadellHusseini.sum_le_sum_add_coveringDim_zeros

/--
info: 'TopComb.FadellHusseini.sum_le_sum_add_coveringDim_zeros' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FadellHusseini.sum_le_sum_add_coveringDim_zeros

-- The dimension of zero sets of odd maps of spheres
#check TopComb.FadellHusseini.le_add_coveringDim_zeros

/--
info: 'TopComb.FadellHusseini.le_add_coveringDim_zeros' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FadellHusseini.le_add_coveringDim_zeros

-- The dimension of zero sets of maps on Stiefel manifolds, ideal form
#check TopComb.FadellHusseini.card_add_coveringDim_zeros_stiefel

/--
info: 'TopComb.FadellHusseini.card_add_coveringDim_zeros_stiefel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FadellHusseini.card_add_coveringDim_zeros_stiefel

-- The dimension of zero sets of maps on Stiefel manifolds, for given multiplicities
#check TopComb.FadellHusseini.sum_add_coveringDim_zeros_stiefel

/--
info: 'TopComb.FadellHusseini.sum_add_coveringDim_zeros_stiefel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FadellHusseini.sum_add_coveringDim_zeros_stiefel

-- The dimension of zero sets in the Fadell–Husseini theorem for Stiefel manifolds
#check TopComb.FadellHusseini.choose_two_le_coveringDim_zeros_stiefel

/--
info: 'TopComb.FadellHusseini.choose_two_le_coveringDim_zeros_stiefel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.FadellHusseini.choose_two_le_coveringDim_zeros_stiefel
