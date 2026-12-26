import TopComb.ColoredTverberg.BaranyLarman

/-! # Axiom audit of the library: disjoint rainbow simplices for `r + 1` prime

Prints the statements of `TopComb/ColoredTverberg/BaranyLarman.lean` and checks that each depends on
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. Run with
`lake env lean -DwarningAsError=true Audit/BaranyLarmanPrimes.lean`. -/

#check @TopComb.exists_rainbow_simplices_of_succ_prime
/--
info: 'TopComb.exists_rainbow_simplices_of_succ_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rainbow_simplices_of_succ_prime

#check @TopComb.exists_rainbow_simplices_two
/--
info: 'TopComb.exists_rainbow_simplices_two' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rainbow_simplices_two

#check @TopComb.exists_rainbow_simplices_line
/--
info: 'TopComb.exists_rainbow_simplices_line' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rainbow_simplices_line

#check @TopComb.exists_coloring_of_pairwise_disjoint
/--
info: 'TopComb.exists_coloring_of_pairwise_disjoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coloring_of_pairwise_disjoint

#check @TopComb.exists_rainbow_simplices_of_succ_prime_finset
/--
info: 'TopComb.exists_rainbow_simplices_of_succ_prime_finset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rainbow_simplices_of_succ_prime_finset

#check @TopComb.exists_rainbow_simplices_line_finset
/--
info: 'TopComb.exists_rainbow_simplices_line_finset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_rainbow_simplices_line_finset
