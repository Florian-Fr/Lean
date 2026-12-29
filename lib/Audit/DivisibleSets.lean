import TopComb.DivisibleSets.PlanarSubsets
import TopComb.DivisibleSets.SimplicialBases

/-! # Axiom audit of the library: Divisible sets

Source: J. R. Reay, *Several generalizations of Tverberg's theorem*, Israel J. Math. 34 (1979),
238–244. Each result is checked to depend on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/DivisibleSets.lean`. The file imports only the modules of the results it checks, not the
root `TopComb`. -/

-- Two divisible points: Theorems 5 and 8, Corollary 5.1
#check TopComb.DivisibleSets.exists_ne_isDivisiblePoint

/-- info: 'TopComb.DivisibleSets.exists_ne_isDivisiblePoint' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.exists_ne_isDivisiblePoint

#check TopComb.DivisibleSets.exists_subset_ne_isDivisiblePoint

/-- info: 'TopComb.DivisibleSets.exists_subset_ne_isDivisiblePoint' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.exists_subset_ne_isDivisiblePoint

#check TopComb.DivisibleSets.isDivisible_one_of_card

/-- info: 'TopComb.DivisibleSets.isDivisible_one_of_card' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.isDivisible_one_of_card

-- Convex sets of divisible points: Lemma 6 (first part), Theorem 7, Corollaries 7.1, 7.2, 7.3
#check TopComb.isDivisiblePoint_iff_forall_le_card

/-- info: 'TopComb.isDivisiblePoint_iff_forall_le_card' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isDivisiblePoint_iff_forall_le_card

#check TopComb.DivisibleSets.convex_isDivisiblePoint

/-- info: 'TopComb.DivisibleSets.convex_isDivisiblePoint' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.convex_isDivisiblePoint

#check TopComb.DivisibleSets.isDivisible_one_of_convex

/-- info: 'TopComb.DivisibleSets.isDivisible_one_of_convex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.isDivisible_one_of_convex

#check TopComb.DivisibleSets.isDivisible_one_of_finrank_eq_two

/-- info: 'TopComb.DivisibleSets.isDivisible_one_of_finrank_eq_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.isDivisible_one_of_finrank_eq_two

#check TopComb.DivisibleSets.exists_subset_isDivisible_one_of_convex

/-- info: 'TopComb.DivisibleSets.exists_subset_isDivisible_one_of_convex' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.exists_subset_isDivisible_one_of_convex

#check TopComb.DivisibleSets.exists_subset_isDivisible_one_of_finrank_eq_two

/-- info: 'TopComb.DivisibleSets.exists_subset_isDivisible_one_of_finrank_eq_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.exists_subset_isDivisible_one_of_finrank_eq_two

-- The example of a cross basis
#check TopComb.DivisibleSets.card_crossBasis

/-- info: 'TopComb.DivisibleSets.card_crossBasis' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.card_crossBasis

#check TopComb.DivisibleSets.isDivisiblePoint_crossBasis_iff

/-- info: 'TopComb.DivisibleSets.isDivisiblePoint_crossBasis_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.isDivisiblePoint_crossBasis_iff

#check TopComb.DivisibleSets.not_isDivisible_one_crossBasis

/-- info: 'TopComb.DivisibleSets.not_isDivisible_one_crossBasis' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.not_isDivisible_one_crossBasis

-- The numbers T(d, r, n): Lemma 1 and Theorem 3
#check TopComb.DivisibleSets.reayNumber_le_iff

/-- info: 'TopComb.DivisibleSets.reayNumber_le_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.reayNumber_le_iff

#check TopComb.DivisibleSets.reayNumber_le

/-- info: 'TopComb.DivisibleSets.reayNumber_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.reayNumber_le

#check TopComb.DivisibleSets.reayNumber_self

/-- info: 'TopComb.DivisibleSets.reayNumber_self' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.reayNumber_self

#check TopComb.DivisibleSets.reayNumber_eq_of_lt

/-- info: 'TopComb.DivisibleSets.reayNumber_eq_of_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.reayNumber_eq_of_lt

#check TopComb.DivisibleSets.reayNumber_one

/-- info: 'TopComb.DivisibleSets.reayNumber_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.reayNumber_one

#check TopComb.DivisibleSets.reayNumber_mono

/-- info: 'TopComb.DivisibleSets.reayNumber_mono' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.reayNumber_mono

#check TopComb.DivisibleSets.reayNumber_parts_mono

/-- info: 'TopComb.DivisibleSets.reayNumber_parts_mono' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.reayNumber_parts_mono

#check TopComb.DivisibleSets.reayNumber_dim_mono

/-- info: 'TopComb.DivisibleSets.reayNumber_dim_mono' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.reayNumber_dim_mono

#check TopComb.DivisibleSets.reayNumber_dim_one

/-- info: 'TopComb.DivisibleSets.reayNumber_dim_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.reayNumber_dim_one

#check TopComb.DivisibleSets.le_reayNumber

/-- info: 'TopComb.DivisibleSets.le_reayNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.le_reayNumber

#check TopComb.DivisibleSets.reayNumber_of_parts_eq_dim_add_one

/-- info: 'TopComb.DivisibleSets.reayNumber_of_parts_eq_dim_add_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.reayNumber_of_parts_eq_dim_add_one

-- Multiples of a simplicial positive basis: Theorem 2, Corollaries 2.1 and 2.2
#check TopComb.DivisibleSets.three_le_card_of_pairwise_inter

/-- info: 'TopComb.DivisibleSets.three_le_card_of_pairwise_inter' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.three_le_card_of_pairwise_inter

#check TopComb.DivisibleSets.exists_forall_three_le_card

/-- info: 'TopComb.DivisibleSets.exists_forall_three_le_card' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.exists_forall_three_le_card

#check TopComb.DivisibleSets.min_le_reayNumber_two

/-- info: 'TopComb.DivisibleSets.min_le_reayNumber_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.min_le_reayNumber_two

#check TopComb.DivisibleSets.reayNumber_two_two

/-- info: 'TopComb.DivisibleSets.reayNumber_two_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.reayNumber_two_two

#check TopComb.DivisibleSets.reayNumber_three_three_two

/-- info: 'TopComb.DivisibleSets.reayNumber_three_three_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.reayNumber_three_three_two

#check TopComb.DivisibleSets.reayNumber_three_bounds

/-- info: 'TopComb.DivisibleSets.reayNumber_three_bounds' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.DivisibleSets.reayNumber_three_bounds
