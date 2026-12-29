import TopComb.MatroidHVectors.CorankTwo

/-! # Axiom audit of the library: h-vectors of matroids of small rank or corank

These are the results of J. DeLoera, Y. Kemper and S. Klee, *h-vectors of small matroid complexes*
(arXiv:1106.2576). Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/MatroidHVectors.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 2.1
#check TopComb.MatroidHVectors.isPureOSequence_of_eRank_le_two

/-- info: 'TopComb.MatroidHVectors.isPureOSequence_of_eRank_le_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidHVectors.isPureOSequence_of_eRank_le_two

-- Theorem 3.1
#check TopComb.MatroidHVectors.isPureOSequence_dual_of_eRank_eq_two

/-- info: 'TopComb.MatroidHVectors.isPureOSequence_dual_of_eRank_eq_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidHVectors.isPureOSequence_dual_of_eRank_eq_two

-- Theorem 4.1
#check TopComb.MatroidHVectors.isPureOSequence_first_hNumbers

/-- info: 'TopComb.MatroidHVectors.isPureOSequence_first_hNumbers' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidHVectors.isPureOSequence_first_hNumbers

-- Stanley's conjecture for rank at most three
#check TopComb.MatroidHVectors.isPureOSequence_of_eRank_le_three

/-- info: 'TopComb.MatroidHVectors.isPureOSequence_of_eRank_le_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidHVectors.isPureOSequence_of_eRank_le_three

-- The numbers `h_0`, `h_1` and `h_2` in Sections 2 and 4
#check TopComb.MatroidHVectors.hNumber_eq_card_layer

/-- info: 'TopComb.MatroidHVectors.hNumber_eq_card_layer' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidHVectors.hNumber_eq_card_layer

-- The upper bound for `h_3` in Section 4
#check TopComb.MatroidHVectors.hNumber_three_le_card_layer

/-- info: 'TopComb.MatroidHVectors.hNumber_three_le_card_layer' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidHVectors.hNumber_three_le_card_layer

-- Lemma 4.2, the pure order ideal of partial transversals
#check TopComb.MatroidHVectors.isPureOSequence_layer

/-- info: 'TopComb.MatroidHVectors.isPureOSequence_layer' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidHVectors.isPureOSequence_layer

-- The number of its monomials of each degree
#check TopComb.MatroidHVectors.card_layer

/-- info: 'TopComb.MatroidHVectors.card_layer' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidHVectors.card_layer

-- Pure order ideals from covers
#check TopComb.MatroidHVectors.isPureOSequence_of_cover

/-- info: 'TopComb.MatroidHVectors.isPureOSequence_of_cover' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidHVectors.isPureOSequence_of_cover

-- The cover of the monomials of degree two in Lemma 4.3
#check TopComb.MatroidHVectors.exists_cover

/-- info: 'TopComb.MatroidHVectors.exists_cover' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidHVectors.exists_cover

-- A lower bound for `h_3` by the size of a parallel class
#check TopComb.MatroidHVectors.card_le_hNumber_three

/-- info: 'TopComb.MatroidHVectors.card_le_hNumber_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidHVectors.card_le_hNumber_three

-- The `h`-numbers of a matroid are nonnegative
#check TopComb.MatroidHVectors.hNumber_nonneg

/-- info: 'TopComb.MatroidHVectors.hNumber_nonneg' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidHVectors.hNumber_nonneg

-- Positivity without coloops
#check TopComb.MatroidHVectors.one_le_hNumber

/-- info: 'TopComb.MatroidHVectors.one_le_hNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidHVectors.one_le_hNumber

-- The inequality of Brown and Colbourn in Theorem 1.2, for `α = 1`
#check TopComb.MatroidHVectors.sum_neg_one_pow_mul_hNumber_nonneg

/-- info: 'TopComb.MatroidHVectors.sum_neg_one_pow_mul_hNumber_nonneg' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidHVectors.sum_neg_one_pow_mul_hNumber_nonneg

-- Deletion and contraction
#check TopComb.MatroidHVectors.hPolynomial_eq_delete_add_contract

/-- info: 'TopComb.MatroidHVectors.hPolynomial_eq_delete_add_contract' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidHVectors.hPolynomial_eq_delete_add_contract

-- The pure order ideal in Section 3
#check TopComb.MatroidHVectors.isPureOSequence_staircase

/-- info: 'TopComb.MatroidHVectors.isPureOSequence_staircase' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidHVectors.isPureOSequence_staircase
