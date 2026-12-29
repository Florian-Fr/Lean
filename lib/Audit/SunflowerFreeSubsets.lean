import TopComb.Combinatorics.SunflowerFreeSubsets

/-! # Axiom audit of the library: the sunflower conjecture of Erdős and Szemerédi

Source: M. Bucić, F. He, H. Lee, *Proof of the Erdős–Szemerédi sunflower conjecture*,
arXiv:2610.26686. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/SunflowerFreeSubsets.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- The theorem in the abstract.
#check TopComb.exists_card_le_pow_of_sunflowerFree

/-- info: 'TopComb.exists_card_le_pow_of_sunflowerFree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_card_le_pow_of_sunflowerFree

-- Theorem 1.
#check TopComb.card_le_of_sunflowerFree

/-- info: 'TopComb.card_le_of_sunflowerFree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_of_sunflowerFree

-- Theorem 2, sunflower-free sets of words.
#check TopComb.card_le_of_wordSunflowerFree

/-- info: 'TopComb.card_le_of_wordSunflowerFree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_of_wordSunflowerFree

-- Lemma 3, diagonal functions.
#check TopComb.PolynomialMethod.card_le_finrank_of_diagonal

/-- info: 'TopComb.PolynomialMethod.card_le_finrank_of_diagonal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.card_le_finrank_of_diagonal

-- Proposition 7, the transfer from words to sets.
#check TopComb.card_le_of_forall_wordSunflowerFree

/-- info: 'TopComb.card_le_of_forall_wordSunflowerFree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_of_forall_wordSunflowerFree

-- Introduction, not all subsets belong to a sunflower-free family.
#check TopComb.SunflowerFree.card_add_one_le

/-- info: 'TopComb.SunflowerFree.card_add_one_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SunflowerFree.card_add_one_le

-- Section 5.1, monochromatic sunflowers.
#check TopComb.exists_isSunflower_of_coloring

/-- info: 'TopComb.exists_isSunflower_of_coloring' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_isSunflower_of_coloring
