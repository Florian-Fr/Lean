import TopComb.Combinatorics.ChvatalConjecture

/-! # Axiom audit of the library: two cases of Chvátal's conjecture

Source: J. Olarte, F. Santos, J. Spreer, *Short proof of two cases of Chvátal's conjecture*,
Discrete Mathematics 342 (2019), 2192–2194, arXiv:1804.03646. Each result is checked to depend on
no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run
with `lake env lean -DwarningAsError=true Audit/ChvatalConjecture.lean`. The file imports only the
module of the results it checks, not the root `TopComb`. -/

-- Theorem 1.2, the theorem of Kleitman and Magnanti.
#check TopComb.ChvatalConjecture.card_le_max_card_star

/-- info: 'TopComb.ChvatalConjecture.card_le_max_card_star' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChvatalConjecture.card_le_max_card_star

-- Theorem 1.3, the theorem of Sterboul.
#check TopComb.ChvatalConjecture.exists_card_le_card_star_of_card_le_three

/-- info: 'TopComb.ChvatalConjecture.exists_card_le_card_star_of_card_le_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChvatalConjecture.exists_card_le_card_star_of_card_le_three

-- Lemma 2.1.
#check TopComb.ChvatalConjecture.intersecting_flip

/-- info: 'TopComb.ChvatalConjecture.intersecting_flip' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChvatalConjecture.intersecting_flip

-- Corollary 2.2.
#check TopComb.ChvatalConjecture.exists_improvement

/-- info: 'TopComb.ChvatalConjecture.exists_improvement' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChvatalConjecture.exists_improvement

-- Lemma 3.1(1).
#check TopComb.ChvatalConjecture.hasReduction_of_card_dangling_le_one

/-- info: 'TopComb.ChvatalConjecture.hasReduction_of_card_dangling_le_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChvatalConjecture.hasReduction_of_card_dangling_le_one

-- Lemma 3.1(2).
#check TopComb.ChvatalConjecture.hasReduction_of_card_inter_le_one

/-- info: 'TopComb.ChvatalConjecture.hasReduction_of_card_inter_le_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChvatalConjecture.hasReduction_of_card_inter_le_one

-- Lemma 3.1(3).
#check TopComb.ChvatalConjecture.hasReduction_of_not_edge

/-- info: 'TopComb.ChvatalConjecture.hasReduction_of_not_edge' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChvatalConjecture.hasReduction_of_not_edge

-- Families of triangles without a reduction.
#check TopComb.ChvatalConjecture.hasReduction_or_card_le_ten

/-- info: 'TopComb.ChvatalConjecture.hasReduction_or_card_le_ten' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ChvatalConjecture.hasReduction_or_card_le_ten
