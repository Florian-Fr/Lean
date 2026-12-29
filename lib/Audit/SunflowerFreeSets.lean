import TopComb.Combinatorics.SunflowerFreeFamilies
import TopComb.Combinatorics.SunflowerFreeWords

/-! # Axiom audit of the library: sets without a sunflower of three members

Source: E. Naslund, W. F. Sawin, *Upper bounds for sunflower-free sets*, Forum Math. Sigma 5 (2017)
e15, arXiv:1606.09575. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/SunflowerFreeSets.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Lemma 6, for any number of variables.
#check TopComb.SliceRank.sliceRank_eq_card

/-- info: 'TopComb.SliceRank.sliceRank_eq_card' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SliceRank.sliceRank_eq_card

-- Lemma 6, the lower bound.
#check TopComb.SliceRank.card_le_of_hasSliceRankLE

/-- info: 'TopComb.SliceRank.card_le_of_hasSliceRankLE' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SliceRank.card_le_of_hasSliceRankLE

-- Upper bounds for the slice rank.
#check TopComb.SliceRank.hasSliceRankLE_of_expansion

/-- info: 'TopComb.SliceRank.hasSliceRankLE_of_expansion' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SliceRank.hasSliceRankLE_of_expansion

-- Families without a sunflower of three sets.
#check TopComb.sunflowerFree_three_iff

/-- info: 'TopComb.sunflowerFree_three_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sunflowerFree_three_iff

-- Section 2, the layers.
#check TopComb.card_le_of_sunflowerFree_of_card_eq

/-- info: 'TopComb.card_le_of_sunflowerFree_of_card_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_of_sunflowerFree_of_card_eq

-- Theorem 3.
#check TopComb.card_le_of_sunflowerFree_three

/-- info: 'TopComb.card_le_of_sunflowerFree_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_of_sunflowerFree_three

-- The bound in the abstract.
#check TopComb.card_le_of_sunflowerFree_three'

/-- info: 'TopComb.card_le_of_sunflowerFree_three'' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_of_sunflowerFree_three'

-- The estimate of the binomial sum in the abstract.
#check TopComb.sum_choose_third_le

/-- info: 'TopComb.sum_choose_third_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sum_choose_third_le

-- Theorem 3, the capacity.
#check TopComb.sunflowerCapacity_three_le

/-- info: 'TopComb.sunflowerCapacity_three_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sunflowerCapacity_three_le

-- Theorem 8, finite form.
#check TopComb.card_le_one_add_capsetCapacity_pow

/-- info: 'TopComb.card_le_one_add_capsetCapacity_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_one_add_capsetCapacity_pow

-- Theorem 8.
#check TopComb.sunflowerCapacity_three_le_sqrt

/-- info: 'TopComb.sunflowerCapacity_three_le_sqrt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.sunflowerCapacity_three_le_sqrt

-- Sunflowers of three words.
#check TopComb.wordSunflowerFree_three_iff

/-- info: 'TopComb.wordSunflowerFree_three_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.wordSunflowerFree_three_iff

-- Theorem 5 for a finite abelian group.
#check TopComb.card_le_of_wordSunflowerFree_three

/-- info: 'TopComb.card_le_of_wordSunflowerFree_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_of_wordSunflowerFree_three

-- Theorem 5.
#check TopComb.card_le_of_wordSunflowerFree_zmod

/-- info: 'TopComb.card_le_of_wordSunflowerFree_zmod' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_le_of_wordSunflowerFree_zmod
