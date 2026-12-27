import TopComb.Kneser.StableVector
import TopComb.Kneser.ThreeStableLarge
import TopComb.Kneser.ThreeStableTriples

/-! # Axiom audit of the library: The chromatic number of `3`-stable Kneser graphs

Source: W.-C. Chen, A. Parker, S. Zerbib, *The chromatic number of 3-stable Kneser graphs*,
arXiv:2607.12912. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/ThreeStableKneser.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Sets with gaps at least `s₁, …, s_{k-1}, 2` (Daneshpajouh, Osztényi).
#check TopComb.familyChromatic_isVectorStable

/-- info: 'TopComb.familyChromatic_isVectorStable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_isVectorStable

-- Theorem 4.2.
#check TopComb.familyChromatic_isVectorStable_three

/-- info: 'TopComb.familyChromatic_isVectorStable_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_isVectorStable_three

-- The number of `s`-stable sets.
#check TopComb.StableKneser.mul_card_stableSets

/-- info: 'TopComb.StableKneser.mul_card_stableSets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableKneser.mul_card_stableSets

-- Lemma 4.1.
#check TopComb.StableKneser.familyChromatic_threeStable_of_card

/-- info: 'TopComb.StableKneser.familyChromatic_threeStable_of_card' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableKneser.familyChromatic_threeStable_of_card

-- Intersecting families that are not stars.
#check TopComb.StableKneser.factorial_mul_card_le

/-- info: 'TopComb.StableKneser.factorial_mul_card_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableKneser.factorial_mul_card_le

-- Theorem 1.5.
#check TopComb.familyChromatic_two_threeStable_of_large

/-- info: 'TopComb.familyChromatic_two_threeStable_of_large' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_two_threeStable_of_large

-- Theorem 1.5 for the graph.
#check TopComb.chromaticNumber_threeStable_of_large

/-- info: 'TopComb.chromaticNumber_threeStable_of_large' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chromaticNumber_threeStable_of_large

-- Theorem 1.6.
#check TopComb.familyChromatic_two_threeStable_triples

/-- info: 'TopComb.familyChromatic_two_threeStable_triples' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.familyChromatic_two_threeStable_triples

-- Theorem 1.6 for the graph.
#check TopComb.chromaticNumber_threeStable_triples

/-- info: 'TopComb.chromaticNumber_threeStable_triples' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.chromaticNumber_threeStable_triples

-- Theorem 1.10 for `s = 3`, the bound.
#check TopComb.StableKneser.card_le_of_intersecting_triples

/-- info: 'TopComb.StableKneser.card_le_of_intersecting_triples' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.StableKneser.card_le_of_intersecting_triples
