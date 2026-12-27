import TopComb.AbstractConvexity.BoxConvexity
import TopComb.AbstractConvexity.PolynomialConvexity
import TopComb.AbstractConvexity.SeparableFractionalHelly

/-! # Axiom audit of the library: The fractional Helly number for separable convexity spaces

Source: A. F. Holmsen, Z. Patáková, *The fractional Helly number for separable convexity spaces*,
arXiv:2412.01445. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/SeparableConvexity.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Many boxes in a dense set of tuples (Erdős, Simonovits).
#check TopComb.exists_card_injective_boxArrays_ge

/-- info: 'TopComb.exists_card_injective_boxArrays_ge' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_card_injective_boxArrays_ge

-- Lemma 5.
#check TopComb.AbstractConvexity.exists_separated_of_iInter_hull_eq_empty

/-- info: 'TopComb.AbstractConvexity.exists_separated_of_iInter_hull_eq_empty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.exists_separated_of_iInter_hull_eq_empty

-- Lemma 6.
#check TopComb.AbstractConvexity.exists_inter_nonempty_or_isSeparablePart

/-- info: 'TopComb.AbstractConvexity.exists_inter_nonempty_or_isSeparablePart' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.exists_inter_nonempty_or_isSeparablePart

-- Proposition 4.
#check TopComb.AbstractConvexity.exists_hasWeakColorfulHelly_of_isSeparable

/-- info: 'TopComb.AbstractConvexity.exists_hasWeakColorfulHelly_of_isSeparable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.exists_hasWeakColorfulHelly_of_isSeparable

-- Theorem 1.
#check TopComb.AbstractConvexity.exists_hasFractionalHelly_of_isSeparable

/-- info: 'TopComb.AbstractConvexity.exists_hasFractionalHelly_of_isSeparable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.exists_hasFractionalHelly_of_isSeparable

-- Theorem 1 in terms of the fractional Helly number.
#check TopComb.AbstractConvexity.fractionalHellyNumber_le_of_isSeparable

/-- info: 'TopComb.AbstractConvexity.fractionalHellyNumber_le_of_isSeparable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.fractionalHellyNumber_le_of_isSeparable

-- Corollary 2.
#check TopComb.AbstractConvexity.fractionalHellyNumber_le_two_pow

/-- info: 'TopComb.AbstractConvexity.fractionalHellyNumber_le_two_pow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.fractionalHellyNumber_le_two_pow

-- The fractional Helly number of boxes.
#check TopComb.AbstractConvexity.fractionalHellyNumber_boxConvexity

/-- info: 'TopComb.AbstractConvexity.fractionalHellyNumber_boxConvexity' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.fractionalHellyNumber_boxConvexity

-- Proposition 3.
#check TopComb.AbstractConvexity.exists_polynomialConvexity_same_intersections

/-- info: 'TopComb.AbstractConvexity.exists_polynomialConvexity_same_intersections'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.exists_polynomialConvexity_same_intersections

-- Quadratic inequalities: the fractional Helly number is infinite.
#check TopComb.AbstractConvexity.fractionalHellyNumber_polynomialConvexity

/-- info: 'TopComb.AbstractConvexity.fractionalHellyNumber_polynomialConvexity' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.fractionalHellyNumber_polynomialConvexity

-- The dual VC dimension of all halfspaces of this space is infinite.
#check TopComb.AbstractConvexity.not_dualVCDimLE_halfspaces_polynomialConvexity

/-- info: 'TopComb.AbstractConvexity.not_dualVCDimLE_halfspaces_polynomialConvexity'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.not_dualVCDimLE_halfspaces_polynomialConvexity

-- Section 1.3, the solution sets of finite systems.
#check TopComb.AbstractConvexity.fractionalHellyNumber_polynomialSolutionSets

/-- info: 'TopComb.AbstractConvexity.fractionalHellyNumber_polynomialSolutionSets'
  depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.AbstractConvexity.fractionalHellyNumber_polynomialSolutionSets
