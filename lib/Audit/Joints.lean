import TopComb.Incidences.Joints

/-! # Axiom audit of the library: joints of lines

Source: H. Kaplan, M. Sharir, E. Shustin, *On lines and joints*, arXiv:0906.0558. Each result is
checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular
on no `sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/Joints.lean`. The file imports
only the modules of the results it checks, not the root `TopComb`. -/

-- Proposition 2.
#check TopComb.PolynomialMethod.exists_vanishing_polynomial

/-- info: 'TopComb.PolynomialMethod.exists_vanishing_polynomial' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.exists_vanishing_polynomial

-- The dimension of the space of polynomials.
#check TopComb.PolynomialMethod.finrank_restrictTotalDegree

/-- info: 'TopComb.PolynomialMethod.finrank_restrictTotalDegree' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.finrank_restrictTotalDegree

-- Restriction to curves.
#check TopComb.PolynomialMethod.aeval_eq_zero_of_card_lt

/-- info: 'TopComb.PolynomialMethod.aeval_eq_zero_of_card_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.aeval_eq_zero_of_card_lt

-- Restriction to lines.
#check TopComb.PolynomialMethod.eval_line_eq_zero_of_card_lt

/-- info: 'TopComb.PolynomialMethod.eval_line_eq_zero_of_card_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.eval_line_eq_zero_of_card_lt

-- Generic projections.
#check TopComb.PolynomialMethod.exists_projection

/-- info: 'TopComb.PolynomialMethod.exists_projection' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.PolynomialMethod.exists_projection

-- The definition of joints.
#check TopComb.isJoint_iff_iSup_direction_eq_top

/-- info: 'TopComb.isJoint_iff_iSup_direction_eq_top' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isJoint_iff_iSup_direction_eq_top

-- Theorem 1.
#check TopComb.maxJoints_isTheta

/-- info: 'TopComb.maxJoints_isTheta' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.maxJoints_isTheta

-- Theorem 1, the upper bound.
#check TopComb.ncard_isJoint_pow_le

/-- info: 'TopComb.ncard_isJoint_pow_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ncard_isJoint_pow_le

-- Theorem 1, the upper bound with real exponents.
#check TopComb.ncard_isJoint_le_rpow

/-- info: 'TopComb.ncard_isJoint_le_rpow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ncard_isJoint_le_rpow

-- The grid.
#check TopComb.exists_lines_pow_le_ncard_isJoint

/-- info: 'TopComb.exists_lines_pow_le_ncard_isJoint' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_lines_pow_le_ncard_isJoint

-- Theorem 1, the lower bound.
#check TopComb.rpow_le_maxJoints

/-- info: 'TopComb.rpow_le_maxJoints' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.rpow_le_maxJoints

-- Extension (1), curves with polynomial parametrizations.
#check TopComb.card_pow_le_of_isCurveJoint_self

/-- info: 'TopComb.card_pow_le_of_isCurveJoint_self' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_pow_le_of_isCurveJoint_self

-- Extensions (1) and (2).
#check TopComb.card_pow_le_of_isCurveJoint

/-- info: 'TopComb.card_pow_le_of_isCurveJoint' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_pow_le_of_isCurveJoint

-- Extension (2).
#check TopComb.ncard_isJointOfRank_le_rpow

/-- info: 'TopComb.ncard_isJointOfRank_le_rpow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ncard_isJointOfRank_le_rpow
