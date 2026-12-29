import TopComb.Piercing.BoxFractionalHelly

/-! # Axiom audit of the library: the fractional Helly theorem for boxes

Source: I. Bárány, F. Fodor, A. Martínez-Pérez, L. Montejano, D. Oliveros, A. Pór, *A fractional
Helly theorem for boxes*, arXiv:1410.0467. Each result is checked to depend on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env
lean -DwarningAsError=true Audit/BoxFractionalHelly.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- The edges of the intersection graph and the subfamilies of two members with a common point.
#check TopComb.ncard_edgeSet_intersectionGraph

/-- info: 'TopComb.ncard_edgeSet_intersectionGraph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ncard_edgeSet_intersectionGraph


-- Theorem 1: the bound for `T(n, k, d)`, for open boxes, closed boxes and products of intervals.
#check TopComb.Piercing.maxIntersectingPairs

/-- info: 'TopComb.Piercing.maxIntersectingPairs' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.maxIntersectingPairs

#check TopComb.Piercing.maxIntersectingPairs_isOpenBox_lt

/-- info: 'TopComb.Piercing.maxIntersectingPairs_isOpenBox_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.maxIntersectingPairs_isOpenBox_lt

#check TopComb.Piercing.maxIntersectingPairs_isClosedBox_lt

/-- info: 'TopComb.Piercing.maxIntersectingPairs_isClosedBox_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.maxIntersectingPairs_isClosedBox_lt

#check TopComb.Piercing.maxIntersectingPairs_lt

/-- info: 'TopComb.Piercing.maxIntersectingPairs_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.maxIntersectingPairs_lt

#check TopComb.Piercing.maxIntersectingPairs_le_of_isIntervalProduct

/-- info: 'TopComb.Piercing.maxIntersectingPairs_le_of_isIntervalProduct' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.maxIntersectingPairs_le_of_isIntervalProduct

#check TopComb.Piercing.ncard_edgeSet_le_of_forall_ncard_le

/-- info: 'TopComb.Piercing.ncard_edgeSet_le_of_forall_ncard_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.ncard_edgeSet_le_of_forall_ncard_le


-- Proposition 1: the value `T(n, k, 1)`, and the intervals that attain it.
#check TopComb.Piercing.maxIntersectingPairs_isOpenBox_one

/-- info: 'TopComb.Piercing.maxIntersectingPairs_isOpenBox_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.maxIntersectingPairs_isOpenBox_one

#check TopComb.Piercing.maxIntersectingPairs_isClosedBox_one

/-- info: 'TopComb.Piercing.maxIntersectingPairs_isClosedBox_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.maxIntersectingPairs_isClosedBox_one

#check TopComb.Piercing.exists_isOpenBox_card_edgeSet_eq

/-- info: 'TopComb.Piercing.exists_isOpenBox_card_edgeSet_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.exists_isOpenBox_card_edgeSet_eq

#check TopComb.Piercing.exists_isClosedBox_card_edgeSet_eq

/-- info: 'TopComb.Piercing.exists_isClosedBox_card_edgeSet_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.exists_isClosedBox_card_edgeSet_eq


-- Corollary 1.
#check TopComb.Piercing.exists_le_ncard_of_box

/-- info: 'TopComb.Piercing.exists_le_ncard_of_box' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.exists_le_ncard_of_box

#check TopComb.Piercing.exists_le_ncard_of_mul_sq_le

/-- info: 'TopComb.Piercing.exists_le_ncard_of_mul_sq_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.exists_le_ncard_of_mul_sq_le


-- The fractional Helly theorem for boxes.
#check TopComb.Piercing.exists_pos_forall_box

/-- info: 'TopComb.Piercing.exists_pos_forall_box' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.exists_pos_forall_box

#check TopComb.Piercing.exists_mul_le_ncard_of_box

/-- info: 'TopComb.Piercing.exists_mul_le_ncard_of_box' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.exists_mul_le_ncard_of_box

#check TopComb.Piercing.exists_mul_le_ncard_of_mul_choose_two_le

/-- info: 'TopComb.Piercing.exists_mul_le_ncard_of_mul_choose_two_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.exists_mul_le_ncard_of_mul_choose_two_le


-- Theorem 2: the bound `(1 - d √(1 - α)) n`.
#check TopComb.Piercing.exists_one_sub_mul_sqrt_mul_le_ncard_of_box

/-- info: 'TopComb.Piercing.exists_one_sub_mul_sqrt_mul_le_ncard_of_box' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.exists_one_sub_mul_sqrt_mul_le_ncard_of_box

#check TopComb.Piercing.exists_one_sub_mul_sqrt_mul_le_ncard

/-- info: 'TopComb.Piercing.exists_one_sub_mul_sqrt_mul_le_ncard' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.exists_one_sub_mul_sqrt_mul_le_ncard


-- Example 1: the Turán graph as intersection graph.
#check TopComb.Piercing.exists_isOpenBox_intersectionGraph_eq_turanGraph

/-- info: 'TopComb.Piercing.exists_isOpenBox_intersectionGraph_eq_turanGraph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.exists_isOpenBox_intersectionGraph_eq_turanGraph

#check TopComb.Piercing.exists_isClosedBox_intersectionGraph_eq_turanGraph

/-- info: 'TopComb.Piercing.exists_isClosedBox_intersectionGraph_eq_turanGraph' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.exists_isClosedBox_intersectionGraph_eq_turanGraph


-- The threshold `1 - 1 / d`.
#check TopComb.Piercing.exists_isOpenBox_forall_ncard_le

/-- info: 'TopComb.Piercing.exists_isOpenBox_forall_ncard_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.exists_isOpenBox_forall_ncard_le

#check TopComb.Piercing.exists_isClosedBox_forall_ncard_le

/-- info: 'TopComb.Piercing.exists_isClosedBox_forall_ncard_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.exists_isClosedBox_forall_ncard_le

#check TopComb.Piercing.exists_hasFractionalHelly_isOpenBox_iff

/-- info: 'TopComb.Piercing.exists_hasFractionalHelly_isOpenBox_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.exists_hasFractionalHelly_isOpenBox_iff

#check TopComb.Piercing.exists_hasFractionalHelly_isClosedBox_iff

/-- info: 'TopComb.Piercing.exists_hasFractionalHelly_isClosedBox_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Piercing.exists_hasFractionalHelly_isClosedBox_iff
