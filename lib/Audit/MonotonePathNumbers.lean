import TopComb.Combinatorics.MonotonePathTowerBounds

/-! # Axiom audit of the library: monochromatic monotone paths and high-dimensional partitions

Source: G. Moshkovitz, A. Shapira, *Ramsey theory, integer partitions and a new proof of the
Erdős–Szekeres theorem*, arXiv:1206.4001. Each result is checked to depend on no axioms beyond
`propext`, `Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env
lean -DwarningAsError=true Audit/MonotonePathNumbers.lean`. The file imports only the modules of
the results it checks, not the root `TopComb`. -/

-- Theorem 1.
#check TopComb.monotonePathNumber_three

/-- info: 'TopComb.monotonePathNumber_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.monotonePathNumber_three

-- Theorem 2.
#check TopComb.two_rpow_le_partitionCount

/-- info: 'TopComb.two_rpow_le_partitionCount' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_rpow_le_partitionCount

-- Theorem 3.
#check TopComb.monotonePathNumber_le_expTower

/-- info: 'TopComb.monotonePathNumber_le_expTower' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.monotonePathNumber_le_expTower

-- Theorem 4.
#check TopComb.exists_expTower_le_monotonePathNumber

/-- info: 'TopComb.exists_expTower_le_monotonePathNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_expTower_le_monotonePathNumber

-- Theorem 5, for every number of colors.
#check TopComb.monotonePathNumber_eq

/-- info: 'TopComb.monotonePathNumber_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.monotonePathNumber_eq

-- Theorem 5, colorings without monochromatic monotone paths.
#check TopComb.exists_coloring_iff

/-- info: 'TopComb.exists_coloring_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_coloring_iff

-- The defining property of the monotone path numbers.
#check TopComb.forall_hasMonochromaticPath_iff

/-- info: 'TopComb.forall_hasMonochromaticPath_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.forall_hasMonochromaticPath_iff

-- Corollary 1, the lower bound.
#check TopComb.two_rpow_le_monotonePathNumber_three

/-- info: 'TopComb.two_rpow_le_monotonePathNumber_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_rpow_le_monotonePathNumber_three

-- Corollary 1, the upper bound.
#check TopComb.monotonePathNumber_three_le

/-- info: 'TopComb.monotonePathNumber_three_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.monotonePathNumber_three_le

-- Corollary 2.
#check TopComb.exists_monotonePathNumber_two_eq

/-- info: 'TopComb.exists_monotonePathNumber_two_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_monotonePathNumber_two_eq

-- Corollary 3.
#check TopComb.exists_expTower_le_monotonePathNumber_le

/-- info: 'TopComb.exists_expTower_le_monotonePathNumber_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_expTower_le_monotonePathNumber_le

-- Section 2.1, cups and caps.
#check TopComb.exists_cup_or_cap_of_monotonePathNumber

/-- info: 'TopComb.exists_cup_or_cap_of_monotonePathNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_cup_or_cap_of_monotonePathNumber

-- Pairs of vertices.
#check TopComb.monotonePathNumber_two

/-- info: 'TopComb.monotonePathNumber_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.monotonePathNumber_two

-- Observation 2.1.
#check TopComb.card_lowerSet_eq_partitionCount

/-- info: 'TopComb.card_lowerSet_eq_partitionCount' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.card_lowerSet_eq_partitionCount

-- Partitions decrease in every line.
#check TopComb.antitone_iff_forall_line

/-- info: 'TopComb.antitone_iff_forall_line' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.antitone_iff_forall_line

-- Equation (2).
#check TopComb.partitionCount_one

/-- info: 'TopComb.partitionCount_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionCount_one

-- Equation (4).
#check TopComb.partitionCount_le

/-- info: 'TopComb.partitionCount_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.partitionCount_le

-- Lemma 2.6.
#check TopComb.exists_le_card_layer

/-- info: 'TopComb.exists_le_card_layer' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_le_card_layer

-- Lemma 3.5.
#check TopComb.two_rpow_le_monotonePathNumber

/-- info: 'TopComb.two_rpow_le_monotonePathNumber' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.two_rpow_le_monotonePathNumber

-- The upper bound for one step.
#check TopComb.monotonePathNumber_succ_le

/-- info: 'TopComb.monotonePathNumber_succ_le' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.monotonePathNumber_succ_le
