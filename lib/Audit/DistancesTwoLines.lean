import TopComb.Incidences.DistancesTwoLines

/-! # Axiom audit of the library: Distinct distances between two lines

Source: M. Sharir, A. Sheffer, J. Solymosi, *Distinct distances on two lines*, arXiv:1302.3081.
Each result is checked to depend on no axioms beyond `propext`, `Classical.choice` and
`Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/DistancesTwoLines.lean`. The file imports only the modules of the results it checks, not the
root `TopComb`. -/

open TopComb.Incidences

-- Theorem 1.1
#check min_le_card_distances_two_lines

/-- info:
  'TopComb.Incidences.min_le_card_distances_two_lines'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.min_le_card_distances_two_lines

-- Corollary 1.2, the balanced case
#check rpow_le_card_distances_two_lines

/-- info:
  'TopComb.Incidences.rpow_le_card_distances_two_lines'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.rpow_le_card_distances_two_lines

-- The constant, for signed distances from the intersection point
#check distanceBound_le

/-- info:
  'TopComb.Incidences.distanceBound_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.distanceBound_le

-- The number of quadruples with equal distances
#check card_equal_distances_le

/-- info:
  'TopComb.Incidences.card_equal_distances_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.card_equal_distances_le

-- Parallel lines
#check card_distances_parallel_le

/-- info:
  'TopComb.Incidences.card_distances_parallel_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.card_distances_parallel_le

-- Orthogonal lines
#check card_distances_orthogonal_le

/-- info:
  'TopComb.Incidences.card_distances_orthogonal_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.card_distances_orthogonal_le

-- The trivial lower bound
#check card_le_two_mul_card_distancesBetween

/-- info:
  'TopComb.Incidences.card_le_two_mul_card_distancesBetween'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.card_le_two_mul_card_distancesBetween

-- Parts of hyperbolas meet at most once
#check subsingleton_distanceHyperbola_inter

/-- info:
  'TopComb.Incidences.subsingleton_distanceHyperbola_inter'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.subsingleton_distanceHyperbola_inter

-- Incidences between points and curves
#check card_incidences_curves_le

/-- info:
  'TopComb.Incidences.card_incidences_curves_le'
  depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Incidences.card_incidences_curves_le
