import TopComb.LineTransversals.ThreeLines
import TopComb.LineTransversals.TwoLines

/-! # Axiom audit of the library: Line transversals of families of connected sets in the plane

Source: D. McGinnis, S. Zerbib, *Line transversals in families of connected sets the plane*,
arXiv:2103.05565. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/LineTransversals.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 1.1: six families and three lines.
#check TopComb.LineTransversals.exists_piercedByLines_three

/-- info: 'TopComb.LineTransversals.exists_piercedByLines_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LineTransversals.exists_piercedByLines_three

-- Finite families of connected sets that need not be compact.
#check TopComb.LineTransversals.exists_piercedByLines_three_of_finite

/-- info: 'TopComb.LineTransversals.exists_piercedByLines_three_of_finite' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LineTransversals.exists_piercedByLines_three_of_finite

-- One of the three lines contains a prescribed point.
#check TopComb.LineTransversals.exists_piercedByLinesThrough_three

/-- info: 'TopComb.LineTransversals.exists_piercedByLinesThrough_three' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LineTransversals.exists_piercedByLinesThrough_three

-- One family with the property `T(3)`.
#check TopComb.LineTransversals.piercedByLines_three_of_hasPropertyT

/-- info: 'TopComb.LineTransversals.piercedByLines_three_of_hasPropertyT' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LineTransversals.piercedByLines_three_of_hasPropertyT

-- One family whose triples are tight.
#check TopComb.LineTransversals.piercedByLines_three_of_isTightTriple

/-- info: 'TopComb.LineTransversals.piercedByLines_three_of_isTightTriple' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LineTransversals.piercedByLines_three_of_isTightTriple

-- A line that meets a third of the sets.
#check TopComb.LineTransversals.exists_line_meets_third_of_hasPropertyT

/-- info: 'TopComb.LineTransversals.exists_line_meets_third_of_hasPropertyT' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LineTransversals.exists_line_meets_third_of_hasPropertyT

-- Theorem 3.1: four families and two lines.
#check TopComb.LineTransversals.exists_piercedByLines_two

/-- info: 'TopComb.LineTransversals.exists_piercedByLines_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LineTransversals.exists_piercedByLines_two

-- One family with the property `T(4)`.
#check TopComb.LineTransversals.piercedByLines_two_of_hasPropertyT

/-- info: 'TopComb.LineTransversals.piercedByLines_two_of_hasPropertyT' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.LineTransversals.piercedByLines_two_of_hasPropertyT
