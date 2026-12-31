import EvasivenessFourFifths

/-! # Audit: a four-fifths lower bound for the query complexity of monotone graph properties -/

-- Definitions in the statements
#check @TopComb.Evasive.FourFifths.GraphProperty
#check @TopComb.Evasive.FourFifths.DecidesWithin
#check @TopComb.DecisionTree
#check @TopComb.DecisionTree.depth
#check @TopComb.PotentialEdge
#check @TopComb.Evasive.FourFifths.Three.PrimePower
#check @TopComb.Evasive.FourFifths.Three.W
#check @TopComb.Evasive.FourFifths.Three.MMSPrimeInput
#check @TopComb.Evasive.FourFifths.Three.mmsWindow
#check @TopComb.Evasive.FourFifths.Three.SymmetricShortIntervals
#check @TopComb.Evasive.FourFifths.Three.ceilWindow
#check @TopComb.Evasive.FourFifths.Three.PrimeWindow
#check @TopComb.Evasive.FiveBlocks.MarkedAxioms
#check @TopComb.Evasive.FourFifths.Certificate.formula

#check @TopComb.Evasive.FourFifths.Three.mms_monotone
/-- info: 'TopComb.Evasive.FourFifths.Three.mms_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.mms_monotone

#check @TopComb.Evasive.FourFifths.Three.mms_fraction_monotone
/-- info: 'TopComb.Evasive.FourFifths.Three.mms_fraction_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.mms_fraction_monotone

#check @TopComb.Evasive.FourFifths.Three.arithmetic_monotone
/-- info: 'TopComb.Evasive.FourFifths.Three.arithmetic_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.arithmetic_monotone

#check @TopComb.Evasive.FourFifths.Three.arithmetic_three_prime_powers
/-- info: 'TopComb.Evasive.FourFifths.Three.arithmetic_three_prime_powers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.arithmetic_three_prime_powers

#check @TopComb.Evasive.FourFifths.Three.shortInterval_lower_bound
/-- info: 'TopComb.Evasive.FourFifths.Three.shortInterval_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.shortInterval_lower_bound

#check @TopComb.Evasive.FourFifths.Three.primeWindow_lower_bound
/-- info: 'TopComb.Evasive.FourFifths.Three.primeWindow_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.primeWindow_lower_bound

#check @TopComb.Evasive.FiveBlocks.marked_no_solution
/-- info: 'TopComb.Evasive.FiveBlocks.marked_no_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FiveBlocks.marked_no_solution

#check @TopComb.Evasive.FiveBlocks.marked_no_solution_of_unsat
/-- info: 'TopComb.Evasive.FiveBlocks.marked_no_solution_of_unsat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FiveBlocks.marked_no_solution_of_unsat

#check @TopComb.Evasive.FourFifths.Certificate.formula_unsat
/-- info: 'TopComb.Evasive.FourFifths.Certificate.formula_unsat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Certificate.formula_unsat

#check @TopComb.Evasive.FourFifths.restriction_orbit_hZero
/-- info: 'TopComb.Evasive.FourFifths.restriction_orbit_hZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.restriction_orbit_hZero

#check @TopComb.Evasive.FourFifths.cyclicEuler
/-- info: 'TopComb.Evasive.FourFifths.cyclicEuler' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.cyclicEuler

#check @TopComb.Evasive.FourFifths.Blocks.equal_five_cards
/-- info: 'TopComb.Evasive.FourFifths.Blocks.equal_five_cards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.equal_five_cards

#check @TopComb.Evasive.FourFifths.Three.boundary_small_of_equal
/-- info: 'TopComb.Evasive.FourFifths.Three.boundary_small_of_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.boundary_small_of_equal

#check @TopComb.Evasive.FourFifths.Three.boundary_spanning_cut_of_equal
/-- info: 'TopComb.Evasive.FourFifths.Three.boundary_spanning_cut_of_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.boundary_spanning_cut_of_equal

#check @TopComb.Evasive.FourFifths.Blocks.cut_five_of_marked_obstruction
/-- info: 'TopComb.Evasive.FourFifths.Blocks.cut_five_of_marked_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Blocks.cut_five_of_marked_obstruction

#check @TopComb.Evasive.FourFifths.Three.actual_cut_of_marked_obstruction
/-- info: 'TopComb.Evasive.FourFifths.Three.actual_cut_of_marked_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.actual_cut_of_marked_obstruction

#check @TopComb.Evasive.FourFifths.Three.add_on
/-- info: 'TopComb.Evasive.FourFifths.Three.add_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.add_on

#check @TopComb.Evasive.FourFifths.Three.automatic_on
/-- info: 'TopComb.Evasive.FourFifths.Three.automatic_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.automatic_on

#check @TopComb.Evasive.FourFifths.Three.four_fifths_fraction_monotone
/-- info: 'TopComb.Evasive.FourFifths.Three.four_fifths_fraction_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.four_fifths_fraction_monotone

#check @TopComb.Evasive.FourFifths.Three.four_fifths_fraction
/-- info: 'TopComb.Evasive.FourFifths.Three.four_fifths_fraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.four_fifths_fraction

#check @TopComb.Evasive.FourFifths.Three.linearPrimeWindow
/-- info: 'TopComb.Evasive.FourFifths.Three.linearPrimeWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.linearPrimeWindow

#check @TopComb.NumberTheory.ThreePrimeWindows.three_primes_two_in_window
/-- info: 'TopComb.NumberTheory.ThreePrimeWindows.three_primes_two_in_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.NumberTheory.ThreePrimeWindows.three_primes_two_in_window
