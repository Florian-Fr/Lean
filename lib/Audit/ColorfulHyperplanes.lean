import TopComb.ColoredTverberg.HyperplaneCounterexamples

/-! # Axiom audit of the library: colorful partitions of hyperplanes

Source: J. P. Carvalho, P. Soberón, *Counterexamples to the Colorful Tverberg Conjecture for
Hyperplanes*, arXiv:2108.07680. Each result is checked to depend on no axioms beyond `propext`,
`Classical.choice` and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean
-DwarningAsError=true Audit/ColorfulHyperplanes.lean`. The file imports only the modules of the
results it checks, not the root `TopComb`. -/

-- Theorem 1.4.
#check TopComb.ColorfulHyperplanes.exists_hyperplanes_disjoint_simplices

/-- info: 'TopComb.ColorfulHyperplanes.exists_hyperplanes_disjoint_simplices' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHyperplanes.exists_hyperplanes_disjoint_simplices

-- Theorem 2.1.
#check TopComb.ColorfulHyperplanes.exists_disjoint_triangles

/-- info: 'TopComb.ColorfulHyperplanes.exists_disjoint_triangles' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHyperplanes.exists_disjoint_triangles

-- Theorem 2.2.
#check TopComb.ColorfulHyperplanes.exists_disjoint_simplices_diagonal

/-- info: 'TopComb.ColorfulHyperplanes.exists_disjoint_simplices_diagonal' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHyperplanes.exists_disjoint_simplices_diagonal

-- Section 2, weak general position.
#check TopComb.ColorfulHyperplanes.det_baseNormal_ne_zero

/-- info: 'TopComb.ColorfulHyperplanes.det_baseNormal_ne_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHyperplanes.det_baseNormal_ne_zero

-- Section 2, perturbation to general position.
#check TopComb.ColorfulHyperplanes.eventually_inGeneralPosition

/-- info: 'TopComb.ColorfulHyperplanes.eventually_inGeneralPosition' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHyperplanes.eventually_inGeneralPosition

-- Hyperplanes in general position are different.
#check TopComb.ColorfulHyperplanes.InGeneralPosition.injective

/-- info: 'TopComb.ColorfulHyperplanes.InGeneralPosition.injective' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.ColorfulHyperplanes.InGeneralPosition.injective
