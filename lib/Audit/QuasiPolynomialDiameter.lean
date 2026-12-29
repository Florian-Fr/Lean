import TopComb.Polytopes.QuasiPolynomialDiameter

/-! # Axiom audit of the library: The theorem of Kalai and Kleitman on the diameter of graphs of polyhedra

Source: G. Kalai, D. J. Kleitman, *A quasi-polynomial bound for the diameter of graphs of
polyhedra*, Bull. Amer. Math. Soc. 26 (1992), 315–316, arXiv:math/9204233. Each result is checked to
depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular on no
`sorryAx`). Run with `lake env lean -DwarningAsError=true Audit/QuasiPolynomialDiameter.lean`. The
file imports only the modules of the results it checks, not the root `TopComb`. -/

-- Theorem 1.
#check TopComb.Polytopes.diam_graph_le_rpow_logb_add_two

/-- info: 'TopComb.Polytopes.diam_graph_le_rpow_logb_add_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.diam_graph_le_rpow_logb_add_two

-- Theorem 1 for the largest diameter.
#check TopComb.Polytopes.maxDiamPolyhedron_le_rpow_logb_add_two

/-- info: 'TopComb.Polytopes.maxDiamPolyhedron_le_rpow_logb_add_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.maxDiamPolyhedron_le_rpow_logb_add_two

-- A smaller exponent.
#check TopComb.Polytopes.exists_walk_length_le_rpow_logb_add_one

/-- info: 'TopComb.Polytopes.exists_walk_length_le_rpow_logb_add_one' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Polytopes.exists_walk_length_le_rpow_logb_add_one
