import TopComb.SimplicialResistance.Simplices

/-! # Axiom audit for effective resistance on simplicial complexes -/

#check TopComb.SimplicialResistance.isMoorePenrose_pseudoInverse
/-- info: 'TopComb.SimplicialResistance.isMoorePenrose_pseudoInverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.isMoorePenrose_pseudoInverse

#check TopComb.SimplicialResistance.IsMoorePenrose.unique
/-- info: 'TopComb.SimplicialResistance.IsMoorePenrose.unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.IsMoorePenrose.unique

#check TopComb.SimplicialResistance.resistanceOperator_eq_comp
/-- info: 'TopComb.SimplicialResistance.resistanceOperator_eq_comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.resistanceOperator_eq_comp

#check TopComb.SimplicialResistance.resistanceOperator_eq_projection
/-- info: 'TopComb.SimplicialResistance.resistanceOperator_eq_projection' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.resistanceOperator_eq_projection

#check TopComb.SimplicialResistance.isSymmetric_resistanceOperator
/-- info: 'TopComb.SimplicialResistance.isSymmetric_resistanceOperator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.isSymmetric_resistanceOperator

#check TopComb.SimplicialResistance.resistanceOperator_idempotent
/-- info: 'TopComb.SimplicialResistance.resistanceOperator_idempotent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.resistanceOperator_idempotent

#check TopComb.SimplicialResistance.range_resistanceOperator
/-- info: 'TopComb.SimplicialResistance.range_resistanceOperator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.range_resistanceOperator

#check TopComb.SimplicialResistance.ker_resistanceOperator
/-- info: 'TopComb.SimplicialResistance.ker_resistanceOperator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.ker_resistanceOperator

#check TopComb.SimplicialResistance.form_comm
/-- info: 'TopComb.SimplicialResistance.form_comm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.form_comm

#check TopComb.SimplicialResistance.resistance_nonneg
/-- info: 'TopComb.SimplicialResistance.resistance_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.resistance_nonneg

#check TopComb.SimplicialResistance.resistance_eq_norm_sq
/-- info: 'TopComb.SimplicialResistance.resistance_eq_norm_sq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.resistance_eq_norm_sq

#check TopComb.SimplicialResistance.solves_iff
/-- info: 'TopComb.SimplicialResistance.solves_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.solves_iff

#check TopComb.SimplicialResistance.thomson
/-- info: 'TopComb.SimplicialResistance.thomson' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.thomson

#check TopComb.SimplicialResistance.foster_eigenvalues
/-- info: 'TopComb.SimplicialResistance.foster_eigenvalues' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.foster_eigenvalues

#check TopComb.SimplicialResistance.foster_basis
/-- info: 'TopComb.SimplicialResistance.foster_basis' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.foster_basis

#check TopComb.SimplicialResistance.normalize_simplex
/-- info: 'TopComb.SimplicialResistance.normalize_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.normalize_simplex

#check TopComb.SimplicialResistance.inner_simplex
/-- info: 'TopComb.SimplicialResistance.inner_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.inner_simplex

#check TopComb.SimplicialResistance.boundary_zero
/-- info: 'TopComb.SimplicialResistance.boundary_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.boundary_zero

#check TopComb.SimplicialResistance.boundary_simplex
/-- info: 'TopComb.SimplicialResistance.boundary_simplex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.boundary_simplex

#check TopComb.SimplicialResistance.thomson_chains
/-- info: 'TopComb.SimplicialResistance.thomson_chains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.thomson_chains

#check TopComb.SimplicialResistance.foster_eigenvalues_chains
/-- info: 'TopComb.SimplicialResistance.foster_eigenvalues_chains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.foster_eigenvalues_chains

#check TopComb.SimplicialResistance.foster_basis_chains
/-- info: 'TopComb.SimplicialResistance.foster_basis_chains' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.foster_basis_chains

#check TopComb.SimplicialResistance.resistance_degree_zero
/-- info: 'TopComb.SimplicialResistance.resistance_degree_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.resistance_degree_zero

#check TopComb.SimplicialResistance.rank_adjoint_boundary
/-- info: 'TopComb.SimplicialResistance.rank_adjoint_boundary' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.rank_adjoint_boundary

#check TopComb.SimplicialResistance.resistance_normalized
/-- info: 'TopComb.SimplicialResistance.resistance_normalized' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.resistance_normalized

#check TopComb.SimplicialResistance.foster_matrix
/-- info: 'TopComb.SimplicialResistance.foster_matrix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SimplicialResistance.foster_matrix
