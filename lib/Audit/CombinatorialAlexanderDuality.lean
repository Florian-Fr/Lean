import TopComb.Simplicial.Homology.CombinatorialAlexanderDuality

/-! # Axiom audit of the library: combinatorial Alexander duality in all degrees

Source: A. Björner, M. Tancer, *Combinatorial Alexander duality — a short and elementary proof*,
arXiv:0710.1172. Each result is checked to depend on no axioms beyond `propext`, `Classical.choice`
and `Quot.sound` (in particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/CombinatorialAlexanderDuality.lean`. The file imports only the modules of the results it
checks, not the root `TopComb`. -/

-- Theorem 1.1.
#check TopComb.IntGraded.nonempty_alexanderDuality

/-- info: 'TopComb.IntGraded.nonempty_alexanderDuality' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntGraded.nonempty_alexanderDuality

-- Theorem 1.1, the isomorphism.
#check TopComb.IntGraded.alexanderDualityEquiv

/-- info: 'TopComb.IntGraded.alexanderDualityEquiv' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntGraded.alexanderDualityEquiv

-- The dual of the dual.
#check TopComb.IntGraded.dualFaces_dualFaces

/-- info: 'TopComb.IntGraded.dualFaces_dualFaces' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntGraded.dualFaces_dualFaces

-- The full simplex has no reduced homology.
#check TopComb.IntGraded.exists_bd_eq

/-- info: 'TopComb.IntGraded.exists_bd_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntGraded.exists_bd_eq

-- Lemma 2.1, the signs.
#check TopComb.SetChain.dualSign_erase

/-- info: 'TopComb.SetChain.dualSign_erase' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.SetChain.dualSign_erase

-- The coboundary is dual to the boundary.
#check TopComb.IntGraded.pair_cobd

/-- info: 'TopComb.IntGraded.pair_cobd' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntGraded.pair_cobd

-- Comparison with the homology in nonnegative degrees.
#check TopComb.IntGraded.homologyEquivRedHom

/-- info: 'TopComb.IntGraded.homologyEquivRedHom' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntGraded.homologyEquivRedHom

-- The empty ground set.
#check TopComb.IntGraded.not_nonempty_equiv_of_isEmpty

/-- info: 'TopComb.IntGraded.not_nonempty_equiv_of_isEmpty' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.IntGraded.not_nonempty_equiv_of_isEmpty
