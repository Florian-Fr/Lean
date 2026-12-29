import TopComb.MatroidGeometry.GeometricLatticeAxioms
import TopComb.OrientedMatroid.ModularCircuitElimination

/-! # Axiom audit of the library: modular elimination in matroids and oriented matroids

Source: E. Delucchi, *Modular elimination in matroids and oriented matroids*, arXiv:1002.2357. Each
result is checked to depend on no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in
particular on no `sorryAx`). Run with `lake env lean -DwarningAsError=true
Audit/ModularElimination.lean`. The file imports only the modules of the results it checks, not the
root `TopComb`. -/

-- Theorem 1: elimination between modular pairs implies elimination.
#check TopComb.MatroidGeometry.hasElimination_of_isModularPairIn

/-- info: 'TopComb.MatroidGeometry.hasElimination_of_isModularPairIn' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidGeometry.hasElimination_of_isModularPairIn

-- Corollary 1: the circuit axioms of a matroid on a finite set.
#check TopComb.MatroidGeometry.exists_matroid_isCircuit_iff

/-- info: 'TopComb.MatroidGeometry.exists_matroid_isCircuit_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidGeometry.exists_matroid_isCircuit_iff

-- Corollary 2: signed circuits by elimination between modular pairs.
#check TopComb.isSignedCircuitSet_iff_modular

/-- info: 'TopComb.isSignedCircuitSet_iff_modular' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isSignedCircuitSet_iff_modular

-- Corollary 2 for the circuits of an `OrientedMatroid`.
#check TopComb.exists_circuits_eq_iff_modular

/-- info: 'TopComb.exists_circuits_eq_iff_modular' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.exists_circuits_eq_iff_modular

-- Definition 2 is equivalent to the axioms with elimination between all pairs.
#check TopComb.isModularSignedCircuitSet_iff

/-- info: 'TopComb.isModularSignedCircuitSet_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.isModularSignedCircuitSet_iff

-- Corollary 3: the circuit axioms of a finitary matroid.
#check TopComb.MatroidGeometry.exists_finitary_isCircuit_iff

/-- info: 'TopComb.MatroidGeometry.exists_finitary_isCircuit_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidGeometry.exists_finitary_isCircuit_iff

-- Lemma 1: Crapo's axioms for flats.
#check TopComb.MatroidGeometry.exists_matroid_isFlat_iff_hasFlatSeparation

/-- info: 'TopComb.MatroidGeometry.exists_matroid_isFlat_iff_hasFlatSeparation' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidGeometry.exists_matroid_isFlat_iff_hasFlatSeparation

-- Theorem 2: the axioms for flats in coheight two.
#check TopComb.MatroidGeometry.exists_matroid_isFlat_iff_coheight_two

/-- info: 'TopComb.MatroidGeometry.exists_matroid_isFlat_iff_coheight_two' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidGeometry.exists_matroid_isFlat_iff_coheight_two

-- Theorem 2 in terms of the atoms.
#check TopComb.MatroidGeometry.exists_matroid_isFlat_iff_atoms

/-- info: 'TopComb.MatroidGeometry.exists_matroid_isFlat_iff_atoms' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidGeometry.exists_matroid_isFlat_iff_atoms

-- Corollary 4: geometric lattices by the separation property.
#check TopComb.MatroidGeometry.isGeometricLattice_iff

/-- info: 'TopComb.MatroidGeometry.isGeometricLattice_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidGeometry.isGeometricLattice_iff

-- Corollary 4 for atomistic and coatomistic lattices.
#check TopComb.MatroidGeometry.isGeometricLattice_iff_of_isAtomistic

/-- info: 'TopComb.MatroidGeometry.isGeometricLattice_iff_of_isAtomistic' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MatroidGeometry.isGeometricLattice_iff_of_isAtomistic
