# Modular elimination in matroids and oriented matroids

Emanuele Delucchi, *Modular elimination in matroids and oriented matroids*, European Journal of
Combinatorics 32 (2011), 339–343.

Source: arXiv:1002.2357 — https://arxiv.org/abs/1002.2357

Formalized in this collection; the authors of the paper were not involved.

In the circuit axioms of a matroid it suffices to require the elimination property for modular
pairs, the pairs of circuits whose union contains no smaller union of two circuits. The same holds
for the signed circuits of oriented matroids, and there are similar simpler axioms for flats and for
geometric lattices. Theorems 1 and 2, Corollaries 1 to 4 and Lemma 1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.MatroidGeometry.hasElimination_of_isModularPairIn` | proved | In a family of incomparable finite sets, elimination for modular pairs implies elimination for all pairs of different members. |
| Corollary 1 | `TopComb.MatroidGeometry.exists_matroid_isCircuit_iff` | proved | Incomparable nonempty subsets of a finite set are the circuits of a matroid if and only if elimination holds for modular pairs. |
| Corollary 2 | `TopComb.isSignedCircuitSet_iff_modular` | proved | A symmetric simple set of nonzero sign vectors with incomparable supports is the set of signed circuits of an oriented matroid if and only if oriented elimination holds for modular pairs. |
| Corollary 2 for oriented matroids | `TopComb.exists_circuits_eq_iff_modular` | proved | The same for the circuits of an oriented matroid as an object of the library. |
| Definition 2 | `TopComb.isModularSignedCircuitSet_iff` | proved | The definition of oriented matroids with elimination for modular pairs agrees with the usual one. |
| Corollary 3 | `TopComb.MatroidGeometry.exists_finitary_isCircuit_iff` | proved | Incomparable nonempty finite subsets of any set are the circuits of a finitary matroid if and only if elimination holds for modular pairs. |
| Lemma 1 | `TopComb.MatroidGeometry.exists_matroid_isFlat_iff_hasFlatSeparation` | proved | A family of subsets of a finite set E that contains E and is closed under intersections is the set of flats of a matroid if and only if for every member X the sets Y \ X, for the covers Y of X, form a partition of E \ X. |
| Theorem 2 | `TopComb.MatroidGeometry.exists_matroid_isFlat_iff_coheight_two` | proved | For an intersection-generated family it suffices to consider the members X above which the longest chains have length two. |
| Theorem 2 with atoms | `TopComb.MatroidGeometry.exists_matroid_isFlat_iff_atoms` | proved | The form with the atoms of the family, where every element of E that is not in all members lies in an atom. |
| Corollary 4 | `TopComb.MatroidGeometry.isGeometricLattice_iff` | proved | A finite lattice is geometric if and only if its elements are joins of atoms and meets of coatoms and the separation property holds for the elements above which the longest chains have length two. |
| Corollary 4 for atomic and coatomic lattices | `TopComb.MatroidGeometry.isGeometricLattice_iff_of_isAtomistic` | proved | For a finite lattice in which all elements are joins of atoms and meets of coatoms, the separation property for these elements is equivalent to being geometric. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MatroidGeometry.hasElimination_of_isModularPairIn` | [Lean file](../../lib/TopComb/MatroidGeometry/ModularElimination.lean) | [Audit](../../lib/Audit/ModularElimination.lean) |
| `TopComb.MatroidGeometry.exists_matroid_isCircuit_iff` | [Lean file](../../lib/TopComb/MatroidGeometry/ModularElimination.lean) | [Audit](../../lib/Audit/ModularElimination.lean) |
| `TopComb.isSignedCircuitSet_iff_modular` | [Lean file](../../lib/TopComb/OrientedMatroid/ModularCircuitElimination.lean) | [Audit](../../lib/Audit/ModularElimination.lean) |
| `TopComb.exists_circuits_eq_iff_modular` | [Lean file](../../lib/TopComb/OrientedMatroid/ModularCircuitElimination.lean) | [Audit](../../lib/Audit/ModularElimination.lean) |
| `TopComb.isModularSignedCircuitSet_iff` | [Lean file](../../lib/TopComb/OrientedMatroid/ModularCircuitElimination.lean) | [Audit](../../lib/Audit/ModularElimination.lean) |
| `TopComb.MatroidGeometry.exists_finitary_isCircuit_iff` | [Lean file](../../lib/TopComb/MatroidGeometry/ModularElimination.lean) | [Audit](../../lib/Audit/ModularElimination.lean) |
| `TopComb.MatroidGeometry.exists_matroid_isFlat_iff_hasFlatSeparation` | [Lean file](../../lib/TopComb/MatroidGeometry/FlatAxioms.lean) | [Audit](../../lib/Audit/ModularElimination.lean) |
| `TopComb.MatroidGeometry.exists_matroid_isFlat_iff_coheight_two` | [Lean file](../../lib/TopComb/MatroidGeometry/FlatAxioms.lean) | [Audit](../../lib/Audit/ModularElimination.lean) |
| `TopComb.MatroidGeometry.exists_matroid_isFlat_iff_atoms` | [Lean file](../../lib/TopComb/MatroidGeometry/FlatAxioms.lean) | [Audit](../../lib/Audit/ModularElimination.lean) |
| `TopComb.MatroidGeometry.isGeometricLattice_iff` | [Lean file](../../lib/TopComb/MatroidGeometry/GeometricLatticeAxioms.lean) | [Audit](../../lib/Audit/ModularElimination.lean) |
| `TopComb.MatroidGeometry.isGeometricLattice_iff_of_isAtomistic` | [Lean file](../../lib/TopComb/MatroidGeometry/GeometricLatticeAxioms.lean) | [Audit](../../lib/Audit/ModularElimination.lean) |

## Differences from the paper

In the oriented elimination property the condition on f is X(f) ≠ -Y(f), as in the usual axioms; the
text has X(f) ≠ Y(f).

In Lemma 1 and Theorem 2 the separation property is stated for the elements of the ground set.
Definition 4 states it for the atoms of the poset; a second form of Theorem 2 with the atoms has a
condition on the atoms.

In Corollary 4 the elements of the lattice are joins of atoms and meets of coatoms.

The members of a family of circuits are nonempty, as in Definition 1, and elimination is required
for different members.

An intersection-generated family is closed under intersections.

The equivalence of Definition 2 with the usual axioms for oriented matroids, and Crapo’s axioms in
Lemma 1, are proved; the paper cites them.


## Not formalized

- The question on infinite geometric lattices at the end of the paper.

## Sources consulted

- arXiv:1002.2357v2 (full text)
