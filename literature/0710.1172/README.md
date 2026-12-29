# Combinatorial Alexander duality — a short and elementary proof

Anders Björner, Martin Tancer, *Combinatorial Alexander duality — a short and elementary proof*,
Discrete Comput. Geom. 42 (2009), no. 4, 586–593.

Source: arXiv:0710.1172 — https://arxiv.org/abs/0710.1172

Formalized in this collection; the authors of the paper were not involved.

The reduced homology of a simplicial complex with n vertices in degree i is isomorphic to the
reduced cohomology of its Alexander dual in degree n - i - 3, over every commutative ring. Theorem
1.1, in all integer degrees.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.IntGraded.nonempty_alexanderDuality` | proved | For a simplicial complex on a nonempty ground set with n elements, a commutative ring and an integer i, the reduced homology in degree i is isomorphic to the reduced cohomology of the Alexander dual in degree n - i - 3. |
| Theorem 1.1, the isomorphism | `TopComb.IntGraded.alexanderDualityEquiv` | proved | The isomorphism as a linear equivalence for integers i and d with i + d + 3 = n. |
| Section 1, the double dual | `TopComb.IntGraded.dualFaces_dualFaces` | proved | The Alexander dual of the Alexander dual is the complex. |
| The empty ground set | `TopComb.IntGraded.not_nonempty_equiv_of_isEmpty` | proved | For the empty ground set and the complex whose only face is the empty set the two modules are not isomorphic. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.IntGraded.nonempty_alexanderDuality` | [Lean file](../../lib/TopComb/Simplicial/Homology/CombinatorialAlexanderDuality.lean) | [Audit](../../lib/Audit/CombinatorialAlexanderDuality.lean) |
| `TopComb.IntGraded.alexanderDualityEquiv` | [Lean file](../../lib/TopComb/Simplicial/Homology/CombinatorialAlexanderDuality.lean) | [Audit](../../lib/Audit/CombinatorialAlexanderDuality.lean) |
| `TopComb.IntGraded.dualFaces_dualFaces` | [Lean file](../../lib/TopComb/Simplicial/Homology/CombinatorialAlexanderDuality.lean) | [Audit](../../lib/Audit/CombinatorialAlexanderDuality.lean) |
| `TopComb.IntGraded.not_nonempty_equiv_of_isEmpty` | [Lean file](../../lib/TopComb/Simplicial/Homology/CombinatorialAlexanderDuality.lean) | [Audit](../../lib/Audit/CombinatorialAlexanderDuality.lean) |

## Differences from the paper

The ground set is assumed to be nonempty; for the empty ground set the statement does not hold for
the complex {∅}.

The complex without faces and the full simplex are included.

The isomorphism is constructed directly, without the long exact sequence of a pair.


## Not formalized

- The duality theorem of J. W. Alexander for subsets of spheres, which is quoted.
- The remarks on more general versions.

## Sources consulted

- arXiv:0710.1172v3 (full text)
