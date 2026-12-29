# Counterexamples to the Colorful Tverberg Conjecture for Hyperplanes

João Pedro Carvalho, Pablo Soberón, *Counterexamples to the Colorful Tverberg Conjecture for
Hyperplanes*, arXiv (2021).

Source: arXiv:2108.07680 — https://arxiv.org/abs/2108.07680

Formalized in this collection; the authors of the paper were not involved.

For all r, d ≥ 2 there are d + 1 classes of r hyperplanes in ℝ^d, all in general position, such that
for every partition into r sets with one hyperplane of every class two of the sets span disjoint
simplices. This disproves a conjecture of Karasev. Theorems 1.4, 2.1 and 2.2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.4 | `TopComb.ColorfulHyperplanes.exists_hyperplanes_disjoint_simplices` | proved | For r, d ≥ 2 there are d + 1 classes of r hyperplanes in general position in ℝ^d such that for every colorful partition two of the simplices are disjoint. |
| Theorem 2.1 | `TopComb.ColorfulHyperplanes.exists_disjoint_triangles` | proved | The configuration in the plane that consists of the lines x = 1, y = 1 and x = -y, each r - 1 times, and of the lines x = -1, y = -1 and x = y. |
| Theorem 2.2 | `TopComb.ColorfulHyperplanes.exists_disjoint_simplices_diagonal` | proved | The configuration in ℝ^d for ε(d - 2) < 1. |
| Section 2, weak general position | `TopComb.ColorfulHyperplanes.det_baseNormal_ne_zero` | proved | Any d hyperplanes of different classes of the configuration have linearly independent normal vectors. |
| Proof of Theorem 1.4, perturbation | `TopComb.ColorfulHyperplanes.eventually_inGeneralPosition` | proved | A finite family of hyperplanes moves into general position along a line in the space of configurations. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ColorfulHyperplanes.exists_hyperplanes_disjoint_simplices` | [Lean file](../../lib/TopComb/ColoredTverberg/HyperplaneCounterexamples.lean) | [Audit](../../lib/Audit/ColorfulHyperplanes.lean) |
| `TopComb.ColorfulHyperplanes.exists_disjoint_triangles` | [Lean file](../../lib/TopComb/ColoredTverberg/HyperplaneCounterexamples.lean) | [Audit](../../lib/Audit/ColorfulHyperplanes.lean) |
| `TopComb.ColorfulHyperplanes.exists_disjoint_simplices_diagonal` | [Lean file](../../lib/TopComb/ColoredTverberg/HyperplaneCounterexamples.lean) | [Audit](../../lib/Audit/ColorfulHyperplanes.lean) |
| `TopComb.ColorfulHyperplanes.det_baseNormal_ne_zero` | [Lean file](../../lib/TopComb/ColoredTverberg/HyperplaneCounterexamples.lean) | [Audit](../../lib/Audit/ColorfulHyperplanes.lean) |
| `TopComb.ColorfulHyperplanes.eventually_inGeneralPosition` | [Lean file](../../lib/TopComb/ColoredTverberg/HyperplaneCounterexamples.lean) | [Audit](../../lib/Audit/ColorfulHyperplanes.lean) |

## Differences from the paper

In Theorem 2.1 the second class consists of r - 1 copies of y = 1 and one copy of y = -1, as in the
proof and in Theorem 2.2; the printed statement has the two signs exchanged. The two versions agree
for r = 2.

Theorem 2.2 has the condition ε(d - 2) < 1; the statement in the paper is for ε > 0 and its proof is
for ε < 1/(2√2(d - 2)).

The classes are families of r hyperplanes, and a partition is given by a permutation for every
class.

The perturbation uses normal vectors on the moment curve.


## Not formalized

- The theorem of Karasev for one class of hyperplanes, which is quoted.

## Sources consulted

- arXiv:2108.07680 (full text)
