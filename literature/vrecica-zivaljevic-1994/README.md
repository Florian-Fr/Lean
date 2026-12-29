# New cases of the colored Tverberg theorem

Siniša T. Vrećica, Rade T. Živaljević, *New cases of the colored Tverberg theorem*, Jerusalem
Combinatorics ’93 (H. Barcelo and G. Kalai, eds.), Contemporary Mathematics 178, American
Mathematical Society, 325–334 (1994).

Formalized in this collection; the authors of the paper were not involved.

Colored Tverberg theorems for k + 1 ≤ d color classes in ℝᵈ: for primes r with r(d − k) ≤ d, classes
of 2r − 1 points contain r disjoint rainbow sets whose convex hulls have a common point, and 2r − 1
is the least such number. For general r the least number is at most 4r − 3 if (2r − 1)(d − k) ≤ d.
All numbered theorems: the colored theorem and the values and bounds of T(r, d, k), with prime
powers in place of primes, the version for continuous maps, and the two topological theorems used in
the proof.

Formalization: TopComb library and paper package 1401.0690 (TverbergConstraints).

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TverbergConstraints.typeBNumber_three_three_two` | proved | T(3, 3, 2) = 5, with T(r, d, k) defined as in the paper. |
| Theorem 4 | `TverbergConstraints.typeBAt_of_isPrimePow` | proved | For k < d and r(d − k) ≤ d, any k + 1 disjoint sets of at least 2r − 1 points in ℝᵈ have r disjoint multicolored sets whose convex hulls have a common point. The paper has primes r, Lean has prime powers. |
| Theorem 5, first part | `TverbergConstraints.typeBNumber_eq` | proved | T(r, d, k) = 2r − 1 for k < d and r(d − k) ≤ d. The paper has primes r, Lean has prime powers. |
| Theorem 5, second part | `TverbergConstraints.typeBNumber_mem_Icc` | proved | 2r − 1 ≤ T(r, d, k) ≤ 4r − 3 for r ≥ 1, k < d and (2r − 1)(d − k) ≤ d. |
| Section 1, bound for general r | `TverbergConstraints.typeBNumber_le_of_prime` | proved | T(r, d, k) ≤ 4r − 3 for r ≥ 1 and k < d if there is a prime p ≥ r with p(d − k) ≤ d. |
| Example 1 | `TverbergConstraints.lt_of_typeBAt` | proved | For r ≥ 1 and k < d, sets of 2r − 2 points are not sufficient. |
| Theorem 4 and Theorem 1, colored sets | `TverbergConstraints.typeB_complete` | proved | In Lean the number of colors is k, in the paper k + 1. For r a prime power, k color classes of at least 2r − 1 points in ℝᵈ and (r − 1)(d − k + 1) < k there are r disjoint sets of k points, one of each color, whose convex hulls have a common point. Theorem 1 is the case r = 3, d = 3 with three colors. |
| Theorem 4, nonempty rainbow sets | `TverbergConstraints.typeB_rainbow` | proved | The form with nonempty rainbow sets; points may coincide. |
| Section 5.1, continuous maps on the join of the color classes | `TverbergConstraints.typeB_rainbow_subcomplex` | proved | Under the same condition every continuous map from the complex of rainbow faces to ℝᵈ has r pairwise disjoint faces whose images meet. |
| Section 5.1, continuous maps, full rainbow faces | `TverbergConstraints.typeB_subcomplex_transversals` | proved | The faces can be chosen with one vertex of each color. |
| Example 1, lower bound in Theorems 1 and 5 | `TopComb.ColoredTverberg.exists_typeB_coloring_of_card` | proved | For r ≥ 1 and k ≤ d there are k color classes of 2r − 2 points each in ℝᵈ, all points different, for which no r disjoint rainbow sets have convex hulls with a common point. |
| Theorem 2 | `TopComb.GIndex.isEmpty_equivariantMap_of_coveringDimLE` | proved | For a nontrivial finite group G there is no G-map from an n-connected G-space to a free paracompact G-space of covering dimension at most n. Theorem 2 is the case of the cyclic group of prime order and the sphere of dimension n = k − 1. |
| Theorem 3 | `TopComb.Chessboard.isConnBelow_poly_rookPre` | proved | The chessboard complex of an m × n board is (ν − 2)-connected for ν = min{m, n, ⌊(m + n + 1)/3⌋} ≥ 1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TverbergConstraints.typeBNumber_three_three_two` | [Lean file](../../papers/1401.0690/TverbergConstraints/TypeBNumber.lean) | [Audit](../../papers/1401.0690/AuditTypeBNumber.lean) |
| `TverbergConstraints.typeBAt_of_isPrimePow` | [Lean file](../../papers/1401.0690/TverbergConstraints/TypeBNumber.lean) | [Audit](../../papers/1401.0690/AuditTypeBNumber.lean) |
| `TverbergConstraints.typeBNumber_eq` | [Lean file](../../papers/1401.0690/TverbergConstraints/TypeBNumber.lean) | [Audit](../../papers/1401.0690/AuditTypeBNumber.lean) |
| `TverbergConstraints.typeBNumber_mem_Icc` | [Lean file](../../papers/1401.0690/TverbergConstraints/TypeBNumber.lean) | [Audit](../../papers/1401.0690/AuditTypeBNumber.lean) |
| `TverbergConstraints.typeBNumber_le_of_prime` | [Lean file](../../papers/1401.0690/TverbergConstraints/TypeBNumber.lean) | [Audit](../../papers/1401.0690/AuditTypeBNumber.lean) |
| `TverbergConstraints.lt_of_typeBAt` | [Lean file](../../papers/1401.0690/TverbergConstraints/TypeBNumber.lean) | [Audit](../../papers/1401.0690/AuditTypeBNumber.lean) |
| `TverbergConstraints.typeB_complete` | [Lean file](../../papers/1401.0690/TverbergConstraints/TypeBRainbow.lean) | [Audit](../../papers/1401.0690/Audit.lean) |
| `TverbergConstraints.typeB_rainbow` | [Lean file](../../papers/1401.0690/TverbergConstraints/TypeBRainbow.lean) | [Audit](../../papers/1401.0690/Audit.lean) |
| `TverbergConstraints.typeB_rainbow_subcomplex` | [Lean file](../../papers/1401.0690/TverbergConstraints/TypeBSubcomplex.lean) | [Audit](../../papers/1401.0690/Audit.lean) |
| `TverbergConstraints.typeB_subcomplex_transversals` | [Lean file](../../papers/1401.0690/TverbergConstraints/TypeBSubcomplex.lean) | [Audit](../../papers/1401.0690/Audit.lean) |
| `TopComb.ColoredTverberg.exists_typeB_coloring_of_card` | [Lean file](../../lib/TopComb/ColoredTverberg/TypeBTight.lean) | [Audit](../../lib/Audit/TypeBTight.lean) |
| `TopComb.GIndex.isEmpty_equivariantMap_of_coveringDimLE` | [Lean file](../../lib/TopComb/Dimension/Dold.lean) | [Audit](../../lib/Audit/Dimension.lean) |
| `TopComb.Chessboard.isConnBelow_poly_rookPre` | [Lean file](../../lib/TopComb/Combinatorics/Chessboard/Connectivity.lean) | [Audit](../../lib/Audit/Connectivity.lean) |

## Differences from the paper

In TypeBNumber.lean the letter k has the same meaning as in the paper, with k + 1 colors. In the
other files k is the number of colors; for at most d colors their condition (r − 1)(d − k + 1) < k
is equivalent to the condition r(d − k) ≤ d of the paper.

The paper proves Theorem 4 and the first part of Theorem 5 for primes r; Lean allows prime powers.

Theorem 2 is formalized for all finite groups and for connectivity alone, without a cell structure
on the source.

The Lean proof of Theorem 4 uses the constraint method of arXiv:1401.0690 and a colored Tverberg
theorem for prime powers. The paper applies Theorem 2 to joins of chessboard complexes.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- Contemporary Mathematics 178 (1994), 325–334 (journal text, complete)
