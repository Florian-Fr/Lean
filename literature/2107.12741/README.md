# Partitioning all k-subsets into r-wise intersecting families

Noga Alon, *Partitioning all k-subsets into r-wise intersecting families*, arXiv (2021).

Source: arXiv:2107.12741 — https://arxiv.org/abs/2107.12741

Formalized in this collection; the authors of the paper were not involved.

A family of sets is r-wise intersecting if any at most r of its members have a common point. For k ≤
(r-1)n/r the least number of r-wise intersecting families into which the k-subsets of [n] can be
partitioned is ⌈n - r(k-1)/(r-1)⌉. The case r = 2 is the theorem of Lovász on the conjecture of
Kneser. Theorem 1.1 for all r ≥ 2, and the proof of Section 2 of the lower bound for prime numbers r
and for powers of 2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.isLeast_rWiseIntersectingPartition` | proved | For r ≥ 2, k ≥ 1 and rk ≤ (r-1)n, the least number of nonempty r-wise intersecting families that partition the k-subsets of [n] is ⌈n - r(k-1)/(r-1)⌉. |
| Section 2, lower bound for a prime r | `TopComb.le_of_rWiseIntersecting_of_prime` | proved | For a prime number r, k ≥ 1 and rk ≤ (r-1)n, a partition of the k-subsets of [n] into m families that are r-wise intersecting has m ≥ ⌈n - r(k-1)/(r-1)⌉. The proof is that of the paper. |
| Section 2, lower bound for a power of 2 | `TopComb.le_of_rWiseIntersecting_of_two_pow` | proved | The same bound for r = 2^a with a ≥ 1, with the proof of the paper. |
| Section 2, blocks along a cycle | `TopComb.IsStable.isTransversal_blockOf` | proved | If a cycle is divided into consecutive blocks of r - 1 points, then an r-stable set contains at most one point of each block. |
| Section 1, relation to Kneser hypergraphs | `TopComb.hypergraphVertexColorable_iff_exists_rWiseIntersecting` | proved | A coloring of the k-subsets of [n] has r-wise intersecting color classes for some choice of m colors if and only if the Kneser hypergraph with multiplicity r - 1 at each point is m-colorable. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.isLeast_rWiseIntersectingPartition` | [Lean file](../../lib/TopComb/Kneser/IntersectingPartition.lean) | [Audit](../../lib/Audit/IntersectingPartition.lean) |
| `TopComb.le_of_rWiseIntersecting_of_prime` | [Lean file](../../lib/TopComb/Kneser/IntersectingStable.lean) | [Audit](../../lib/Audit/IntersectingPartition.lean) |
| `TopComb.le_of_rWiseIntersecting_of_two_pow` | [Lean file](../../lib/TopComb/Kneser/IntersectingStable.lean) | [Audit](../../lib/Audit/IntersectingPartition.lean) |
| `TopComb.IsStable.isTransversal_blockOf` | [Lean file](../../lib/TopComb/Kneser/IntersectingStable.lean) | [Audit](../../lib/Audit/IntersectingPartition.lean) |
| `TopComb.hypergraphVertexColorable_iff_exists_rWiseIntersecting` | [Lean file](../../lib/TopComb/Kneser/IntersectingPartition.lean) | [Audit](../../lib/Audit/IntersectingPartition.lean) |

## Differences from the paper

For prime numbers r and for powers of 2 the lower bound is proved as in Section 2: each point is
replaced by r - 1 points, and the lifted sets are colored. The two results on stable Kneser
hypergraphs that the paper cites (Theorems 2.1 and 2.2) are theorems of the library.

For general r the lower bound is deduced from the theorem of Azarpendar and Jafari on Kneser
hypergraphs with constant multiplicity (Corollary 1.2 of arXiv:2002.01748), which the library
contains with a proof. The introduction of the paper points out this deduction.

The condition k ≥ 1 is stated. The only 0-subset is the empty set, and the family that consists of
the empty set is not r-wise intersecting.

All parts of a partition are nonempty in the formal statement.


## Not formalized

- The remarks on the history of the results on stable Kneser hypergraphs.

## Sources consulted

- arXiv:2107.12741v2 (full text)
