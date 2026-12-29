# A note on the tolerated Tverberg theorem

Natalia García-Colín, Miguel Raggi, Edgardo Roldán-Pensado, *A note on the tolerated Tverberg
theorem*, arXiv (2016).

Source: arXiv:1606.01559 — https://arxiv.org/abs/1606.01559

Formalized in this collection; the authors of the paper were not involved.

Let N(d, t, r) be the least number such that every set of at least N(d, t, r) points in ℝ^d can be
partitioned into r parts whose convex hulls have a common point after the removal of any t points.
For fixed d and r, N(d, t, r) = rt + o(t). Theorem 1.1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.toleratedTverbergNumber_sub_isLittleO` | proved | For fixed d, r ≥ 1 the difference N(d, t, r) - rt is o(t) for t → ∞. |
| Theorem 1.1, upper bound | `TopComb.eventually_toleratedTverbergNumber_le` | proved | For every ε > 0 and all large t, N(d, t, r) ≤ (r + ε)t. |
| Theorem 1.1, lower bound | `TopComb.mul_add_one_le_toleratedTverbergNumber` | proved | N(d, t, r) ≥ r(t + 1) for d ≥ 1. |
| Section 1, the definition of N(d, t, r) | `TopComb.toleratedTverbergNumber_le_iff` | proved | N(d, t, r) ≤ n if and only if every set of at least n points has such a partition. |
| An upper bound for every t | `TopComb.exists_toleratedTverbergNumber_le` | proved | For m ≥ c = (d + 1)(d + 2) there is M such that N(d, t, r) ≤ M + qmr for all t < q(m + 1 - c). |
| Partitions of large sets | `TopComb.exists_forall_hasTolerantPartition` | proved | The upper bound for finite sets in a real vector space of finite dimension. |
| Homogeneous sequences | `TopComb.exists_radonHomogeneous` | proved | Among sufficiently many points there is a long sequence for which any d + 2 members have a Radon partition with the same indices. |
| Tolerance of the alternating partition | `TopComb.IsRadonHomogeneous.exists_mem_convexHull` | proved | The alternating partition of such a sequence of mr points into r parts has tolerance at least m - (d + 1)(d + 2). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.toleratedTverbergNumber_sub_isLittleO` | [Lean file](../../lib/TopComb/Convex/ToleratedTverbergAsymptotics.lean) | [Audit](../../lib/Audit/ToleratedTverbergAsymptotics.lean) |
| `TopComb.eventually_toleratedTverbergNumber_le` | [Lean file](../../lib/TopComb/Convex/ToleratedTverbergAsymptotics.lean) | [Audit](../../lib/Audit/ToleratedTverbergAsymptotics.lean) |
| `TopComb.mul_add_one_le_toleratedTverbergNumber` | [Lean file](../../lib/TopComb/Convex/ToleratedTverbergAsymptotics.lean) | [Audit](../../lib/Audit/ToleratedTverbergAsymptotics.lean) |
| `TopComb.toleratedTverbergNumber_le_iff` | [Lean file](../../lib/TopComb/Convex/ToleratedTverbergAsymptotics.lean) | [Audit](../../lib/Audit/ToleratedTverbergAsymptotics.lean) |
| `TopComb.exists_toleratedTverbergNumber_le` | [Lean file](../../lib/TopComb/Convex/ToleratedTverbergAsymptotics.lean) | [Audit](../../lib/Audit/ToleratedTverbergAsymptotics.lean) |
| `TopComb.exists_forall_hasTolerantPartition` | [Lean file](../../lib/TopComb/Convex/ToleratedTverbergAsymptotics.lean) | [Audit](../../lib/Audit/ToleratedTverbergAsymptotics.lean) |
| `TopComb.exists_radonHomogeneous` | [Lean file](../../lib/TopComb/Convex/ToleratedTverbergAsymptotics.lean) | [Audit](../../lib/Audit/ToleratedTverbergAsymptotics.lean) |
| `TopComb.IsRadonHomogeneous.exists_mem_convexHull` | [Lean file](../../lib/TopComb/Convex/ToleratedTverbergAsymptotics.lean) | [Audit](../../lib/Audit/ToleratedTverbergAsymptotics.lean) |

## Differences from the paper

The proof uses sequences for which any d + 2 members have a Radon partition with the same indices,
in place of order-type homogeneous sets. General position and the Erdős–Szekeres theorem for order
types are not needed.

The dimension d is assumed to be at least 1, as the paper implicitly does.


## Not formalized

- The bounds for order-type homogeneous sets (Lemma 3.2 and Theorem 3.4) and the bound of
  Proposition 3.5, which are not needed for Theorem 1.1.
- The open problem and the example on alternating partitions.
- The remark on the rate of growth of the term o(t).

## Sources consulted

- arXiv:1606.01559v1 (full text)
