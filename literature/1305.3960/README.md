# A combinatorial version of the colorful Carathéodory theorem

Andreas F. Holmsen, *A combinatorial version of the colorful Carathéodory theorem*, arXiv (2013).

Source: arXiv:1305.3960 — https://arxiv.org/abs/1305.3960

Formalized in this collection; the authors of the paper were not involved.

If an oriented matroid has smaller rank than a matroid on the same ground set, and every set whose
complement has small rank in the matroid contains a positive circuit, then some positive circuit is
independent in the matroid. The main theorem (Theorem 1.3) and the strong colorful Carathéodory
theorem (Theorem 1.2).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.3 | `TopComb.OrientedMatroid.exists_isPosCircuit_indep` | proved | Let the rank r of an oriented matroid be less than the rank of a matroid N on the same ground set. If every set whose complement has rank less than r in N contains a positive circuit, then a positive circuit is independent in N. |
| Theorem 1.2 | `TopComb.exists_mem_convexHull_range_of_forall_lt` | proved | If a point is in the convex hull of the union of any two of d + 1 nonempty sets in ℝ^d, it is in the convex hull of a choice of one point from each set. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.OrientedMatroid.exists_isPosCircuit_indep` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/PositiveCircuitIndep.lean) | [Audit](../../lib/Audit/PositiveCircuitIndep.lean) |
| `TopComb.exists_mem_convexHull_range_of_forall_lt` | [Lean file](../../lib/TopComb/ColorfulCaratheodory/PositiveCircuitIndep.lean) | [Audit](../../lib/Audit/PositiveCircuitIndep.lean) |

## Differences from the paper

The positive circuits are the supports of the signed circuits without negative elements.

The matroids can have loops.


## Not formalized

- The remarks on further versions of the theorem.

## Sources consulted

- arXiv:1305.3960v3 (full text)
