# A Sparse colorful polytopal KKM Theorem

Daniel McGinnis, Shira Zerbib, *A Sparse colorful polytopal KKM Theorem*, Discrete Comput. Geom. 71
(2024), 945–959.

Source: arXiv:2112.14421 — https://arxiv.org/abs/2112.14421

Formalized in this collection; the authors of the paper were not involved.

Let families of closed sets on a polytope of dimension k - 1 be given for n ≥ k colors, such that
any n - k + 1 colors together form a Komiya cover. Then sets of k different colors have a common
point, and a given point of the polytope lies in the convex hull of their labels. Applications
concern d-intervals, the division of several cakes and the colorful Carathéodory theorem. Definition
1.4 and Theorems 1.5, 1.8, 1.10 and 1.11.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.5 | `TopComb.SparseKomiya.IsWeaklyKomiyaCover.exists_injective_mem_convexHull` | proved | The sparse colorful theorem of Komiya for closed sets on a polytope of dimension at most k - 1. The polytope itself is allowed as an index. |
| Theorem 1.5, open sets | `TopComb.SparseKomiya.IsWeaklyKomiyaCover.exists_injective_mem_convexHull_of_isOpen` | proved | The same for sets that are open in the polytope. |
| Theorem 1.5, proper faces | `TopComb.SparseKomiya.exists_injective_mem_convexHull_of_ne` | proved | The printed form, with sets for the proper faces only; all sets are closed or all are open. |
| Theorem 1.8 (1) | `TopComb.SparseKomiya.exists_matching_of_isDInterval` | proved | If at least k points are necessary to pierce the families of any n - k + 1 colors, then there are at least k/(d² - d + 1) pairwise disjoint d-intervals of different colors. |
| Theorem 1.8 (2) | `TopComb.SparseKomiya.exists_matching_of_isSeparatedDInterval` | proved | For separated d-intervals, d ≥ 2, with (m - 1)d + 1 in place of k there are at least m/(d - 1) pairwise disjoint ones of different colors. |
| Theorem 1.10 | `TopComb.SparseKomiya.IsHungry.exists_division` | proved | For (m, d)-hungry players, d ≥ 2, there are a division of d cakes into m intervals each and at least m/(d - 1) players who prefer pairwise disjoint tuples of pieces. |
| Theorem 1.11 | `TopComb.SparseKomiya.exists_injective_zero_mem_convexHull` | proved | The sparse colorful Carathéodory theorem of Holmsen and Soberón, for sets that need not be finite. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.SparseKomiya.IsWeaklyKomiyaCover.exists_injective_mem_convexHull` | [Lean file](../../lib/TopComb/SparseKomiya/Cover.lean) | [Audit](../../lib/Audit/SparseKomiya.lean) |
| `TopComb.SparseKomiya.IsWeaklyKomiyaCover.exists_injective_mem_convexHull_of_isOpen` | [Lean file](../../lib/TopComb/SparseKomiya/Cover.lean) | [Audit](../../lib/Audit/SparseKomiya.lean) |
| `TopComb.SparseKomiya.exists_injective_mem_convexHull_of_ne` | [Lean file](../../lib/TopComb/SparseKomiya/Cover.lean) | [Audit](../../lib/Audit/SparseKomiya.lean) |
| `TopComb.SparseKomiya.exists_matching_of_isDInterval` | [Lean file](../../lib/TopComb/SparseKomiya/DIntervals.lean) | [Audit](../../lib/Audit/SparseKomiya.lean) |
| `TopComb.SparseKomiya.exists_matching_of_isSeparatedDInterval` | [Lean file](../../lib/TopComb/SparseKomiya/DIntervals.lean) | [Audit](../../lib/Audit/SparseKomiya.lean) |
| `TopComb.SparseKomiya.IsHungry.exists_division` | [Lean file](../../lib/TopComb/SparseKomiya/MultipleCakes.lean) | [Audit](../../lib/Audit/SparseKomiya.lean) |
| `TopComb.SparseKomiya.exists_injective_zero_mem_convexHull` | [Lean file](../../lib/TopComb/SparseKomiya/Caratheodory.lean) | [Audit](../../lib/Audit/SparseKomiya.lean) |

## Differences from the paper

Theorem 1.5 is derived from the theorem of Komiya for matroids, applied to a uniform matroid. The
refinement of triangulations in Section 3 is not used.

A covering theorem for products of simplices gives both Theorem 1.8 and Theorem 1.10.

The sets of a colorful matching are chosen from families with different indices, one set from each.

Theorems 1.8 (2) and 1.10 are stated for d ≥ 2, since the bound has the denominator d - 1.


## Not formalized

- Theorem 3.1 on the refinement of triangulations.

## Sources consulted

- arXiv:2112.14421v1 (full text)
