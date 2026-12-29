# Matroids, intersecting bases, and Borsuk property

Gyivan López-Campos, Frédéric Meunier, Jorge L. Ramírez Alfonsín, *Matroids, intersecting bases, and
Borsuk property*, preprint (2025).

Source: arXiv:2506.17082 — https://arxiv.org/abs/2506.17082

Formalized in this collection; the authors of the paper were not involved.

The Borsuk number of a matroid is the least number of parts in a partition of its bases such that
every part has a smaller diameter than the set of all bases. The distance of two bases is the size
of their symmetric difference. A matroid with n elements and c components has the Borsuk property if
this number is at most n − c + 1. This holds if the matroid or its dual has two disjoint bases, and
for all matroids of rank at most two with at least two bases. If every two bases intersect, the
Borsuk number is bounded in terms of the rank, provided that no element lies in all bases. Theorems
1.1 and 1.2, Theorem 1.3 under the condition that no element lies in all bases, an example for the
role of this condition, an infinite family as in the abstract, and Propositions 2.2 and 2.3 on the
matroid polytope.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.MatroidBorsuk.disjoint_bases` | proved | If a matroid or its dual has two disjoint bases, then it has the Borsuk property. |
| Theorem 1.2 | `TopComb.MatroidBorsuk.small_rank` | proved | Every matroid of rank at most two with at least two bases has the Borsuk property. |
| Theorem 1.3, with an added condition | `TopComb.MatroidBorsuk.intersecting_bound` | proved | If every two bases of a matroid of rank r intersect and no element lies in all bases, then its Borsuk number is at most 2^(r−2) (r+2)². The condition on the elements is added. It holds for every connected matroid with at least two bases. |
| Theorem 1.3, a smaller number of parts | `TopComb.MatroidBorsuk.split_intersecting` | proved | Under the same conditions 2^r · r parts suffice. |
| Theorem 1.3, example for the added condition | `TopComb.MatroidBorsuk.counterexample` | proved | There is a matroid of rank 2 with seventeen bases such that every two bases intersect and the Borsuk number is 17. Here 2^(r−2) (r+2)² is 16. One element lies in all bases. |
| Theorem 1.3, examples of every rank | `TopComb.MatroidBorsuk.star_family` | proved | For all r ≥ 2 and N ≥ 2 there is a matroid of rank r with Borsuk number N in which every two bases intersect. It is the direct sum of the free matroid on r − 1 elements and the uniform matroid of rank one on N elements. |
| Abstract, infinite families | `TopComb.MatroidBorsuk.strong_family` | proved | For every N ≥ 3 there is a matroid with the Borsuk property and Borsuk number N such that every two bases intersect and every two bases of the dual intersect. |
| Section 1, a single basis | `TopComb.MatroidBorsuk.number_single` | proved | The Borsuk number of a matroid with only one basis is infinite. |
| Section 2.1, distances | `TopComb.MatroidBorsuk.point_dist_sq` | proved | The squared Euclidean distance of the indicator vectors of two bases is the size of the symmetric difference. |
| Section 2.1, dimension | `TopComb.MatroidBorsuk.budget_eq` | proved | The number n − c + 1 is the dimension of the matroid polytope plus one. |
| Proposition 2.2 | `TopComb.MatroidBorsuk.number_eq_borsukNumber` | proved | For a matroid with at least two bases the Borsuk number equals the Borsuk number of the matroid polytope. |
| Proposition 2.2, partitions | `TopComb.MatroidBorsuk.split_iff_partition` | proved | The bases have a partition into n parts of smaller diameter if and only if the matroid polytope has one. This includes matroids with only one basis, for which neither exists. |
| Proposition 2.3 | `TopComb.MatroidBorsuk.property_iff_polytope` | proved | A matroid has the Borsuk property if and only if its polytope P has a partition into dim P + 1 parts of smaller diameter. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MatroidBorsuk.disjoint_bases` | [Lean file](../../lib/TopComb/MatroidBorsuk/Exchange.lean) | [Audit](../../lib/Audit/MatroidBorsuk.lean) |
| `TopComb.MatroidBorsuk.small_rank` | [Lean file](../../lib/TopComb/MatroidBorsuk/Exchange.lean) | [Audit](../../lib/Audit/MatroidBorsuk.lean) |
| `TopComb.MatroidBorsuk.intersecting_bound` | [Lean file](../../lib/TopComb/MatroidBorsuk/Intersecting.lean) | [Audit](../../lib/Audit/MatroidBorsuk.lean) |
| `TopComb.MatroidBorsuk.split_intersecting` | [Lean file](../../lib/TopComb/MatroidBorsuk/Intersecting.lean) | [Audit](../../lib/Audit/MatroidBorsuk.lean) |
| `TopComb.MatroidBorsuk.counterexample` | [Lean file](../../lib/TopComb/MatroidBorsuk/Counterexample.lean) | [Audit](../../lib/Audit/MatroidBorsuk.lean) |
| `TopComb.MatroidBorsuk.star_family` | [Lean file](../../lib/TopComb/MatroidBorsuk/Counterexample.lean) | [Audit](../../lib/Audit/MatroidBorsuk.lean) |
| `TopComb.MatroidBorsuk.strong_family` | [Lean file](../../lib/TopComb/MatroidBorsuk/Counterexample.lean) | [Audit](../../lib/Audit/MatroidBorsuk.lean) |
| `TopComb.MatroidBorsuk.number_single` | [Lean file](../../lib/TopComb/MatroidBorsuk/Basic.lean) | [Audit](../../lib/Audit/MatroidBorsuk.lean) |
| `TopComb.MatroidBorsuk.point_dist_sq` | [Lean file](../../lib/TopComb/MatroidBorsuk/Polytope.lean) | [Audit](../../lib/Audit/MatroidBorsuk.lean) |
| `TopComb.MatroidBorsuk.budget_eq` | [Lean file](../../lib/TopComb/MatroidBorsuk/Polytope.lean) | [Audit](../../lib/Audit/MatroidBorsuk.lean) |
| `TopComb.MatroidBorsuk.number_eq_borsukNumber` | [Lean file](../../lib/TopComb/MatroidBorsuk/Geometry.lean) | [Audit](../../lib/Audit/MatroidBorsuk.lean) |
| `TopComb.MatroidBorsuk.split_iff_partition` | [Lean file](../../lib/TopComb/MatroidBorsuk/Geometry.lean) | [Audit](../../lib/Audit/MatroidBorsuk.lean) |
| `TopComb.MatroidBorsuk.property_iff_polytope` | [Lean file](../../lib/TopComb/MatroidBorsuk/Geometry.lean) | [Audit](../../lib/Audit/MatroidBorsuk.lean) |

## Differences from the paper

Theorem 1.3 has the added condition that no element lies in all bases. The proof in the paper
reduces the statement to connected matroids and uses that every element is missing from some basis.
A direct sum with a free matroid makes every two bases intersect and does not change the Borsuk
number, so that the bound of the paper does not hold for all matroids with intersecting bases.

In Theorem 1.3 the condition that there are at least two bases is not needed separately. It follows
from the other two conditions.

Theorem 1.1 is proved for the whole matroid at once. One element is removed from a basis, and every
basis receives as its color one of the elements that complete the rest to a basis. These completed
bases have pairwise distance two, so that their number is at most the dimension of the polytope plus
one. The colors form a cocircuit, as in Proposition 4.6 (i). The paper treats the connected
components separately and uses the bound for Kneser graphs.

Theorem 1.2 is proved with the same count. If no two bases of a matroid of rank two are disjoint,
then all distinct bases have distance two. The paper reduces the statement to connected matroids
with Proposition 5.1.

The proof of Theorem 1.3 assigns a set and one more element to every basis, as in the paper. The
further basis is chosen for each set and not for each element, and the number of parts is 2^r · r.

A partition is given by a map from the bases to n colors, and some parts may be empty. Two disjoint
bases are two distinct bases. This matters only for rank zero.

The matroid lies on a finite type of elements. Elements outside the ground set count as components
with one element and do not change n − c + 1.


## Not formalized

- The matroids Θ_n of Proposition 6.1 and the constructions with series and parallel connections and
  with graphs in Section 6. These give connected matroids, whereas the matroids of the formalized
  family are not connected.
- Corollary 4.3 on direct sums, and Propositions 4.1 and 4.2 on duals and direct sums as separate
  statements. The formal proofs need only the invariance under duality.
- Proposition 4.4 on series connections, Lemma 4.5 and Propositions 4.6 to 4.8 on Kneser graphs of
  matroids.
- Conjecture 7.1 and Question 7.2.

## Sources consulted

- arXiv:2506.17082v1 (full text)
