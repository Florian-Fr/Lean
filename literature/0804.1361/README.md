# Carathéodory, Helly and the others in the max-plus world

Stéphane Gaubert, Frédéric Meunier, *Carathéodory, Helly and the others in the max-plus world*,
arXiv (2008).

Source: arXiv:0804.1361 — https://arxiv.org/abs/0804.1361

Formalized in this collection; the authors of the paper were not involved.

In max-plus convexity the maximum replaces the sum and addition replaces multiplication, and
coordinates may be minus infinity. The paper proves max-plus versions of the colorful Carathéodory
theorem and of the theorems of Radon, Helly and Tverberg. It also proves the lower bound on the
number of Tverberg partitions that Sierksma conjectured for the usual convexity. Theorems 7 to 12
and the square case of Lemma 1. Theorem 13 and Corollary 1 on bipartite graphs are not included.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 7 | `TopComb.MaxPlus.colorful` | proved | If a point p is in the max-plus convex hull of each of d + 1 sets in dimension d, then one point can be chosen from each set such that p is in the max-plus convex hull of the chosen points. |
| Theorem 8 | `TopComb.MaxPlus.colorful_set` | proved | If the max-plus convex hull of each of d + 1 sets meets a max-plus convex set C, then one point can be chosen from each set such that the max-plus convex hull of the chosen points meets C. |
| Theorem 9 | `TopComb.MaxPlus.radon` | proved | Any d + 2 points in dimension d, with coordinates that may be minus infinity, have a partition into two nonempty parts whose max-plus convex hulls have a common point. |
| Theorem 10 | `TopComb.MaxPlus.helly` | proved | Let a finite family of max-plus convex sets in dimension d have at least d + 1 members. If every d + 1 members have a common point, then all members have a common point. |
| Theorem 11 | `TopComb.MaxPlus.tverberg` | proved | For q ≥ 1 any (d + 1)(q − 1) + 1 points in dimension d have a partition into q nonempty parts whose max-plus convex hulls have a common point. |
| Theorem 12 | `TopComb.MaxPlus.sierksma` | proved | For q ≥ 2 any (d + 1)(q − 1) + 1 points in dimension d have at least ((q − 1)!)^d different unordered partitions into q parts whose max-plus convex hulls have a common point. |
| Section 1, max-plus Carathéodory theorem | `TopComb.MaxPlus.caratheodory` | proved | A point in the max-plus convex hull of a finite set with at least d + 1 points is in the max-plus convex hull of d + 1 of these points. |
| Lemma 1, square case | `TopComb.MaxPlus.square` | proved | For a square matrix there are column weights with maximum zero such that the maxima of the rows can be chosen in different columns after the weights are added. |
| Proof of Theorem 12, weights | `TopComb.MaxPlus.scale` | proved | For a matrix with one more column than rows there are normalized column weights such that, after any one column is omitted, the maxima of the rows can be chosen in different remaining columns. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MaxPlus.colorful` | [Lean file](../../lib/TopComb/MaxPlus/Colorful.lean) | [Audit](../../lib/Audit/MaxPlus.lean) |
| `TopComb.MaxPlus.colorful_set` | [Lean file](../../lib/TopComb/MaxPlus/Colorful.lean) | [Audit](../../lib/Audit/MaxPlus.lean) |
| `TopComb.MaxPlus.radon` | [Lean file](../../lib/TopComb/MaxPlus/Partitions.lean) | [Audit](../../lib/Audit/MaxPlus.lean) |
| `TopComb.MaxPlus.helly` | [Lean file](../../lib/TopComb/MaxPlus/Helly.lean) | [Audit](../../lib/Audit/MaxPlus.lean) |
| `TopComb.MaxPlus.tverberg` | [Lean file](../../lib/TopComb/MaxPlus/Partitions.lean) | [Audit](../../lib/Audit/MaxPlus.lean) |
| `TopComb.MaxPlus.sierksma` | [Lean file](../../lib/TopComb/MaxPlus/Partitions.lean) | [Audit](../../lib/Audit/MaxPlus.lean) |
| `TopComb.MaxPlus.caratheodory` | [Lean file](../../lib/TopComb/MaxPlus/Helly.lean) | [Audit](../../lib/Audit/MaxPlus.lean) |
| `TopComb.MaxPlus.square` | [Lean file](../../lib/TopComb/MaxPlus/Scaling.lean) | [Audit](../../lib/Audit/MaxPlus.lean) |
| `TopComb.MaxPlus.scale` | [Lean file](../../lib/TopComb/MaxPlus/Scaling.lean) | [Audit](../../lib/Audit/MaxPlus.lean) |

## Differences from the paper

Theorem 10 is stated for families with at least d + 1 members. For smaller families the condition on
d + 1 members is empty, and two disjoint sets satisfy it for d ≥ 2.

The points in Theorems 9, 11 and 12 are families, so a point may be repeated. The partitions in
Theorem 12 are partitions of the index set.

The sets in Theorems 7 and 8 may be infinite.

Theorem 12 is proved first, from a maximum weight assignment that leaves one column free. Theorem 11
follows from it, and Theorem 9 is the case of two parts. The paper proves Theorem 9 with
determinants, Theorem 11 with the method of Sarkaria and the colorful Carathéodory theorem, and
Theorem 12 by perturbation and Corollary 1.

Coordinates equal to minus infinity are treated with lexicographically ordered pairs of an integer
and a real number.

Theorem 10 is derived from Theorem 9 as in the paper, through a general passage from Radon
partitions to a Helly theorem.


## Not formalized

- Theorem 13 and Corollary 1 on subsets of a color class of a bipartite graph with equal
  neighborhoods.
- Lemma 1 for matrices with more columns than rows, except for the case of one additional column
  that the proof uses.
- Lemma 2 on generic points and the conic versions of the theorems.
- Theorem 6, the version of the colorful Carathéodory theorem with a convex set in the usual
  convexity.

## Sources consulted

- arXiv:0804.1361v1 (full text)
