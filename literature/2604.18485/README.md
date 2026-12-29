# An elementary proof of Sierksma's conjecture for seven points in the plane

Pablo Soberón, *An elementary proof of Sierksma's conjecture for seven points in the plane*,
preprint (2026).

Source: arXiv:2604.18485 — https://arxiv.org/abs/2604.18485

Formalized in this collection; the authors of the paper were not involved.

Seven points in the plane have at least four partitions into three parts whose convex hulls have a
common point. This is the case of three parts in the plane of a conjecture of Sierksma. Stephan Hell
proved it with topological methods in 2008. The paper gives a new proof with elementary geometry,
and the formal proof follows this new proof. Theorem 2 with its new proof: Lemmas 1, 2 and 3, the
four cases and the limit argument for points in special position.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `TopComb.four_le_ncard_tverbergPartitions_finset` | proved | A set of seven points in the plane has at least four partitions into three parts whose convex hulls have a common point. |
| Theorem 2, families of points | `TopComb.four_le_ncard_tverbergPartitions` | proved | The same bound for a family of seven points that may coincide. The partitions are partitions of the index set. |
| Theorem 2, general position | `TopComb.PlanarSierksma.four_general` | proved | The bound for seven points in general position, with the cases of the paper. |
| Lemma 1 | `TopComb.PlanarSierksma.isolated` | proved | For seven points in general position, a depth region without interior points consists of a single point of the set, and this point is the common point of at least four partitions (Case 4). |
| Lemma 1, dimension | `TopComb.PlanarSierksma.interiors` | proved | If some of the hulls of five points have two common points, then their interiors have a common point. |
| Lemma 2 | `TopComb.PlanarSierksma.vertex` | proved | For seven points in general position, a vertex of a two-dimensional depth region that is not one of the seven points is the only common point of the three hulls of some partition. |
| Lemma 3 | `TopComb.PlanarSierksma.birch` | proved | For seven points in general position, a point of the set with depth at least three is the only common point of the three hulls for at least two partitions. |
| Case 1 | `TopComb.PlanarSierksma.triangle_point` | proved | If the depth region is contained in a triangle with vertices in the region, then it contains one of the seven points. |
| Depth region | `TopComb.PlanarSierksma.nonempty_core` | proved | The region of the points of depth at least three is not empty. |
| Limit argument | `TopComb.PlanarSierksma.eventually_subset` | proved | If a finite family of points is moved by a small amount, no new Tverberg partition appears. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.four_le_ncard_tverbergPartitions_finset` | [Lean file](../../lib/TopComb/PlanarSierksma/Conclusion.lean) | [Audit](../../lib/Audit/PlanarSierksma.lean) |
| `TopComb.four_le_ncard_tverbergPartitions` | [Lean file](../../lib/TopComb/PlanarSierksma/Conclusion.lean) | [Audit](../../lib/Audit/PlanarSierksma.lean) |
| `TopComb.PlanarSierksma.four_general` | [Lean file](../../lib/TopComb/PlanarSierksma/Count.lean) | [Audit](../../lib/Audit/PlanarSierksma.lean) |
| `TopComb.PlanarSierksma.isolated` | [Lean file](../../lib/TopComb/PlanarSierksma/Singleton.lean) | [Audit](../../lib/Audit/PlanarSierksma.lean) |
| `TopComb.PlanarSierksma.interiors` | [Lean file](../../lib/TopComb/PlanarSierksma/Edges.lean) | [Audit](../../lib/Audit/PlanarSierksma.lean) |
| `TopComb.PlanarSierksma.vertex` | [Lean file](../../lib/TopComb/PlanarSierksma/Vertex.lean) | [Audit](../../lib/Audit/PlanarSierksma.lean) |
| `TopComb.PlanarSierksma.birch` | [Lean file](../../lib/TopComb/PlanarSierksma/Birch.lean) | [Audit](../../lib/Audit/PlanarSierksma.lean) |
| `TopComb.PlanarSierksma.triangle_point` | [Lean file](../../lib/TopComb/PlanarSierksma/Edges.lean) | [Audit](../../lib/Audit/PlanarSierksma.lean) |
| `TopComb.PlanarSierksma.nonempty_core` | [Lean file](../../lib/TopComb/PlanarSierksma/Region.lean) | [Audit](../../lib/Audit/PlanarSierksma.lean) |
| `TopComb.PlanarSierksma.eventually_subset` | [Lean file](../../lib/TopComb/PlanarSierksma/Limits.lean) | [Audit](../../lib/Audit/PlanarSierksma.lean) |

## Differences from the paper

The region of depth at least three is defined as the intersection of the convex hulls of all sets of
five of the seven points.

Cases 2 and 3 are treated together. If one of the seven points lies in a two-dimensional depth
region, it gives two partitions, and two other vertices of the region give two further ones.

In Case 4 Helly's theorem gives three hulls of five points whose interiors have no common point. The
three omitted pairs take the place of the points in the doubly covered sectors, and Helly's theorem
also shows that each transversal triangle contains the common point.

Lemmas 2 and 3 state that the point is the only common point of the three hulls. The sizes 3, 2, 2
and 3, 3, 1 of the parts then follow from general position.


## Not formalized

- The remarks of Section 4 on other numbers of parts and other dimensions.

## Sources consulted

- arXiv:2604.18485v1 (full text)
