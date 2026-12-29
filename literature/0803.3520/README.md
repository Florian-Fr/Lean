# On the gap between representability and collapsibility

Jiří Matoušek, Martin Tancer, *On the gap between representability and collapsibility*, arXiv
(2008).

Source: arXiv:0803.3520 — https://arxiv.org/abs/0803.3520

Formalized in this collection; the authors of the paper were not involved.

A complex is d-representable if it is the nerve of convex sets in d-dimensional space. This implies
that it is d-collapsible, which in turn implies that it is d-Leray. The paper shows how far these
notions can be apart: for every d ≥ 1 there is a d-collapsible complex that is not (2d −
2)-representable, and a 2d-Leray complex that is not (3d − 1)-collapsible. Theorem 1.1 with its two
parts, and Propositions 1.2 and 1.3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 (a) | `TopComb.Leray.DimensionGaps.exists_collapsibilityNumber_representation` | proved | For every d ≥ 1 there is a finite complex such that d is the least m for which it is m-collapsible, and 2d − 1 is the least dimension in which it is the nerve of convex sets. |
| Theorem 1.1 (b) | `TopComb.Leray.DimensionGaps.exists_lerayNumber_two_mul_collapsibilityNumber_three_mul` | proved | For every d there is a finite complex with rational Leray number 2d such that 3d is the least m for which it is m-collapsible. |
| Proposition 1.2 | `TopComb.Leray.DimensionGaps.exists_injOn_of_faceNerve` | proved | If the nerve of the family of all faces of a finite complex is d-representable, the complex has a linear embedding into ℝ^d. |
| Proposition 1.3 | `TopComb.Leray.DimensionGaps.isCollapsible_nerveFaces_of_card_le` | proved | The nerve of a finite family of sets with at most d elements each is d-collapsible. |
| Theorem 1.1 (a), representation | `TopComb.Leray.DimensionGaps.hasRepresentation_faceNerve` | proved | The nerve of a family of subsets with at most d + 1 elements of a finite nonempty set is (2d + 1)-representable. |
| Theorem 1.1 (a), collapsibility | `TopComb.Leray.DimensionGaps.collapsibilityNumber_faceNerve` | proved | For the complex of all sets of at most k + 1 of 2k + 3 vertices, the nerve of the family of faces is (k + 1)-collapsible and not k-collapsible. |
| Theorem 1.1 (a), lower bound | `TopComb.Leray.DimensionGaps.not_hasRepresentation_faceNerve` | proved | The same nerve has no representation by convex sets in dimension at most 2k. |
| Theorem 1.1 (b), Leray number | `TopComb.Leray.DimensionGaps.lerayNumber_plane` | proved | The triangulation of the projective plane with six vertices has rational Leray number 2. |
| Theorem 1.1 (b), free faces | `TopComb.Leray.DimensionGaps.plane_bound` | proved | In this triangulation every face that is contained in a unique maximal face has at least three vertices. |
| Lemma 4.2, lower bound | `TopComb.Leray.DimensionGaps.FreeFaceBound.add` | proved | If all faces of X that are contained in a unique maximal face have at least k vertices, and those of Y at least l vertices, then those of the join of X and Y have at least k + l vertices. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Leray.DimensionGaps.exists_collapsibilityNumber_representation` | [Lean file](../../lib/TopComb/DimensionGaps/Skeleton.lean) | [Audit](../../lib/Audit/DimensionGaps.lean) |
| `TopComb.Leray.DimensionGaps.exists_lerayNumber_two_mul_collapsibilityNumber_three_mul` | [Lean file](../../lib/TopComb/DimensionGaps/FreeFaces.lean) | [Audit](../../lib/Audit/DimensionGaps.lean) |
| `TopComb.Leray.DimensionGaps.exists_injOn_of_faceNerve` | [Lean file](../../lib/TopComb/DimensionGaps/Embedding.lean) | [Audit](../../lib/Audit/DimensionGaps.lean) |
| `TopComb.Leray.DimensionGaps.isCollapsible_nerveFaces_of_card_le` | [Lean file](../../lib/TopComb/DimensionGaps/SetNerve.lean) | [Audit](../../lib/Audit/DimensionGaps.lean) |
| `TopComb.Leray.DimensionGaps.hasRepresentation_faceNerve` | [Lean file](../../lib/TopComb/DimensionGaps/Moment.lean) | [Audit](../../lib/Audit/DimensionGaps.lean) |
| `TopComb.Leray.DimensionGaps.collapsibilityNumber_faceNerve` | [Lean file](../../lib/TopComb/DimensionGaps/Skeleton.lean) | [Audit](../../lib/Audit/DimensionGaps.lean) |
| `TopComb.Leray.DimensionGaps.not_hasRepresentation_faceNerve` | [Lean file](../../lib/TopComb/DimensionGaps/Skeleton.lean) | [Audit](../../lib/Audit/DimensionGaps.lean) |
| `TopComb.Leray.DimensionGaps.lerayNumber_plane` | [Lean file](../../lib/TopComb/DimensionGaps/ProjectivePlane.lean) | [Audit](../../lib/Audit/DimensionGaps.lean) |
| `TopComb.Leray.DimensionGaps.plane_bound` | [Lean file](../../lib/TopComb/DimensionGaps/FreeFaces.lean) | [Audit](../../lib/Audit/DimensionGaps.lean) |
| `TopComb.Leray.DimensionGaps.FreeFaceBound.add` | [Lean file](../../lib/TopComb/DimensionGaps/FreeFaces.lean) | [Audit](../../lib/Audit/DimensionGaps.lean) |

## Differences from the paper

In Theorem 1.1 (b) the complex is the join of d copies of the triangulation of the projective plane
with six vertices. The paper uses the join of d copies of a triangulated dunce hat. The projective
plane has Leray number 2 over the rational numbers, which are the coefficients in the paper.

In Theorem 1.1 (a) the nerve is formed from the faces with at most d vertices of a simplex with 2d +
1 vertices, which have dimension at most d − 1. The paper describes the example as the nerve of a
complex of dimension d and names the d-skeleton of a simplex of dimension 2d + 2. For d − 1 in place
of d this is the complex used here.

The representation in dimension 2d − 1 uses points on the moment curve. The paper refers to the
embeddability of complexes in general.

Proposition 1.2 is proved with the positive and negative parts of a difference of barycentric
coordinates, which contains Lemmas 2.1 and 2.2 of the paper in this case.

Proposition 1.3 is deduced from a theorem on exclusion sequences of maximal faces in the library.
The paper uses minimal exclusion sequences in the ground set.

The additivity of the Leray number for joins (Lemma 4.1) is a theorem of the library with its own
audit.


## Not formalized

- The inequality in the other direction in Lemma 4.2.
- The triangulated dunce hat, and the complex in the introduction that is 1-collapsible and not
  1-representable.
- The remark on finite projective planes and almost-disjoint set systems.

## Sources consulted

- arXiv:0803.3520v1 (full text)
