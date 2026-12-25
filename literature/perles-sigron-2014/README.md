# Strong general position

M. A. Perles, M. Sigron, *Strong general position*, arXiv:1409.2899 (2014).

Source: arXiv:1409.2899 — https://arxiv.org/abs/1409.2899

Formalized in this collection; the authors of the paper were not involved.

Reduces the definition of strong general position to finitely many intersections of flats of small
total codimension, and shows that strong general position is generic. Theorem 2.2, the remarks after
Definition 2.1 and Theorem 2.2, and the genericity statement of Section 3.

Formalization: lib/TopComb/LinAlg.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.2 | `TopComb.strongGenPos_iff_of_genPos` | proved | A family of points in general position is in strong general position if and only if the intersections of affine hulls of disjoint subfamilies of total codimension d are single points and those of total codimension d+1 with the stated number of points are empty. |
| Remark (b) after Theorem 2.2 | `TopComb.strongGenPos_iff_of_le_card` | proved | For at least d(d+1) points the condition on empty intersections alone suffices. |
| Remark after Definition 2.1 | `TopComb.StrongGenPos.genPos` | proved | Strong general position implies general position. |
| Section 3 | `TopComb.exists_mvPolynomial_strongGenPos` | proved | A nonzero polynomial in the coordinates whose nonvanishing implies that the points are distinct and in strong general position. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.strongGenPos_iff_of_genPos` | [Lean file](../../lib/TopComb/LinAlg/StrongGenPosCriterion.lean) | [Audit](../../lib/Audit/StrongGenPosCriterion.lean) |
| `TopComb.strongGenPos_iff_of_le_card` | [Lean file](../../lib/TopComb/LinAlg/StrongGenPosCriterion.lean) | [Audit](../../lib/Audit/StrongGenPosCriterion.lean) |
| `TopComb.StrongGenPos.genPos` | [Lean file](../../lib/TopComb/LinAlg/StrongGenPosCriterion.lean) | [Audit](../../lib/Audit/StrongGenPosCriterion.lean) |
| `TopComb.exists_mvPolynomial_strongGenPos` | [Lean file](../../lib/TopComb/LinAlg/StrongGenPosPolynomial.lean) | [Audit](../../lib/Audit/StrongGenPosCriterion.lean) |

## Differences from the paper

Points are given as an indexed family; the hypothesis |S| > d+1 of the paper is not needed.


## Not formalized

- Comments on stronger notions of independence in the introduction.

## Sources consulted

- https://arxiv.org/abs/1409.2899
