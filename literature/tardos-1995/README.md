# Transversals of 2-intervals, a topological approach

Gábor Tardos, *Transversals of 2-intervals, a topological approach*, Combinatorica 15(1), 123–134
(1995).

Source: doi:10.1007/BF01294464 — https://doi.org/10.1007/BF01294464

Formalized in this collection; the authors of the paper were not involved.

If each member of a family consists of two closed intervals, one on each of two lines, then the
piercing number is at most twice the matching number, and this is best possible. Theorem 1.2 for
finite families, with sharpness, and Corollary 6.5 for finite families.

Formalization: Paper package 1710.07722; TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2, upper bound | `ColorfulKomiya.theorem_1_2_sep` | proved-weaker | For d = 2 this gives 2ν points that meet all members of a finite family of separated 2-intervals. The paper allows infinite families with finite ν. |
| Theorem 1.2, lower bound | `TopComb.exists_separated_twoIntervals` | proved | For every k there is a family of at most 3k separated 2-intervals whose maximal number of pairwise disjoint members is k and which is not pierced by fewer than 2k points. |
| Corollary 6.5 | `ColorfulKomiya.theorem_1_2` | proved-weaker | A finite family of unions of at most d intervals of one line is pierced by (d² − d + 1)ν points. For d = 2 these are 3ν points, where the paper has 8ν, also for infinite families. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ColorfulKomiya.theorem_1_2_sep` | [Lean file](../../papers/1710.07722/ColorfulKomiya/Separated.lean) | [Audit](../../papers/1710.07722/Audit.lean) |
| `TopComb.exists_separated_twoIntervals` | [Lean file](../../lib/TopComb/Combinatorics/PiercingTwoIntervals.lean) | [Audit](../../lib/Audit/PiercingTwoIntervals.lean) |
| `ColorfulKomiya.theorem_1_2` | [Lean file](../../papers/1710.07722/ColorfulKomiya/General.lean) | [Audit](../../papers/1710.07722/Audit.lean) |

## Differences from the paper

The equality f(2, k) = 2k is given by two declarations, the upper bound for finite families with
matching number at most ν and the family for the lower bound.

The two lines are represented by the intervals (0, 1) and (1, 2) of one line. Components can be
points.

The Lean proof of the upper bound uses a colorful covering theorem for products of simplices and not
the complexes of the paper.

Theorem 6.4 is meant for d ≥ 2, since its bound is 0 for d = 1.


## Not formalized

- Corollary 5.2, a transversal with ν points on each of the two lines, and Corollary 6.1 and
  Proposition 6.2 with different numbers on the two lines.
- Theorems 3.1, 3.3, 4.4 and Proposition 5.1 on the complexes of the topological proof.
- Corollaries 4.2 and 4.3 on 3-intervals.
- Theorem 6.4 as a comparison of the bounds for the two kinds of d-intervals.
- Infinite families.

## Sources consulted

- Author’s copy of the article, https://www.renyi.hu/~tardos/2int.pdf
