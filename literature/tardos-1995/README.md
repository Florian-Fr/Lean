# Transversals of 2-intervals, a topological approach

Gábor Tardos, *Transversals of 2-intervals, a topological approach*, Combinatorica 15(1), 123–134
(1995).

Source: doi:10.1007/BF01294464 — https://doi.org/10.1007/BF01294464

Formalized in this collection; the authors of the paper were not involved.

Sharp transversal bound for separated 2-intervals. Theorem 1.2: the upper bound τ ≤ 2ν for separated
2-intervals and its sharpness.

Formalization: Paper package 1710.07722.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 (upper bound) | `ColorfulKomiya.theorem_1_2_sep` | proved | For d=2 this bound gives 2ν points for a finite separated family. Tardos’s Theorem 1.2 states the maximum f(2,k)=2k, including sharpness. |
| Theorem 1.2 (sharpness) | `TopComb.exists_separated_twoIntervals` | proved | For every k there is a family of at most 3k separated 2-intervals whose maximal number of pairwise disjoint members is k and which is not pierced by fewer than 2k points. With the upper bound this gives f(2, k) = 2k. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ColorfulKomiya.theorem_1_2_sep` | [Lean file](../../papers/1710.07722/ColorfulKomiya/Separated.lean) | [Audit](../../papers/1710.07722/Audit.lean) |
| `TopComb.exists_separated_twoIntervals` | [Lean file](../../lib/TopComb/Combinatorics/PiercingTwoIntervals.lean) | [Audit](../../lib/Audit/PiercingTwoIntervals.lean) |

## Differences from the paper

The equality f(2, k) = 2k is given by two declarations, the upper bound for finite families with
matching number at most ν and the family for the lower bound.

The components of the 2-intervals in the sharpness statement are in (0, 1) and (1, 2), as in the
upper bound. Components can be points.


## Not formalized

- The topological Theorem 3.1 is not mapped.

## Sources consulted

- https://www.renyi.hu/~tardos/2int.pdf (Theorem 1.2)
- https://combinatorica.hu/issues.htm
