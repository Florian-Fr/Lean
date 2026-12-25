# Transversals of d-Intervals

Tomáš Kaiser, *Transversals of d-Intervals*, Discrete & Computational Geometry 18, 195–203 (1997).

Source: doi:10.1007/PL00009315 — https://doi.org/10.1007/PL00009315

Formalized in this collection; the authors of the paper were not involved.

Piercing bounds in terms of packing numbers for homogeneous and nonhomogeneous d-intervals. Both
bounds of Theorem 1.2, Theorem 1.4, and sharpness for d = 2.

Formalization: Paper package 1710.07722.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 (unconditional bound) | `ColorfulKomiya.theorem_1_2` | proved | The printed homogeneous bound (d²−d+1)ν is exactly the formal bound. The paper improves it to (d²−d)ν if d≥3 and no projective plane of order d−1 exists. |
| Theorem 1.4 | `ColorfulKomiya.theorem_1_2_sep` | proved | The nonhomogeneous (separated) bound is (d²−d)ν for d≥2. |
| Theorem 1.2, second bound | `ColorfulKomiya.pierces_of_no_projectivePlane` | proved | For d ≥ 3, if there is no projective plane of order d − 1, a finite family of d-intervals with at most ν pairwise disjoint members is pierced by (d² − d)ν points. |
| Colorful form of the second bound | `ColorfulKomiya.exists_disjoint_of_no_projectivePlane` | proved | The form for k + 1 families as in Theorem 1.3(1) of arXiv:1710.07722, with m ≥ (k + 1)/(d² − d). |
| Sharpness for 2-intervals | `TopComb.exists_twoIntervals` | proved | For every k there is a finite family of 2-intervals whose maximal number of pairwise disjoint members is k and which is not pierced by fewer than 3k points. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ColorfulKomiya.theorem_1_2` | [Lean file](../../papers/1710.07722/ColorfulKomiya/General.lean) | [Audit](../../papers/1710.07722/Audit.lean) |
| `ColorfulKomiya.theorem_1_2_sep` | [Lean file](../../papers/1710.07722/ColorfulKomiya/Separated.lean) | [Audit](../../papers/1710.07722/Audit.lean) |
| `ColorfulKomiya.pierces_of_no_projectivePlane` | [Lean file](../../papers/1710.07722/ColorfulKomiya/NoProjectivePlane.lean) | [Audit](../../papers/1710.07722/Audit.lean) |
| `ColorfulKomiya.exists_disjoint_of_no_projectivePlane` | [Lean file](../../papers/1710.07722/ColorfulKomiya/NoProjectivePlane.lean) | [Audit](../../papers/1710.07722/Audit.lean) |
| `TopComb.exists_twoIntervals` | [Lean file](../../lib/TopComb/Combinatorics/PiercingTwoIntervals.lean) | [Audit](../../lib/Audit/PiercingTwoIntervals.lean) |

## Differences from the paper

Finite families in R are used, with separated components represented on disjoint blocks of R and
packing number bounded by ν.

That there is no projective plane of order d − 1 means that no family of subsets of {0, …, n − 1}
satisfies TopComb.IsProjectivePlaneFamily d, for any n.

The family for k = 1 in the sharpness statement has ten members with end points in {0, …, 5}. It was
found by a computer search, and need not be the family of the paper.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://link.springer.com/content/pdf/10.1007/PL00009315.pdf (Theorems 1.2, 1.4)
