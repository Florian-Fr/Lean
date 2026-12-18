# Transversals of d-Intervals

Tomáš Kaiser, *Transversals of d-Intervals*, Discrete & Computational Geometry 18, 195–203 (1997).

Source: doi:10.1007/PL00009315 — https://doi.org/10.1007/PL00009315

Formalized in this collection; the authors of the paper were not involved.

Piercing bounds in terms of packing numbers for homogeneous and nonhomogeneous d-intervals. General
and separated bounds.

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

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ColorfulKomiya.theorem_1_2` | [Lean file](../../papers/1710.07722/ColorfulKomiya/General.lean) | [Audit](../../papers/1710.07722/Audit.lean) |
| `ColorfulKomiya.theorem_1_2_sep` | [Lean file](../../papers/1710.07722/ColorfulKomiya/Separated.lean) | [Audit](../../papers/1710.07722/Audit.lean) |

## Differences from the paper

Finite families in R are used, with separated components represented on disjoint blocks of R and
packing number bounded by ν.


## Not formalized

- Improved homogeneous bound in the no-projective-plane case of Theorem 1.2; sharp homogeneous
  2-interval construction not mapped.

## Sources consulted

- https://link.springer.com/content/pdf/10.1007/PL00009315.pdf (Theorems 1.2, 1.4)
