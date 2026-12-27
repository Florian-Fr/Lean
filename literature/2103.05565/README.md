# Line transversals in families of connected sets in the plane

Daniel McGinnis, Shira Zerbib, *Line transversals in families of connected sets in the plane*,
preprint (2021).

Source: arXiv:2103.05565 — https://arxiv.org/abs/2103.05565

Formalized in this collection; the authors of the paper were not involved.

If any three members of a family of compact connected sets in the plane are met by a line, then
three lines together meet all members. This answers a question of J. Eckhoff. The theorem is proved
in a colorful form. Theorem 1.1 with its consequences for one family, and the theorem on four
families.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.LineTransversals.exists_piercedByLines_three` | proved | Of six families of compact connected sets such that any three sets of different families form a tight triple, one is pierced by three lines. |
| Section 1, one family | `TopComb.LineTransversals.piercedByLines_three_of_hasPropertyT` | proved | If every three members of a family of compact connected sets have a line transversal, three lines meet all members. |
| Section 1, tight triples | `TopComb.LineTransversals.piercedByLines_three_of_isTightTriple` | proved | The same for a family in which every three members form a tight triple. |
| Section 1, a third of the sets | `TopComb.LineTransversals.exists_line_meets_third_of_hasPropertyT` | proved | A line meets at least a third of the members of such a finite family. |
| Theorem on four families | `TopComb.LineTransversals.exists_piercedByLines_two` | proved | If any four sets of four different families have a line transversal, one of the families is pierced by two lines. |
| Theorem on four families, one family | `TopComb.LineTransversals.piercedByLines_two_of_hasPropertyT` | proved | A theorem of Eckhoff as a consequence. |
| Finite families | `TopComb.LineTransversals.exists_piercedByLines_three_of_finite` | proved | Theorem 1.1 for finite families without compactness of the sets. |
| A prescribed point | `TopComb.LineTransversals.exists_piercedByLinesThrough_three` | proved | One of the three lines can be chosen through a given point outside the convex hull of all sets. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.LineTransversals.exists_piercedByLines_three` | [Lean file](../../lib/TopComb/LineTransversals/ThreeLines.lean) | [Audit](../../lib/Audit/LineTransversals.lean) |
| `TopComb.LineTransversals.piercedByLines_three_of_hasPropertyT` | [Lean file](../../lib/TopComb/LineTransversals/ThreeLines.lean) | [Audit](../../lib/Audit/LineTransversals.lean) |
| `TopComb.LineTransversals.piercedByLines_three_of_isTightTriple` | [Lean file](../../lib/TopComb/LineTransversals/ThreeLines.lean) | [Audit](../../lib/Audit/LineTransversals.lean) |
| `TopComb.LineTransversals.exists_line_meets_third_of_hasPropertyT` | [Lean file](../../lib/TopComb/LineTransversals/ThreeLines.lean) | [Audit](../../lib/Audit/LineTransversals.lean) |
| `TopComb.LineTransversals.exists_piercedByLines_two` | [Lean file](../../lib/TopComb/LineTransversals/TwoLines.lean) | [Audit](../../lib/Audit/LineTransversals.lean) |
| `TopComb.LineTransversals.piercedByLines_two_of_hasPropertyT` | [Lean file](../../lib/TopComb/LineTransversals/TwoLines.lean) | [Audit](../../lib/Audit/LineTransversals.lean) |
| `TopComb.LineTransversals.exists_piercedByLines_three_of_finite` | [Lean file](../../lib/TopComb/LineTransversals/ThreeLines.lean) | [Audit](../../lib/Audit/LineTransversals.lean) |
| `TopComb.LineTransversals.exists_piercedByLinesThrough_three` | [Lean file](../../lib/TopComb/LineTransversals/ThreeLines.lean) | [Audit](../../lib/Audit/LineTransversals.lean) |

## Differences from the paper

The regions of the disk are defined by the signs of affine functions, in place of a figure.

The third convex hull in the definition of a tight triple is that of B ∪ C; the printed B ∩ C is a
typo.


## Not formalized

- The examples of J. Eckhoff and A. F. Holmsen for lower bounds, which are quoted.

## Sources consulted

- arXiv:2103.05565v2 (full text)
