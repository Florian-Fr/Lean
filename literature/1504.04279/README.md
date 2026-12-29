# A non-partitionable Cohen–Macaulay simplicial complex

Art M. Duval, Bennet Goeckner, Caroline J. Klivans, Jeremy L. Martin, *A non-partitionable
Cohen–Macaulay simplicial complex*, Adv. Math. 299 (2016), 381–395.

Source: arXiv:1504.04279 — https://arxiv.org/abs/1504.04279

Formalized in this collection; the authors of the paper were not involved.

There is a Cohen–Macaulay complex of dimension three with f-vector (1, 16, 71, 98, 42) that is not
partitionable. The Stanley depth of its face ring is smaller than the depth. Theorems 3.1, 3.3, 3.4
and 3.5, Remark 3.7 and the consequence for the Stanley depth.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.5 | `TopComb.not_isPartitionableComplex_glued` | proved | Three or more copies of the complex with 14 facets, glued along the induced subcomplex on seven vertices, form a complex that is not partitionable. |
| Theorem 3.5 | `TopComb.isCohenMacaulay_glued` | proved | The glued complexes are Cohen–Macaulay over every commutative ring. |
| Remark 3.7 | `TopComb.isConstructible_glued` | proved | The glued complexes are constructible. |
| Remark 3.7 | `TopComb.exists_isConstructible_not_isPartitionableComplex` | proved | There is a constructible, and so Cohen–Macaulay, complex that is not partitionable. |
| Theorem 3.1 | `TopComb.isCohenMacaulay_gluedCopies` | proved | Copies of a Cohen–Macaulay complex glued along a Cohen–Macaulay induced subcomplex of codimension at most one form a Cohen–Macaulay complex. |
| Theorem 3.1 | `TopComb.not_isPartitionableComplex_gluedCopies` | proved | If the relative complex is not partitionable and there are more copies than faces of the induced subcomplex, then the glued complex is not partitionable. |
| Theorem 3.3 | `TopComb.not_isPartitionableFamily_relative` | proved | The relative complex with 14 facets is not partitionable. |
| Lemma 2.2 | `TopComb.isCohenMacaulay_sup` | proved | The gluing lemma for Cohen–Macaulay complexes. |
| After Theorems 3.4 and 3.5 | `TopComb.faceCount_glued` | proved | With N copies there are 7 + 3N vertices, 11 + 20N edges, 5 + 31N triangles and 14N facets. |
| Section 3 | `TopComb.hNumber_glued_three` | proved | The h-vector of the complex with three copies is (1, 12, 29, 0, 0). |
| Section 3.2 | `TopComb.MonomialIdeals.stanleyDepth_glued_lt` | proved | For three copies, the face ring over a field has depth four and Stanley depth less than four. |
| Section 3.2, theorem of Herzog, Jahan and Yassemi | `TopComb.MonomialIdeals.natCast_le_stanleyDepth_iff` | proved | If all faces have at most d vertices, then the Stanley depth of the face ring is at least d if and only if the complex is partitionable. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.not_isPartitionableComplex_glued` | [Lean file](../../lib/TopComb/Shelling/NonpartitionableComplexes.lean) | [Audit](../../lib/Audit/NonpartitionableComplexes.lean) |
| `TopComb.isCohenMacaulay_glued` | [Lean file](../../lib/TopComb/Shelling/NonpartitionableComplexes.lean) | [Audit](../../lib/Audit/NonpartitionableComplexes.lean) |
| `TopComb.isConstructible_glued` | [Lean file](../../lib/TopComb/Shelling/NonpartitionableComplexes.lean) | [Audit](../../lib/Audit/NonpartitionableComplexes.lean) |
| `TopComb.exists_isConstructible_not_isPartitionableComplex` | [Lean file](../../lib/TopComb/Shelling/NonpartitionableComplexes.lean) | [Audit](../../lib/Audit/NonpartitionableComplexes.lean) |
| `TopComb.isCohenMacaulay_gluedCopies` | [Lean file](../../lib/TopComb/ConstructibleComplexes/GluedCopies.lean) | [Audit](../../lib/Audit/NonpartitionableComplexes.lean) |
| `TopComb.not_isPartitionableComplex_gluedCopies` | [Lean file](../../lib/TopComb/Shelling/NonpartitionableComplexes.lean) | [Audit](../../lib/Audit/NonpartitionableComplexes.lean) |
| `TopComb.not_isPartitionableFamily_relative` | [Lean file](../../lib/TopComb/Shelling/NonpartitionableComplexes.lean) | [Audit](../../lib/Audit/NonpartitionableComplexes.lean) |
| `TopComb.isCohenMacaulay_sup` | [Lean file](../../lib/TopComb/ConstructibleComplexes/GluedCopies.lean) | [Audit](../../lib/Audit/NonpartitionableComplexes.lean) |
| `TopComb.faceCount_glued` | [Lean file](../../lib/TopComb/Shelling/NonpartitionableComplexes.lean) | [Audit](../../lib/Audit/NonpartitionableComplexes.lean) |
| `TopComb.hNumber_glued_three` | [Lean file](../../lib/TopComb/Shelling/NonpartitionableComplexes.lean) | [Audit](../../lib/Audit/NonpartitionableComplexes.lean) |
| `TopComb.MonomialIdeals.stanleyDepth_glued_lt` | [Lean file](../../lib/TopComb/MonomialIdeals/StanleyDepth.lean) | [Audit](../../lib/Audit/NonpartitionableComplexes.lean) |
| `TopComb.MonomialIdeals.natCast_le_stanleyDepth_iff` | [Lean file](../../lib/TopComb/MonomialIdeals/StanleyDepth.lean) | [Audit](../../lib/Audit/NonpartitionableComplexes.lean) |

## Differences from the paper

The Stanley depth is defined with free modules over the polynomial rings in subsets of the
variables. The proof does not cite the theorem of Herzog, Jahan and Yassemi. It contains the case
that is used.

The shellings of the two complexes and the numbers of faces are checked by evaluation in the kernel.
The relative complex is treated by the argument of the paper.


## Not formalized

- The smaller relative complex of Remark 3.6 and the remark that two copies give a partitionable
  complex.

## Sources consulted

- arXiv:1504.04279v3 (full text)
