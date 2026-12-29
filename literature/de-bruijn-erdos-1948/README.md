# On a combinatorial problem

N. G. de Bruijn, P. Erdős, *On a combinatorial problem*, Indagationes Mathematicae 10, 421–423
(1948).

Formalized in this collection; the authors of the paper were not involved.

If any two of n points are in exactly one of m > 1 given sets with at least two elements each, then
m ≥ n. Equality holds only for the sets that consist of all points but one together with the pairs
at the remaining point, and for systems with the numbers of a finite projective plane. A corollary
bounds the number of lines through n points of the real projective plane. Theorem 1 with the case of
equality, the corollary on connecting lines in the real projective plane, the theorem of Gallai, and
the remark on three lines with exactly two points for the affine plane.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, inequality | `TopComb.card_le_card_of_existsUnique_pair` | proved | If proper subsets of a set with n ≥ 2 elements contain any two points exactly once, there are at least n of them. |
| Theorem 1, form of the hypothesis | `TopComb.ne_univ_of_one_lt_card` | proved | More than one set, each with at least two points, such that any two points are in exactly one of the sets: then all sets are proper subsets. |
| Theorem 1, equality | `TopComb.nearPencil_or_projectivePlane_of_card_eq` | proved | For exactly n sets, the family consists of the complement of a point x and all pairs {x, y}, or n = k(k − 1) + 1 with k ≥ 3, all sets have k points, all points are in k sets, and any two sets have exactly one common point. |
| Theorem 1, equality, for incidence structures | `TopComb.nearPencil_or_projectivePlane` | proved | The same alternative for the structures HasLines and ProjectivePlane of Mathlib. |
| Theorem of Gallai, quoted with a proof | `TopComb.sylvester_gallai` | proved | A finite set of points in an affine space over an ordered field that is not on a line has two points whose line contains no further point of the set. |
| Corollary | `TopComb.card_le_ncard_connectingLines_realProjectivePlane` | proved | If n points of the real projective plane are not all on a line, then at least n lines contain two or more of them. If there are exactly n such lines, then n − 1 of the points are on a line. |
| Corollary, projective spaces, inequality | `TopComb.card_le_ncard_connectingLines_projective` | proved | The inequality for the projective space of any vector space over a field. |
| Corollary, projective spaces, equality | `TopComb.exists_mem_projectivization_of_ncard_connectingLines_eq` | proved | The case of equality for the projective space of any vector space over an ordered field. |
| Corollary, affine spaces, inequality | `TopComb.card_le_ncard_connectingLines_affine` | proved | The inequality for points of an affine space over a field. |
| Corollary, affine spaces, equality | `TopComb.exists_mem_line_of_ncard_connectingLines_eq` | proved | The case of equality for points of an affine space over an ordered field. |
| Theorem of Gallai, projective form | `TopComb.sylvester_gallai_projective` | proved | Finitely many points of a projective space over an ordered field that are not all on a line have a line that contains exactly two of them. |
| Remark on three lines | `TopComb.three_le_ncard_ordinaryLines` | proved | For finitely many points of an affine plane over an ordered field that are not all on a line, at least three lines contain exactly two of the points. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.card_le_card_of_existsUnique_pair` | [Lean file](../../lib/TopComb/Combinatorics/DeBruijnErdos.lean) | [Audit](../../lib/Audit/DeBruijnErdos.lean) |
| `TopComb.ne_univ_of_one_lt_card` | [Lean file](../../lib/TopComb/Combinatorics/DeBruijnErdos.lean) | [Audit](../../lib/Audit/DeBruijnErdos.lean) |
| `TopComb.nearPencil_or_projectivePlane_of_card_eq` | [Lean file](../../lib/TopComb/Combinatorics/DeBruijnErdos.lean) | [Audit](../../lib/Audit/DeBruijnErdos.lean) |
| `TopComb.nearPencil_or_projectivePlane` | [Lean file](../../lib/TopComb/Combinatorics/DeBruijnErdos.lean) | [Audit](../../lib/Audit/DeBruijnErdos.lean) |
| `TopComb.sylvester_gallai` | [Lean file](../../lib/TopComb/SphereGraphs/OrientableMatroids.lean) | [Audit](../../lib/Audit/SphereGraphs.lean) |
| `TopComb.card_le_ncard_connectingLines_realProjectivePlane` | [Lean file](../../lib/TopComb/Combinatorics/ConnectingLines.lean) | [Audit](../../lib/Audit/ConnectingLines.lean) |
| `TopComb.card_le_ncard_connectingLines_projective` | [Lean file](../../lib/TopComb/Combinatorics/ConnectingLines.lean) | [Audit](../../lib/Audit/ConnectingLines.lean) |
| `TopComb.exists_mem_projectivization_of_ncard_connectingLines_eq` | [Lean file](../../lib/TopComb/Combinatorics/ConnectingLines.lean) | [Audit](../../lib/Audit/ConnectingLines.lean) |
| `TopComb.card_le_ncard_connectingLines_affine` | [Lean file](../../lib/TopComb/Combinatorics/ConnectingLines.lean) | [Audit](../../lib/Audit/ConnectingLines.lean) |
| `TopComb.exists_mem_line_of_ncard_connectingLines_eq` | [Lean file](../../lib/TopComb/Combinatorics/ConnectingLines.lean) | [Audit](../../lib/Audit/ConnectingLines.lean) |
| `TopComb.sylvester_gallai_projective` | [Lean file](../../lib/TopComb/Combinatorics/ConnectingLines.lean) | [Audit](../../lib/Audit/ConnectingLines.lean) |
| `TopComb.three_le_ncard_ordinaryLines` | [Lean file](../../lib/TopComb/Combinatorics/ConnectingLines.lean) | [Audit](../../lib/Audit/ConnectingLines.lean) |

## Differences from the paper

The paper assumes m > 1 sets. In Lean the sets are proper subsets and n ≥ 2. The two conditions
agree for sets with at least two elements; the proof in the paper leaves out smaller sets. With
one-element sets the condition m > 1 is not sufficient: on three points, the whole set and one
one-element set form a system with m = 2.

The proof of the inequality in Lean uses Configuration.HasLines.card_le of Mathlib.

The paper derives the theorem of Gallai for the real plane by projecting a point to infinity and
comparing angles; Lean proves it with oriented matroids.

The corollary is formalized for the real projective plane as in the paper, and also for affine and
projective spaces of any dimension. The inequality holds over every field; the case of equality uses
an ordered field.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- Indag. Math. 10 (1948), 421–423 (the printed paper, communicated at the meeting of November 27,
  1948; read in full)
