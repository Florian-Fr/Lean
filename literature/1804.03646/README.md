# Short proof of two cases of Chvátal's conjecture

Jorge Olarte, Francisco Santos, Jonathan Spreer, *Short proof of two cases of Chvátal's conjecture*,
Discrete Mathematics 342 (2019) 2192-2194 (2018).

Source: arXiv:1804.03646 — https://arxiv.org/abs/1804.03646

Formalized in this collection; the authors of the paper were not involved.

Chvátal's conjecture says that an intersecting family in a downset is at most as large as the
largest star. The paper gives short proofs of two known cases: families in the union of two stars,
and families whose members have at most three elements. Theorems 1.2 and 1.3, Lemma 2.1, Corollary
2.2 and Lemma 3.1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.ChvatalConjecture.card_le_max_card_star` | proved | An intersecting family contained in the union of the stars of a and b is at most as large as the larger of the two stars. |
| Theorem 1.3 | `TopComb.ChvatalConjecture.exists_card_le_card_star_of_card_le_three` | proved | A nonempty intersecting family whose members have at most three elements is at most as large as the star of some vertex. |
| Lemma 2.1 | `TopComb.ChvatalConjecture.intersecting_flip` | proved | The exchange of members that contain v preserves the property that the family is intersecting. |
| Corollary 2.2 | `TopComb.ChvatalConjecture.exists_improvement` | proved | An intersecting family in the union of two stars that lies in neither star can be replaced by a larger family, or by one of the same size with smaller members. |
| Lemma 3.1(1) | `TopComb.ChvatalConjecture.hasReduction_of_card_dangling_le_one` | proved | If at most one member meets a triangle of the family only in a given vertex, there is an intersecting family that is at least as large and contains a set with at most two elements. |
| Lemma 3.1(2) | `TopComb.ChvatalConjecture.hasReduction_of_card_inter_le_one` | proved | The same conclusion holds if no two triangles of the family share an edge. |
| Lemma 3.1(3) | `TopComb.ChvatalConjecture.hasReduction_of_not_edge` | proved | The same conclusion holds if two vertices of the family are not in a common triangle. |
| Section 3, six vertices | `TopComb.ChvatalConjecture.hasReduction_or_card_le_ten` | proved | An intersecting family of triangles without such a replacement has at most 10 members, and some star has at least 10. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ChvatalConjecture.card_le_max_card_star` | [Lean file](../../lib/TopComb/Combinatorics/ChvatalConjecture.lean) | [Audit](../../lib/Audit/ChvatalConjecture.lean) |
| `TopComb.ChvatalConjecture.exists_card_le_card_star_of_card_le_three` | [Lean file](../../lib/TopComb/Combinatorics/ChvatalConjecture.lean) | [Audit](../../lib/Audit/ChvatalConjecture.lean) |
| `TopComb.ChvatalConjecture.intersecting_flip` | [Lean file](../../lib/TopComb/Combinatorics/ChvatalConjecture.lean) | [Audit](../../lib/Audit/ChvatalConjecture.lean) |
| `TopComb.ChvatalConjecture.exists_improvement` | [Lean file](../../lib/TopComb/Combinatorics/ChvatalConjecture.lean) | [Audit](../../lib/Audit/ChvatalConjecture.lean) |
| `TopComb.ChvatalConjecture.hasReduction_of_card_dangling_le_one` | [Lean file](../../lib/TopComb/Combinatorics/ChvatalConjecture.lean) | [Audit](../../lib/Audit/ChvatalConjecture.lean) |
| `TopComb.ChvatalConjecture.hasReduction_of_card_inter_le_one` | [Lean file](../../lib/TopComb/Combinatorics/ChvatalConjecture.lean) | [Audit](../../lib/Audit/ChvatalConjecture.lean) |
| `TopComb.ChvatalConjecture.hasReduction_of_not_edge` | [Lean file](../../lib/TopComb/Combinatorics/ChvatalConjecture.lean) | [Audit](../../lib/Audit/ChvatalConjecture.lean) |
| `TopComb.ChvatalConjecture.hasReduction_or_card_le_ten` | [Lean file](../../lib/TopComb/Combinatorics/ChvatalConjecture.lean) | [Audit](../../lib/Audit/ChvatalConjecture.lean) |

## Differences from the paper

The empty set is not a member of an intersecting family, since it does not meet itself.

Theorem 1.3 is stated for nonempty families, and the vertex is a vertex of the downset.

Lemma 2.1 has the hypothesis that v differs from a, which the paper implicitly uses.

Corollary 2.2 compares the total number of elements of the members instead of the average. For
families of the same size this is the same.

The downset is any downset that contains the family, not only the smallest one.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- arXiv:1804.03646v2 (full text)
