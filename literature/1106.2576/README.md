# h-vectors of small matroid complexes

Jesús A. De Loera, Yvonne Kemper, Steven Klee, *h-vectors of small matroid complexes*, Electronic
Journal of Combinatorics 19(1), P14 (2012).

Source: arXiv:1106.2576 — https://arxiv.org/abs/1106.2576

Formalized in this collection; the authors of the paper were not involved.

R. Stanley conjectured in 1977 that the h-vector of the independence complex of every matroid is a
pure O-sequence, that is, it counts by degree the monomials in an order ideal whose maximal elements
have the same degree. The paper proves this with explicit order ideals for matroids of rank at most
three and for matroids of corank two. For every loopless matroid of rank at least three it shows
that the first four entries form a pure O-sequence. Theorems 2.1, 3.1 and 4.1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.1 | `TopComb.MatroidHVectors.isPureOSequence_of_eRank_le_two` | proved | The h-vector of a finite matroid of rank at most two is a pure O-sequence. |
| Theorem 3.1 | `TopComb.MatroidHVectors.isPureOSequence_dual_of_eRank_eq_two` | proved | The h-vector of the dual of a finite matroid of rank two is a pure O-sequence. |
| Theorem 4.1 | `TopComb.MatroidHVectors.isPureOSequence_first_hNumbers` | proved | For every finite matroid the vector (h_0, h_1, h_2, h_3) is a pure O-sequence. |
| Conjecture 1.1 for rank at most three | `TopComb.MatroidHVectors.isPureOSequence_of_eRank_le_three` | proved | The h-vector of a finite matroid of rank at most three is a pure O-sequence. |
| Sections 2 and 4, the numbers h_0, h_1 and h_2 | `TopComb.MatroidHVectors.hNumber_eq_card_layer` | proved | For k ≤ 2 the number h_k counts the monomials of degree k that are products of powers of variables and a partial transversal of the parallel classes. |
| Section 4, the upper bound for h_3 | `TopComb.MatroidHVectors.hNumber_three_le_card_layer` | proved | The number h_3 is at most the number of these monomials of degree three, with equality if the rank is the number of the parallel classes. |
| Lemma 4.2 | `TopComb.MatroidHVectors.isPureOSequence_layer` | proved | These monomials of degree at most r form a pure order ideal. |
| Lemma 4.2, numbers | `TopComb.MatroidHVectors.card_layer` | proved | The number of these monomials of each degree. |
| Section 4, selection of monomials | `TopComb.MatroidHVectors.isPureOSequence_of_cover` | proved | The monomials of degree less than r and a set of monomials of degree r that covers them form a pure order ideal. |
| Lemma 4.3, the cover | `TopComb.MatroidHVectors.exists_cover` | proved | At most h_2 − h_1 + 1 monomials of degree three cover all monomials of degree two if there are at least two free variables, or one free variable and no class that contains all other elements. |
| Section 4, one parallel class | `TopComb.MatroidHVectors.card_le_hNumber_three` | proved | In a finite matroid of rank at least three without coloops the number h_3 is at least the number of elements parallel to a given one. |
| Section 1, nonnegativity | `TopComb.MatroidHVectors.hNumber_nonneg` | proved | The h-numbers of a finite matroid are nonnegative. |
| Section 1, positivity | `TopComb.MatroidHVectors.one_le_hNumber` | proved | The h-numbers of a finite matroid without coloops are positive up to the rank. |
| Theorem 1.2(3) for α = 1, Brown and Colbourn | `TopComb.MatroidHVectors.sum_neg_one_pow_mul_hNumber_nonneg` | proved | For a finite matroid without coloops the alternating sums h_s − h_{s−1} + … ± h_0 are nonnegative for s up to the rank. |
| Deletion and contraction | `TopComb.MatroidHVectors.hPolynomial_eq_delete_add_contract` | proved | The h-polynomial of a matroid is the sum of that of the deletion of an element and X times that of its contraction. |
| Section 3, the order ideal | `TopComb.MatroidHVectors.isPureOSequence_staircase` | proved | The monomials in two variables below a staircase with at least two steps form a pure order ideal. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MatroidHVectors.isPureOSequence_of_eRank_le_two` | [Lean file](../../lib/TopComb/MatroidHVectors/SmallRank.lean) | [Audit](../../lib/Audit/MatroidHVectors.lean) |
| `TopComb.MatroidHVectors.isPureOSequence_dual_of_eRank_eq_two` | [Lean file](../../lib/TopComb/MatroidHVectors/CorankTwo.lean) | [Audit](../../lib/Audit/MatroidHVectors.lean) |
| `TopComb.MatroidHVectors.isPureOSequence_first_hNumbers` | [Lean file](../../lib/TopComb/MatroidHVectors/SmallRank.lean) | [Audit](../../lib/Audit/MatroidHVectors.lean) |
| `TopComb.MatroidHVectors.isPureOSequence_of_eRank_le_three` | [Lean file](../../lib/TopComb/MatroidHVectors/SmallRank.lean) | [Audit](../../lib/Audit/MatroidHVectors.lean) |
| `TopComb.MatroidHVectors.hNumber_eq_card_layer` | [Lean file](../../lib/TopComb/MatroidHVectors/SmallRank.lean) | [Audit](../../lib/Audit/MatroidHVectors.lean) |
| `TopComb.MatroidHVectors.hNumber_three_le_card_layer` | [Lean file](../../lib/TopComb/MatroidHVectors/SmallRank.lean) | [Audit](../../lib/Audit/MatroidHVectors.lean) |
| `TopComb.MatroidHVectors.isPureOSequence_layer` | [Lean file](../../lib/TopComb/MatroidHVectors/TransversalIdeals.lean) | [Audit](../../lib/Audit/MatroidHVectors.lean) |
| `TopComb.MatroidHVectors.card_layer` | [Lean file](../../lib/TopComb/MatroidHVectors/TransversalIdeals.lean) | [Audit](../../lib/Audit/MatroidHVectors.lean) |
| `TopComb.MatroidHVectors.isPureOSequence_of_cover` | [Lean file](../../lib/TopComb/MatroidHVectors/TransversalIdeals.lean) | [Audit](../../lib/Audit/MatroidHVectors.lean) |
| `TopComb.MatroidHVectors.exists_cover` | [Lean file](../../lib/TopComb/MatroidHVectors/TransversalIdeals.lean) | [Audit](../../lib/Audit/MatroidHVectors.lean) |
| `TopComb.MatroidHVectors.card_le_hNumber_three` | [Lean file](../../lib/TopComb/MatroidHVectors/SmallRank.lean) | [Audit](../../lib/Audit/MatroidHVectors.lean) |
| `TopComb.MatroidHVectors.hNumber_nonneg` | [Lean file](../../lib/TopComb/MatroidHVectors/Recursion.lean) | [Audit](../../lib/Audit/MatroidHVectors.lean) |
| `TopComb.MatroidHVectors.one_le_hNumber` | [Lean file](../../lib/TopComb/MatroidHVectors/Recursion.lean) | [Audit](../../lib/Audit/MatroidHVectors.lean) |
| `TopComb.MatroidHVectors.sum_neg_one_pow_mul_hNumber_nonneg` | [Lean file](../../lib/TopComb/MatroidHVectors/Recursion.lean) | [Audit](../../lib/Audit/MatroidHVectors.lean) |
| `TopComb.MatroidHVectors.hPolynomial_eq_delete_add_contract` | [Lean file](../../lib/TopComb/MatroidHVectors/Recursion.lean) | [Audit](../../lib/Audit/MatroidHVectors.lean) |
| `TopComb.MatroidHVectors.isPureOSequence_staircase` | [Lean file](../../lib/TopComb/MatroidHVectors/CorankTwo.lean) | [Audit](../../lib/Audit/MatroidHVectors.lean) |

## Differences from the paper

Theorem 4.1 is proved also for matroids with loops and for all ranks. Coloops are contracted, since
the inequality of Brown and Colbourn is stated for matroids with h_d ≠ 0.

Lemma 4.3 is used with a further condition: there are at least two free variables, or one free
variable and no parallel class that contains all elements that are not representatives. Without it
the printed formulas give (1, 4, 4, 1) for s = (4, 1, 1, 1) and d = 3, which is not a pure
O-sequence, since a monomial of degree three has at most three divisors of degree one (this example
is not formalized). The remaining case of Theorem 4.1 is proved with a bound for h_3 by the size of
a parallel class.

In Lemma 4.3 the cover uses other monomials than the printed ones.

The inequality of Brown and Colbourn for α = 1 is proved by deletion and contraction.

Theorem 3.1 is proved with generating functions for the dependent sets and for the order ideal, in
place of externally passive elements.

A pure O-sequence may end with zeros, as in the paper for matroids with coloops.


## Not formalized

- The verification by computer for all matroids on at most nine elements in Section 5.
- The other parts of the quoted Theorem 1.2, and Conjecture 1.1 for larger rank and corank, which
  the paper states as open.

## Sources consulted

- arXiv:1106.2576v1 (full text)
