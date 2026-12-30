# On the cross-product conjecture for the number of linear extensions

Swee Hong Chan, Igor Pak, Greta Panova, *On the cross-product conjecture for the number of linear
extensions*, Can. J. Math. 77 (2025), 535–562.

Source: arXiv:2306.09240 — https://arxiv.org/abs/2306.09240

Formalized in this collection; the authors of the paper were not involved.

Fix three elements x, y, z of a finite poset with n elements and let F(k, l) be the number of linear
extensions in which y comes k places after x and z comes l places after y. The cross-product
conjecture of Brightwell, Felsner and Trotter says F(k+1, l)F(k, l+1) ≥ F(k, l)F(k+1, l+1). The
paper proves this inequality with the factor 1/2 + ε on the right, where ε > 0 is explicit in n, k
and l, proves equality when F(k+2, l) and F(k, l+2) both vanish, gives a converse inequality, and
shows that a generalized form of the conjecture fails for posets of width three. Theorems 1.2, 1.3,
1.4, 1.6 and 1.7, Theorem 3.1, Theorems 4.1 and 4.2, Lemma 4.4, Lemma 5.1, Corollary 5.2, Lemma 5.3
with a changed second minimum, Corollary 5.4, and Propositions 7.1 and 7.2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.PosetSorting.crossProduct_quantitative` | proved | For k, l ≥ 1 the four cases (1.1)–(1.4) hold with the printed constants: the excess over one half is 1/(4n√(kl)) if F(k, l+2) and F(k+2, l) are positive, 1/(16nkl²) or 1/(16nk²l) if exactly one of them vanishes, and there is equality if both vanish and F(k, l)F(k+1, l+1) > 0. |
| Theorem 1.2, (1.1) with a larger constant | `TopComb.PosetSorting.crossProduct_both_strong` | proved | If F(k, l+2) and F(k+2, l) are positive, the coefficient 1/2 + 1/(2n√(kl)) holds. |
| Theorem 1.3 | `TopComb.PosetSorting.crossProduct_thin_flat` | proved | If every unmarked element is incomparable to at most t elements, or every mark is comparable to at most t elements counting itself, the coefficient is 1/2 + 1/(16t(t+1)³). |
| Theorem 1.3, comparable elements other than the mark | `TopComb.PosetSorting.crossProduct_flat_strict` | proved | The same coefficient holds if every mark is comparable to at most t other elements. |
| Theorem 1.4 | `TopComb.PosetSorting.crossProduct_converse` | proved | If F(k, l)F(k+1, l+1) > 0, then F(k+1, l)F(k, l+1) ≤ 2kl(min{k, l}+1)n F(k, l)F(k+1, l+1). |
| Theorem 1.6 | `TopComb.PosetSorting.exists_width_three_not_generalizedCrossProduct` | proved | For every m there are a poset of width three on m + 6 elements and three distinct marks for which the generalized cross-product inequality fails, with integer differences of positions as in Section 7.2. |
| Theorem 1.7 | `TopComb.PosetSorting.crossProduct_two_of_three` | proved | At least two of the inequalities (CPC), (CPC1) and (CPC2) hold. |
| Theorem 3.1 | `TopComb.PosetSorting.crossProduct_half` | proved | F(k, l)F(k+1, l+1) ≤ 2F(k+1, l)F(k, l+1). |
| Section 2, Alexandrov–Fenchel inequality | `TopComb.Network.degree_af` | proved | The mixed degrees of a network of difference constraints satisfy the Alexandrov–Fenchel inequality. The counts F(k, l) are such mixed degrees. |
| Theorem 4.1 | `TopComb.PosetSorting.exists_linearExtension_positions_iff` | proved | Elements of a chain can be placed at prescribed positions of a linear extension if and only if the bounds by lower ideals, upper ideals and intervals hold. |
| Theorem 4.2 | `TopComb.PosetSorting.signedGapCount_pos_iff` | proved | For marks x ≺ y ≺ z, F(k, l) is positive if and only if the six linear inequalities in k, l and k + l hold. |
| Lemma 4.4 | `TopComb.PosetSorting.crossProduct_eq_of_zero` | proved | If F(k, l+2) = F(k+2, l) = 0 and F(k, l)F(k+1, l+1) > 0, then F(k+1, l)F(k, l+1) = F(k, l)F(k+1, l+1). |
| Lemma 5.1 | `TopComb.PosetSorting.positionCount_le_prev_factor` | proved | The number of linear extensions with a at position k + 1 is at most t(a) times the number with a at position k, if the latter is positive. |
| Lemma 5.1, dual bound | `TopComb.PosetSorting.positionCount_le_next_factor` | proved | The dual bound with t*(a), obtained by reversing the order. |
| Corollary 5.2 | `TopComb.PosetSorting.positionCount_le_prev` | proved | The ratio in Lemma 5.1 is at most k. |
| Corollary 5.2, dual bound | `TopComb.PosetSorting.positionCount_le_next` | proved | The dual ratio is at most n − k. |
| Lemma 5.3, first estimate | `TopComb.PosetSorting.signedGapCount_transfer_factor` | proved | If x ≺ y and F(k, l+2) > 0, then F(k+1, l+1) ≤ (min{t(y), k} + min{k, t*(x)}(t(y) + t*(z)))F(k, l+2). The printed estimate has b(x, y) − 2 in place of the second k. |
| Lemma 5.3, seven-element order | `TopComb.PosetSorting.exists_transfer_interval_counterexample` | proved | For the order generated by x ≺ y, b ≺ y, y ≺ v ≺ z ≺ w and v ≺ u, with k = l = 1, one has F(2, 2) = 2 and F(1, 3) = 1, while the right-hand side of the printed first estimate is F(1, 3). |
| Corollary 5.4 | `TopComb.PosetSorting.signedGapCount_transfer_bounded` | proved | If t(y), t*(x) and t*(z) are at most t, then F(k+1, l+1) ≤ min{k, t}(2t+1)F(k, l+2). |
| Proposition 7.1 | `TopComb.PosetSorting.exists_width_three_not_crossProductTwo` | proved | For every m a poset of width three on m + 6 elements violates (CPC2) at k = 1, l = 2. |
| Proposition 7.1, dual | `TopComb.PosetSorting.exists_width_three_not_crossProductOne` | proved | The reversed orders violate (CPC1) at k = 2, l = 1. |
| Proposition 7.2 | `TopComb.PosetSorting.crossProductVariants_of_generalized` | proved | If the generalized cross-product inequality holds for all triples of distinct marks, then (CPC1) and (CPC2) hold. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PosetSorting.crossProduct_quantitative` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductMain.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.crossProduct_both_strong` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductMain.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.crossProduct_thin_flat` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductMain.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.crossProduct_flat_strict` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductFlatStrict.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.crossProduct_converse` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductConverse.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.exists_width_three_not_generalizedCrossProduct` | [Lean file](../../lib/TopComb/PosetSorting/GeneralizedCrossProduct.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.crossProduct_two_of_three` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductMain.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.crossProduct_half` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductMain.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.Network.degree_af` | [Lean file](../../lib/TopComb/Convex/NetworkAF.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.exists_linearExtension_positions_iff` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductPositions.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.signedGapCount_pos_iff` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductSupport.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.crossProduct_eq_of_zero` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductEquality.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.positionCount_le_prev_factor` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductRatios.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.positionCount_le_next_factor` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductRatios.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.positionCount_le_prev` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductRatios.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.positionCount_le_next` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductRatios.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.signedGapCount_transfer_factor` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductTransfer.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.exists_transfer_interval_counterexample` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductTransferExample.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.signedGapCount_transfer_bounded` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductTransfer.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.exists_width_three_not_crossProductTwo` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductRelabeling.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.exists_width_three_not_crossProductOne` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductRelabeling.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.PosetSorting.crossProductVariants_of_generalized` | [Lean file](../../lib/TopComb/PosetSorting/CrossProductRelabeling.lean) | [Audit](../../lib/Audit/Pak.lean) |

## Differences from the paper

The first estimate of Lemma 5.3 with b(z₁, z₂) − 2 in the second minimum does not hold as printed.
For the seven-element order generated by x ≺ y, b ≺ y, y ≺ v ≺ z ≺ w and v ≺ u with marks x, y, z
and k = l = 1, there are six linear extensions, F(2, 2) = 2, F(1, 3) = 1, b(x, y) = 2 and t(y) = 1,
so the printed bound gives F(2, 2) ≤ F(1, 3). The element moved in front of z₁ in Case 2 of the
proof need not lie in the interval from z₁ to z₂. The count in the proof bounds the displacement by
b(z₁, z₂) − 1, which is at most k under the hypothesis. The formal estimate uses k.

Theorems 1.2 and 1.3 hold as printed and are proved with this estimate. The case (1.1) is also
proved with the coefficient 1/2 + 1/(2n√(kl)), from the bound F(k+1, l+1) ≤ nkF(k, l+2) in place of
the bound 2nk − 2n − k + 2 in the proof of Theorem 5.6.

The quadratic inequality between six adjacent counts is derived from an Alexandrov–Fenchel
inequality for mixed degrees of networks of difference constraints, proved in the library by
induction on faces. The paper uses mixed volumes of polytopes and cites the Alexandrov–Fenchel
inequality and Favard's inequality.

Flatness in Theorem 1.3 is proved in both readings: with the mark counted among its comparable
elements, as in Section 4.1, and without it.

The marks in Theorems 1.2, 1.3 and 1.4 need not be distinct. The family in Theorem 1.6 and
Proposition 7.1 adds a chain above one six-element poset; the family in the paper varies k and l.


## Not formalized

- Theorems 5.5 and 5.6 and the lemmas and propositions of Section 6 in their printed form. The
  formal proof of Theorem 1.2 uses its own ratio bounds.
- Corollary 7.3 for posets of width two, which rests on a theorem of an earlier paper of the
  authors, and Propositions 7.4 and 7.5 on the sharpness of Corollary 5.2 and Theorem 1.4.
- The mixed volume statements of Sections 2 and 3, among them Propositions 3.3 and 3.4, and the
  final remarks.

## Sources consulted

- arXiv:2306.09240v1 (full text)
