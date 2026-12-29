# Envy-free cake division without assuming the players prefer nonempty pieces

Frédéric Meunier, Shira Zerbib, *Envy-free cake division without assuming the players prefer
nonempty pieces*, arXiv (2018).

Source: arXiv:1804.00449 — https://arxiv.org/abs/1804.00449

Formalized in this collection; the authors of the paper were not involved.

If the number n of players is a prime number or 4 and the preferences are closed, there is an
envy-free division of the cake into connected pieces, although the players may prefer empty pieces.
The combinatorial part is a theorem of Sperner type for symmetric triangulations and labelings.
Theorems 1 and 2 and Proposition 1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.SegmentDivision.exists_isEnvyFree_of_prime_or_eq_four` | proved | If n is a prime number or 4, there is an envy-free division for n players whose preference functions satisfy the closed preferences assumption and the full division assumption. |
| Theorem 1 for prime powers | `TopComb.SegmentDivision.exists_isEnvyFree_of_isPrimePow` | proved | The same for prime powers, from the theorem of Avvakumov and Karasev. |
| Theorem 2 | `TopComb.FairDivision.SymmetricSperner.exists_distinct_labels_of_prime` | proved | For a prime number n, a nice triangulation of the simplex with n vertices and a nice labeling with nonempty proper subsets there is a simplex with n vertices for which distinct labels can be picked. |
| Proposition 1 | `TopComb.FairDivision.SymmetricSperner.exists_distinct_labels_of_four` | proved | The corresponding statement for n = 4, under the conditions of the paper on the triangulation and on the labels. |
| Lemma 1 | `TopComb.FairDivision.sum_sign_mul_det` | proved | The signed sum of the determinants of vector labels that respect the faces of the simplex. |
| Proof of Theorem 2, comparison | `TopComb.FairDivision.SymmetricSperner.labelDet_sub_labelDet` | proved | For two nice labelings with vectors the signed sums of the determinants differ by a multiple of n. |
| Proof of Theorem 2, boundary | `TopComb.FairDivision.SymmetricSperner.sum_increasingFacets_eq_mul` | proved | For nice triangulations the n facets of the simplex have the same contribution to the boundary sum. |
| An example of preferences | `TopComb.SegmentDivision.isCakePreference_longest` | proved | The preference for the longest pieces satisfies the assumptions. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.SegmentDivision.exists_isEnvyFree_of_prime_or_eq_four` | [Lean file](../../lib/TopComb/SegmentDivision/CakePreferences.lean) | [Audit](../../lib/Audit/CakePreferencesPieces.lean) |
| `TopComb.SegmentDivision.exists_isEnvyFree_of_isPrimePow` | [Lean file](../../lib/TopComb/SegmentDivision/CakePreferences.lean) | [Audit](../../lib/Audit/CakePreferencesPieces.lean) |
| `TopComb.FairDivision.SymmetricSperner.exists_distinct_labels_of_prime` | [Lean file](../../lib/TopComb/FairDivision/SymmetricSperner.lean) | [Audit](../../lib/Audit/CakePreferencesPieces.lean) |
| `TopComb.FairDivision.SymmetricSperner.exists_distinct_labels_of_four` | [Lean file](../../lib/TopComb/FairDivision/SymmetricSperner.lean) | [Audit](../../lib/Audit/CakePreferencesPieces.lean) |
| `TopComb.FairDivision.sum_sign_mul_det` | [Lean file](../../lib/TopComb/FairDivision/Bapat.lean) | [Audit](../../lib/Audit/CakePreferencesPieces.lean) |
| `TopComb.FairDivision.SymmetricSperner.labelDet_sub_labelDet` | [Lean file](../../lib/TopComb/FairDivision/SymmetricSperner.lean) | [Audit](../../lib/Audit/CakePreferencesPieces.lean) |
| `TopComb.FairDivision.SymmetricSperner.sum_increasingFacets_eq_mul` | [Lean file](../../lib/TopComb/FairDivision/SymmetricBoundary.lean) | [Audit](../../lib/Audit/CakePreferencesPieces.lean) |
| `TopComb.SegmentDivision.isCakePreference_longest` | [Lean file](../../lib/TopComb/SegmentDivision/CakePreferences.lean) | [Audit](../../lib/Audit/CakePreferencesPieces.lean) |

## Differences from the paper

Theorem 1 is derived from the theorem of Avvakumov and Karasev for prime powers that is in the
library, and not from Theorem 2 and Proposition 1.

In the proof of Theorem 2 a prism operator for determinants replaces the triangulation of the region
between the simplex and a smaller copy, and the computation is made in ℤ/n.

The condition that each player is happy with at least one piece of every division is written out.


## Not formalized

- The figures, the remarks on other values of n, and the construction of nice triangulations of
  small mesh (Lemma 5), which is used in the paper to derive Theorem 1.

## Sources consulted

- arXiv:1804.00449v2 (full text)
