# Sumsets as unions of sumsets of subsets

Jordan S. Ellenberg, *Sumsets as unions of sumsets of subsets*, Discrete Analysis 2017:14.

Source: arXiv:1612.01929 — https://arxiv.org/abs/1612.01929

Formalized in this collection; the authors of the paper were not involved.

For all subsets S and T of a vector space over a finite field with q elements there are small
subsets S′ of S and T′ of T such that S + T is the union of S′ + T and S + T′. Here small means that
S′ and T′ together have fewer than c^n elements, where n is the dimension and c < q depends only on
q. The theorem of Ellenberg and Gijswijt on sets without three-term arithmetic progressions follows
from the case S = T. All numbered theorems and corollaries, the theorem in the abstract, and the
theorem of Meshulam on spaces of matrices of bounded rank, which the paper cites.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Abstract | `TopComb.PolynomialMethod.exists_add_union_add_eq_lt_pow` | proved | For every finite field with q elements there is c < q such that for all n ≥ 1 all subsets S and T of the n-dimensional space have subsets S′ and T′ with \|S′\| + \|T′\| < c^n and (S′ + T) ∪ (S + T′) = S + T. |
| Theorem 1 | `TopComb.PolynomialMethod.exists_add_union_add_eq` | proved | All subsets S and T of the n-dimensional space have subsets S′ and T′ with (S′ + T) ∪ (S + T′) = S + T, and \|S′\| + \|T′\| is at most three times the number of monomials in n variables of degree at most (q - 1)n/3 with exponents at most q - 1. |
| Introduction, the size of the bound | `TopComb.PolynomialMethod.exists_threeMonomialCount_le` | proved | For q ≥ 2 there is c < q such that the bound of Theorem 1 is at most 3c^n for all n. |
| Corollary 2 | `TopComb.PolynomialMethod.exists_add_self_eq` | proved | Every subset S has a subset S′ with S′ + S = S + S whose size is at most the bound of Theorem 1. |
| Corollary 3 (Ellenberg and Gijswijt) | `TopComb.PolynomialMethod.card_le_of_threeAPFree` | proved | The size of a set without three-term arithmetic progressions is at most the bound of Theorem 1. |
| Corollary 4 | `TopComb.PolynomialMethod.card_le_of_add_eq_add` | proved | If s_i + t_i = s_j + t_k holds only for j = k = i, then the number of the pairs (s_i, t_i) is at most the bound of Theorem 1. |
| Theorem 5 (Meshulam) | `TopComb.exists_lines_isLeadingPosition` | proved | Let all matrices in a linear space of matrices over a field have rank at most r. Then the first nonzero positions of these matrices, in lexicographic order, are contained in at most r rows and columns. |
| Proof of Theorem 5 (König) | `TopComb.exists_lines_and_matching` | proved | For every finite set of positions in a matrix there are rows and columns that contain all of them, and equally many positions of the set in pairwise different rows and columns. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PolynomialMethod.exists_add_union_add_eq_lt_pow` | [Lean file](../../lib/TopComb/PolynomialMethod/SumsetsOfSubsets.lean) | [Audit](../../lib/Audit/SumsetsOfSubsets.lean) |
| `TopComb.PolynomialMethod.exists_add_union_add_eq` | [Lean file](../../lib/TopComb/PolynomialMethod/SumsetsOfSubsets.lean) | [Audit](../../lib/Audit/SumsetsOfSubsets.lean) |
| `TopComb.PolynomialMethod.exists_threeMonomialCount_le` | [Lean file](../../lib/TopComb/PolynomialMethod/SumsetsOfSubsets.lean) | [Audit](../../lib/Audit/SumsetsOfSubsets.lean) |
| `TopComb.PolynomialMethod.exists_add_self_eq` | [Lean file](../../lib/TopComb/PolynomialMethod/SumsetsOfSubsets.lean) | [Audit](../../lib/Audit/SumsetsOfSubsets.lean) |
| `TopComb.PolynomialMethod.card_le_of_threeAPFree` | [Lean file](../../lib/TopComb/PolynomialMethod/SumsetsOfSubsets.lean) | [Audit](../../lib/Audit/SumsetsOfSubsets.lean) |
| `TopComb.PolynomialMethod.card_le_of_add_eq_add` | [Lean file](../../lib/TopComb/PolynomialMethod/SumsetsOfSubsets.lean) | [Audit](../../lib/Audit/SumsetsOfSubsets.lean) |
| `TopComb.exists_lines_isLeadingPosition` | [Lean file](../../lib/TopComb/LinAlg/LeadingEntriesOfBoundedRank.lean) | [Audit](../../lib/Audit/SumsetsOfSubsets.lean) |
| `TopComb.exists_lines_and_matching` | [Lean file](../../lib/TopComb/Combinatorics/MatchingsAndLines.lean) | [Audit](../../lib/Audit/SumsetsOfSubsets.lean) |

## Differences from the paper

The paper bounds the number M(q, n) = 3m by c^n with some c < q. For n = 0 this number is 3, and for
q = 2 and n = 1 it is 3 as well. The formal statement is M(q, n) ≤ 3c^n for all n.

The statement of the abstract has the condition n ≥ 1. For n = 0 and S = T = {0} one of the sets S′
and T′ is not empty.

In Corollary 3 a set has no three-term arithmetic progression if a + c = 2b with a, b, c in the set
implies a = b. This is the property that the proof in the paper uses. In characteristic 2 only sets
with at most one element have it.

Theorem 5 is proved for rectangular matrices. The proof uses a theorem of König and an expansion of
a determinant, and it works over every field.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- arXiv:1612.01929v2 (full text)
