# Proof of the Erdős-Szemerédi sunflower conjecture

Matija Bucić, Fankang He, Hyunwoo Lee, *Proof of the Erdős-Szemerédi sunflower conjecture*, arXiv
preprint (2026).

Source: arXiv:2610.26686 — https://arxiv.org/abs/2610.26686

Formalized in this collection; the authors of the paper were not involved.

For every k ≥ 3 there is a number c < 2 such that a family of subsets of a set with n ≥ k - 1
elements that contains no sunflower of k sets has at most c^n members. This was conjectured by Erdős
and Szemerédi. The proof uses a bound for sets of words over an alphabet with D letters that contain
no sunflower of k words. Both theorems of the paper, the statement of the abstract, the transfer
from words to sets, and the consequence for colorings of the subsets of a set.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Abstract | `TopComb.exists_card_le_pow_of_sunflowerFree` | proved | For every k ≥ 3 there is c < 2 such that for all n ≥ k - 1 every family of subsets of a set with n elements without a sunflower of k sets has at most c^n members. |
| Theorem 1 | `TopComb.card_le_of_sunflowerFree` | proved | For k ≥ 3 a family of subsets of a set with n elements without a sunflower of k sets has at most 3(2 - 1/(16k³))^n members. |
| Theorem 2 | `TopComb.card_le_of_wordSunflowerFree` | proved | For k ≥ 3 a set of words of length n over an alphabet with D letters without a sunflower of k words has at most (C D^(1 - 1/(k - 1)))^n elements, where C = (2k)^(2/(k - 1)). |
| Lemma 3 | `TopComb.PolynomialMethod.card_le_finrank_of_diagonal` | proved | If a function of several variables is diagonal on a finite set V, and it is a sum of functions that lie in the same finite-dimensional space as functions of one of the variables other than the first, then V has at most as many elements as the dimension of the space. |
| Proposition 7 | `TopComb.card_le_of_forall_wordSunflowerFree` | proved | Let D ≥ 2 and 0 < C < D, and suppose that for all n a set of words of length n over D letters without a sunflower of k words has at most C^n elements. With ρ = C/D, a family of subsets of a set with n elements without a sunflower of k sets has at most (1 + 1/ρ)(1 + ρ^(1/(D - 1)))^n members. |
| Introduction, not all subsets | `TopComb.SunflowerFree.card_add_one_le` | proved | For 1 ≤ k ≤ n + 1 a family of subsets of a set with n elements without a sunflower of k sets has at most 2^n - 1 members. |
| Section 5.1, monochromatic sunflowers | `TopComb.exists_isSunflower_of_coloring` | proved | If the subsets of a set with more than 32k³ log(3c) elements are colored with c colors, then there is a sunflower of k sets of the same color. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_card_le_pow_of_sunflowerFree` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerFreeSubsets.lean) | [Audit](../../lib/Audit/SunflowerFreeSubsets.lean) |
| `TopComb.card_le_of_sunflowerFree` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerFreeSubsets.lean) | [Audit](../../lib/Audit/SunflowerFreeSubsets.lean) |
| `TopComb.card_le_of_wordSunflowerFree` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerFreeWordsPowerSaving.lean) | [Audit](../../lib/Audit/SunflowerFreeSubsets.lean) |
| `TopComb.PolynomialMethod.card_le_finrank_of_diagonal` | [Lean file](../../lib/TopComb/PolynomialMethod/DiagonalOnSubset.lean) | [Audit](../../lib/Audit/SunflowerFreeSubsets.lean) |
| `TopComb.card_le_of_forall_wordSunflowerFree` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerFreeSubsets.lean) | [Audit](../../lib/Audit/SunflowerFreeSubsets.lean) |
| `TopComb.SunflowerFree.card_add_one_le` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerFreeSubsets.lean) | [Audit](../../lib/Audit/SunflowerFreeSubsets.lean) |
| `TopComb.exists_isSunflower_of_coloring` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerFreeSubsets.lean) | [Audit](../../lib/Audit/SunflowerFreeSubsets.lean) |

## Differences from the paper

Theorems 1 and 2 are stated for arbitrary finite sets and alphabets. They include the case n = 0.

Proposition 7 has the condition 0 < C in place of 1 ≤ C.

The proof of Theorem 2 uses a weighted count of monomials in place of a bound of Chernoff type.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- arXiv:2610.26686v1 (full text)
