# Bounded VC-dimension implies the Erdős–Rado sunflower conjecture

Gennian Ge, Jian Wang, Zixiang Xu, Xiaochen Zhao, *Bounded VC-dimension implies the Erdős–Rado
sunflower conjecture*, preprint (2026).

Source: arXiv:2609.18995 — https://arxiv.org/abs/2609.18995

Formalized in this collection; the authors of the paper were not involved.

A family of sets with ℓ elements, VC-dimension at most d and more than (50dr)^ℓ members contains an
r-sunflower. This is the statement of the sunflower conjecture of Erdős and Rado for families of
bounded VC-dimension. Theorem 1.1 and the lemmas of its proof.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.card_le_sum_pow_of_sunflowerFree_of_vcDim_le` | proved | A family of sets with at most ℓ elements, VC-dimension at most d and no r-sunflower has at most Σ_{k ≤ ℓ} (50dr)^k members. |
| Theorem 1.1, the bound without a sum | `TopComb.card_lt_two_mul_pow_of_sunflowerFree_of_vcDim_le` | proved | Such a family has less than 2(50dr)^ℓ members. |
| Theorem 1.1, uniform families | `TopComb.exists_isSunflower_of_vcDim_le` | proved | A family of more than (50dr)^ℓ sets with ℓ elements and VC-dimension at most d contains an r-sunflower. |
| Lemma 2.3 | `TopComb.IsSpread.sum_frequency_le` | proved | For a q-spread family of VC-dimension at most d and a set E with m ≥ d elements the frequencies of the elements of E have sum at most d log(em/d)/log(1/q). |
| Lemma 2.4 | `TopComb.IsSpread.sum_frequency_sq_lt` | proved | For q ≤ 1/2 and d ≥ 1 the sum of the squares of the frequencies is less than 49dq. |
| Lemma 2.6 | `TopComb.IsSpread.exists_pairwiseDisjoint` | proved | For q ≤ 1/2 and d ≥ 1 a q-spread family of nonempty sets has more than 1/(49dq) pairwise disjoint members. |
| Lemma 2.7 | `TopComb.exists_isSpread_familyLink` | proved | A family of more than q^{-ℓ} sets with ℓ elements has a q-spread link of a set with less than ℓ elements. |
| Lemma 2.7, the VC-dimension | `TopComb.vcDim_familyLink_le` | proved | The VC-dimension of a link is at most the VC-dimension of the family. |
| A form of the theorem of Turán | `TopComb.sq_card_le_cliqueNum_mul` | proved | For a graph with n vertices, e edges and clique number ω, n² ≤ ω(n² - 2e). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.card_le_sum_pow_of_sunflowerFree_of_vcDim_le` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerBoundedVCDimension.lean) | [Audit](../../lib/Audit/SunflowersBoundedVCDimension.lean) |
| `TopComb.card_lt_two_mul_pow_of_sunflowerFree_of_vcDim_le` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerBoundedVCDimension.lean) | [Audit](../../lib/Audit/SunflowersBoundedVCDimension.lean) |
| `TopComb.exists_isSunflower_of_vcDim_le` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerBoundedVCDimension.lean) | [Audit](../../lib/Audit/SunflowersBoundedVCDimension.lean) |
| `TopComb.IsSpread.sum_frequency_le` | [Lean file](../../lib/TopComb/Combinatorics/SpreadFamilies.lean) | [Audit](../../lib/Audit/SunflowersBoundedVCDimension.lean) |
| `TopComb.IsSpread.sum_frequency_sq_lt` | [Lean file](../../lib/TopComb/Combinatorics/SpreadFamilies.lean) | [Audit](../../lib/Audit/SunflowersBoundedVCDimension.lean) |
| `TopComb.IsSpread.exists_pairwiseDisjoint` | [Lean file](../../lib/TopComb/Combinatorics/SpreadFamilies.lean) | [Audit](../../lib/Audit/SunflowersBoundedVCDimension.lean) |
| `TopComb.exists_isSpread_familyLink` | [Lean file](../../lib/TopComb/Combinatorics/SpreadFamilies.lean) | [Audit](../../lib/Audit/SunflowersBoundedVCDimension.lean) |
| `TopComb.vcDim_familyLink_le` | [Lean file](../../lib/TopComb/Combinatorics/SpreadFamilies.lean) | [Audit](../../lib/Audit/SunflowersBoundedVCDimension.lean) |
| `TopComb.sq_card_le_cliqueNum_mul` | [Lean file](../../lib/TopComb/Combinatorics/SpreadFamilies.lean) | [Audit](../../lib/Audit/SunflowersBoundedVCDimension.lean) |

## Differences from the paper

The theorem is proved for r ≥ 1; the case r = 1 is elementary.

In Lemma 2.3 the convexity of the exponential function takes the place of the entropy of the trace.

The lower bound for the independence number is derived from the theorem of Turán.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- arXiv:2609.18995v1 (full text)
