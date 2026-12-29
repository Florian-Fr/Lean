# Upper bounds for sunflower-free sets

Eric Naslund, William F. Sawin, *Upper bounds for sunflower-free sets*, Forum of Mathematics, Sigma
5 (2017), e15 (2016).

Source: arXiv:1606.09575 — https://arxiv.org/abs/1606.09575

Formalized in this collection; the authors of the paper were not involved.

A family of subsets of a set with n elements that contains no sunflower of three sets has at most
(3/2^{2/3})^{n(1+o(1))} members. A similar bound holds for sets of words over an alphabet with D
letters. Both proofs estimate the slice rank of a function of three variables. Theorems 3, 5 and 8,
Lemma 6 and the statements of the abstract.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3 | `TopComb.card_le_of_sunflowerFree_three` | proved | A family of subsets of a set with n elements without a sunflower of three sets has at most 3(n + 1) Σ_{k ≤ n/3} C(n, k) members. |
| Theorem 3, the capacity | `TopComb.sunflowerCapacity_three_le` | proved | The upper limit of the n-th roots of the largest sizes of such families is at most 3/2^{2/3}. |
| Abstract, the factor 3n | `TopComb.card_le_of_sunflowerFree_three'` | proved | For n ≥ 1 the bound 3n Σ_{k ≤ n/3} C(n, k) holds as well. |
| Abstract, the binomial sum | `TopComb.sum_choose_third_le` | proved | The sum of the binomial coefficients C(n, k) with k ≤ n/3 is at most (3/2^{2/3})^n. |
| Section 2, sets of the same size | `TopComb.card_le_of_sunflowerFree_of_card_eq` | proved | A family of sets of the same size without a sunflower of three sets has at most 3 Σ_{k ≤ n/3} C(n, k) members. |
| Theorem 5 | `TopComb.card_le_of_wordSunflowerFree_zmod` | proved | For D ≥ 3 a sunflower-free subset of (ℤ/D)^n has at most (3/2^{2/3} · (D - 1)^{2/3})^n elements. |
| Theorem 5, finite abelian groups | `TopComb.card_le_of_wordSunflowerFree_three` | proved | The same bound for words over a finite abelian group with D elements. |
| Lemma 6 | `TopComb.SliceRank.sliceRank_eq_card` | proved | A function on A^k, k ≥ 2, that is nonzero exactly on the diagonal has slice rank \|A\|. |
| Theorem 8 | `TopComb.sunflowerCapacity_three_le_sqrt` | proved | The capacity for sunflowers of three sets is at most √(1 + C), where C is the capset capacity. |
| Theorem 8, finite form | `TopComb.card_le_one_add_capsetCapacity_pow` | proved | A family of subsets of a set with 2n elements without a sunflower of three sets has at most (1 + C)^n members. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.card_le_of_sunflowerFree_three` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerFreeFamilies.lean) | [Audit](../../lib/Audit/SunflowerFreeSets.lean) |
| `TopComb.sunflowerCapacity_three_le` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerFreeFamilies.lean) | [Audit](../../lib/Audit/SunflowerFreeSets.lean) |
| `TopComb.card_le_of_sunflowerFree_three'` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerFreeFamilies.lean) | [Audit](../../lib/Audit/SunflowerFreeSets.lean) |
| `TopComb.sum_choose_third_le` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerFreeFamilies.lean) | [Audit](../../lib/Audit/SunflowerFreeSets.lean) |
| `TopComb.card_le_of_sunflowerFree_of_card_eq` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerFreeFamilies.lean) | [Audit](../../lib/Audit/SunflowerFreeSets.lean) |
| `TopComb.card_le_of_wordSunflowerFree_zmod` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerFreeWords.lean) | [Audit](../../lib/Audit/SunflowerFreeSets.lean) |
| `TopComb.card_le_of_wordSunflowerFree_three` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerFreeWords.lean) | [Audit](../../lib/Audit/SunflowerFreeSets.lean) |
| `TopComb.SliceRank.sliceRank_eq_card` | [Lean file](../../lib/TopComb/TensorRank/SliceRank.lean) | [Audit](../../lib/Audit/SunflowerFreeSets.lean) |
| `TopComb.sunflowerCapacity_three_le_sqrt` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerFreeFamilies.lean) | [Audit](../../lib/Audit/SunflowerFreeSets.lean) |
| `TopComb.card_le_one_add_capsetCapacity_pow` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerFreeFamilies.lean) | [Audit](../../lib/Audit/SunflowerFreeSets.lean) |

## Differences from the paper

The lemma of Tao is proved for functions of any number k ≥ 2 of variables.

The bound with the factor 3n in the abstract is proved for n ≥ 1; for n = 0 the family that consists
of the empty set has one member.

Theorem 5 is proved for every finite abelian group as alphabet.


## Not formalized

- The remark on multicolored versions.
- The bound of Ellenberg and Gijswijt for the capset capacity and the lower bounds, which are
  quoted.

## Sources consulted

- arXiv:1606.09575v1 (full text)
