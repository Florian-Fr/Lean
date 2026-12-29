# Forbidden hypermatrices imply general bounds on induced forbidden subposet problems

Abhishek Methuku, Dömötör Pálvölgyi, *Forbidden hypermatrices imply general bounds on induced
forbidden subposet problems*, arXiv (2014).

Source: arXiv:1408.4093 — https://arxiv.org/abs/1408.4093

Formalized in this collection; the authors of the paper were not involved.

For every finite poset P there is a constant C such that every family of subsets of an n-element set
without an induced copy of P has at most C times the middle binomial coefficient of n many members.
This was a conjecture of Katona, and of Lu and Milans. The proof connects the problem with matrices
with entries 0 and 1 in higher dimensions that avoid a permutation pattern. The paper also gives a
new proof of the theorem of Klazar and Marcus on such matrices. Theorem 1, Lemma 2, Theorem 3,
Corollary 1.13 and Observation 1.15, with the double count of Section 2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.ForbiddenHypermatrices.induced_bound` | proved | For every finite poset P there is a constant C such that for all n every family of subsets of an n-element set without an induced copy of P has at most C · binom(n, ⌊n/2⌋) members. |
| Lemma 2 | `TopComb.ForbiddenHypermatrices.lemma_two` | proved | Let P be the intersection of d ≥ 1 linear orders. There is a permutation pattern in dimension d as follows: if every matrix of side length n without the pattern has at most K · n^(d−1) entries 1, for all n, then every family without an induced copy of P has at most 2^d · K · binom(n, ⌊n/2⌋) members. |
| Lemma 2, given pattern | `TopComb.ForbiddenHypermatrices.transfer` | proved | The same bound for every pattern that represents the poset. |
| Theorem 3 | `TopComb.ForbiddenHypermatrices.klazar_marcus` | proved | For every permutation pattern in dimension d ≥ 1 there is a constant C such that every matrix with entries 0 and 1 of side length n without the pattern has at most C · n^(d−1) entries 1. |
| Corollary 1.13 | `TopComb.ForbiddenHypermatrices.CubeBound.rectangle` | proved-weaker | For a permutation pattern, a bound K · n^(d−1) for all cubical matrices without the pattern gives for other side lengths the bound K times the product of all side lengths except the shortest one. |
| Observation 1.15 | `TopComb.ForbiddenHypermatrices.realization` | proved | Linear orders whose intersection is the poset give a permutation pattern that represents the poset. |
| Observation 1.15, existence of the linear orders | `TopComb.ForbiddenHypermatrices.orders_realize` | proved | The order of a poset is the intersection of linear orders, one for each element. |
| Section 2, proof of Claim 2.2 | `TopComb.ForbiddenHypermatrices.avoid_grid` | proved | If a family has no induced copy of P, then the matrix of the prefix unions of an ordered partition that belong to the family does not contain the pattern of P. |
| Section 2, lower count | `TopComb.ForbiddenHypermatrices.count_lower` | proved | A lower bound for the number of pairs of an ordered partition and a member of the family that is a prefix union of it. |
| Section 2, upper count | `TopComb.ForbiddenHypermatrices.count_upper` | proved | An upper bound for the number of these pairs from a bound for matrices without the pattern. |
| Section 2, bound before the shift | `TopComb.ForbiddenHypermatrices.shifted_bound` | proved | With d + 1 linear orders the number of members times binom(2d, d) is at most (d + 1) · K times the middle binomial coefficient of n + 2d. |
| Section 3, thin blocks | `TopComb.ForbiddenHypermatrices.thin_bound` | proved | A block all of whose projections have few points has at most half of s^(d−1) entries, for the side length s of the proof. |
| Section 3, wide blocks | `TopComb.ForbiddenHypermatrices.count_wide` | proved | A bound for the number of blocks whose projection along a given axis contains the projected pattern. |
| Section 3, induction | `TopComb.ForbiddenHypermatrices.recurrence` | proved | The bound for the number of entries 1 by the number of nonempty blocks and the number of wide blocks. |
| Section 3, in place of the Loomis–Whitney inequality | `TopComb.ForbiddenHypermatrices.spread` | proved | A large set of integer points with small projections along the axes has many different projections to the span of these axes. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ForbiddenHypermatrices.induced_bound` | [Lean file](../../lib/TopComb/ForbiddenHypermatrices/Posets.lean) | [Audit](../../lib/Audit/ForbiddenHypermatrices.lean) |
| `TopComb.ForbiddenHypermatrices.lemma_two` | [Lean file](../../lib/TopComb/ForbiddenHypermatrices/Posets.lean) | [Audit](../../lib/Audit/ForbiddenHypermatrices.lean) |
| `TopComb.ForbiddenHypermatrices.transfer` | [Lean file](../../lib/TopComb/ForbiddenHypermatrices/Transfer.lean) | [Audit](../../lib/Audit/ForbiddenHypermatrices.lean) |
| `TopComb.ForbiddenHypermatrices.klazar_marcus` | [Lean file](../../lib/TopComb/ForbiddenHypermatrices/KlazarMarcus.lean) | [Audit](../../lib/Audit/ForbiddenHypermatrices.lean) |
| `TopComb.ForbiddenHypermatrices.CubeBound.rectangle` | [Lean file](../../lib/TopComb/ForbiddenHypermatrices/Rectangle.lean) | [Audit](../../lib/Audit/ForbiddenHypermatrices.lean) |
| `TopComb.ForbiddenHypermatrices.realization` | [Lean file](../../lib/TopComb/ForbiddenHypermatrices/Posets.lean) | [Audit](../../lib/Audit/ForbiddenHypermatrices.lean) |
| `TopComb.ForbiddenHypermatrices.orders_realize` | [Lean file](../../lib/TopComb/ForbiddenHypermatrices/Posets.lean) | [Audit](../../lib/Audit/ForbiddenHypermatrices.lean) |
| `TopComb.ForbiddenHypermatrices.avoid_grid` | [Lean file](../../lib/TopComb/ForbiddenHypermatrices/Prefixes.lean) | [Audit](../../lib/Audit/ForbiddenHypermatrices.lean) |
| `TopComb.ForbiddenHypermatrices.count_lower` | [Lean file](../../lib/TopComb/ForbiddenHypermatrices/Count.lean) | [Audit](../../lib/Audit/ForbiddenHypermatrices.lean) |
| `TopComb.ForbiddenHypermatrices.count_upper` | [Lean file](../../lib/TopComb/ForbiddenHypermatrices/Transfer.lean) | [Audit](../../lib/Audit/ForbiddenHypermatrices.lean) |
| `TopComb.ForbiddenHypermatrices.shifted_bound` | [Lean file](../../lib/TopComb/ForbiddenHypermatrices/Transfer.lean) | [Audit](../../lib/Audit/ForbiddenHypermatrices.lean) |
| `TopComb.ForbiddenHypermatrices.thin_bound` | [Lean file](../../lib/TopComb/ForbiddenHypermatrices/Thin.lean) | [Audit](../../lib/Audit/ForbiddenHypermatrices.lean) |
| `TopComb.ForbiddenHypermatrices.count_wide` | [Lean file](../../lib/TopComb/ForbiddenHypermatrices/Recurrence.lean) | [Audit](../../lib/Audit/ForbiddenHypermatrices.lean) |
| `TopComb.ForbiddenHypermatrices.recurrence` | [Lean file](../../lib/TopComb/ForbiddenHypermatrices/Recurrence.lean) | [Audit](../../lib/Audit/ForbiddenHypermatrices.lean) |
| `TopComb.ForbiddenHypermatrices.spread` | [Lean file](../../lib/TopComb/ForbiddenHypermatrices/Thin.lean) | [Audit](../../lib/Audit/ForbiddenHypermatrices.lean) |

## Differences from the paper

The number d of linear orders in Lemma 2 can be larger than the dimension of the poset. For Theorem
1 one linear order for each element of the poset is used, where the paper uses the dimension.

In Lemma 2 the bound for matrices is assumed for all side lengths n, as in Corollary 1.13 of the
paper.

A bound for the points in thin blocks replaces the inequality of Loomis and Whitney. It removes
entries in short lines one axis after the other.

For the upper count the formal proof sums over all possible shortest parts of the partition. The
paper bounds the product of the part sizes for every partition separately.

The factor 2^d follows from an inequality for binomial coefficients. The paper uses the formula of
Stirling.

Corollary 1.13 is formalized for permutation hypermatrices, and the paper states it for all
forbidden hypermatrices. It is proved by removing a slice with the fewest entries. The paper
averages over submatrices.

In Section 3 the side length n is replaced by a power of the block length. The paper assumes for
simplicity that n is divisible by the block length.


## Not formalized

- The bound of order 1.48^d · K times the middle binomial coefficient after the proof of Lemma 2.
- Claim 1.12 on the monotonicity of the extremal numbers of matrices in its general form.
- The bounds with the constants 16 and 6 for the diamond poset in Section 4.
- The conjectures in Section 4 and the results of other authors in the survey of Section 1.

## Sources consulted

- arXiv:1408.4093v2 (full text)
