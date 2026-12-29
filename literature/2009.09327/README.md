# Note on Sunflowers

Tolson Bell, Suchakree Chueluecha, Lutz Warnke, *Note on Sunflowers*, Discrete Mathematics 344
(2021).

Source: arXiv:2009.09327 — https://arxiv.org/abs/2009.09327

Formalized in this collection; the authors of the paper were not involved.

A sunflower with p petals consists of p sets whose pairwise intersections are identical. There is a
constant C such that every family of at least (C p log k)^k distinct sets with k elements contains a
sunflower with p petals, for all p, k ≥ 2. The proof is a variant of the arguments of Alweiss,
Lovett, Wu and Zhang, of Rao and of Tao. Theorem 1 and Lemma 2 with explicit constants, the
extension to k = 1, and the case of Theorem 3 that the proof uses.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.exists_sunflowerNumber_le_log_pow` | proved | There is a constant C ≥ 4 such that Sun(p, k) ≤ (C p log k)^k for all integers p, k ≥ 2. |
| Theorem 1, explicit constant and k = 1 | `TopComb.sunflowerNumber_le_log_pow` | proved | The constant C = 256 suffices, with the natural logarithm. For k = 1 the bound is p. |
| Theorem 1, for one family | `TopComb.exists_isSunflower_of_log_bound` | proved | A family of more than (128 p log k)^k distinct sets with k elements contains a sunflower with p petals. |
| Section 1, the number Sun(p, k) | `TopComb.isLeast_sunflowerNumber` | proved | For p ≥ 2 and k ≥ 1 there is a smallest number s such that every family of at least s distinct sets with k elements contains a sunflower with p petals. |
| Lemma 2 | `TopComb.exists_matching_of_spread_log` | proved | Let r = 128 p log k with p, k ≥ 2. An r-spread family of at least r^k sets with k elements contains p pairwise disjoint sets. |
| Lemma 2, disjoint random classes | `TopComb.FiniteSample.exists_disjoint_of_hit` | proved | If a random subset of density at most 1/(2p) contains a member of a family of nonempty sets with probability at least 1/2, then the family has p pairwise disjoint members. |
| Theorem 3 for ε = 1/2 and δ = 1/(2p) | `TopComb.FiniteSample.exists_rate_of_spread` | proved | For a family of sets with at most k elements that is spread with r = 128 p log k, a random subset of some density at most 1/(2p) contains a member with probability more than 1/2. |
| Theorem 3, one round | `TopComb.FiniteSample.bernoulliMean_large_fragment_le` | proved | A bound for the expected number of members of a spread family of which many elements are missing after one random sample. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_sunflowerNumber_le_log_pow` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerLogBound.lean) | [Audit](../../lib/Audit/SunflowerLogBound.lean) |
| `TopComb.sunflowerNumber_le_log_pow` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerLogBound.lean) | [Audit](../../lib/Audit/SunflowerLogBound.lean) |
| `TopComb.exists_isSunflower_of_log_bound` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerLogBound.lean) | [Audit](../../lib/Audit/SunflowerLogBound.lean) |
| `TopComb.isLeast_sunflowerNumber` | [Lean file](../../lib/TopComb/Combinatorics/SunflowerLogBound.lean) | [Audit](../../lib/Audit/SunflowerLogBound.lean) |
| `TopComb.exists_matching_of_spread_log` | [Lean file](../../lib/TopComb/Combinatorics/SpreadMatching.lean) | [Audit](../../lib/Audit/SunflowerLogBound.lean) |
| `TopComb.FiniteSample.exists_disjoint_of_hit` | [Lean file](../../lib/TopComb/Combinatorics/SpreadMatching.lean) | [Audit](../../lib/Audit/SunflowerLogBound.lean) |
| `TopComb.FiniteSample.exists_rate_of_spread` | [Lean file](../../lib/TopComb/Combinatorics/SpreadSampling.lean) | [Audit](../../lib/Audit/SunflowerLogBound.lean) |
| `TopComb.FiniteSample.bernoulliMean_large_fragment_le` | [Lean file](../../lib/TopComb/Combinatorics/SpreadEncoding.lean) | [Audit](../../lib/Audit/SunflowerLogBound.lean) |

## Differences from the paper

The paper quotes Theorem 3 from the work of Rao and Tao. The case ε = 1/2, which the proof of Lemma
2 uses, is proved here with an encoding of random samples in rounds.

The step from Lemma 2 to Theorem 1 uses a maximal set that lies in many members of the family. The
paper uses induction on k.

The random partition into 2p classes is replaced by a choice of the class of one element at a time
that does not decrease the expected value. Some elements may stay outside all classes.

The spread condition in Lemma 2 is required only for sets T with at most k elements.


## Not formalized

- Theorem 3 for general ε, which the paper quotes and derives in the appendix from a proof of Rao.
- Lemma 4, which shows that the condition on r in Theorem 3 is best possible up to a constant
  factor.
- The remark at the end of Section 1 on the number of disjoint sets for general δ and ε.

## Sources consulted

- arXiv:2009.09327v2 (full text)
