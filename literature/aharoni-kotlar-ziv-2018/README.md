# Uniqueness of the extreme cases in theorems of Drisko and Erdős–Ginzburg–Ziv

R. Aharoni, D. Kotlar, R. Ziv, *Uniqueness of the extreme cases in theorems of Drisko and
Erdős–Ginzburg–Ziv*, European Journal of Combinatorics 67, 222–229 (2018).

Source: arXiv:1511.05775 — https://arxiv.org/abs/1511.05775

Formalized in this collection; the authors of the paper were not involved.

Characterizes 2n − 2 matchings of size n in a bipartite graph without a rainbow matching of size n,
and the extremal sequences for the Erdős–Ginzburg–Ziv theorem. Theorems 1.2, 1.4, 1.6 and 5.1 and
Example 1.3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.4 | `TopComb.exists_cycle_of_not_exists_rainbowMatching` | proved | For n ≥ 2, if 2n − 2 matchings of size n in a bipartite graph have no rainbow matching of size n, then n − 1 of them are equal to one, and the others to the other of the two perfect matchings of a cycle of length 2n. |
| Example 1.3 | `TopComb.not_exists_rainbowMatching_of_cycle` | proved | These families have no rainbow matching of size n. |
| Theorem 1.6 | `TopComb.exists_rainbowMatching_of_sum` | proved | A rainbow matching of size a exists if the sums of \|M_i\| + 1 − a over all sets of m + 1 − a matchings are at least a. |
| Theorem 1.6, matchings ordered by size | `TopComb.exists_rainbowMatching_of_monotone` | proved | The printed form with \|M_1\| ≤ … ≤ \|M_m\|. |
| Theorem 1.2 (Aharoni and Berger) | `TopComb.exists_rainbowMatching_of_card` | proved | At least 2n − 1 matchings of size at least n have a rainbow matching of size n. |
| Theorem 5.1 | `TopComb.forall_sum_ne_zero_iff` | proved | A sequence of 2n − 2 elements of ℤ/n, n ≥ 2, has no n terms with sum 0 if and only if n − 1 terms are x, the others are y, and y − x is a unit. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_cycle_of_not_exists_rainbowMatching` | [Lean file](../../lib/TopComb/Combinatorics/RainbowMatchingExtremal.lean) | [Audit](../../lib/Audit/RainbowMatchingExtremal.lean) |
| `TopComb.not_exists_rainbowMatching_of_cycle` | [Lean file](../../lib/TopComb/Combinatorics/RainbowMatchingExtremal.lean) | [Audit](../../lib/Audit/RainbowMatchingExtremal.lean) |
| `TopComb.exists_rainbowMatching_of_sum` | [Lean file](../../lib/TopComb/Combinatorics/RainbowMatching.lean) | [Audit](../../lib/Audit/RainbowMatching.lean) |
| `TopComb.exists_rainbowMatching_of_monotone` | [Lean file](../../lib/TopComb/Combinatorics/RainbowMatching.lean) | [Audit](../../lib/Audit/RainbowMatching.lean) |
| `TopComb.exists_rainbowMatching_of_card` | [Lean file](../../lib/TopComb/Combinatorics/RainbowMatching.lean) | [Audit](../../lib/Audit/RainbowMatching.lean) |
| `TopComb.forall_sum_ne_zero_iff` | [Lean file](../../lib/TopComb/Combinatorics/RainbowMatchingExtremal.lean) | [Audit](../../lib/Audit/RainbowMatchingExtremal.lean) |

## Differences from the paper

The proof of Theorem 1.4 in Lean augments a matching directly and does not use networks.

Theorem 1.6 is stated for a ≥ 1.


## Not formalized

- The statements on networks: Theorem 2.1, Corollary 2.2 and Theorem 3.3 (regimented paths).
- The form of Theorem 1.4 for matrices.

## Sources consulted

- https://arxiv.org/abs/1511.05775 (v1, full text)
