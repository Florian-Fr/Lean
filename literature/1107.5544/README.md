# The size of a hypergraph and its matching number

Hao Huang, Po-Shen Loh, Benny Sudakov, *The size of a hypergraph and its matching number*, arXiv
(2011).

Source: arXiv:1107.5544 — https://arxiv.org/abs/1107.5544

Formalized in this collection; the authors of the paper were not involved.

Erdős conjectured a bound for the number of edges of a k-uniform hypergraph on n vertices that does
not have t pairwise disjoint edges. The paper proves the conjecture for t < n/(3k²). In this range
the hypergraph has at most C(n, k) − C(n−t+1, k) edges. The same bound holds for matchings with one
edge from each of t families. Theorems 1.2 and 3.3, Lemmas 2.1 and 3.1 and Corollary 3.2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.HypergraphMatching.edge_bound` | proved | If k ≥ 1 and t < n/(3k²), then a k-uniform hypergraph on n vertices without t pairwise disjoint edges has at most C(n, k) − C(n−t+1, k) edges. |
| Theorem 3.3 | `TopComb.HypergraphMatching.rainbow` | proved | If k ≥ 1, t < n/(3k²), and each of t families of k-element subsets of an n-element set has more than C(n, k) − C(n−t+1, k) members, then there are pairwise disjoint sets, one from each family. |
| Lemma 3.1 | `TopComb.HypergraphMatching.rainbow_of_binomial` | proved | If the i-th of t families consists of k_i-element subsets of an n-element set and has more than (t−1) C(n−1, k_i−1) members, and the sum of the k_i is at most n, then there are pairwise disjoint sets, one from each family. |
| Corollary 3.2 | `TopComb.HypergraphMatching.matching_of_degrees` | proved | A k-uniform hypergraph on n ≥ kt vertices with t vertices of degree larger than 2(t−1) C(n−2, k−2) has t pairwise disjoint edges. |
| Lemma 2.1 | `TopComb.HypergraphMatching.undo_shift` | proved | If the families obtained by one shift contain pairwise disjoint sets, one from each family, then so do the original families. |
| Lemma 2.1, all shifts from one point | `TopComb.HypergraphMatching.simultaneous` | proved | Several uniform families can be replaced by families of the same sizes that are closed under all shifts from a given point, and pairwise disjoint sets from the new families give pairwise disjoint sets from the original ones. |
| Lemma 3.1, equality case | `TopComb.HypergraphMatching.average` | proved | The case of Lemma 3.1 in which the sum of the k_i is n, proved by a count of permutations. |
| Proof of Theorem 1.2, estimate | `TopComb.HypergraphMatching.degree_estimate` | proved | The bound 3k(t−1)² C(n−2, k−2) ≤ C(n, k) − C(n−t+1, k) for k ≥ 2 and t < n/(3k²). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.HypergraphMatching.edge_bound` | [Lean file](../../lib/TopComb/HypergraphMatching/Bound.lean) | [Audit](../../lib/Audit/HypergraphMatching.lean) |
| `TopComb.HypergraphMatching.rainbow` | [Lean file](../../lib/TopComb/HypergraphMatching/Exact.lean) | [Audit](../../lib/Audit/HypergraphMatching.lean) |
| `TopComb.HypergraphMatching.rainbow_of_binomial` | [Lean file](../../lib/TopComb/HypergraphMatching/Rainbow.lean) | [Audit](../../lib/Audit/HypergraphMatching.lean) |
| `TopComb.HypergraphMatching.matching_of_degrees` | [Lean file](../../lib/TopComb/HypergraphMatching/Bound.lean) | [Audit](../../lib/Audit/HypergraphMatching.lean) |
| `TopComb.HypergraphMatching.undo_shift` | [Lean file](../../lib/TopComb/HypergraphMatching/Shift.lean) | [Audit](../../lib/Audit/HypergraphMatching.lean) |
| `TopComb.HypergraphMatching.simultaneous` | [Lean file](../../lib/TopComb/HypergraphMatching/Shift.lean) | [Audit](../../lib/Audit/HypergraphMatching.lean) |
| `TopComb.HypergraphMatching.average` | [Lean file](../../lib/TopComb/HypergraphMatching/Average.lean) | [Audit](../../lib/Audit/HypergraphMatching.lean) |
| `TopComb.HypergraphMatching.degree_estimate` | [Lean file](../../lib/TopComb/HypergraphMatching/Estimate.lean) | [Audit](../../lib/Audit/HypergraphMatching.lean) |

## Differences from the paper

Theorem 1.2 is derived from Theorem 3.3 with t equal families. The paper proves Theorem 1.2 first
and then adapts the proof.

The lower bound for C(n, k) − C(n−t+1, k) is proved with Pascal's identity. It has the factor 3k in
place of 3k − 1/2.

In the induction for Lemma 3.1 a set with one element may become the empty set. The paper treats
families that contain such a set separately.

For k = 1 the binomial coefficient C(n−2, k−2) in Corollary 3.2 is read as 1 in the formal
statement, and for k_i = 0 the same holds for C(n−1, k_i−1) in Lemma 3.1.


## Not formalized

- Lemma 2.2 as a separate statement. Its argument is a part of the proof of Lemma 3.1.
- The examples that show that the bound is attained.
- The conjectures and the concluding remarks.

## Sources consulted

- arXiv:1107.5544v2 (full text)
