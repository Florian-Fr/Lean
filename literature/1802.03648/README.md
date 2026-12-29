# Turán, involution and shifting

Gil Kalai, Eran Nevo, *Turán, involution and shifting*, Algebraic Combinatorics 2 (2019), no. 3,
367–378.

Source: arXiv:1802.03648 — https://arxiv.org/abs/1802.03648

Formalized in this collection; the authors of the paper were not involved.

By the theorem of Mantel and Turán a graph with n vertices, in which every set of three vertices
contains an edge, has at least as many edges as the disjoint union T(n) of two cliques with ⌊n/2⌋
and ⌈n/2⌉ vertices. The paper proves two stronger versions. In the first one the edges in a triple
and in its image under an involution of the vertices are counted together. In the second one the
edge set dominates the family B(n) of the pairs ab with a + b ≤ n: the corresponding submatrix of
the compound matrix of a generic matrix has full rank. In the language of algebraic shifting, the
exterior shifting of the graph contains B(n). Theorems 1.1, 1.2, 1.3 and 3.1, Proposition 2.5 and
Claim 4.2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.TuranGraphs.card_edges_ge_of_perm` | proved | A graph with n vertices has at least as many edges as T(n) if, for a permutation τ of the vertices, every triple and its image under τ together contain at least two edges. |
| Theorem 1.3 | `TopComb.TuranGraphs.dominates_thresholdPairs` | proved | If every set of three vertices of a graph on {1, …, n} contains an edge, then its edge set dominates the family of the pairs ab with a + b ≤ n. |
| Theorem 3.1 | `TopComb.TuranGraphs.thresholdPairs_subset_exteriorShifting` | proved | For such a graph and a linear order of the pairs in which smaller sums come first, the exterior shifting contains all pairs ab with a + b ≤ n. |
| Theorem 1.1, Mantel and Turán | `TopComb.TuranGraphs.card_edges_ge_of_triples` | proved | A graph with n vertices, in which every set of three vertices contains an edge, has at least as many edges as T(n). |
| Two graphs | `TopComb.TuranGraphs.card_edges_ge_of_pairs` | proved | If two graphs on the same n vertices together have at least two edges in every triple, then together they have at least twice as many edges as T(n). |
| Section 1, the number of edges | `TopComb.TuranGraphs.card_thresholdPairs` | proved | The family B(n) has as many elements as T(n) has edges. |
| Section 1, domination and cardinality | `TopComb.TuranGraphs.Dominates.card_le` | proved | A family has at least as many elements as each family that it dominates. |
| Subfamilies | `TopComb.TuranGraphs.dominates_of_subset` | proved | A family of sets with k elements dominates each of its subfamilies. |
| Proposition 2.5(i) | `TopComb.TuranGraphs.dominates_star_iff` | proved | For k ≥ 2 a family F of k-subsets of {1, …, n} dominates a k-star if and only if the reduced rational homology of the complex K(F) in dimension k − 2 vanishes. |
| Proposition 2.5(ii) | `TopComb.TuranGraphs.star_dominates_iff` | proved | A k-star dominates a family F of k-subsets of {1, …, n} if and only if the reduced rational homology of K(F) in dimension k − 1 vanishes. |
| Section 2, the rank for a star | `TopComb.TuranGraphs.rank_compoundMatrix_star` | proved | The submatrix with the rows in a k-star and the columns in F has the rank of the boundary operator on the chains of dimension k − 1 of K(F). |
| Section 2.3, the size of the shifting | `TopComb.TuranGraphs.ncard_exteriorShifting` | proved | The exterior shifting of a family with respect to any linear order has as many elements as the family. |
| Section 3, initial segments | `TopComb.TuranGraphs.Dominates.subset_exteriorShifting` | proved | An initial segment of the order that is dominated by a family is contained in the exterior shifting of the family. |
| Claim 4.2 | `TopComb.TuranGraphs.card_edges_le_commonNeighborGraph` | proved | A graph X with m vertices has at most \|E(Y)\| + ⌊m/2⌋ edges, where two different vertices are adjacent in Y if they have a common neighbor in X. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.TuranGraphs.card_edges_ge_of_perm` | [Lean file](../../lib/TopComb/TuranGraphs/Permutations.lean) | [Audit](../../lib/Audit/TuranGraphs.lean) |
| `TopComb.TuranGraphs.dominates_thresholdPairs` | [Lean file](../../lib/TopComb/TuranGraphs/Domination.lean) | [Audit](../../lib/Audit/TuranGraphs.lean) |
| `TopComb.TuranGraphs.thresholdPairs_subset_exteriorShifting` | [Lean file](../../lib/TopComb/TuranGraphs/Domination.lean) | [Audit](../../lib/Audit/TuranGraphs.lean) |
| `TopComb.TuranGraphs.card_edges_ge_of_triples` | [Lean file](../../lib/TopComb/TuranGraphs/Permutations.lean) | [Audit](../../lib/Audit/TuranGraphs.lean) |
| `TopComb.TuranGraphs.card_edges_ge_of_pairs` | [Lean file](../../lib/TopComb/TuranGraphs/Permutations.lean) | [Audit](../../lib/Audit/TuranGraphs.lean) |
| `TopComb.TuranGraphs.card_thresholdPairs` | [Lean file](../../lib/TopComb/TuranGraphs/Domination.lean) | [Audit](../../lib/Audit/TuranGraphs.lean) |
| `TopComb.TuranGraphs.Dominates.card_le` | [Lean file](../../lib/TopComb/TuranGraphs/Domination.lean) | [Audit](../../lib/Audit/TuranGraphs.lean) |
| `TopComb.TuranGraphs.dominates_of_subset` | [Lean file](../../lib/TopComb/TuranGraphs/Domination.lean) | [Audit](../../lib/Audit/TuranGraphs.lean) |
| `TopComb.TuranGraphs.dominates_star_iff` | [Lean file](../../lib/TopComb/TuranGraphs/StarsAndHomology.lean) | [Audit](../../lib/Audit/TuranGraphs.lean) |
| `TopComb.TuranGraphs.star_dominates_iff` | [Lean file](../../lib/TopComb/TuranGraphs/StarsAndHomology.lean) | [Audit](../../lib/Audit/TuranGraphs.lean) |
| `TopComb.TuranGraphs.rank_compoundMatrix_star` | [Lean file](../../lib/TopComb/TuranGraphs/StarsAndHomology.lean) | [Audit](../../lib/Audit/TuranGraphs.lean) |
| `TopComb.TuranGraphs.ncard_exteriorShifting` | [Lean file](../../lib/TopComb/TuranGraphs/Domination.lean) | [Audit](../../lib/Audit/TuranGraphs.lean) |
| `TopComb.TuranGraphs.Dominates.subset_exteriorShifting` | [Lean file](../../lib/TopComb/TuranGraphs/Domination.lean) | [Audit](../../lib/Audit/TuranGraphs.lean) |
| `TopComb.TuranGraphs.card_edges_le_commonNeighborGraph` | [Lean file](../../lib/TopComb/TuranGraphs/Permutations.lean) | [Audit](../../lib/Audit/TuranGraphs.lean) |

## Differences from the paper

Theorem 1.2 is proved for all permutations τ, in the paper τ is an involution. The proof is an
induction that removes two vertices.

Theorem 1.3 is proved by an induction that constructs rational values of the variables for which the
rank is full. The paper uses combinatorial shifting and a comparison with algebraic shifting due to
Murai and Hibi. Theorem 3.1 follows from Theorem 1.3.

Theorem 3.1 holds for every linear order of the pairs in which smaller sums come first. The exterior
shifting is defined by the greedy description in Section 2.

Proposition 2.5(i) is stated for k ≥ 2, so that the dimension k − 2 is not negative.

Claim 4.2 is stated without the assumption that X is triangle-free, which the proof does not use.


## Not formalized

- The auxiliary Lemmas 3.2, 3.3 and 3.4 on combinatorial shifting and Lemma 4.1, which the proofs
  here do not use, and the quoted Lemma 2.9.
- Examples 2.2 and 2.3, and the proof in Section 5 of the case r = 1 of a conjecture on hypergraphs.
- The open problems and conjectures, among them the (3,4)-conjecture of Turán and its versions with
  domination and shifting.

## Sources consulted

- arXiv:1802.03648v1 (full text)
