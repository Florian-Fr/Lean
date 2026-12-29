# A counterexample to the Alon-Saks-Seymour conjecture and related problems

Hao Huang, Benny Sudakov, *A counterexample to the Alon-Saks-Seymour conjecture and related
problems*, Combinatorica 32 (2012), 205-219 (2010).

Source: arXiv:1002.4687 — https://arxiv.org/abs/1002.4687

Formalized in this collection; the authors of the paper were not involved.

There are graphs whose chromatic number is at least a constant times the 6/5-th power of the least
number of complete bipartite graphs that partition the edges. This answers a question of Alon, Saks
and Seymour. The construction gives bounds for coverings of the edges and for a problem in
communication complexity. The theorem on chromatic numbers and biclique partitions, the bound for
t-biclique coverings of complete graphs, the answer to the question on t-biclique coverings of all
graphs, and the lower bound for the problem of a clique and an independent set.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.BicliquePartition.exists_rpow_bicliquePartitionNumber_le` | proved | There is c > 0 such that for every n ≥ 1 the graph G with vertex set [n]^7 has chromatic number at least c bp(G)^(6/5), where bp(G) is the least number of complete bipartite graphs that partition the edges. The chromatic number is at least n^6/3. |
| Conjecture 1.1 | `TopComb.BicliquePartition.exists_bicliquePartitionNumber_add_one_lt` | proved | There is a finite graph G with chromatic number larger than bp(G) + 1. |
| Proposition 2.1 | `TopComb.BicliquePartition.indepNum_comparisonGraph_le` | proved | The independence number of the graph on [n]^7 is at most 3n. |
| Proposition 2.3 | `TopComb.BicliquePartition.bicliquePartitionNumber_comparisonGraph_le` | proved | The edges of the graph on [n]^7 can be partitioned into 30n^5 complete bipartite graphs. |
| Proposition 3.1 | `TopComb.BicliquePartition.card_le_of_isBicliqueCovering` | proved | If d complete bipartite graphs cover every edge of the complete graph with k vertices at least once and at most t times, then k is at most 1 plus the sum of 2^(s-1) C(d,s) for s = 1, …, t. |
| Section 3, order of the bound | `TopComb.BicliquePartition.eventually_mul_le_bicliqueCoverNumber_pow` | proved | For t ≥ 1 and c < t!/2^(t-1) the least size d of such a covering satisfies ck ≤ d^t for all large k. |
| Theorem of Graham and Pollak | `TopComb.BicliquePartition.card_le_bicliquePartitionNumber_add_one` | proved | The edges of the complete graph with k vertices cannot be partitioned into fewer than k - 1 complete bipartite graphs. |
| Question 3.2 | `TopComb.BicliquePartition.exists_bicliqueCoverNumber_lt` | proved | For no t ≥ 1 is there c > 0 such that the t-biclique covering number of every finite graph is at least c times the t-th root of the chromatic number. |
| Claim 3.3 | `TopComb.BicliquePartition.indepNum_orPower_le` | proved | The independence number of the OR product of t copies of a finite graph is at most the t-th power of the independence number of the graph. |
| Corollary 3.4 | `TopComb.BicliquePartition.pow_le_chromaticNumber_orPower` | proved | The chromatic number of the OR product of t copies of the graph on [n]^7 is at least (n^6/3)^t. |
| Claim 3.5 | `TopComb.BicliquePartition.bicliqueCoverNumber_orPower_le` | proved | The t-biclique covering number of the OR product of t copies of a finite graph G is at most t bp(G). |
| Claim 3.6 | `TopComb.BicliquePartition.exists_bicliqueCoverNumber_orPower_le` | proved | For t ≥ 1 there is c such that the t-biclique covering number of the OR product of t copies of the graph on [n]^7 is at most c times the power 5/(6t) of its chromatic number. |
| Theorem 4.1 | `TopComb.BicliquePartition.exists_logb_le_cliqueIndepComplexity` | proved | There is a constant K such that for every n ≥ 1 there is a graph with m = 30n^5 vertices for which the nondeterministic communication complexity N^0 of the problem of a clique and an independent set is at least (6/5) log₂ m - K. |
| Section 4, theorem of Alon and Haviv | `TopComb.BicliquePartition.IsBicliquePartition.exists_chromaticNumber_le` | proved | If the edges of a graph G are partitioned into complete bipartite graphs with indices in a finite set, then there is a graph Γ on this set such that the chromatic number of G is at most C^0(Γ), the least number of rectangles that cover the entries 0 in the problem of a clique and an independent set. Hence it is at most 2 to the power N^0(Γ). |
| Claim 4.2 | `TopComb.BicliquePartition.exists_bicliqueCoverNumber_two_le` | proved | For every finite graph Γ there is a graph H with a 2-biclique covering of size \|V(Γ)\| and with chromatic number at least C^0(Γ), so that twice the chromatic number is larger than 2 to the power N^0(Γ). This is the bound that the proof in the paper gives; the printed bound is 2 to the power N^0(Γ). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.BicliquePartition.exists_rpow_bicliquePartitionNumber_le` | [Lean file](../../lib/TopComb/Combinatorics/AlonSaksSeymour.lean) | [Audit](../../lib/Audit/AlonSaksSeymour.lean) |
| `TopComb.BicliquePartition.exists_bicliquePartitionNumber_add_one_lt` | [Lean file](../../lib/TopComb/Combinatorics/AlonSaksSeymour.lean) | [Audit](../../lib/Audit/AlonSaksSeymour.lean) |
| `TopComb.BicliquePartition.indepNum_comparisonGraph_le` | [Lean file](../../lib/TopComb/Combinatorics/AlonSaksSeymour.lean) | [Audit](../../lib/Audit/AlonSaksSeymour.lean) |
| `TopComb.BicliquePartition.bicliquePartitionNumber_comparisonGraph_le` | [Lean file](../../lib/TopComb/Combinatorics/AlonSaksSeymour.lean) | [Audit](../../lib/Audit/AlonSaksSeymour.lean) |
| `TopComb.BicliquePartition.card_le_of_isBicliqueCovering` | [Lean file](../../lib/TopComb/Combinatorics/BicliqueCoverings.lean) | [Audit](../../lib/Audit/AlonSaksSeymour.lean) |
| `TopComb.BicliquePartition.eventually_mul_le_bicliqueCoverNumber_pow` | [Lean file](../../lib/TopComb/Combinatorics/BicliqueCoverings.lean) | [Audit](../../lib/Audit/AlonSaksSeymour.lean) |
| `TopComb.BicliquePartition.card_le_bicliquePartitionNumber_add_one` | [Lean file](../../lib/TopComb/Combinatorics/BicliqueCoverings.lean) | [Audit](../../lib/Audit/AlonSaksSeymour.lean) |
| `TopComb.BicliquePartition.exists_bicliqueCoverNumber_lt` | [Lean file](../../lib/TopComb/Combinatorics/AlonSaksSeymour.lean) | [Audit](../../lib/Audit/AlonSaksSeymour.lean) |
| `TopComb.BicliquePartition.indepNum_orPower_le` | [Lean file](../../lib/TopComb/Combinatorics/AlonSaksSeymour.lean) | [Audit](../../lib/Audit/AlonSaksSeymour.lean) |
| `TopComb.BicliquePartition.pow_le_chromaticNumber_orPower` | [Lean file](../../lib/TopComb/Combinatorics/AlonSaksSeymour.lean) | [Audit](../../lib/Audit/AlonSaksSeymour.lean) |
| `TopComb.BicliquePartition.bicliqueCoverNumber_orPower_le` | [Lean file](../../lib/TopComb/Combinatorics/AlonSaksSeymour.lean) | [Audit](../../lib/Audit/AlonSaksSeymour.lean) |
| `TopComb.BicliquePartition.exists_bicliqueCoverNumber_orPower_le` | [Lean file](../../lib/TopComb/Combinatorics/AlonSaksSeymour.lean) | [Audit](../../lib/Audit/AlonSaksSeymour.lean) |
| `TopComb.BicliquePartition.exists_logb_le_cliqueIndepComplexity` | [Lean file](../../lib/TopComb/Combinatorics/CliqueIndependentSet.lean) | [Audit](../../lib/Audit/AlonSaksSeymour.lean) |
| `TopComb.BicliquePartition.IsBicliquePartition.exists_chromaticNumber_le` | [Lean file](../../lib/TopComb/Combinatorics/CliqueIndependentSet.lean) | [Audit](../../lib/Audit/AlonSaksSeymour.lean) |
| `TopComb.BicliquePartition.exists_bicliqueCoverNumber_two_le` | [Lean file](../../lib/TopComb/Combinatorics/CliqueIndependentSet.lean) | [Audit](../../lib/Audit/AlonSaksSeymour.lean) |

## Differences from the paper

The constants of Section 2 are explicit: the independence number is at most 3n and the partition has
30n^5 parts.

The proof of Proposition 3.1 uses linear forms, a variant of the argument with matrices of rank one.

Claim 4.2 is stated with the covering number C^0. The paper has the lower bound 2^(N^0) for the
chromatic number, where N^0 is the logarithm of C^0 rounded up, and the proof gives C^0.


## Not formalized

- The equivalence of Alon between t-neighborly families of standard boxes and t-biclique coverings
  of complete graphs, and the upper bound of Yannakakis for the deterministic complexity, which the
  paper cites.
- The statement on the complexity N^1 in Section 4, and the problems of Section 5.

## Sources consulted

- arXiv:1002.4687v1 (full text)
