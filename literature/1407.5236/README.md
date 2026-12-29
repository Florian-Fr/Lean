# A relative of Hadwiger's conjecture

Katherine Edwards, Dong Yeap Kang, Jaehoon Kim, Sang-il Oum, Paul Seymour, *A relative of Hadwiger's
conjecture*, SIAM Journal on Discrete Mathematics 29 (2015), 2385–2388 (2014).

Source: arXiv:1407.5236 — https://arxiv.org/abs/1407.5236

Formalized in this collection; the authors of the paper were not involved.

If the complete graph with t + 1 vertices is not a minor of a finite simple graph, then the vertices
can be partitioned into t sets such that the graphs induced on these sets have maximum degree at
most a function of t. With t - 1 sets there is no such bound. Theorems 1.2, 1.3 and 2.2–2.4, with
the explicit bound 4^t for the degrees.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.DefectiveColoring.exists_coloring_ncard_le` | proved | If the complete graph with t + 1 vertices is not a minor of a finite graph, then the vertices can be partitioned into t sets such that every vertex has at most 4^t neighbors in its own set. |
| Theorem 1.3 | `TopComb.DefectiveColoring.exists_graph_forall_coloring` | proved | For all s and all t ≥ 1 there is a finite graph without the complete graph with t + 1 vertices as a minor, such that for every partition of the vertices into t - 1 sets some vertex has more than s neighbors in its own set. |
| Theorem 2.4 | `TopComb.DefectiveColoring.exists_coloring_ncard_lt` | proved | The partition of Theorem 1.2 with fewer than s neighbors, where s > r(2r - t + 2) and r > t/2 bounds the ratio of the numbers of edges and vertices of the graphs without this minor. |
| Theorem 2.3 | `TopComb.DefectiveColoring.exists_ncard_neighborSet_lt` | proved | A nonempty graph without this minor has a vertex with fewer than t neighbors or two adjacent vertices with fewer than s neighbors each. |
| Theorem 2.2 | `TopComb.DefectiveColoring.ncard_edgeSet_induce_compl_add_ncard_le` | proved | For a set A of pairwise nonadjacent vertices with at least t neighbors each, the number of edges outside of A plus the number of elements of A is at most r times the number of the other vertices. |
| Linear number of edges | `TopComb.DefectiveColoring.two_mul_ncard_edgeSet_le` | proved | A graph with n vertices without the complete graph with t + 1 vertices as a minor has at most 2^(t - 1) n edges. |
| Bound for the ratio | `TopComb.DefectiveColoring.hasEdgeBound_two_pow` | proved | The number 2^(t - 1) is a bound for the ratio of the numbers of edges and vertices. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.DefectiveColoring.exists_coloring_ncard_le` | [Lean file](../../lib/TopComb/DefectiveColoring/Partition.lean) | [Audit](../../lib/Audit/DefectiveColoring.lean) |
| `TopComb.DefectiveColoring.exists_graph_forall_coloring` | [Lean file](../../lib/TopComb/DefectiveColoring/Sharpness.lean) | [Audit](../../lib/Audit/DefectiveColoring.lean) |
| `TopComb.DefectiveColoring.exists_coloring_ncard_lt` | [Lean file](../../lib/TopComb/DefectiveColoring/Partition.lean) | [Audit](../../lib/Audit/DefectiveColoring.lean) |
| `TopComb.DefectiveColoring.exists_ncard_neighborSet_lt` | [Lean file](../../lib/TopComb/DefectiveColoring/Partition.lean) | [Audit](../../lib/Audit/DefectiveColoring.lean) |
| `TopComb.DefectiveColoring.ncard_edgeSet_induce_compl_add_ncard_le` | [Lean file](../../lib/TopComb/DefectiveColoring/CompleteMinors.lean) | [Audit](../../lib/Audit/DefectiveColoring.lean) |
| `TopComb.DefectiveColoring.two_mul_ncard_edgeSet_le` | [Lean file](../../lib/TopComb/DefectiveColoring/CompleteMinors.lean) | [Audit](../../lib/Audit/DefectiveColoring.lean) |
| `TopComb.DefectiveColoring.hasEdgeBound_two_pow` | [Lean file](../../lib/TopComb/DefectiveColoring/CompleteMinors.lean) | [Audit](../../lib/Audit/DefectiveColoring.lean) |

## Differences from the paper

The paper takes the bound for the number of edges from the theorem of Kostochka and Thomason. Here
the bound 2^(t - 1) n is proved by the contraction of edges. The bound for the degrees is therefore
4^t.

Theorems 2.2–2.4 are formalized for every number r that bounds the ratio of the numbers of edges and
vertices of the graphs without the minor. So they also apply to the values of r in the paper.

The partition is given by a map from the vertices to a set with t elements.


## Not formalized

- Theorem 2.1 of the paper, the theorem of Kostochka and Thomason, is quoted there and is not
  formalized.
- The version for graphs without a subdivision of the complete graph, which the paper mentions
  without a detailed proof, is not formalized.
- Section 3 on partitions into graphs with bounded components, which rests on quoted theorems, is
  not formalized.

## Sources consulted

- arXiv:1407.5236v3 (full text)
