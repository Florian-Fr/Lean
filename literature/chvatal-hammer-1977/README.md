# Aggregation of inequalities in integer programming

Václav Chvátal, Peter L. Hammer, *Aggregation of inequalities in integer programming*, Studies in
Integer Programming, Annals of Discrete Mathematics 1, 145–162 (1977).

Formalized in this collection; the authors of the paper were not involved.

A graph is a threshold graph, that is, its independent sets are given by one linear inequality, if
and only if it has no induced 2K₂, P₄ or C₄. The least number t(G) of threshold graphs that cover
the edges of a graph G with n vertices is at most n − α(G), with equality for graphs without
triangles. Pseudothreshold graphs have a similar characterization. Theorem 1 (the equivalence of (i)
and (ii)), Corollary 1A, Theorems 2 and 3, Corollary 3A and the bound (3.4) by a chromatic number.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, (i) and (ii) | `TopComb.isThresholdGraph_iff_forbidden` | proved | A finite graph is a threshold graph if and only if it has no induced subgraph isomorphic to 2K₂, P₄ or C₄. In the definition of Lean the independent sets S are given by ∑_{v ∈ S} w_v ≤ t with nonnegative real w_v. |
| Definition of threshold graphs | `TopComb.isThresholdGraph_iff_exists_inequality` | proved | The definition of the paper with arbitrary real coefficients: G is a threshold graph if and only if the characteristic vectors of its independent sets are the 0/1 solutions of one linear inequality. |
| Theorem 1 and Corollary 1A | `TopComb.isThresholdGraph_tfae` | proved | Equivalent: threshold graph; positive integer weights; weights that decide adjacency of pairs; nested neighborhoods, which is Corollary 1A; every nonempty set of vertices has a vertex that is isolated or dominating in the induced subgraph. The last condition stands for (iii) of Theorem 1, where the vertices are ordered such that each vertex is adjacent to all or to none of the earlier ones. |
| Theorem 2, one inequality | `TopComb.exists_inequality_iff_isThresholdGraph` | proved | For a 0/1 matrix A there is one linear inequality with the 0/1 solutions of Ax ≤ (1, …, 1) if and only if the graph G(A) of the pairs of columns with a common 1 is a threshold graph. |
| Theorem 2, several inequalities | `TopComb.hasThresholdCover_iff_exists_inequalities` | proved | The edges of G are covered by k threshold graphs on its vertices, contained in G, if and only if the independent sets of G are the 0/1 solutions of k linear inequalities. For G = G(A) these are the 0/1 solutions of Ax ≤ (1, …, 1). |
| Theorem 3, upper bound | `TopComb.thresholdDim_add_indepNum_le` | proved | t(G) ≤ n − α(G), for every finite graph. |
| Theorem 3, graphs without triangles | `TopComb.thresholdDim_add_indepNum_eq` | proved | t(G) = n − α(G) for a graph without triangles. |
| Corollary 3A | `TopComb.exists_lt_thresholdDim` | proved | For every ε > 0 there is a graph with n > 0 vertices and t(G) > (1 − ε)n. |
| Section 3, inequality (3.4) | `TopComb.chromaticNumber_conflictGraph_le` | proved | χ(G*) ≤ t(G) for the graph G* on the edges of G in which two edges ab and cd are adjacent if ac and bd are not edges, that is, if the four vertices span 2K₂, P₄ or C₄. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.isThresholdGraph_iff_forbidden` | [Lean file](../../lib/TopComb/Combinatorics/ThresholdGraph.lean) | [Audit](../../lib/Audit/ThresholdGraphs.lean) |
| `TopComb.isThresholdGraph_iff_exists_inequality` | [Lean file](../../lib/TopComb/Combinatorics/ThresholdGraph.lean) | [Audit](../../lib/Audit/ThresholdGraphs.lean) |
| `TopComb.isThresholdGraph_tfae` | [Lean file](../../lib/TopComb/Combinatorics/ThresholdGraph.lean) | [Audit](../../lib/Audit/ThresholdGraphs.lean) |
| `TopComb.exists_inequality_iff_isThresholdGraph` | [Lean file](../../lib/TopComb/Combinatorics/ThresholdGraph.lean) | [Audit](../../lib/Audit/ThresholdGraphs.lean) |
| `TopComb.hasThresholdCover_iff_exists_inequalities` | [Lean file](../../lib/TopComb/Combinatorics/ThresholdGraph.lean) | [Audit](../../lib/Audit/ThresholdGraphs.lean) |
| `TopComb.thresholdDim_add_indepNum_le` | [Lean file](../../lib/TopComb/Combinatorics/ThresholdGraph.lean) | [Audit](../../lib/Audit/ThresholdGraphs.lean) |
| `TopComb.thresholdDim_add_indepNum_eq` | [Lean file](../../lib/TopComb/Combinatorics/ThresholdGraph.lean) | [Audit](../../lib/Audit/ThresholdGraphs.lean) |
| `TopComb.exists_lt_thresholdDim` | [Lean file](../../lib/TopComb/Combinatorics/ThresholdGraph.lean) | [Audit](../../lib/Audit/ThresholdGraphs.lean) |
| `TopComb.chromaticNumber_conflictGraph_le` | [Lean file](../../lib/TopComb/Combinatorics/ThresholdGraph.lean) | [Audit](../../lib/Audit/ThresholdGraphs.lean) |

## Differences from the paper

The threshold dimension t(G) of a graph without edges is 0.

Graphs without triangles and with small independence number are obtained from iterated graphs of
Mycielski with weights (TopComb.exists_cliqueFree_three_indepNum_lt), not from the probabilistic
theorem of Erdős.


## Not formalized

- Condition (iii) of Theorem 1 as an ordering of the vertices with a partition, and the algorithms
  of the paper.
- Corollaries 1B, 1C and 1D: the partition into a clique and an independent set with nested
  neighborhoods, the complement of a threshold graph, and 2-assumable switching functions.
- Corollary 3B: computing t(G) is NP-hard.
- Theorem 4, the characterization of pseudothreshold graphs, with the algorithm of Section 4.

## Sources consulted

- Technical report STAN-CS-75-518, Computer Science Department, Stanford University, August 1975 (27
  numbered pages; read in full). The numbers are those of the report.
- Studies in Integer Programming, Annals of Discrete Mathematics 1 (1977), 145–162 (the printed
  chapter was not compared)
