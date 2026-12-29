# Star clusters in independence complexes of graphs

Jonathan Ariel Barmak, *Star clusters in independence complexes of graphs*, Advances in Mathematics
241 (2013), 33–57.

Source: arXiv:1007.0418 — https://arxiv.org/abs/1007.0418

Formalized in this collection; the authors of the paper were not involved.

The star cluster of a simplex, the union of the stars of its vertices, is contractible in every
clique complex. It follows that the independence complex of a triangle-free graph is homotopy
equivalent to a suspension, that the independence complex of a claw-free graph of dimension d is ⌊(d
- 2)/2⌋-connected, and that the chromatic number of a graph exceeds the strong category of its
independence complex. The three theorems of the introduction (Theorems 3.4 and 5.5 and Corollary
6.3) and most of the other results of Sections 3 to 7.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Lemma 3.2 | `TopComb.contractibleSpace_starCluster` | proved | In a clique complex the star cluster of every simplex is contractible. |
| Theorem 3.4 | `TopComb.exists_homotopyEquiv_suspension` | proved | If some vertex of a graph lies in no triangle, then the independence complex is homotopy equivalent to the suspension of a subcomplex. |
| Theorem 3.4, triangle-free graphs | `TopComb.exists_homotopyEquiv_suspension_of_cliqueFree` | proved | The independence complex of a finite triangle-free graph with at least one vertex is homotopy equivalent to a suspension. |
| Theorem 3.5 | `TopComb.nonempty_homotopyEquiv_suspension_neighborFinset` | proved | If v is not isolated and lies in no triangle, then the independence complex is homotopy equivalent to the suspension of the intersection of the star of v and the star cluster of the set of neighbors of v. |
| Corollary 3.6 | `TopComb.free_singularHomology_one_indepComplex` | proved | The first integral homology group of the independence complex of a finite triangle-free graph is free abelian. |
| Theorem 3.7 (Jonsson) | `TopComb.exists_bipartite_homotopyEquiv_suspension` | proved | For every finite complex there is a finite bipartite graph whose independence complex is homotopy equivalent to the suspension of the complex. |
| Corollary 3.8 | `TopComb.tfae_homotopyEquiv_indepComplex` | proved | The homotopy types of the independence complexes of bipartite graphs, of triangle-free graphs and of graphs with a vertex in no triangle are the homotopy types of the suspensions of finite complexes. |
| Remark 4.2 | `TopComb.contractibleSpace_indepComplex_of_forall_exists_adj` | proved | If the vertices v_0, ..., v_n have pairwise distance at least 3 and every choice of neighbors w_i of v_i contains two adjacent vertices, then the independence complex is contractible. |
| Theorem 4.8 (Csorba) | `TopComb.nonempty_homotopyEquiv_edgeSubdivision` | proved | The subdivision of every edge of a graph with at least one edge changes the independence complex into the suspension of its Alexander dual, up to homotopy equivalence. |
| Proposition 4.9 (Csorba) | `TopComb.nonempty_homotopyEquiv_subdivideFour` | proved | The subdivision of one edge into four parts suspends the independence complex, up to homotopy equivalence. |
| Theorem 4.11 | `TopComb.nonempty_homotopyEquiv_indepComplex_kneserGraph_two` | proved | The independence complex of the Kneser graph of the pairs in a set with k + 4 elements is homotopy equivalent to a wedge of binom(k+3, 3) spheres of dimension 2. |
| Proposition 4.16 | `TopComb.contractibleSpace_orderComplex_of_chain` | proved | If a finite chain of a poset intersects every maximal chain, then the order complex of the poset is contractible. |
| Theorem 5.5 | `TopComb.connGE_indepComplex_of_clawFree` | proved | If the independence complex of a claw-free graph has dimension d, then it is ⌊(d - 2)/2⌋-connected. |
| Corollary 5.6 | `TopComb.exists_support_homology_of_clawFree` | proved | For every claw-free graph there is an integer n such that the reduced homology of the independence complex vanishes outside the degrees ⌊n/2⌋, ..., n. |
| Remark 5.8 | `TopComb.not_isIndContained_lineGraph` | proved | Line graphs are claw-free. |
| Corollary 5.10 | `TopComb.connGE_graphMatchingComplex` | proved | A matching complex of dimension d is ⌊(d - 2)/2⌋-connected. |
| Corollary 5.10, homology | `TopComb.exists_support_homology_graphMatchingComplex` | proved | For every matching complex there is an integer n such that the reduced homology vanishes outside the degrees ⌊n/2⌋, ..., n. |
| Corollary 5.11 | `TopComb.connGE_stirlingGraph` | proved | The Stirling complex Stir_n is ⌊(n - 4)/2⌋-connected. |
| Proposition 5.13 | `TopComb.isConnBelow_indepComplex_of_forall_insert_mem` | proved | If every independent set with at most r vertices can be extended to some vertex of a fixed independent set, then the independence complex is (r - 1)-connected. |
| Corollary 5.14 | `TopComb.connGE_indepComplex_of_edist` | proved | If the vertices in S have pairwise distance at least 3, then the independence complex is (\|S\| - 2)-connected. |
| Corollary 5.15 | `TopComb.connGE_indepComplex_of_diam` | proved | The independence complex of a connected graph with diameter n is ⌊n/3 - 1⌋-connected. |
| Strong category zero | `TopComb.strongCategory_eq_zero_iff` | proved | The strong category of a space is 0 if and only if the space is contractible. |
| Theorem 6.2 | `TopComb.strongCategory_indepComplex_le_chromaticNumber_neighborSet` | proved | The strong category of the independence complex is at most the chromatic number of the subgraph induced on the neighbors of any vertex. |
| Corollary 6.3 | `TopComb.strongCategory_indepComplex_add_one_le_chromaticNumber` | proved | The chromatic number of a finite graph with at least one vertex is at least the strong category of its independence complex plus one. |
| Proposition 7.2 | `TopComb.nonempty_homotopyEquiv_graphSuspension` | proved | The independence complex of the suspension S(G, H) of a graph G over a subgraph H is homotopy equivalent to the suspension of the independence complex of G. |
| Theorem 7.5 | `TopComb.exists_homotopyEquiv_iterSuspension_of_maxDegree_le_three` | proved | For every finite complex there is a graph with maximum degree at most 3 whose independence complex is homotopy equivalent to an iterated suspension of the complex. |
| Proposition 7.6 | `TopComb.connGE_indepComplex_of_degree_le` | proved | If every vertex has at most m neighbors and the independence complex has dimension d, then the independence complex is ⌊d/m - 1⌋-connected. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.contractibleSpace_starCluster` | [Lean file](../../lib/TopComb/StarClusters/Basic.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.exists_homotopyEquiv_suspension` | [Lean file](../../lib/TopComb/StarClusters/Basic.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.exists_homotopyEquiv_suspension_of_cliqueFree` | [Lean file](../../lib/TopComb/StarClusters/Basic.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.nonempty_homotopyEquiv_suspension_neighborFinset` | [Lean file](../../lib/TopComb/StarClusters/Basic.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.free_singularHomology_one_indepComplex` | [Lean file](../../lib/TopComb/StarClusters/Examples.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.exists_bipartite_homotopyEquiv_suspension` | [Lean file](../../lib/TopComb/StarClusters/Basic.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.tfae_homotopyEquiv_indepComplex` | [Lean file](../../lib/TopComb/StarClusters/Basic.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.contractibleSpace_indepComplex_of_forall_exists_adj` | [Lean file](../../lib/TopComb/StarClusters/Basic.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.nonempty_homotopyEquiv_edgeSubdivision` | [Lean file](../../lib/TopComb/StarClusters/GraphSuspension.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.nonempty_homotopyEquiv_subdivideFour` | [Lean file](../../lib/TopComb/StarClusters/GraphSuspension.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.nonempty_homotopyEquiv_indepComplex_kneserGraph_two` | [Lean file](../../lib/TopComb/StarClusters/Examples.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.contractibleSpace_orderComplex_of_chain` | [Lean file](../../lib/TopComb/StarClusters/Basic.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.connGE_indepComplex_of_clawFree` | [Lean file](../../lib/TopComb/StarClusters/Connectivity.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.exists_support_homology_of_clawFree` | [Lean file](../../lib/TopComb/StarClusters/Connectivity.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.not_isIndContained_lineGraph` | [Lean file](../../lib/TopComb/StarClusters/Connectivity.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.connGE_graphMatchingComplex` | [Lean file](../../lib/TopComb/StarClusters/Connectivity.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.exists_support_homology_graphMatchingComplex` | [Lean file](../../lib/TopComb/StarClusters/Connectivity.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.connGE_stirlingGraph` | [Lean file](../../lib/TopComb/StarClusters/Connectivity.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.isConnBelow_indepComplex_of_forall_insert_mem` | [Lean file](../../lib/TopComb/StarClusters/Connectivity.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.connGE_indepComplex_of_edist` | [Lean file](../../lib/TopComb/StarClusters/Connectivity.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.connGE_indepComplex_of_diam` | [Lean file](../../lib/TopComb/StarClusters/Connectivity.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.strongCategory_eq_zero_iff` | [Lean file](../../lib/TopComb/StarClusters/StrongCategory.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.strongCategory_indepComplex_le_chromaticNumber_neighborSet` | [Lean file](../../lib/TopComb/StarClusters/StrongCategory.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.strongCategory_indepComplex_add_one_le_chromaticNumber` | [Lean file](../../lib/TopComb/StarClusters/StrongCategory.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.nonempty_homotopyEquiv_graphSuspension` | [Lean file](../../lib/TopComb/StarClusters/GraphSuspension.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.exists_homotopyEquiv_iterSuspension_of_maxDegree_le_three` | [Lean file](../../lib/TopComb/StarClusters/GraphSuspension.lean) | [Audit](../../lib/Audit/StarClusters.lean) |
| `TopComb.connGE_indepComplex_of_degree_le` | [Lean file](../../lib/TopComb/StarClusters/Connectivity.lean) | [Audit](../../lib/Audit/StarClusters.lean) |

## Differences from the paper

The results on triangle-free and bipartite graphs in Theorem 3.4 and Corollary 3.8 and the bound of
Corollary 6.3 are stated for graphs with at least one vertex. For the graph without vertices the
independence complex is empty; it is not a suspension, and its strong category is infinite.

The suspension of the empty complex is the complex S⁰ with two points.

Many of the results are proved without the assumption that the graph is finite.

Theorem 7.5 is proved with a graph that extends G by four edges and three vertices in the place of
S(G, H) for the path H with two edges.


## Not formalized

- Theorem 7.3 of Skwarski on planar graphs and Corollary 6.6, by which the strong category of the
  independence complex of a planar graph is at most 3.
- Proposition 7.4 on graphs with maximum degree at most 2 and Corollary 7.7 on complexes that need
  graphs with large degree.
- Theorem 4.5 of Ehrenborg and Hetyei on forests, Remark 4.6 and Proposition 4.7 on triangle-free
  graphs without induced paths of length 4, and Lemma 4.12, Proposition 4.13 and Corollary 4.14 on
  square grids.
- Proposition 5.12 on matching complexes of dimension n that are not ⌊n/2⌋-connected.
- Theorem 4.3 of Kozlov on cycles, Lemma 4.4 of Engström and Theorem 4.10 of Dowker are in other
  modules of the library and are not part of this list. Theorems 5.2 and 5.4 are quoted in the paper
  from the literature.

## Sources consulted

- arXiv:1007.0418v1 (full text)
