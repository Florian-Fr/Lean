# A positivity phenomenon in Elser's Gaussian-cluster percolation model

Galen Dorpalen-Barry, Cyrus Hettle, David C. Livingston, Jeremy L. Martin, George D. Nasr, Julianne
Vega, Hays Whitlatch, *A positivity phenomenon in Elser's Gaussian-cluster percolation model*, J.
Combin. Theory Ser. A 179 (2021) 105364.

Source: arXiv:1905.11330 — https://arxiv.org/abs/1905.11330

Formalized in this collection; the authors of the paper were not involved.

A nucleus of a connected graph is a connected subgraph whose vertices cover all edges. The k-th
Elser number is an alternating sum over all nuclei of the k-th power of the number of vertices. For
a connected graph with at least two vertices the number for k = 0 is at most 0, the number for k = 1
is 0, and all numbers for k ≥ 2 are at least 0, as Elser conjectured. For simple graphs the
block-cutpoint tree decides which of the numbers are nonzero. Theorems 1.1, 1.2, 3.4, 5.2, 7.2, 7.5
and 8.1, and Proposition 6.4.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.Elser.signs` | proved | For a finite connected graph with at least two vertices, loops and parallel edges allowed, the Elser number for k = 0 is at most 0, the number for k = 1 is 0, and the numbers for k ≥ 2 are at least 0. |
| Theorem 1.2(a) | `TopComb.Elser.solid_signs` | proved | For a connected graph without loops, without cut vertices and with at least two vertices, the Elser number for k = 0 is negative and the numbers for k ≥ 2 are positive. |
| Theorem 1.2, graph with one vertex | `TopComb.Elser.singleton_value` | proved | All Elser numbers of the graph with one vertex and no edges are equal to 1. |
| Theorem 1.2(b) | `TopComb.Elser.cut_signs` | proved | For a connected graph without loops that has a cut vertex, the number ℓ of blocks with exactly one cut vertex is at least 2, and the k-th Elser number is nonzero if and only if k ≥ ℓ. |
| Theorem 7.5 | `TopComb.Elser.strict_zero` | proved | For a connected graph without loops and with at least two vertices, the Elser number for k = 0 is at most 0, and it is negative if and only if there is no cut vertex. |
| Theorem 3.4 | `TopComb.Elser.euler_formula` | proved | The k-th Elser number is, up to a sign, the sum over all sets U of vertices of the number of surjections from k elements onto U times the alternating sum over the nuclei that contain U. |
| Theorem 5.2 | `TopComb.Elser.deletion_contraction` | proved | For an edge that is not a loop, the alternating sum for a graph and a set U is the sum for the contraction minus the sum for the deletion. |
| Proposition 6.4 | `TopComb.Elser.chi_signs` | proved | For a connected graph with at least two vertices, the alternating sum for U, multiplied by the sign of the parity of the number of edges and vertices, is at most 0 for empty U, is 0 for a set of one vertex, and is at least 0 for all nonempty U. |
| Proof of Theorem 1.2 | `TopComb.Elser.criterion` | proved | For a nonempty set U of vertices in a connected graph without loops, the signed sum for U is positive if and only if U meets every component that is left after the deletion of any one vertex. |
| Theorem 7.2 | `TopComb.Elser.ear_decomposition` | proved | For every spanning tree of a connected graph with at least three vertices, without loops and without cut vertices, there is an ear decomposition in which every ear has exactly one edge outside the tree. |
| Theorem 8.1 | `TopComb.Elser.monotonicity` | proved | For a connected graph and an edge that is not a loop, the k-th Elser number is at least the sum of the k-th Elser numbers of the contraction and the deletion. |
| Theorem 8.1, case k = 0 | `TopComb.Elser.monotonicity_zero` | proved | For k = 0 there is equality. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Elser.signs` | [Lean file](../../lib/TopComb/Elser/Signs.lean) | [Audit](../../lib/Audit/Elser.lean) |
| `TopComb.Elser.solid_signs` | [Lean file](../../lib/TopComb/Elser/Signs.lean) | [Audit](../../lib/Audit/Elser.lean) |
| `TopComb.Elser.singleton_value` | [Lean file](../../lib/TopComb/Elser/Main.lean) | [Audit](../../lib/Audit/Elser.lean) |
| `TopComb.Elser.cut_signs` | [Lean file](../../lib/TopComb/Elser/Strict.lean) | [Audit](../../lib/Audit/Elser.lean) |
| `TopComb.Elser.strict_zero` | [Lean file](../../lib/TopComb/Elser/Marking.lean) | [Audit](../../lib/Audit/Elser.lean) |
| `TopComb.Elser.euler_formula` | [Lean file](../../lib/TopComb/Elser/Euler.lean) | [Audit](../../lib/Audit/Elser.lean) |
| `TopComb.Elser.deletion_contraction` | [Lean file](../../lib/TopComb/Elser/Euler.lean) | [Audit](../../lib/Audit/Elser.lean) |
| `TopComb.Elser.chi_signs` | [Lean file](../../lib/TopComb/Elser/Main.lean) | [Audit](../../lib/Audit/Elser.lean) |
| `TopComb.Elser.criterion` | [Lean file](../../lib/TopComb/Elser/Criterion.lean) | [Audit](../../lib/Audit/Elser.lean) |
| `TopComb.Elser.ear_decomposition` | [Lean file](../../lib/TopComb/Elser/Decomposition.lean) | [Audit](../../lib/Audit/Elser.lean) |
| `TopComb.Elser.monotonicity` | [Lean file](../../lib/TopComb/Elser/Recursion.lean) | [Audit](../../lib/Audit/Elser.lean) |
| `TopComb.Elser.monotonicity_zero` | [Lean file](../../lib/TopComb/Elser/Recursion.lean) | [Audit](../../lib/Audit/Elser.lean) |

## Differences from the paper

The proof of the signs is different. The paper reduces the graph to trees by deletions and
contractions of edges and counts the deletions. The formal proof adds the vertices of U one by one.
Each new vertex x adds the sum for the graph without x in which the neighbors of x are added to U.

The proof of Theorem 1.2 is different too. The paper uses ear decompositions, tree minors, joins of
complexes and a condition on the blocks. The formal proof uses the criterion that U meets every
component after the deletion of any one vertex, and chooses one vertex from each leaf block.

Theorems 1.2(a) and 7.5 are formalized for graphs with at least two vertices, as in Theorem 1.1. All
Elser numbers of the graph with one vertex are 1, which is a separate theorem.

The nucleus complexes are not constructed as simplicial complexes. Their reduced Euler
characteristic is defined as the alternating sum over the nuclei that contain U, with the complement
of the edge set of a nucleus as its face. For two vertices this counts the two largest faces
separately, as in the paper.

Graphs have finitely many labelled edges. Loops and parallel edges are allowed. The theorems that
the paper states for simple graphs are formalized for graphs without loops.

Theorem 5.2 and Theorem 8.1 are formalized also for edges whose deletion disconnects the graph.

Theorem 7.2 is proved with an ear decomposition that has the largest possible number of edges,
instead of an algorithm. A path is a minimal set of edges that connects two different vertices.


## Not formalized

- Corollary 3.6: a graph with a loop has only Elser numbers 0, and identifying parallel edges does
  not change the Elser numbers.
- Corollary 4.2, the formula for the Elser numbers of a tree with n vertices and ℓ leaves.
- The auxiliary Propositions 2.2, 3.1, 3.5, 4.1, 5.1, 6.2, 7.1, 7.4, 7.6, 7.7 and 7.8 as separate
  statements, among them the reduction of a graph to tree minors.
- The examples, the derivation of the percolation model, and the results and conjectures on the
  homology of nucleus complexes in Section 9.

## Sources consulted

- arXiv:1905.11330v6 (full text)
