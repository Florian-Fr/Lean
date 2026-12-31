# Computing projective implicit representations from poset towers

Tamal K. Dey, Florian Russold, *Computing projective implicit representations from poset towers*,
preprint (2025).

Source: arXiv:2505.08755 — https://arxiv.org/abs/2505.08755

Formalized in this collection; the authors of the paper were not involved.

A poset tower is a family of finite simplicial complexes indexed by a finite poset and connected by
arbitrary simplicial maps. Its chain modules are in general not projective. The paper replaces the
segment of the chain complex around one degree by projective modules and graded matrices with the
same homology, a projective implicit representation, and gives an algorithm that builds it from the
lists of simplex generators and edge events. Minimal presentations of the chain modules come from a
filtered graph, second terms of resolutions from its cycles, and the lifts of the boundary maps from
systems on spanning forests. Theorems 22, 24, 37, 45, 51, 54 and 57, Propositions 4, 20, 21, 46, 47,
48 and 50, Remark 19, and the parts of Theorem 25 on the computed matrices, their minimality and the
numbers of their columns. In place of the running times in Theorem 25 there are bounds for counts of
specified operations in a model with unit-cost indexed tables and field operations, from the Hasse
arcs and the lists to the output, including the linear extension, decoding, graph searches, storage
of the sparse matrices, and Reduce by square matrix products at every exponent above the arithmetic
circuit exponent of matrix multiplication. The statements on towers are proved over every field of
characteristic two, Theorem 22 over every field.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 22 | `TopComb.PosetTowers.Correction.isPiRep` | proved | For a chain complex segment of persistence modules over a poset, given projective generators of the right term, partial projective resolutions of the middle and left terms, lifts of the two differentials and a correction term, the two block matrices of (16) form a projective implicit representation of the homology. |
| Remark 19 | `TopComb.PosetTowers.Correction.comparison` | proved | The block segment maps to the given segment, and the induced map of the homology modules is an isomorphism of persistence modules. |
| Equation (15) | `TopComb.PosetTowers.Lifts.correction` | proved | For all lifts of the differentials there is a correction term whose composition with the left presentation is the composition of the two lifts. |
| Proposition 20 | `TopComb.PosetTowers.Lifts.cycleProjection_exact` | proved | The relations of (13) generate the kernel of the projection of the lifted cycles onto the cycles of the segment. |
| Proposition 20, surjectivity | `TopComb.PosetTowers.Lifts.cycleProjection_onto` | proved | Every cycle of the segment is the projection of a lifted cycle. |
| Proposition 21 | `TopComb.PosetTowers.Correction.homology_exact` | proved | The block columns of (16) generate the kernel of the projection of the lifted cycles onto the homology, and this projection is surjective. |
| Theorem 22, finite segments | `TopComb.PosetTowers.Segment.exists_piRep` | proved | Every pointwise finite segment over a finite poset has a projective implicit representation with the comparison of Remark 19. |
| Theorem 22 for poset towers | `TopComb.PosetTowers.Tower.representation_spec` | proved | For every poset tower over a finite poset and every degree, the block segment built from the simplicial chain modules is a projective implicit representation of the homology, with the comparison of Remark 19. |
| Proposition 4 | `TopComb.TowerEvents.reconstruct` | proved | The simplices at every grade are recovered from the list of simplex generators and the list of edge events. |
| Proposition 4, uniqueness | `TopComb.TowerEvents.determined` | proved | Two towers with the same lists are isomorphic by label-preserving bijections that commute with all simplicial maps of the towers. |
| Equation (3) | `TopComb.TowerEvents.read_column` | proved | The lists determine the image of every simplex under every map of the tower. |
| Theorem 24 | `TopComb.TowerBases.filtered_graph` | proved | In every degree the chain module has a minimal partial resolution whose generators are the simplex generators and whose presentation matrix is the boundary matrix of a filtered graph with the row of the graveyard vertex removed. |
| Theorems 37 and 45 | `TopComb.TowerBases.scanned_minimum` | proved | The presentation selected by the greedy scan of the candidate relations along the Hasse diagram is a presentation of the chain module with at most as many generators and relations as any projective presentation. |
| Proposition 16, one direction | `TopComb.TowerBases.Minimal.summands` | proved | A partial resolution in which each map is a projective cover has in each of its first three terms at most as many summands as any other partial resolution. |
| Propositions 46 and 47 | `TopComb.ForestResolution.Forest.exact_relRel` | proved | The cycles closed by the edges outside the retained spanning forests generate the kernel of the presentation matrix. |
| Proposition 50 and Theorem 51 | `TopComb.ForestResolution.reduced_minimal` | proved | After the reduction step the partial resolution is minimal through the second term. |
| Proposition 48 | `TopComb.TowerSize.Level.proposition48` | proved | For m ≥ 2 the tower with one vertex over the poset with three layers of m incomparable grades has 3m grades and 2m² Hasse edges, and a minimal resolution of its chain module has m generators, m(m − 1) relations and m(m − 1)² second relations. |
| Proposition 48, input size | `TopComb.TowerEvents.sharp_encoded` | proved | In this example the lists of generators and edge events have m entries, and the number of second relations lies between n t₁/8 and n t₁/2. |
| Theorem 54 | `TopComb.TowerBases.lift_piRep` | proved | Lifts on generators through sections of the augmentations, and lifts on relations and the correction term through solutions of the systems at the birth grades, give a projective implicit representation. |
| Theorem 57 | `TopComb.TowerBases.Leaf.tree_solve` | proved-weaker | Leaf substitution solves every consistent system whose coefficient matrix is the incidence matrix of a forest with the graveyard row deleted, with at most the number of rows plus nine times the number of edges operations. |
| Section 4.3, forest solves | `TopComb.TowerWork.tree_solver` | proved | At each grade one leaf schedule solves all systems on the retained forest with at most 10 g operations each, where g is the number of simplex generators. |
| Theorem 25 (1), (2), (3) and (4), algebraic part | `TopComb.ForestResolution.tower_spec` | proved | In every degree the computed presentation is graphic and minimal, it has at most g t₀ relations, the unreduced second matrix has at most g t₁ columns, the reduced second term is minimal, and the block matrices form a projective implicit representation. |
| Theorem 25 (4) | `TopComb.ForestResolution.piRep_spec` | proved | The block matrices computed from the presentations form a projective implicit representation of the homology of the tower in every degree. |
| Theorem 25 (1) and (2), input size | `TopComb.TowerWork.encoded_columns` | proved | The first matrix has at most n t₀ columns and the unreduced second matrix at most n t₁ columns, where n is the number of simplex generators and edge events. |
| Theorem 25 (1), operation count | `TopComb.TowerWork.presentation_work` | proved-weaker | The visits of the scans in Collapse and Generator and the nonzero entries of the first matrix are at most 6 n t, with n replaced by max(1, n). |
| Theorem 25 (2), operation count | `TopComb.TowerWork.relation_work` | proved-weaker | The operations of the forest systems in RelRel and the nonzero entries of the unreduced second matrix are at most 12 n² t₁. |
| Theorem 25 (4), operation count | `TopComb.TowerWork.assembled` | proved-weaker | The scans and systems of Lift and RelRel and the nonzero entries of the block matrices are at most 40 n² t, with n replaced by max(1, n). |
| Theorem 25 (3), matrix sizes | `TopComb.TowerWork.reduction_power` | proved-weaker | For every ω ≥ 0 the sum over the grades of r^ω, where r is the larger side of the matrix reduced at the grade, is at most n^ω t^(ω+1). |
| Theorem 25 (1), with decoding | `TopComb.TowerAlgorithm.first_matrix` | proved-weaker | For a tower of dimension at most d and every order of the incoming records, the first matrix is minimal with at most n t₀ columns, and decoding the lists, the graph searches and the scan take at most ((d+1)² + 3(d+1) + 36) N t operations, where N = max(1, n). |
| Theorem 25 (2), with decoding | `TopComb.TowerAlgorithm.second_matrix` | proved-weaker | The two matrices form a projective resolution up to the second term with at most n t₀ and n t₁ columns, and the count through RelRel is at most 53 N² t in every dimension. |
| Theorem 25 (3), power charges | `TopComb.TowerAlgorithm.reduced_matrix` | proved-weaker | For every ω ≥ 2, with a charge of r^ω for the reduction of a matrix of side r, the minimal second matrix is obtained with a total count of at most 54 N^ω t^(ω+1). |
| Theorem 25 (3), column elimination | `TopComb.TowerAlgorithm.computed` | proved-weaker | Column elimination at each grade retains exactly the columns of the minimal second matrix, and the count through this reduction is at most 59 N³ t⁴. |
| Theorem 25 (4), complete count | `TopComb.TowerAlgorithm.assembly` | proved-weaker | For every linear extension of the grades and every order of the incoming records, one computation decodes the lists, finds the spanning forests by graph search, evaluates the sparse systems and gives a projective implicit representation, with at most 146 N² t operations. |
| Theorem 25 (4), existence of the orders | `TopComb.TowerAlgorithm.tower` | proved-weaker | In every degree there are a linear extension of the grades and orders of the incoming records for which the complete count holds. |
| Theorem 25, linear extension | `TopComb.TowerOrder.sort_spec` | proved-weaker | From the Hasse arcs, given in any order, the queue algorithm of Kahn computes a linear extension of the grades with 9 t₀ + 12 t₁ table and queue operations, including the construction of the adjacency and indegree tables. |
| Theorem 25 (1), with ordering and storage | `TopComb.TowerRuntime.presentation` | proved-weaker | For a tower of dimension at most d, the computed first matrix is minimal with at most n t₀ columns, and the count from the Hasse arcs and the lists, including the linear extension and the indexed tables of simplex keys and edge events, is at most (3(d+1)² + 11(d+1) + 80) N t. |
| Theorem 25 (2), with ordering and storage | `TopComb.TowerRuntime.resolution` | proved-weaker | The two matrices form a projective resolution up to the second term with at most n t₀ and n t₁ columns, and the count through RelRel, including the linear extension and the indexed tables, is at most 109 N² t in every dimension. |
| Theorem 25 (4), with ordering and storage | `TopComb.TowerRuntime.pirep` | proved-weaker | The lifts read from the sparse arrays agree with the lifts and the correction term of the projective implicit representation, and the complete count, including the linear extension, the indexed tables and the storage of all matrices, is at most 307 N² t. |
| Theorem 25 (3), reduction by square products | `TopComb.FastReduction.reduction` | proved-weaker | For every ω > 2, the tiled column elimination retains exactly the columns of the minimal second matrix, with at most (53 + c(ω)) N^ω t^(ω+1) operations, c(ω) depending only on ω, when a square product of side b is charged b^ω. |
| Theorem 25 (3), seven-product program | `TopComb.TowerRuntime.subcubic` | proved-weaker | With the square products evaluated by the recursive seven-product program and all its field operations counted, the minimal second matrix is computed with at most 1595 N^ω₀ t^(ω₀+1) operations, where ω₀ = log₂ 7 < 2.808. |
| Theorem 25 (3), exponent of matrix multiplication | `TopComb.TowerRuntime.reduction` | proved-weaker | For every a larger than the arithmetic circuit exponent ω of square matrix multiplication over the field, the minimal second matrix is computed with at most c N^a t^(a+1) operations, with c depending only on the field and a, when each square product is charged the least number of gates of a circuit computing it. |
| Theorem 25 (3), ω plus ε | `TopComb.TowerRuntime.minimal` | proved-weaker | The same bound holds with the exponent ω + ε for every ε > 0, without assuming that the infimum ω is attained. |
| Section 4.3, the exponent ω | `TopComb.TowerRuntime.bounds` | proved | The arithmetic circuit exponent of square matrix multiplication over any field satisfies 2 ≤ ω < 2.808. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PosetTowers.Correction.isPiRep` | [Lean file](../../lib/TopComb/PosetTowers/Representation.lean) | [Audit](../../lib/Audit/PosetTowers.lean) |
| `TopComb.PosetTowers.Correction.comparison` | [Lean file](../../lib/TopComb/PosetTowers/Representation.lean) | [Audit](../../lib/Audit/PosetTowers.lean) |
| `TopComb.PosetTowers.Lifts.correction` | [Lean file](../../lib/TopComb/PosetTowers/Lifts.lean) | [Audit](../../lib/Audit/PosetTowers.lean) |
| `TopComb.PosetTowers.Lifts.cycleProjection_exact` | [Lean file](../../lib/TopComb/PosetTowers/Blocks.lean) | [Audit](../../lib/Audit/PosetTowers.lean) |
| `TopComb.PosetTowers.Lifts.cycleProjection_onto` | [Lean file](../../lib/TopComb/PosetTowers/Blocks.lean) | [Audit](../../lib/Audit/PosetTowers.lean) |
| `TopComb.PosetTowers.Correction.homology_exact` | [Lean file](../../lib/TopComb/PosetTowers/Comparison.lean) | [Audit](../../lib/Audit/PosetTowers.lean) |
| `TopComb.PosetTowers.Segment.exists_piRep` | [Lean file](../../lib/TopComb/PosetTowers/Representation.lean) | [Audit](../../lib/Audit/PosetTowers.lean) |
| `TopComb.PosetTowers.Tower.representation_spec` | [Lean file](../../lib/TopComb/PosetTowers/Tower.lean) | [Audit](../../lib/Audit/PosetTowers.lean) |
| `TopComb.TowerEvents.reconstruct` | [Lean file](../../lib/TopComb/TowerEvents/Decode.lean) | [Audit](../../lib/Audit/TowerEvents.lean) |
| `TopComb.TowerEvents.determined` | [Lean file](../../lib/TopComb/TowerEvents/Vertices.lean) | [Audit](../../lib/Audit/TowerEvents.lean) |
| `TopComb.TowerEvents.read_column` | [Lean file](../../lib/TopComb/TowerEvents/Chains.lean) | [Audit](../../lib/Audit/TowerEvents.lean) |
| `TopComb.TowerBases.filtered_graph` | [Lean file](../../lib/TopComb/TowerBases/Graph.lean) | [Audit](../../lib/Audit/TowerBases.lean) |
| `TopComb.TowerBases.scanned_minimum` | [Lean file](../../lib/TopComb/TowerBases/Splice.lean) | [Audit](../../lib/Audit/TowerBases.lean) |
| `TopComb.TowerBases.Minimal.summands` | [Lean file](../../lib/TopComb/TowerBases/Minimum.lean) | [Audit](../../lib/Audit/TowerBases.lean) |
| `TopComb.ForestResolution.Forest.exact_relRel` | [Lean file](../../lib/TopComb/ForestResolution/RelRel.lean) | [Audit](../../lib/Audit/ForestResolution.lean) |
| `TopComb.ForestResolution.reduced_minimal` | [Lean file](../../lib/TopComb/ForestResolution/Reduce.lean) | [Audit](../../lib/Audit/ForestResolution.lean) |
| `TopComb.TowerSize.Level.proposition48` | [Lean file](../../lib/TopComb/TowerSize/Sharpness.lean) | [Audit](../../lib/Audit/TowerSize.lean) |
| `TopComb.TowerEvents.sharp_encoded` | [Lean file](../../lib/TopComb/TowerEvents/Example.lean) | [Audit](../../lib/Audit/TowerEvents.lean) |
| `TopComb.TowerBases.lift_piRep` | [Lean file](../../lib/TopComb/TowerBases/Lift.lean) | [Audit](../../lib/Audit/TowerBases.lean) |
| `TopComb.TowerBases.Leaf.tree_solve` | [Lean file](../../lib/TopComb/TowerBases/TreeSolve.lean) | [Audit](../../lib/Audit/TowerBases.lean) |
| `TopComb.TowerWork.tree_solver` | [Lean file](../../lib/TopComb/TowerWork/Solver.lean) | [Audit](../../lib/Audit/TowerWork.lean) |
| `TopComb.ForestResolution.tower_spec` | [Lean file](../../lib/TopComb/ForestResolution/Tower.lean) | [Audit](../../lib/Audit/ForestResolution.lean) |
| `TopComb.ForestResolution.piRep_spec` | [Lean file](../../lib/TopComb/ForestResolution/Tower.lean) | [Audit](../../lib/Audit/ForestResolution.lean) |
| `TopComb.TowerWork.encoded_columns` | [Lean file](../../lib/TopComb/TowerWork/InputSize.lean) | [Audit](../../lib/Audit/TowerWork.lean) |
| `TopComb.TowerWork.presentation_work` | [Lean file](../../lib/TopComb/TowerWork/Assembly.lean) | [Audit](../../lib/Audit/TowerWork.lean) |
| `TopComb.TowerWork.relation_work` | [Lean file](../../lib/TopComb/TowerWork/Assembly.lean) | [Audit](../../lib/Audit/TowerWork.lean) |
| `TopComb.TowerWork.assembled` | [Lean file](../../lib/TopComb/TowerWork/Assembly.lean) | [Audit](../../lib/Audit/TowerWork.lean) |
| `TopComb.TowerWork.reduction_power` | [Lean file](../../lib/TopComb/TowerWork/Reduction.lean) | [Audit](../../lib/Audit/TowerWork.lean) |
| `TopComb.TowerAlgorithm.first_matrix` | [Lean file](../../lib/TopComb/TowerAlgorithm/Presentation.lean) | [Audit](../../lib/Audit/TowerAlgorithm.lean) |
| `TopComb.TowerAlgorithm.second_matrix` | [Lean file](../../lib/TopComb/TowerAlgorithm/Presentation.lean) | [Audit](../../lib/Audit/TowerAlgorithm.lean) |
| `TopComb.TowerAlgorithm.reduced_matrix` | [Lean file](../../lib/TopComb/TowerAlgorithm/Reduction.lean) | [Audit](../../lib/Audit/TowerAlgorithm.lean) |
| `TopComb.TowerAlgorithm.computed` | [Lean file](../../lib/TopComb/TowerAlgorithm/Computed.lean) | [Audit](../../lib/Audit/TowerAlgorithm.lean) |
| `TopComb.TowerAlgorithm.assembly` | [Lean file](../../lib/TopComb/TowerAlgorithm/Algorithm.lean) | [Audit](../../lib/Audit/TowerAlgorithm.lean) |
| `TopComb.TowerAlgorithm.tower` | [Lean file](../../lib/TopComb/TowerAlgorithm/Algorithm.lean) | [Audit](../../lib/Audit/TowerAlgorithm.lean) |
| `TopComb.TowerOrder.sort_spec` | [Lean file](../../lib/TopComb/TowerOrder/Main.lean) | [Audit](../../lib/Audit/TowerOrder.lean) |
| `TopComb.TowerRuntime.presentation` | [Lean file](../../lib/TopComb/TowerRuntime/Matrices.lean) | [Audit](../../lib/Audit/TowerRuntime.lean) |
| `TopComb.TowerRuntime.resolution` | [Lean file](../../lib/TopComb/TowerRuntime/Matrices.lean) | [Audit](../../lib/Audit/TowerRuntime.lean) |
| `TopComb.TowerRuntime.pirep` | [Lean file](../../lib/TopComb/TowerRuntime/Assembly.lean) | [Audit](../../lib/Audit/TowerRuntime.lean) |
| `TopComb.FastReduction.reduction` | [Lean file](../../lib/TopComb/FastReduction/Tower.lean) | [Audit](../../lib/Audit/FastReduction.lean) |
| `TopComb.TowerRuntime.subcubic` | [Lean file](../../lib/TopComb/TowerRuntime/Reduction.lean) | [Audit](../../lib/Audit/TowerRuntime.lean) |
| `TopComb.TowerRuntime.reduction` | [Lean file](../../lib/TopComb/TowerRuntime/Theorem.lean) | [Audit](../../lib/Audit/TowerRuntime.lean) |
| `TopComb.TowerRuntime.minimal` | [Lean file](../../lib/TopComb/TowerRuntime/Theorem.lean) | [Audit](../../lib/Audit/TowerRuntime.lean) |
| `TopComb.TowerRuntime.bounds` | [Lean file](../../lib/TopComb/TowerRuntime/Exponent.lean) | [Audit](../../lib/Audit/TowerRuntime.lean) |

## Differences from the paper

Theorem 22 and Remark 19 are proved over every field, with the row of (11) written as (f, −p). Over
a field of characteristic two this is the printed row. The statements on towers use any field of
characteristic two; the paper uses the field with two elements.

A tower has a linearly ordered finite vertex type at each grade, and its maps are arbitrary
simplicial maps. Proposition 4 and the bounds in terms of n use an injective labelling of the
vertices of each grade in one common set, as in the definition of Vert(K).

The algorithm is given by its mathematical steps: representatives of the active simplices, a greedy
scan of the candidate relations, spanning forests, the fundamental cycles of the other edges, and a
leaf order. The theorems hold for every linear extension of the grades, every order of the
candidates and every choice of forests and representatives. Component labels and spanning forests
come from depth-first searches in place of union–find structures. The linear extension is computed
from the Hasse arcs by the queue algorithm of Kahn. Dictionaries are direct-address tables over a
reserved range of (n+2)^(d+1) uninitialized slots with validated hints, at most five probes per
lookup, and simplex keys are packed vertex numbers. The vertices are numbered by the encoding, and
conversion of external identifiers is not counted.

The running times in Theorem 25 are replaced by bounds for counts of specified operations, with unit
cost for word operations, table reads and writes and field operations: the linear extension, label
comparisons and table operations in the decoding, visits of records in the scans and searches, the
initialization and use of the sparse buffers, operations of the sparse products and of the leaf
substitution, the formation of the principal matrices of Reduce, and nonzero entries written. The
counts are charges proved for the specified steps; the leaf orders and some witnesses are given by
existence, with their construction charged, and no implementation on a machine model is analyzed.

For Reduce, the columns of each principal matrix are eliminated in the paper’s order by recursive
panels of square products. The exponent ω is the infimum of the exponents a for which some C bounds
the least number of gates of an arithmetic circuit computing the product of two b × b matrices, as
functions of their entries, by C b^a for all b. The bound holds for every exponent above ω, with
circuits of least size that are not constructed. An explicit seven-product program gives the
exponent log₂ 7 with all operations counted. The value ω < 2.373 cited in the paper is not proved;
the proof gives ω < 2.808.

The count for (1) holds for towers of dimension at most d with a factor depending on d, and has no
factor α(n). The other counts hold in every dimension, since the 2^w − 1 nonempty faces of a simplex
with w vertices are images of distinct simplex generators, so that w² ≤ 2n.

The bounds for the numbers of columns hold with the constant one. In the first statements g is the
number of simplex generators of the degree; the paper uses n = |S| + |C|.

Minimality is stated as the projective cover condition for each map. The count of summands of
Definition 13 follows by comparison with every other partial resolution or presentation, which is
the direction of Proposition 16 that the algorithm needs.

Lifts on relations and the correction term are solutions at the birth grade, extended along the
principal upset. The leaf solver agrees with this linear solution on its image.

Proposition 48 is stated with explicit constants: the second term of a minimal resolution has m(m −
1)² summands, between n t₁/8 and n t₁/2.


## Not formalized

- Running times of Theorems 25 and 57 for an implementation on a machine model, with the leaf orders
  computed and the circuits for the square products constructed, and the bound ω < 2.373 cited for
  Reduce.
- Theorem 58 in Appendix D on a presentation of the homology of a projective implicit
  representation.
- Projective resolutions beyond the second term, the cited Propositions 12 and 17 for complete
  resolutions, and the converse direction of Proposition 16.
- The examples and figures.

## Sources consulted

- arXiv:2505.08755v3 (full text)
