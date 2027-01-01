# Fast free resolutions of bifiltered chain complexes

Ulrich Bauer, Tamal K. Dey, Michael Kerber, Florian Russold, Matthias Söls, *Fast free resolutions
of bifiltered chain complexes*, preprint (2025).

Source: arXiv:2512.08652 — https://arxiv.org/abs/2512.08652

Formalized in this collection; the authors of the paper were not involved.

A simplicial complex that is filtered in two parameters, in which a simplex may enter at several
incomparable grades, has chain modules that are not free. Software for two-parameter persistence
usually expects free modules. The paper replaces the chain complex by a complex of free modules with
the same homology in two ways, by the path algorithm and by the log-path algorithm, and shows that
the second one has output size and running time O(n log² k). The formal part proves that both
constructions give free resolutions, the bound for the log-path algorithm in a sparse work model,
and the example on which the path algorithm gives large matrices. Lemma 1, Theorem 2, Proposition 3,
Lemmas 4 to 6 and Theorems 7 and 8, over the field with two elements.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Lemma 1, Path Lemma | `TopComb.PathResolution.Staircase.existsUnique_path` | proved | For two generators of the same simplex there is exactly one set of relations whose boundaries add up to the sum of the two generators. |
| Lemma 1, the path | `TopComb.PathResolution.Staircase.path_unique` | proved | A combination of relations has the sum of the two generators as its image if and only if it is the path between them. |
| Lemma 1, the edges of the path | `TopComb.PathResolution.Staircase.path_eq_sum` | proved | The path from one generator to a later one is the sum of the consecutive relations between them. |
| Exactness of diagram (4) | `TopComb.PathResolution.Staircase.exact_row` | proved | In every degree and at every grade, the relations, the generators and the chains of the input form a short exact sequence. |
| Theorem 2 | `TopComb.PathResolution.Bifiltration.path_free_resolution` | proved | The complex produced by the path construction consists of free modules, and its map to the input complex induces a natural isomorphism on homology in every degree. |
| Theorem 2, square of the boundary | `TopComb.PathResolution.Bifiltration.Selection.differential_square` | proved | The boundary map of the new complex has square zero. |
| Step 2 of the path algorithm | `TopComb.PathResolution.Bifiltration.Selection.first_unit` | proved | The lift of a relation is the sum of the paths between the chosen copies of its facets. |
| Step 3 of the path algorithm | `TopComb.PathResolution.Bifiltration.Selection.correction_eq_of_pairs` | proved | The correction term is the sum of the corresponding paths for every way to write the defect as a sum of pairs of generators. |
| Equations (19) and (20) | `TopComb.PathResolution.Bifiltration.Selection.simultaneous_lift` | proved | A cycle of the new complex whose image is a boundary in the input is a boundary itself, with prescribed image. |
| Proposition 3 | `TopComb.LogPath.Star.path_lower_bound` | proved | For every k ≥ 2 a 1-dimensional k-critical simplicial bifiltration with 4k input grades whose path resolution is a free resolution with the least number of generators among all finite free complexes with the same homology dimensions, whose matrix has at least k² nonzero entries, that is nk/4 for the input size n = 4k, and no change of basis that preserves degrees and grades gives fewer entries. |
| Proposition 3, the input | `TopComb.LogPath.Star.simplicial` | proved | The cells of the example are the simplices of a simplicial complex, with the facets given by the faces of codimension one. |
| Proposition 3, the columns | `TopComb.LogPath.Star.column_size` | proved | Each of the k columns of the spoke relations has k + 1 nonzero entries. |
| Proposition 3, optimal sparsity | `TopComb.LogPath.Star.sparsest` | proved | No invertible change of basis that preserves the degrees and the grades in both directions decreases the number of nonzero entries. |
| Section 5, the shortcut graph | `TopComb.LogPath.edge_count` | proved | The log-path resolution of a simplex has at most twice as many relations as generators. |
| Section 5, the triangles | `TopComb.LogPath.triangle_count` | proved | It has at most as many syzygies as relations. |
| Lemma 4, Log-path Lemma | `TopComb.LogPath.path_spec` | proved | Any two generators of the same cell are joined by a set of relations at the grade of their join whose boundaries add up to the two generators, with at most twice the number of dyadic levels of relations. |
| Lemma 5 | `TopComb.LogPath.fill_spec` | proved | A cycle of relations at a grade is the boundary of a chain of triangles at the same grade with at most two fewer elements, computed by a worklist that combines sibling edges. |
| Lemma 5, uniqueness | `TopComb.LogPath.fill_unique` | proved | The filling chain of triangles is unique. |
| Lemma 5, injectivity | `TopComb.LogPath.p₂_injective` | proved | The boundary map on the triangles of the log-path resolution is injective. |
| Lemma 6, first map | `TopComb.LogPath.tri_cycles` | proved | The composition of the lift of relations with the boundary of the triangles maps into the cycles. |
| Lemma 6, second map | `TopComb.LogPath.edge_cycles` | proved | The defect of the lift of relations maps into the cycles. |
| Lemma 6, third map | `TopComb.LogPath.gen_cycles` | proved | The defect of the correction of generators maps into the cycles. |
| Step 4, correction maps | `TopComb.LogPath.p₂_lower` | proved | The correction maps f², h¹ and H⁰ repair the three defects. |
| Theorem 7, square of the boundary | `TopComb.LogPath.delta_square` | proved | The boundary map of the assembled output complex has square zero. |
| Theorem 7, homology | `TopComb.LogPath.lifts` | proved | A cycle of the assembled complex whose image is a boundary in the input is a boundary itself, with prescribed image. |
| Theorem 7 | `TopComb.LogPath.log_path_resolution` | proved | The complex produced by the log-path algorithm is a free resolution of the input chain complex. |
| Theorem 8, binary search | `TopComb.LogPath.search_spec` | proved | The search for the latest copy of a facet below a given grade returns it. |
| Theorem 8, work | `TopComb.LogPath.work_le` | proved | For n input grades, at most d facets per cell and criticality at most k, the work is at most 600 n (d + 1)³ (⌊log₂ k⌋ + 1)². |
| Theorem 8 | `TopComb.LogPath.log_path_algorithm` | proved | The log-path algorithm returns a free resolution whose output size is at most its work, and the work is at most 600 n (d + 1)³ (⌊log₂ k⌋ + 1)². |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.PathResolution.Staircase.existsUnique_path` | [Lean file](../../lib/TopComb/PathResolution/Path.lean) | [Audit](../../lib/Audit/PathResolution.lean) |
| `TopComb.PathResolution.Staircase.path_unique` | [Lean file](../../lib/TopComb/PathResolution/Path.lean) | [Audit](../../lib/Audit/PathResolution.lean) |
| `TopComb.PathResolution.Staircase.path_eq_sum` | [Lean file](../../lib/TopComb/PathResolution/Path.lean) | [Audit](../../lib/Audit/PathResolution.lean) |
| `TopComb.PathResolution.Staircase.exact_row` | [Lean file](../../lib/TopComb/PathResolution/Path.lean) | [Audit](../../lib/Audit/PathResolution.lean) |
| `TopComb.PathResolution.Bifiltration.path_free_resolution` | [Lean file](../../lib/TopComb/PathResolution/Resolution.lean) | [Audit](../../lib/Audit/PathResolution.lean) |
| `TopComb.PathResolution.Bifiltration.Selection.differential_square` | [Lean file](../../lib/TopComb/PathResolution/Resolution.lean) | [Audit](../../lib/Audit/PathResolution.lean) |
| `TopComb.PathResolution.Bifiltration.Selection.first_unit` | [Lean file](../../lib/TopComb/PathResolution/Lifts.lean) | [Audit](../../lib/Audit/PathResolution.lean) |
| `TopComb.PathResolution.Bifiltration.Selection.correction_eq_of_pairs` | [Lean file](../../lib/TopComb/PathResolution/Lifts.lean) | [Audit](../../lib/Audit/PathResolution.lean) |
| `TopComb.PathResolution.Bifiltration.Selection.simultaneous_lift` | [Lean file](../../lib/TopComb/PathResolution/Resolution.lean) | [Audit](../../lib/Audit/PathResolution.lean) |
| `TopComb.LogPath.Star.path_lower_bound` | [Lean file](../../lib/TopComb/LogPath/LowerBound.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.Star.simplicial` | [Lean file](../../lib/TopComb/LogPath/Star.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.Star.column_size` | [Lean file](../../lib/TopComb/LogPath/LowerBound.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.Star.sparsest` | [Lean file](../../lib/TopComb/LogPath/LowerBound.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.edge_count` | [Lean file](../../lib/TopComb/LogPath/Dyadic.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.triangle_count` | [Lean file](../../lib/TopComb/LogPath/Dyadic.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.path_spec` | [Lean file](../../lib/TopComb/LogPath/Route.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.fill_spec` | [Lean file](../../lib/TopComb/LogPath/Filling.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.fill_unique` | [Lean file](../../lib/TopComb/LogPath/Filling.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.p₂_injective` | [Lean file](../../lib/TopComb/LogPath/Sparse.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.tri_cycles` | [Lean file](../../lib/TopComb/LogPath/Correction.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.edge_cycles` | [Lean file](../../lib/TopComb/LogPath/Correction.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.gen_cycles` | [Lean file](../../lib/TopComb/LogPath/Correction.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.p₂_lower` | [Lean file](../../lib/TopComb/LogPath/Correction.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.delta_square` | [Lean file](../../lib/TopComb/LogPath/Total.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.lifts` | [Lean file](../../lib/TopComb/LogPath/Resolution.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.log_path_resolution` | [Lean file](../../lib/TopComb/LogPath/Resolution.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.search_spec` | [Lean file](../../lib/TopComb/LogPath/Lifts.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.work_le` | [Lean file](../../lib/TopComb/LogPath/Sparsity.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |
| `TopComb.LogPath.log_path_algorithm` | [Lean file](../../lib/TopComb/LogPath/Sparsity.lean) | [Audit](../../lib/Audit/LogPathCompletion.lean) |

## Differences from the paper

The constructions are new in the paper. The formal proofs follow the printed proofs in Appendices A
and B. They lift cycles and boundaries directly and do not pass through the mapping cone.

The input is any set of cells, finite or infinite in Theorems 2 and 7, over the field with two
elements. Each cell has a dimension, a finite set of facets and a finite nonempty antichain of birth
grades in pairs of natural numbers, such that facets are present when the cell is present and the
boundary has square zero. Simplicial bifiltrations are the case treated in the paper. So Theorems 2
and 7 hold for cellular boundaries modulo two as well. A function that turns a simplicial
bifiltration into this input is not part of the formalization.

A free resolution is stated as a complex of modules that are direct sums of modules supported on
principal upsets, together with a chain map that induces an isomorphism of homology modules in every
degree.

Theorems 2 and 7 are proved for every choice of a facet copy that is born no later than the given
copy of the cell; the log-path algorithm chooses the latest one by binary search.

Lemma 4 is proved with a route that first handles odd endpoints and then passes to the next dyadic
level. Its length is at most twice the number of levels; it is not shown to be a shortest monotone
path as in the appendix.

Theorem 8 is proved in a sparse work model: the work is a defined sum of the output labels and
nonzero entries, initialization, the levels of binary searches, the visits to entries of sparse
products, the routing levels and the steps of the worklists, with unit cost for indexed sparse
updates. The input is finite there. The dimension enters as (d + 1)³; the paper takes it to be
constant.

In Proposition 3 the example is the star of Figure 15 with shifted grades, in place of the wheel of
Appendix A.3. It has description size n = 4k, so the bound Ω(nk) is shown for n and k of the same
order. Minimality is shown against all finite free complexes with the same homology dimensions at
every grade, which includes the quasi-isomorphic ones.


## Not formalized

- Proposition 10, the running time O(nk) of the path algorithm, linear in the size of its output.
- Lemma 9 from homological algebra on lifts of morphisms to free resolutions, which the formal
  proofs do not use.
- The shortest monotone paths and the cycle decomposition of Appendix B as stated in Lemmas 11 to
  15.
- The free implicit representations in Section 3 and the experiments in Section 6.

## Sources consulted

- arXiv:2512.08652v2 (full text)
