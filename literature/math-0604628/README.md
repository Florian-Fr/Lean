# Linear colorings of simplicial complexes and collapsing

Yusuf Civan, Ergün Yalçın, *Linear colorings of simplicial complexes and collapsing*, arXiv (2006).

Source: arXiv:math/0604628 — https://arxiv.org/abs/math/0604628

Formalized in this collection; the authors of the paper were not involved.

A coloring of the vertices of a finite simplicial complex is linear if the sets of the facets at two
vertices of the same color are comparable by inclusion. A complex with a linear coloring with k
colors collapses to a subcomplex with k vertices, and this subcomplex is a strong deformation
retract. Theorems 1.1, 1.2, 3.6 and 7.7, the statement of the abstract, Propositions 2.7 to 2.9,
3.3, 3.5, 5.3, 5.9, 8.1 and 8.4, one direction of Proposition 5.5, Corollaries 3.7, 4.3 and 8.2, and
Example 6.3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Abstract | `TopComb.LinearColoring.IsLinearColoring.exists_subcomplex` | proved | A finite complex with a linear coloring with k colors has a subcomplex with k vertices that is a strong deformation retract and to which it NE-reduces and collapses. |
| Theorem 1.1 | `TopComb.LinearColoring.IsRepresentative.exists_strong_deformation_retraction` | proved | Every full representative subcomplex of a finite complex is a strong deformation retract. |
| Theorem 1.2, NE-reduction | `TopComb.LinearColoring.LCReducesTo.neReducesTo` | proved | If a finite complex LC-reduces to a subcomplex, then it NE-reduces to it. |
| Theorem 1.2, collapse | `TopComb.LinearColoring.LCReducesTo.collapsesTo` | proved | If a finite complex LC-reduces to a subcomplex, then it collapses to it. |
| Proposition 2.7 | `TopComb.LinearColoring.isLinearColoring_iff_forall_ne` | proved | A coloring is linear if and only if for all facets E and G no vertex in E but not in G has the color of a vertex in G but not in E. |
| Introduction, the definition with pairs of vertices | `TopComb.LinearColoring.isLinearColoring_iff_subset_or` | proved | A coloring is linear if and only if the sets of the facets at any two vertices of the same color are comparable by inclusion. |
| Proposition 2.8 | `TopComb.LinearColoring.isLinearColoring_iff_isChain` | proved | A coloring is linear if and only if for every color the sets of the facets at the vertices of this color form a chain. |
| Proposition 2.9, first part | `TopComb.LinearColoring.IsLinearColoring.exists_facet` | proved | For a linear coloring some facet contains all vertices of a given color. |
| Proposition 2.9, second part | `TopComb.LinearColoring.IsLinearColoring.exists_vertex` | proved | For a linear coloring some vertex of a given color lies in all facets that contain a vertex of this color. |
| Proposition 3.3 | `TopComb.LinearColoring.isLowerSet_multicomplex` | proved | The multisets of the colors of the faces form a multicomplex. |
| Proposition 3.5, the coloring | `TopComb.LinearColoring.isLinearColoring_complexOfMulticomplex` | proved | The complex Δ(Γ) of a multicomplex Γ has a linear coloring by the colors of Γ. |
| Proposition 3.5, the multicomplex | `TopComb.LinearColoring.multicomplex_complexOfMulticomplex` | proved | The multicomplex of Δ(Γ) with this coloring is Γ. |
| Theorem 3.6 | `TopComb.LinearColoring.IsLinearColoring.exists_map_eq` | proved | A finite complex with a linear coloring and with the multicomplex Γ is isomorphic to Δ(Γ), by a map that preserves the colors. |
| Corollary 3.7 | `TopComb.LinearColoring.IsLinearColoring.exists_labeling` | proved | For a linear coloring the vertices of each color can be numbered such that a facet that contains a vertex contains all vertices of the same color with smaller numbers. |
| Corollary 4.3 | `TopComb.LinearColoring.subsingleton_reducedHomology` | proved | If a finite complex has a linear coloring with k colors, then its integral homology vanishes in all degrees i ≥ k. |
| Proposition 5.3 | `TopComb.LinearColoring.lcReducesTo_iff_strongCollapse` | proved | A finite complex LC-reduces to a subcomplex if and only if a sequence of deletions of dominated vertices leads to it. |
| Proposition 5.5, one direction | `TopComb.LinearColoring.IsLinearColoring.injOn` | proved | In a finite complex without dominated vertices all vertices have different colors in every linear coloring. |
| Proposition 5.9 | `TopComb.LinearColoring.LCReducesTo.join` | proved | If X₁ LC-reduces to X₂ and Y is a finite complex, then the join X₁ * Y LC-reduces to X₂ * Y. |
| Example 6.3, nonevasive | `TopComb.LinearColoring.isNonevasive_sevenTriangles` | proved | The complex with the seven triangles of the example is nonevasive. |
| Example 6.3, irreducible | `TopComb.LinearColoring.isIrreducible_sevenTriangles` | proved | This complex has no dominated vertex. |
| Example 6.3, no LC-reduction to a point | `TopComb.LinearColoring.not_lcReducesTo_point_sevenTriangles` | proved | This complex does not LC-reduce to a point. |
| Theorem 7.7 | `TopComb.LinearColoring.lcReducesTo_orderComplex_range` | proved | For a closure operator φ on a finite poset P the order complex of P LC-reduces to the order complex of φ(P). |
| Theorem 7.7, collapse | `TopComb.LinearColoring.collapsesTo_orderComplex_range` | proved | The order complex of P collapses to the order complex of φ(P). |
| Proposition 8.1 | `TopComb.LinearColoring.IsLinearColoring.ne_of_adj` | proved | A linear coloring of the neighborhood complex of a finite graph is a coloring of the graph. |
| Corollary 8.2 | `TopComb.LinearColoring.chromaticNumber_le_linearChromaticNumber` | proved | The chromatic number of a finite graph is at most the linear chromatic number of its neighborhood complex. |
| Proposition 8.4 | `TopComb.LinearColoring.isLinearColoring_neighborhoodPre` | proved | A coloring of the vertices of a graph is a linear coloring of the neighborhood complex if the neighborhoods of any two vertices of the same color are comparable by inclusion. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.LinearColoring.IsLinearColoring.exists_subcomplex` | [Lean file](../../lib/TopComb/Nerve/LinearColorings.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.IsRepresentative.exists_strong_deformation_retraction` | [Lean file](../../lib/TopComb/Nerve/LinearColorings.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.LCReducesTo.neReducesTo` | [Lean file](../../lib/TopComb/Nerve/LinearColorings.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.LCReducesTo.collapsesTo` | [Lean file](../../lib/TopComb/Nerve/LinearColorings.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.isLinearColoring_iff_forall_ne` | [Lean file](../../lib/TopComb/Nerve/LinearColorings.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.isLinearColoring_iff_subset_or` | [Lean file](../../lib/TopComb/Nerve/LinearColorings.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.isLinearColoring_iff_isChain` | [Lean file](../../lib/TopComb/Nerve/LinearColorings.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.IsLinearColoring.exists_facet` | [Lean file](../../lib/TopComb/Nerve/LinearColorings.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.IsLinearColoring.exists_vertex` | [Lean file](../../lib/TopComb/Nerve/LinearColorings.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.isLowerSet_multicomplex` | [Lean file](../../lib/TopComb/Nerve/ColoredMulticomplexes.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.isLinearColoring_complexOfMulticomplex` | [Lean file](../../lib/TopComb/Nerve/ColoredMulticomplexes.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.multicomplex_complexOfMulticomplex` | [Lean file](../../lib/TopComb/Nerve/ColoredMulticomplexes.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.IsLinearColoring.exists_map_eq` | [Lean file](../../lib/TopComb/Nerve/ColoredMulticomplexes.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.IsLinearColoring.exists_labeling` | [Lean file](../../lib/TopComb/Nerve/ColoredMulticomplexes.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.subsingleton_reducedHomology` | [Lean file](../../lib/TopComb/Nerve/LinearColoringApplications.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.lcReducesTo_iff_strongCollapse` | [Lean file](../../lib/TopComb/Nerve/LinearColorings.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.IsLinearColoring.injOn` | [Lean file](../../lib/TopComb/Nerve/LinearColoringApplications.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.LCReducesTo.join` | [Lean file](../../lib/TopComb/Nerve/LinearColorings.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.isNonevasive_sevenTriangles` | [Lean file](../../lib/TopComb/Nerve/LinearColoringApplications.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.isIrreducible_sevenTriangles` | [Lean file](../../lib/TopComb/Nerve/LinearColoringApplications.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.not_lcReducesTo_point_sevenTriangles` | [Lean file](../../lib/TopComb/Nerve/LinearColoringApplications.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.lcReducesTo_orderComplex_range` | [Lean file](../../lib/TopComb/Nerve/LinearColoringApplications.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.collapsesTo_orderComplex_range` | [Lean file](../../lib/TopComb/Nerve/LinearColoringApplications.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.IsLinearColoring.ne_of_adj` | [Lean file](../../lib/TopComb/Nerve/LinearColoringApplications.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.chromaticNumber_le_linearChromaticNumber` | [Lean file](../../lib/TopComb/Nerve/LinearColoringApplications.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |
| `TopComb.LinearColoring.isLinearColoring_neighborhoodPre` | [Lean file](../../lib/TopComb/Nerve/LinearColoringApplications.lean) | [Audit](../../lib/Audit/LinearColorings.lean) |

## Differences from the paper

Representative subcomplexes are full, that is, they contain all faces of the complex whose vertices
they contain. Definition 4.1 lists the conditions on the vertices only; the proofs use the image of
the map i_κ, which is full. The two vertices of an edge with two colors satisfy the conditions on
the vertices, and they are not a retract of the edge.

In an NE-reduction every step is the deletion of a vertex with nonevasive link. Definition 6.4
describes the steps by the sets of vertices.

A coloring is a function on a set that may contain points that are not vertices, and in Proposition
3.5 some colors may not occur. Where the number of colors matters, every color is the color of a
vertex.

The linear chromatic number of the neighborhood complex is the least number of colors for all
vertices of the graph, as in Proposition 8.1. Isolated vertices of the graph are not vertices of the
neighborhood complex. The convention matters only for graphs without edges.

Theorem 1.1 is deduced from the collapse in Theorem 1.2, a way that the introduction of the paper
mentions, and not from maps of posets.

LC-reductions are treated as sequences of deletions of dominated vertices. Theorem 7.7 is proved
with a maximal or minimal element in place of an infinite sequence.


## Not formalized

- Corollary 4.4 and Proposition 5.8, lower bounds for the linear chromatic number by connectivity
  and homology dimension.
- Corollary 7.8 on meets of coatoms and Corollary 7.11 on subgroup lattices of finite p-groups.
- Proposition 4.2 on the isomorphism of two representative subcomplexes for the same coloring, and
  the other direction of Proposition 5.5.
- Lemmas 3.2, 3.8 and 3.9 and Proposition 3.10 on the underlying complex of a multicomplex and on
  maps between posets of faces.
- Lemma 7.1 and Proposition 7.3 on linear colorings of posets. Lemma 7.6 on monotone maps is proved
  only for closure operators, as a step in the proof of Theorem 7.7.
- Examples 2.6, 7.10 and 8.3. Question 5.6 on the uniqueness of LC-cores is answered in another
  module of the library, after Matoušek.

## Sources consulted

- arXiv:math/0604628v1 (full text)
