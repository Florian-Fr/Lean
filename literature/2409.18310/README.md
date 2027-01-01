# A Survey of Simplicial, Relative, and Chain Complex Homology Theories for Hypergraphs

Ellen Gasparovic, Emilie Purvine, Radmila Sazdanovic, Bei Wang, Yusu Wang, Lori Ziegelmeier, *A
Survey of Simplicial, Relative, and Chain Complex Homology Theories for Hypergraphs*, arXiv (2024).

Source: arXiv:2409.18310 — https://arxiv.org/abs/2409.18310

Formalized in this collection; the authors of the paper were not involved.

The survey describes nine ways to build a simplicial complex, a pair of complexes or a chain complex
from a finite hypergraph, and compares the resulting homology groups. Six of the constructions come
from earlier work and three are introduced in the survey. The formal part contains all numbered
propositions and lemmas of the survey: the homology of the complex of all nonempty subsets of the
edges, its duality and its comparison with the nerve, the restricted barycentric subdivision, the
functoriality of the polar complex, the dependence of path homology on the maximal edges, and the
reconstruction of a hypergraph from its weighted nerve. Propositions 7, 8, 9, 10, 13, 16, 17, 25, 34
and 37 and Lemma 38, with the definitions of the homology theories in Sections 3.1 to 3.4, 3.6 and
3.7.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Proposition 7 | `TopComb.HypergraphClosure.same_block` | proved | Two hypergraphs with the same upper closure have equal closure homology in every degree. |
| Proposition 7, containment of edges | `TopComb.HypergraphClosure.equal_of_mutual_refinement` | proved | If every nonempty edge of each of two hypergraphs on the same vertex set lies in an edge of the other one, then the closure homologies are equal. |
| Proposition 8 | `TopComb.HypergraphClosure.dual_iso` | proved | The closure homology of a finite hypergraph is isomorphic to the closure homology of its dual, with coefficients in any ring. |
| Proposition 8, homotopy form | `TopComb.HypergraphClosure.dual_equiv` | proved | The upper closures of a finite hypergraph and of its dual are homotopy equivalent. |
| Proposition 9 | `TopComb.HypergraphClosure.upperClosure` | proved | The upper closure is a functor from finite hypergraphs with multiple edges to finite simplicial complexes. |
| Proposition 9, simplicial maps | `TopComb.HypergraphClosure.MHyp.map_upper` | proved | The vertex map of a morphism of hypergraphs takes faces of the upper closure to faces of the upper closure. |
| Section 3.1, closure homology as a functor | `TopComb.HypergraphClosure.integral` | proved | Integral closure homology is a functor from finite hypergraphs with multiple edges to abelian groups. |
| Proposition 10 | `TopComb.HypergraphClosure.nerve_iso` | proved | The closure homology of a finite hypergraph is isomorphic to the homology of the nerve of its edges. |
| Proposition 10, first step | `TopComb.HypergraphClosure.MHyp.nerve_eq` | proved | The nerve of the edges of a hypergraph is equal to the upper closure of the dual hypergraph. |
| Definition 14 | `TopComb.HypergraphClosure.Hyp.resHomology` | proved | The homology of the restricted barycentric subdivision, the order complex of the nonempty faces of the upper closure restricted to the edges. |
| Proposition 13 | `TopComb.HypergraphClosure.Hyp.edgeOrder_eq_restricted` | proved | If all edges are nonempty, the restricted barycentric subdivision is the order complex of the edges ordered by inclusion. |
| Proposition 16 | `TopComb.HypergraphClosure.Hyp.res_betti_zero_le` | proved | For hypergraphs with nonempty edges, the rank of the homology of the restricted barycentric subdivision in degree zero is at most the number of toplexes, over every nontrivial commutative ring. |
| Proposition 16, equality | `TopComb.HypergraphClosure.Hyp.res_betti_zero_eq` | proved | If no edge lies below two distinct toplexes, the rank equals the number of toplexes. |
| Proposition 17 | `TopComb.HypergraphClosure.edgeOrderFunctor` | proved | The order complex of the edges is a functor from hypergraphs to simplicial complexes, also for hypergraphs with an empty edge. |
| Proposition 17, homology | `TopComb.HypergraphClosure.edgeOrderHomology_eq` | proved | For nonempty edges the homology of this functor is the homology of the restricted barycentric subdivision. |
| Definition 19 | `TopComb.HypergraphClosure.Hyp.relHomology` | proved | The relative barycentric subdivision homology, the homology of the quotient of the chains of the subdivision by the chains on the subcomplex induced by the sets that are not edges. |
| Definition 23 | `TopComb.HypergraphClosure.Hyp.polarHomology` | proved | The homology of the polar complex on the signed vertices. |
| Proposition 25 | `TopComb.HypergraphClosure.polarFunctor` | proved | The polar complex is a functor from hypergraphs with injective vertex maps to simplicial complexes. |
| Proposition 25, simplicial maps | `TopComb.HypergraphClosure.Hyp.map_polar` | proved | An injective morphism of hypergraphs takes faces of the polar complex to faces of the polar complex. |
| Definition 33 | `TopComb.HypergraphClosure.MHyp.pathHomology` | proved | The ordinary and the regular path homology of a hypergraph at a given density, over any field. |
| Proposition 34 | `TopComb.HypergraphClosure.pathHomology_of_maximalEdges` | proved | Two hypergraphs on the same vertex set with the same maximal edges have the same ordinary and regular path homology in all degrees and at all positive densities. |
| Proposition 34, containment of edges | `TopComb.HypergraphClosure.pathHomology_of_mutual_refinement` | proved | The same holds if every edge of each hypergraph lies in an edge of the other one. |
| Definition 44 | `TopComb.HypergraphClosure.MHyp.weightedPersistence` | proved | The persistent homology of the filtration of the weighted nerve by the superlevel sets of the weights. |
| Proposition 37 | `TopComb.HypergraphClosure.MHyp.WeightedIso.reconstruct` | proved | Two multihypergraphs without isolated vertices whose weighted nerves are isomorphic, by a bijection of the edge labels that preserves faces and weights, are isomorphic. |
| Proposition 37, vertices | `TopComb.HypergraphClosure.MHyp.WeightedIso.exists_vertex_equiv` | proved | Such an isomorphism of weighted nerves comes with a bijection of the vertices that preserves incidence. |
| Lemma 38 | `TopComb.HypergraphClosure.MHyp.nerve_inversion` | proved | For a hypergraph without isolated vertices there is a unique real function f on the faces of the nerve such that the weight of each face is the sum of f over the faces that contain it. |
| Lemma 38, empty edges | `TopComb.HypergraphClosure.MHyp.weighted_inversion` | proved | The same holds on the weighted nerve with a singleton of weight zero for each empty edge. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.HypergraphClosure.same_block` | [Lean file](../../lib/TopComb/HypergraphClosure/Homology.lean) | [Audit](../../lib/Audit/HypergraphClosure.lean) |
| `TopComb.HypergraphClosure.equal_of_mutual_refinement` | [Lean file](../../lib/TopComb/HypergraphClosure/Homology.lean) | [Audit](../../lib/Audit/HypergraphClosure.lean) |
| `TopComb.HypergraphClosure.dual_iso` | [Lean file](../../lib/TopComb/HypergraphClosure/Homology.lean) | [Audit](../../lib/Audit/HypergraphClosure.lean) |
| `TopComb.HypergraphClosure.dual_equiv` | [Lean file](../../lib/TopComb/HypergraphClosure/Homology.lean) | [Audit](../../lib/Audit/HypergraphClosure.lean) |
| `TopComb.HypergraphClosure.upperClosure` | [Lean file](../../lib/TopComb/HypergraphClosure/Upper.lean) | [Audit](../../lib/Audit/HypergraphClosure.lean) |
| `TopComb.HypergraphClosure.MHyp.map_upper` | [Lean file](../../lib/TopComb/HypergraphClosure/Upper.lean) | [Audit](../../lib/Audit/HypergraphClosure.lean) |
| `TopComb.HypergraphClosure.integral` | [Lean file](../../lib/TopComb/HypergraphClosure/Homology.lean) | [Audit](../../lib/Audit/HypergraphClosure.lean) |
| `TopComb.HypergraphClosure.nerve_iso` | [Lean file](../../lib/TopComb/HypergraphClosure/Homology.lean) | [Audit](../../lib/Audit/HypergraphClosure.lean) |
| `TopComb.HypergraphClosure.MHyp.nerve_eq` | [Lean file](../../lib/TopComb/HypergraphClosure/Upper.lean) | [Audit](../../lib/Audit/HypergraphClosure.lean) |
| `TopComb.HypergraphClosure.Hyp.resHomology` | [Lean file](../../lib/TopComb/HypergraphClosure/Subdivision.lean) | [Audit](../../lib/Audit/HypergraphCompletion.lean) |
| `TopComb.HypergraphClosure.Hyp.edgeOrder_eq_restricted` | [Lean file](../../lib/TopComb/HypergraphClosure/Subdivision.lean) | [Audit](../../lib/Audit/HypergraphCompletion.lean) |
| `TopComb.HypergraphClosure.Hyp.res_betti_zero_le` | [Lean file](../../lib/TopComb/HypergraphClosure/Components.lean) | [Audit](../../lib/Audit/HypergraphCompletion.lean) |
| `TopComb.HypergraphClosure.Hyp.res_betti_zero_eq` | [Lean file](../../lib/TopComb/HypergraphClosure/Components.lean) | [Audit](../../lib/Audit/HypergraphCompletion.lean) |
| `TopComb.HypergraphClosure.edgeOrderFunctor` | [Lean file](../../lib/TopComb/HypergraphClosure/Subdivision.lean) | [Audit](../../lib/Audit/HypergraphCompletion.lean) |
| `TopComb.HypergraphClosure.edgeOrderHomology_eq` | [Lean file](../../lib/TopComb/HypergraphClosure/Subdivision.lean) | [Audit](../../lib/Audit/HypergraphCompletion.lean) |
| `TopComb.HypergraphClosure.Hyp.relHomology` | [Lean file](../../lib/TopComb/HypergraphClosure/Subdivision.lean) | [Audit](../../lib/Audit/HypergraphCompletion.lean) |
| `TopComb.HypergraphClosure.Hyp.polarHomology` | [Lean file](../../lib/TopComb/HypergraphClosure/Polar.lean) | [Audit](../../lib/Audit/HypergraphCompletion.lean) |
| `TopComb.HypergraphClosure.polarFunctor` | [Lean file](../../lib/TopComb/HypergraphClosure/Polar.lean) | [Audit](../../lib/Audit/HypergraphCompletion.lean) |
| `TopComb.HypergraphClosure.Hyp.map_polar` | [Lean file](../../lib/TopComb/HypergraphClosure/Polar.lean) | [Audit](../../lib/Audit/HypergraphCompletion.lean) |
| `TopComb.HypergraphClosure.MHyp.pathHomology` | [Lean file](../../lib/TopComb/HypergraphClosure/PathHomology.lean) | [Audit](../../lib/Audit/HypergraphCompletion.lean) |
| `TopComb.HypergraphClosure.pathHomology_of_maximalEdges` | [Lean file](../../lib/TopComb/HypergraphClosure/PathHomology.lean) | [Audit](../../lib/Audit/HypergraphCompletion.lean) |
| `TopComb.HypergraphClosure.pathHomology_of_mutual_refinement` | [Lean file](../../lib/TopComb/HypergraphClosure/PathHomology.lean) | [Audit](../../lib/Audit/HypergraphCompletion.lean) |
| `TopComb.HypergraphClosure.MHyp.weightedPersistence` | [Lean file](../../lib/TopComb/HypergraphClosure/WeightedNerve.lean) | [Audit](../../lib/Audit/HypergraphCompletion.lean) |
| `TopComb.HypergraphClosure.MHyp.WeightedIso.reconstruct` | [Lean file](../../lib/TopComb/HypergraphClosure/Reconstruction.lean) | [Audit](../../lib/Audit/HypergraphCompletion.lean) |
| `TopComb.HypergraphClosure.MHyp.WeightedIso.exists_vertex_equiv` | [Lean file](../../lib/TopComb/HypergraphClosure/Reconstruction.lean) | [Audit](../../lib/Audit/HypergraphCompletion.lean) |
| `TopComb.HypergraphClosure.MHyp.nerve_inversion` | [Lean file](../../lib/TopComb/HypergraphClosure/Reconstruction.lean) | [Audit](../../lib/Audit/HypergraphCompletion.lean) |
| `TopComb.HypergraphClosure.MHyp.weighted_inversion` | [Lean file](../../lib/TopComb/HypergraphClosure/Reconstruction.lean) | [Audit](../../lib/Audit/HypergraphCompletion.lean) |

## Differences from the paper

Propositions 7 to 10 are known facts or direct consequences of known facts, as the survey says:
Proposition 8 is the duality theorem of Dowker, and Proposition 9 follows from a theorem of
Robinson. The formal proofs of Propositions 8 and 10 use the duality theorem from the library, as
the survey uses the literature. The library version gives a homotopy equivalence.

Being in the same hyperblock is defined as having the same upper closure. The survey also mentions
the hypergraph of maximal edges, which is determined by the upper closure.

Proposition 9 is proved directly for hypergraphs with multiple edges. The survey first collapses
multiple edges.

The homology has coefficients in an arbitrary ring. The survey works with coefficients modulo 2
unless it says otherwise.

Empty edges, multiple edges and hypergraphs without any incidence are included in Propositions 8 and
10.

Proposition 13 assumes that all edges are nonempty. In Proposition 16 the rank of the homology in
degree zero is taken over any nontrivial commutative ring; the equality uses the hypothesis that no
edge lies below two distinct toplexes, as printed.

Relative homology is the homology of the cokernel of the inclusion of ordered chain complexes. The
vertices of the polar complex are pairs of a vertex and a sign. Proposition 25 is stated for the
subcategory of injective morphisms, as printed.

In Proposition 34 the vertex set is fixed; words shorter than the density are allowed vacuously, as
Definition 32 reads. With this reading a change of the vertex set could change the homology in
degree zero, and the printed proposition keeps the vertex set.

Proposition 37 is proved for multihypergraphs, with a singleton of weight zero in the weighted nerve
for each empty edge. Definition 44 uses all nonnegative integer thresholds in decreasing order;
these suffice because the weights are cardinalities.


## Not formalized

- The example calculations and tables, and the comparison of the theories in Section 4.
- The embedded homology in Section 3.5, the categorification in Section 3.8 and the other
  topological notions in Section 3.9, which have no numbered results.
- The research questions in Section 5.

## Sources consulted

- arXiv:2409.18310v2 (full text)
