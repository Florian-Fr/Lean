# Sperner labellings: a combinatorial approach

Frédéric Meunier, *Sperner labellings: a combinatorial approach*, Journal of Combinatorial Theory,
Series A 113(7), 1462–1475 (2006).

Formalized in this collection; the authors of the paper were not involved.

A lower bound for the number of fully labelled simplices in a Sperner labelling of a triangulated
polytope or polytopal body that involves the vertex degrees. Theorem 1 for simplicial polytopes and
for pseudomanifolds with simplicial boundary pattern, Proposition 1, and the bound n − d for all
polytopes.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, simplicial polytopes | `TopComb.Polytope.ncard_extremePoints_add_le_rainbowColorSets` | proved-weaker | For a simplicial d-polytope, d ≥ 2, with n vertices, each on at least δ edges, the fully labelled simplices of a finite triangulation have at least n + ⌈δ/d⌉ − d − 1 different sets of labels. The printed theorem allows all polytopes, and polytopal bodies. |
| Theorem 1, simplicial boundary | `TopComb.Pseudomanifold.numVertices_add_le_rainbowColorSets` | proved-weaker | The same bound for a finite weak pseudomanifold whose boundary is a carried subdivision of a closed simplicial pseudomanifold. |
| Theorem 1, degree of one vertex | `TopComb.Pseudomanifold.exists_numVertices_add_degree_le_rainbowColorSets` | proved-weaker | For a simplicial boundary pattern the bound holds with the degree of some vertex in place of the least degree. |
| Proposition 1 | `TopComb.Pseudomanifold.exists_card_biUnion_add_card_filter_le` | proved | A nonempty strongly connected family D of (d + 1)-sets has a vertex v with \|⋃D\| + \|{S ∈ D : v ∈ S}\| ≤ \|D\| + d + 1. The printed bound has ⌈deg/d⌉ for the least degree; it follows, since each member of D that contains v has d further vertices. |
| Theorem 4 and Corollary 1, simplicial boundary | `TopComb.Pseudomanifold.exists_stronglyConnected_subfamily` | proved-weaker | If the mod 2 boundary of a finite family of (n + 2)-sets is the set of facets of a closed pseudomanifold, then a strongly connected subfamily exists such that each of these facets lies in one of its members. The paper has quasi-triangulations of polytopal bodies and an odd number of such components. |
| Theorem 2, simplicial boundary | `TopComb.Pseudomanifold.odd_ncard_rainbowFacet_superset_iff` | proved-weaker | A set of d labels lies in the label sets of an odd number of fully labelled simplices if and only if it is a facet of the boundary complex. |
| Bound n − d for polytopes (theorem of De Loera, Peterson and Su, quoted in the introduction) | `TopComb.Polytope.polytopal_sperner` | proved | A Sperner labelling of a triangulated d-polytope with n vertices has at least n − d fully labelled simplices, for all polytopes. For d ≥ 2 it is weaker than Theorem 1. |
| Bound n − d, topological form | `TopComb.Polytope.card_le_card_rainbow_of_homeomorph` | proved | The bound for triangulated spaces homeomorphic to the polytope. |
| Atanassov’s conjecture for polygons (quoted in the introduction) | `TopComb.Polytope.atanassov` | proved | The case of polygons. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytope.ncard_extremePoints_add_le_rainbowColorSets` | [Lean file](../../lib/TopComb/Polytope/RainbowDegree.lean) | [Audit](../../lib/Audit/RainbowDegree.lean) |
| `TopComb.Pseudomanifold.numVertices_add_le_rainbowColorSets` | [Lean file](../../lib/TopComb/Combinatorics/Pseudomanifold/RainbowDegree.lean) | [Audit](../../lib/Audit/RainbowDegree.lean) |
| `TopComb.Pseudomanifold.exists_numVertices_add_degree_le_rainbowColorSets` | [Lean file](../../lib/TopComb/Combinatorics/Pseudomanifold/RainbowDegree.lean) | [Audit](../../lib/Audit/RainbowDegree.lean) |
| `TopComb.Pseudomanifold.exists_card_biUnion_add_card_filter_le` | [Lean file](../../lib/TopComb/Combinatorics/Pseudomanifold/RainbowDegree.lean) | [Audit](../../lib/Audit/RainbowDegree.lean) |
| `TopComb.Pseudomanifold.exists_stronglyConnected_subfamily` | [Lean file](../../lib/TopComb/Combinatorics/Pseudomanifold/RainbowDegree.lean) | [Audit](../../lib/Audit/RainbowDegree.lean) |
| `TopComb.Pseudomanifold.odd_ncard_rainbowFacet_superset_iff` | [Lean file](../../lib/TopComb/Combinatorics/Pseudomanifold/RainbowDegree.lean) | [Audit](../../lib/Audit/RainbowDegree.lean) |
| `TopComb.Polytope.polytopal_sperner` | [Lean file](../../lib/TopComb/Polytope/Sperner.lean) | [Audit](../../lib/Audit/PolytopeSperner.lean) |
| `TopComb.Polytope.card_le_card_rainbow_of_homeomorph` | [Lean file](../../lib/TopComb/Polytope/TopologicalSperner.lean) | [Audit](../../lib/Audit/TopologicalSperner.lean) |
| `TopComb.Polytope.atanassov` | [Lean file](../../lib/TopComb/Polytope/TopologicalSperner.lean) | [Audit](../../lib/Audit/TopologicalSperner.lean) |

## Differences from the paper

The Lean theorems with vertex degrees assume that the boundary is simplicial. The paper has
polytopal bodies, that is, polytopal complexes in ℝᵈ whose boundary is strongly connected with every
(d − 2)-face in exactly two boundary facets.

The Lean theorems assume d ≥ 2, where every vertex of the boundary has degree at least d. For d = 1
the boundary has no edges.

The bound n − d is a theorem of De Loera, Peterson and Su that the paper quotes and refines.


## Not formalized

- Theorem 1 for polytopes with faces that are not simplices and for polytopal bodies.
- Proposition 2, Theorem 3, and Theorems 2 and 4 for quasi-triangulations of polytopal bodies.

## Sources consulted

- Author’s manuscript, dated 30 January 2006
