# Skeleton Chordalities

Bruno Benedetti, Marta Pavelka, *Skeleton Chordalities*, preprint (2026).

Source: arXiv:2607.21166 — https://arxiv.org/abs/2607.21166

Formalized in this collection; the authors of the paper were not involved.

A graph is chordal if its vertices can be ordered so that the smaller neighbors of each vertex form
a clique. The paper studies five versions of this condition for simplicial complexes, in which one
order of the vertices serves the faces of all dimensions. For the strongest of them,
skeleton-E-chordality, the Alexander dual is vertex-decomposable. The converse holds for subflag
complexes, in which every clique with at most dim + 1 vertices is a face. Further theorems treat
simplicial vertices, splittings along cliques, deletions above faces, interval complexes and
geometric chordality. Main Theorems I to V, that is, Theorems 40, 50 and 126, Corollary 117, Theorem
88(II) and Theorem 91(i) and (ii). Theorems 134 and 140 and Corollaries 41, 135 and 142 are included
as well.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Main Theorem I(i), Theorem 126 | `TopComb.SkeletonChordal.Chordal.decomposable` | proved | The Alexander dual of a skeleton-E-chordal complex is vertex-decomposable. Neither complex has to be pure, and the ground set of the dual may contain further points. |
| Main Theorem I(ii) | `TopComb.SkeletonChordal.Decomposable.clique` | proved | If the Alexander dual is vertex-decomposable, the complex is skeleton-clique-chordal. |
| Main Theorem I, subflag complexes | `TopComb.SkeletonChordal.Subflag.decomposable_iff` | proved | For a subflag complex each of the five skeleton chordalities is equivalent to the vertex decomposability of the Alexander dual. |
| Lemma 125 | `TopComb.SkeletonChordal.Simplicial.shedding` | proved | A skeleton-very-weakly-simplicial vertex of a complex satisfies the shedding condition in the Alexander dual, if all points of the ground set are vertices of the complex. |
| Theorem 134 | `TopComb.SkeletonChordal.clique_of_sequential` | proved | If the Alexander dual is sequentially Cohen–Macaulay over a field, the complex is skeleton-clique-chordal. |
| Corollary 135 | `TopComb.SkeletonChordal.Subflag.tfae` | proved | For a subflag complex the following are equivalent: skeleton-clique-chordality, skeleton-E-chordality, and for the Alexander dual vertex decomposability, shellability, and sequential Cohen–Macaulayness over every field or over some field. |
| Corollary 135, (c) implies (d) | `TopComb.SkeletonChordal.Decomposable.shellings` | proved | A vertex-decomposable complex is shellable, and so is each of its pure skeleta. |
| Corollary 135, (c) implies (e) | `TopComb.SkeletonChordal.Decomposable.sequential` | proved | A vertex-decomposable complex is sequentially Cohen–Macaulay over every commutative ring. |
| Main Theorem II | `TopComb.SkeletonChordal.Subflag.decomposition` | proved | A subflag complex is skeleton-E-chordal if and only if its 1-skeleton is complete or it is the union of two proper induced skeleton-E-chordal subcomplexes that meet in a complex whose 1-skeleton is a clique. |
| Main Theorem II, Corollary 117, equivalent conditions | `TopComb.SkeletonChordal.Subflag.chordal_iff` | proved | For subflag complexes each of the five skeleton chordalities is equivalent to skeleton-clique-chordality. |
| Corollary 117 | `TopComb.SkeletonChordal.Subflag.split_iff` | proved | The splitting criterion for each of the five skeleton chordalities, if the 1-skeleton is not complete. |
| Lemma 111 | `TopComb.SkeletonChordal.Chordal.nonadjacent` | proved | A skeleton-clique-chordal complex whose 1-skeleton is not complete has two skeleton-clique-simplicial vertices that are not joined by an edge. |
| Main Theorem III | `TopComb.SkeletonChordal.emtander_iff` | proved | A complex is skeleton-E-chordal if and only if every nonempty induced subcomplex has a skeleton-E-simplicial vertex. |
| Theorem 50 | `TopComb.SkeletonChordal.chordal_iff` | proved | The same characterization for each of the five skeleton chordalities. |
| Main Theorem IV, E-chordal complexes | `TopComb.SkeletonChordal.FacetChordal.vertex` | proved | Every pure E-chordal complex is vertex-chordal. |
| Theorem 88(II) | `TopComb.SkeletonChordal.vertex_iff` | proved | A pure complex is vertex-chordal if and only if it is E-chordal. |
| Main Theorem IV, Theorem 91(ii) | `TopComb.SkeletonChordal.FacetChordal.weak_vertex` | proved | Every pure mid-chordal complex is weakly-vertex-chordal. |
| Main Theorem IV, Theorem 91(i) | `TopComb.SkeletonChordal.FacetChordal.weak_ridge` | proved | Every pure very-weakly-chordal complex of positive dimension is weakly-ridge-chordal. |
| Main Theorem V, Theorem 40(i) | `TopComb.SkeletonChordal.UnitInterval.chordal` | proved | Every unit-interval complex is skeleton-E-chordal. |
| Main Theorem V, Theorem 40(ii) | `TopComb.SkeletonChordal.Underclosed.chordal` | proved | Every underclosed complex is skeleton-weakly-chordal. |
| Theorem 40, strictness | `TopComb.SkeletonChordal.strict_interval` | proved | In each dimension d ≥ 1 there is a complex that is skeleton-E-chordal and not underclosed, hence not unit-interval. |
| Corollary 41 | `TopComb.SkeletonChordal.Underclosed.weaklyClosed` | proved | Every underclosed complex is weakly-closed. |
| Corollary 41, converse | `TopComb.SkeletonChordal.weaklyClosed_not_underclosed` | proved | There is a complex on six vertices that is weakly-closed and skeleton-E-chordal, but not underclosed. |
| Theorem 140 | `TopComb.SkeletonChordal.geometric_of_layer_cm` | proved | Let the complex have n vertices. If the pure skeleton of dimension n − d − 2 of the Alexander dual is Cohen–Macaulay over a field, the complex is geometrically-d-chordal. |
| Corollary 142 | `TopComb.SkeletonChordal.geochordal_of_sequential` | proved | If the Alexander dual is sequentially Cohen–Macaulay over a field, the complex is geometrically-d-chordal for all d ≥ 1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.SkeletonChordal.Chordal.decomposable` | [Lean file](../../lib/TopComb/SkeletonChordal/Forward.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.Decomposable.clique` | [Lean file](../../lib/TopComb/SkeletonChordal/Converse.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.Subflag.decomposable_iff` | [Lean file](../../lib/TopComb/SkeletonChordal/Converse.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.Simplicial.shedding` | [Lean file](../../lib/TopComb/SkeletonChordal/Forward.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.clique_of_sequential` | [Lean file](../../lib/TopComb/SkeletonChordal/Sequential.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.Subflag.tfae` | [Lean file](../../lib/TopComb/SkeletonChordal/Sequential.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.Decomposable.shellings` | [Lean file](../../lib/TopComb/SkeletonChordal/Shelling.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.Decomposable.sequential` | [Lean file](../../lib/TopComb/SkeletonChordal/Shelling.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.Subflag.decomposition` | [Lean file](../../lib/TopComb/SkeletonChordal/Splitting.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.Subflag.chordal_iff` | [Lean file](../../lib/TopComb/SkeletonChordal/Subflag.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.Subflag.split_iff` | [Lean file](../../lib/TopComb/SkeletonChordal/Splitting.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.Chordal.nonadjacent` | [Lean file](../../lib/TopComb/SkeletonChordal/Splitting.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.emtander_iff` | [Lean file](../../lib/TopComb/SkeletonChordal/Elimination.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.chordal_iff` | [Lean file](../../lib/TopComb/SkeletonChordal/Elimination.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.FacetChordal.vertex` | [Lean file](../../lib/TopComb/SkeletonChordal/Reductions.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.vertex_iff` | [Lean file](../../lib/TopComb/SkeletonChordal/Vertex.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.FacetChordal.weak_vertex` | [Lean file](../../lib/TopComb/SkeletonChordal/Reductions.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.FacetChordal.weak_ridge` | [Lean file](../../lib/TopComb/SkeletonChordal/Reductions.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.UnitInterval.chordal` | [Lean file](../../lib/TopComb/SkeletonChordal/Interval.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.Underclosed.chordal` | [Lean file](../../lib/TopComb/SkeletonChordal/Interval.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.strict_interval` | [Lean file](../../lib/TopComb/SkeletonChordal/Strict.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.Underclosed.weaklyClosed` | [Lean file](../../lib/TopComb/SkeletonChordal/Closed.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.weaklyClosed_not_underclosed` | [Lean file](../../lib/TopComb/SkeletonChordal/ConePath.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.geometric_of_layer_cm` | [Lean file](../../lib/TopComb/SkeletonChordal/Geometric.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |
| `TopComb.SkeletonChordal.geochordal_of_sequential` | [Lean file](../../lib/TopComb/SkeletonChordal/Geometric.lean) | [Audit](../../lib/Audit/SkeletonChordal.lean) |

## Differences from the paper

A complex is a family of finite sets that is closed under subsets, together with a finite ground
set. Points of the ground set that are not vertices of the complex are allowed, except in Corollary
135 and Lemma 125. The Alexander dual is taken in the ground set.

A labeling is an injective map to the natural numbers. The conditions depend only on the order of
the labels.

A pure complex is given by its facets, which all have d + 1 vertices. A reduction to dimension at
most j < d then deletes all facets.

Sequentially Cohen–Macaulay means that all pure skeleta are Cohen–Macaulay. The paper quotes a
theorem of Duval for this property.

Main Theorem I(ii) has a direct proof by induction on the vertex decomposition. The paper derives it
from Theorem 134. The proof of Theorem 134 follows the paper.

In Theorem 40(ii) a single exchange of vertices gives the smaller face. The paper takes the smallest
vertices of the union of the two faces.

The strictness in Theorem 40 is shown with a subdivided star with three leaves and a disjoint
simplex. The paper has other examples.

For Corollary 41 the cone over a path with five vertices takes the place of the complex with seven
vertices from the literature.

The proof of Theorem 140 differs from the paper. It uses the theorem of Adiprasito, Nevo and Samper
on complexes with missing faces of one dimension: the fundamental cycle of a sphere in the complex
is a boundary on the vertices of the sphere. The paper applies Alexander duality to a link in the
pure skeleton of the dual and does not use resolutions.

Theorem 140 has no condition on the dimension of the complex. The paper assumes that the dimension
is at least d.


## Not formalized

- Theorem 88(I) on complexes that are not pure, with the strictness of both inclusions.
- Theorem 91(iii), that mid-chordality and ridge-chordality are independent, and the examples for
  the converses of (i) and (ii).
- The hierarchies and the table of implications in Theorems 13 to 15 with the examples that separate
  the properties.
- The example in Theorem 126 for its converse, and Corollary 127. Corollary 128 and Corollary 136 on
  graphs are not separate statements; except for the addition on minimal nonfaces of equal dimension
  they follow from Theorem 126 and Corollary 135.
- Theorem 131 and Corollary 132 on strongly connected complexes.
- Theorems 83, 115 and 116 as separate statements, and the sections on W-chordality, collapsibility
  and stability under cones and links.
- The proofs in Section 6 of the theorems of Nikseresht and of Bigdeli and Faridi on
  ridge-chordality.

## Sources consulted

- arXiv:2607.21166v3 (full text)
