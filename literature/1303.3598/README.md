# The Hirsch conjecture holds for normal flag complexes

Karim A. Adiprasito, Bruno Benedetti, *The Hirsch conjecture holds for normal flag complexes*, arXiv
(2013).

Source: arXiv:1303.3598 — https://arxiv.org/abs/1303.3598

Formalized in this collection; the authors of the paper were not involved.

The Hirsch conjecture bounds the number of steps that are needed to walk from one facet of a
simplicial polytope to another. It does not hold in general. The paper proves the bound for flag
polytopes, and more generally for all flag complexes in which the links of faces of codimension at
least two are connected. Any two facets are joined by a path that never returns to a vertex that it
has left. Theorem 1.4, Corollaries 1.5, 1.6 and 1.9 and Lemma 1.15, with the combinatorial proof of
Section 4.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.4, non-revisiting paths | `TopComb.FacetPaths.IsNormalComplex.hasNonRevisitingPaths` | proved | Any two facets of a normal flag complex are joined by a path in the dual graph such that for each vertex v the facets on the path that contain v are consecutive. |
| Theorem 1.4, the diameter | `TopComb.FacetPaths.IsNormalComplex.ediam_dualGraph_le` | proved | The dual graph of a finite normal flag complex of dimension d with n vertices has diameter at most n − (d + 1). |
| Corollary 1.5 | `TopComb.FacetPaths.hasNonRevisitingPaths_of_chartedSpace` | proved | A flag triangulation of a connected manifold without boundary has the non-revisiting path property and satisfies the Hirsch bound. |
| Corollary 1.5, manifolds with boundary | `TopComb.FacetPaths.hasNonRevisitingPaths_of_chartedSpace_halfSpace` | proved | The same holds for flag triangulations of connected manifolds with boundary. |
| Corollary 1.6 | `TopComb.FacetPaths.hasNonRevisitingPaths_boundaryComplex` | proved | A flag simplicial polytope of dimension d ≥ 1 with N vertices has the non-revisiting path property, and the diameter of its facet-ridge graph is at most N − d. |
| Corollary 1.9 | `TopComb.FacetPaths.hasNonRevisitingPaths_barycentricSubdivision` | proved | The barycentric subdivision of a triangulation of a connected manifold without boundary satisfies the Hirsch bound. |
| Corollary 1.9, manifolds with boundary | `TopComb.FacetPaths.hasNonRevisitingPaths_barycentricSubdivision_halfSpace` | proved | The same holds for connected manifolds with boundary. |
| Lemma 1.15 | `TopComb.FacetPaths.HasNonRevisitingPaths.ediam_dualGraph_le` | proved | A finite complex with the non-revisiting path property satisfies the Hirsch bound. |
| Section 1, connected links | `TopComb.FacetPaths.isNormalComplex_iff` | proved | A pure complex is normal if and only if the links of all faces of codimension at least two are connected. |
| Section 1, pseudomanifolds | `TopComb.FacetPaths.isNormalComplex_of_isNormalPseudomanifold` | proved | Normal pseudomanifolds are normal complexes. |
| Section 1, Cohen–Macaulay complexes | `TopComb.FacetPaths.isNormalComplex_of_isBuchsbaum` | proved | A pure connected Buchsbaum complex is normal. The Cohen–Macaulay complexes of positive dimension are of this form. |
| Section 4, combinatorial segments | `TopComb.FacetPaths.IsFlagFamily.exists_walk_to_set` | proved | From each facet there is a non-revisiting path to a given set of vertices whose last facet contains each vertex of the path that belongs to the set or is a neighbor of its end point. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FacetPaths.IsNormalComplex.hasNonRevisitingPaths` | [Lean file](../../lib/TopComb/FacetPaths/NormalComplexes.lean) | [Audit](../../lib/Audit/NormalFlagComplexes.lean) |
| `TopComb.FacetPaths.IsNormalComplex.ediam_dualGraph_le` | [Lean file](../../lib/TopComb/FacetPaths/NormalComplexes.lean) | [Audit](../../lib/Audit/NormalFlagComplexes.lean) |
| `TopComb.FacetPaths.hasNonRevisitingPaths_of_chartedSpace` | [Lean file](../../lib/TopComb/FacetPaths/Manifolds.lean) | [Audit](../../lib/Audit/NormalFlagComplexes.lean) |
| `TopComb.FacetPaths.hasNonRevisitingPaths_of_chartedSpace_halfSpace` | [Lean file](../../lib/TopComb/FacetPaths/Manifolds.lean) | [Audit](../../lib/Audit/NormalFlagComplexes.lean) |
| `TopComb.FacetPaths.hasNonRevisitingPaths_boundaryComplex` | [Lean file](../../lib/TopComb/FacetPaths/Manifolds.lean) | [Audit](../../lib/Audit/NormalFlagComplexes.lean) |
| `TopComb.FacetPaths.hasNonRevisitingPaths_barycentricSubdivision` | [Lean file](../../lib/TopComb/FacetPaths/Manifolds.lean) | [Audit](../../lib/Audit/NormalFlagComplexes.lean) |
| `TopComb.FacetPaths.hasNonRevisitingPaths_barycentricSubdivision_halfSpace` | [Lean file](../../lib/TopComb/FacetPaths/Manifolds.lean) | [Audit](../../lib/Audit/NormalFlagComplexes.lean) |
| `TopComb.FacetPaths.HasNonRevisitingPaths.ediam_dualGraph_le` | [Lean file](../../lib/TopComb/FacetPaths/NormalComplexes.lean) | [Audit](../../lib/Audit/NormalFlagComplexes.lean) |
| `TopComb.FacetPaths.isNormalComplex_iff` | [Lean file](../../lib/TopComb/FacetPaths/NormalComplexes.lean) | [Audit](../../lib/Audit/NormalFlagComplexes.lean) |
| `TopComb.FacetPaths.isNormalComplex_of_isNormalPseudomanifold` | [Lean file](../../lib/TopComb/FacetPaths/Manifolds.lean) | [Audit](../../lib/Audit/NormalFlagComplexes.lean) |
| `TopComb.FacetPaths.isNormalComplex_of_isBuchsbaum` | [Lean file](../../lib/TopComb/FacetPaths/Manifolds.lean) | [Audit](../../lib/Audit/NormalFlagComplexes.lean) |
| `TopComb.FacetPaths.IsFlagFamily.exists_walk_to_set` | [Lean file](../../lib/TopComb/FacetPaths/CombinatorialSegments.lean) | [Audit](../../lib/Audit/NormalFlagComplexes.lean) |

## Differences from the paper

The proof is the combinatorial one of Section 4 of the paper.

The non-revisiting paths exist in infinite complexes as well.

For manifolds with boundary the dimension in the statement is the dimension of the complex.

A triangulation of a manifold is a finite complex with a homeomorphism from its polyhedron to the
manifold.


## Not formalized

- The geometric proof of Section 3 with the right-angled metric, and the results on CAT(1) spaces in
  that section.
- The theorem of Provan and Billera on derived subdivisions of shellable complexes, which is quoted
  in Remark 1.7.

## Sources consulted

- arXiv:1303.3598v3 (full text)
