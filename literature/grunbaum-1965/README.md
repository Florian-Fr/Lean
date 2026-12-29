# On the facial structure of convex polytopes

Branko Grünbaum, *On the facial structure of convex polytopes*, Bull. Amer. Math. Soc. 71 (1965),
559–560.

Source: doi:10.1090/S0002-9904-1965-11329-5 — https://doi.org/10.1090/S0002-9904-1965-11329-5

Formalized in this collection; the authors of the paper were not involved.

The face complex of every d-dimensional convex polytope refines the face complex of the d-simplex.
Therefore the k-skeleton of a d-polytope contains a refinement of the k-skeleton of the simplex, and
polytopes of dimension 2n+1 and of dimension at least 2n+2 never have homeomorphic n-skeleta. All
numbered results: Theorem 1, Theorem 1*, Corollaries 1 and 2, and Theorem 2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.Polytopes.isRefinement_faceComplex` | proved | For every d-polytope P there is a homeomorphism from P to the d-simplex such that the preimage of every face of the simplex is the union of the cells of a subcomplex of the face complex of P. |
| Theorem 1* | `TopComb.Polytopes.isRefinement_properFaceComplex` | proved | The boundary complex of a d-polytope is a refinement of the boundary complex of the d-simplex. |
| Corollary 1 | `TopComb.Polytopes.isTopologicalMinorOf_graph` | proved | The graph of a d-polytope contains a subdivision of the complete graph with d + 1 vertices, as a statement on graphs with internally disjoint paths. |
| Corollary 2 | `TopComb.Polytopes.exists_isRefinement_skeleton` | proved | For 0 ≤ k ≤ d the k-skeleton of a d-polytope contains a subcomplex that is a refinement of the k-skeleton of the d-simplex. |
| Theorem 2 | `TopComb.Polytopes.isEmpty_homeomorph_skeleton` | proved | The n-skeleton of a (2n+1)-polytope is not homeomorphic to the n-skeleton of a d-polytope with d ≥ 2n + 2. The case n = 0 is included. |
| Theorem 2 (injective maps) | `TopComb.Polytopes.not_injective_skeleton` | proved | There is not even a continuous injective map from the n-skeleton of a d-polytope with d ≥ 2n + 2 to the n-skeleton of a (2n+1)-polytope. |
| Embedding of skeleta used for Theorem 2 | `TopComb.Polytopes.exists_injective_skeleton_euclideanSpace` | proved | For k < N the k-skeleton of an (N+1)-polytope has a continuous injective map to ℝᴺ. |
| Coordinates used for Theorem 1 | `TopComb.PolytopeTverberg.exists_isSimplexCoordinates` | proved | The homeomorphism of Theorem 1, constructed by induction on the dimension, with the smallest face of the polytope that contains the image of a point. |
| Coordinates used for Corollary 2 | `TopComb.PolytopeTverberg.IsSimplexCoordinates.exists_isRefinement` | proved | Such a homeomorphism maps a subcomplex of the k-skeleton of the polytope onto the k-skeleton of the simplex. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytopes.isRefinement_faceComplex` | [Lean file](../../lib/TopComb/Polytopes/SimplexRefinement.lean) | [Audit](../../lib/Audit/SimplexRefinement.lean) |
| `TopComb.Polytopes.isRefinement_properFaceComplex` | [Lean file](../../lib/TopComb/Polytopes/SimplexRefinement.lean) | [Audit](../../lib/Audit/SimplexRefinement.lean) |
| `TopComb.Polytopes.isTopologicalMinorOf_graph` | [Lean file](../../lib/TopComb/Polytopes/SkeletonEmbeddings.lean) | [Audit](../../lib/Audit/SimplexRefinement.lean) |
| `TopComb.Polytopes.exists_isRefinement_skeleton` | [Lean file](../../lib/TopComb/Polytopes/SimplexRefinement.lean) | [Audit](../../lib/Audit/SimplexRefinement.lean) |
| `TopComb.Polytopes.isEmpty_homeomorph_skeleton` | [Lean file](../../lib/TopComb/Polytopes/SkeletonEmbeddings.lean) | [Audit](../../lib/Audit/SimplexRefinement.lean) |
| `TopComb.Polytopes.not_injective_skeleton` | [Lean file](../../lib/TopComb/Polytopes/SkeletonEmbeddings.lean) | [Audit](../../lib/Audit/SimplexRefinement.lean) |
| `TopComb.Polytopes.exists_injective_skeleton_euclideanSpace` | [Lean file](../../lib/TopComb/Polytopes/SkeletonEmbeddings.lean) | [Audit](../../lib/Audit/SimplexRefinement.lean) |
| `TopComb.PolytopeTverberg.exists_isSimplexCoordinates` | [Lean file](../../lib/TopComb/Polytope/SimplexCoordinates.lean) | [Audit](../../lib/Audit/SimplexRefinement.lean) |
| `TopComb.PolytopeTverberg.IsSimplexCoordinates.exists_isRefinement` | [Lean file](../../lib/TopComb/Polytopes/SimplexRefinement.lean) | [Audit](../../lib/Audit/SimplexRefinement.lean) |

## Differences from the paper

The empty face is not a cell of the formal complexes, and the polytopes are not empty. In the paper
every complex contains the empty face.

The paper embeds the n-skeleton of a (2n+1)-polytope in ℝ²ⁿ with a Schlegel diagram. The Lean proof
uses the central projection of the boundary to a sphere and a stereographic projection.

The theorem of Flores on the n-skeleton of the (2n+2)-simplex, which the paper cites, is a theorem
of the library.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- Printed paper (full text, pp. 559–560)
