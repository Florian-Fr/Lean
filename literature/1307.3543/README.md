# A Short Proof that the Extension Complexity of the Correlation Polytope Grows Exponentially

Volker Kaibel, Stefan Weltge, *A Short Proof that the Extension Complexity of the Correlation
Polytope Grows Exponentially*, Discrete & Computational Geometry 53 (2015), 396–401 (2013).

Source: arXiv:1307.3543 — https://arxiv.org/abs/1307.3543

Formalized in this collection; the authors of the paper were not involved.

The correlation polytope is the convex hull of the matrices xxᵀ for all 0/1-vectors x of length n.
Every polyhedron that is mapped onto it by an affine map has at least 1.5^n facets. Theorem 1,
Lemmas 1 and 2, and the bounds for the unique-disjointness matrix in the abstract and in Section 3.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.Polytopes.le_extensionComplexity_correlationPolytope` | proved | For n ≥ 1 the extension complexity of the correlation polytope is at least (3/2)^n. |
| Theorem 1, polyhedra | `TopComb.Polytopes.le_ncard_facets_of_image_eq_correlationPolytope` | proved | A polyhedron, bounded or not, that an affine map sends onto the correlation polytope has at least (3/2)^n facets. |
| Extension complexity | `TopComb.Polytopes.extensionComplexity_le` | proved | Every polyhedron over a set P has at least as many facets as the extension complexity of P. |
| Extension complexity, minimum | `TopComb.Polytopes.exists_extension` | proved | For a polytope the minimum in the definition of the extension complexity is attained. |
| Lemma 1 | `TopComb.Polytopes.exists_isFace_correlationPolytope` | proved | For every set a the correlation polytope has a face that contains the vertex of b if and only if a and b have exactly one common element. |
| Lemma 2 | `TopComb.Polytopes.isRectangleCovering_facets` | proved | The facets of a polyhedron over the correlation polytope give a covering of the pairs of disjoint sets. |
| Proof of Theorem 1, valid sets | `TopComb.UniqueDisjointness.IsValid.card_le` | proved | A valid set of pairs of disjoint subsets of an n-element set has at most 2^n elements. |
| Proof of Theorem 1, coverings | `TopComb.UniqueDisjointness.le_card_of_covering` | proved | A covering of the pairs of disjoint sets by valid sets has at least (3/2)^n members. |
| Abstract, rectangle covering number | `TopComb.UniqueDisjointness.le_rectangleCoverNumber` | proved | The rectangle covering number of the unique-disjointness matrix is at least (3/2)^n. |
| Abstract, communication complexity | `TopComb.UniqueDisjointness.le_logb_rectangleCoverNumber` | proved | The binary logarithm of the rectangle covering number is at least 0.58 n. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytopes.le_extensionComplexity_correlationPolytope` | [Lean file](../../lib/TopComb/Polytopes/CorrelationPolytope.lean) | [Audit](../../lib/Audit/CorrelationPolytope.lean) |
| `TopComb.Polytopes.le_ncard_facets_of_image_eq_correlationPolytope` | [Lean file](../../lib/TopComb/Polytopes/CorrelationPolytope.lean) | [Audit](../../lib/Audit/CorrelationPolytope.lean) |
| `TopComb.Polytopes.extensionComplexity_le` | [Lean file](../../lib/TopComb/Polytopes/ExtensionComplexity.lean) | [Audit](../../lib/Audit/CorrelationPolytope.lean) |
| `TopComb.Polytopes.exists_extension` | [Lean file](../../lib/TopComb/Polytopes/ExtensionComplexity.lean) | [Audit](../../lib/Audit/CorrelationPolytope.lean) |
| `TopComb.Polytopes.exists_isFace_correlationPolytope` | [Lean file](../../lib/TopComb/Polytopes/CorrelationPolytope.lean) | [Audit](../../lib/Audit/CorrelationPolytope.lean) |
| `TopComb.Polytopes.isRectangleCovering_facets` | [Lean file](../../lib/TopComb/Polytopes/CorrelationPolytope.lean) | [Audit](../../lib/Audit/CorrelationPolytope.lean) |
| `TopComb.UniqueDisjointness.IsValid.card_le` | [Lean file](../../lib/TopComb/Combinatorics/UniqueDisjointness.lean) | [Audit](../../lib/Audit/CorrelationPolytope.lean) |
| `TopComb.UniqueDisjointness.le_card_of_covering` | [Lean file](../../lib/TopComb/Combinatorics/UniqueDisjointness.lean) | [Audit](../../lib/Audit/CorrelationPolytope.lean) |
| `TopComb.UniqueDisjointness.le_rectangleCoverNumber` | [Lean file](../../lib/TopComb/Combinatorics/UniqueDisjointness.lean) | [Audit](../../lib/Audit/CorrelationPolytope.lean) |
| `TopComb.UniqueDisjointness.le_logb_rectangleCoverNumber` | [Lean file](../../lib/TopComb/Combinatorics/UniqueDisjointness.lean) | [Audit](../../lib/Audit/CorrelationPolytope.lean) |

## Differences from the paper

Theorem 1 is stated for n ≥ 1. For n = 0 the polytope is a point, which has no facet in the
convention used here.

The proof for pairs with an empty first set uses that the image of the polyhedron is bounded,
because the empty face of an unbounded polyhedron need not be an intersection of facets.

The coverings of Lemma 2 are given by rectangles of sets a and b.


## Not formalized

- The remarks on the matching polytope and on other polytopes.

## Sources consulted

- arXiv:1307.3543v6 (full text)
