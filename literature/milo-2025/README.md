# On the Figiel–Lindenstrauss–Milman inequality

T. Milo, *On the Figiel–Lindenstrauss–Milman inequality*, arXiv preprint (2025).

Source: arXiv:2504.13571 — https://arxiv.org/abs/2504.13571

Formalized in this collection; the authors of the paper were not involved.

A short proof of the inequality for the numbers of vertices and facets of a polytope between two
balls, with a discussion of its sharpness. The inequality for polytopes between two balls and the
sharpness results for centrally symmetric polytopes.

Formalization: lib/TopComb/Convex.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.sq_card_le_log_vertices_mul_log_facets` | proved | With the constant 4 and factors 2 inside the logarithms, in all dimensions. |
| Corollary 1.2 | `SignRank.theorem_38_explicit` | proved | The printed inequality, with the constant 1/8, in every finite-dimensional real normed space; proved for arXiv:2604.01510. |
| Theorem 4.3 | `TopComb.card_mul_sq_le_log_card` | proved | The bound for the vertices: at least exp(n(r/R)²/2) points. The bound for the facets, which follows by duality, is not stated. |
| Proposition 4.1 | `TopComb.exists_polytope_log_card_vertices_facets` | proved | Both bounds, in every dimension; the polytopes are between the balls of radius 1 and √n. |
| Proposition 4.2 | `TopComb.exists_polytope_card_vertices_facets_le` | proved | The upper bounds for the numbers of vertices and facets, in the dimensions mk². The lower estimates are not stated. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.sq_card_le_log_vertices_mul_log_facets` | [Lean file](../../lib/TopComb/Convex/VertexFacetProduct.lean) | [Audit](../../lib/Audit/VertexFacetProducts.lean) |
| `SignRank.theorem_38_explicit` | [Lean file](../../papers/2604.01510/SignRank/FLM.lean) | [Audit](../../papers/2604.01510/Audit.lean) |
| `TopComb.card_mul_sq_le_log_card` | [Lean file](../../lib/TopComb/Convex/VertexFacetProduct.lean) | [Audit](../../lib/Audit/VertexFacetProducts.lean) |
| `TopComb.exists_polytope_log_card_vertices_facets` | [Lean file](../../lib/TopComb/Convex/HannerPolytopes.lean) | [Audit](../../lib/Audit/VertexFacetProducts.lean) |
| `TopComb.exists_polytope_card_vertices_facets_le` | [Lean file](../../lib/TopComb/Convex/HannerPolytopes.lean) | [Audit](../../lib/Audit/VertexFacetProducts.lean) |

## Differences from the paper

Sign vectors replace the uniform measure on the sphere.


## Not formalized

- Corollary 3.3 (the refined inequality), Proposition 4.6 and Proposition 5.2.

## Sources consulted

- https://arxiv.org/abs/2504.13571
