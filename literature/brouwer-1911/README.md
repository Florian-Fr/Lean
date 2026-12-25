# Über Abbildung von Mannigfaltigkeiten

Luitzen E. J. Brouwer, *Über Abbildung von Mannigfaltigkeiten*, Mathematische Annalen 71, 97–115
(1911).

Formalized in this collection; the authors of the paper were not involved.

The mapping degree of continuous maps between manifolds, with its applications to vector fields on
spheres, to fixed points of maps of spheres, and the fixed point theorem for the ball. Satz 1–4 and
the three consequences of Satz 3.

Formalization: TopComb library; TauCeti (orientations and degree); vendored PaperLib code (Satz 2
and Satz 3).

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Satz 1, p. 106 (degree) | `TopComb.BrouwerMappings.existsUnique_degree` | proved | A continuous map from a compact oriented n-manifold to a connected oriented n-manifold covers every point with the same multiplicity, given by a unique integer. |
| Satz 1 (homotopy invariance) | `TopComb.BrouwerMappings.degree_eq_of_homotopic` | proved | Homotopic maps have the same degree. |
| Satz 1 (counting preimages) | `TopComb.BrouwerMappings.degree_eq_sum_localIndex` | proved | The degree is the sum of the local indices at the preimages of any point with finitely many preimages. |
| Satz 1 (target not compact) | `TopComb.BrouwerMappings.mapFundamentalClass_eq_zero_of_noncompactSpace` | proved | If the target is not compact, the image of the fundamental class is zero. |
| Satz 1 (one-sided target) | `TopComb.BrouwerMappings.mapFundamentalClass_eq_zero_of_isEmpty` | proved | If the closed connected target has no orientation, the image of the fundamental class is zero. |
| p. 105 (every degree occurs) | `TopComb.BrouwerMappings.exists_sphereDegree_eq` | proved | Every integer is the degree of a map of the n-sphere to itself, n ≥ 1. |
| Satz 2, p. 112 (vector fields) | `TopComb.BrouwerMappings.exists_eq_zero_of_tangent` | proved | A continuous tangent vector field on a sphere of even dimension has a zero. |
| Satz 3, p. 114 | `TopComb.BrouwerMappings.sphereDegree_of_forall_ne` | proved | A map of the n-sphere to itself without fixed point has degree (−1)ⁿ⁺¹. |
| Folgerung 1, p. 114 | `TopComb.BrouwerMappings.exists_fixedPoint_of_not_dense` | proved | A map of the sphere to itself whose image is not dense has a fixed point. |
| Folgerung 2, p. 114 | `TopComb.BrouwerMappings.exists_fixedPoint_of_homotopic_id` | proved | For n even, a map homotopic to the identity has a fixed point. |
| Folgerung 3, p. 114 | `TopComb.BrouwerMappings.exists_fixedPoint_of_homotopic_reflection` | proved | For n odd, a map homotopic to a reflection has a fixed point. |
| Satz 4, p. 115 (fixed point theorem) | `TopComb.BrouwerMappings.exists_fixedPoint_of_homeomorph_closedBall` | proved | A continuous map of a space homeomorphic to a closed ball to itself has a fixed point. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.BrouwerMappings.existsUnique_degree` | [Lean file](../../lib/TopComb/Index/BrouwerMappings.lean) | [Audit](../../lib/Audit/BrouwerMappings.lean) |
| `TopComb.BrouwerMappings.degree_eq_of_homotopic` | [Lean file](../../lib/TopComb/Index/BrouwerMappings.lean) | [Audit](../../lib/Audit/BrouwerMappings.lean) |
| `TopComb.BrouwerMappings.degree_eq_sum_localIndex` | [Lean file](../../lib/TopComb/Index/BrouwerMappings.lean) | [Audit](../../lib/Audit/BrouwerMappings.lean) |
| `TopComb.BrouwerMappings.mapFundamentalClass_eq_zero_of_noncompactSpace` | [Lean file](../../lib/TopComb/Index/BrouwerMappings.lean) | [Audit](../../lib/Audit/BrouwerMappings.lean) |
| `TopComb.BrouwerMappings.mapFundamentalClass_eq_zero_of_isEmpty` | [Lean file](../../lib/TopComb/Index/BrouwerMappings.lean) | [Audit](../../lib/Audit/BrouwerMappings.lean) |
| `TopComb.BrouwerMappings.exists_sphereDegree_eq` | [Lean file](../../lib/TopComb/Index/BrouwerMappings.lean) | [Audit](../../lib/Audit/BrouwerMappings.lean) |
| `TopComb.BrouwerMappings.exists_eq_zero_of_tangent` | [Lean file](../../lib/TopComb/Index/BrouwerMappings.lean) | [Audit](../../lib/Audit/BrouwerMappings.lean) |
| `TopComb.BrouwerMappings.sphereDegree_of_forall_ne` | [Lean file](../../lib/TopComb/Index/BrouwerMappings.lean) | [Audit](../../lib/Audit/BrouwerMappings.lean) |
| `TopComb.BrouwerMappings.exists_fixedPoint_of_not_dense` | [Lean file](../../lib/TopComb/Index/BrouwerMappings.lean) | [Audit](../../lib/Audit/BrouwerMappings.lean) |
| `TopComb.BrouwerMappings.exists_fixedPoint_of_homotopic_id` | [Lean file](../../lib/TopComb/Index/BrouwerMappings.lean) | [Audit](../../lib/Audit/BrouwerMappings.lean) |
| `TopComb.BrouwerMappings.exists_fixedPoint_of_homotopic_reflection` | [Lean file](../../lib/TopComb/Index/BrouwerMappings.lean) | [Audit](../../lib/Audit/BrouwerMappings.lean) |
| `TopComb.BrouwerMappings.exists_fixedPoint_of_homeomorph_closedBall` | [Lean file](../../lib/TopComb/Index/BrouwerMappings.lean) | [Audit](../../lib/Audit/BrouwerMappings.lean) |

## Differences from the paper

The paper works with triangulated manifolds and defines the degree by counting simplices of a
simplicial approximation. Lean uses topological manifolds with a homological orientation; the degree
is defined by the fundamental class and agrees with the sum of the local indices.

Folgerungen 2 and 3 are proved for all continuous maps in the homotopy class; the paper states them
for injective maps.

Satz 2 and Satz 3 use vendored code for the hairy ball theorem and for the degree of a map without
fixed point.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://gdz.sub.uni-goettingen.de (volume PPN235181684_0071, page images of pp. 97–115)
