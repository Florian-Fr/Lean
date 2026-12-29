# Topological obstructions for vertex numbers of Minkowski sums

Raman Sanyal, *Topological obstructions for vertex numbers of Minkowski sums*, J. Combin. Theory
Ser. A 116 (2009), no. 1, 168–179.

Source: arXiv:math/0702717 — https://arxiv.org/abs/math/0702717

Formalized in this collection; the authors of the paper were not involved.

The Minkowski sum of polytopes has at most as many vertices as the product of their numbers of
vertices. The paper shows that this maximum is not attained by d or more polytopes in d-dimensional
space with at least d + 1 vertices each, and gives a smaller bound. It follows from a stronger
statement on projections of polytopes with the combinatorial type of a product of simplices.
Proposition 1.1 and Theorems 1.3 and 2.2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Proposition 1.1 | `TopComb.MinkowskiVertices.product_bound` | proved | The number of vertices of a Minkowski sum of polytopes is at most the product of the numbers of vertices of the summands. |
| Theorem 1.3 | `TopComb.MinkowskiVertices.minkowski_vertices` | proved | Let d ≥ 1, r ≥ d and r ≥ 2. A Minkowski sum of r polytopes in dimension d with at least d + 1 vertices each has at most (1 − 1/(d+1)^r) times the product of their numbers of vertices. |
| Theorem 1.3, strict inequality of the abstract | `TopComb.MinkowskiVertices.minkowski_lt` | proved | Under the same conditions the number of vertices of the sum is smaller than the product. |
| Theorem 1.3, other numbers of vertices | `TopComb.MinkowskiVertices.sum_bound` | proved | For r ≥ d summands with at least k ≥ 3 vertices each the factor is 1 − 1/k^r. If r > d, this also holds for k = 2. |
| Theorem 2.2 | `TopComb.MinkowskiVertices.projection_bound` | proved | Let d ≥ 2 and let P be a polytope of the combinatorial type of a product of d simplices of dimension d. The image of P under a linear map to a space of dimension at most d has at most (d+1)^d − 1 vertices. |
| Theorem 2.2, number of vertices | `TopComb.MinkowskiVertices.ProductType.card` | proved | A polytope of this combinatorial type has (d+1)^d vertices. |
| Proof of Theorem 1.3 | `TopComb.MinkowskiVertices.missed_choice` | proved | For r rows of k vectors each in a space of dimension at most r, k ≥ 3, there is a choice of one vector per row such that no linear functional has a strict maximum at the chosen vector in every row. If the dimension is less than r, this also holds for k = 2. |
| Proofs, use of the Borsuk–Ulam theorem | `TopComb.MinkowskiVertices.sparse_kernel` | proved | For r rows of linear functionals there is a nonzero vector in the kernel of a linear map at which at most one functional of each row is positive, if the dimension of the space is large enough. |
| Proof of Theorem 1.3, count | `TopComb.MinkowskiVertices.box_bound` | proved | If every box with k choices in each of r coordinates contains a missing tuple, then at most the fraction 1 − 1/k^r of all tuples is not missing. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MinkowskiVertices.product_bound` | [Lean file](../../lib/TopComb/MinkowskiVertices/Sums.lean) | [Audit](../../lib/Audit/MinkowskiVertices.lean) |
| `TopComb.MinkowskiVertices.minkowski_vertices` | [Lean file](../../lib/TopComb/MinkowskiVertices/Sums.lean) | [Audit](../../lib/Audit/MinkowskiVertices.lean) |
| `TopComb.MinkowskiVertices.minkowski_lt` | [Lean file](../../lib/TopComb/MinkowskiVertices/Sums.lean) | [Audit](../../lib/Audit/MinkowskiVertices.lean) |
| `TopComb.MinkowskiVertices.sum_bound` | [Lean file](../../lib/TopComb/MinkowskiVertices/Sums.lean) | [Audit](../../lib/Audit/MinkowskiVertices.lean) |
| `TopComb.MinkowskiVertices.projection_bound` | [Lean file](../../lib/TopComb/MinkowskiVertices/Projection.lean) | [Audit](../../lib/Audit/MinkowskiVertices.lean) |
| `TopComb.MinkowskiVertices.ProductType.card` | [Lean file](../../lib/TopComb/MinkowskiVertices/Projection.lean) | [Audit](../../lib/Audit/MinkowskiVertices.lean) |
| `TopComb.MinkowskiVertices.missed_choice` | [Lean file](../../lib/TopComb/MinkowskiVertices/Obstruction.lean) | [Audit](../../lib/Audit/MinkowskiVertices.lean) |
| `TopComb.MinkowskiVertices.sparse_kernel` | [Lean file](../../lib/TopComb/MinkowskiVertices/Median.lean) | [Audit](../../lib/Audit/MinkowskiVertices.lean) |
| `TopComb.MinkowskiVertices.box_bound` | [Lean file](../../lib/TopComb/MinkowskiVertices/Boxes.lean) | [Audit](../../lib/Audit/MinkowskiVertices.lean) |

## Differences from the paper

Theorem 1.3 has the conditions d ≥ 1 and r ≥ 2, and Theorem 2.2 has the condition d ≥ 2. A single
interval in dimension one, with d = r = 1, does not satisfy the printed bounds.

The formal proofs apply the Borsuk–Ulam theorem directly to linear functionals. The paper uses Gale
transforms, an embedding of a complex in a sphere, and the theorems of Sarkaria and of Lovász on
Kneser graphs.

Theorem 1.3 is proved without Theorem 2.2, and the summands are not replaced by polytopes with
vertices in general position.

The combinatorial type in Theorem 2.2 is described by the dimension and by the incidences of the
vertices with d(d+1) facets.


## Not formalized

- Theorem 3.11 on the complement complex, and Corollaries 3.8 and 3.12, which are steps of the proof
  in the paper.
- Proposition 2.1 on the sum of two polygons.
- The auxiliary results of Sections 3 and 5 on projections, Gale transforms, complement complexes
  and Kneser graphs.
- The example in Section 6 of a projection of a combinatorial product of two triangles with eight
  vertices.
- The theorem of Fukuda and Weibel on fewer than d summands, which the paper quotes.

## Sources consulted

- arXiv:math/0702717v2 (full text)
