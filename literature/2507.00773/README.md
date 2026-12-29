# Nondegenerate hyperplane covers of the hypercube

Lisa Sauermann, Zixuan Xu, *Nondegenerate hyperplane covers of the hypercube*, preprint (2025).

Source: arXiv:2507.00773 — https://arxiv.org/abs/2507.00773

Formalized in this collection; the authors of the paper were not involved.

Suppose that for every vertex of the n-dimensional cube and every coordinate some hyperplane of a
collection passes through the vertex and has a nonzero coefficient at this coordinate. Then the
collection has at least n/2 hyperplanes. As an application, at least n/(4C) hyperplanes with integer
coefficients of absolute value at most C are needed to slice all edges of the cube. Theorem 1.1,
Corollary 1.2 and Theorem 2.1, the remark after the proof of Theorem 1.1 and the examples of the
introduction.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.IsNondegenerateCover.half_le_card` | proved | If for every vertex v of the cube and every coordinate i some hyperplane of the collection contains v and has a normal vector with nonzero i-th coordinate, then the collection has at least n/2 hyperplanes. |
| Remark after the proof of Theorem 1.1 | `TopComb.IsNondegenerateCover.half_add_one_le_card` | proved | The bound n/2 + 1 in dimension n ≥ 1. |
| Introduction, skew covers | `TopComb.IsSkewCover.half_le_card` | proved | A skew cover of the vertices of the cube has at least n/2 hyperplanes. |
| Introduction, edges | `TopComb.isNondegenerateCover_iff_edges` | proved | The condition of Theorem 1.1 holds if and only if for every vertex v and every edge at v some hyperplane contains v but not the entire edge. |
| Introduction, the example with n hyperplanes | `TopComb.isSkewCover_layerCover` | proved | For n ≥ 2 the hyperplanes x_1 + ⋯ + x_{n-1} - (n - 1) x_n = 0 and x_1 + ⋯ + x_n = t for t = 1, …, n - 1 form a skew cover. |
| Introduction, the number of hyperplanes in the example | `TopComb.card_layerCover` | proved | These are n different hyperplanes. |
| Introduction, tightness up to a constant factor | `TopComb.exists_isNondegenerateCover_card_eq` | proved | For n ≥ 2 there is a nondegenerate cover with n hyperplanes. |
| Corollary 1.2 | `TopComb.card_div_le_card_of_slices` | proved | If hyperplanes with normal vectors in {-C, …, C}^n slice every edge of the cube, then there are at least n/(4C) of them. |
| Introduction, slicing in terms of signs | `TopComb.slices_iff` | proved | A hyperplane contains exactly one interior point of an edge if and only if the endpoints lie strictly on different sides. |
| Abstract, tightness of Corollary 1.2 | `TopComb.exists_slices_card_eq` | proved | There are n hyperplanes with normal vectors in {0, 1}^n that slice every edge of the cube. |
| Theorem 2.1 | `TopComb.alon_furedi_cube` | proved | The theorem of Alon and Füredi: hyperplanes that cover all vertices of the cube except the origin, and not the origin, number at least n. The proof is for every field. |
| Theorem 2.1 for grids | `TopComb.alon_furedi_grid` | proved | The bound for hyperplanes that cover all points of a finite grid except one. |
| Theorem 2.1 for polynomials | `TopComb.sum_card_sub_one_le_totalDegree` | proved | A polynomial over a domain that vanishes at all points of a finite grid except one has total degree at least the sum of the numbers \|S_i\| - 1. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.IsNondegenerateCover.half_le_card` | [Lean file](../../lib/TopComb/Combinatorics/NondegenerateHyperplaneCovers.lean) | [Audit](../../lib/Audit/NondegenerateHyperplaneCovers.lean) |
| `TopComb.IsNondegenerateCover.half_add_one_le_card` | [Lean file](../../lib/TopComb/Combinatorics/NondegenerateHyperplaneCovers.lean) | [Audit](../../lib/Audit/NondegenerateHyperplaneCovers.lean) |
| `TopComb.IsSkewCover.half_le_card` | [Lean file](../../lib/TopComb/Combinatorics/NondegenerateHyperplaneCovers.lean) | [Audit](../../lib/Audit/NondegenerateHyperplaneCovers.lean) |
| `TopComb.isNondegenerateCover_iff_edges` | [Lean file](../../lib/TopComb/Combinatorics/NondegenerateHyperplaneCovers.lean) | [Audit](../../lib/Audit/NondegenerateHyperplaneCovers.lean) |
| `TopComb.isSkewCover_layerCover` | [Lean file](../../lib/TopComb/Combinatorics/NondegenerateHyperplaneCovers.lean) | [Audit](../../lib/Audit/NondegenerateHyperplaneCovers.lean) |
| `TopComb.card_layerCover` | [Lean file](../../lib/TopComb/Combinatorics/NondegenerateHyperplaneCovers.lean) | [Audit](../../lib/Audit/NondegenerateHyperplaneCovers.lean) |
| `TopComb.exists_isNondegenerateCover_card_eq` | [Lean file](../../lib/TopComb/Combinatorics/NondegenerateHyperplaneCovers.lean) | [Audit](../../lib/Audit/NondegenerateHyperplaneCovers.lean) |
| `TopComb.card_div_le_card_of_slices` | [Lean file](../../lib/TopComb/Combinatorics/EdgeSlicing.lean) | [Audit](../../lib/Audit/NondegenerateHyperplaneCovers.lean) |
| `TopComb.slices_iff` | [Lean file](../../lib/TopComb/Combinatorics/EdgeSlicing.lean) | [Audit](../../lib/Audit/NondegenerateHyperplaneCovers.lean) |
| `TopComb.exists_slices_card_eq` | [Lean file](../../lib/TopComb/Combinatorics/EdgeSlicing.lean) | [Audit](../../lib/Audit/NondegenerateHyperplaneCovers.lean) |
| `TopComb.alon_furedi_cube` | [Lean file](../../lib/TopComb/Combinatorics/AlonFuredi.lean) | [Audit](../../lib/Audit/NondegenerateHyperplaneCovers.lean) |
| `TopComb.alon_furedi_grid` | [Lean file](../../lib/TopComb/Combinatorics/AlonFuredi.lean) | [Audit](../../lib/Audit/NondegenerateHyperplaneCovers.lean) |
| `TopComb.sum_card_sub_one_le_totalDegree` | [Lean file](../../lib/TopComb/Combinatorics/AlonFuredi.lean) | [Audit](../../lib/Audit/NondegenerateHyperplaneCovers.lean) |

## Differences from the paper

A hyperplane is a set of points. The condition asks for some normal vector with nonzero i-th
coordinate; all normal vectors of a hyperplane have the same support.

The collections are finite.

The vertex in the smallest number of hyperplanes is not moved to the origin, and the theorem of Alon
and Füredi is applied to a grid.

Corollary 1.2 is stated for all natural numbers C. For C = 0 the hypotheses hold only for n = 0.


## Not formalized

- The remark that slicing hyperplanes may be assumed to have integer coefficients.
- The bounds of other authors that the introduction quotes.

## Sources consulted

- arXiv:2507.00773v2 (full text)
