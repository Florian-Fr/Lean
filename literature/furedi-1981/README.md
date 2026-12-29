# Maximum degree and fractional matchings in uniform hypergraphs

Z. Füredi, *Maximum degree and fractional matchings in uniform hypergraphs*, Combinatorica 1(2),
155–162 (1981).

Source: doi:10.1007/BF02579271 — https://doi.org/10.1007/BF02579271

Formalized in this collection; the authors of the paper were not involved.

Bounds the fractional covering number of a hypergraph in terms of the matching number and the number
of disjoint projective planes, with consequences for uniform, intersecting, regular and partite
hypergraphs. The main theorem, a part of Corollary 1, and Corollary 5.

Formalization: TopComb; papers/1710.07722 (partite bound uses vendored PaperLib).

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem (p. 157) | `TopComb.exists_isFracVertexCover_cost_le_of_projectivePlanes` | proved | There is a fractional cover of cost at most (r − 1)ν(H) + q/r, that is, τ*(H) ≤ (r − 1)ν(H) + q/r. |
| Theorem (p. 157), matching form | `TopComb.fracMatchingWeight_le_of_projectivePlanes` | proved | For r ≥ 3 and hyperedges with at most r vertices: if H contains at most q pairwise disjoint projective planes of order r − 1, every fractional matching has weight at most (r − 1)ν(H) + q/r. |
| Theorem (p. 157), no projective plane | `TopComb.fracMatchingWeight_le_of_no_projectivePlane` | proved | The case q = 0: ν*(H) ≤ (r − 1)ν(H). |
| Corollary 1 (p. 157), extremal case for r ≥ 3 | `TopComb.exists_projectivePlanes_of_le_fracMatchingWeight` | proved-weaker | If a fractional matching has weight at least (r − 1 + 1/r)ν(H), r ≥ 3, then H contains ν(H) pairwise disjoint projective planes of order r − 1. The corollary says in addition that H is the union of these planes, and that τ* ≤ (r − 1 + 1/r)ν(H) − 1/r for all other H. |
| General rank bound (consequence of the Theorem and Corollary 1) | `TopComb.fracMatchingWeight_le_of_rank_le` | proved-weaker | For hyperedges with at most r ≥ 1 vertices, every fractional matching has weight at most (r − 1 + 1/r)ν(H). |
| General rank bound, covering form | `TopComb.exists_isFracVertexCover_cost_le_of_rank_le` | proved-weaker | A fractional cover of cost at most (r − 1 + 1/r)ν(H) exists. |
| Corollary 5 (p. 158) | `ColorfulKomiya.theorem_4_1_partite` | proved | For r ≥ 2 and an r-partite hypergraph every fractional matching has weight at most (r − 1)ν(H). The printed bound for fractional covers is the same by linear programming duality. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_isFracVertexCover_cost_le_of_projectivePlanes` | [Lean file](../../lib/TopComb/Combinatorics/FurediProjectivePlanes.lean) | [Audit](../../lib/Audit/FurediProjectivePlanes.lean) |
| `TopComb.fracMatchingWeight_le_of_projectivePlanes` | [Lean file](../../lib/TopComb/Combinatorics/FurediProjectivePlanes.lean) | [Audit](../../lib/Audit/FurediProjectivePlanes.lean) |
| `TopComb.fracMatchingWeight_le_of_no_projectivePlane` | [Lean file](../../lib/TopComb/Combinatorics/FurediProjectivePlanes.lean) | [Audit](../../lib/Audit/FurediProjectivePlanes.lean) |
| `TopComb.exists_projectivePlanes_of_le_fracMatchingWeight` | [Lean file](../../lib/TopComb/Combinatorics/FurediProjectivePlanes.lean) | [Audit](../../lib/Audit/FurediProjectivePlanes.lean) |
| `TopComb.fracMatchingWeight_le_of_rank_le` | [Lean file](../../lib/TopComb/Combinatorics/Furedi.lean) | [Audit](../../lib/Audit/Furedi.lean) |
| `TopComb.exists_isFracVertexCover_cost_le_of_rank_le` | [Lean file](../../lib/TopComb/Combinatorics/Furedi.lean) | [Audit](../../lib/Audit/Furedi.lean) |
| `ColorfulKomiya.theorem_4_1_partite` | [Lean file](../../papers/1710.07722/ColorfulKomiya/Matchings.lean) | [Audit](../../papers/1710.07722/Audit.lean) |

## Differences from the paper

A hypergraph is Mathlib’s Hypergraph V on a finite vertex type, with no empty hyperedge
(HasNonemptyEdges) and all hyperedges of at most r vertices. The fractional matching number is read
through fractional matchings: the bound is stated for the total weight of every nonnegative edge
weighting with load at most 1 at each vertex.

In the partite bound H is r-partite for r ≥ 2 when its vertex set is the union of r pairwise
disjoint parts and every hyperedge has exactly one vertex in each part (Hypergraph.IsPartite).

A projective plane of order r − 1 is a family of r(r − 1) + 1 sets with r elements such that any two
sets have exactly one common element and any two points of the union are in exactly one set
(IsProjectivePlaneFamily). Disjoint planes are planes without common points.

The Lean proof uses a bound for independent sets in graphs of bounded degree, a consequence of the
theorem of Brooks, proved in lib/TopComb/Combinatorics/IndependentSetBrooks.lean.


## Not formalized

- Corollary 1: the uniqueness of the extremal hypergraphs, the bound with −1/r for all others, and
  the case r = 2.
- Corollaries 2, 3 and 4.
- The reduction of linear programs in Section 4.

## Sources consulted

- Journal text, Combinatorica 1(2) (1981), 155–162
