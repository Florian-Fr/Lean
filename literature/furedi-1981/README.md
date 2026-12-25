# Maximum degree and fractional matchings in uniform hypergraphs

Z. Füredi, *Maximum degree and fractional matchings in uniform hypergraphs*, Combinatorica 1(2),
155–162 (1981).

Source: doi:10.1007/BF02579271 — https://doi.org/10.1007/BF02579271

Formalized in this collection; the authors of the paper were not involved.

Bounds the fractional transversal and matching number in terms of the integral matching number and
the number of disjoint projective planes. The main theorem with the number of disjoint projective
planes, the general rank bound and the partite bound.

Formalization: TopComb; papers/1710.07722 (partite bound uses vendored PaperLib).

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem (p. 157), weaker general rank bound | `TopComb.fracMatchingWeight_le_of_rank_le` | proved-weaker | The printed main theorem has τ* ≤ (r−1)ν+q/r when at most q disjoint r-uniform projective planes occur (r≥3); Lean proves the weaker unrestricted bound (r−1+1/r)ν for rank ≤r and r≥1. |
| Theorem (p. 157), weaker covering form | `TopComb.exists_isFracVertexCover_cost_le_of_rank_le` | proved-weaker | The bound is also stated as existence of a fractional cover, so duality need not be inferred from a fractional matching result. |
| Corollary 5 (p. 158), partite bound | `ColorfulKomiya.theorem_4_1_partite` | proved | The printed fractional cover bound equals the bound on fractional matchings by LP duality; the wrapper states the matching form for d≥2. Its proof uses the vendored result. |
| Theorem (p. 157) | `TopComb.fracMatchingWeight_le_of_projectivePlanes` | proved | For r ≥ 3 and hyperedges with at most r vertices: if H contains at most q pairwise disjoint projective planes of order r − 1, every fractional matching has weight at most (r − 1)ν(H) + q/r. |
| Theorem (p. 157), covering form | `TopComb.exists_isFracVertexCover_cost_le_of_projectivePlanes` | proved | There is a fractional cover of cost at most (r − 1)ν(H) + q/r, that is, τ*(H) ≤ (r − 1)ν(H) + q/r. |
| Theorem (p. 157), no projective plane | `TopComb.fracMatchingWeight_le_of_no_projectivePlane` | proved | The case q = 0: ν*(H) ≤ (r − 1)ν(H). |
| Extremal case of the general bound | `TopComb.exists_projectivePlanes_of_le_fracMatchingWeight` | proved | If a fractional matching has weight at least (r − 1 + 1/r)ν(H), then H contains ν(H) pairwise disjoint projective planes of order r − 1. The numbering of the corollary in the paper is to be compared. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.fracMatchingWeight_le_of_rank_le` | [Lean file](../../lib/TopComb/Combinatorics/Furedi.lean) | [Audit](../../lib/Audit/Furedi.lean) |
| `TopComb.exists_isFracVertexCover_cost_le_of_rank_le` | [Lean file](../../lib/TopComb/Combinatorics/Furedi.lean) | [Audit](../../lib/Audit/Furedi.lean) |
| `ColorfulKomiya.theorem_4_1_partite` | [Lean file](../../papers/1710.07722/ColorfulKomiya/Matchings.lean) | [Audit](../../papers/1710.07722/Audit.lean) |
| `TopComb.fracMatchingWeight_le_of_projectivePlanes` | [Lean file](../../lib/TopComb/Combinatorics/FurediProjectivePlanes.lean) | [Audit](../../lib/Audit/FurediProjectivePlanes.lean) |
| `TopComb.exists_isFracVertexCover_cost_le_of_projectivePlanes` | [Lean file](../../lib/TopComb/Combinatorics/FurediProjectivePlanes.lean) | [Audit](../../lib/Audit/FurediProjectivePlanes.lean) |
| `TopComb.fracMatchingWeight_le_of_no_projectivePlane` | [Lean file](../../lib/TopComb/Combinatorics/FurediProjectivePlanes.lean) | [Audit](../../lib/Audit/FurediProjectivePlanes.lean) |
| `TopComb.exists_projectivePlanes_of_le_fracMatchingWeight` | [Lean file](../../lib/TopComb/Combinatorics/FurediProjectivePlanes.lean) | [Audit](../../lib/Audit/FurediProjectivePlanes.lean) |

## Differences from the paper

The principal theorem depends on q, not just the rank; TopComb.fracMatchingWeight_le_of_rank_le is
the bound that does not use q. The partite bound is the dual form and uses a vendored proof.

A hypergraph is Mathlib’s Hypergraph V on a finite vertex type, with no empty hyperedge
(HasNonemptyEdges) and all hyperedges of at most r vertices. ν* is read through fractional
matchings: every nonnegative edge weighting with load ≤1 at each vertex has total weight ≤
(r−1+1/r)ν(H). The weaker bound is proved for every r ≥ 1, also beyond the d ≥ 2 of the form quoted
in arXiv:1710.07722, Theorem 4.1.

In the partite bound H is d-partite for d ≥ 2 when its vertex set is the union of d pairwise
disjoint parts and every hyperedge has exactly one vertex in each part (Hypergraph.IsPartite); every
fractional matching w satisfies weight(w)/(d−1) ≤ ν(H). Its proof is the vendored PaperLib lemma
Hypergraph.IsPartite.fracMatchingWeight_le_of_matchingNum_le.

A projective plane of order r − 1 is a family of r(r − 1) + 1 sets with r elements such that any two
sets have exactly one common element and any two points of the union are in exactly one set
(IsProjectivePlaneFamily). Disjoint planes are planes without common points.

The Lean proof uses a bound for independent sets in graphs of bounded degree, a consequence of the
theorem of Brooks, proved in lib/TopComb/Combinatorics/IndependentSetBrooks.lean.


## Not formalized

- The refinements in Corollaries 2–4 are not mapped.

## Sources consulted

- https://link.springer.com/article/10.1007/BF02579271
- https://www.renyi.hu/~furedi/PUBS3/furedi_007_cca1981_fractional_matchings.pdf (Theorem p.157 and
  Corollary 5 p.158)
- arXiv:1710.07722, Theorem 4.1 (secondary quotation of the rank and partite bounds)
