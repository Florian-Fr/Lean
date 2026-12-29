# Collapsibility of simplicial complexes of hypergraphs

Alan Lew, *Collapsibility of simplicial complexes of hypergraphs*, The Electronic Journal of
Combinatorics, Volume 26, Issue 4 (2019), #P4.10 (2018).

Source: arXiv:1810.11802 — https://arxiv.org/abs/1810.11802

Formalized in this collection; the authors of the paper were not involved.

For a hypergraph with edges of at most r elements, the subfamilies that can be covered by p vertices
form a simplicial complex, and so do the pairwise intersecting subfamilies. Both complexes are
d-collapsible for the best possible d, which depends only on r and p. Theorems 1.2, 1.3 and 1.4 with
the sharpness examples of Section 1, Theorem 2.1, Proposition 3.3, Corollary 3.4 and Theorem 5.4.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.2 | `TopComb.Leray.isCollapsible_coverComplex` | proved | If all edges have at most r elements, the complex of the subfamilies with covering number at most p is (C(r + p, r) - 1)-collapsible. |
| Section 1, sharpness of Theorem 1.2 | `TopComb.Leray.isCollapsible_coverComplex_iff` | proved | For all r-element subsets of a set with r + p elements the complex is d-collapsible exactly if d is at least C(r + p, r) - 1. |
| Theorem 1.3 | `TopComb.Leray.isCollapsible_intersectingComplex` | proved | The complex of the pairwise intersecting subfamilies is C(2r, r)/2-collapsible. |
| Section 1, sharpness of Theorem 1.3 | `TopComb.Leray.isCollapsible_intersectingComplex_iff` | proved | For all r-element subsets of a set with 2r elements the complex is d-collapsible exactly if d is at least C(2r, r)/2. |
| Theorem 1.4 | `TopComb.Leray.isCollapsible_of_isExclusionSequence_le` | proved | A finite complex is d-collapsible if every exclusion sequence of maximal faces has at most d vertices. |
| Theorem 2.1 | `TopComb.Leray.isCollapsible_of_exclusionSequence_length_le` | proved | A complex is d-collapsible if the minimal exclusion sequence of every face, for a list of faces and a linear order of the vertices, has at most d different vertices. |
| Lemma 1.5 | `TopComb.Leray.card_le_choose_of_skew_of_card_le` | proved | The skew version of the theorem of Bollobás on set pairs, for sets with at most r and at most p elements. |
| Proposition 3.3 | `TopComb.Leray.isCollapsible_indepSets` | proved | A bound for the collapsibility of the independence complex of a graph. |
| Corollary 3.4 | `TopComb.Leray.isCollapsible_indepSets_half` | proved | The independence complex of a graph with n vertices is ⌊n/2⌋-collapsible. |
| Theorem 5.4 | `TopComb.Leray.isCollapsible_intersectingComplex_of_partite` | proved | For an r-partite r-uniform hypergraph the complex of the pairwise intersecting subfamilies is 2^(r - 1)-collapsible. |
| Section 5, sharpness of Theorem 5.4 | `TopComb.Leray.isCollapsible_intersectingComplex_partite_iff` | proved | For the complete r-partite hypergraph with two vertices in every class the bound is best possible. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Leray.isCollapsible_coverComplex` | [Lean file](../../lib/TopComb/Leray/HypergraphComplexes.lean) | [Audit](../../lib/Audit/HypergraphCollapsibility.lean) |
| `TopComb.Leray.isCollapsible_coverComplex_iff` | [Lean file](../../lib/TopComb/Leray/HypergraphComplexes.lean) | [Audit](../../lib/Audit/HypergraphCollapsibility.lean) |
| `TopComb.Leray.isCollapsible_intersectingComplex` | [Lean file](../../lib/TopComb/Leray/HypergraphComplexes.lean) | [Audit](../../lib/Audit/HypergraphCollapsibility.lean) |
| `TopComb.Leray.isCollapsible_intersectingComplex_iff` | [Lean file](../../lib/TopComb/Leray/HypergraphComplexes.lean) | [Audit](../../lib/Audit/HypergraphCollapsibility.lean) |
| `TopComb.Leray.isCollapsible_of_isExclusionSequence_le` | [Lean file](../../lib/TopComb/Leray/ExclusionSequences.lean) | [Audit](../../lib/Audit/HypergraphCollapsibility.lean) |
| `TopComb.Leray.isCollapsible_of_exclusionSequence_length_le` | [Lean file](../../lib/TopComb/Leray/ExclusionSequences.lean) | [Audit](../../lib/Audit/HypergraphCollapsibility.lean) |
| `TopComb.Leray.card_le_choose_of_skew_of_card_le` | [Lean file](../../lib/TopComb/Leray/HypergraphComplexes.lean) | [Audit](../../lib/Audit/HypergraphCollapsibility.lean) |
| `TopComb.Leray.isCollapsible_indepSets` | [Lean file](../../lib/TopComb/Leray/HypergraphComplexes.lean) | [Audit](../../lib/Audit/HypergraphCollapsibility.lean) |
| `TopComb.Leray.isCollapsible_indepSets_half` | [Lean file](../../lib/TopComb/Leray/HypergraphComplexes.lean) | [Audit](../../lib/Audit/HypergraphCollapsibility.lean) |
| `TopComb.Leray.isCollapsible_intersectingComplex_of_partite` | [Lean file](../../lib/TopComb/Leray/HypergraphComplexes.lean) | [Audit](../../lib/Audit/HypergraphCollapsibility.lean) |
| `TopComb.Leray.isCollapsible_intersectingComplex_partite_iff` | [Lean file](../../lib/TopComb/Leray/HypergraphComplexes.lean) | [Audit](../../lib/Audit/HypergraphCollapsibility.lean) |

## Differences from the paper

The minimal exclusion sequence of a face lists every chosen vertex once, where the paper repeats a
vertex; the set of vertices is the same.

The sharpness of the bounds is proved by looking at the first step of a collapse, in place of the
homology of spheres.


## Not formalized

- Theorems 5.2 and 5.3 on t-transversals and t-intersecting families, which rest on a theorem of
  Füredi.
- Proposition 1.1, which is quoted from Wegner.

## Sources consulted

- arXiv:1810.11802v2 (full text)
