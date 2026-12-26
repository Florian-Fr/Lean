# Stability phenomena in the homology of tree braid groups

Eric Ramos, *Stability phenomena in the homology of tree braid groups*, Algebr. Geom. Topol. 18
(2018), 2305–2337 (2016).

Source: arXiv:1609.05611; doi:10.2140/agt.2018.18.2305 — https://arxiv.org/abs/1609.05611

Formalized in this collection; the authors of the paper were not involved.

The Betti numbers of the braid groups of a tree are given by polynomials in the number of strands.
The dependence on the degree sequence only (Corollary B) and an explicit generating function for the
Betti numbers, from which the polynomials of Theorem A can be read off.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Corollary B, ranks | `TopComb.Multigraph.finrank_homology_unordered_eq_of_degree` | proved | For two trees with the same degree sequence the homology of the spaces of n unordered points has the same rank in every degree. |
| Corollary B, free homology (D. Farley) | `TopComb.Multigraph.free_groupHomology_braidGroup_of_tree` | proved | The homology of the braid groups of a tree is free and finitely generated over every principal ideal domain. With the previous statement the homology groups depend only on the degree sequence. |
| Theorem A and Theorem 3.17 (compare) | `TopComb.Multigraph.mk_finrank_homology_unordered_of_tree` | proved-weaker | For each degree i the power series of the ranks is a sum over the sets of i vertices of explicit products, divided by 1 − X. The statement does not mention polynomials or their degree. |
| Theorem 3.17 (compare), all degrees | `TopComb.Multigraph.braidPoincareSeries_of_tree` | proved-weaker | The generating function in two variables is a product over the vertices of the tree. |
| Homology of the unordered configuration space | `TopComb.Multigraph.free_homology_unordered_of_tree` | proved | The homology of the space of n unordered points on a tree is free. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Multigraph.finrank_homology_unordered_eq_of_degree` | [Lean file](../../lib/TopComb/GraphBraid/TreeHomology.lean) | [Audit](../../lib/Audit/GraphBraid.lean) |
| `TopComb.Multigraph.free_groupHomology_braidGroup_of_tree` | [Lean file](../../lib/TopComb/GraphBraid/TreeHomology.lean) | [Audit](../../lib/Audit/GraphBraid.lean) |
| `TopComb.Multigraph.mk_finrank_homology_unordered_of_tree` | [Lean file](../../lib/TopComb/GraphBraid/TreeHomology.lean) | [Audit](../../lib/Audit/GraphBraid.lean) |
| `TopComb.Multigraph.braidPoincareSeries_of_tree` | [Lean file](../../lib/TopComb/GraphBraid/TreeHomology.lean) | [Audit](../../lib/Audit/GraphBraid.lean) |
| `TopComb.Multigraph.free_homology_unordered_of_tree` | [Lean file](../../lib/TopComb/GraphBraid/TreeHomology.lean) | [Audit](../../lib/Audit/GraphBraid.lean) |

## Differences from the paper

The paper counts the critical cells of the discrete Morse function of D. Farley and L. Sabalka. Lean
uses induction over the edges of the tree.

The paper states the ranks over the rational numbers. Lean allows every principal ideal domain.


## Not formalized

- Theorem A: for each i the rank of the homology in degree i is a polynomial in n for all n ≥ 0, and
  its degree is the largest number of components after the removal of i essential vertices, minus
  one.
- Theorem C: the homology for all n forms a finitely generated graded module over a polynomial ring
  with one variable for each essential edge.
- Theorem D: over the rational numbers this module is a direct sum of shifted squarefree monomial
  ideals.
- Corollaries 3.19 and 3.20: the explicit polynomials for i = 1 and for trees whose essential
  vertices have degree three.

## Sources consulted

- https://arxiv.org/abs/1609.05611v1 (full text; Theorems A, C and D, Corollary B, Theorem 3.17,
  Corollaries 3.19 and 3.20)
