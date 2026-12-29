# Hedetniemi's conjecture for Kneser hypergraphs

Hossein Hajiabolhassan, Frédéric Meunier, *Hedetniemi's conjecture for Kneser hypergraphs*, arXiv
(2014).

Source: arXiv:1410.3021 — https://arxiv.org/abs/1410.3021

Formalized in this collection; the authors of the paper were not involved.

The categorical product of hypergraphs extends the categorical product of graphs. Zhu conjectured
that its chromatic number is the minimum of the chromatic numbers of the factors. The paper bounds
the chromatic number of a product of Kneser hypergraphs of the same rank from below by the
colorability defects and by the alternation numbers of the factors. The equality of Zhu follows for
the usual Kneser hypergraphs of the same rank. By later theorems, the equality does not hold for all
pairs of graphs. Shitov (arXiv:1905.02167) found the first counterexamples. The construction of
Raanes (arXiv:2608.07818) is more general: it gives pairs of graphs of arbitrarily large chromatic
number whose product has a proper coloring with five colors. Theorems 1 and 2, Corollary 1, the
equality for factors that attain the lower bounds, the bound by altermatic numbers for products of
graphs, and the families (1) and (3) of graphs in Section 3.2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `TopComb.KneserProducts.defect_bound` | proved | For finitely many set families without the empty set and a rank r ≥ 2, the chromatic number of the product of their Kneser hypergraphs of rank r, multiplied by r − 1, is at least the minimum of their r-colorability defects. |
| Theorem 1, rounded | `TopComb.KneserProducts.rounded_defect` | proved | The bound of Theorem 1 with the quotient by r − 1 rounded up. |
| Theorem 2 | `TopComb.KneserProducts.alternation_bound` | proved | The same bound with the number of points minus the r-alternation number in place of the r-colorability defect. |
| Theorem 2, rounded | `TopComb.KneserProducts.rounded_alternation` | proved | The bound of Theorem 2 with the quotient by r − 1 rounded up. |
| Corollary 1 | `TopComb.KneserProducts.usual_chromatic` | proved | For r ≥ 2 and nᵢ ≥ r·kᵢ ≥ r, the chromatic number of the product of the usual Kneser hypergraphs of rank r is the minimum of the chromatic numbers of the factors. |
| Corollary 1, value | `TopComb.KneserProducts.usual_value` | proved | In Corollary 1 the chromatic number is the minimum of the quotients (nᵢ − r(kᵢ − 1))/(r − 1), rounded up. |
| Section 1.3, tight factors | `TopComb.KneserProducts.defect_tight` | proved | If the chromatic number of every factor attains the bound by its colorability defect, then the chromatic number of the product is the minimum of the chromatic numbers of the factors. |
| Section 3.1, tight factors | `TopComb.KneserProducts.chromatic_eq_min` | proved | If the chromatic number of every factor attains the bound by its alternation number, then the chromatic number of the product is the minimum of the chromatic numbers of the factors. |
| Lemmas 3 and 7, threshold families | `TopComb.KneserProducts.threshold_gap` | proved | If the bound by the ordered alternation number of rank p·q exceeds (p·q − 1)c for a family, then the bound of rank p for the family of its threshold sets exceeds (p − 1)c. |
| Lemmas 2 and 6, prime rank | `TopComb.KneserProducts.prime_contradiction` | proved | For a prime p, there is no proper coloring with c ≥ 2 colors of a product of Kneser hypergraphs of rank p if the bound by the ordered alternation number exceeds (p − 1)c for every factor. |
| Lemmas 1 and 5, all ranks | `TopComb.KneserProducts.forces` | proved | For every rank r ≥ 2, every coloring of the product with c colors has r vertices of the same color whose entries in each factor are pairwise disjoint, if the bound by the ordered alternation number exceeds (r − 1)c for every factor. |
| Theorem 2, colorings | `TopComb.KneserProducts.Proper.alternation` | proved | If a product of Kneser hypergraphs of rank r has a proper coloring with c colors, then some factor has at most (r − 1)c points more than its alternation number. |
| Section 3.2, altermatic number | `TopComb.KneserProducts.altermatic_le` | proved | The altermatic number of a graph is at most its chromatic number. |
| Section 3.2, products of graphs | `TopComb.KneserProducts.altermatic_product` | proved | The chromatic number of the categorical product of two graphs is at least the minimum of their altermatic numbers. |
| Section 3.2, equality | `TopComb.KneserProducts.tensor_chromatic` | proved | If the chromatic numbers of two graphs are equal to their altermatic numbers, then the chromatic number of the categorical product is the minimum of the two chromatic numbers. |
| Section 3.2 (1), altermatic number | `TopComb.KneserProducts.parallel_altermatic` | proved | For a finite set in which every point has at least two copies and a family of nonempty patterns, the Kneser graph of all copies of the patterns has equal chromatic and altermatic numbers. |
| Section 3.2 (1) | `TopComb.KneserProducts.parallel_product` | proved | The chromatic number of the categorical product of two such graphs is the minimum of the two chromatic numbers. |
| Section 3.2 (3), altermatic number | `TopComb.KneserProducts.multiple_altermatic` | proved | A multiple Kneser graph, whose vertices are the sets of k ≥ 1 elements with at most a prescribed number of elements in each class of a partition, has equal chromatic and altermatic numbers. |
| Section 3.2 (3) | `TopComb.KneserProducts.multiple_product` | proved | The chromatic number of the categorical product of two multiple Kneser graphs is the minimum of the two chromatic numbers. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.KneserProducts.defect_bound` | [Lean file](../../lib/TopComb/KneserProducts/Categorical.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |
| `TopComb.KneserProducts.rounded_defect` | [Lean file](../../lib/TopComb/KneserProducts/Uniform.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |
| `TopComb.KneserProducts.alternation_bound` | [Lean file](../../lib/TopComb/KneserProducts/Categorical.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |
| `TopComb.KneserProducts.rounded_alternation` | [Lean file](../../lib/TopComb/KneserProducts/Uniform.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |
| `TopComb.KneserProducts.usual_chromatic` | [Lean file](../../lib/TopComb/KneserProducts/Uniform.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |
| `TopComb.KneserProducts.usual_value` | [Lean file](../../lib/TopComb/KneserProducts/Uniform.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |
| `TopComb.KneserProducts.defect_tight` | [Lean file](../../lib/TopComb/KneserProducts/Uniform.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |
| `TopComb.KneserProducts.chromatic_eq_min` | [Lean file](../../lib/TopComb/KneserProducts/Categorical.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |
| `TopComb.KneserProducts.threshold_gap` | [Lean file](../../lib/TopComb/KneserProducts/Threshold.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |
| `TopComb.KneserProducts.prime_contradiction` | [Lean file](../../lib/TopComb/KneserProducts/Prime.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |
| `TopComb.KneserProducts.forces` | [Lean file](../../lib/TopComb/KneserProducts/Rank.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |
| `TopComb.KneserProducts.Proper.alternation` | [Lean file](../../lib/TopComb/KneserProducts/Rank.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |
| `TopComb.KneserProducts.altermatic_le` | [Lean file](../../lib/TopComb/KneserProducts/Graphs.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |
| `TopComb.KneserProducts.altermatic_product` | [Lean file](../../lib/TopComb/KneserProducts/Graphs.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |
| `TopComb.KneserProducts.tensor_chromatic` | [Lean file](../../lib/TopComb/KneserProducts/Graphs.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |
| `TopComb.KneserProducts.parallel_altermatic` | [Lean file](../../lib/TopComb/KneserProducts/Parallel.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |
| `TopComb.KneserProducts.parallel_product` | [Lean file](../../lib/TopComb/KneserProducts/Parallel.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |
| `TopComb.KneserProducts.multiple_altermatic` | [Lean file](../../lib/TopComb/KneserProducts/Multiple.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |
| `TopComb.KneserProducts.multiple_product` | [Lean file](../../lib/TopComb/KneserProducts/Multiple.lean) | [Audit](../../lib/Audit/KneserProducts.lean) |

## Differences from the paper

The product is defined for any finite nonempty set of factors at once: a set of tuples is an edge if
each of its projections is an edge. The paper defines the product of two hypergraphs and uses that
it is associative.

The prime case uses a theorem of Dold type for free actions on finite posets. The paper uses a lemma
of Tucker type for the cyclic group of order p.

The prime case is proved directly for alternation numbers, and Theorem 1 is derived from Theorem 2.
The paper proves Theorem 1 first and sketches the changes for Theorem 2.

For a block in which some but not all labels have a member of the family, the level uses the longest
alternating subsequence, bounded by the alternation number. The paper uses the longest alternating
subsequence without a member of the family in one label.

The direction of a partial labelling is taken from one selected block. The paper uses an equivariant
map on the tuples of label sets of all blocks.

The step to composite ranks, which the paper omits for alternation numbers, is written out. It uses
the colorability defect of the family of threshold sets.

The altermatic number is a supremum over the finite families without the empty set whose Kneser
graph is homomorphically equivalent to the graph.

The family (1) of Section 3.2 is formalized for set families: each point is replaced by at least two
copies, and each member by all choices of one copy of each of its points. For a multigraph the
points are the edges of the underlying simple graph, and the members are the edge sets of the copies
of a simple graph with at least one edge.

The equality of the chromatic and the altermatic number for the families (1) and (3) is proved. The
paper cites it.


## Not formalized

- The families (2) and (4) of Section 3.2, on matchings and on spanning trees of dense graphs, for
  which the paper cites the equality of the chromatic and the altermatic number.
- The 2-stable Kneser hypergraphs and the multiple Kneser hypergraphs of rank larger than two, which
  the paper names as further examples for Theorem 2.
- The statement on iterated Mycielski constructions in Section 3.2.
- The remark on the strong altermatic number.

## Sources consulted

- arXiv:1410.3021v1 (full text)
