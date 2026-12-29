# Connectivity of pseudomanifold graphs from an algebraic point of view

Karim A. Adiprasito, Afshin Goodarzi, Matteo Varbaro, *Connectivity of pseudomanifold graphs from an
algebraic point of view*, arXiv (2014).

Source: arXiv:1409.6657 — https://arxiv.org/abs/1409.6657

Formalized in this collection; the authors of the paper were not involved.

The connectivity of the graph of a simplicial complex can be read off from the Betti table of its
face ring. The paper uses this to bound the connectivity of graphs of minimal cycles, a class of
complexes that contains the pseudomanifolds. The bound depends on the banner number of the complex.
For flag minimal cycles of dimension d − 1 the graph is (2d − 2)-connected. Propositions 1 and 4,
Theorems 6 and 12, Corollary 13 and the bounds on numbers of vertices in Lemma 9.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 12 | `TopComb.BannerComplexes.IsMinimalCycleComplex.isVertexConnected` | proved | The graph of a (d − 1)-dimensional minimal cycle with banner number b is (2d − b − 2)-connected, for coefficients in an integral domain. |
| Corollary 13, banner complexes | `TopComb.BannerComplexes.IsMinimalCycleComplex.isVertexConnected_of_isBanner` | proved | The graph of a banner (d − 1)-dimensional minimal cycle is (2d − 2)-connected. |
| Corollary 13, flag complexes | `TopComb.BannerComplexes.IsMinimalCycleComplex.isVertexConnected_of_isFlag` | proved | The graph of a flag (d − 1)-dimensional minimal cycle is (2d − 2)-connected. |
| Theorem 6 | `TopComb.BannerComplexes.isVertexConnected_of_hasProperty` | proved | If a complex of dimension d − 1 has nonzero top homology and the Betti table of its face ring has the properties 𝔄 and 𝔅_s, then its graph is (d + s − 1)-connected. |
| Proposition 1 | `TopComb.BannerComplexes.vertexConnectivity_add_rowLength` | proved | The vertex connectivity of the graph of a complex with n vertices and the length of the second row of the Betti table have the sum n − 1. |
| Proposition 1, criterion | `TopComb.BannerComplexes.isVertexConnected_iff_rowLength` | proved | The graph of a complex is k-connected if and only if k is at most n − 1 minus the length of the second row of the Betti table. |
| Proposition 4 | `TopComb.BannerComplexes.add_rowLength_two_le` | proved | For a finite table with the properties 𝔄 and 𝔅_s the lengths of the last row and of the second row differ by at least s. |
| Lemma 9, banner complexes | `TopComb.BannerComplexes.two_mul_le_card_of_not_acyc` | proved | In a banner complex an induced subcomplex with nonzero homology on chains of faces with j vertices has at least 2j vertices. |
| Lemma 9, complexes with banner links | `TopComb.BannerComplexes.le_card_of_not_acyc_of_links` | proved | If the links of the faces with b vertices are banner or boundaries of triangles, such an induced subcomplex has at least 2j − b vertices. |
| Section 4, pseudomanifolds | `TopComb.BannerComplexes.isMinimalCycleComplex_of_isPseudomanifold` | proved | A finite closed pseudomanifold of dimension n ≥ 1 is a minimal cycle modulo two. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.BannerComplexes.IsMinimalCycleComplex.isVertexConnected` | [Lean file](../../lib/TopComb/BannerComplexes/MinimalCycles.lean) | [Audit](../../lib/Audit/MinimalCycleGraphs.lean) |
| `TopComb.BannerComplexes.IsMinimalCycleComplex.isVertexConnected_of_isBanner` | [Lean file](../../lib/TopComb/BannerComplexes/MinimalCycles.lean) | [Audit](../../lib/Audit/MinimalCycleGraphs.lean) |
| `TopComb.BannerComplexes.IsMinimalCycleComplex.isVertexConnected_of_isFlag` | [Lean file](../../lib/TopComb/BannerComplexes/MinimalCycles.lean) | [Audit](../../lib/Audit/MinimalCycleGraphs.lean) |
| `TopComb.BannerComplexes.isVertexConnected_of_hasProperty` | [Lean file](../../lib/TopComb/BannerComplexes/BettiTables.lean) | [Audit](../../lib/Audit/MinimalCycleGraphs.lean) |
| `TopComb.BannerComplexes.vertexConnectivity_add_rowLength` | [Lean file](../../lib/TopComb/BannerComplexes/BettiTables.lean) | [Audit](../../lib/Audit/MinimalCycleGraphs.lean) |
| `TopComb.BannerComplexes.isVertexConnected_iff_rowLength` | [Lean file](../../lib/TopComb/BannerComplexes/BettiTables.lean) | [Audit](../../lib/Audit/MinimalCycleGraphs.lean) |
| `TopComb.BannerComplexes.add_rowLength_two_le` | [Lean file](../../lib/TopComb/BannerComplexes/BettiTables.lean) | [Audit](../../lib/Audit/MinimalCycleGraphs.lean) |
| `TopComb.BannerComplexes.two_mul_le_card_of_not_acyc` | [Lean file](../../lib/TopComb/BannerComplexes/Chains.lean) | [Audit](../../lib/Audit/MinimalCycleGraphs.lean) |
| `TopComb.BannerComplexes.le_card_of_not_acyc_of_links` | [Lean file](../../lib/TopComb/BannerComplexes/Chains.lean) | [Audit](../../lib/Audit/MinimalCycleGraphs.lean) |
| `TopComb.BannerComplexes.isMinimalCycleComplex_of_isPseudomanifold` | [Lean file](../../lib/TopComb/BannerComplexes/PseudomanifoldGraphs.lean) | [Audit](../../lib/Audit/MinimalCycleGraphs.lean) |

## Differences from the paper

The coefficient ring of a minimal cycle is an integral domain. The paper works with a ring of
coefficients without further conditions. For coefficients modulo 6, the disjoint union of a
projective plane and a surface with a singular curve that is a cycle modulo 3 has only one class up
to multiples, and its graph is not connected.

Proposition 4 is stated for all tables of natural numbers with finitely many nonzero entries that
vanish below the diagonal. Betti tables of graded ideals are of this form.

For a quotient of regularity r the number m in property 𝔄 is the largest i with β_{i,i+r} ≠ 0, the
length of the last nonzero row. The paper writes lp_r for it. With the indexing in its definition of
lp the row has the number r + 1.

Theorem 12 is proved with chains and induction on links. The paper uses the inequality of Lemma 8.


## Not formalized

- Corollary 5 on Gorenstein Koszul rings, which rests on a theorem of Backelin from the literature.
- Lemma 8, the inequality between ranks of homology groups of complementary induced subcomplexes,
  and Lemma 11.
- Remarks 3, 7 and 10.

## Sources consulted

- arXiv:1409.6657v3 (full text)
