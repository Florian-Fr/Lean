# Answers to some problems about graph coloring test graphs

Takahiro Matsushita, *Answers to some problems about graph coloring test graphs*, European J.
Combin. 45 (2015), 59–64.

Source: arXiv:1303.1277 — https://arxiv.org/abs/1303.1277

Formalized in this collection; the authors of the paper were not involved.

Test graphs give lower bounds for chromatic numbers from the topology of Hom complexes. The paper
shows that every graph with chromatic number 2 is a homotopy test graph, and that a graph can be a
Stiefel–Whitney test graph for one involution and not for another one. All numbered statements:
Theorems 3, 4 and 7, Lemmas 5 and 6, Propositions 8 and 10, Corollaries 9 and 12 and Remark 11.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3 | `TopComb.HomComplex.isHomotopyTestGraph_of_chromaticNumber_eq_two` | proved | A graph whose chromatic number is 2 is a homotopy test graph. |
| Theorem 4 | `TopComb.HomComplex.exists_isStiefelWhitneyTestGraph_and_not` | proved | There is a finite graph with two involutions that flip an edge, such that it is a Stiefel–Whitney test graph for the first one and not for the second one. |
| Lemma 6 | `TopComb.HomComplex.IsHomotopyTestGraph.of_retract` | proved | If a retract of a graph T is a homotopy test graph, then so is T. |
| Theorem 7 | `TopComb.HomComplex.isHomotopyTestGraph_of_isContained` | proved | A graph with chromatic number n ≥ 2 that contains the complete graph on n vertices is a homotopy test graph. |
| Theorem 7, the condition n ≥ 2 | `TopComb.HomComplex.isHomotopyTestGraph_iff_two_le` | proved | A graph T with chromatic number n that contains the complete graph on n vertices is a homotopy test graph if and only if n ≥ 2. |
| Section 2, graphs without edges | `TopComb.HomComplex.IsHomotopyTestGraph.exists_adj` | proved | A homotopy test graph has an edge. |
| Proposition 8 | `TopComb.HomComplex.IsStiefelWhitneyTestGraph.of_between` | proved | If there are equivariant homomorphisms A → T → B and A and B are Stiefel–Whitney test graphs with the same chromatic number, then T is a Stiefel–Whitney test graph. |
| Corollary 9 | `TopComb.HomComplex.isStiefelWhitneyTestGraph_twoPentagonsReflection` | proved | The graph K of Figure 1 with the reflection in the horizontal line is a Stiefel–Whitney test graph. |
| Proposition 10 | `TopComb.HomComplex.not_isStiefelWhitneyTestGraph_twoPentagonsExchange` | proved | The graph K with the reflection in the vertical line is not a Stiefel–Whitney test graph. |
| Proposition 10, the class w₁ | `TopComb.HomComplex.w₁Power_one_twoPentagonsExchange_ne_zero` | proved | For the reflection in the vertical line the first Stiefel–Whitney class of Hom(K, K₃) is not zero. |
| Remark 11 | `TopComb.HomComplex.not_satisfiesHeightBound_twoPentagonsExchange` | proved | With the reflection in the vertical line K is not a test graph in the sense of Dochtermann and Schultz either. |
| Corollary 12 | `TopComb.HomComplex.exists_isHomotopyTestGraph_and_not_isStiefelWhitneyTestGraph` | proved | There is a finite homotopy test graph with an involution that flips an edge, for which it is not a Stiefel–Whitney test graph. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.HomComplex.isHomotopyTestGraph_of_chromaticNumber_eq_two` | [Lean file](../../lib/TopComb/Index/HomotopyTestGraphs.lean) | [Audit](../../lib/Audit/TwoPentagons.lean) |
| `TopComb.HomComplex.exists_isStiefelWhitneyTestGraph_and_not` | [Lean file](../../lib/TopComb/Hom/TwoPentagons.lean) | [Audit](../../lib/Audit/TwoPentagons.lean) |
| `TopComb.HomComplex.IsHomotopyTestGraph.of_retract` | [Lean file](../../lib/TopComb/Index/HomotopyTestGraphs.lean) | [Audit](../../lib/Audit/TwoPentagons.lean) |
| `TopComb.HomComplex.isHomotopyTestGraph_of_isContained` | [Lean file](../../lib/TopComb/Index/HomotopyTestGraphs.lean) | [Audit](../../lib/Audit/TwoPentagons.lean) |
| `TopComb.HomComplex.isHomotopyTestGraph_iff_two_le` | [Lean file](../../lib/TopComb/Index/HomotopyTestGraphs.lean) | [Audit](../../lib/Audit/TwoPentagons.lean) |
| `TopComb.HomComplex.IsHomotopyTestGraph.exists_adj` | [Lean file](../../lib/TopComb/Index/HomotopyTestGraphs.lean) | [Audit](../../lib/Audit/TwoPentagons.lean) |
| `TopComb.HomComplex.IsStiefelWhitneyTestGraph.of_between` | [Lean file](../../lib/TopComb/Index/HomotopyTestGraphs.lean) | [Audit](../../lib/Audit/TwoPentagons.lean) |
| `TopComb.HomComplex.isStiefelWhitneyTestGraph_twoPentagonsReflection` | [Lean file](../../lib/TopComb/Hom/TwoPentagons.lean) | [Audit](../../lib/Audit/TwoPentagons.lean) |
| `TopComb.HomComplex.not_isStiefelWhitneyTestGraph_twoPentagonsExchange` | [Lean file](../../lib/TopComb/Hom/TwoPentagons.lean) | [Audit](../../lib/Audit/TwoPentagons.lean) |
| `TopComb.HomComplex.w₁Power_one_twoPentagonsExchange_ne_zero` | [Lean file](../../lib/TopComb/Hom/TwoPentagons.lean) | [Audit](../../lib/Audit/TwoPentagons.lean) |
| `TopComb.HomComplex.not_satisfiesHeightBound_twoPentagonsExchange` | [Lean file](../../lib/TopComb/Hom/TwoPentagons.lean) | [Audit](../../lib/Audit/TwoPentagons.lean) |
| `TopComb.HomComplex.exists_isHomotopyTestGraph_and_not_isStiefelWhitneyTestGraph` | [Lean file](../../lib/TopComb/Hom/TwoPentagons.lean) | [Audit](../../lib/Audit/TwoPentagons.lean) |

## Differences from the paper

Theorem 7 has the condition n ≥ 2. The paper recalls in Section 2 that a graph without edges is not
a homotopy test graph.

In the definition of homotopy test graphs the graphs G have no loops, and the inequality is required
if Hom(T, G) is not empty. In the other case it is trivial with the convention of the paper that the
connectivity of the empty space is −∞.

The graph T may be infinite in Theorems 3 and 7 and in Lemma 6.

Lemma 5 on retracts of k-connected spaces is a lemma of the library.

In Proposition 10 the class is shown to be nonzero from a path between a point and its image,
without an equivariant map from the circle.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- arXiv:1303.1277v2 (full text)
