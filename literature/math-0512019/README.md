# Colorful subgraphs in Kneser-like graphs

Gábor Simonyi, Gábor Tardos, *Colorful subgraphs in Kneser-like graphs*, arXiv preprint (2005).

Source: arXiv:math/0512019 — https://arxiv.org/abs/math/0512019

Formalized in this collection; the authors of the paper were not involved.

Topological lower bounds on the chromatic number force colorful complete bipartite subgraphs with
any prescribed split of the colors. Theorems 1 and 3, Corollaries 2, 4, 5 and 6, and Remarks 2 and
3.

Formalization: FanCovering, paper package 2509.07247, and TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3 | `FanCovering.prescribed_bipartition` | proved | For a finite graph with coind(B₀(G)) ≥ d and a proper coloring with d+1 colors, every split of the colors into S and its complement occurs on a complete bipartite subgraph with one vertex of each color; either side may be empty. |
| Theorem 1 | `FanCovering.theorem_4_2` | proved | For a family F of nonempty subsets of {1, …, n} with colorability defect c and a proper coloring of KG(F) by m ordered colors there is a complete bipartite subgraph on c vertices with c different colors that occur alternating on the two sides. |
| Corollary 2 | `TopComb.colorabilityDefect_le_three` | proved | If for any two members of a family of nonempty sets at most one member is disjoint from both, the 2-colorability defect of the family is at most 3. |
| Theorem 3, sets of vertices | `TopComb.HasPrescribedBipartitions.exists_sides` | proved | The two sides as disjoint sets of vertices with one vertex for each color of S and of its complement. |
| Theorem 3, direct form | `TopComb.hasPrescribedBipartitions_of_coindexGE` | proved | If coind B₀(G) ≥ d, every proper coloring of G with d + 1 colors has colorful complete bipartite subgraphs for every bipartition of the colors. |
| Remark 2 | `TopComb.BoxComplex.coindexGE_kneserGraph` | proved | coind B₀(KG(F)) ≥ cd₂(F) − 1 for a family F of nonempty sets, stated as cd₂(F) ≥ e + 1 gives coindex at least e. |
| Corollary 4 | `TopComb.le_circularChromaticNumber_of_coindexGE` | proved | A graph with odd coind B₀(G) = d has circular chromatic number at least d + 1. |
| Corollary 5(i) | `TopComb.hasPrescribedBipartitions_kneserGraph_fin` | proved | Kneser graphs KG(n, k) with t = n − 2k + 2 for k ≥ 1 and n ≥ 2k. |
| Corollary 5(ii) | `TopComb.hasPrescribedBipartitions_schrijverGraph` | proved | Schrijver graphs SG(n, k) with t = n − 2k + 2 for k ≥ 1 and n ≥ 2k. |
| Corollary 5(iii) | `TopComb.hasPrescribedBipartitions_borsukGraph` | proved | Borsuk graphs on S^d with parameter α < 2 and d + 2 colors. |
| Corollary 5(iii), finite subgraphs | `TopComb.BoxComplex.exists_coindexGE_borsukGraph` | proved | For α < 2 the Borsuk graph on S^d has a finite induced subgraph H with coind B₀(H) ≥ d + 1. |
| Corollary 5(iv) | `TopComb.hasPrescribedBipartitions_localColoringGraph` | proved | The graphs U(t + 1, ⌊(t + 3)/2⌋) for every t ≥ 1, with one odd map for both parities of t. |
| Corollary 5(v) | `TopComb.hasPrescribedBipartitions_wideColoringGraph` | proved | The graphs W(s, t) for s ≥ 1 and t ≥ 2. |
| Corollary 5(vi) | `TopComb.hasPrescribedBipartitions_circularCompleteGraph` | proved | Circular complete graphs K_{p/q} for which t = ⌈p/q⌉ is odd and at least 3. |
| Corollary 5(vii) | `TopComb.hasPrescribedBipartitions_mycielskiGraph` | proved | Generalized Mycielski graphs M_r(G) for r ≥ 1 and coind B₀(G) ≥ d, with d + 2 colors. |
| Coindex of generalized Mycielski graphs | `TopComb.BoxComplex.coindexGE_mycielskiGraph` | proved | coind B₀(M_r(G)) ≥ coind B₀(G) + 1 for r ≥ 1; this covers iterated constructions in Corollary 5(vii). |
| Section 3.2.6, circular complete graphs with ⌈p/q⌉ even | `TopComb.not_hasPrescribedBipartitions_circularCompleteGraph` | proved | For p < 2mq and m ≥ 1 there is a proper coloring of K_{p/q} with 2m colors and a bipartition of the colors without such a complete bipartite subgraph. |
| Corollary 6 | `TopComb.exists_ground_bipartition_kneserGraph_fin` | proved | For every proper coloring of KG(n, k) with n − 2k + 2 colors and every set S of colors the ground set is the union of disjoint sets E and Eᶜ such that the k-subsets of E have exactly the colors in S and those of Eᶜ exactly the other colors. |
| Remark 3 | `TopComb.HasPrescribedBipartitions.exists_ground_bipartition` | proved | The conclusion of Corollary 6 for every graph of nonempty sets with adjacency given by disjointness that satisfies the conclusion of Theorem 3; Schrijver graphs and Kneser graphs of families are separate corollaries. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `FanCovering.prescribed_bipartition` | [Lean file](../../papers/2509.07247/FanCovering/PrescribedBipartition.lean) | [Audit](../../papers/2509.07247/Audit.lean) |
| `FanCovering.theorem_4_2` | [Lean file](../../papers/2509.07247/FanCovering/Zigzag.lean) | [Audit](../../papers/2509.07247/Audit.lean) |
| `TopComb.colorabilityDefect_le_three` | [Lean file](../../lib/TopComb/Index/PrescribedBipartition.lean) | [Audit](../../lib/Audit/ColorfulBipartiteSubgraphs.lean) |
| `TopComb.HasPrescribedBipartitions.exists_sides` | [Lean file](../../lib/TopComb/Index/PrescribedBipartition.lean) | [Audit](../../lib/Audit/ColorfulBipartiteSubgraphs.lean) |
| `TopComb.hasPrescribedBipartitions_of_coindexGE` | [Lean file](../../lib/TopComb/Index/PrescribedBipartition.lean) | [Audit](../../lib/Audit/ColorfulBipartiteSubgraphs.lean) |
| `TopComb.BoxComplex.coindexGE_kneserGraph` | [Lean file](../../lib/TopComb/Index/KneserBoxComplex.lean) | [Audit](../../lib/Audit/KneserBoxComplex.lean) |
| `TopComb.le_circularChromaticNumber_of_coindexGE` | [Lean file](../../lib/TopComb/Index/SimonyiTardos.lean) | [Audit](../../lib/Audit/CircularColoring.lean) |
| `TopComb.hasPrescribedBipartitions_kneserGraph_fin` | [Lean file](../../lib/TopComb/Index/PrescribedBipartition.lean) | [Audit](../../lib/Audit/ColorfulBipartiteSubgraphs.lean) |
| `TopComb.hasPrescribedBipartitions_schrijverGraph` | [Lean file](../../lib/TopComb/Index/PrescribedBipartition.lean) | [Audit](../../lib/Audit/ColorfulBipartiteSubgraphs.lean) |
| `TopComb.hasPrescribedBipartitions_borsukGraph` | [Lean file](../../lib/TopComb/Index/BorsukGraph.lean) | [Audit](../../lib/Audit/ColorfulBipartiteSubgraphs.lean) |
| `TopComb.BoxComplex.exists_coindexGE_borsukGraph` | [Lean file](../../lib/TopComb/Index/BorsukGraph.lean) | [Audit](../../lib/Audit/ColorfulBipartiteSubgraphs.lean) |
| `TopComb.hasPrescribedBipartitions_localColoringGraph` | [Lean file](../../lib/TopComb/Index/LocalColoringGraph.lean) | [Audit](../../lib/Audit/ColorfulBipartiteSubgraphs.lean) |
| `TopComb.hasPrescribedBipartitions_wideColoringGraph` | [Lean file](../../lib/TopComb/Index/ColorfulGraphFamilies.lean) | [Audit](../../lib/Audit/ColorfulBipartiteSubgraphs.lean) |
| `TopComb.hasPrescribedBipartitions_circularCompleteGraph` | [Lean file](../../lib/TopComb/Index/ColorfulGraphFamilies.lean) | [Audit](../../lib/Audit/ColorfulBipartiteSubgraphs.lean) |
| `TopComb.hasPrescribedBipartitions_mycielskiGraph` | [Lean file](../../lib/TopComb/Index/ColorfulGraphFamilies.lean) | [Audit](../../lib/Audit/ColorfulBipartiteSubgraphs.lean) |
| `TopComb.BoxComplex.coindexGE_mycielskiGraph` | [Lean file](../../lib/TopComb/Index/MycielskiBoxComplex.lean) | [Audit](../../lib/Audit/ColorfulBipartiteSubgraphs.lean) |
| `TopComb.not_hasPrescribedBipartitions_circularCompleteGraph` | [Lean file](../../lib/TopComb/Index/ColorfulGraphFamilies.lean) | [Audit](../../lib/Audit/ColorfulBipartiteSubgraphs.lean) |
| `TopComb.exists_ground_bipartition_kneserGraph_fin` | [Lean file](../../lib/TopComb/Index/PrescribedBipartition.lean) | [Audit](../../lib/Audit/ColorfulBipartiteSubgraphs.lean) |
| `TopComb.HasPrescribedBipartitions.exists_ground_bipartition` | [Lean file](../../lib/TopComb/Index/PrescribedBipartition.lean) | [Audit](../../lib/Audit/ColorfulBipartiteSubgraphs.lean) |

## Differences from the paper

The hypothesis “χ(G) = coind(B₀(G)) + 1 = t” is stated as a proper (d+1)-coloring together with
coind(B₀(G)) ≥ d, which is equivalent because coind ≤ ind ≤ χ − 1.

B₀(G) is the flag complex on V × {1, 2} (same side, or adjacent across); the nonemptiness of V is
harmless.

Theorem 3 needs only a proper coloring with d + 1 colors and coind B₀(G) ≥ d; in the families of
Corollary 5 the coindex bound is proved, so the chromatic number is not a hypothesis.

Theorem 1 is stated for colorability defect equal to c; Corollary 2 has the direct proof that the
paper mentions, not the one through Theorem 1.


## Not formalized

- The general theorem of Bacon and Tucker, which the paper quotes for its proof of Theorem 3, is not
  stated; Theorem 3 is obtained from the Borsuk–Ulam theorem.

## Sources consulted

- https://arxiv.org/abs/math/0512019 (TeX e-print, all sections; read on 2026-12-24)
