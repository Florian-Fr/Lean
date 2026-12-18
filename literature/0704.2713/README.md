# Tverberg's theorem with constraints

Stephan Hell, *Tverberg's theorem with constraints*, Journal of Combinatorial Theory, Series A
115(8), 1402–1416; DOI 10.1016/j.jcta.2008.02.007.

Source: arXiv:0704.2713 — https://arxiv.org/abs/0704.2713

Formalized in this collection; the authors of the paper were not involved.

Establishes families of constraint graphs that can be avoided in topological Tverberg partitions,
then applies them to counting Tverberg partitions. Matching constraints (Theorem 2), plus path and
cycle cases of Theorem 3, including disjoint unions of paths or cycles.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2 | `TopComb.tverbergCx_avoidMatching` | proved | For prime-power r≥3 and N≥(r−1)(d+1), any set of pairwise-disjoint edges (2-element vertex subsets) can be avoided in a Tverberg partition; as in the printed matching-constraint theorem. |
| Theorem 3(iii), and disjoint union of paths in (v) | `TopComb.tverbergCx_avoidPaths` | proved | For prime power q≥4, every induced nonempty subgraph has a degree≤1 vertex and all induced subgraphs have max degree≤2. This is the linear-forest case. |
| Theorem 3(iv), and disjoint union of paths and cycles in (v) | `TopComb.tverbergCx_avoidDegreeTwo` | proved | For prime power q≥5, max degree≤2 suffices (any union of paths and cycles). |
| Theorem 3(i), and (v) for unions of complete graphs (via Engström’s criterion) | `TopComb.tverbergCx_engstrom` | proved | Engström’s local criterion: for prime-power r and a graph G on the vertices of Δ_N, N ≥ (r−1)(d+1), with 2\|N(v)\|+\|N²(v)\| < r for every v, avoiding the edges of G keeps the Tverberg property. A disjoint union of complete graphs K_l with 2l < q+2 has 2(l−1) < q and no vertices at distance two, so Theorem 3(i) and its disjoint unions are special cases; there is no separate wrapper for them. |
| Theorem 3(iii), and disjoint union of paths in (v) (forest form) | `TopComb.tverbergCx_avoidLinearForest` | proved | For prime-power r ≥ 4 (the paper’s q > 3) and an acyclic graph of maximum degree ≤ 2 (a disjoint union of paths), avoiding its edges keeps the Tverberg property. |
| Theorem 3(iv), and disjoint union of paths and cycles in (v) (neighbourhood form) | `TopComb.tverbergCx_avoidMaxDegTwo_of_five_le` | proved | The same as tverbergCx_avoidDegreeTwo with the degree bound written through neighbourhoods: prime-power r ≥ 5 and every vertex with at most two neighbours. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.tverbergCx_avoidMatching` | [Lean file](../../lib/TopComb/Tverberg/HellMatching.lean) | [Audit](../../lib/Audit/Kneser.lean) |
| `TopComb.tverbergCx_avoidPaths` | [Lean file](../../lib/TopComb/Tverberg/GraphTverberg.lean) | [Audit](../../lib/Audit/Kneser.lean) |
| `TopComb.tverbergCx_avoidDegreeTwo` | [Lean file](../../lib/TopComb/Tverberg/HellCycles.lean) | [Audit](../../lib/Audit/HellCycles.lean) |
| `TopComb.tverbergCx_engstrom` | [Lean file](../../lib/TopComb/Tverberg/GraphTverberg.lean) | [Audit](../../lib/Audit/Kneser.lean) |
| `TopComb.tverbergCx_avoidLinearForest` | [Lean file](../../lib/TopComb/Tverberg/GraphTverberg.lean) | [Audit](../../lib/Audit/Kneser.lean) |
| `TopComb.tverbergCx_avoidMaxDegTwo_of_five_le` | [Lean file](../../lib/TopComb/Tverberg/HellCycles.lean) | [Audit](../../lib/Audit/HellCycles.lean) |

## Differences from the paper

Lean uses the complex of independent vertex subsets and allows dimension at least (q−1)(d+1), not
just equality. Printed (iii–iv) give paths and cycles individually before disjoint unions in (v).

All statements are about TverbergCx r d L for a complex L of faces of Δ_N: every map (Fin (N+1) → ℝ)
→ ℝ^d continuous on |L| has r nonempty pairwise disjoint faces of L with a common image point. Each
is a stronger form of the printed one: N ≥ (r−1)(d+1), d = 0 allowed, and continuity is needed only
on the complex of faces without an edge of the graph. The paper’s q is r.

The library uses the equivariant reduction of the paper (configuration space without partitions
using an edge, and Volovikov’s lemma), with the configuration space taken as the independence
complex of G □ K_q as in Engström’s arXiv:1002.3447. Lemmas 13 and 14 are proved for that
independence complex by the level step of Engström’s induction rather than for the paper’s complexes
D_{l,q} and E_{l,q}.


## Not formalized

- Theorems 5 and 6 (Tverberg partition counts and Sierksma's conjecture for d=2,q=3).
- Theorem 3(ii) for stars K_{1,l} with q/2 ≤ l < q−1 (for 2l < q it follows from Engström’s
  criterion) and Lemma 12 behind it; Theorem 3(v) for disjoint unions that mix complete graphs or
  stars with paths or cycles. Theorems 1, 4, 7, 8 and 11, Proposition 9 and Lemma 10 are results
  from the literature quoted in the paper.

## Sources consulted

- https://arxiv.org/pdf/0704.2713 (Theorems 2, 3, 5, 6)
- https://www.sciencedirect.com/science/article/pii/S0097316508000411
- https://arxiv.org/abs/0704.2713v2 (statements compared; comment says accepted by JCTA)
