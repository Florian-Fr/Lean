# Colorful subgraphs in Kneser-like graphs

Gábor Simonyi, Gábor Tardos, *Colorful subgraphs in Kneser-like graphs*, arXiv preprint (2005).

Source: arXiv:math/0512019 — https://arxiv.org/abs/math/0512019

Formalized in this collection; the authors of the paper were not involved.

Topological lower bounds on the chromatic number force colorful complete bipartite subgraphs with
any prescribed split of the colors. Theorem 3.

Formalization: Paper package 2509.07247 (FanCovering).

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3 | `FanCovering.prescribed_bipartition` | proved | For a finite graph with coind(B₀(G)) ≥ d and a proper coloring with d+1 colors, every split of the colors into S and its complement occurs on a complete bipartite subgraph with one vertex of each color; either side may be empty. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `FanCovering.prescribed_bipartition` | [Lean file](../../papers/2509.07247/FanCovering/PrescribedBipartition.lean) | [Audit](../../papers/2509.07247/Audit.lean) |

## Differences from the paper

The hypothesis “χ(G) = coind(B₀(G)) + 1 = t” is stated as a proper (d+1)-coloring together with
coind(B₀(G)) ≥ d, which is equivalent because coind ≤ ind ≤ χ − 1.

B₀(G) is the flag complex on V × {1, 2} (same side, or adjacent across); the nonemptiness of V is
harmless.


## Not formalized

- Theorem 1, Corollary 2 and the other results of the paper are not formalized here.

## Sources consulted

- https://arxiv.org/abs/math/0512019 (TeX e-print: Theorem 3 and the box complex B₀(G); read on
  2026-12-21)
