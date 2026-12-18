# Local chromatic number, Ky Fan's theorem, and circular colorings

Gábor Simonyi, Gábor Tardos, *Local chromatic number, Ky Fan's theorem, and circular colorings*,
Combinatorica 26(5), 587–626; DOI 10.1007/s00493-006-0034-x (2006).

Source: arXiv:math/0407075 — https://arxiv.org/abs/math/0407075

Formalized in this collection; the authors of the paper were not involved.

Topological lower bounds for local and circular chromatic numbers and alternating-color complete
bipartite subgraphs. The local bound, the zig-zag theorem for Kneser graphs of set systems with
known colorability defect, and the even circular chromatic bound.

Formalization: TopComb library; paper packages 2509.07247 and 2106.14677.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 | `FanCovering.theorem_4_3` | proved | The paper assumes topologically t-chromatic, t≥2, i.e. coind B₀(G)≥t−1. Lean e+1 is the coindex bound, t=e+2; (e+3)/2+1 is ceil(t/2)+1. |
| Zig-zag Theorem (§3.3) and Theorem 2 | `FanCovering.theorem_4_2` | proved-weaker | For a finite set family with no empty member and cd(F)=c, a proper coloring has c strictly color-ordered vertices with all opposite-parity pairs adjacent. The general graph result is specialized to Kneser graphs. |
| Theorem 6 | `ProjectiveCodes.theorem_7` | proved | When coind B₀(G)≥2k−1, χ_c(G)≥2k, i.e. the source result for even t=2k. |
| Theorem 1 (single-coloring form) | `FanCovering.theorem_4_3_coloring` | proved | If there is an equivariant map S^(e+1) → B₀(G), every proper coloring of G with colors in ℕ has a vertex whose neighbourhood carries at least (e+3)/2 = ⌈t/2⌉ colors (t = e+2). |
| Theorem 6 (library form) | `TopComb.le_circularChromaticNumber_of_coindexGE` | proved | For a finite graph G, an equivariant map S^(2k−1) → B₀(G) gives χ_c(G) ≥ 2k; the circular chromatic number is the infimum of r > 0 for which vertices map to ℝ/πℤ with adjacent vertices at distance ≥ π/r (the arcs-on-a-circle description after Definition 7). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `FanCovering.theorem_4_3` | [Lean file](../../papers/2509.07247/FanCovering/Cyclic.lean) | [Audit](../../papers/2509.07247/Audit.lean) |
| `FanCovering.theorem_4_2` | [Lean file](../../papers/2509.07247/FanCovering/Zigzag.lean) | [Audit](../../papers/2509.07247/Audit.lean) |
| `ProjectiveCodes.theorem_7` | [Lean file](../../papers/2106.14677/ProjectiveCodes/Circular.lean) | [Audit](../../papers/2106.14677/Audit.lean) |
| `FanCovering.theorem_4_3_coloring` | [Lean file](../../papers/2509.07247/FanCovering/Cyclic.lean) | [Audit](../../papers/2509.07247/Audit.lean) |
| `TopComb.le_circularChromaticNumber_of_coindexGE` | [Lean file](../../lib/TopComb/Index/SimonyiTardos.lean) | [Audit](../../lib/Audit/CircularColoring.lean) |

## Differences from the paper

Zig-zag mapping uses Kneser graphs and colorability defect instead of arbitrary topologically
t-chromatic graphs.

B₀(G) is the flag complex on two copies of V(G) whose edges join vertices on the same side and
adjacent vertices on opposite sides (both shores may be empty); ψ(G) is the minimum over proper
colorings with colors in ℕ of the largest number of colors in a neighbourhood, plus one (Definition
1). The proof of Theorem 1 uses the topological Radon theorem for the box complex with colors on the
moment curve, not Ky Fan’s theorem.


## Not formalized

- General zig-zag theorem, tightness and upper bounds for special graphs, odd circular-coloring
  results.
- Ky Fan’s theorem as stated in Section 3.3; Theorem 3 and Proposition 4 (Schrijver graphs), Theorem
  5 (generalized Mycielski graphs) and the remaining results of Sections 4–6 are not formalized.

## Sources consulted

- https://www.renyi.hu/~tardos/simonyi.pdf (Theorems 1, 2, 6 and Zig-zag Theorem, §3.3)
- https://arxiv.org/abs/math/0407075
- https://arxiv.org/abs/math/0407075v3 (numbers used for the comparison)
