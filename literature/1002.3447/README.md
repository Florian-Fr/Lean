# A local criterion for Tverberg graphs

A. Engström, *A local criterion for Tverberg graphs*, Combinatorica 31(3), 321–332 (2011).

Source: arXiv:1002.3447 — https://arxiv.org/abs/1002.3447

Formalized in this collection; the authors of the paper were not involved.

Local degree and distance-two bounds imply that graph constraints are compatible with Tverberg
partitions. Theorem 2.2 (Hell's reduction, as restated), Corollary 3.6 and Theorem 3.7; the degree
corollary follows from the standard distance-two count.

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.2 (Hell's reduction, as restated in the paper) | `TopComb.tverbergCx_avoidGraph` | proved | For prime-power r and N ≥ (r−1)(d+1): if the realization of Ind(G □ K_r) is (N−1)-connected (IsConnBelow N), every map continuous on the complex of faces containing no edge of G has r nonempty, pairwise disjoint such faces whose images meet (TverbergCx r d (Cx.avoidEdges G)). The paper states it for N = (d+1)(q−1) and d ≥ 1. |
| Corollary 3.6 | `TopComb.IndCx.isConnBelow_indCx_boxGraph_of_engstrom` | proved | Finite nonempty graph; if 2\|N(v)\|+\|N₂(v)\|<q for all v, the independence complex of G □ K_q is (\|V\|−2)-connected (IsConnBelow \|V\|−1). |
| Theorem 3.7 | `TopComb.tverbergCx_engstrom` | proved | For prime-power r and simplex dim N≥(r−1)(d+1), each map continuous on edge-avoiding complex admits r disjoint independent faces whose images meet, provided the local neighborhood inequality. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.tverbergCx_avoidGraph` | [Lean file](../../lib/TopComb/Tverberg/GraphTverberg.lean) | [Audit](../../lib/Audit/Kneser.lean) |
| `TopComb.IndCx.isConnBelow_indCx_boxGraph_of_engstrom` | [Lean file](../../lib/TopComb/Tverberg/Engstrom.lean) | [Audit](../../lib/Audit/Kneser.lean) |
| `TopComb.tverbergCx_engstrom` | [Lean file](../../lib/TopComb/Tverberg/GraphTverberg.lean) | [Audit](../../lib/Audit/Kneser.lean) |

## Differences from the paper

The dimension N may be larger than the threshold, and continuity need only hold on the edge-avoiding
complex.

Theorem 2.2 is stated in the same stronger form as Theorem 3.7: N ≥ (q−1)(d+1), d = 0 allowed, and
continuity only on the complex of faces containing no edge of G.

Corollary 3.6: N²(v) is the set of vertices u ≠ v, not adjacent to v, with a common neighbour with
v; the hypothesis is written 2|N(v)| + |N²(v)| < q.


## Not formalized

- Corollary 3.8 (maximal degree D with D(D+1) < q) in general; only its case D = 2, q ≥ 7 is stated,
  as TopComb.tverbergCx_avoidMaxDegTwo.
- The affine version Corollary 4.2, the count of Tverberg partitions in Theorem 5.1, and Conjectures
  3.9 and 3.10.
- Lemmas 3.1, 3.2, 3.4 and Theorem 3.5 are steps of the proof in the library and are not listed
  separately.

## Sources consulted

- https://doi.org/10.1007/s00493-011-2665-9
- https://arxiv.org/pdf/1002.3447 (v2, Theorem 3.7, Corollaries 3.6, 3.8 and 4.2)
- https://arxiv.org/pdf/1002.3447v2 (Theorem 2.2, Corollary 3.8, Theorem 5.1)
