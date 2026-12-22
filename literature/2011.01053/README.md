# Fractionally balanced hypergraphs and rainbow KKM theorems

Ron Aharoni, Eli Berger, Joseph Briggs, Erel Segal-Halevi, Shira Zerbib, *Fractionally balanced
hypergraphs and rainbow KKM theorems*, Combinatorica 42 (2022), Suppl. 1, 913–951.

Source: arXiv:2011.01053 — https://arxiv.org/abs/2011.01053

Formalized in this collection; the authors of the paper were not involved.

Matchings in fractionally balanced d-partite hypergraphs and rainbow KKM theorems for products of
simplices. Theorem 6.8 (ad ≥ bm), with the extremal functions shown to be the advertised maxima.

Formalization: Paper package 1710.07722 (ColorfulKomiya).

**Review status:** Statement-level comparison; the differences listed here are confirmed by the
maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 6.8 | `ColorfulKomiya.RainbowKKM.theorem_6_8` | proved | For n ≥ 1 and positive side sizes q, bm(n, q) ≤ ad(n, q). |
| Notation 1.4 (bm is a maximum) | `ColorfulKomiya.RainbowKKM.bm_isGreatest` | proved | bm(n, q) is the greatest m such that every fractionally balanced hypergraph has a matching of size m. |
| Notation 6.6 (ad is a maximum) | `ColorfulKomiya.RainbowKKM.ad_isGreatest` | proved | ad(n, q) is the greatest m such that n KKM covers of the product of simplices always have an admissible subfamily of size m. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ColorfulKomiya.RainbowKKM.theorem_6_8` | [Lean file](../../papers/1710.07722/ColorfulKomiya/AdmissibleSubfamilies.lean) | [Audit](../../papers/1710.07722/Audit.lean) |
| `ColorfulKomiya.RainbowKKM.bm_isGreatest` | [Lean file](../../papers/1710.07722/ColorfulKomiya/AdmissibleSubfamilies.lean) | [Audit](../../papers/1710.07722/Audit.lean) |
| `ColorfulKomiya.RainbowKKM.ad_isGreatest` | [Lean file](../../papers/1710.07722/ColorfulKomiya/AdmissibleSubfamilies.lean) | [Audit](../../papers/1710.07722/Audit.lean) |

## Differences from the paper

The definitions match the paper: fractionally balanced weights are nonnegative, nonzero and of
constant degree |f|/|V_t| on each side; a matching has injective columns; an admissible subfamily
consists of distinct covers with pairwise disjoint vertices and a common point.

The common point is required to lie in the product of simplices (the paper's sets are subsets of
it). Lean also allows d = 0.


## Not formalized

- The rainbow KKM theorems of the other sections and the matching results for fractionally balanced
  hypergraphs are not formalized here.

## Sources consulted

- https://arxiv.org/abs/2011.01053 (TeX e-print, version of August 2022: Definition 1.2, Notation
  1.4, Definitions 6.1 and 6.5, Notation 6.6 and Theorem 6.8; read on 2026-12-21)
- Bibliography of arXiv:2509.07247 (journal reference)
