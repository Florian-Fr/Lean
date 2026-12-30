# Positive dependence for colored percolation

Nikita Gladkov, Igor Pak, *Positive dependence for colored percolation*, arXiv (2023).

Source: arXiv:2307.09606 — https://arxiv.org/abs/2307.09606

Formalized in this collection; the authors of the paper were not involved.

Color the edges of a graph uniformly at random with four colors a, b, c, d. The edges with colors in
a pair, such as ab, form a percolation of density one half, and two pairs that share a color are
independent. The paper shows that for three increasing properties the probability that they hold for
the pairs ab, ac and bc is at most the product of their probabilities, while for the pairs ab, ac
and ad it is at least this product. The inequalities reverse for decreasing properties and extend to
any number of percolations defined by a parity condition. Applications concern crossing
probabilities and a critical probability for a five-color model. Theorem 1, inequalities (6), (7),
(8) and (12), and the critical probability of the five-color model.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, pairwise independence | `TopComb.ColoredPercolation.pairwise_independent` | proved | On a finite edge set, events of the form "ab-edges have property U" and "ac-edges have property V" are pairwise independent from each other and from any event on the bc-edges or on the ad-edges. |
| Theorem 1, (3) and (4) | `TopComb.ColoredPercolation.upward` | proved | For increasing properties U, V, W, P(U_ab ∩ V_ac ∩ W_bc) ≤ P(U_ab)P(V_ac)P(W_bc) and P(U_ab ∩ V_ac ∩ W_ad) ≥ P(U_ab)P(V_ac)P(W_ad). |
| Theorem 1, increasing functions | `TopComb.ColoredPercolation.tripleSum_le` | proved | The inequality (3) for three increasing real functions in place of indicators. |
| Inequalities (6) and (7) | `TopComb.ColoredPercolation.downward` | proved | For decreasing properties both inequalities of Theorem 1 hold in the reverse direction. |
| Inequality (8) | `TopComb.ColoredPercolation.parity_downward` | proved | For k independent uniform random subsets and their symmetric difference, the probability that k + 1 decreasing properties hold together is at least the product of their probabilities. |
| Inequality (12) | `TopComb.ColoredPercolation.Product.infiniteCluster_bounds` | proved | For a vertex x of a countable simple graph, θ³ ≤ P(x is in infinite clusters of the ab-, ac- and ad-edges) ≤ θ², where θ is the probability that x is in an infinite cluster of a percolation of density one half. |
| Inequality (12) for sites | `TopComb.ColoredPercolation.Product.siteInfiniteCluster_bounds` | proved | The same bounds for colored site percolation. |
| Five-color model, one edge | `TopComb.ColoredPercolation.Product.masked_edge_not_independent` | proved | In the five-color model with 0 < α < 1/4 the events that a fixed edge is an ab-edge and an ac-edge are not independent. |
| Five-color model, bounds | `TopComb.ColoredPercolation.Product.infiniteCluster_masked_bounds` | proved | In the five-color model, θ(2α)³ ≤ P_α(x) ≤ θ(2α), where θ(p) is the probability that x is in an infinite cluster of a percolation of density p. |
| Five-color model, critical probability | `TopComb.ColoredPercolation.Product.infiniteCluster_critical` | proved | If p_c ≤ 1/2, then α_c = p_c/2 for bond percolation on a countable simple graph. |
| Five-color model, general events | `TopComb.ColoredPercolation.Product.coloredCritical_eq` | proved | α_c = p_c/2 for every measurable increasing event whose critical probability is at most 1/2. |
| Five-color model, sites | `TopComb.ColoredPercolation.Product.siteInfiniteCluster_masked_bounds` | proved | For site percolation, θ(2α)³ ≤ P_α(x) ≤ θ(2α)/2. |
| Five-color model, critical probability for sites | `TopComb.ColoredPercolation.Product.siteInfiniteCluster_critical` | proved | α_c = p_c/2 for site percolation if p_c ≤ 1/2. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ColoredPercolation.pairwise_independent` | [Lean file](../../lib/TopComb/Probability/ColoredPercolation.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.ColoredPercolation.upward` | [Lean file](../../lib/TopComb/Probability/ColoredPercolation.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.ColoredPercolation.tripleSum_le` | [Lean file](../../lib/TopComb/Probability/ColoredPercolation.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.ColoredPercolation.downward` | [Lean file](../../lib/TopComb/Probability/ColoredPercolation.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.ColoredPercolation.parity_downward` | [Lean file](../../lib/TopComb/Probability/ColoredPercolationParity.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.ColoredPercolation.Product.infiniteCluster_bounds` | [Lean file](../../lib/TopComb/Probability/ColoredPercolationGraphs.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.ColoredPercolation.Product.siteInfiniteCluster_bounds` | [Lean file](../../lib/TopComb/Probability/ColoredPercolationSites.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.ColoredPercolation.Product.masked_edge_not_independent` | [Lean file](../../lib/TopComb/Probability/ColoredPercolationMasked.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.ColoredPercolation.Product.infiniteCluster_masked_bounds` | [Lean file](../../lib/TopComb/Probability/ColoredPercolationMasked.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.ColoredPercolation.Product.infiniteCluster_critical` | [Lean file](../../lib/TopComb/Probability/ColoredPercolationCritical.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.ColoredPercolation.Product.coloredCritical_eq` | [Lean file](../../lib/TopComb/Probability/ColoredPercolationCritical.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.ColoredPercolation.Product.siteInfiniteCluster_masked_bounds` | [Lean file](../../lib/TopComb/Probability/ColoredPercolationSites.lean) | [Audit](../../lib/Audit/Pak.lean) |
| `TopComb.ColoredPercolation.Product.siteInfiniteCluster_critical` | [Lean file](../../lib/TopComb/Probability/ColoredPercolationSites.lean) | [Audit](../../lib/Audit/Pak.lean) |

## Differences from the paper

The text of arXiv:2307.09606v1 is compared. The library cites a later version that is not on arXiv,
with other equation numbers.

For the five-color model the paper states that the ab-, ac- and ad-edges form pairwise independent
percolations of density 2α. Each forms a percolation of density 2α, but a fixed edge belongs to two
of them with probability α and not 4α², so they are not independent for 0 < α < 1/4. The bound α_c ≤
p_c/2 of the paper does not use this. The formal proof conditions on the set of edges whose color is
not ◊ and applies Theorem 1 to the remaining edges, which gives θ(2α)³ ≤ P_α(x) ≤ θ(2α). With p_c ≤
1/2 this yields α_c = p_c/2, which the paper suggests on the basis of numerical experiments.

Theorem 1 and inequalities (6) and (7) are also proved for measurable events on countably many
edges. The proofs approximate measurable events by compact sets and monotone cylinder events. The
paper states the results for graphs that are finite or infinite without further detail.

Inequality (8) is proved by convolution on the Boolean cube, not by repeating the induction of
Theorem 1.


## Not formalized

- The examples on crossing probabilities in rectangles, rhombi and hexagons, which use facts on
  planar percolation from the literature, and the numerical experiments.
- The conjectured limits of crossing probabilities, the limit for the majority property, and the
  remark on seven colors for general p.

## Sources consulted

- arXiv:2307.09606v1 (full text)
