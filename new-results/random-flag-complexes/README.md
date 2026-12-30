# The subcritical collapse phase of random flag complexes

**Resolves Newman’s conjecture on the subcritical phase of random flag complexes.**

This package contains new results. They have not been published in a journal or on the arXiv.

Let `G(n, p)` be the random graph on `n` vertices in which every edge is present with probability
`p`, independently of the others. Its flag complex `X(n, p)` has the cliques of the graph as its
simplices. Fix `d ≥ 2`. For `p = (a/n)^(1/d)` with a constant `a > 0`, homology in degree `d` can
appear in `X(n, p)` for two reasons. The boundary of the cross-polytope of dimension `d + 1` can
occur as a subcomplex, and the number of its copies is bounded in probability. For large `a` there
are also cycles that have a positive proportion of all simplices.

A. Newman, *One-sided sharp thresholds for homology of random flag complexes*
([arXiv:2108.04299](https://arxiv.org/abs/2108.04299)), calls a complex
*almost `d`-collapsible* if elementary collapses lead to a complex of dimension at most `d` whose
`d`-simplices form disjoint boundaries of cross-polytopes. He proved that this holds with high
probability if `a^(1/d) < 1/(2^(2d+1) d)`. He conjectured it for all `a < γ_d`, where

`γ_d = inf { -log(1 - x)/x^d : 0 < x < 1 }`

is the threshold for collapsibility in the model of Linial and Meshulam. L. Aronshtam, N. Linial,
T. Łuczak and R. Meshulam ([arXiv:1010.1400](https://arxiv.org/abs/1010.1400)) computed it and
proved that below it a complex is collapsible or contains the boundary of a simplex. L. Aronshtam
and N. Linial ([arXiv:1307.2684](https://arxiv.org/abs/1307.2684)) proved that it is sharp. One has
`γ_2 = 2.455…` and `γ_3 = 3.089…`.

This package proves the conjecture of Newman for all `a < γ_d`. It is the first of the three
assertions of his Conjecture 7.1. The other two concern `a > γ_d`. As consequences, the homology of
`X(n, p)` in degree `d` with integer coefficients is free with high probability. Its rank is the
number of cross-polytope boundaries in the graph, and it converges in distribution to a
Poisson variable with mean `a^(2(d+1)) / (2^(d+1) (d+1)!)`. The same holds for the dimension of the
homology with coefficients in any field.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. The Lean code is part of the library, in
[`TopComb/Probability/RandomGraph`](../../lib/TopComb/Probability/RandomGraph); this package
collects the results. Names are in `TopComb.RandomGraph`. [`formalization.yaml`](formalization.yaml)
records the same information in machine-readable form.

## Results

| Result | Lean | File |
| --- | --- | --- |
| Almost collapsibility for `0 < a < γ_d` | `whp_newman_first_phase` | [`NewmanFirstPhase.lean`](../../lib/TopComb/Probability/RandomGraph/NewmanFirstPhase.lean) |
| Collapse to vertex-disjoint cross-polytope boundaries | `whp_newman_first_phase_disjoint` | [`NewmanFirstPhase.lean`](../../lib/TopComb/Probability/RandomGraph/NewmanFirstPhase.lean) |
| Integral homology in degree `d` | `whp_newman_first_phase_integral_rank` | [`NewmanFirstPhase.lean`](../../lib/TopComb/Probability/RandomGraph/NewmanFirstPhase.lean) |
| Poisson limit of the rank | `tendsto_newman_first_phase_integral_rank_poisson` | [`NewmanFirstPhase.lean`](../../lib/TopComb/Probability/RandomGraph/NewmanFirstPhase.lean) |
| Homology over a field | `whp_newman_first_phase_field_rank`, `tendsto_newman_first_phase_field_rank_poisson` | [`ActualCrosspolytopeFieldRank.lean`](../../lib/TopComb/Probability/RandomGraph/ActualCrosspolytopeFieldRank.lean) |
| Poisson limit of the number of cross-polytope boundaries, all `a ≥ 0` | `tendsto_crossCount_poissonMeasure_mass` | [`NewmanCrossPolytopeMoments.lean`](../../lib/TopComb/Probability/RandomGraph/NewmanCrossPolytopeMoments.lean) |
| Cross-polytope boundaries are induced, disjoint and have maximal facets | `whp_cross_copies_clean_critical` | [`NewmanCrossPolytopeMoments.lean`](../../lib/TopComb/Probability/RandomGraph/NewmanCrossPolytopeMoments.lean) |
| Flag complexes of small density are almost collapsible (after Newman) | `almostHighCollapsible_of_newmanDegreeDensity` | [`NewmanFlagDensityCollapse.lean`](../../lib/TopComb/Probability/RandomGraph/NewmanFlagDensityCollapse.lean) |
| Small vertex sets have small density | `whp_newmanDegreeDensity_critical` | [`ActualFlagDensity.lean`](../../lib/TopComb/Probability/RandomGraph/ActualFlagDensity.lean) |
| Free ridges can be collapsed at any time | `commute_free_ridge_exact` | [`CollapseCommutation.lean`](../../lib/TopComb/Probability/RandomGraph/CollapseCommutation.lean) |
| Collapses of the strong components after peeling give a collapse | `RidgePeels.almostHighCollapsible_of_local_strong_components` | [`CollapseComponentTransfer.lean`](../../lib/TopComb/Probability/RandomGraph/CollapseComponentTransfer.lean) |
| Components of a core stay near the root | `core_component_localized` | [`CoreLocalization.lean`](../../lib/TopComb/Probability/RandomGraph/CoreLocalization.lean) |
| Decay of the peeling recursion below `γ_d` | `peelingProb_double_exponential_of_lt_threshold` | [`SubcriticalPeeling.lean`](../../lib/TopComb/Probability/RandomGraph/SubcriticalPeeling.lean) |

## The proof

A ridge is a simplex of dimension `d - 1`. As long as some ridge lies in exactly one `d`-simplex,
both are removed. This peeling process ends with a *core*, in which every ridge of a `d`-simplex
lies in at least two of them. The main step shows that with high probability the strong components
of the core have `n^(o(1))` vertices, although the components before the peeling can be very large.

For this, the cliques near a given `d`-simplex are explored round by round, in the manner of B.
Bollobás and O. Riordan, *Clique percolation* ([arXiv:0804.0867](https://arxiv.org/abs/0804.0867)).
Only a bounded number of cliques arise in an exceptional way, from an additional edge. All others
form a forest, which is compared with a forest of independent Poisson trees with mean `b`, for some
`b` between `a` and `γ_d`. A simplex of the core that is far from the exceptional cliques has a
complete tree of descendants of large depth. The probability of such a tree satisfies the recursion
`q ↦ 1 - exp(-b q^d)`, and for `b < γ_d` it decays doubly exponentially in the depth. So all
simplices of a component of the core are near one of the exceptional cliques, and there are few of
these.

A flag complex on `n^(o(1))` vertices of `X(n, p)` has few edges, and by a lemma of Newman it is
almost `d`-collapsible. The complex that is left after the peeling need not be a flag complex. But a
collapse of a free ridge can be moved to the beginning of every sequence of collapses. Hence the
original flag complexes on the vertex sets of the components can be used in place of the peeled
ones, and the collapses of the components fit together.

## Not formalized

* For `d = 2`: the fundamental group is free with high probability if `a < γ_2`.
* The second and the third assertion of Conjecture 7.1 of Newman, for `a > γ_d`. They are open here.

## Notes on the statements

* "With high probability" means that the probability tends to 1 for `n → ∞` (`WHP`). The edge
  probability is `criticalEdgeProb a d n`. It is `(a/n)^(1/d)` for all `n ≥ a`, `n ≥ 1`
  (`criticalEdgeProb_coe`), and it is cut off at 1 for smaller `n`.
* `AlmostHighCollapsible d K` is a stronger form of almost `d`-collapsibility in one respect: the
  collapses use only pairs of simplices of dimension at least `d - 1`, so all simplices of dimension
  below `d - 1` stay. The boundaries of cross-polytopes are allowed to overlap in this notion. In
  `whp_newman_first_phase_disjoint` they have no common vertices, and all copies in the original
  complex are among them.
* The faces are finite sets of vertices, with the empty set in `allCliqueFaces`. The statements on
  collapses to disjoint boundaries and on homology use the clique complex without the empty face.
* The number `crossCount d G` counts the subgraphs of `G` that are isomorphic to the graph of the
  cross-polytope of dimension `d + 1`, not necessarily induced.
* Homology is singular homology of the geometric realization. The limit theorem says that the
  probability that the rank is `k` converges to the Poisson probability of `k`, for every `k`.

## Verification

`scripts/verify.sh` builds the modules with warnings as errors, checks the statements and axioms in
[`Audit.lean`](Audit.lean), and replays the modules through Lean's kernel. Further audit files are
[`NewmanFlagPhaseFull.lean`](../../lib/Audit/NewmanFlagPhaseFull.lean) and
[`NewmanFlagPhase.lean`](../../lib/Audit/NewmanFlagPhase.lean).

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The proofs and the Lean code were
written by AI coding agents under the direction of Florian Frick. The correctness of the Lean code
is checked by machine (build, axiom audit, kernel replay).
