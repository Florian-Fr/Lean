# Torsion in the homology of random simplicial complexes

**Resolves the conjecture of Łuczak and Peled on torsion in random simplicial complexes: it does not hold
in any dimension `d ≥ 2`.**

This package contains new results. They have not been published in a journal or on the arXiv.

Let `Y_d(n, p)` be the Linial–Meshulam random complex: it has `n` vertices and all faces of dimension
less than `d`, and it contains each `d`-dimensional face independently with probability `p`. Its
homology in degree `d` becomes large at the density `n p = c_d^*`, where `c_d^* = -log t / (1 - t)^d`
and `t` is the unique root in `(0, 1)` of `(d + 1)(1 - t) + (1 + d t) log t = 0` (N. Linial and Y.
Peled, *On the phase transition in random simplicial complexes*, Ann. of Math. 184 (2016),
[arXiv:1410.1281](https://arxiv.org/abs/1410.1281)). T. Łuczak and Y. Peled conjectured that
`H_{d-1}(Y_d(n, p); ℤ)` is torsion-free with high probability whenever `|n p - c_d^*|` stays bounded
away from zero (*Integral homology of random simplicial complexes*, Discrete Comput. Geom. 59 (2018),
Section 4, [arXiv:1607.06985](https://arxiv.org/abs/1607.06985)). The conjecture is restated by M.
Kahle, F. H. Lutz, A. Newman and K. Parsons
([arXiv:1710.05683](https://arxiv.org/abs/1710.05683)).

**Theorem.** For every `d ≥ 2` and every fixed `c > 5(d² - 1)` the group `H_{d-1}(Y_d(n, c/n); ℤ)`
has an element of order two with probability bounded away from zero for all large `n`. Since
`c_d^* < 5(d² - 1)`, the conjecture does not hold in any dimension `d ≥ 2`.

For `d ≥ 3` torsion is even typical: if `n p → ∞` and `n p ≤ a log n` with `0 < a < (d - 2)/5`, then
`H_{d-1}(Y_d(n, p); ℤ)` has an element of order two with high probability. Odd primes occur in the
same way in large dimensions. The source of the torsion is local: a Möbius band with five triangles,
a configuration that A. Mészáros found in random two-dimensional hypertrees, and its joins with
simplices in higher dimensions. The rest of the random complex fills the boundary of the band.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. The Lean code is part of the library, in the
modules `Torsion…` of [`TopComb/Probability/RandomGraph`](../../lib/TopComb/Probability/RandomGraph);
this package collects the results. Names are in `TopComb.LinialMeshulam` unless another namespace is
given. [`formalization.yaml`](formalization.yaml) records the same information in machine-readable
form.

## Results

| Result | Lean | File |
| --- | --- | --- |
| The conjecture of Łuczak and Peled does not hold for any `d ≥ 2` | `not_torsionConfinement` | [`TorsionCriticalDensity.lean`](../../lib/TopComb/Probability/RandomGraph/TorsionCriticalDensity.lean) |
| Torsion of order two with probability bounded away from zero for fixed `c > 5(d² - 1)` | `exists_pos_le_hasOrder_two`, `not_tendsto_torsionFree` | [`TorsionCriticalDensity.lean`](../../lib/TopComb/Probability/RandomGraph/TorsionCriticalDensity.lean) |
| The probability of torsion of order two in `H_1(Y_2(200m, 100/(200m)); ℤ)` is at least `2^{-2012}` for every `m ≥ 1` | `TopComb.RandomGraph.grouped_singular_integral_torsion_probability`, `TopComb.RandomGraph.luczak_peled_counterexample` | [`TorsionExplicitCounterexample.lean`](../../lib/TopComb/Probability/RandomGraph/TorsionExplicitCounterexample.lean) |
| The critical density: `c_d^*` is well defined, `c_d^* ≤ 4(d + 1)/3`, `c_d^* < 5(d² - 1)`, `c_2^* < 100` | `existsUnique_criticalRoot`, `criticalDensity_le`, `criticalDensity_lt`, `criticalDensity_two_lt` | [`TorsionCriticalDensity.lean`](../../lib/TopComb/Probability/RandomGraph/TorsionCriticalDensity.lean) |
| Torsion of order two with high probability for `d ≥ 3`, `n p → ∞` and `n p ≤ a log n`, `a < (d - 2)/5` | `tendsto_hasOrder_two`, `tendsto_torsionFree_zero` | [`TorsionPentagonAllDimensions.lean`](../../lib/TopComb/Probability/RandomGraph/TorsionPentagonAllDimensions.lean), [`TorsionCriticalDensity.lean`](../../lib/TopComb/Probability/RandomGraph/TorsionCriticalDensity.lean) |
| Lower bounds for the lower limit of the probability of torsion of order two | `sq_le_liminf_hasOrder_two`, `sq_mul_le_liminf_hasOrder_two` | [`TorsionPentagonAllDimensions.lean`](../../lib/TopComb/Probability/RandomGraph/TorsionPentagonAllDimensions.lean), [`TorsionPentagonDimensionTwo.lean`](../../lib/TopComb/Probability/RandomGraph/TorsionPentagonDimensionTwo.lean) |
| Torsion of every prime order `ℓ` with high probability for `d ≥ 6ℓ - 1` and slowly growing density | `tendsto_hasOrder_prime`, `exists_forall_tendsto_hasOrder_primes` | [`TorsionPrimeOrders.lean`](../../lib/TopComb/Probability/RandomGraph/TorsionPrimeOrders.lean) |
| A block of the boundary matrix with determinant `±ℓ` | `exists_triangles_det` | [`TorsionPrimeBlock.lean`](../../lib/TopComb/Probability/RandomGraph/TorsionPrimeBlock.lean) |
| A filled isolated pattern gives an element of order `ℓ` | `hasOrder_of_filled`, `RidgePattern.goodProb_ge` | [`TorsionPatternCriterion.lean`](../../lib/TopComb/Probability/RandomGraph/TorsionPatternCriterion.lean), [`TorsionPatternLimit.lean`](../../lib/TopComb/Probability/RandomGraph/TorsionPatternLimit.lean) |
| Minimal cocycles have large coboundaries (Meshulam and Wallach) | `mul_card_support_le` | [`TorsionMinimalCocycles.lean`](../../lib/TopComb/Probability/RandomGraph/TorsionMinimalCocycles.lean) |
| The cocycles of isolated ridges are independent with high probability | `tendsto_isolatedRidgesIndependent` | [`TorsionIsolatedRidges.lean`](../../lib/TopComb/Probability/RandomGraph/TorsionIsolatedRidges.lean) |
| The probability that a pattern is isolated | `TopComb.RandomGraph.pentagonIsolationProb_eq` | [`TorsionPentagonProbability.lean`](../../lib/TopComb/Probability/RandomGraph/TorsionPentagonProbability.lean) |

## Idea of the proof

Consider the Möbius band with vertices `v_0, …, v_4` and triangles `v_i v_{i+1} v_{i+2}`, indices
modulo 5. Its five interior edges are `v_i v_{i+1}`. Suppose that these five triangles belong to the
random complex and that no other triangle contains one of the interior edges. Then the rows of the
interior edges in the boundary matrix vanish outside a `5 × 5` block of determinant `±2`, whose rank is
5 over `ℚ` and 4 over `𝔽_2`. If the boundary of the band is a sum of boundaries of other triangles
modulo two, the rank of the whole matrix drops modulo two, and `H_1` has an element of order two. For
`d ≥ 3` the band is joined with a simplex on `d - 2` further vertices, and for an odd prime `ℓ` the
band is replaced by a disk whose boundary is wrapped `ℓ` times around a circle. The boundary of the
band is filled with positive probability above the critical density, and with probability tending to
one if `n p → ∞`.

## Not formalized

* Torsion for every fixed `c` with `c_d^* < c ≤ 5(d² - 1)`, and torsion of odd order at fixed density.
* Torsion-freeness in dimension two for `n p → ∞`, and freeness for `n p ≥ (d/2 + ε) log n`.
* The numerical values of `c_2^*` and `c_3^*`.

## Notes on the statements

* Homology is integral singular homology of the geometric realization. The probability is the sum of
  the weights of all sets of `d`-faces with the required property.
* The probability `p` is a number in `[0, 1]`. The hypothesis of the conjecture is formalized as
  `ε ≤ |n p - c_d^*|` for all `n`, for some `ε > 0`.
* With high probability means with probability tending to one as `n → ∞`, for fixed `d`.

## Verification

`scripts/verify.sh` builds the modules with warnings as errors, checks the statements and axioms in
[`Audit.lean`](Audit.lean), and replays the modules through Lean's kernel. Further audit files are
[`LuczakPeledTorsion.lean`](../../lib/Audit/LuczakPeledTorsion.lean) and
[`LuczakPeledTorsionGeneral.lean`](../../lib/Audit/LuczakPeledTorsionGeneral.lean).

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The proofs and the Lean code were
written by AI coding agents under the direction of Florian Frick. The correctness of the Lean code
is checked by machine (build, axiom audit, kernel replay).
