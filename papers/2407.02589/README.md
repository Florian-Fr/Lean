# Youden’s demon is Sylvester’s problem

> F. Frick, A. Newman, W. Pegden, *Youden’s demon is Sylvester’s problem*,
> [arXiv:2407.02589](https://arxiv.org/abs/2407.02589).

All numbered results of version 1 of the paper
([arXiv:2407.02589v1](https://arxiv.org/abs/2407.02589v1)) are formalized: Theorems 1, 3, 4 and
7, Corollaries 5 and 6, Lemmas 9 and 12, Observation 11, Definitions 8 and 10, and equation (1);
Theorem 4 answers Question 2. For independent standard Gaussian samples, the number above the
sample mean determines the distribution of the smaller side of the unique Radon partition of
`d+2` Gaussian points in dimension `d`. The theorems the paper cites, the formulas of David
(Theorem 3) and the counts of Cover and Eckhoff (Theorem 7), are proved here.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in `Youden`.
[`formalization.yaml`](formalization.yaml) records the same information in machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1, existence and uniqueness of Radon partitions | `radon_exists`, `radon_unique` | [`Radon.lean`](Youden/Radon.lean) |
| Question 2 and Theorem 4, smaller-side probability | `thm4`, `thm4_mid` | [`Main.lean`](Youden/Main.lean) |
| Equation (1), planar convex position probability | `cor_planar` | [`Planar.lean`](Youden/Planar.lean) |
| Theorem 3, equations (2) and (3) | `david_four`, `david_five` | [`FiniteValues.lean`](Youden/FiniteValues.lean) |
| Theorem 3, equation (4) | `david_fixed_asymptotic`, `david_fixed_ratio_tendsto_one` | [`DavidAsymptotic.lean`](Youden/DavidAsymptotic.lean) |
| Corollary 5, equation (5) | `cor5` | [`Corollaries.lean`](Youden/Corollaries.lean) |
| Corollary 6, equation (6) | `cor6` | [`DavidCorollary.lean`](Youden/DavidCorollary.lean) |
| Theorem 7, Cover–Eckhoff partition counts | `Cover.thm7_radon`, `Cover.thm7_affine`, `Cover.thm7_linear` | [`Cover.lean`](Youden/Cover.lean) |
| Observation 11, invariance of the projected law | `nu_invariant` | [`GaleGeometry.lean`](Youden/GaleGeometry.lean) |
| Lemmas 9 and 12, Gale duality couplings | `lemma9`, `lemma12` | [`GaleDuality.lean`](Youden/GaleDuality.lean) |

**Not formalized:** Nothing; every numbered result is formalized.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Youden probability | `youden` | [`Defs.lean`](Youden/Defs.lean) |
| Radon partitions, smaller-side event, convex position | `IsRadonPartition`, `smallSideEq`, `ConvexPosition` | [`Defs.lean`](Youden/Defs.lean) |
| Definitions 8 and 10, centered Gaussian laws | `rho`, `nu` | [`GaleGeometry.lean`](Youden/GaleGeometry.lean) |

**Youden probability.** `youden n k` is the probability that exactly `k` of `n` independent
standard Gaussian observations lie strictly above their mean.

**Centered Gaussian laws.** Centering is defined by subtracting the sample barycenter, which
directly specifies the degenerate Gaussian law.

## Differences from the paper

**Theorem 4.** The printed midpoint reads `k = (d+1)/2` and the range `k ≤ ⌊(d+1)/2⌋`; the
formalization uses the intended `2k = d+2` and `2k < d+2` (`thm4`, `thm4_mid`). There are `d+2`
points, so the two sides of a split have the same size exactly when `2k = d+2`, as the remark
after the theorem, `2P(d+2,k) = P(d+2,k) + P(d+2,d+2−k)`, indicates. This reading is confirmed by
the author.

**Corollary 6.** The sentence of the corollary speaks of the probability that the points are in
convex position, while its left-hand side `1 − Pr(X_d ≠ 1) = Pr(X_d = 1)` is the probability that
they are not. The formalization states the asymptotic for the probability that the `d+2` points
fail to be in convex position (`cor6`), which is what the formula gives. This reading is confirmed
by the author.

**Theorem 7.** "General position" is read as affine general position for the counts of Radon
partitions and affine separations, and as linear general position (no `d` of the points on a
hyperplane through the origin) for the count of linear separations, as the paper implicitly does.
With affine general position alone the linear count can fail: a single point at the origin has no
linear separation ([`CoverPositionExample.lean`](Youden/CoverPositionExample.lean)). As in the
paper, a partition and its complement are counted once. This convention is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Youden probability through order statistics | `youden_eq_prob_between_orderStatistics` | [`OrderStatistics.lean`](Youden/OrderStatistics.lean) |
| Labeled version of Theorem 4 | `radon_law` | [`RadonLaw.lean`](Youden/RadonLaw.lean) |
| Radon-split and convex-position events are Borel | `isClosed_radonPartition`, `isOpen_convexPosition` | [`RadonMeasurable.lean`](Youden/RadonMeasurable.lean) |
| Radon partitions as separations of the Gale dual | `IsGaleDual.radon_iff_strictSeparation`, `IsGaleDual.generalPosition` | [`GaleSeparations.lean`](Youden/GaleSeparations.lean) |
| Ambiguous and extreme vectors of separable dichotomies, separating surfaces (T. M. Cover, 1965) | `Cover.card_ambiguous`, `Cover.card_extreme`, `Cover.sum_card_extreme`, `Cover.card_surfaceSeparations` | [`CoverAmbiguous.lean`](Youden/CoverAmbiguous.lean) |

For `0 < k < n`, `youden n k` also equals the probability that the mean falls strictly between the
`k`th and `(k+1)`st largest observations. `radon_law` is the law of each individual Radon split.
Each fixed Radon-split event is closed and the convex-position event is open, so both are Borel
measurable (with measurability corollaries). For a nonempty configuration in affine general
position, each Radon partition corresponds to a strict homogeneous separation of its Gale dual, for
each labeled split individually; in the complementary dimension, the Gale point vectors are
themselves in linear general position.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* from the library, Sheppard's Gaussian quadrant formula `measureReal_stdGaussian_quadrant`
  ([`TopComb/Gaussian/Quadrant.lean`](../../lib/TopComb/Gaussian/Quadrant.lean));
* from TauCeti, Gaussian projections, ranks and densities, the uniform law on the sphere, Dirichlet
  laws, measurable selection and the unitary group (`TauCeti.Probability.Distributions.*`,
  `TauCeti.MeasureTheory.*`, `TauCeti.Analysis.Matrix.*`).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean) (the
statement of every result and a `#print axioms` guard for each), and replays the modules of this
package through Lean's kernel with `leanchecker`. `REPLAY_JOBS` sets the number of parallel kernel
processes. The library has its own check, `../../lib/scripts/verify.sh`.

## Layout

```
Youden/Defs.lean, Events.lean, Rows.lean    Gaussian samples, Radon and convex-position events
Youden/Radon.lean, ConvexPosition.lean      Theorem 1 and convex position
Youden/Main.lean                            Theorem 4
Youden/Planar.lean, Corollaries.lean        equation (1) and Corollary 5
Youden/FiniteValues.lean, Moments.lean, Quadrant.lean
                                            Theorem 3, equations (2) and (3)
Youden/David*.lean                          Theorem 3, equation (4), and Corollary 6
Youden/Cover*.lean                          Theorem 7 (Cover–Eckhoff)
Youden/Gale*.lean                           Definitions 8 and 10, Observation 11, Lemmas 9 and 12
Youden/OrderStatistics.lean, RadonLaw.lean, RadonMeasurable.lean
                                            order statistics, the labeled law, Borel events
Youden/*.lean (others)                      Gaussian rows, directions, compression and rotations
Audit.lean                                  statements and axiom checks
scripts/verify.sh                           verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is described
above.
