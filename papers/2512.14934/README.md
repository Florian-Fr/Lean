# An optimal Brouwer's fixed point theorem for discontinuous functions

> H. Adams, F. Frick, *An optimal Brouwer's fixed point theorem for discontinuous functions*,
> [arXiv:2512.14934](https://arxiv.org/abs/2512.14934).

The formalization follows version 1 of the paper
([arXiv:2512.14934v1](https://arxiv.org/abs/2512.14934v1)). It covers the Main Theorem, Lemmas 1 and
2 (the Vietoris–Rips lemma), the one-dimensional statements of Section 2, and the Optimality Result,
together with the statements of the introduction: the modulus of discontinuity and its comparison
with `ε`-continuity, Klee's theorem, which the paper cites, and the remarks on the constants `R_n`.

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`OptimalBrouwer`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Main Theorem, approximate fixed points | `main_theorem` | [`Main.lean`](OptimalBrouwer/Main.lean) |
| Lemma 1, nearby vertex in a convex hull | `exists_dist_le_of_mem_convexHull` | [`HullProximity.lean`](OptimalBrouwer/HullProximity.lean) |
| Lemma 2, Vietoris–Rips lemma | `IsEpsContinuous.rips_lemma` | [`Rips.lean`](OptimalBrouwer/Rips.lean) |
| Optimality Result, for `0 < ε ≤ R n` | `optimality` | [`Optimality.lean`](OptimalBrouwer/Optimality.lean) |
| Optimality Result, for `R n ≤ ε` | `optimality_of_R_le` | [`Optimality.lean`](OptimalBrouwer/Optimality.lean) |
| Main Theorem and Optimality Result, sharp threshold | `sharp_upper`, `sharp_lower` | [`Sharp.lean`](OptimalBrouwer/Sharp.lean) |
| Optimality Result, printed range for `n ≥ 2` | `not_optimality_as_printed`, `exists_dist_self_le_one` | [`Counterexample.lean`](OptimalBrouwer/Counterexample.lean) |
| Section 2, one-dimensional statements | `main_theorem_one`, `optimality_one` | [`Sharp.lean`](OptimalBrouwer/Sharp.lean) |
| Introduction, Klee's theorem (cited) | `klee_theorem` | [`Klee.lean`](OptimalBrouwer/Klee.lean) |
| Introduction, modulus of discontinuity and `ε`-continuity | `modulusOfDiscontinuity_le`, `isEpsContinuous_of_modulusOfDiscontinuity_le` | [`Introduction.lean`](OptimalBrouwer/Introduction.lean) |
| Introduction, values and limit of `R_n` | `R_one`, `R_two`, `R_three`, `R_succ_lt`, `tendsto_R` | [`Basic.lean`](OptimalBrouwer/Basic.lean), [`Introduction.lean`](OptimalBrouwer/Introduction.lean) |
| Introduction, every self-map of `Bⁿ` is 2-continuous | `isEpsContinuous_two` | [`Introduction.lean`](OptimalBrouwer/Introduction.lean) |

**Not formalized:** Nothing; every numbered result is formalized.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| closed unit ball of `ℝ^n` | `Ball` | [`Basic.lean`](OptimalBrouwer/Basic.lean) |
| ε-continuity | `IsEpsContinuous` | [`Basic.lean`](OptimalBrouwer/Basic.lean) |
| edge length `R n`, sharp threshold | `R`, `threshold` | [`Basic.lean`](OptimalBrouwer/Basic.lean), [`Sharp.lean`](OptimalBrouwer/Sharp.lean) |
| modulus of discontinuity `δ(f)` | `modulusOfDiscontinuity` | [`Introduction.lean`](OptimalBrouwer/Introduction.lean) |
| Vietoris–Rips complex | `vietorisRips` | [`Rips.lean`](OptimalBrouwer/Rips.lean) |

**Unit ball.** `Ball n` is the subtype `Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1`. It has
real dimension `n`, radius `1`, and the inherited Euclidean metric.

**ε-continuity.** `IsEpsContinuous ε f`: every point has a neighborhood whose image has extended
diameter at most `ENNReal.ofReal ε`.

**Threshold.** `R n = √(2(n+1)/n)` is the edge length of a regular simplex of unit radius, and
`threshold n ε = min (ε / R n) 1`.

**Modulus of discontinuity.** `modulusOfDiscontinuity f` takes values in `[0, ∞]`: it is the
infimum of the extended reals `δ` such that every point has a neighborhood whose image has
extended diameter at most `δ`, and `∞` when there is none.

**Vietoris–Rips complex.** `vietorisRips X r` is an abstract simplicial complex with the paper's
closed threshold `dist x y ≤ r`. Tau Ceti represents faces as nonempty finite sets.

## Differences from the paper

**Main Theorem and Lemma 2.** The statements assume `0 ≤ ε`, as the paper implicitly does
(`main_theorem`, `IsEpsContinuous.rips_lemma`). `IsEpsContinuous ε f` bounds image diameters by
`ENNReal.ofReal ε`, which is `0` for negative `ε`, so without this assumption a negative `ε` would
be read as `0`. This convention is confirmed by the author.

**Optimality Result.** The printed range reads `0 < ε ≤ 2`; the formalization uses the intended
`0 < ε ≤ R n` (`optimality`). For `n = 1` the two agree, since `R 1 = 2` (`optimality_one`). For
`n ≥ 2` and `R n < ε ≤ 2`, the tolerances `ε'` with `1 ≤ ε' < ε / R n` cannot be obstructed: the
origin satisfies `dist 0 (f 0) ≤ 1` for every self-map of the unit ball
(`exists_dist_self_le_one`, `not_optimality_as_printed`). For `ε ≥ R n` every tolerance below `1`
is obstructed (`optimality_of_R_le`). This reading is confirmed by the author.

**Introduction.** Klee's theorem (`klee_theorem`) assumes that `X` is nonempty and `ε ≥ 0`, and the
second comparison of the modulus of discontinuity with `ε`-continuity
(`isEpsContinuous_of_modulusOfDiscontinuity_le`) assumes `ε ≥ 0`, as the paper implicitly does:
for empty `X` there is no point at all, and a negative `ε` would be read as `0`, as for the Main
Theorem. This convention is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Lemma 2 with the exact target scale `ε` | `IsEpsContinuous.exists_rips_simplicialMap` | [`Rips.lean`](OptimalBrouwer/Rips.lean) |
| Unit regular simplex | `exists_unit_regular_simplex` | [`Simplex.lean`](OptimalBrouwer/Simplex.lean) |
| Scaled maps of the optimality construction | `exists_simplex_map` | [`Optimality.lean`](OptimalBrouwer/Optimality.lean) |
| Klee's theorem with an `ε`-fixed point | `klee_theorem_le` | [`Klee.lean`](OptimalBrouwer/Klee.lean) |
| Main Theorem for `δ(f) ≤ ε` | `main_theorem_of_modulus` | [`Introduction.lean`](OptimalBrouwer/Introduction.lean) |
| `R_n > √2` | `sqrt_two_lt_R` | [`Introduction.lean`](OptimalBrouwer/Introduction.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/Convex/WeightedVariance.lean`: the finite weighted-variance lemmas;
  [`OptimalBrouwer/Variance.lean`](OptimalBrouwer/Variance.lean) gives them paper-facing names;
* TauCeti, `TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint`: the Brouwer fixed point theorem;
* TauCeti, `TauCeti.Analysis.Convex.SchauderFixedPoint`: Schauder's fixed point theorem
  (`schauderFixedPoint_compactConvex`), for Klee's theorem;
* TauCeti, `TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map`: continuous maps of
  simplicial geometric realizations. The package vendors no files.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also runs the library's
[`Audit/WeightedVariance.lean`](../../lib/Audit/WeightedVariance.lean), and replays, besides the
13 modules of this package, `TopComb.Convex.WeightedVariance` and the three Tau Ceti modules listed
under "Dependencies". [`verification.txt`](verification.txt) is the output of a run. Do not run
`lake update`.

## Layout

```
OptimalBrouwer/Basic.lean            Ball n, ε-continuity, R n
OptimalBrouwer/Brouwer.lean          the Brouwer theorem for Ball n, from Tau Ceti
OptimalBrouwer/Variance.lean         paper-facing names for the weighted-variance lemmas
OptimalBrouwer/HullProximity.lean    Lemma 1
OptimalBrouwer/Approximation.lean    continuous local convex approximations
OptimalBrouwer/Main.lean             the Main Theorem
OptimalBrouwer/Rips.lean             Lemma 2: Vietoris–Rips maps
OptimalBrouwer/Simplex.lean          a unit regular simplex
OptimalBrouwer/Optimality.lean       the Optimality Result
OptimalBrouwer/Counterexample.lean   the printed optimality range for n ≥ 2
OptimalBrouwer/Sharp.lean            the sharp threshold and Section 2
OptimalBrouwer/Introduction.lean     the modulus of discontinuity, R n, 2-continuity
OptimalBrouwer/Klee.lean             Klee's theorem
Audit.lean                           statements and axiom checks
scripts/verify.sh                    verification of this package
verification.txt                     output of a run of scripts/verify.sh
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
