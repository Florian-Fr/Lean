# Gromov–Hausdorff distances, Borsuk–Ulam theorems, and Vietoris–Rips complexes

> H. Adams, J. Bush, N. Clause, F. Frick, M. Gómez, M. Harrison, R. A. Jeffs, E. Lagoda, S. Lim,
> F. Mémoli, M. Moy, N. Sadovek, M. Superdock, D. Vargas-Rosario, Q. Wang, L. Zhou,
> *Gromov–Hausdorff distances, Borsuk–Ulam theorems, and Vietoris–Rips complexes*,
> [arXiv:2301.00246](https://arxiv.org/abs/2301.00246).

The formalization follows version 2 of the paper
([arXiv:2301.00246v2](https://arxiv.org/abs/2301.00246v2)). It covers Definition 1.1 and the
central results of Sections 3–7: the Main Theorem, the adjacent-sphere upper bound, both exact
circle and regular simplex scale formulas, and the sharp discontinuity results, with the lemmas,
remarks and corollaries they use; the exact scales use direct proofs in place of the cited
homotopy computations. The literature examples, the numerical comparisons and one
construction in Example 7.8 are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`GHSpheres`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Main Theorem, both inequalities | `main_theorem`, `cnk_le_two_ghDist` | [`Main.lean`](GHSpheres/Main.lean) |
| Theorem 1.2, adjacent-sphere upper bound | `two_ghDist_le` | [`Adjacent.lean`](GHSpheres/Adjacent.lean) |
| Theorem 1.3, sharp modulus-of-discontinuity lower bound | `cnk_le_modDisc` | [`ModulusBounds.lean`](GHSpheres/ModulusBounds.lean) |
| Theorems 3.1–3.4, Borsuk–Ulam and topological Radon (cited) | `thm31`, `thm32`, `thm33`, `thm34` | [`Background.lean`](GHSpheres/Background.lean) |
| Lemma 3.5, simplicial maps induced by metric distortion | `lemma35`, `lemma35_odd`, `lemma35_extended`, `lemma35_extended_odd` | [`Rips.lean`](GHSpheres/Rips.lean) |
| Lemma 4.1, finite centrally symmetric nets | `lemma41_all` | [`AllScales.lean`](GHSpheres/AllScales.lean) |
| Remark 4.2, arbitrary metric targets with an isometry | `remark42` | [`ModulusRips.lean`](GHSpheres/ModulusRips.lean) |
| Theorem 4.3, hemisphere lower bounds | `thm43_endpoint`, `thm43_bounded`, `thm43_ghDist`, `thm43_of_antipodal_model` | [`HemisphereLower.lean`](GHSpheres/HemisphereLower.lean) |
| Theorem 5.1, both circle critical scales | `thm51`, `cnk_circle_odd`, `exists_odd_circle_modDisc_le` | [`CircleUpper.lean`](GHSpheres/CircleUpper.lean) |
| Theorem 5.1, even-degree formula and odd-degree lower bound | `cnk_circle_even`, `circleRadius_le_cnk_odd` | [`CircleLower.lean`](GHSpheres/CircleLower.lean) |
| Theorem 5.2, both regular simplex thresholds | `thm52`, `cnk_succ_succ_eq_simplexAngle`, `cnk_eq_zero_iff`, `cnk_zero_target` | [`SimplexThreshold.lean`](GHSpheres/SimplexThreshold.lean) |
| Theorem 5.3, projective covering | `pi_sub_two_covRP_le_cnk`, `tendsto_cnk` | [`ProjectiveCover.lean`](GHSpheres/ProjectiveCover.lean) |
| Corollary 5.4, asymptotic distortion | `tendsto_odd_distortion` | [`Asymptotics.lean`](GHSpheres/Asymptotics.lean) |
| Remark 5.6, projective packing | `cnk_le_of_packed`, `cnk_lt_pi` | [`ProjectivePacking.lean`](GHSpheres/ProjectivePacking.lean) |
| Lemma 6.1, bounded-stretch correspondence | `lemma61` | [`BoundedStretch.lean`](GHSpheres/BoundedStretch.lean) |
| Theorem 7.1, Dubins–Schwarz bound and sharpness | `simplexAngle_le_modDisc`, `dubinsSchwarz_attained_all` | [`DubinsSchwarz.lean`](GHSpheres/DubinsSchwarz.lean) |
| Corollary 7.2, asymptotic modulus | `tendsto_odd_modDisc` | [`Asymptotics.lean`](GHSpheres/Asymptotics.lean) |
| Remark 7.3, modulus versus distortion | `modDisc_le_mapEDistortion` | [`ChordModulus.lean`](GHSpheres/ChordModulus.lean) |
| Lemma 7.4 and Remark 7.5, induced maps | `lemma74`, `remark75` | [`ModulusRips.lean`](GHSpheres/ModulusRips.lean) |
| Theorem 7.6, sharpness for every pair of dimensions | `exists_odd_modDisc_le`, `odd_modDisc_iInf_eq_cnk` | [`ModulusSharp.lean`](GHSpheres/ModulusSharp.lean) |
| Lemma 7.7, equivariant selection | `lemma77`, `lemma77_counterexample` | [`ModulusRips.lean`](GHSpheres/ModulusRips.lean) |
| Example 7.8, exact modulus attainment for circle-valued maps | `example78` | [`CircleModulus.lean`](GHSpheres/CircleModulus.lean) |
| Theorem 7.9, coindex and connectivity lower bounds | `cnk_le_modDisc_of_coindex`, `cnk_le_modDisc_of_connected` | [`ModulusBounds.lean`](GHSpheres/ModulusBounds.lean) |
| Lemma 7.10, comparison under composition | `modDiscAt_comp_le`, `modDisc_comp_le` | [`Modulus.lean`](GHSpheres/Modulus.lean) |
| Corollary 7.11 and Proposition 7.12, Euclidean spheres | `two_sin_le_modDisc`, `two_sub_two_cos_le` | [`Euclidean.lean`](GHSpheres/Euclidean.lean) |
| Lemma 7.13, Euclidean spheres | `lemma713` | [`EuclideanHelmet.lean`](GHSpheres/EuclideanHelmet.lean) |

**Not formalized:** the literature examples and numerical comparisons in §2 and Remarks 5.5 and
5.7–5.9, and the metric thickening and orbitope construction in Example 7.8; they are outside this
package.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Definition 1.1, critical coindex scale | `cnk`, `criticalScale`, `cnk_eq_sInf` | [`CriticalScale.lean`](GHSpheres/CriticalScale.lean), [`AllScales.lean`](GHSpheres/AllScales.lean) |
| Vietoris–Rips complexes | `TopComb.Rips.Model`, `TopComb.Rips.vr` | [`Rips/Basic.lean`](../../lib/TopComb/Rips/Basic.lean) |
| modulus of discontinuity | `modDisc`, `modDiscAt` | [`Modulus.lean`](GHSpheres/Modulus.lean) |
| distortion | `Metric.mapEDistortion` | [`PaperLib/Topology/MetricSpace/Correspondence.lean`](../../lib/Vendor/PaperLib/Topology/MetricSpace/Correspondence.lean) |
| Gromov–Hausdorff distance | `Metric.correspondenceEGHDist` | [`PaperLib/Topology/MetricSpace/Correspondence.lean`](../../lib/Vendor/PaperLib/Topology/MetricSpace/Correspondence.lean) |

**Vietoris–Rips complexes.** The package uses closed Rips complexes with their weak simplicial
realization (`TopComb.Rips`). At and above the diameter π the antipodal action need not be free.
The fixed midpoint of an antipodal edge gives every coindex at those scales.

**Critical scale.** `cnk n k = criticalScale (Rips.whole n) k` is the infimum of the radii `r < π`
at which the Rips realization of `S^n` has coindex at least `k` (an odd map from `S^k`), capped at
`π`.

**Modulus of discontinuity.** Distortion and modulus of discontinuity (`modDisc`, `modDiscAt`)
take values in the extended nonnegative reals.

**Gromov–Hausdorff distance.** It is the correspondence formulation (`correspondenceEGHDist`,
vendored from PaperLib), which specializes to Mathlib's `GromovHausdorff.ghDist` on compact
spaces. For Theorem 4.3, `thm43_endpoint` uses this extended distance, which applies to bounded
noncompact spaces; `thm43_bounded` gives the real-valued bound on bounded spaces, and
`thm43_ghDist` uses Mathlib's distance on compact spaces.

## Differences from the paper

**Theorem 1.3.** For the sharpness the paper prints an odd function with modulus of
discontinuity `c_{n,k} + ε`. `exists_odd_modDisc_le` gives one with `δ(f) ≤ c_{n,k} + ε`, as
Theorem 7.6 states it, and `odd_modDisc_iInf_eq_cnk` shows that the infimum of `δ(f)` over odd
`f` is `c_{n,k}`. This version is confirmed by the author.

**Remarks 4.2 and 7.5.** The paper states them for a `ℤ/2`-space `Y`. `remark42` and `remark75`
assume only an isometry `ι` of `Y`, which need not be an involution.

**Theorem 4.3.** The middle term of the printed chain concerns odd maps into `VR(X; r)`, so it
presupposes an antipodal action on `X`. The two inequalities with the middle term assume that the
isometric spherical model of `X` is invariant under antipodes, `X = −X`, as the paper implicitly
does (`thm43_of_antipodal_model`). The outer bound `2·d_GH(X, Y) ≥ c_{n,k}` needs only the printed
hypotheses (`thm43_endpoint`, `thm43_bounded`, `thm43_ghDist`). This convention is confirmed by
the author.

**Remark 5.6.** The paper says that `c_{n,k} < π` for all `k ≥ n`. `cnk_lt_pi` assumes `n ≥ 1`, as
the paper implicitly does: for `n = 0` the paper notes that `c_{0,k} = π` for every `k ≥ 1`
(`cnk_zero_target`). This convention is confirmed by the author.

**Lemma 7.7.** The printed hypothesis reads `d(y, −y) < r`; the formalization uses the intended
`r < d(y, −y)` (`lemma77`), which excludes an antipodal pair from a Rips simplex.
`lemma77_counterexample` shows that the direction matters: on the sphere with `r = π + 1`, the
edge between `y` and `−y` has a midpoint fixed by the involution, so the constant map from a point
to it is equivariant, while no odd function from a point to the sphere exists. This reading is
confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Odd-degree upper bound of Theorem 5.1 from Adamaszek–Adams | `cnk_circle_odd_le_of_connectivity` | [`CirclePacking.lean`](GHSpheres/CirclePacking.lean) |

`cnk_circle_odd_le_of_connectivity` is an alternative derivation of the odd-degree upper bound of
Theorem 5.1 from the cited Adamaszek–Adams connectivity consequence, taken as the explicit
hypothesis `CircleVRConnectivityInput`; it is the only declaration of the package with a
literature hypothesis. `thm51` proves the equality without it.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/Rips/` (`Angular.lean`, `Coindex.lean`, `CoverIndex.lean`): the weak Rips realization,
  the projective metric and the coindex of Rips complexes;
* `TopComb/Index/` (`FlagComplex.lean`, `Sphere.lean`, `Connectivity.lean`): index, coindex and
  the equivariant sphere obstruction;
* TauCeti, `TauCeti.Analysis.InnerProductSpace.Hemisphere` and `.Reflection`;
* vendored code: `PaperLib.Topology.MetricSpace.Correspondence` in `lib/Vendor/`, the
  correspondence formulation of Gromov–Hausdorff distance, copied verbatim from
  [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
  ([NOTICE](../../lib/Vendor/PaperLib/NOTICE)).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. `REPLAY_JOBS` sets the number of
parallel kernel processes. The library has its own check, `../../lib/scripts/verify.sh`.

## Layout

```
GHSpheres.lean                           root module; to use the package, import GHSpheres
GHSpheres/GeoSphere.lean, Equator.lean   the geodesic sphere and equatorial coordinates
GHSpheres/Rips.lean, RipsSelector.lean   Rips complexes, induced maps, Lemma 3.5
GHSpheres/CriticalScale.lean, AllScales.lean, Nets.lean
                                         Definition 1.1, Lemma 4.1
GHSpheres/Background.lean                Theorems 3.1–3.4
GHSpheres/Helmet.lean, GHBridge.lean, Main.lean
                                         the Main Theorem
GHSpheres/Hemisphere*.lean, Adjacent.lean
                                         Theorems 1.2 and 4.3
GHSpheres/Circle*.lean                   Theorem 5.1, Example 7.8
GHSpheres/RegularSimplex*.lean, Simplex*.lean, MovingSimplex.lean, RotatingSimplex.lean,
  SphericalJoin.lean                     Theorem 5.2
GHSpheres/ProjectiveCover.lean, ProjectivePacking.lean
                                         Theorem 5.3, Remark 5.6
GHSpheres/Asymptotics.lean               Corollaries 5.4 and 7.2
GHSpheres/BoundedStretch.lean            Lemma 6.1
GHSpheres/Modulus*.lean, ChordModulus.lean, DubinsSchwarz.lean
                                         Section 7: modulus of discontinuity
GHSpheres/Euclidean.lean, EuclideanHelmet.lean
                                         Corollary 7.11, Proposition 7.12, Lemma 7.13
Audit.lean                               statements and axiom checks
scripts/verify.sh                        verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). For the provenance of the vendored
correspondence module see [`../../lib/Vendor/PaperLib/NOTICE`](../../lib/Vendor/PaperLib/NOTICE).
The Lean code was written by AI coding agents under the direction of Florian Frick. Its
correctness is checked by machine (build, axiom audit, kernel replay); the correspondence of the
Lean statements with the paper is described above.
