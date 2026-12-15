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
homotopy computations. It also covers the comparisons of Remarks 5.5, 5.8 and 5.9 with the
covering bounds of Lim, Mémoli and Smith (with the covering radii of the icosahedron and the
600-cell), the lower bounds of Table 1, the Kalton–Ostrovskii formula of §3 and the basic
properties of `c_{n,k}` stated in §5. Remark 5.7, one construction in Example 7.8 and the
results cited from the literature are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`GHSpheres`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Main Theorem, both inequalities | `main_theorem`, `cnk_le_two_ghDist` | [`Main.lean`](GHSpheres/Main.lean) |
| Table 1, lower bounds, and the entry `2 d_GH(S¹, S²) = 2π/3` | `table_1_lower`, `table_1_one_two` | [`Table.lean`](GHSpheres/Table.lean) |
| §1, `2 d_GH(Sⁿ, S^k) → π` as `k → ∞` (Proposition 1.8 of Lim–Mémoli–Smith, cited) | `tendsto_two_ghDist`, `two_ghDist_le_pi` | [`Table.lean`](GHSpheres/Table.lean) |
| Theorem 1.2, adjacent-sphere upper bound | `two_ghDist_le` | [`Adjacent.lean`](GHSpheres/Adjacent.lean) |
| Theorem 1.3, sharp modulus-of-discontinuity lower bound | `cnk_le_modDisc` | [`CriticalScales.lean`](GHSpheres/CriticalScales.lean) |
| Theorems 3.1–3.4, Borsuk–Ulam and topological Radon (cited) | `thm31`, `thm32`, `thm33`, `thm34` | [`Background.lean`](GHSpheres/Background.lean) |
| §3, the Kalton–Ostrovskii formula `2 d_GH(X, Y) = inf_{g,h} max{dis g, dis h, codis(g, h)}` (cited) and the codistortion bound | `TopComb.ofReal_two_mul_ghDist_eq_iInf_codistortion`, `TopComb.dist_comp_lt_of_pairECodistortion_lt` | [`GromovHausdorff/Codistortion.lean`](../../lib/TopComb/GromovHausdorff/Codistortion.lean) |
| Lemma 3.5, simplicial maps induced by metric distortion | `lemma35`, `lemma35_odd`, `lemma35_extended`, `lemma35_extended_odd` | [`Rips.lean`](GHSpheres/Rips.lean) |
| Lemma 4.1, finite centrally symmetric nets | `lemma41_all` | [`AllScales.lean`](GHSpheres/AllScales.lean) |
| Remark 4.2, arbitrary metric targets with an isometry | `remark42` | [`ModulusRips.lean`](GHSpheres/ModulusRips.lean) |
| Theorem 4.3, hemisphere lower bounds | `thm43_endpoint`, `thm43_bounded`, `thm43_ghDist`, `thm43_of_antipodal_model` | [`HemisphereLower.lean`](GHSpheres/HemisphereLower.lean) |
| §5, `c_{n,k} ≤ c_{n',k'}` for `n ≥ n'`, `k ≤ k'`; the same `c_{n,k}` with the convention `diam σ < r` | `cnk_mono`, `cnkStrict_eq_cnk` | [`ScaleConventions.lean`](GHSpheres/ScaleConventions.lean) |
| §5, `VR(Sⁿ; π)` is contractible | `contractibleSpace_ripsComplex_pi` | [`RipsPi.lean`](GHSpheres/RipsPi.lean) |
| §5, `c_{n,k} ≤ π` | `TopComb.Rips.cnk_le_pi` | [`Rips/Critical/CriticalScale.lean`](../../lib/TopComb/Rips/Critical/CriticalScale.lean) |
| Theorem 5.1, both circle critical scales | `thm51`, `cnk_circle_odd`, `exists_odd_circle_modDisc_le` | [`CriticalScales.lean`](GHSpheres/CriticalScales.lean) |
| Theorem 5.1, even-degree formula and odd-degree lower bound | `cnk_circle_even`, `circleRadius_le_cnk_odd` | [`CriticalScales.lean`](GHSpheres/CriticalScales.lean) |
| Theorem 5.2, both regular simplex thresholds | `thm52`, `cnk_succ_succ_eq_simplexAngle`, `cnk_eq_zero_iff`, `cnk_zero_target` | [`CriticalScales.lean`](GHSpheres/CriticalScales.lean) |
| Theorem 5.3, projective covering | `pi_sub_two_covRP_le_cnk`, `tendsto_cnk` | [`ProjectiveCover.lean`](GHSpheres/ProjectiveCover.lean) |
| Corollary 5.4, asymptotic distortion | `tendsto_odd_distortion` | [`Asymptotics.lean`](GHSpheres/Asymptotics.lean) |
| Remark 5.5, comparison with Lim–Mémoli–Smith, `cov_{ℝPⁿ}(k) ≤ cov_{Sⁿ}(k+1)`, the case `n = 1` | `remark_5_5`, `remark_5_5_ghDist`, `covRP_le_covS_succ`, `remark_5_5_circle`, `simplexAngle_one_lt_cnk` | [`Remark55.lean`](GHSpheres/Remark55.lean) |
| Remark 5.6, projective packing | `cnk_le_of_packed`, `cnk_lt_pi` | [`CriticalScales.lean`](GHSpheres/CriticalScales.lean) |
| Remark 5.8, the icosahedron | `remark_5_8_face`, `covS_two_twelve_le`, `covRP_two_six_le`, `remark_5_8` | [`Remark58.lean`](GHSpheres/Remark58.lean) |
| Remark 5.9, the 600-cell (with the angle of a cell; see "Differences") | `remark_5_9_vertices`, `remark_5_9_closest`, `remark_5_9_cell`, `covS_three_le`, `covRP_three_le`, `remark_5_9` | [`Remark59.lean`](GHSpheres/Remark59.lean) |
| Lemma 6.1, bounded-stretch correspondence | `lemma61` | [`BoundedStretch.lean`](GHSpheres/BoundedStretch.lean) |
| Theorem 7.1, Dubins–Schwarz bound and sharpness | `simplexAngle_le_modDisc`, `dubinsSchwarz_attained_all` | [`DubinsSchwarz.lean`](GHSpheres/DubinsSchwarz.lean) |
| Corollary 7.2, asymptotic modulus | `tendsto_odd_modDisc` | [`Asymptotics.lean`](GHSpheres/Asymptotics.lean) |
| Remark 7.3, modulus versus distortion | `modDisc_le_mapEDistortion` | [`ChordModulus.lean`](GHSpheres/ChordModulus.lean) |
| Lemma 7.4 and Remark 7.5, induced maps | `lemma74`, `remark75` | [`ModulusRips.lean`](GHSpheres/ModulusRips.lean) |
| Theorem 7.6, sharpness for every pair of dimensions | `exists_odd_modDisc_le`, `odd_modDisc_iInf_eq_cnk` | [`ModulusSharp.lean`](GHSpheres/ModulusSharp.lean) |
| Lemma 7.7, equivariant selection | `lemma77`, `lemma77_counterexample` | [`ModulusRips.lean`](GHSpheres/ModulusRips.lean) |
| Example 7.8, exact modulus attainment for circle-valued maps | `example78` | [`CircleModulus.lean`](GHSpheres/CircleModulus.lean) |
| Theorem 7.9, coindex and connectivity lower bounds | `cnk_le_modDisc_of_coindex`, `cnk_le_modDisc_of_connected` | [`CriticalScales.lean`](GHSpheres/CriticalScales.lean) |
| Lemma 7.10, comparison under composition | `modDiscAt_comp_le`, `modDisc_comp_le` | [`CriticalScales.lean`](GHSpheres/CriticalScales.lean) |
| Corollary 7.11 and Proposition 7.12, Euclidean spheres | `two_sin_le_modDisc`, `two_sub_two_cos_le` | [`Euclidean.lean`](GHSpheres/Euclidean.lean) |
| Lemma 7.13, Euclidean spheres | `lemma713` | [`EuclideanHelmet.lean`](GHSpheres/EuclideanHelmet.lean) |

**Not formalized:**

* Remark 5.7. It rests on the homotopy equivalence `VR(S²; r) ≃ S² ∗ SO(3)/A₄` for
  `r₂ < r < arccos(−1/√5)`, which the paper cites from Lim, Mémoli and Okutan and from Katz; its
  last sentence is an open question.
* The construction in Example 7.8 through the Barvinok–Novik orbitope and Vietoris–Rips metric
  thickenings. Its conclusion is `example78`, proved by a direct construction.
* Results cited from the literature that the formalized results do not use: Hausmann's theorem
  `VR(Sⁿ; r) ≃ Sⁿ` for small `r` (its consequences `c_{n,n} = 0` and `c_{n,k} > 0` for `k > n` are
  `cnk_eq_zero_iff`), the homotopy types of `VR(S¹; r)` and `VR(Sⁿ; r)` (Adamaszek–Adams,
  Adams–Adamaszek–Frick, Lim–Mémoli–Okutan, Katz), the upper bounds of Table 1 by Lim, Mémoli
  and Smith (the entries `(1, 3)`, `(2, 3)` and the bounds `< π`), the known exact
  Gromov–Hausdorff distances, the stability of Vietoris–Rips persistent homology, the
  filling-radius bounds of Lim, Mémoli and Okutan, Rips's theorem on hyperbolic groups, and the
  invariance of `c_{n,k}` under passing to Vietoris–Rips metric thickenings (Adams–Mémoli–Moy–Wang,
  Moy).
* The informal comparisons: that the two arguments of Lim, Mémoli and Smith are unified by
  `c_{n,k}` (Remark 5.5), and that Remark 5.8 holds for more `k` than Proposition 1.11 of Lim,
  Mémoli and Smith.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Definition 1.1, critical coindex scale | `TopComb.Rips.cnk`, `TopComb.Rips.criticalScale`, `cnk_eq_sInf` | [`Rips/Critical/CriticalScale.lean`](../../lib/TopComb/Rips/Critical/CriticalScale.lean), [`AllScales.lean`](GHSpheres/AllScales.lean) |
| Vietoris–Rips complexes | `TopComb.Rips.Model`, `TopComb.Rips.vr` | [`Rips/Basic.lean`](../../lib/TopComb/Rips/Basic.lean) |
| Vietoris–Rips complex `VR(X; r)` of a metric space, any `r ≥ 0` | `ripsComplex` | [`Rips.lean`](GHSpheres/Rips.lean) |
| the sphere `Sⁿ` with the geodesic metric | `TopComb.Rips.GeoSphere` | [`Rips/Critical/GeoSphere.lean`](../../lib/TopComb/Rips/Critical/GeoSphere.lean) |
| modulus of discontinuity | `TopComb.Rips.modDisc`, `TopComb.Rips.modDiscAt` | [`Rips/Critical/Modulus.lean`](../../lib/TopComb/Rips/Critical/Modulus.lean) |
| distortion | `Metric.mapEDistortion` | [`PaperLib/Topology/MetricSpace/Correspondence.lean`](../../lib/Vendor/PaperLib/Topology/MetricSpace/Correspondence.lean) |
| codistortion | `Metric.pairECodistortion` | [`PaperLib/Topology/MetricSpace/Correspondence.lean`](../../lib/Vendor/PaperLib/Topology/MetricSpace/Correspondence.lean) |
| covering radii `cov_{Sⁿ}(k)`, `cov_{ℝPⁿ}(k)` | `covS`, `covRP` | [`Remark55.lean`](GHSpheres/Remark55.lean), [`ProjectiveCover.lean`](GHSpheres/ProjectiveCover.lean) |
| critical scale with the convention `diam σ < r` | `cnkStrict`, `strictGraph` | [`ScaleConventions.lean`](GHSpheres/ScaleConventions.lean) |
| the icosahedron, a face and its centre | `TopComb.OddMaps.icosahedronLines`, `icosaVertices`, `faceCentre` | [`Remark58.lean`](GHSpheres/Remark58.lean) |
| the 600-cell, a cell and its centre | `TopComb.OddMaps.Hexacosichoron.vertices`, `e0`, `a1`, `a2`, `a3`, `cellSum` | [`OddMaps/Hexacosichoron.lean`](../../lib/TopComb/OddMaps/Hexacosichoron.lean) |
| Gromov–Hausdorff distance | `Metric.correspondenceEGHDist` | [`PaperLib/Topology/MetricSpace/Correspondence.lean`](../../lib/Vendor/PaperLib/Topology/MetricSpace/Correspondence.lean) |

**Vietoris–Rips complexes.** The package uses closed Rips complexes with their weak simplicial
realization (`TopComb.Rips`). At and above the diameter π the antipodal action need not be free.
The fixed midpoint of an antipodal edge gives every coindex at those scales.

**Critical scale.** `cnk n k = criticalScale (Rips.whole n) k` is the infimum of the radii `r < π`
at which the Rips realization of `S^n` has coindex at least `k` (an odd map from `S^k`), capped at
`π`.

**Modulus of discontinuity.** Distortion and modulus of discontinuity (`modDisc`, `modDiscAt`)
take values in the extended nonnegative reals.

**Covering radii.** `covS n k` is the infimum of the radii `ε > 0` for which at most `k` open
balls of radius `ε` cover `Sⁿ`; `covRP n k` is the same for `ℝPⁿ` with the quotient metric. Open
or closed balls give the same infimum.

**Strict convention.** `cnkStrict n k` is defined like `cnk n k` from the Vietoris–Rips complexes
with an edge when the angle is `< r`, over the radii `0 < r ≤ π`, together with `π`; at `r = 0`
that complex is empty. This convention is confirmed by the author.

**Faces and cells.** That three vertices of the icosahedron "form a face" is formalized as: the
centre of the three is at the same angle from each of them and no vertex is closer to it
(`remark_5_8_face`). The same formulation is used for the cell of the 600-cell
(`remark_5_9_cell`), with the four vertices pairwise at the minimal angle `π/5`. The vertices of
the 600-cell are stored exactly, as four times their coordinates in `ℤ[√5]`, and the finite
checks about them are decided by Lean's kernel. This encoding is confirmed by the author.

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

**Remark 5.5.** The paper compares `π − 2 cov_{ℝPⁿ}(k)` with `π − 2 cov_{Sⁿ}(k+1)` and notes
that it is easier to cover the quotient. `covRP_le_covS_succ` proves
`cov_{ℝPⁿ}(k) ≤ cov_{Sⁿ}(k+1)` for `k ≥ 1`: if `k + 1` points cover `Sⁿ` at radius `ε ≤ π/2`,
the classes of any `k` of them cover `ℝPⁿ`, since a point covered only by the remaining point has
its antipode covered by one of the others. This reading is confirmed by the author.

**Remark 5.9.** The paper gives the angle between the centre of the cell spanned by
`(1, 0, 0, 0)`, `(φ/2, ½, φ⁻¹/2, 0)`, `(φ/2, ½, −φ⁻¹/2, 0)`, `(φ/2, φ⁻¹/2, 0, ½)` and its vertices
as `arccos((1 + √5)/(2√3)) ≈ 0.365`, which is the angle between the centre of a triangular face of
the 600-cell and its vertices. The centre of the cell is at angle
`arccos((3 + √5)/(4√2)) ≈ 0.388` from its four vertices, and no vertex of the 600-cell is closer
to it (`remark_5_9_cell`, `remark_5_9_cell_centre`); this angle is the covering radius of the
120 vertices (lib `TopComb.OddMaps.Hexacosichoron.exists_inner_ge`). The formalization therefore
proves `cov_{S³}(120) ≤ arccos((3 + √5)/(4√2))`, `cov_{ℝP³}(60) ≤ arccos((3 + √5)/(4√2))` and
`2·d_GH(S³, S⁶⁰) ≥ c_{3,60} ≥ π − 2 arccos((3 + √5)/(4√2)) ≈ 2.365` (`covS_three_le`,
`covRP_three_le`, `remark_5_9`) in place of the printed bounds with `arccos((1 + √5)/(2√3))`
(≈ 2.412 for the last), which the vertices of the 600-cell do not give. This correction is confirmed
by the author.

**Lemma 7.7.** The printed hypothesis reads `d(y, −y) < r`; the formalization uses the intended
`r < d(y, −y)` (`lemma77`), which excludes an antipodal pair from a Rips simplex.
`lemma77_counterexample` shows that the direction matters: on the sphere with `r = π + 1`, the
edge between `y` and `−y` has a midpoint fixed by the involution, so the constant map from a point
to it is equivariant, while no odd function from a point to the sphere exists. This reading is
confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| No vertex of the 600-cell lies within the angle printed in Remark 5.9 of the centre of a cell | `remark_5_9_cell_centre` | [`Remark59.lean`](GHSpheres/Remark59.lean) |
| Odd-degree upper bound of Theorem 5.1 from Vietoris–Rips complexes of finite circle samples | `cnk_circle_odd_le_circleSample` | [`CriticalScales.lean`](GHSpheres/CriticalScales.lean) |

`cnk_circle_odd_le_circleSample` derives the odd-degree upper bound of Theorem 5.1 along the lines
of the paper's argument through Vietoris–Rips complexes of the circle, with finite samples in
place of the whole circle. For `N = 2(2l+1)K` evenly spaced points of the circle, the
Vietoris–Rips complex at scale `2π(2lK+1)/N` is a `(2l+1)`-sphere up to homotopy (Theorem 8.2 of
arXiv:1410.4336, due to Adamaszek; in the library, `TopComb.Rips.connectedBelow_vr_circleSample`),
so it has coindex `2l+1`. The sample lies in the circle, and letting `K` grow gives the bound.
`thm51` proves the equality by the direct argument of the package.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/Rips/` (`Angular.lean`, `Coindex.lean`, `CoverIndex.lean`, `CircleSample.lean`): the
  weak Rips realization, the projective metric, the coindex of Rips complexes, the points
  `circlePoint` of the circle and the connectivity of Rips complexes of evenly spaced circle
  samples (from `TopComb/Nerve/`, the nerve complexes of arXiv:1410.4336);
* `TopComb/Rips/Critical/`: the critical scale `TopComb.Rips.cnk` (Definition 1.1), the geodesic
  sphere, the modulus of discontinuity, and the proofs of Theorems 1.3, 5.1, 5.2 and 7.9,
  Remark 5.6 and Lemmas 4.1 and 7.10, shared with other packages;
  [`CriticalScales.lean`](GHSpheres/CriticalScales.lean) restates them under the names of this
  package (`thm51` is `TopComb.Rips.cnk_circle`, `thm52` is `TopComb.Rips.cnk_simplex`);
* `TopComb/Rips/Critical/OddSelector.lean` and `ModulusSharp.lean`: the equivariant vertex
  selection behind Lemma 7.7 (`TopComb.Rips.exists_odd_modDisc_le_of_flagMap`) and the proofs of
  Theorems 7.1 and 7.6, shared with [`papers/2511.07636`](../2511.07636/README.md);
  [`RipsSelector.lean`](GHSpheres/RipsSelector.lean),
  [`ModulusSharp.lean`](GHSpheres/ModulusSharp.lean) and
  [`DubinsSchwarz.lean`](GHSpheres/DubinsSchwarz.lean) give them the names of this package;
* `TopComb/Index/` (`FlagComplex.lean`, `Sphere.lean`, `Connectivity.lean`): index, coindex and
  the equivariant sphere obstruction;
* `TopComb/OddMaps/` (`Icosahedron.lean`, `IcosahedronCover.lean`, `Hexacosichoron.lean`): the
  icosahedral lines, the covering radius of the icosahedron, and the vertices, packing and
  covering radius of the 600-cell;
* `TopComb/GromovHausdorff/Codistortion.lean`: the Kalton–Ostrovskii formula for Mathlib's
  Gromov–Hausdorff distance;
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
GHSpheres/CriticalScales.lean            Definition 1.1, Theorems 1.3, 5.1, 5.2, 7.9, Remark 5.6,
                                         Lemma 7.10 (restated from lib/TopComb/Rips/Critical/)
GHSpheres/Equator.lean                   equatorial coordinates
GHSpheres/Rips.lean, RipsSelector.lean   Rips complexes, induced maps, Lemma 3.5
GHSpheres/AllScales.lean                 Lemma 4.1
GHSpheres/Background.lean                Theorems 3.1–3.4
GHSpheres/GHBridge.lean, Main.lean
                                         the Main Theorem
GHSpheres/Hemisphere*.lean, Adjacent.lean
                                         Theorems 1.2 and 4.3
GHSpheres/CircleModulus.lean             Example 7.8
GHSpheres/ScaleConventions.lean          §5: monotonicity, the strict convention
GHSpheres/RipsPi.lean                    §5: VR(Sⁿ; π) is contractible
GHSpheres/ProjectiveCover.lean           Theorem 5.3
GHSpheres/Remark55.lean, Remark58.lean, Remark59.lean
                                         Remarks 5.5, 5.8, 5.9
GHSpheres/Table.lean                     Table 1, the limit of 2 d_GH(Sⁿ, S^k)
GHSpheres/Asymptotics.lean               Corollaries 5.4 and 7.2
GHSpheres/BoundedStretch.lean            Lemma 6.1
GHSpheres/ModulusRips.lean, ModulusSharp.lean, ChordModulus.lean, DubinsSchwarz.lean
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
