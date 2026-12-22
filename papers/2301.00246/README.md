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
properties of `c_{n,k}` stated in §5.

For Remark 5.7 the formalization gives both the lower bound `arccos(−1/√5) ≤ c_{2,7}` and
the homotopy classification cited from Lim, Mémoli and Okutan and from Katz. For
`arccos(−1/3) < r < arccos(−1/√5)` the Rips realization of the two-sphere is homotopy
equivalent to `S² ∗ (SO(3)/A₄)` for either diameter convention. The coindex bound has a
separate proof by an odd map on the barycentric zero set. For the question ending the
remark, one construction in Example 7.8 and other cited results, see "Not formalized".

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
| Remark 5.7, lower bound | `remark_5_7`, `remark_5_7_ghDist` | [`Remark57.lean`](GHSpheres/Remark57.lean) |
| Remark 5.7, homotopy classification (cited) | `Katz.classification`, `Katz.classification_strict` | [`KatzClassification.lean`](GHSpheres/KatzClassification.lean) |
| Remark 5.7, comparison of diameter conventions | `Katz.strict_equivalence` | [`KatzStrict.lean`](GHSpheres/KatzStrict.lean) |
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

* The last sentence of Remark 5.7, an open question about `c_{2,5}` and `c_{2,6}`. The
  formalization proves the lower bound for `c_{2,7}`.
* An equivariant form of the homotopy classification in Remark 5.7. `Katz.classification` is an
  ordinary homotopy equivalence, as stated by Lim, Mémoli and Okutan and by Katz; the lower bound
  for `c_{2,7}` is proved by a separate equivariant argument.
* The construction in Example 7.8 through the Barvinok–Novik orbitope and Vietoris–Rips metric
  thickenings. Its conclusion is `example78`, proved by a direct construction.
* Results cited from the literature that the formalized results do not use: Hausmann's theorem
  `VR(Sⁿ; r) ≃ Sⁿ` for small `r` (its consequences `c_{n,n} = 0` and `c_{n,k} > 0` for `k > n` are
  `cnk_eq_zero_iff`), other homotopy types of `VR(S¹; r)` and `VR(Sⁿ; r)` (Adamaszek–Adams,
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
| Barycentric zero set | `Katz.bary`, `Katz.fiber` | [`KatzZero.lean`](GHSpheres/KatzZero.lean) |
| Packing threshold and classes | `Katz.cutoff`, `Katz.Close`, `Katz.Base` | [`KatzBase.lean`](GHSpheres/KatzBase.lean) |
| Ordered spherical tetrahedra | `Katz.Shape`, `Katz.Ordered` | [`KatzShape.lean`](GHSpheres/KatzShape.lean) |
| Unordered spherical tetrahedra | `Katz.Unordered`, `Katz.points` | [`KatzUnordered.lean`](GHSpheres/KatzUnordered.lean) |
| Compatibility of tetrahedra | `Katz.Compatible` | [`KatzCharts.lean`](GHSpheres/KatzCharts.lean) |
| Face posets in the join decomposition | `Katz.lowerPart`, `Katz.upperPart` | [`KatzDecomposition.lean`](GHSpheres/KatzDecomposition.lean) |
| Tetrahedral rotations | `Katz.Gram.rotations` | [`KatzSymmetry.lean`](GHSpheres/KatzSymmetry.lean) |
| Rotation quotient | `Katz.Gram.rotationOrbit` | [`KatzOrbit.lean`](GHSpheres/KatzOrbit.lean) |
| Join in Remark 5.7 | `Katz.ModelSpace` | [`KatzClassification.lean`](GHSpheres/KatzClassification.lean) |
| the icosahedron, a face and its centre | `TopComb.OddMaps.icosahedronLines`, `icosaVertices`, `faceCentre` | [`Remark58.lean`](GHSpheres/Remark58.lean) |
| the 600-cell, a cell and its centre | `TopComb.OddMaps.Hexacosichoron.vertices`, `e0`, `a1`, `a2`, `a3`, `cellSum` | [`OddMaps/Hexacosichoron.lean`](../../lib/TopComb/OddMaps/Hexacosichoron.lean) |
| Gromov–Hausdorff distance | `Metric.correspondenceEGHDist` | [`PaperLib/Topology/MetricSpace/Correspondence.lean`](../../lib/Vendor/PaperLib/Topology/MetricSpace/Correspondence.lean) |

**Vietoris–Rips complexes.** The package uses closed Rips complexes with their weak simplicial
realization (`TopComb.Rips`). At and above the diameter π the antipodal action need not be free.
The fixed midpoint of an antipodal edge gives every coindex at those scales.

**The rotation quotient.** The four reference vertices are the sign triples with product
one, normalized to the unit sphere. Their permutations give orthogonal transformations.
Even permutations give rotations, and the map from the alternating group is injective.
`Katz.Gram.rotationOrbit` is the quotient of `SO(3)` by the image of this homomorphism.
`TopComb.QuotientJoin X Y` is the quotient of `X × Y × [0,1]` forgetting the first
coordinate at zero and the second coordinate at one.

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
| Five lines in three dimensions | `Katz.five_lines` | [`KatzPacking.lean`](GHSpheres/KatzPacking.lean) |
| Four classes in a simplex about zero | `Katz.close_unique`, `Katz.close_trans` | [`KatzCluster.lean`](GHSpheres/KatzCluster.lean) |
| Balanced configurations are regular tetrahedra below the cutoff | `Katz.balanced_regular` | [`KatzBalanced.lean`](GHSpheres/KatzBalanced.lean) |
| Homotopy equivalence from common neighborhoods | `Katz.open_flag` | [`KatzOpenFlag.lean`](GHSpheres/KatzOpenFlag.lean) |
| Join decomposition at the hemispherical faces | `Katz.decomposition_vr`, `Katz.decomposition_strict` | [`KatzDecomposition.lean`](GHSpheres/KatzDecomposition.lean) |
| The upper factor as a compatibility complex | `Katz.upper_equiv` | [`KatzUpper.lean`](GHSpheres/KatzUpper.lean) |
| The common neighborhood of compatible tetrahedra is contractible | `Katz.contractible_common` | [`KatzCommon.lean`](GHSpheres/KatzCommon.lean) |
| Deformation of weighted tetrahedra | `Katz.Gram.weightedOrbitEquiv` | [`KatzQuotient.lean`](GHSpheres/KatzQuotient.lean) |
| The rotation orbit of unordered tetrahedra | `Katz.unorderedEquiv` | [`KatzUnorderedEquiv.lean`](GHSpheres/KatzUnorderedEquiv.lean) |
| No vertex of the 600-cell lies within the angle printed in Remark 5.9 of the centre of a cell | `remark_5_9_cell_centre` | [`Remark59.lean`](GHSpheres/Remark59.lean) |
| Odd-degree upper bound of Theorem 5.1 from Vietoris–Rips complexes of finite circle samples | `cnk_circle_odd_le_circleSample` | [`CriticalScales.lean`](GHSpheres/CriticalScales.lean) |

`cnk_circle_odd_le_circleSample` derives the odd-degree upper bound of Theorem 5.1 along the lines
of the paper's argument through Vietoris–Rips complexes of the circle, with finite samples in
place of the whole circle. For `N = 2(2l+1)K` evenly spaced points of the circle, the
Vietoris–Rips complex at scale `2π(2lK+1)/N` is a `(2l+1)`-sphere up to homotopy (Theorem 8.2 of
arXiv:1410.4336, due to Adamaszek; in the library, `TopComb.Rips.connectedBelow_vr_circleSample`),
so it has coindex `2l+1`. The sample lies in the circle, and letting `K` grow gives the bound.
`thm51` proves the equality by the direct argument of the package.

**Four classes and the odd map.** Set `a = 1/√5`. In a simplex of diameter below
`arccos(−a)` whose convex hull contains the origin, four vertices already span the origin.
For such a tetrahedron, the six inner products lie strictly between `−a` and `a`.
Among any five unit vectors in three dimensions there is a pair whose absolute inner
product is at least `a`. To prove this, order five lines by the plane of their linear
relations. If the bound were violated, each of five distinguished inner products
after suitable sign changes would be strictly less than another one.

Each point in the simplex therefore has inner product at least `a` with some vertex
of the tetrahedron. A vertex exchange argument gives uniqueness and shows that the
relation of having inner product at least `a` partitions the simplex into four classes.
Every tetrahedron spanning zero contains one point from each class.

On the zero set of the barycentric projection, sum the weighted vertices in each class.
These four vectors are affinely independent. Form the three differences of opposite
edge midpoints, doubled. For each difference `(x,y,z)` take the linear polynomial
`x + iy + zt`. The constant and linear coefficients of the product give four real
coordinates. They are invariant under relabeling and odd under the antipodal action.
They cannot all vanish, since at most one difference is vertical. Local choices of
class representatives give the same coordinates on overlaps.

An odd map from `S⁷` would pull this construction back to the closed zero set of its
three barycentric coordinates. Extend the other four coordinates by Tietze and apply
Borsuk–Ulam on `S⁷`. An antipodal coincidence forces all seven coordinates to vanish.
This proves `remark_5_7` independently of the homotopy classification.

**The two factors in the classification.** Write `q = −cos r`, where
`1/3 < q < 1/√5`. For the closed diameter convention a vertex is balanced if the tangent
directions to its neighbors at distance `r` span zero by convex combinations. If every
vertex of a finite simplex were balanced, separation of contact directions and the
five-line bound would force a regular tetrahedron at `q = 1/3`. Moving an unbalanced
vertex slightly makes all its contacts strict. This gives cones over finite sets in
the strict common neighborhood of every closed simplex. Contractible carriers on the
subdivision then give a homotopy inverse to the inclusion of the strict complex.

Split the strict face poset into the hemispherical faces and the faces spanning zero.
Open hemispheres give a good cover of the sphere. Their nerve, compared with the
hemispherical Rips subcomplex, identifies the first factor with `S²` up to homotopy.
The same comparison works below every face spanning zero. This makes the order complex
of the whole poset homotopy equivalent to the join of the two order complexes.

For the second factor, two unordered tetrahedra spanning zero are compatible when their
union has diameter less than `r`. The operations of taking all tetrahedra inside a face
and taking the union of a compatible family identify the second factor up to homotopy
with the flag complex of this relation. The common neighborhood of each finite compatible
family is contractible in the space of tetrahedra. A contraction replaces one vertex
at a time, using the four classes to label the vertices continuously.

The relation is open. The theorem `Katz.open_flag` compares the weak realization with the
vertex space using contractible carriers in one direction and partitions of unity in
the other. Finally, weight the vertices so that they sum to zero. They are the images of
the reference vertices under an invertible matrix. Interpolating the Gram matrix to
the identity preserves the angular inequalities. Polar decomposition lifts this path
to matrices, compatibly with permutations. The positive scale is contractible, and
the orthogonal frames up to permutation form the space `SO(3)/A₄`. The two compact
models give the ordinary topological join in `Katz.classification`.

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
* `TopComb/Nerve/` for the nerve theorem, gluing and order complexes, and
  `TopComb/Spaces/GeometricJoin.lean` for the quotient topology on joins,
* Mathlib for polar deformation by the continuous functional calculus and for the
  permutation, alternating and orthogonal groups,
* TauCeti for the weak realization, subdivision homeomorphism, homotopy extension
  and the Whitehead theorem,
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
GHSpheres/Remark57.lean                  Remark 5.7 and the distance bound
GHSpheres/KatzClassification.lean        homotopy type for both diameter conventions
GHSpheres/Table.lean                     Table 1, the limit of 2 d_GH(Sⁿ, S^k)
GHSpheres/Asymptotics.lean               Corollaries 5.4 and 7.2
GHSpheres/BoundedStretch.lean            Lemma 6.1
GHSpheres/ModulusRips.lean, ModulusSharp.lean, ChordModulus.lean, DubinsSchwarz.lean
                                         Section 7: modulus of discontinuity
GHSpheres/Euclidean.lean, EuclideanHelmet.lean
                                         Corollary 7.11, Proposition 7.12, Lemma 7.13
GHSpheres/KatzApproximation.lean         approximating the map from the subdivision
GHSpheres/KatzBalanced.lean              balanced configurations on the two-sphere
GHSpheres/KatzBase.lean                  four classes in a spherical configuration
GHSpheres/KatzBox.lean                   compatible families of labelled tetrahedra
GHSpheres/KatzCap.lean                   the good covers used
GHSpheres/KatzCarrier.lean               contractible carriers for the face posets
GHSpheres/KatzCentroid.lean              aggregating a zero measure by the four colours
GHSpheres/KatzCharts.lean                the topology of the space of tetrahedra
GHSpheres/KatzCluster.lean               the cluster relation for a simplex containing zero
GHSpheres/KatzCommon.lean                common neighborhoods of compatible tetrahedra
GHSpheres/KatzComparison.lean            comparing flag complexes using common neighborhoods
GHSpheres/KatzCompat.lean                the graph of compatible tetrahedra
GHSpheres/KatzDecomposition.lean         decomposition at the open hemispheres
GHSpheres/KatzDeficit.lean               a bound on neighboring edges of a tetrahedron
GHSpheres/KatzEdge.lean                  inner products in a tetrahedron about zero
GHSpheres/KatzExchange.lean              exchanging a vertex in a tetrahedron about the origin
GHSpheres/KatzFaceJoin.lean              join decomposition of the face poset
GHSpheres/KatzFiber.lean                 supports of points of the barycentric zero set
GHSpheres/KatzFrame.lean                 an odd invariant of unordered tetrahedra
GHSpheres/KatzGale.lean                  the order of five lines in general position
GHSpheres/KatzGlue.lean                  patching the four-coordinate obstruction
GHSpheres/KatzGram.lean                  gram matrices of tetrahedra about the origin
GHSpheres/KatzHemisphere.lean            the hemispherical subcomplex
GHSpheres/KatzInclusion.lean             comparing nested complexes
GHSpheres/KatzJoin.lean                  the join of compact models of the two factors
GHSpheres/KatzJoinContinuity.lean        continuity on the weak join
GHSpheres/KatzJoinModel.lean             from the upper factor to a topological join
GHSpheres/KatzJoinParameters.lean        parameters for the join
GHSpheres/KatzLabel.lean                 continuous canonical labeling near a marked tetrahedron
GHSpheres/KatzModel.lean                 the matrix model of tetrahedra on the sphere
GHSpheres/KatzMove.lean                  perturbing a vertex of a closed Rips simplex
GHSpheres/KatzNeighborhood.lean          common neighborhoods of faces
GHSpheres/KatzNerve.lean                 restricting a good cover
GHSpheres/KatzOpenFlag.lean              recovering the vertex space from an open flag complex
GHSpheres/KatzOrbit.lean                 the rotation quotient of the regular tetrahedron
GHSpheres/KatzPacking.lean               the five-line bound
GHSpheres/KatzParametric.lean            a parametric carrier comparison
GHSpheres/KatzPolar.lean                 polar deformation of weighted tetrahedra
GHSpheres/KatzPoset.lean                 a join splitting for the poset
GHSpheres/KatzQuotient.lean              the homotopy type of unordered weighted tetrahedra
GHSpheres/KatzRadius.lean                continuous approximation by probability vectors
GHSpheres/KatzReplacement.lean           admissible vertices opposite a family of triangles
GHSpheres/KatzShape.lean                 ordered tetrahedra on the two-sphere
GHSpheres/KatzStress.lean                a separation lemma at a balanced vertex
GHSpheres/KatzStrict.lean                the two Rips conventions in the interval of Remark 5.7
GHSpheres/KatzSubdivision.lean           carriers on a barycentric subdivision
GHSpheres/KatzSymmetry.lean              the orthogonal action permuting a regular tetrahedron
GHSpheres/KatzTetra.lean                 tetrahedra in the zero fibre of the barycentric map
GHSpheres/KatzUnordered.lean             forgetting the order of spherical tetrahedra
GHSpheres/KatzUnorderedEquiv.lean        unordered tetrahedra and the rotation orbit
GHSpheres/KatzUpper.lean                 a flag complex model for the upper part
GHSpheres/KatzVertices.lean              reference coordinates for ordered tetrahedra
GHSpheres/KatzZero.lean                  the barycentric zero set
Audit.lean                               statements and axiom checks
scripts/verify.sh                        verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). For the provenance of the vendored
correspondence module see [`../../lib/Vendor/PaperLib/NOTICE`](../../lib/Vendor/PaperLib/NOTICE).
The Lean code was written by AI coding agents under the direction of Florian Frick. Its
correctness is checked by machine (build, axiom audit, kernel replay); the correspondence of the
Lean statements with the paper is described above.
