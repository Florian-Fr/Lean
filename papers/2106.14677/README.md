# The topology of projective codes and the distribution of zeros of odd maps

> H. Adams, J. Bush, F. Frick, *The topology of projective codes and the distribution of zeros of
> odd maps*, [arXiv:2106.14677](https://arxiv.org/abs/2106.14677).

The package formalizes Theorems 1–6 (Theorems 2–4 for metric thickenings, with their coindex and
cohomological-index clauses), Lemmas 2.1 and 2.2 with the latter's optimality, Remark 3.1,
Corollaries 3.2, 4.1 and 4.4, Remark 4.2 for explicit codes, odd spheres and the circle, with
its comparison of the two bounds, Example 4.5, Section 5, Theorems 9–15, and Remarks 6.1 and
6.2, together with the homotopy types `S^d_δ ≃ S^d` for `δ ≤ π/2` (Section 3), `S¹_δ ≃ S¹` for
`δ < 2π/3` (the `k = 0` member of the circle family of Section 2.1) and `S¹_{2π/3} ≃ S³`
(Section 8). Theorem 4 uses an isometric action, and Lemma 5.3 is formalized in a corrected form,
described under "Differences from the paper".
Remark 6.1 is stated in the paper without proof; its Lean proof is an argument supplied by the
formalization, also described there. The remaining results are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`ProjectiveCodes`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1 | `theorem_1` | [`Main.lean`](ProjectiveCodes/Main.lean) |
| Theorem 1, metric-thickening proof | `theorem_1_thickening` | [`ThickeningPositive.lean`](ProjectiveCodes/ThickeningPositive.lean) |
| Theorem 2 | `theorem_2` | [`Thickening.lean`](ProjectiveCodes/Thickening.lean) |
| Theorem 2, cohomological index | `theorem_2_coindex`, `theorem_2_cohomIndex`, `theorem_2_index_bounds` | [`ThickeningIndex.lean`](ProjectiveCodes/ThickeningIndex.lean) |
| Theorem 3 | `theorem_3` | [`ThickeningCover.lean`](ProjectiveCodes/ThickeningCover.lean) |
| Theorem 3, cohomological index | `theorem_3_cohomIndex` | [`ThickeningIndex.lean`](ProjectiveCodes/ThickeningIndex.lean) |
| Theorem 4 | `theorem_4` | [`ThickeningPositive.lean`](ProjectiveCodes/ThickeningPositive.lean) |
| Theorem 4, cohomological index | `theorem_4_cohomIndex`, `theorem_4_cohomIndex_zero` | [`ThickeningIndex.lean`](ProjectiveCodes/ThickeningIndex.lean) |
| Theorem 5 (Borsuk, cited) | `theorem_5`, `theorem_5_sphere` | [`Classical.lean`](ProjectiveCodes/Classical.lean) |
| Theorem 6 (Bukh–Cox, cited) | `theorem_6`, `TopComb.OddMaps.BukhCox.exists_projective_bound` | [`BukhCox.lean`](ProjectiveCodes/BukhCox.lean), [`OddMaps/BukhCox/Bound.lean`](../../lib/TopComb/OddMaps/BukhCox/Bound.lean) |
| Lemma 2.1 (Adams–Bush–Frick, cited) | `lemma_2_1`, `TopComb.Circle.zero_notMem_convexHull_symTrigMoment` | [`Moments.lean`](ProjectiveCodes/Moments.lean), [`Circle/TrigMoment.lean`](../../lib/TopComb/Circle/TrigMoment.lean) |
| Section 2.3, properties of `X_δ` | `TopComb.MetricThickening.isometry_dirac`, `TopComb.MetricThickening.continuous_linearExt`, `TopComb.MetricThickening.map_ne_self` | [`Metric.lean`](../../lib/TopComb/MetricThickening/Metric.lean), [`Continuity.lean`](../../lib/TopComb/MetricThickening/Continuity.lean) |
| Lemma 2.2 | `lemma_2_2`, `TopComb.MetricThickening.oddSphereMap_circle` | [`ThickeningCircle.lean`](ProjectiveCodes/ThickeningCircle.lean), [`SphereCircle.lean`](../../lib/TopComb/MetricThickening/SphereCircle.lean) |
| Section 2.1, optimality of Lemma 2.2 | `lemma_2_2_optimal` | [`ThickeningCircle.lean`](ProjectiveCodes/ThickeningCircle.lean) |
| Section 2.1, `S¹_δ ≃ S¹` for `δ < 2π/3` (`k = 0`) | `circleThickening_homotopyEquiv_of_lt_two_pi_div_three` | [`Homotopy.lean`](ProjectiveCodes/Homotopy.lean) |
| Remark 3.1, scales with `ind(S^d_δ) ≥ n` | `remark_3_1` | [`Thresholds.lean`](ProjectiveCodes/Thresholds.lean) |
| Remark 3.1, least scale `0` for `n = d` | `remark_3_1_isLeast`, `le_cohomIndex_sphereThickening`, `coindexGE_sphereThickening` | [`Thresholds.lean`](ProjectiveCodes/Thresholds.lean) |
| Remark 3.1, Borsuk–Ulam at `δ = 0` | `remark_3_1_zero`, `remark_3_1_borsuk_ulam` | [`Thresholds.lean`](ProjectiveCodes/Thresholds.lean) |
| Corollary 3.2, first sentence | `corollary_3_2` | [`HighCoindex.lean`](ProjectiveCodes/HighCoindex.lean) |
| Corollary 3.2, second sentence | `corollary_3_2_second` | [`BukhCox.lean`](ProjectiveCodes/BukhCox.lean) |
| Section 3, `S^d_δ ≃ S^d` for `δ ≤ π/2` | `sphereThickening_homotopyEquiv_of_le_half_pi` | [`Homotopy.lean`](ProjectiveCodes/Homotopy.lean) |
| Corollary 4.1 | `corollary_4_1` | [`CaratheodoryResults.lean`](ProjectiveCodes/CaratheodoryResults.lean) |
| Corollary 4.4, projective-code bound | `corollary_4_4`, `corollary_4_4_hulls` | [`Main.lean`](ProjectiveCodes/Main.lean) |
| Corollary 4.4, Carathéodory number | `corollary_4_4_cara`, `corollary_4_4_cara_hulls` | [`CaratheodoryResults.lean`](ProjectiveCodes/CaratheodoryResults.lean) |
| Section 4, `c_d(S^d) = 0` | `caraNum_self` | [`Classical.lean`](ProjectiveCodes/Classical.lean) |
| Example 4.5 | `example_4_5` | [`Icosahedron.lean`](ProjectiveCodes/Icosahedron.lean) |
| Remark 4.2, odd spheres | `remark_4_2_odd_sphere` | [`Remark42.lean`](ProjectiveCodes/Remark42.lean) |
| Remark 4.2, cube | `remark_4_2_cube`, `remark_4_2_cube_cara` | [`Remark42.lean`](ProjectiveCodes/Remark42.lean) |
| Remark 4.2, integer points | `remark_4_2_lattice`, `remark_4_2_lattice_cara`, `remark_4_2_lattice_asymptotic` | [`Remark42.lean`](ProjectiveCodes/Remark42.lean) |
| Remark 4.2, 600-cell | `remark_4_2_hexacosichoron`, `remark_4_2_hexacosichoron_cara` | [`Remark42.lean`](ProjectiveCodes/Remark42.lean) |
| Remark 4.2, cited bound on `S³` | `remark_4_2_hexacosichoron_circles` | [`Remark42.lean`](ProjectiveCodes/Remark42.lean) |
| Remark 4.2, `c_{2k+1}(S¹) = 2πk/(2k+1)` | `remark_4_2_circle` | [`Remark42.lean`](ProjectiveCodes/Remark42.lean) |
| Remark 4.2, the earlier bound gives only `π − c_m(S^{2e−1}) ≥ π/(2k+1)` with `π/(2k+1) ≤ 2eπ/(m+1)` | `remark_4_2_abf_bound`, `remark_4_2_abf_margin` | [`Remark42.lean`](ProjectiveCodes/Remark42.lean) |
| Remark 4.2, "substantially improves": for `d = 2e ≥ 6`, `n ≥ 4e` the bound `1/(dn²)` beats the earlier one | `remark_4_2_improves` | [`Remark42.lean`](ProjectiveCodes/Remark42.lean) |
| Section 5, circle coindex | `circle_coindexGE_odd`, `TopComb.MetricThickening.coindexGE_circle` | [`ThickeningCircle.lean`](ProjectiveCodes/ThickeningCircle.lean), [`SphereCircle.lean`](../../lib/TopComb/MetricThickening/SphereCircle.lean) |
| Theorem 7 (Simonyi–Tardos, cited) | `theorem_7`, `TopComb.le_circularChromaticNumber_of_coindexGE` | [`Circular.lean`](ProjectiveCodes/Circular.lean), [`Index/SimonyiTardos.lean`](../../lib/TopComb/Index/SimonyiTardos.lean) |
| Theorem 8 | `theorem_8` | [`Circular.lean`](ProjectiveCodes/Circular.lean) |
| Lemma 5.3 | `lemma_5_3_of_eq`, `lemma_5_3_cycleGraph_five` | [`Circular.lean`](ProjectiveCodes/Circular.lean) |
| Lemma 5.4 | `lemma_5_4` | [`Circular.lean`](ProjectiveCodes/Circular.lean) |
| Theorem 9, Ham Sandwich (cited) | `theorem_9` | [`Classical.lean`](ProjectiveCodes/Classical.lean) |
| Theorem 10, log bundle | `theorem_10` | [`LogBundle.lean`](ProjectiveCodes/LogBundle.lean) |
| Remark 6.1, log bundle with affine cuts | `remark_6_1` | [`AffineLogBundle.lean`](ProjectiveCodes/AffineLogBundle.lean) |
| Theorem 11, Ham Sandwich, restated | `theorem_11` | [`Classical.lean`](ProjectiveCodes/Classical.lean) |
| Theorem 12, spherical ham sandwich | `theorem_12_sphere` | [`HamSandwich.lean`](ProjectiveCodes/HamSandwich.lean) |
| Remark 6.2, Theorem 10 | `remark_6_2_theorem_10` | [`Thresholds.lean`](ProjectiveCodes/Thresholds.lean) |
| Remark 6.2, Theorem 12 | `remark_6_2_theorem_12` | [`Thresholds.lean`](ProjectiveCodes/Thresholds.lean) |
| Remark 6.2, least scale `0` for `n = d` | `remark_3_1_isLeast` | [`Thresholds.lean`](ProjectiveCodes/Thresholds.lean) |
| Remark 6.2, Theorem 12 gives Theorem 11 | `remark_6_2_theorem_11` | [`Thresholds.lean`](ProjectiveCodes/Thresholds.lean) |
| Remark 6.2, Remark 6.1 at `n = d`, `δ = 0` is Theorem 9 | `remark_6_2_remark_6_1` | [`AffineLogBundle.lean`](ProjectiveCodes/AffineLogBundle.lean) |
| Theorem 13 (Lyusternik–Shnirel'man–Borsuk, cited) | `theorem_13` | [`Classical.lean`](ProjectiveCodes/Classical.lean) |
| Theorem 14 (cited) | `theorem_14` | [`Classical.lean`](ProjectiveCodes/Classical.lean) |
| Theorem 15 | `theorem_15`, `theorem_15_code` | [`Covering.lean`](ProjectiveCodes/Covering.lean) |
| Section 8, `S¹_{2π/3} ≃ S³` | `circleThickening_homotopyEquiv_two_pi_div_three` | [`Homotopy.lean`](ProjectiveCodes/Homotopy.lean) |

**Not formalized:** the homotopy types `S¹_δ ≃ S^{2k+1}` for
`2πk/(2k+1) ≤ δ < 2π(k+1)/(2k+3)` cited in Section 2.1 (Moy; Adamaszek–Adams), except at
`δ = 2π/3`, and their `Z/2`-equivariance, whose proofs need the homotopy types of Vietoris–Rips
thickenings of the circle at all scales; Remark 4.3, which raises an open problem; and the
questions of Section 8.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| circle `S¹ = ℝ/2πℤ` by angles, the point `(cos t, sin t)` | `TopComb.Rips.circlePoint` | [`CircleSample.lean`](../../lib/TopComb/Rips/CircleSample.lean) |
| symmetric trigonometric moment curve `SM_{2k}` | `TopComb.Circle.symTrigMoment` | [`Circle/TrigMoment.lean`](../../lib/TopComb/Circle/TrigMoment.lean) |
| sphere `S^d`, angle, projective distance | `TopComb.Rips.S`, `TopComb.Rips.θ`, `TopComb.Rips.pdist` | [`Angular.lean`](../../lib/TopComb/Rips/Angular.lean) |
| geodesic metric on `S^d` | `TopComb.Rips.GeoSphere` | [`GeoSphere.lean`](../../lib/TopComb/Rips/Critical/GeoSphere.lean) |
| metric thickening `X_δ` | `TopComb.MetricThickening`, `SphereThickening` | [`Basic.lean`](../../lib/TopComb/MetricThickening/Basic.lean), [`Thickening.lean`](ProjectiveCodes/Thickening.lean) |
| first Wasserstein distance | `TopComb.FiniteProbability.wasserstein1` | [`Cost.lean`](../../lib/TopComb/MetricThickening/Cost.lean) |
| antipodal action on `S^d_δ` | `sphereInv`, `TopComb.MetricThickening.sphereInv` | [`Thickening.lean`](ProjectiveCodes/Thickening.lean), [`SphereCircle.lean`](../../lib/TopComb/MetricThickening/SphereCircle.lean) |
| linear extension | `TopComb.MetricThickening.linearExt` | [`Basic.lean`](../../lib/TopComb/MetricThickening/Basic.lean) |
| odd map to `S^(n−1)` | `TopComb.OddSphereMap` | [`OddSphereMap.lean`](../../lib/TopComb/Index/OddSphereMap.lean) |
| coindex and cohomological index `ind` | `TopComb.coindex`, `TopComb.cohomIndex` | [`Cohomological.lean`](../../lib/TopComb/Index/Cohomological.lean) |
| optimal projective code `p_m(ℝP^d)` | `TopComb.OddMaps.projCode` | [`ProjCode.lean`](../../lib/TopComb/OddMaps/ProjCode.lean) |
| `ℤ/2`-Carathéodory number `c_n(S^d)` | `TopComb.OddMaps.caraNum`, `TopComb.OddMaps.CaraProperty` | [`Caratheodory.lean`](../../lib/TopComb/OddMaps/Caratheodory.lean) |
| `r`-circular coloring | `TopComb.IsCircularColoring` | [`CircularColoring.lean`](../../lib/TopComb/Index/CircularColoring.lean) |
| circular chromatic number `χ_c(G)` | `TopComb.circularChromaticNumber` | [`CircularColoring.lean`](../../lib/TopComb/Index/CircularColoring.lean) |
| cone `CG` | `TopComb.coneGraph` | [`BoxCone.lean`](../../lib/TopComb/Index/BoxCone.lean) |
| box complex `B₀(G)` with its involution | `TopComb.BoxComplex.graph`, `TopComb.BoxComplex.involution` | [`BoxComplex.lean`](../../lib/TopComb/Index/BoxComplex.lean) |
| closed half-spaces `H^±(p)` | `posHalf`, `negHalf`, `posHemisphere`, `negHemisphere` | [`HamSandwich.lean`](ProjectiveCodes/HamSandwich.lean) |
| closed half-spaces `{⟪x, p⟫ ≥ c}`, `{⟪x, p⟫ ≤ c}` (Remark 6.1) | `posHalfAff`, `negHalfAff` | [`AffineLogBundle.lean`](ProjectiveCodes/AffineLogBundle.lean) |
| the point `(x, 1)` of `ℝ^{d+1}` for `x ∈ ℝ^d` | `lift`, `initPart` | [`Classical.lean`](ProjectiveCodes/Classical.lean) |

**Sphere and diameters.** `TopComb.Rips.S d` is the unit sphere of `ℝ^{d+1}`, and diameters are
measured with the angle `TopComb.Rips.θ`, the geodesic distance. The distance `pdist` on `ℝP^d`
is the angle between lines; it is computed on lifts to the sphere as
`sep x y = min (θ x y) (θ x (−y))`.

**Metric thickenings.** `MetricThickening X δ` consists of nonnegative finitely supported real
weights of total mass one, with every pair of support points at distance at most `δ`. Its distance
is the infimum of `∑ π(x,y) dist x y` over finite nonnegative couplings with the prescribed
marginals. `TopComb.MetricThickening.toMeasure` identifies these weights with their atomic
probability measure, and `dist_eq_wassersteinEDist` identifies the distance with TauCeti's
measure-theoretic first Wasserstein distance. `SphereThickening d δ` uses the geodesic metric
`GeoSphere d`, whose topology is the ordinary topology of `S^d`.

**Indices.** `OddSphereMap τ n` is a continuous odd map to the unit sphere of `ℝⁿ`; for `n = 0`
this sphere is empty. `coindex τ hi` and `cohomIndex τ hi` take values in `WithBot ℕ∞`, with
`⊥` representing `−1` for an empty space. The paper defines `ind` through the classifying map
`X/(ℤ/2) → ℝP^∞`; the pullback of its generator `t` is the first Stiefel–Whitney class of the orbit
double cover, which the formalization uses as the definition: for a continuous free involution,
`cohomIndex` is the Stiefel–Whitney height of the orbit double cover, and `cohomIndex_le_iff_power`
identifies the bound `≤ n` with the vanishing of `w₁^(n+1)`. `cohomIndex` takes `X : Type`; this
is why the `_cohomIndex` statements of Theorem 4 take `X : Type`. Since `n − 1` is truncated in
`ℕ`, the bound `ind(X_δ) ≤ n − 1` of Theorem 4 is `theorem_4_cohomIndex` for `n ≥ 1`, and
`theorem_4_cohomIndex_zero` gives the value `−1` for `n = 0`. The separate `TopComb.index` is the
mapping index; declarations ending in `_index` concern that invariant, and those ending in
`_cohomIndex` concern the paper's cohomological index.

**Linear extensions.** A bounded continuous real function extends continuously by its finite
probability average (`TopComb.MetricThickening.continuous_linearExt`). For Theorem 4, the formal
proof replaces a basis `f_i` by `f_i/(1 + ∑ j, |f_j|)` before integration. The common denominator
is positive and even, so this bounds the functions and preserves oddness and the signs of their
linear combinations.

**The circle (Lemmas 2.1 and 2.2).** The paper identifies `S¹` with `ℝ/2πℤ`. `lemma_2_1` takes a set
`X ⊆ ℝ` of angles; the distance of two angles `s, t` on the circle is the angle
`θ (circlePoint s) (circlePoint t)` between the points `(cos s, sin s)` and `(cos t, sin t)`.
`symTrigMoment k t` has the coordinates `cos t, sin t, cos 3t, sin 3t, …` in this order. For
Lemma 2.2, `S¹_δ` is `SphereThickening 1 δ`, the thickening of the geodesic circle with its
antipodal action, `TopComb.MetricThickening.smOnGeoCircle k` is `SM_{2k}` on the geodesic
circle, and `S^{2k−1}` is the unit sphere of `ℝ^{2k}`. The proofs of Lemma 2.2 and of
`circle_coindexGE_odd` are in the library (`TopComb.MetricThickening.oddSphereMap_circle`,
`coindexGE_circle`).

**Homotopy types.** A homotopy equivalence `X ≃ Y` is
`Nonempty (ContinuousMap.HomotopyEquiv X Y)`, and `Examples.Sphere n` is the unit sphere of
`ℝ^{n+1}`.

**Projective codes.** `projCode d m` is the supremum of the `ε > 0` for which `m` points of
`ℝP^d` have pairwise distance at least `ε`. For `m ≥ 2` it is `p_m(ℝP^d)`. For `m ≤ 1` the set
is unbounded and the real-valued supremum is `0`, where the paper's `p_m(ℝP^d)` is `+∞`.
`TopComb.OddMaps.exists_lifted_code` proves that the supremum is attained, as the paper notes.

**Circular colorings (Section 5).** `ℝP¹` is `AddCircle π`, the circle `ℝ/πℤ` of circumference `π`
with its quotient metric. `circularChromaticNumber G` is the infimum in `ℝ` of the `r > 0` for which
`G` has an `r`-circular coloring; for a finite graph this set is nonempty
(`TopComb.isCircularColoring_of_coloring`). A graph without edges therefore has `χ_c(G) = 0`, since
every `r > 0` is admissible. The cone over `G : SimpleGraph V` has vertex type `Option V`, with apex
`none`. The geometric realization of `B₀(G)` is the set of probability vectors on `V ⊕ V` whose
support is a face, the two copies of `V` being the vertices `v` and `−v`; the involution exchanges
the two copies. A continuous odd map `S^d → B₀(G)` is `CoindexGE (BoxComplex.involution G) d`. This
convention is confirmed by the author.

**Logs (Theorem 10).** The paper places the sets `A_j` in the disk `D^{d+1} ⊂ ℝ^{d+2}` with last
coordinate `0`, and cuts the logs `A_j × I` with half-spaces of `ℝ^{d+2}` whose normals `p` lie
in `∂D^{d+1}`. `theorem_10` takes `A_j` in the closed unit ball of `ℝ^{d+1}`, normals `p` in
`S^d`, and the pieces `(A_j ∩ posHalf p) ×ˢ Icc t_{i−1} t_i` in `ℝ^{d+1} × ℝ` with Lebesgue
measure. The two agree, because such a half-space of `ℝ^{d+2}` is `posHalf p × ℝ`.

**Hyperplanes (Theorems 9 and 11).** A hyperplane of `ℝ^d` is `{x | ⟪x, u⟫ = c}` with `u ≠ 0`,
and `theorem_9` bisects with its closed half-space `{x | c ≤ ⟪x, u⟫}`. A linear hyperplane of
`ℝ^{d+1}` is given by a unit normal `a`, and `theorem_11` bisects with the closed hemisphere
`posHemisphere a`. Since every hyperplane is null for the measures, open and closed half-spaces
have the same measure. This convention is confirmed by the author.

## Differences from the paper

**Theorem 1.** The statement assumes `n ≥ 1`, as the paper implicitly does: for `n = 0` the bound
`π − p_1(ℝP^d)` is `−∞`, while `projCode d 1 = 0`. This convention is confirmed by the author.

**Theorem 2.** `theorem_2_cohomIndex` and `theorem_2_index_bounds` assume `δ < π`, as the paper
implicitly does: `ind` is defined for free actions, and for `δ ≥ π` the law `½δ_x + ½δ_{−x}` is
fixed by the involution. The odd map `theorem_2` and the coindex bound `theorem_2_coindex` hold at
every printed scale. This convention is confirmed by the author.

**Theorem 3.** `theorem_3` applies for every `δ > 0`. When `δ > π/2`, its source has negative
scale and is empty, since every probability law has a nonempty support of nonnegative diameter.
This convention is confirmed by the author.

**Theorem 4.** The paper assumes a free involution on a metric space. `theorem_4` also assumes
that the involution is an isometry, so it preserves the support-diameter condition and acts on
the metric thickening. This correction is confirmed by the author.

**Lemma 2.1.** The paper assumes that `X` has diameter less than `2πk/(2k+1)`. `lemma_2_1`
assumes that each pairwise distance is less than `2πk/(2k+1)`, which follows from the diameter
bound, so the Lean statement is slightly stronger. This convention is confirmed by the author.

**Section 2.1 (optimality of Lemma 2.2) and Section 5.** The optimality and parity remarks are
stated as odd-map and coindex consequences. For `k ≥ 1`, `lemma_2_2_optimal` rules out an odd map
`S¹_δ → S^{2k−1}` whenever `2πk/(2k+1) ≤ δ`, including the critical scale. For every `k ≥ 0`,
`circle_coindexGE_odd` gives `coind(S¹_δ) ≥ 2k + 1` when `2πk/(2k+1) < δ < π`. For `k ≥ 1`,
together with Lemma 2.2 this gives index at most `2k − 1` below the critical scale and at least
`2k + 1` strictly above it. The coindex bound `2k + 1` is not asserted at equality, and the cited
equivariant homotopy types are not formalized. This reading is confirmed by the author.

**Section 2.1, homotopy types of `S¹_δ`.** The paper states `S¹_δ ≃ S^{2k+1}` for
`2πk/(2k+1) ≤ δ < 2π(k+1)/(2k+3)` for `k ≥ 1`, the range of Lemma 2.2.
`circleThickening_homotopyEquiv_of_lt_two_pi_div_three` is the `k = 0` member of this family,
`S¹_δ ≃ S¹` for `0 ≤ δ < 2π/3`, proved in Section 5 of arXiv:1907.06276. This reading is
confirmed by the author. Of the members with `k ≥ 1`, only the left end `δ = 2π/3` of the `k = 1`
interval, stated in Section 8, is formalized (`circleThickening_homotopyEquiv_two_pi_div_three`).
Both are ordinary homotopy equivalences, without the `Z/2`-equivariance of Section 2.1.

**Remark 3.1.** The remark phrases Theorem 1 for the smallest `δ` with `ind(S^d_δ) ≥ n`.
`remark_3_1` holds for every `δ` with `ind(S^d_δ) ≥ n`, which includes the smallest one when it
exists; for `n = d` the least such `δ` is `0` (`remark_3_1_isLeast`). This reading is confirmed by
the author.

**Theorem 6.** The paper writes the bound as `arccos((1 + o(1)) 2√(k+1)/d)` for `k ≥ 1`.
`theorem_6` gives a function `ε` with `ε(d) → 0` such that the bound with `1 + ε(d)` in place of
`1 + o(1)` holds for every `d ≥ 1`; Mathlib's `arccos` is `0` at arguments at least `1`. This
convention is confirmed by the author.

**Corollary 3.2, second sentence.** The paper asks for `d` large enough that
`δ > π − arccos((1 + o(1)) 2√(k+2)/(d+1))`. `corollary_3_2_second` takes `ε` from Theorem 6 at
`k + 1` and gives a continuous odd map `S^{d+k} → S^d_δ` for every `d ≥ 1` with
`δ ≥ π − arccos((1 + ε(d+1)) 2√(k+2)/(d+1))`. It holds for every `k ≥ 0`, not only `k ≥ 1`.
This convention is confirmed by the author.

**Corollary 4.1.** The statement assumes `n ≥ 1`, as for Theorem 1. This convention is confirmed
by the author.

**Remark 4.2.** The cube and integer-point statements assume `d ≥ 2` and `n ≥ 1`. The paper fixes
`d, n ≥ 1`; for `d = 1` the exponent `n^{d−2}` of the integer-point bound is not a natural number,
and the cube gives a single line, so its bound would read `π/2 = arccos 0 ≤ p_1(ℝP⁰)`, which holds
with the paper's `p_1 = +∞` but not with `projCode 0 1 = 0` (see "Projective codes" under
"Definitions"). The asymptotic statement `π − c_{n^{d−2}}(S^{d−1}) = Ω(1/(dn²))` is formalized
as the inequality `π − c_{n^{d−2}}(S^{d−1}) ≥ 1/(dn²)` (`remark_4_2_lattice_asymptotic`). This
convention is confirmed by the author.

**Remark 4.2, the comparison.** The earlier bound `c_{2kd+2d−1}(S^{2d−1}) ≤ 2πk/(2k+1)` applies to
odd spheres, so the comparison is formalized for `S^{d−1}` with `d = 2e` even. "The earlier bound
would only give `π − c_{n^{d−2}}(S^{d−1}) = Ω(1/n^{d−2})`" is read as: for every `k` for which the
earlier bound and the monotonicity of `c_m` in `m` bound `c_m(S^{2e−1})` by `2πk/(2k+1)`
(`m ≤ 2ke + 2e − 1`, `remark_4_2_abf_bound`), the resulting lower bound `π/(2k+1)` for
`π − c_m(S^{2e−1})` is at most `2eπ/(m + 1)` (`remark_4_2_abf_margin`). "Substantially improves" is
read as: for `e ≥ 3` and `n ≥ 4e`, the bound `1/(dn²)` of the integer points is strictly larger
than each of these lower bounds for `m = n^{d−2}` (`remark_4_2_improves`); for `d = 4` both are of
order `1/n²`.

**Theorem 8.** For `k = 0` the statement assumes that `G` has a vertex (`hV : Nonempty V ∨ 1 ≤ k`),
as the paper implicitly does, since for the graph without vertices `χ_c(CG) = 0` under Definition
5.2. This convention is confirmed by the author.

**Lemma 5.3.** The paper states `χ_c(G) ≥ χ_c(CG) − 1` for every finite graph. The inequality holds
when `χ_c(G) = χ(G)`: `lemma_5_3_of_eq` assumes a proper coloring of `G` with `k` colors and
`χ_c(G) = k`. It does not hold for the 5-cycle, where `χ_c(C₅) ≤ 5/2` and `χ_c(CC₅) = 4`
(`lemma_5_3_cycleGraph_five`), nor, with Definition 5.2, for a graph with a vertex and no edge,
where `χ_c(G) = 0` and `CG` is a star with `χ_c(CG) = 2`. For every graph of finite chromatic number
`χ(G) ≥ 1`, `χ_c(CG) = χ(G) + 1` (`TopComb.circularChromaticNumber_cone_eq`). This correction is
confirmed by the author.

**Theorem 9.** The statement assumes `d ≥ 1`, as the paper implicitly does; `ℝ^0` has no
hyperplane. This convention is confirmed by the author.

**Theorem 12.** The paper assumes that every linear hyperplane has measure `0` for each `μ_i`,
and bounds the pairwise angles of the hyperplanes in `ℝP^d`. `theorem_12_sphere` has no
hypothesis on hyperplanes, and bounds the angle `θ` between the oriented unit normals, which is at
least the angle in `ℝP^d`. With closed half-spaces, `μ_i(H⁺) + μ_i(H⁻) ≥ μ_i(S^d)` holds for every
finite measure, and this is all the proof uses.

**Remark 6.1.** The paper states the remark without proof. The Lean proof is an argument supplied by
the formalization. For a unit normal `p`, call `c` a median of the last set `A_{n+1}` in the
direction `p` if the closed half-spaces `{⟪x, p⟫ ≥ c}` and `{⟪x, p⟫ ≤ c}` meet `A_{n+1}` in equal
volume. These medians form a closed interval that meets `[−1, 1]`, and the medians in the direction
`−p` are their negatives, so the midpoint of a median in the direction `p` and the negative of a
median in the direction `−p` is a median `m(p)` with `m(−p) = −m(p)` (`exists_odd_median`). The map
sending `p` to the balances of `A_1, …, A_n` across the hyperplane `{⟪x, p⟫ = m(p)}` is odd, though
possibly discontinuous, and Theorem 1 for arbitrary odd functions
(`TopComb.OddMaps.exists_indexed_balanced_of_code`, which also gives Theorem 10) balances it with
weights on `n + 1` normals at pairwise angle at most `π − p_{n+1}(ℝP^d)`. Every one of these
hyperplanes bisects `A_{n+1}`, so the slabs of Theorem 10 equipartition all `n + 1` logs. The
statement uses the setting of `theorem_10` (sets in the closed unit ball of `ℝ^{d+1}`, `d, n ≥ 1`)
with the hyperplanes `{⟪x, p_i⟫ = c_i}`, `p_i ∈ S^d`, and their closed half-spaces `posHalfAff` and
`negHalfAff`. It has exactly `n + 1` slabs, some of which may be empty, and includes the clause of
Theorem 10 that no two normals are antipodal. This reading is confirmed by the author.

**Remark 6.2 for Remark 6.1.** The paper says that at `n = d` and `δ = 0` the form of Remark 6.1
specializes to Theorem 9. At `δ = 0` the metric thickening `S^d_0` is `S^d`, so the normals reduce
to one and the equipartition is a single hyperplane. `remark_6_2_remark_6_1` states this form: a
hyperplane `{⟪x, p⟫ = c}` that bisects each of `d + 1` bounded measurable logs `A_j × [0, 1]`. It is
Theorem 9 in `ℝ^{d+1}` for these sets, and it is derived from `theorem_9`. The form of Remark 6.1 at
other scales `δ` with `ind(S^d_δ) ≥ n` is not formalized: the median argument above gives an odd
function on `S^d` that need not be continuous, and the route of `remark_6_2_theorem_10` needs a
continuous one. This reading is confirmed by the author.

**Remark 6.2.** As in Remark 3.1, `remark_6_2_theorem_10` and `remark_6_2_theorem_12` hold for
every `δ` with `ind(S^d_δ) ≥ n`. This reading is confirmed by the author. Like
`theorem_12_sphere`, `remark_6_2_theorem_12` bounds the angle `θ` between the oriented unit
normals, which is at least the angle in `ℝP^d`. `remark_6_2_theorem_10` also assumes `δ < π`, the
range in which the antipodal action on `S^d_δ` is free, as for Theorem 2; it includes the clause
that no two normals are antipodal. This convention is confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Theorem 1 for arbitrary odd functions | `theorem_1'`, `exists_balanced_evaluations` | [`Main.lean`](ProjectiveCodes/Main.lean) |
| Theorems 2–4 for the mapping index | `theorem_2_index`, `theorem_3_index`, `theorem_4_index` | [`Thickening.lean`](ProjectiveCodes/Thickening.lean), [`ThickeningCover.lean`](ProjectiveCodes/ThickeningCover.lean), [`ThickeningPositive.lean`](ProjectiveCodes/ThickeningPositive.lean) |
| Corollary 3.2 for `k ⌈−1/cos δ⌉ ≤ d + 1` | `corollary_3_2_explicit` | [`HighCoindex.lean`](ProjectiveCodes/HighCoindex.lean) |
| Block-simplex code: `p_{d+1+k}(ℝP^d) ≥ arccos(1/b)` if `kb ≤ d + 1` | `TopComb.OddMaps.arccos_inv_le_projCode`, `TopComb.OddMaps.exists_blockSimplex_code` | [`BlockSimplex.lean`](../../lib/TopComb/OddMaps/BlockSimplex.lean) |
| Theorem 1 and Corollary 4.4 when `ind(S^d_δ) ≥ n` | `exists_small_set_of_le_cohomIndex`, `exists_zero_mem_convexHull_of_le_cohomIndex` | [`Thresholds.lean`](ProjectiveCodes/Thresholds.lean) |
| Common zero of `≤ d` odd functions on `S^d` | `exists_common_zero` | [`Thresholds.lean`](ProjectiveCodes/Thresholds.lean) |
| Corollary 4.4 at `δ ≥ π − p_{n+1}(ℝP^d)` for arbitrary functions | `corollary_4_4`, `corollary_4_4_hulls` | [`Main.lean`](ProjectiveCodes/Main.lean) |
| Theorem 12 for finite measures on `ℝ^{d+1}` | `theorem_12` | [`HamSandwich.lean`](ProjectiveCodes/HamSandwich.lean) |
| Remark 6.1 with every hyperplane bisecting the last set | `remark_6_1_bisecting`, `affine_log_bundle_of_code` | [`AffineLogBundle.lean`](ProjectiveCodes/AffineLogBundle.lean) |
| Odd choice of medians in all directions | `exists_odd_median` | [`AffineLogBundle.lean`](ProjectiveCodes/AffineLogBundle.lean) |
| Theorem 15 without the dimension and cover hypotheses | `antipodal_pair_of_small_cover`, `antipodal_pair_of_small_cover_code` | [`Covering.lean`](ProjectiveCodes/Covering.lean) |
| Theorem 2 for Vietoris–Rips complexes | `theorem_2_vr` | [`Rips.lean`](ProjectiveCodes/Rips.lean) |
| Theorem 3 for Vietoris–Rips complexes | `theorem_3_vr` | [`Rips.lean`](ProjectiveCodes/Rips.lean) |
| Theorem 4 for Vietoris–Rips complexes | `theorem_4_vr` | [`RipsUpper.lean`](ProjectiveCodes/RipsUpper.lean) |
| Theorem 1 by the paper's route, with Vietoris–Rips complexes | `theorem_1_vr` | [`RipsUpper.lean`](ProjectiveCodes/RipsUpper.lean) |
| Ham Sandwich for measures on any space mapped to `ℝ^{d+1}` | `exists_bisecting` | [`Classical.lean`](ProjectiveCodes/Classical.lean) |
| `m` equally spaced lines: `p_m(ℝP¹) ≥ π/m` | `TopComb.OddMaps.projCode_circle` | [`LatticeCodes.lean`](../../lib/TopComb/OddMaps/LatticeCodes.lean) |
| Projective-code positivity and dimension monotonicity | `TopComb.OddMaps.pi_div_le_projCode`, `TopComb.OddMaps.projCode_pos`, `TopComb.OddMaps.projCode_mono_dim` | [`ProjCodeDimension.lean`](../../lib/TopComb/OddMaps/ProjCodeDimension.lean) |
| Continuous equivariant bijection from the weak realization | `TopComb.Rips.toThickening`, `TopComb.Rips.toThickening_bijective`, `TopComb.Rips.toThickening_action` | [`Realization.lean`](../../lib/TopComb/MetricThickening/Realization.lean) |
| Finite transport equals measure-theoretic Wasserstein distance | `TopComb.MetricThickening.dist_eq_wassersteinEDist` | [`Measure.lean`](../../lib/TopComb/MetricThickening/Measure.lean) |
| `c_{2k}(S¹) = 2πk/(2k+1)` and `c_{2k+1}(S¹) ≥ 2πk/(2k+1)` | `caraNum_circle_even`, `le_caraNum_circle_odd` | [`Remark42.lean`](ProjectiveCodes/Remark42.lean) |
| Theorem 8 for odd maps `S^d → B₀(CG)`, every `d` | `TopComb.le_circularChromaticNumber_cone` | [`CircularColoring.lean`](../../lib/TopComb/Index/CircularColoring.lean) |
| `χ_c(CG) = χ(G) + 1` | `TopComb.circularChromaticNumber_cone_eq` | [`CircularColoring.lean`](../../lib/TopComb/Index/CircularColoring.lean) |
| `c_n(S^d) ≤ c_{n+1}(S^d)` | `TopComb.OddMaps.caraNum_le_caraNum_succ` | [`Caratheodory.lean`](../../lib/TopComb/OddMaps/Caratheodory.lean) |
| `c_n(S^d)` at most the Rips critical scale of arXiv:2301.00246 | `TopComb.OddMaps.caraNum_le_cnk` | [`CaratheodoryRips.lean`](../../lib/TopComb/OddMaps/CaratheodoryRips.lean) |

`theorem_1'` drops continuity, allows dimension at most `n`, and gives at most `n + 1` points with
one probability vector that annihilates every function of the space. The Vietoris–Rips versions
concern the geometric realization of the Vietoris–Rips complex of `S^d` at scale `δ`, a different
space from the metric thickening `S^d_δ` of the paper. `caraNum_circle_even` combines Lemma 2.1
with equally spaced lines and Corollary 4.1. `TopComb.le_circularChromaticNumber_cone` gives
`χ_c(CG) ≥ d + 1` from an odd map `S^d → B₀(CG)`: in an `r`-circular coloring of `CG` the apex is
adjacent to every other vertex, which gives a proper coloring of `CG` with `⌊r⌋` colors, and
`χ(CG) ≥ coind B₀(CG) + 1`. This argument does not use metric thickenings.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/OddMaps/`: `projCode`, `caraNum`, the balancing lemma `exists_balanced_of_code`, the
  attainment `exists_at_caraNum`, the covering argument `antipodal_pair_of_distance_balance`, the
  icosahedral code `icosahedron_projCode`, the codes of Remark 4.2 (`arccos_le_projCode_cube`,
  `arccos_le_projCode_lattice`, `Hexacosichoron.pi_div_five_le_projCode`), the dimension
  monotonicity and positivity of projective codes (`ProjCodeDimension.lean`: `projCode_mono_dim`,
  `projCode_pos`), the block-simplex code (`BlockSimplex.lean`), the affine extension of
  `RipsUpper.lean`, and the comparison with Rips critical scales and its circle upper bound
  (`CaratheodoryRips.lean`: `caraNum_le_cnk`, `caraNum_circle_odd_le`);
* `TopComb/OddMaps/BukhCox/`: the Gram-matrix codes of Bukh–Cox, real mutually unbiased bases
  from a Kerdock set, and the bound `exists_projective_bound` (Theorem 6);
* `TopComb/Circle/`: the symmetric trigonometric moment curve and Lemma 2.1
  (`zero_notMem_convexHull_symTrigMoment`), with the separation of small subsets of the circle by
  products of linear forms (`circle_clique_separation`);
* `TopComb/Rips/`: the sphere, angles and projective distance, the geodesic sphere `GeoSphere`
  (`Rips/Critical/GeoSphere.lean`), the centered regular simplex, Vietoris–Rips complexes of the
  sphere, the bounds `TopComb.Rips.packing_coindex` and `TopComb.Rips.index_le_covering`, and
  the critical-scale bounds `coindex_of_cnk_lt`, `cnk_circle_odd_le` and `cnk_sphere_odd_le`
  (`OrthogonalCircles.lean`);
* `TopComb/Index/`: `CoindexGE`, `IndexLE` and the `ℤ/2`-index; odd maps to spheres including the
  empty sphere (`OddSphereMap.lean`); the canonical orbit double cover, its Stiefel–Whitney class,
  and the coindex and cohomological index (`Cohomological.lean`); box complexes, the cone over a
  graph and the suspension `BoxComplex.coindexGE_cone`; circular colorings and the circular
  chromatic number (`CircularColoring.lean`); the topological Radon theorem for box complexes
  (`BoxComplexRadon.lean`: `BoxComplex.exists_complete_convexHull_meet`) and the Simonyi–Tardos
  bound (`SimonyiTardos.lean`: `le_circularChromaticNumber_of_coindexGE`);
* `TopComb/Convex/MomentCurve.lean`: alternating subsets of two finite sets of points of the
  moment curve whose convex hulls meet (`MomentCurve.exists_alternating`);
* `TopComb/MetricThickening/`: finite couplings, the first Wasserstein metric, continuous linear
  extensions, the weak-realization comparison, and the positive-test, convex-hull and covering
  constructions, the normalized-barycenter sphere homotopy equivalence (`SphereSmall.lean`),
  and the circle homotopy equivalences and their orbitope proofs (`CircleThickening.lean`,
  `Circle/`);
* Mathlib's convexity (Carathéodory's theorem), measure theory and finite-dimensional linear
  algebra, and TauCeti's measure-theoretic Wasserstein distance `wassersteinEDist`, used by
  `dist_eq_wassersteinEDist`.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean) (the
statement of every result and a `#print axioms` guard for each), and replays the modules of this
package through Lean's kernel with `leanchecker`. [`verification.log`](verification.log) is the
output of a run. It also checks the library audits `Thickening`, `ThickeningMeasure`,
`Cohomological`, `OddMaps`, `CircularColoring`, `SphereSmall`, `CircleThickening` and `BukhCox`, and
replays the metric-thickening and Bukh–Cox modules and their projective-code and index support
modules, including `TopComb.OddMaps.CaratheodoryRips`, `TopComb.Rips.OrthogonalCircles`,
`TopComb.Index.BoxComplexRadon` and `TopComb.Index.SimonyiTardos`.
[`KernelReplay.lean`](KernelReplay.lean) calls `leanchecker`'s `replayFromImports` directly to avoid
the CLI's recursive search-path scan. `REPLAY_JOBS` sets the number of parallel kernel processes.

## Layout

```
ProjectiveCodes.lean                        root module
ProjectiveCodes/Main.lean                   Theorem 1, Corollary 4.4 (projective-code bound)
ProjectiveCodes/CaratheodoryResults.lean    Corollaries 4.1 and 4.4 (Carathéodory number)
ProjectiveCodes/Icosahedron.lean            Example 4.5
ProjectiveCodes/LogBundle.lean              Theorem 10
ProjectiveCodes/AffineLogBundle.lean        Remark 6.1 and its specialization in Remark 6.2
ProjectiveCodes/HamSandwich.lean            Theorem 12
ProjectiveCodes/Covering.lean               Theorem 15
ProjectiveCodes/Rips.lean                   Theorems 2 and 3 for Vietoris–Rips complexes
ProjectiveCodes/RipsUpper.lean              Theorems 4 and 1 for Vietoris–Rips complexes
ProjectiveCodes/Thickening.lean             sphere thickening and Theorem 2
ProjectiveCodes/ThickeningCover.lean        Theorem 3 for metric thickenings
ProjectiveCodes/ThickeningPositive.lean     Theorem 4 and the thickening proof of Theorem 1
ProjectiveCodes/ThickeningIndex.lean        cohomological index bounds
ProjectiveCodes/ThickeningCircle.lean       Lemma 2.2, optimality and circle coindex
ProjectiveCodes/Homotopy.lean               sphere and circle homotopy types
ProjectiveCodes/HighCoindex.lean            Corollary 3.2, first sentence
ProjectiveCodes/BukhCox.lean                Theorem 6, Corollary 3.2, second sentence
ProjectiveCodes/Thresholds.lean             Remarks 3.1 and 6.2
ProjectiveCodes/Classical.lean              Theorems 5, 9, 11, 13 and 14
ProjectiveCodes/Moments.lean                Lemma 2.1
ProjectiveCodes/Remark42.lean               Remark 4.2, explicit codes and odd spheres
ProjectiveCodes/Circular.lean               Theorems 7 and 8, Lemmas 5.3 and 5.4
Audit.lean                                  statements and axiom checks
KernelReplay.lean                           driver for leanchecker kernel replay
scripts/verify.sh                           verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is described
above.
