# Metric thickenings, Borsuk–Ulam theorems, and orbitopes

> H. Adams, J. Bush, F. Frick, *Metric thickenings, Borsuk–Ulam theorems, and orbitopes*,
> Mathematika 66 (2020), [arXiv:1907.06276](https://arxiv.org/abs/1907.06276).

This package formalizes the Borsuk–Ulam theorems for odd maps from spheres with zeros in convex
hulls of small sets (Theorems 1–3), raked trigonometric polynomials and the symmetric moment curve
(Theorems 4, 5, Corollaries 13–15, Lemmas 16–19), the cone lemmas of Section 5 (Lemmas 24, 25,
Theorem 26, Remark 27, Corollary 29), the faces of the Barvinok–Novik orbitopes `B_4` (Theorem 11)
and `B_{2k}` (Corollary 12), Proposition 28 on cones over faces of `B_4`, the maps of Section 5
between `VR^m(S¹; r)` and `∂B_{2k}` with Lemma 20, Corollary 21 and Theorem 23 for every `k`,
`VR^m(S¹; r) ≃ S¹` for `r < 2π/3`, Proposition 30 and `VR^m(S¹; 2π/3) ≃ S³`, and Conjectures 6
and 22 as definitions, with Conjecture 22 proved for `k = 1` and, at `r = 2π/3`, for `k = 2`. The
results not formalized are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`ThickeningsOrbitopes`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1 | `theorem_1` | [`BorsukUlam.lean`](ThickeningsOrbitopes/BorsukUlam.lean) |
| §3, reformulation of Theorem 1 | `theorem_1_sym` | [`BorsukUlam.lean`](ThickeningsOrbitopes/BorsukUlam.lean) |
| §3, sharpness of Theorem 1 | `theorem_1_sharp`, `theorem_1_sharp_even` | [`BorsukUlam.lean`](ThickeningsOrbitopes/BorsukUlam.lean) |
| Theorem 2 | `theorem_2` | [`BorsukUlam.lean`](ThickeningsOrbitopes/BorsukUlam.lean) |
| §1, remark after Theorem 2 | `theorem_2_even` | [`BorsukUlam.lean`](ThickeningsOrbitopes/BorsukUlam.lean) |
| Theorem 3 | `theorem_3` | [`BorsukUlam.lean`](ThickeningsOrbitopes/BorsukUlam.lean) |
| §3, sharpness of Theorem 3 | `theorem_3_sharp`, `theorem_3_sharp_succ` | [`BorsukUlam.lean`](ThickeningsOrbitopes/BorsukUlam.lean) |
| Theorem 4, first part | `theorem_4_pos` | [`TrigPolynomials.lean`](ThickeningsOrbitopes/TrigPolynomials.lean) |
| Theorem 4, second part | `theorem_4_zero`, `theorem_4_zero_of_le` | [`TrigPolynomials.lean`](ThickeningsOrbitopes/TrigPolynomials.lean) |
| Theorem 5 and its sharpness | `theorem_5`, `theorem_5_sharp` | [`TrigPolynomials.lean`](ThickeningsOrbitopes/TrigPolynomials.lean) |
| Conjecture 6, as a definition | `Conjecture6` | [`Conjectures.lean`](ThickeningsOrbitopes/Conjectures.lean) |
| Theorem 11 (Barvinok–Novik, Smilansky, cited) | `theorem_11` | [`Faces.lean`](ThickeningsOrbitopes/Faces.lean) |
| Corollary 12 (Sinn, Vinzant, cited) | `corollary_12` | [`Corollary12.lean`](ThickeningsOrbitopes/Corollary12.lean) |
| Corollary 12 for `k ≤ 2`, from Theorem 11 | `corollary_12_one`, `corollary_12_two`, `corollary_12_le_two` | [`Corollary12.lean`](ThickeningsOrbitopes/Corollary12.lean) |
| Corollary 13 | `corollary_13` | [`TrigPolynomials.lean`](ThickeningsOrbitopes/TrigPolynomials.lean) |
| Corollary 14 | `corollary_14` | [`TrigPolynomials.lean`](ThickeningsOrbitopes/TrigPolynomials.lean) |
| Corollary 15 | `corollary_15` | [`TrigPolynomials.lean`](ThickeningsOrbitopes/TrigPolynomials.lean) |
| Lemma 16 | `lemma_16` | [`Determinant.lean`](ThickeningsOrbitopes/Determinant.lean) |
| Corollary 17 | `corollary_17` | [`Determinant.lean`](ThickeningsOrbitopes/Determinant.lean) |
| Lemma 18 | `lemma_18` | [`Nullspace.lean`](ThickeningsOrbitopes/Nullspace.lean) |
| Lemma 19 | `lemma_19` | [`SignPattern.lean`](ThickeningsOrbitopes/SignPattern.lean) |
| Lemma 20 | `lemma_20`, `continuousOn_iota` | [`GeneralCase.lean`](ThickeningsOrbitopes/GeneralCase.lean) |
| Corollary 21 | `corollary_21` | [`GeneralCase.lean`](ThickeningsOrbitopes/GeneralCase.lean) |
| Theorem 23 | `theorem_23` | [`GeneralCase.lean`](ThickeningsOrbitopes/GeneralCase.lean) |
| Lemma 20 for `k = 1` | `lemma_20_one` | [`CircleCase.lean`](ThickeningsOrbitopes/CircleCase.lean) |
| Corollary 21 for `k = 1` | `corollary_21_one` | [`HomotopyType.lean`](ThickeningsOrbitopes/HomotopyType.lean) |
| Lemma 20 for `k = 2` | `lemma_20_two`, `continuousOn_iota_two` | [`CaseTwo.lean`](ThickeningsOrbitopes/CaseTwo.lean) |
| Corollary 21 for `k = 2` | `corollary_21_two` | [`CaseTwo.lean`](ThickeningsOrbitopes/CaseTwo.lean) |
| Conjecture 22, as a definition | `Conjecture22At`, `Conjecture22` | [`Conjectures.lean`](ThickeningsOrbitopes/Conjectures.lean) |
| Conjecture 22 for `k = 1` | `conjecture22_one`, `conjecture22At_one` | [`CircleConjecture.lean`](ThickeningsOrbitopes/CircleConjecture.lean) |
| Theorem 23 for `k = 1` | `theorem_23_one` | [`HomotopyType.lean`](ThickeningsOrbitopes/HomotopyType.lean) |
| Theorem 23 for `k = 2` | `theorem_23_two` | [`CaseTwo.lean`](ThickeningsOrbitopes/CaseTwo.lean) |
| §5, remark after Theorem 23 | `vrm_lt_two_pi_div_three` | [`HomotopyType.lean`](ThickeningsOrbitopes/HomotopyType.lean) |
| Lemma 24 (Farkas' lemma, cited) | `lemma_24` | [`Cones.lean`](ThickeningsOrbitopes/Cones.lean) |
| Lemma 25 | `lemma_25` | [`Cones.lean`](ThickeningsOrbitopes/Cones.lean) |
| Theorem 26 | `theorem_26` | [`Cones.lean`](ThickeningsOrbitopes/Cones.lean) |
| Remark 27 | `remark_27` | [`Cones.lean`](ThickeningsOrbitopes/Cones.lean) |
| Proposition 28 | `proposition_28` | [`Proposition28.lean`](ThickeningsOrbitopes/Proposition28.lean) |
| Corollary 29 | `corollary_29` | [`Cones.lean`](ThickeningsOrbitopes/Cones.lean) |
| Proposition 30 | `proposition_30_iota`, `proposition_30` | [`Proposition30.lean`](ThickeningsOrbitopes/Proposition30.lean) |
| §5, `VR^m(S¹; 2π/3) ≃ S³` | `vrm_two_pi_div_three` | [`Proposition30.lean`](ThickeningsOrbitopes/Proposition30.lean) |

**Not formalized:** Theorem 8 (Adamaszek–Adams, cited), the homotopy types of `VR(S¹; r)`, which
the proofs of Theorems 1 and 2 here do not use; Conjecture 6, which was proved by Moy (Theorem 2 of
[arXiv:2206.03539](https://arxiv.org/abs/2206.03539)) and is stated here as a definition; Conjecture 22
for `k ≥ 2`, except for `k = 2` at `r = 2π/3` (Proposition 30); it is stated as a definition.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| `Sⁿ` with the geodesic metric (great circles of length `2π`) | `TopComb.Rips.GeoSphere` | [`Rips/Critical/GeoSphere.lean`](../../lib/TopComb/Rips/Critical/GeoSphere.lean) |
| the point of `S¹` at angle `t` | `TopComb.Rips.circlePoint` | [`Rips/CircleSample.lean`](../../lib/TopComb/Rips/CircleSample.lean) |
| Vietoris–Rips complex `VR(X; r)` (Definition 7) | `TopComb.Rips.vr` | [`Rips/Basic.lean`](../../lib/TopComb/Rips/Basic.lean) |
| `r_n`, the diameter of a regular `(n+1)`-simplex inscribed in `Sⁿ` | `TopComb.Rips.simplexAngle` | [`Rips/Critical/SimplexLower.lean`](../../lib/TopComb/Rips/Critical/SimplexLower.lean) |
| the symmetric moment curve `sm_{2k}`, on angles and on `S¹` | `TopComb.Circle.symTrigMoment`, `symMomentGeo` | [`Circle/TrigMoment.lean`](../../lib/TopComb/Circle/TrigMoment.lean), [`BorsukUlam.lean`](ThickeningsOrbitopes/BorsukUlam.lean) |
| raked homogeneous trigonometric polynomials of degree at most `2k − 1`, of degree `2k − 1` | `rakedPoly`, `RakedDegreeEq` | [`Defs.lean`](ThickeningsOrbitopes/Defs.lean) |
| the Barvinok–Novik orbitope `B_{2k}` | `orbitope` | [`Defs.lean`](ThickeningsOrbitopes/Defs.lean) |
| proper face of a convex set (Section 2) | `IsProperFace` | [`Orbitope.lean`](ThickeningsOrbitopes/Orbitope.lean) |
| the boundary `∂B_{2k}` | `frontier (orbitope k)` | Mathlib `Topology/Defs/Basic.lean` |
| a finitely supported probability measure `Σ λ_i δ_{t_i}` on `S¹` | `TopComb.FiniteProbability (GeoSphere 1)` | [`MetricThickening/FiniteProbability.lean`](../../lib/TopComb/MetricThickening/FiniteProbability.lean) |
| metric thickening `VR^m(X; r)` (Definition 9), the sphere `S^{2k−1}` of Conjecture 6 | `TopComb.MetricThickening X r`, `TopComb.Examples.Sphere` | [`MetricThickening/Basic.lean`](../../lib/TopComb/MetricThickening/Basic.lean), [`BorsukUlam.lean`](../../lib/TopComb/BorsukUlam.lean) |
| the vertices of a regular `(2k+1)`-gon | `polygonAngle` | [`TrigPolynomials.lean`](ThickeningsOrbitopes/TrigPolynomials.lean) |
| matrix `M_{2k}` with columns `sm_{2k}(t_j)`; the matrix `A` of Lemma 16 | `momentMatrix` | [`Determinant.lean`](ThickeningsOrbitopes/Determinant.lean) |
| minor `M_{2k,i}` (column `i` removed) | `(momentMatrix k t).submatrix id i.succAbove` | [`Determinant.lean`](ThickeningsOrbitopes/Determinant.lean) |
| vector `λ` of Lemma 18 | `nullVector` | [`Nullspace.lean`](ThickeningsOrbitopes/Nullspace.lean) |
| open arc `(a, b)_{S¹}` | `openArc`, `arcLength` | [`Arc.lean`](ThickeningsOrbitopes/Arc.lean) |
| `α_i(t_0, …, t_{2k})` (before Lemma 19) | `alphaProd` | [`SignPattern.lean`](ThickeningsOrbitopes/SignPattern.lean) |
| `χ(t_i)` (Lemma 19) | `chiCount` | [`SignPattern.lean`](ThickeningsOrbitopes/SignPattern.lean) |
| `cone(S)` (Section 5) | `PointedCone.hull ℝ S` | Mathlib `Geometry/Convex/Cone/Pointed.lean` |
| `sm_{2k}` on finitely supported measures and on `VR^m(S¹; r)` (Section 5) | `smLaw`, `smExt` | [`Inclusion.lean`](ThickeningsOrbitopes/Inclusion.lean) |
| the radial projection `p` to `∂B_{2k}`; the composite `p ∘ sm_{2k}` | `radialProj`, `smProj` | [`Inclusion.lean`](ThickeningsOrbitopes/Inclusion.lean) |
| the map `ι : ∂B_{2k} → VR^m(S¹; r)` (Lemma 20) | `iota`, `iotaAt` | [`Inclusion.lean`](ThickeningsOrbitopes/Inclusion.lean) |
| the scale `2π(k−1)/(2k−1)` | `faceScale` | [`Inclusion.lean`](ThickeningsOrbitopes/Inclusion.lean) |
| `H_n(Y)`, `H^n(Y)` (Corollary 21) | `intHomology`, `intCohomology` | [`SphereRetract.lean`](ThickeningsOrbitopes/SphereRetract.lean) |
| `π_n(Y, y)` (Corollary 21) | `HomotopyGroup (Fin n) Y y` | Mathlib `Topology/Homotopy/HomotopyGroup.lean` |
| homotopy equivalence `X ≃ Y` | `Nonempty (ContinuousMap.HomotopyEquiv X Y)` | Mathlib `Topology/Homotopy/Equiv.lean` |

**Spheres and diameters.** `Sⁿ` is `TopComb.Rips.GeoSphere n`, the unit sphere of `ℝ^{n+1}` with
the angle metric, so that `S¹` has circumference `2π` as in the paper; diameters are
`Metric.diam`, and a map is odd when `f (-x) = -f x`. This encoding is confirmed by the author.
Where the paper asks for a subset `X` of diameter at most a bound, the Lean statements give a
finite set. The proofs of Theorems 1–3 use the Vietoris–Rips complexes `TopComb.Rips.vr M` of
finite antipodal sets `M` of `Sⁿ`, at scales `0 ≤ r < π`.

**Points of the circle as angles.** In Theorems 4 and 5 and Corollaries 14 and 15 a subset of `S¹`
is a set `X : Set ℝ` of angles, and its diameter is `Metric.diam (circlePoint '' X)` in
`GeoSphere 1`. A raked homogeneous trigonometric polynomial of degree at most `2k − 1` is
`rakedPoly k z t = ⟪z, sm_{2k}(t)⟫` for a coefficient vector `z ∈ ℝ^{2k}`; it has degree `2k − 1`
when `RakedDegreeEq k z`, that is, when one of the last two coordinates of `z` is nonzero. This
encoding is confirmed by the author.

**Corollary 14.** The odd degrees `d_i` are natural numbers, and the choice "`f_i = sin` or
`f_i = cos`" is the hypothesis `∀ i, f i = Real.sin ∨ f i = Real.cos`. Points of `S¹` are angles,
as in Theorem 4.

**Angles and moment matrices.** Points of the circle are given by real angles: `t : Fin (2k) → ℝ`
in Lemma 16 (the paper's `t_1, …, t_{2k}` are `t 0, …, t (2k−1)`) and `t : Fin (2k+1) → ℝ` for
`M_{2k}` and Corollary 17. Rows `2m` and `2m + 1` of `momentMatrix k t` are `cos((2m+1)t_j)` and
`sin((2m+1)t_j)`, the coordinates of `TopComb.Circle.symTrigMoment`. Removing the `i`-th column is
`submatrix id i.succAbove`. In Lemma 18, "no two of the points `t_0, …, t_{2k}` are equal or
antipodal" is `t_i − t_j ∉ πℤ` for `i ≠ j`, stated as `∀ i j, i ≠ j → ∀ m : ℤ, t i - t j ≠ m * π`.
The nullspace of `M_{2k}` is the kernel of `Matrix.mulVecLin (momentMatrix k t)`; "one-dimensional
and spanned by `λ`" is the conjunction of `ker = ℝ ∙ λ` and `finrank ℝ ker = 1`.

**Points and arcs of the circle.** In Lemma 19 and in the results of Section 5 on points of
`S¹ = ℝ/2πℤ`, a point is given by a real representative `t`; two reals are the same point when
their images in `Real.Angle` agree, and `x`, `y` are antipodal when `x` and `y + π` are the same
point. The open counterclockwise arc `(a, b)_{S¹}` is `openArc a b`: the points `a + s` (mod `2π`)
with `0 < s < ℓ`, where `ℓ = arcLength a b ∈ (0, 2π]` is the counterclockwise length from `a` to
`b`. Membership does not depend on the chosen representatives. In particular `(t_i + π, t_i)_{S¹}`
is the set of points `t` with `sin(t − t_i) < 0` (`mem_openArc_add_pi_iff`).

**Lemma 19.** The points `t_0, …, t_{2k}` are a family `t : Fin (2k+1) → ℝ`; `chiCount t i` counts
the indices `j` with `t_j ∈ (t_i + π, t_i)_{S¹}` (the points are distinct, so this is the number of
points). "The same sign" is equality of `SignType.sign`. The statement does not order the points;
the proof sorts them counterclockwise.

**Lemmas 24 and 25.** In Lemma 24 a vector of `ℝ^m` is a function `Fin m → ℝ` with the dot
product `⬝ᵥ`; the column `a_i` of `A` is `Aᵀ i`, `x ∈ (ℝ⁺)^n` is `∀ i, 0 ≤ x i`, and "exactly one"
is `Xor`. In Lemma 25 the vectors lie in `EuclideanSpace ℝ (Fin m)`, `u_iᵀ y` is the inner
product, and `cone(S)` is the cone hull `PointedCone.hull ℝ S` (the nonnegative combinations of
elements of `S`), so that the intersection `{0}` is the paper's `0⃗`.

**Points in counterclockwise order (Theorem 26, Remark 27, Corollary 29).** Points
`u_1, …, u_N` of `S¹` labeled in counterclockwise order are real representatives
`u_1 < ⋯ < u_N` with `u_N < u_1 + 2π` (`StrictMono u` and `∀ i j, u j < u i + 2π`). In Theorem 26
and Remark 27 the labels are `Fin (4k − 2)`: the paper's `u_i` is `u (i − 1)`, its sign `(−1)^i` is
`(−1)^{i.val + 1}`, and `u_{i+1}` is `u (finRotate _ i)`, which is `u_1` for the last label. The
equality of the sets `{u_i}` and `{v_l} ∪ {v_l + π}` is an equality of subsets of `Real.Angle`.
"A raked homogeneous trigonometric polynomial `f` of degree `2k − 1`" is `rakedPoly k z` with
`RakedDegreeEq k z`. In Corollary 29 the points `t_1, …, t_n` in an arc of length at most `2π/3`
are real representatives with `t_j − t_i ≤ 2π/3` for all `i`, `j`.

**Faces (Theorem 11, Corollary 12).** Section 2 defines a face of a convex set `Y` as a convex set
`F ⊆ Y` such that `x ∈ F`, `x = λy + (1 − λ)z`, `0 < λ < 1`, `y, z ∈ Y` imply `y, z ∈ F`. This is
exactly a convex set `F` with `IsExtreme ℝ Y F` (Mathlib's extreme subsets: `F ⊆ Y`, and the ends
of every open segment of `Y` through a point of `F` lie in `F`; for `y = z` the condition is
empty). A proper face is a nonempty face different from `Y`: `IsProperFace Y F` is
`F.Nonempty ∧ Convex ℝ F ∧ IsExtreme ℝ Y F ∧ F ≠ Y`. `theorem_11` is an equivalence: a set `F` is
a proper face of `B_4 = orbitope 2` if and only if it is `{sm_4(t)}`, or `conv(sm_4({t, t + d}))`
with `0 < d ≤ 2π/3` (the endpoints of an arc of length at most `2π/3`), or
`conv(sm_4({t, t + 2π/3, t + 4π/3}))`, for some real `t`. In Corollary 12 a simplex with vertex set
`sm_{2k}(Z)` is `conv(sm_{2k}(Z))` for a finite set `Z : Finset ℝ` of angles with
`AffineIndepOn ℝ (symTrigMoment k) Z` (the points `sm_{2k}(t)`, `t ∈ Z`, are distinct and affinely
independent), and the diameter of `Z` in `S¹` is `Metric.diam (circlePoint '' Z)` in
`GeoSphere 1`.

**Proof of Corollary 12.** The paper derives Corollary 12 from the cited theorems of Sinn (the
orbitopes `B_{2k}` are simplicial) and Vinzant (the edges of `B_{2k}`). `corollary_12` is proved
directly, with only the parts of these results that it needs. A proper face lies in a face where
a raked polynomial `q` attains its maximum `M > 0`; `q` attains it at no more than `2k − 1` points
of `S¹` (`card_le_of_rakedPoly_max`), two of which are at distance at most `2π(k−1)/(2k−1)`
(`dist_le_of_rakedPoly_max`), and their moment points are affinely independent
(`affineIndepOn_symTrigMoment`).

**Proposition 28.** The points `t_1, …, t_n` are real representatives `t : Fin n → ℝ` with
`t_j − t_i ≤ 2π/3` for all `i`, `j`, and the arc `[t_1, t_n]_{S¹}` is the set of points with a
representative between the least and the largest `t_i`: "`{s_1, …, s_m} ⊄ [t_1, t_n]_{S¹}`" says
that for some `j` no `x` with `t_i ≤ x ≤ t_{i'}` is the point `s_j`. "`conv(sm_4({s_j}))` is a face
of `B_4`" is `IsExtreme ℝ (orbitope 2) (convexHull ℝ (symTrigMoment 2 '' range s))` (a convex
hull is convex). The set `{s_j} ∩ {t_i}` is the set of the `t_i` that are the point `s_j` of the
circle for some `j`; the cone over the empty set is `{0}`, as in the paper.

**Boundary points as measures on `S¹`.** Section 5 writes a point of `∂B_{2k}` as
`Σ λ_i sm_{2k}(t_i)` with `λ_i > 0` and maps it to `Σ λ_i δ_{t_i}`. A finitely supported probability
measure on `S¹` is a `TopComb.FiniteProbability (GeoSphere 1)` (finitely supported weights,
nonnegative, of sum `1`; the metric thickening `TopComb.MetricThickening` extends it), and the
point it represents is `μ.weights.sum fun y a => a • symMomentGeo k y`.

**The maps of Section 5.** `smExt k μ` is `Σ_y μ(y) sm_{2k}(y)` for `μ ∈ VR^m(S¹; r)`, and
`radialProj k x = x / g(x)` for the gauge `g` of `B_{2k}`; for `x ≠ 0` it is the point of `∂B_{2k}`
on the ray through `x`. The map `ι` is defined for every `k` and every `x ∈ ℝ^{2k}`:
`iota k x` is a law `μ ∈ VR^m(S¹; 2π(k−1)/(2k−1))` with `sm_{2k}(μ) = x`, chosen with
`Classical.choice`, and a Dirac mass when there is none; `iotaAt k h x` is the same law in
`VR^m(S¹; r)` for `r ≥ 2π(k−1)/(2k−1)`. The support of every such `μ` lies in each face of `B_{2k}`
containing `x` (`symMomentGeo_mem_of_isExtreme`). When the law is unique, as for `k ≥ 1` and
`x ∈ ∂B_{2k}` (`exists_unique_rep_of_mem_frontier`), `iota k x` is that law (`iota_eq_of_unique`);
for `k = 1` it is the Dirac mass at `x` (`iota_one`), so that `ι` is the Dirac embedding of `S¹`
on `∂B_2`. Lemma 20 is stated for `iotaAt` on the subtype `∂B_{2k}` (`lemma_20`, `lemma_20_one`,
`lemma_20_two`); `continuousOn_iota` and `continuousOn_iota_two` are the forms with `iota k`.

**Conjecture 22.** `Conjecture22At k r` states the conjecture at one scale `r` without `ι`: every
`ν ∈ VR^m(S¹; 2π(k−1)/(2k−1))` with `sm_{2k}(ν) = p(sm_{2k}(μ))` satisfies
`diam(supp μ ∪ supp ν) = diam(supp μ)`. `Conjecture22 k` asks this for
`2π(k−1)/(2k−1) ≤ r < 2πk/(2k+1)`. Whenever `ι` is defined, `ι(p(sm_{2k}(μ)))` is such a `ν`, so
this gives the printed statement (`diam_union_iota_eq`). This relational form is confirmed by the
author. Proposition 30 is Conjecture 22 for `k = 2` at `r = 2π/3`: `proposition_30` is the
relational form `Conjecture22At 2 (2π/3)`, and `proposition_30_iota` the printed statement.

**Corollary 21 and the homotopy type.** Homology and cohomology are TauCeti's singular homology
and cohomology with coefficients in `ℤ`, and "nontrivial" is `¬ IsZero` in `ModuleCat ℤ`. The
homotopy group `π_{2k−1}` is nontrivial at every base point. `VR^m(S¹; r) ≃ S¹` is a homotopy
equivalence with the unit circle `TopComb.Examples.Sphere 1` of `ℝ²`, and `VR^m(S¹; 2π/3) ≃ S³`
one with the unit sphere `TopComb.Examples.Sphere 3` of `ℝ⁴`.

## Differences from the paper

**Theorem 2.** `theorem_2` and `theorem_2_even` assume `1 ≤ n`, as the paper implicitly does; for
`n = 0` the sphere `S^{2n−1}` is empty. This convention is confirmed by the author.

**Theorem 4 and Corollary 15.** The statements are the printed ones, with "of degree `2k − 1`"
read as degree exactly `2k − 1`: `theorem_4_pos`, `theorem_4_zero` and `corollary_15` concern
coefficient vectors `z` with `RakedDegreeEq k z`. `theorem_4_zero_of_le` is the stronger variant of
the second part of Theorem 4 for degree at most `2k − 1`. This reading is confirmed by the author.

**Corollary 12.** "Every face" is read as every nonempty proper face, as the paper implicitly
does; `B_{2k}` itself is not a simplex for `k ≥ 1`. This reading is confirmed by the author.

**Theorem 26 and Remark 27.** The paper labels the points so that `u_1 = v_1`; `theorem_26` and
`remark_27` have no hypothesis on the first label and hold for every counterclockwise labeling.

**Proposition 28.** The paper assumes the points `t_i` distinct and in counterclockwise order and
the points `s_j` distinct; `proposition_28` assumes neither, which includes the printed case.

**Corollary 29.** The paper assumes the points distinct and in counterclockwise order;
`corollary_29` assumes only that their representatives lie within `2π/3` of one another, which
includes the printed case.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| `c_{2n−1, 2kn+2n−1} ≤ 2πk/(2k+1)` for the critical scales of arXiv:2301.00246 | `TopComb.Rips.cnk_sphere_odd_le`, `TopComb.Rips.cnk_sphere_odd_le'` | [`Rips/OrthogonalCircles.lean`](../../lib/TopComb/Rips/OrthogonalCircles.lean) |
| The constant of Lemma 16: `κ = ±2^{2k(k−1)}` | `lemma_16_constant` | [`Determinant.lean`](ThickeningsOrbitopes/Determinant.lean) |
| `λ` lies in the nullspace of `M_{2k}` for all angles | `momentMatrix_mulVec_nullVector` | [`Nullspace.lean`](ThickeningsOrbitopes/Nullspace.lean) |
| The proper faces of the disk `B_2` are its points `sm_2(t)` | `isProperFace_orbitope_one_iff` | [`Faces.lean`](ThickeningsOrbitopes/Faces.lean) |
| `B_{2k}` is compact and has `0` in its interior | `isCompact_orbitope`, `zero_mem_interior_orbitope` | [`Orbitope.lean`](ThickeningsOrbitopes/Orbitope.lean) |
| The boundary `∂B_{2k}` is the union of the proper faces | `mem_frontier_orbitope_iff` | [`Corollary12.lean`](ThickeningsOrbitopes/Corollary12.lean) |
| `B_2` is the closed unit disk and `∂B_2` the unit circle | `orbitope_one`, `frontier_orbitope_one` | [`CircleCase.lean`](ThickeningsOrbitopes/CircleCase.lean) |
| `∂B_{2k}` is homeomorphic to `S^{2k−1}` for `k ≥ 1` | `nonempty_frontier_orbitope_homeomorph_sphere` | [`Inclusion.lean`](ThickeningsOrbitopes/Inclusion.lean) |
| `sm_{2k}` is continuous on `VR^m(S¹; r)` and misses `0` for `r < 2πk/(2k+1)` | `continuous_smExt`, `smExt_ne_zero` | [`Inclusion.lean`](ThickeningsOrbitopes/Inclusion.lean) |
| A retract `S ≅ Sⁿ` of `Y` makes `H_n`, `H^n`, `π_n` nontrivial | `nontrivial_of_sphere_retract` | [`SphereRetract.lean`](ThickeningsOrbitopes/SphereRetract.lean) |
| Linear homotopies in `VR^m(X; r)` are continuous | `TopComb.MetricThickening.continuous_mix`, `TopComb.MetricThickening.linearHomotopy` | [`MetricThickening/LinearHomotopy.lean`](../../lib/TopComb/MetricThickening/LinearHomotopy.lean) |
| `VR^m(X; r)` is path-connected when `X` is and `r ≥ 0` | `TopComb.MetricThickening.pathConnectedSpace`, `pathConnectedSpace_vrm` | [`MetricThickening/LinearHomotopy.lean`](../../lib/TopComb/MetricThickening/LinearHomotopy.lean), [`HomotopyType.lean`](ThickeningsOrbitopes/HomotopyType.lean) |
| Closed sets of laws with at most `N` atoms are compact | `TopComb.MetricThickening.isCompact_of_isClosed_of_card_support_le` | [`MetricThickening/FewAtoms.lean`](../../lib/TopComb/MetricThickening/FewAtoms.lean) |
| Raked polynomials of degree at most `2k − 1` are binary forms of degree `2k − 1` on the circle | `isCircleForm_rakedPoly` | [`Corollary12.lean`](ThickeningsOrbitopes/Corollary12.lean) |
| A raked polynomial of degree at most `2k − 1` with positive maximum attains it at no more than `2k − 1` points, pairwise at distance at most `2π(k−1)/(2k−1)` | `card_le_of_rakedPoly_max`, `dist_le_of_rakedPoly_max`, `exists_finset_rakedPoly_max` | [`Corollary12.lean`](ThickeningsOrbitopes/Corollary12.lean) |
| At most `2k` points of `S¹`, no two equal or antipodal, have affinely independent moment points | `affineIndepOn_symTrigMoment` | [`Corollary12.lean`](ThickeningsOrbitopes/Corollary12.lean) |
| `sm_{2k}(ι(x)) = x` for `x ∈ ∂B_{2k}`, and `ι(sm_{2k}(μ)) = μ` when `sm_{2k}(μ) ∈ ∂B_{2k}` | `smExt_iota_of_mem_frontier`, `iota_smExt_of_mem_frontier` | [`GeneralCase.lean`](ThickeningsOrbitopes/GeneralCase.lean) |
| `sm_4(ι(x)) = x` for `x ∈ ∂B_4`, and `ι(sm_4(μ)) = μ` when `sm_4(μ) ∈ ∂B_4` | `smExt_iota_two`, `iota_smExt_two` | [`CaseTwo.lean`](ThickeningsOrbitopes/CaseTwo.lean) |
| Unique representation of points of `∂B_{2k}` by laws, `k ≥ 1` | `exists_unique_rep_of_mem_frontier`, `dist_le_of_mem_support_rep`, `exists_unique_rep_of_mem_frontier_two`, `dist_le_of_mem_support_rep_two`, `exists_unique_rep_of_mem_frontier_one`, `rep_eq_dirac_of_mem_frontier_one` | [`BoundaryRep.lean`](ThickeningsOrbitopes/BoundaryRep.lean) |

`TopComb.Rips.cnk_sphere_odd_le` is the bound on the critical coindex scale that the proof of
Theorem 2 gives (cited in Remark 4.2 of arXiv:2106.14677); `cnk_sphere_odd_le'` is the same bound
for `S^{2n+1}`, for every `n`. The proof in the paper computes the constant of Lemma 16 as
`sign(σ) 2^{2k(k−1)}` for a permutation `σ`; `lemma_16_constant` does not determine the sign.

`TopComb.MetricThickening.continuous_mix` is Lemma 3.9 of Adamaszek–Adams–Frick
(arXiv:1706.04876), cited in the proof of Theorem 23. In
`TopComb.MetricThickening.isCompact_of_isClosed_of_card_support_le` the space `X` is a compact
metric space, and `nontrivial_of_sphere_retract` assumes `n ≥ 1` and uses coefficients in `ℤ`.

The unique representation of boundary points is what the map `ι` of Section 5 needs for
every `k ≥ 1`: every point of `∂B_{2k}` is `Σ_y μ(y) sm_{2k}(y)` for exactly one finitely supported
probability measure `μ` on `S¹`, and its support has diameter at most `2π(k − 1)/(2k − 1)`. The
paper asserts it as a consequence of Corollary 12. Uniqueness holds among all finitely supported
probability measures on `S¹`, not only among those supported on the vertices of one face.

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there.

It uses the symmetric moment curve and Theorem 5 (`TopComb/Circle/TrigMoment.lean`), the
Vietoris–Rips complexes of circle samples and the critical scales of `TopComb/Rips/`, and metric
thickenings (`TopComb/MetricThickening/`). Library modules for this package:

* [`Convex/LimitCombination.lean`](../../lib/TopComb/Convex/LimitCombination.lean): convex
  combinations under limits;
* [`Rips/ConvexZero.lean`](../../lib/TopComb/Rips/ConvexZero.lean): zeros of odd maps in convex
  hulls of simplices of Vietoris–Rips complexes;
* [`Rips/OrthogonalCircles.lean`](../../lib/TopComb/Rips/OrthogonalCircles.lean): circle samples
  in orthogonal planes;
* [`Audit/ThickeningsBorsukUlam.lean`](../../lib/Audit/ThickeningsBorsukUlam.lean): the audit of
  these modules, run by `scripts/verify.sh`;
* [`MetricThickening/LinearHomotopy.lean`](../../lib/TopComb/MetricThickening/LinearHomotopy.lean):
  linear homotopies in metric thickenings (Lemma 3.9 of arXiv:1706.04876), for Theorem 23;
* [`MetricThickening/FewAtoms.lean`](../../lib/TopComb/MetricThickening/FewAtoms.lean): compact
  sets of laws with a bounded number of atoms, for Lemma 20;
* [`Audit/ThickeningsLinearHomotopy.lean`](../../lib/Audit/ThickeningsLinearHomotopy.lean): the
  audit of these two modules, run by `scripts/verify.sh`;
* [`MetricThickening/Circle/`](../../lib/TopComb/MetricThickening/Circle): odd maps, orbitope
  faces and circle thickenings, in the namespace `TopComb.CircleThickening`; the paper modules
  expose these results under the names in the tables above;
* [`MetricThickening/CircleThickening.lean`][circle-thickening]: the homotopy equivalences with
  `S¹` for `0 ≤ r < 2π/3` and with `S³` at `r = 2π/3`;
* [`Audit/CircleThickening.lean`](../../lib/Audit/CircleThickening.lean): the audit of the
  circle-thickening results, run by `scripts/verify.sh`.

[circle-thickening]: ../../lib/TopComb/MetricThickening/CircleThickening.lean

Corollary 21 uses TauCeti's singular homology and cohomology of spheres and its homotopy groups
of spheres.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`. It also builds, audits and replays the
library modules for this package. [`verification.log`](verification.log) is the output of a run.

## Layout

```
ThickeningsOrbitopes.lean                    root module; imports the files below
ThickeningsOrbitopes/Defs.lean               raked trigonometric polynomials
ThickeningsOrbitopes/BorsukUlam.lean         Theorems 1–3, their sharpness, remarks on Theorems 1, 2
ThickeningsOrbitopes/TrigPolynomials.lean    Theorems 4, 5, Corollaries 13–15
ThickeningsOrbitopes/Determinant.lean        the matrix of moment vectors; Lemma 16, Corollary 17
ThickeningsOrbitopes/Nullspace.lean          the vector λ; Lemma 18
ThickeningsOrbitopes/Arc.lean                open arcs of the circle
ThickeningsOrbitopes/SignPattern.lean        Lemma 19
ThickeningsOrbitopes/Cones.lean              Lemmas 24, 25, Theorem 26, Remark 27, Corollary 29
ThickeningsOrbitopes/Conjectures.lean        Conjectures 6 and 22
ThickeningsOrbitopes/CubicMax.lean           maxima of raked polynomials of degree at most 3
ThickeningsOrbitopes/Orbitope.lean           faces of convex hulls; B_{2k} as a convex body
ThickeningsOrbitopes/Faces.lean              Theorem 11; the faces of B_2
ThickeningsOrbitopes/Corollary12.lean        Corollary 12; ∂B_{2k} as a union of faces
ThickeningsOrbitopes/BoundaryRep.lean        boundary points of B_{2k} as measures on the circle
ThickeningsOrbitopes/Inclusion.lean          sm on thickenings, the radial projection p, the map ι
ThickeningsOrbitopes/CircleCase.lean         B_2 is the unit disk; Lemma 20 for k = 1
ThickeningsOrbitopes/CircleConjecture.lean   Conjecture 22 for k = 1
ThickeningsOrbitopes/SphereRetract.lean      spaces that retract onto a sphere
ThickeningsOrbitopes/HomotopyType.lean       Corollary 21, Theorem 23 for k = 1; VR^m(S¹; r) ≃ S¹
ThickeningsOrbitopes/CaseTwo.lean            Lemma 20, Corollary 21, Theorem 23 for k = 2
ThickeningsOrbitopes/GeneralCase.lean        Lemma 20, Corollary 21, Theorem 23
ThickeningsOrbitopes/Proposition28.lean      Proposition 28
ThickeningsOrbitopes/Proposition30.lean      Proposition 30; VR^m(S¹; 2π/3) ≃ S³
Audit.lean                                   statements and axiom checks
scripts/verify.sh                            verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
