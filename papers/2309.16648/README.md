# Hausdorff vs Gromov–Hausdorff distances

> H. Adams, F. Frick, S. Majhi, N. McBride, *Hausdorff vs Gromov–Hausdorff distances*,
> [arXiv:2309.16648](https://arxiv.org/abs/2309.16648).

The formalization follows version 5 of the paper
([arXiv:2309.16648v5](https://arxiv.org/abs/2309.16648v5)). It covers the results on the circle
and on the ratio of the two distances: Theorem 2 with its equality case, Theorem 5 and Remark 8.1,
together with Lemmas 2.1, 2.5, 4.1, 4.3, 4.4 and Remark 4.2. On closed Riemannian manifolds it
covers Theorems 1 and 3, Definition 2.2, Lemma 2.3 (the nerve lemma, with its functorial form),
Corollary 2.4, Remark 5.2 and Corollary 5.3, and Section 7: Theorem 4, Definition 7.2 with its
remarks, Lemmas 7.3 and 7.4, Theorem 7.1 for `κ = 0` (and in that form for `κ < 0`) and in a chord
form for `κ > 0`, and Example 7.5 on the flat torus; it also covers the Kalton–Ostrovskii formula
of Section 9. The remaining results are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`HausdorffGH`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1(a), Riemannian manifolds | `theorem_1_a`, `theorem_1_a_toReal` | [`Riemannian.lean`](HausdorffGH/Riemannian.lean) |
| Theorem 1(b), two subsets of a Riemannian manifold | `theorem_1_b`, `theorem_1_b_toReal` | [`Riemannian.lean`](HausdorffGH/Riemannian.lean) |
| Theorem 2(a), the circle | `theorem_2_a`, `theorem_2_a_toReal` | [`Circle.lean`](HausdorffGH/Circle.lean) |
| Theorem 2(b), two subsets of the circle | `theorem_2_b`, `theorem_2_b_toReal` | [`Circle.lean`](HausdorffGH/Circle.lean) |
| Theorem 2, equality for dense subsets | `theorem_2_a_eq`, `theorem_2_a_eq_toReal` | [`Circle.lean`](HausdorffGH/Circle.lean) |
| Theorem 3(a), the filling radius | `theorem_3_a`, `theorem_3_a_toReal` | [`FillingRadius.lean`](HausdorffGH/FillingRadius.lean) |
| Theorem 3(b) | `theorem_3_b`, `theorem_3_b_toReal` | [`FillingRadius.lean`](HausdorffGH/FillingRadius.lean) |
| Theorem 4 | `theorem_4` | [`Jung.lean`](HausdorffGH/Jung.lean) |
| Theorem 5 | `theorem_5`, `theorem_5_ghDist` | [`Ratio.lean`](HausdorffGH/Ratio.lean) |
| Lemma 2.1, ambient Čech complexes | `lemma_2_1` | [`Interleaving.lean`](HausdorffGH/Interleaving.lean) |
| Lemma 2.3, nerve lemma | `lemma_2_3` | [`NerveLemma.lean`](HausdorffGH/NerveLemma.lean) |
| Lemma 2.3, functorial nerve lemma | `lemma_2_3_functorial` | [`NerveLemma.lean`](HausdorffGH/NerveLemma.lean) |
| Corollary 2.4, `Č(M; r) ≃ M` and the inclusions `Č(M; r) ↪ Č(M; r')` | `corollary_2_4_homotopyEquiv`, `corollary_2_4_realizationMap` | [`CechHomotopy.lean`](HausdorffGH/CechHomotopy.lean) |
| Corollary 2.4 in `ℤ/2` homology, for `Č(A; t)` with `A` `t`-dense, natural in `t` | `corollary_2_4`, `corollary_2_4_inclusion` | [`Riemannian.lean`](HausdorffGH/Riemannian.lean) |
| Section 2, equation (2), compact case | `TopComb.singularHomologyZModTwoEquiv` | [`Manifold/FundamentalClassModTwo.lean`](../../lib/TopComb/Manifold/FundamentalClassModTwo.lean) |
| Lemma 2.5 | `lemma_2_5` | [`Manifold.lean`](HausdorffGH/Manifold.lean) |
| Lemma 4.1, Vietoris–Rips complexes | `lemma_4_1` | [`Interleaving.lean`](HausdorffGH/Interleaving.lean) |
| Remark 4.2 | `remark_4_2` | [`Interleaving.lean`](HausdorffGH/Interleaving.lean) |
| Lemma 4.3, Hausdorff distance | `lemma_4_3` | [`Interleaving.lean`](HausdorffGH/Interleaving.lean) |
| Lemma 4.4, Čech–Rips equivalence | `lemma_4_4` | [`Circle.lean`](HausdorffGH/Circle.lean) |
| Remark 5.2 | `remark_5_2` | [`Riemannian.lean`](HausdorffGH/Riemannian.lean) |
| Remark 5.2, one-point sets | `remark_5_2_singleton` | [`Riemannian.lean`](HausdorffGH/Riemannian.lean) |
| Corollary 5.3 | `corollary_5_3` | [`Riemannian.lean`](HausdorffGH/Riemannian.lean) |
| Theorem 7.1, `κ ≤ 0`, weaker form | `TopComb.Jung.dekster_jung_nonpos`, `TopComb.Jung.dekster_jung_nonpos_sqrt` | [`Riemannian/Jung/Dekster.lean`](../../lib/TopComb/Riemannian/Jung/Dekster.lean) |
| Theorem 7.1, `κ > 0`, chord form | `TopComb.Jung.dekster_jung_pos` | [`Riemannian/Jung/DeksterPos.lean`](../../lib/TopComb/Riemannian/Jung/DeksterPos.lean) |
| Definition 7.2, `α(n, κ)` and `τ` | `jungAlpha`, `jungScale` | [`Jung.lean`](HausdorffGH/Jung.lean) |
| Remarks after Definition 7.2: continuity at `κ = 0`, monotonicity in `κ`, `√2/π ≤ α ≤ 1` | `tendsto_jungAlpha_zero`, `antitone_jungAlpha`, `sqrt_two_div_pi_le_jungAlpha`, `jungAlpha_le_one` | [`Jung.lean`](HausdorffGH/Jung.lean) |
| Lemma 7.3 | `lemma_7_3` | [`Jung.lean`](HausdorffGH/Jung.lean) |
| Lemma 7.4 | `lemma_7_4` | [`Jung.lean`](HausdorffGH/Jung.lean) |
| Example 7.5, the flat torus has sectional curvatures `0` | `TopComb.FlatTorus.sectionalCurvature_eq_zero`, `TopComb.FlatTorus.sectionalCurvatureLE_zero` | [`Riemannian/FlatTorus.lean`](../../lib/TopComb/Riemannian/FlatTorus.lean) |
| Example 7.5, `α(n, 0) = √((n+1)/(2n))` | `jungAlpha_of_nonpos` | [`FlatTorus.lean`](HausdorffGH/FlatTorus.lean) |
| Example 7.5, `ρ(Tⁿ) = π/2` | `TopComb.FlatTorus.convexityRadius_eq` | [`Riemannian/FlatTorus.lean`](../../lib/TopComb/Riemannian/FlatTorus.lean) |
| Example 7.5, the lower bound for `d_GH(X, Y)` on `Tⁿ` | `example_7_5` | [`FlatTorus.lean`](HausdorffGH/FlatTorus.lean) |
| Remark 8.1, convex hulls | `remark_8_1_hausdorffEDist_eq`, `remark_8_1`, `remark_8_1_correspondenceEGHDist` | [`Ratio.lean`](HausdorffGH/Ratio.lean) |
| Section 9, the Kalton–Ostrovskii formula | `kalton_ostrovskii`, `two_mul_correspondenceEGHDist_eq_iInf` | [`Codistortion.lean`](HausdorffGH/Codistortion.lean) |

**Not formalized:** the positivity of the convexity radius of a closed manifold, which is cited
in Section 2 and which no proof uses, and the example `ρ(Sⁿ) = π/2` after Definition 2.2, which no
proof uses; the cited Theorem 5.1 (Hausmann's theorem), which the proofs here do not use; the
example of Figure 6 in Remark 5.2 and Figure 7, which are illustrations; the description of the
filling radius by Lim, Mémoli and Okutan quoted in Section 6, which is cited, and of which
Theorem 3 uses only that `Hₙ(VR(M; ε)) → Hₙ(VR(M; R))` is nonzero, proved as
`map_vietorisRipsInclusion_ne_zero_of_fillingRadius`; the finiteness of `κ(M)` for compact `M`
quoted in Section 7, which is not needed since Theorem 4 takes any upper bound `κ`; the corollary
of Dekster quoted before Theorem 7.1 (a circumcenter exists in the interior of a compact
geodesically convex domain containing `A`), which is not needed since every bounded set in a
compact manifold has a circumcenter (`TopComb.exists_isCircumcenter`); the printed forms of
Theorem 7.1 for `κ < 0` (with `sinh⁻¹` and `sinh`) and for `κ > 0` (with `sin⁻¹`), since the hinge
comparison proved is against the Euclidean model and against chords of the model sphere, not
against hyperbolic and spherical distances, and no result uses these forms; Questions 1–9, which
are open.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Gromov–Hausdorff distance `d_GH` | `Metric.correspondenceEGHDist` | [`PaperLib/Topology/MetricSpace/Correspondence.lean`](../../lib/Vendor/PaperLib/Topology/MetricSpace/Correspondence.lean) |
| Hausdorff distance `d_H` | `Metric.hausdorffEDist`, `Metric.hausdorffDist` | [`Mathlib/Topology/MetricSpace/HausdorffDistance.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/HausdorffDistance.lean) |
| ambient Čech complex `Č(A; r)` | `AbstractSimplicialComplex.cechComplex` | [`PaperLib/AlgebraicTopology/SimplicialComplex/MetricComplex.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/MetricComplex.lean) |
| Vietoris–Rips complex `VR(X; r)` | `AbstractSimplicialComplex.vietorisRipsComplex` | [`PaperLib/AlgebraicTopology/SimplicialComplex/MetricComplex.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/MetricComplex.lean) |
| nerve `N(U)` of a cover | `AbstractSimplicialComplex.nerve` | [`PaperLib/AlgebraicTopology/SimplicialComplex/MetricComplex.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/SimplicialComplex/MetricComplex.lean) |
| inclusion `N(U) ↪ N(U')` of realizations | `AbstractSimplicialComplex.realizationMap` | [`TauCeti/AlgebraicTopology/SimplicialComplex/Realization/Basic.lean`](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/AlgebraicTopology/SimplicialComplex/Realization/Basic.lean) |
| good ball cover | `TopComb.Nerve.IsGoodBallCover` | [`Nerve/CechHomotopy.lean`](../../lib/TopComb/Nerve/CechHomotopy.lean) |
| circle `S¹` of circumference `2π` | `S¹` (notation for `AddCircle (2 * π)`) | [`Circle.lean`](HausdorffGH/Circle.lean) |
| minimizing geodesic segment from `x` to `y` (Riemannian manifolds) | `TopComb.IsMetricSegment` | [`Riemannian/Convexity.lean`](../../lib/TopComb/Riemannian/Convexity.lean) |
| geodesically convex set | `TopComb.GeodesicallyConvex` | [`Riemannian/Convexity.lean`](../../lib/TopComb/Riemannian/Convexity.lean) |
| convexity radius `ρ(M)`, Definition 2.2 | `TopComb.convexityRadius` | [`Riemannian/Convexity.lean`](../../lib/TopComb/Riemannian/Convexity.lean) |
| Kuratowski embedding `ι : M → L^∞(M)` | `TopComb.kuratowskiLinfty` (into `lp (fun _ : M ↦ ℝ) ∞`) | [`GromovHausdorff/FillingRadius.lean`](../../lib/TopComb/GromovHausdorff/FillingRadius.lean) |
| filling radius `FillRad(M)` | `TopComb.fillingRadius M n` | [`GromovHausdorff/FillingRadius.lean`](../../lib/TopComb/GromovHausdorff/FillingRadius.lean) |
| circumradius `R(A)` and circumcenter `c(A)` | `TopComb.circumradius`, `TopComb.IsCircumcenter` | [`Riemannian/Jung/Circumradius.lean`](../../lib/TopComb/Riemannian/Jung/Circumradius.lean) |
| sectional curvatures bounded above by `κ` | `TopComb.SectionalCurvatureLE I M κ` | [`Riemannian/Jung/Rauch.lean`](../../lib/TopComb/Riemannian/Jung/Rauch.lean) |
| `α(n, κ)`, Definition 7.2 | `jungAlpha n κ` | [`Jung.lean`](HausdorffGH/Jung.lean) |
| `τ` of Lemmas 7.3, 7.4 and Theorem 4 | `jungScale κ (convexityRadius M)` | [`Jung.lean`](HausdorffGH/Jung.lean) |
| flat torus `Tⁿ = S¹ × ⋯ × S¹`, Example 7.5 | `TopComb.FlatTorus n` (`ℝⁿ / 2π ℤⁿ`), with projection `TopComb.FlatTorus.mk` | [`Riemannian/FlatTorus.lean`](../../lib/TopComb/Riemannian/FlatTorus.lean) |
| the sets `X ⊆ Z` and the isometry `f` of the proof of Theorem 5 | `ratioX`, `ratioZ`, `ratioPoint`, `(ratioShiftEquiv m).symm` | [`Ratio.lean`](HausdorffGH/Ratio.lean) |

**Distances.** `d_GH(X, Y)` is the correspondence formulation `½ inf_C dis(C)` of the paper
(`correspondenceEGHDist`, vendored from PaperLib), defined for all pseudometric spaces with values
in `[0, ∞]`; on nonempty compact spaces it agrees with Mathlib's `GromovHausdorff.ghDist`. The
Hausdorff distance is Mathlib's `hausdorffEDist`, also with values in `[0, ∞]`; `d_H(X, S¹)` is
`hausdorffEDist X Set.univ`. Subsets are used as subtypes with the restricted metric. "`X` and `Y`
isometric" (Remark 5.2) is an isometry equivalence `e : X ≃ᵢ Y` between the subsets with the
restricted metric, and the hypothesis of Remark 5.2 is `d_H(Y, M) < ρ(M)/4` in `[0, ∞]`.

**Complexes.** Čech complexes are ambient: a finite set `σ ⊆ A` is a face of `Č(A; r)` when the
open balls of radius `r` in the ambient space around the points of `σ` have a common point. A face
of `VR(X; r)` is a finite set of diameter less than `r`. Both are abstract simplicial complexes
with their geometric realizations, and the lemmas on interleavings carry a `DecidableEq`
instance on the vertex type, which every type has classically.

**Covers and nerves.** A cover is a family `U : I → Set Z`; a good open cover consists of open
sets, covers `Z`, and its nonempty finite intersections are contractible (`hgood`), which makes
each member contractible and in particular nonempty (`hU`). The nerve `N(U)` has a face for each
nonempty finite `σ ⊆ I` with `⋂_{i ∈ σ} U_i` nonempty; its realization is TauCeti's
`Realization`. That the inclusion `N(U) ↪ N(U')` is a homotopy equivalence is stated as the
existence of a homotopy equivalence `e` whose underlying map is the inclusion `realizationMap`.

**The circle.** `S¹` is `AddCircle (2 * π)` with its quotient metric, which is the geodesic metric
of the circle of circumference `2π`.

**Manifolds.** A connected closed `n`-manifold is a connected compact Hausdorff space with a
charted-space structure modelled on a real normed space of dimension `n`, so without boundary.

**Riemannian manifolds.** A closed connected Riemannian manifold `M` of dimension `n` is a
compact connected metric space `M` with a smooth (`C^∞`) charted-space structure for a model with
corners `I` without boundary on a finite-dimensional real normed space `E` with `finrank ℝ E = n`,
and a smooth Riemannian metric whose distance is the metric of `M` (Mathlib's
`IsRiemannianManifold I M`); geodesics, the exponential map and curvature are TauCeti's. `ρ(M)` is
`convexityRadius M`, with values in `[0, ∞]`: the supremum of the `r` such that every open ball of
radius `s` with `0 < s < r` is geodesically convex. Homology has coefficients `ℤ/2`
(`ZMod 2`). `FillRad(M)` is `fillingRadius M n` with `n = finrank ℝ E`: the infimum in `[0, ∞]`
of the `r > 0` such that the Kuratowski embedding `M → U_r` induces a non-injective map
`Hₙ(M; ℤ/2) → Hₙ(U_r; ℤ/2)`, where `U_r ⊆ ℓ^∞(M)` is the union of the open balls of radius `r`
around the image of `M`.

**Circumradius and curvature.** The circumradius of `A` is `R(A) = inf_m sup_{a ∈ A} d(a, m)`
(`circumradius`) and a circumcenter is a point where the infimum is attained (`IsCircumcenter`);
on a compact `M` one exists for every bounded `A`. "Sectional curvatures bounded above by `κ`" is
`SectionalCurvatureLE I M κ`: TauCeti's sectional curvature of the Levi-Civita connection is at
most `κ` on every pair of linearly independent tangent vectors at every point.

**The flat torus.** `Tⁿ` is `FlatTorus n`, the quotient of `ℝⁿ` (`EuclideanSpace ℝ (Fin n)`) by
the lattice `2π ℤⁿ`, with TauCeti's quotient manifold structure, the Riemannian metric descended
from the Euclidean metric along the projection `ℝⁿ → Tⁿ`, and its Riemannian distance as metric.
Its distance is the quotient distance `d(x̄, ȳ) = min_{l ∈ 2π ℤⁿ} ‖x - y + l‖`
(`TopComb.FlatTorus.dist_mk_mk`). Since the infimum splits over coordinates, `Tⁿ` is isometric
to the `ℓ²` product of `n` circles of circumference `2π`, the product `S¹ × ⋯ × S¹` of the paper
with its flat metric.

## Differences from the paper

**Theorem 1.** The paper states (a) and (b) for subsets of `M` with real distances.
`theorem_1_a` and `theorem_1_b` state them for all subsets, with values in `[0, ∞]` and
subtraction truncated at `0`, as for Theorem 2; so do `theorem_3_a`, `theorem_3_b` and
`corollary_5_3` (where `ε` ranges over `[0, ∞]`). This convention is confirmed by the author.
`theorem_1_a_toReal` and `theorem_1_b_toReal` are the printed real inequalities for nonempty sets,
with any real `ρ ≤ ρ(M)` in place of `ρ(M)`, so that they also apply when `ρ(M) = ∞`. The proof of
(b) does not use Hausmann's theorem (Theorem 5.1).

**Theorem 2.** The paper states (a) and (b) for all subsets of `S¹`, with real distances.
`theorem_2_a` and `theorem_2_b` state them for all subsets, including the empty set, with values
in `[0, ∞]` and subtraction truncated at `0`; a negative right-hand side of the printed inequality
becomes `0`, and then the statement says nothing. This convention is confirmed by the author.
`theorem_2_a_toReal` and `theorem_2_b_toReal` are the printed real inequalities for nonempty
sets. The equality `d_GH(X, S¹) = d_H(X, S¹)` stated after Theorem 2 under
`d_GH(X, S¹) < π/6` is `theorem_2_a_eq`, and `theorem_2_a_eq_toReal` for nonempty `X`.

**Theorem 3.** The paper defines `FillRad(M)` as Gromov's infimum, with the Kuratowski embedding
into `L^∞(M)`, the space of bounded functions on `M` with the sup norm (`lp (fun _ : M ↦ ℝ) ∞`),
and homology coefficients left implicit; the formalization uses `ℤ/2`, which the rest of the paper
uses. This convention is confirmed by the author. `theorem_3_a` and `theorem_3_b` hold for all
subsets with values in `[0, ∞]` and truncated subtraction, and the `…_toReal` forms take any
reals `ρ ≤ ρ(M)`, `φ ≤ FillRad(M)`. The proof of (b) does not use the cited theorem of Lim,
Mémoli and Okutan or Hausmann's theorem (Theorem 5.1).

**Theorem 4.** `theorem_4` is stated for nonempty `X, Y` and `n ≥ 1`, as the paper implicitly
does, with real distances, and with any real `τ'` such that `τ' ≤ τ` in `[0, ∞]` in place of `τ`
(for instance `τ' = τ` when `ρ(M)` is finite). This convention is confirmed by the author. The
proof does not use Hausmann's theorem (Theorem 5.1).

**Theorem 5.** The paper states the existence of a compact metric space `Z` and a subset `X ⊆ Z`.
`theorem_5` gives, as the paper's proof constructs them, finite sets `X ⊆ Z` in a Euclidean space
with `X` nonempty and `d_GH(X, Z) < ε · d_H(X, Z)`. `theorem_5_ghDist` gives a compact metric
space `Z` and a nonempty compact subset `X` with Mathlib's real-valued Gromov–Hausdorff distance.

**Definition 2.2.** The paper calls a set geodesically convex when any two of its points are
joined by a unique minimizing geodesic segment in `M`, and that segment lies in the set.
`IsMetricSegment γ x y` reads "minimizing geodesic segment" as a constant-speed path
`γ : [0, 1] → M` from `x` to `y` with `d(γ s, γ t) = |s - t| · d(x, y)`. Every minimizing
geodesic of the Riemannian metric is such a path (`TopComb.isMetricSegment_riemannianExp_smul`),
and every such path is smooth (`TopComb.IsMetricSegment.contMDiffAt`). The converse, that every
such path is a radial geodesic `t ↦ exp_x(t v)`, is not formalized; with this reading,
uniqueness is required among all metric segments in `M`, not only among those in the set. This
reading is confirmed by the author. `convexityRadius M` is the supremum in `[0, ∞]` over all `r`
such that every ball of radius `0 < s < r` is geodesically convex. The paper uses that
`ρ(M) > 0` on a closed manifold; this positivity is not formalized, and no result here needs it.
When `ρ(M) = 0` the results involving `ρ(M)` hold with the term `ρ(M)/6` equal to `0`. This
convention is confirmed by the author.

**Lemma 2.3.** The paper states the nerve lemma for paracompact spaces. `lemma_2_3` and
`lemma_2_3_functorial` assume `Z` paracompact and Hausdorff, as the paper implicitly does
(Mathlib's `ParacompactSpace` does not include the Hausdorff property; the proof uses partitions
of unity, which need a normal space). In `lemma_2_3_functorial` the index set `I` lies in the
same universe as `Z` (for example, a set of points of `Z`), as in every application in the paper.
These conventions are confirmed by the author.

**Corollary 2.4.** The paper states it for a Riemannian manifold `M` and `r < ρ(M)`.
`corollary_2_4_homotopyEquiv` and `corollary_2_4_realizationMap` assume `M` complete (the
manifolds of the paper's theorems are closed, hence complete) and `r > 0`, since `Č(M; r)` is
empty for `r ≤ 0`; `ρ(M)` takes values in `[0, ∞]`, and `r < ρ(M)` is written
`ENNReal.ofReal r < convexityRadius M`. This convention is confirmed by the author.

**Lemma 2.5.** The paper states it for homology with `ℤ/2` coefficients, which it uses
throughout. `lemma_2_5` holds for every coefficient module `N` over a ring, `ℤ/2` included.

**Theorem 7.1.** The paper states it for a compact connected manifold with sectional curvatures
at most `κ` and compact `A` with `diam A < ρ(M)`, and `diam A < 2π/(3√κ)` if `κ > 0`, with three
bounds; for `κ > 0` the bound is stated for `R(A) ∈ [0, π/(2√κ)]`. The existence of the
circumcenter is `TopComb.exists_isCircumcenter`. Theorem 7.1 is proved in the following weaker
forms, for `M` compact (the hypothesis `CompactSpace M`) and `n = finrank ℝ E`; they are the
forms Lemma 7.3 uses:

* for sectional curvature at most `0`, `2 (n + 1) R(A)² ≤ n diam(A)²` (`dekster_jung_nonpos`),
  under `diam A < ρ(M)`, which is the printed `κ = 0` bound `diam A ≥ 2 R(A) √((n+1)/(2n))`
  (`dekster_jung_nonpos_sqrt`, for `n ≥ 1`); for `κ < 0` it is weaker than the printed `sinh⁻¹`
  bound;
* for sectional curvature at most `κ` with `κ > 0`, the chord form
  `2 (n + 1) sin²(√κ R(A)) ≤ n κ diam(A)²` (`dekster_jung_pos`), under the hypotheses
  `ENNReal.ofReal (diam A) < convexityRadius M` (`diam A < ρ(M)`) and
  `circumradius A ≤ π / (2 * √κ)` (`R(A) ≤ π/(2√κ)`): it keeps the printed hypothesis
  `R(A) ∈ [0, π/(2√κ)]` and drops `diam A < 2π/(3√κ)`. The printed bound
  `diam A ≥ (2/√κ) sin⁻¹(√((n+1)/(2n)) sin(√κ R(A)))` implies it by `sin x ≤ x`.

These versions are confirmed by the author.

**Definition 7.2.** The paper defines `α(n, κ)` for `n ≥ 1`; `jungAlpha n κ` is defined for every
`n : ℕ` by the printed formulas, and for `n = 0` the division by `0` gives `α(0, κ) = 0` in Lean.
The remarks are proved for `n ≥ 1`. `jungScale κ ρ` is `τ` with values in `[0, ∞]`, and "`r < τ`"
is `ENNReal.ofReal r < τ`. This convention is confirmed by the author.

**Lemma 7.3.** `lemma_7_3` assumes `M` compact and nonempty and holds for every `n`, as stated
(for `n = 0` both sides are trivial).

**Lemma 7.4.** `lemma_7_4` assumes `n ≥ 1`, as the paper implicitly does, so that `α(n, κ) > 0`
and `r/(2α)` is defined as in the paper. This convention is confirmed by the author.

**Example 7.5.** `example_7_5` is stated with the conventions of Theorem 4: nonempty
`X, Y ⊆ Tⁿ`, real distances, and `n ≥ 1`, as the paper implicitly does (`α(n, κ)` is defined for
`n ≥ 1`); `TopComb.FlatTorus.convexityRadius_eq` also assumes `n ≥ 1` (for `n = 0` the torus is a
point and `ρ(T⁰) = ∞`). These are the conventions of Theorem 4, confirmed by the author.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| `H_k` of a proper open subset vanishes for `k ≥ n` | `TopComb.isZero_singularHomology_opens_of_ne_univ` | [`Manifold/OpenSubset.lean`](../../lib/TopComb/Manifold/OpenSubset.lean) |
| Lemma 2.1 for pseudometric spaces | `TopComb.exists_cech_interleaving_of_correspondenceEGHDist_lt` | [`GromovHausdorff/CechInterleaving.lean`](../../lib/TopComb/GromovHausdorff/CechInterleaving.lean) |
| `d_GH ≤ d_H` for isometric embeddings | `TopComb.correspondenceEGHDist_le_hausdorffEDist_range` | [`GromovHausdorff/Hausdorff.lean`](../../lib/TopComb/GromovHausdorff/Hausdorff.lean) |
| `d_H(conv X, conv Y) ≤ d_H(X, Y)` in normed spaces | `TopComb.hausdorffEDist_convexHull_le` | [`GromovHausdorff/ConvexHull.lean`](../../lib/TopComb/GromovHausdorff/ConvexHull.lean) |
| The projections of Hatcher's homotopy colimit `ΔZ` to `Z` and to `\|N(U)\|` are homotopy equivalences | `TopComb.Nerve.exists_homotopyEquiv_projSpace`, `TopComb.Nerve.exists_homotopyEquiv_projRealization` | [`Nerve/HomotopyNerveMap.lean`](../../lib/TopComb/Nerve/HomotopyNerveMap.lean) |
| Functorial nerve lemma for paracompact normal spaces | `TopComb.Nerve.exists_homotopyEquiv_realizationMap_nerve` | [`Nerve/Functorial.lean`](../../lib/TopComb/Nerve/Functorial.lean) |
| Corollary 2.4 for any pseudometric space whose balls of radius `r` and `r'` form good covers | `TopComb.Nerve.nonempty_homotopyEquiv_cechComplex`, `TopComb.Nerve.exists_homotopyEquiv_realizationMap_cechComplex` | [`Nerve/CechHomotopy.lean`](../../lib/TopComb/Nerve/CechHomotopy.lean) |
| nonempty bounded geodesically convex sets in a complete Riemannian manifold are contractible | `TopComb.GeodesicallyConvex.contractibleSpace` | [`Riemannian/ConvexContractible.lean`](../../lib/TopComb/Riemannian/ConvexContractible.lean) |
| finite intersections of geodesically convex sets are geodesically convex | `TopComb.GeodesicallyConvex.biInter` | [`Riemannian/Convexity.lean`](../../lib/TopComb/Riemannian/Convexity.lean) |
| `VR(X; r) = Č(X; r/2)` on circles of any circumference | `TopComb.AddCircle.vietorisRipsComplex_eq_cechComplex` | [`Circle/Arcs.lean`](../../lib/TopComb/Circle/Arcs.lean) |
| Jung's theorem in a finite-dimensional inner product space, and uniqueness of its circumcenters | `TopComb.Jung.euclidean_jung`, `TopComb.Jung.isCircumcenter_unique` | [`Riemannian/Jung/Euclidean.lean`](../../lib/TopComb/Riemannian/Jung/Euclidean.lean) |
| a ball with unique minimizers and no conjugate points is a normal ball | `TopComb.Jung.isNormalDomain_ball_of_unique` | [`Riemannian/Jung/NormalBall.lean`](../../lib/TopComb/Riemannian/Jung/NormalBall.lean) |
| the first variation inequality and the circumcenter condition on a Riemannian manifold | `TopComb.Jung.eventually_dist_riemannianExp_smul_lt`, `TopComb.Jung.zero_mem_convexHull_of_isCircumcenter` | [`Riemannian/Jung/FirstVariation.lean`](../../lib/TopComb/Riemannian/Jung/FirstVariation.lean) |
| hinge comparison through a normal domain | `TopComb.Jung.norm_sub_le_of_hinge` | [`Riemannian/Jung/Hinge.lean`](../../lib/TopComb/Riemannian/Jung/Hinge.lean) |
| on the flat torus, metric segments of length `< π` are unique, and balls of radius `≤ π/2` are geodesically convex | `TopComb.FlatTorus.eq_of_isMetricSegment`, `TopComb.FlatTorus.geodesicallyConvex_ball` | [`Riemannian/FlatTorus.lean`](../../lib/TopComb/Riemannian/FlatTorus.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/GromovHausdorff/` (`Hausdorff.lean`, `ConvexHull.lean`, `CechInterleaving.lean`):
  `d_GH ≤ d_H`, Hausdorff distance of convex hulls, and the Čech interleaving of Lemma 2.1;
* `TopComb/Manifold/OpenSubset.lean`: vanishing homology of proper open subsets of manifolds,
  from TauCeti's `TauCeti.isZero_singularHomology_of_forall_not_isCompact_connectedComponent`;
* `TopComb/Circle/` (`Arcs.lean`, `Homology.lean`): arcs, contractible intersections of balls, and
  `H₁` of the circle and of its proper open subsets, from TauCeti's
  `Circle.singularHomologyOneIso`;
* `TopComb/Nerve/` (`TwoOutOfThree.lean`, `HomotopyNerveMap.lean`, `Functorial.lean`,
  `CechHomotopy.lean`): the functorial nerve lemma and Čech complexes of good ball covers, from
  Hatcher's homotopy colimit;
* vendored code: Hatcher's homotopy nerve theorem
  `PaperLib.AlgebraicTopology.SimplicialComplex.{NerveHomotopyColimit,HomotopyNerve}` with its
  import closure (seven modules);
* `TopComb/Riemannian/` (`Convexity.lean`, `ConvexContractible.lean`): geodesic convexity, the
  convexity radius, and contractibility of convex sets, from TauCeti's Riemannian exponential map
  (`TauCeti.riemannianExp`) and normal neighbourhoods;
* `TopComb/GromovHausdorff/FillingRadius.lean`: the Kuratowski embedding into `ℓ^∞(M)` and the
  filling radius;
* `TopComb/Manifold/FundamentalClassModTwo.lean`: `H_n(M; ℤ/2) ≅ ℤ/2`, from TauCeti's local
  homology of manifolds;
* `TopComb/Riemannian/Jung/` (`Circumradius.lean`, `Euclidean.lean`, `Rauch.lean`,
  `NormalBall.lean`, `FirstVariation.lean`, `Hinge.lean`, `SphereModel.lean`, `Dekster.lean`,
  `DeksterPos.lean`): circumcenters, the Euclidean Jung theorem, the Rauch bounds for the
  exponential map, the hinge comparison and Dekster's theorem, from TauCeti's Rauch comparison
  theorem;
* `TopComb/Riemannian/FlatTorus.lean`: the flat torus as a closed Riemannian manifold, its
  distance, convexity radius and curvature, from TauCeti's quotient manifolds by discrete
  submodules, descended metrics, local Riemannian isometries (curvature and the exponential map)
  and minimizing geodesics;
* vendored code: `PaperLib.Topology.MetricSpace.Correspondence` and
  `PaperLib.AlgebraicTopology.SimplicialComplex.{MetricComplex,NerveTheorem}` in `lib/Vendor/`,
  with the Vietoris–Rips interleavings of Lemmas 4.1 and 4.3, contiguity in singular homology
  and the natural homological nerve theorem for good open covers, copied verbatim from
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
of this package through Lean's kernel with `leanchecker`. It also runs the library's audits
[`Audit/GromovHausdorff.lean`](../../lib/Audit/GromovHausdorff.lean),
[`Audit/NerveFunctorial.lean`](../../lib/Audit/NerveFunctorial.lean),
[`Audit/Riemannian.lean`](../../lib/Audit/Riemannian.lean) and
[`Audit/FlatTorus.lean`](../../lib/Audit/FlatTorus.lean), which check the library results used,
and replays the library modules listed under "Dependencies" and the vendored PaperLib modules
they import, one module per process ([`KernelReplay.lean`](KernelReplay.lean)).
[`verification.log`](verification.log) is the output of a run.

## Layout

```
HausdorffGH.lean                  root module; to use the package, import HausdorffGH
HausdorffGH/Ratio.lean            Theorem 5, Remark 8.1
HausdorffGH/Circle.lean           Lemma 4.4, Theorem 2
HausdorffGH/Interleaving.lean     Lemmas 2.1, 4.1, 4.3, Remark 4.2
HausdorffGH/Manifold.lean         Lemma 2.5
HausdorffGH/NerveLemma.lean       Lemma 2.3
HausdorffGH/CechHomotopy.lean     Corollary 2.4 (homotopy form)
HausdorffGH/Codistortion.lean     the Kalton–Ostrovskii formula of Section 9
HausdorffGH/Riemannian.lean       Corollary 2.4, Theorem 1, Remark 5.2, Corollary 5.3
HausdorffGH/FillingRadius.lean    Theorem 3
HausdorffGH/Jung.lean             Definition 7.2, Lemmas 7.3, 7.4, Theorem 4
HausdorffGH/FlatTorus.lean        Example 7.5
Audit.lean                        statements and axiom checks
KernelReplay.lean                 kernel replay of one module, used by scripts/verify.sh
scripts/verify.sh                 verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). For the provenance of the vendored
PaperLib modules see [`../../lib/Vendor/PaperLib/NOTICE`](../../lib/Vendor/PaperLib/NOTICE). The
Lean code was written by AI coding agents under the direction of Florian Frick. Its correctness
is checked by machine (build, axiom audit, kernel replay); the correspondence of the Lean
statements with the paper is described above.
