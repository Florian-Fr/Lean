# Metric reconstruction via optimal transport

> M. Adamaszek, H. Adams, F. Frick, *Metric reconstruction via optimal transport*, SIAM J. Appl.
> Algebra Geom. 2 (2018), [arXiv:1706.04876](https://arxiv.org/abs/1706.04876).

The formalization covers Section 3 (Lemmas 3.6, 3.7, 3.9, Remark 3.8, the thickening properties of
Vietoris–Rips and Čech thickenings and the conventions for scale `0`), Remark 4.3 (with an
additional hypothesis for the homotopy equivalence, see "Differences from the paper"), Remark 5.1,
Lemma 5.2, Proposition 5.3 for scales `0 < r ≤ π/2` (geodesic metric) and `0 < r ≤ √2` (Euclidean
metric), and for the circle `S¹` in all three clauses, Theorem 5.4 for `n = 1` (see "Differences
from the paper") with Remark 5.5, Section 6 apart from the corollaries that rest on cited theorems
(Propositions 6.1–6.3, 6.6, Corollaries 6.4, 6.10, Remarks 6.5, 6.7), Main Theorem (1)–(3), Lemma
A.1, Remark A.2, the inequality `≤` of Lemma A.3, Lemma B.1, Examples C.1, C.2, the thickening half
of Example C.3 and Theorems D.1, D.2; for Lemma A.3 an example shows that the two sides can differ
(see "Differences from the paper"). Proposition 6.3 and Corollary 6.4 are stated for complexes
containing all short edges, which covers the Vietoris–Rips and Čech complexes (see "Differences
from the paper"). The remaining results are listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in
`MetricReconstruction`. [`formalization.yaml`](formalization.yaml) records the same information in
machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Main Theorem (1) | `main_theorem_1_lt`, `main_theorem_1_le` | [`Basic.lean`](MetricReconstruction/Basic.lean) |
| Main Theorem (2) | `main_theorem_2_lt`, `main_theorem_2_le` | [`LocallyFinite.lean`](MetricReconstruction/LocallyFinite.lean) |
| Main Theorem (3) | `main_theorem_3_lt`, `main_theorem_3_le` | [`Nerve.lean`](MetricReconstruction/Nerve.lean) |
| Section 3, `VR^m_<(X; 0) = ∅`, `VR^m_≤(X; 0) = X` | `vietorisRipsLt_zero_isEmpty`, `vietorisRipsLeZeroIsometryEquiv` | [`Basic.lean`](MetricReconstruction/Basic.lean) |
| Lemma 3.6 | `lemma_3_6` | [`Basic.lean`](MetricReconstruction/Basic.lean) |
| Section 3, `VR^m(X; r)` is an `r`-thickening | `isRThickening_vietorisRipsLt`, `isRThickening_vietorisRipsLe` | [`Basic.lean`](MetricReconstruction/Basic.lean) |
| Section 3, `Č^m(X; r)` is a `2r`-thickening | `isRThickening_cechLt`, `isRThickening_cechLe` | [`Basic.lean`](MetricReconstruction/Basic.lean) |
| Section 3, induced maps of `VR^m_≤` | `image_mem_vietorisRipsLe` | [`Basic.lean`](MetricReconstruction/Basic.lean) |
| Lemma 3.7 | `lemma_3_7` | [`Basic.lean`](MetricReconstruction/Basic.lean) |
| Remark 3.8 | `remark_3_8` | [`Examples.lean`](MetricReconstruction/Examples.lean) |
| Lemma 3.9 | `lemma_3_9`, `lemma_3_9_dist_le` | [`Basic.lean`](MetricReconstruction/Basic.lean) |
| Remark 4.3, continuity of the Karcher mean map | `remark_4_3_continuous` | [`Frechet.lean`](MetricReconstruction/Frechet.lean) |
| Remark 4.3, homotopy equivalence | `remark_4_3_le`, `remark_4_3_lt` | [`Frechet.lean`](MetricReconstruction/Frechet.lean) |
| Remark 5.1 | `remark_5_1` | [`Examples.lean`](MetricReconstruction/Examples.lean) |
| Lemma 5.2 | `lemma_5_2` | [`Euclidean.lean`](MetricReconstruction/Euclidean.lean) |
| Section 5, Lipschitz maps to `ℝⁿ` | `lemma_5_2_lipschitzWith` | [`Euclidean.lean`](MetricReconstruction/Euclidean.lean) |
| Proposition 5.3, `0 < r ≤ π/2` | `proposition_5_3_le`, `proposition_5_3_lt` | [`Spheres.lean`](MetricReconstruction/Spheres.lean) |
| Proposition 5.3, Euclidean metric, `0 < r ≤ √2` | `proposition_5_3_chordal_le`, `proposition_5_3_chordal_lt` | [`Spheres.lean`](MetricReconstruction/Spheres.lean) |
| Proposition 5.3 for `S¹`, first two clauses | `proposition_5_3_circle_le`, `proposition_5_3_circle_lt` | [`Circle.lean`](MetricReconstruction/Circle.lean) |
| Proposition 5.3 for `S¹`, third clause | `proposition_5_3_circle_critical` | [`Circle.lean`](MetricReconstruction/Circle.lean) |
| Proposition 5.3 for `S¹`, Euclidean metric | `proposition_5_3_circle_chordal_le`, `proposition_5_3_circle_chordal_lt`, `proposition_5_3_circle_chordal_critical` | [`Circle.lean`](MetricReconstruction/Circle.lean) |
| Theorem 5.4 for `n = 1`, `VR^m_≤(S¹; r_1) ≃ S³` | `theorem_5_4_circle`, `theorem_5_4_circle_chordal` | [`Theorem54.lean`](MetricReconstruction/Theorem54.lean) |
| Theorem 5.4 for `n = 1`, `VR^m_≤(S¹; r_1) ≃ Σ² SO(2)/A_3` | `theorem_5_4_circle_join`, `theorem_5_4_circle_chordal_join` | [`Theorem54.lean`](MetricReconstruction/Theorem54.lean) |
| Remark 5.5, `SO(2)/A_3 ≅ S¹` | `orbitSpaceHomeomorph`, `remark_5_5_orbitSpace` | [`Theorem54.lean`](MetricReconstruction/Theorem54.lean) |
| Remark 5.5, `S¹ ∗ S¹ ≅ S³` | `remark_5_5_join`, `TopComb.QuotientJoin.sphereHomeomorph` | [`Theorem54.lean`](MetricReconstruction/Theorem54.lean), [`SphereJoin.lean`](../../lib/TopComb/Spaces/SphereJoin.lean) |
| Remark 5.5, `VR^m_≤(S¹; r_1) ≃ S³` | `theorem_5_4_circle`, `theorem_5_4_circle_chordal` | [`Theorem54.lean`](MetricReconstruction/Theorem54.lean) |
| Section 6, the bijection `K → K^m` | `realization_bijective` | [`Realization.lean`](MetricReconstruction/Realization.lean) |
| Proposition 6.1 | `proposition_6_1` | [`Realization.lean`](MetricReconstruction/Realization.lean) |
| Proposition 6.2 | `proposition_6_2` | [`Realization.lean`](MetricReconstruction/Realization.lean) |
| Proposition 6.3 | `proposition_6_3` | [`LocallyFinite.lean`](MetricReconstruction/LocallyFinite.lean) |
| Corollary 6.4 | `corollary_6_4` | [`LocallyFinite.lean`](MetricReconstruction/LocallyFinite.lean) |
| Remark 6.5, stars and their nerve | `iInter_vertexStar`, `vertexStar_nonempty_iff`, `nerve_vertexStar`, `contractibleSpace_vertexStar`, `remark_6_5` | [`Nerve.lean`](MetricReconstruction/Nerve.lean) |
| Proposition 6.6 | `proposition_6_6` | [`Nerve.lean`](MetricReconstruction/Nerve.lean) |
| Remark 6.7 | `remark_6_7` | [`Nerve.lean`](MetricReconstruction/Nerve.lean) |
| Corollary 6.10 | `corollary_6_10_vietorisRipsLt`, `corollary_6_10_vietorisRipsLe`, `corollary_6_10_cechLt`, `corollary_6_10_cechLe` | [`Persistence.lean`](MetricReconstruction/Persistence.lean) |
| Lemma A.1 | `lemma_A_1_vietorisRipsLe`, `lemma_A_1_vietorisRipsLt`, `lemma_A_1_cechLe`, `lemma_A_1_cechLt` | [`GromovHausdorff.lean`](MetricReconstruction/GromovHausdorff.lean) |
| Remark A.2 | `remark_A_2_le`, `remark_A_2_lt` | [`GromovHausdorff.lean`](MetricReconstruction/GromovHausdorff.lean) |
| Lemma A.3, the inequality `≤` | `lemma_A_3_le` | [`GromovHausdorff.lean`](MetricReconstruction/GromovHausdorff.lean) |
| Lemma B.1 | `lemma_B_1_vietorisRipsLt`, `lemma_B_1_vietorisRipsLe`, `lemma_B_1_cechLt`, `lemma_B_1_cechLe` | [`Crushing.lean`](MetricReconstruction/Crushing.lean) |
| Example C.1 | `exampleC1Crushing_boundedSpeed`, `example_C_1` | [`CrushingExamples.lean`](MetricReconstruction/CrushingExamples.lean) |
| Example C.2 | `exampleC2Crushing_boundedSpeed`, `example_C_2` | [`CrushingExamples.lean`](MetricReconstruction/CrushingExamples.lean) |
| Example C.3, `VR^m_≤(S¹; 1/3) ≃ S³` (see "Definitions") | `theorem_5_4_circle` | [`Theorem54.lean`](MetricReconstruction/Theorem54.lean) |
| Examples C.1, C.2, the thickenings of two points at distance `1` | `twoPoint_homeomorph`, `twoPoint_contractibleSpace` | [`CrushingExamples.lean`](MetricReconstruction/CrushingExamples.lean) |
| Section D, the skeleta `S_n(K^m)` are closed | `isClosed_skeleton` | [`Completeness.lean`](MetricReconstruction/Completeness.lean) |
| Theorem D.1 | `theorem_D_1` | [`Completeness.lean`](MetricReconstruction/Completeness.lean) |
| Theorem D.2 | `theorem_D_2` | [`Completeness.lean`](MetricReconstruction/Completeness.lean) |

**Not formalized:** Proposition 5.3 for `n ≥ 2`, `π/2 < r < r_n` and in the two clauses at `r_n`
(and the corresponding Euclidean scales), where the straight-line homotopy from `μ` to `δ_{πf(μ)}`
can leave `VR^m(S^n; r)` (three points on `S²` at mutual angle 109° with masses 0.49, 0.49, 0.02),
so that the cited step from [AM] needs additional details there; Lemma 4.1, Theorems 4.2 and 4.4 and
Main Theorem (4), which need Karcher means on Riemannian manifolds with sectional curvature bounds;
Theorem 5.4 for `n ≥ 2`, whose proof rests on the third clause of Proposition 5.3 at `r_n` for
`n ≥ 2` (`πf : VR^m_≤(S^n; r_n) ∖ W → S^n` is a homotopy equivalence), which is not formalized;
Remark 5.6, which computes the homology of `VR^m_≤(S^n; r_n)` from Theorem 5.4 for all `n` and the
homology of `SO(n+1)/A_{n+2}`; the adjunction-space description `S¹ ∪_h (D² × S¹)` in Remark
5.5, which belongs to the printed proof of Theorem 5.4; Corollaries 6.8 and 6.13, which rest on the
cited theorems of Latschev and of Chazal, de Silva and Oudot; Remarks 3.2–3.4 and 6.11 and the
paragraph on configuration spaces in Section 3, which quote results from the literature, as do the
statements on the homology of `VR_≤(X; r)` in Examples C.1 and C.2 and the statement
`VR_≤(S¹; 1/3) ≃ ⋁^𝔠 S²` in Example C.3; Conjectures 5.7, 6.9, 6.12 and 6.14, which are open.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| Definition 2.1, the 1-Wasserstein metric | `TopComb.FiniteProbability.wasserstein1` | [`Cost.lean`](../../lib/TopComb/MetricThickening/Cost.lean) |
| Definition 3.5, metric thickening `K^m` | `TopComb.ComplexThickening` | [`Complex.lean`](../../lib/TopComb/MetricThickening/Complex.lean) |
| Vietoris–Rips complexes `VR_<(X; r)`, `VR_≤(X; r)` | `TopComb.vietorisRipsLt`, `TopComb.vietorisRipsLe` | [`Complex.lean`](../../lib/TopComb/MetricThickening/Complex.lean) |
| `VR^m(X; ∞)` | `TopComb.FiniteProbability X` | [`FiniteProbability.lean`](../../lib/TopComb/MetricThickening/FiniteProbability.lean) |
| Definition 3.1, `VR^m_<(X; r)`, `VR^m_≤(X; r)` | `TopComb.ComplexThickening (TopComb.vietorisRipsLt X r)`, `TopComb.ComplexThickening (TopComb.vietorisRipsLe X r)` | [`Complex.lean`](../../lib/TopComb/MetricThickening/Complex.lean) |
| Čech complexes `Č_<(X; r)`, `Č_≤(X; r)` | `TopComb.cechLt`, `TopComb.cechLe` | [`Complex.lean`](../../lib/TopComb/MetricThickening/Complex.lean) |
| `r`-thickening | `TopComb.IsRThickening` | [`RThickening.lean`](../../lib/TopComb/GromovHausdorff/RThickening.lean) |
| `X`, `Y` of Remark A.2 | `remarkA2X`, `remarkA2Y` | [`GromovHausdorff.lean`](MetricReconstruction/GromovHausdorff.lean) |
| `X = {0, 1}`, `Y = {0, 1/3, 2/3, 1}` of the example for Lemma A.3 | `lemmaA3X`, `lemmaA3Y` | [`LemmaA3Example.lean`](MetricReconstruction/LemmaA3Example.lean) |
| Gromov–Hausdorff distance `d_GH` | `Metric.correspondenceEGHDist` | [`Correspondence.lean`](../../lib/Vendor/PaperLib/Topology/MetricSpace/Correspondence.lean) |
| the map `K^m → L^m` induced by `f : X → Y` | `TopComb.ComplexThickening.map` | [`Complex.lean`](../../lib/TopComb/MetricThickening/Complex.lean) |
| the map `K^m → ℝⁿ` induced by `f : X → ℝⁿ` | `linearExtEuclidean` | [`Euclidean.lean`](MetricReconstruction/Euclidean.lean) |
| the map `K → K^m` | `TopComb.ComplexThickening.ofRealization` | [`RealizationComplex.lean`](../../lib/TopComb/MetricThickening/RealizationComplex.lean) |
| `X`, `f` and `μ_n` of Remarks 3.8, 5.1 | `exampleSet`, `exampleFun`, `exampleSeq` | [`Examples.lean`](MetricReconstruction/Examples.lean) |
| locally finite complex | `IsLocallyFinite` | [`LocallyFinite.lean`](MetricReconstruction/LocallyFinite.lean) |
| the bijection `K ≃ K^m` | `realizationEquiv` | [`LocallyFinite.lean`](MetricReconstruction/LocallyFinite.lean) |
| `VR_<(X; r)`, `VR_≤(X; r)`, `Č_<(X; r)`, `Č_≤(X; r)` as complexes on `X` | `TopComb.vietorisRipsLtComplex`, `TopComb.vietorisRipsLeComplex`, `TopComb.cechLtComplex`, `TopComb.cechLeComplex` | [`Complex.lean`](../../lib/TopComb/MetricThickening/Complex.lean) |
| star `st(σ)` | `vertexStar` | [`Nerve.lean`](MetricReconstruction/Nerve.lean) |
| filtrations `K(−)` and `K^m(−)` | `realizationFunctor`, `thickeningFunctor` | [`Persistence.lean`](MetricReconstruction/Persistence.lean) |
| Vietoris–Rips and Čech filtrations | `vietorisRipsLtFiltration`, `vietorisRipsLeFiltration`, `cechLtFiltration`, `cechLeFiltration` | [`Persistence.lean`](MetricReconstruction/Persistence.lean) |
| Karcher mean of a law | `TauCeti.IsFrechetBarycenter 2` | [`Basic.lean`](https://github.com/TauCetiProject/TauCeti/blob/d91980bd/TauCeti/MeasureTheory/Measure/FrechetMean/Basic.lean) |
| the function `y ↦ ∫ d(y, x)² dμ(x)` | `karcherFun` | [`Frechet.lean`](MetricReconstruction/Frechet.lean) |
| `S^n` with the geodesic metric | `TopComb.Discontinuity.AngSphere` | [`AngularSphere.lean`](../../lib/TopComb/Discontinuity/AngularSphere.lean) |
| `S^n` with the Euclidean metric | `Metric.sphere (0 : E) 1` | Mathlib |
| the map `f : VR^m(S^n; r) → ℝ^{n+1}` | `sphereMean` | [`Spheres.lean`](MetricReconstruction/Spheres.lean) |
| regular triangle inscribed in `S¹` | `IsRegularTriangle` | [`Circle.lean`](MetricReconstruction/Circle.lean) |
| the set `W` for `S¹` | `circleW`, `circleWChordal` | [`Circle.lean`](MetricReconstruction/Circle.lean) |
| the spheres `S¹`, `S³` in the targets of Theorem 5.4 and Remark 5.5, unit spheres of `ℝ²`, `ℝ⁴` | `TopComb.Examples.Sphere 1`, `TopComb.Examples.Sphere 3` | [`BorsukUlam.lean`](../../lib/TopComb/BorsukUlam.lean) |
| `SO(2)`, the rotation `R_θ` | `SO2`, `rotation` | [`Theorem54.lean`](MetricReconstruction/Theorem54.lean) |
| `A_3 ≤ SO(2)` and the orbit space `SO(2)/A_3` | `A3`, `SO2ModA3` | [`Theorem54.lean`](MetricReconstruction/Theorem54.lean) |
| join `X ∗ Y` | `TopComb.QuotientJoin` | [`GeometricJoin.lean`](../../lib/TopComb/Spaces/GeometricJoin.lean) |
| crushing, bounded speed | `Crushing`, `Crushing.BoundedSpeed` | [`Crushing.lean`](MetricReconstruction/Crushing.lean) |
| `X` and the crushings of Examples C.1, C.2 | `exampleC1Set`, `exampleC1Crushing`, `exampleC2Set`, `exampleC2Crushing` | [`CrushingExamples.lean`](MetricReconstruction/CrushingExamples.lean) |
| skeleton `S_n(K^m)` | `skeleton` | [`Completeness.lean`](MetricReconstruction/Completeness.lean) |

**Metric thickenings.** A point `Σ λᵢ δ_{xᵢ}` of `K^m` is a finitely supported probability law on
`X` (`TopComb.FiniteProbability X`), and the distance of two laws is the infimum of the costs
`Σ πᵢⱼ d(xᵢ, x'ⱼ)` of their finite couplings, the formula of Section 3. On finitely supported laws
it agrees with the 1-Wasserstein metric of Definition 2.1 on Radon measures
(`TopComb.FiniteProbability.dist_eq_wassersteinEDist`). A simplicial complex with vertex set `X`
is Mathlib's `AbstractSimplicialComplex X`, whose faces are nonempty finite sets and which contains
every singleton, and its weak realization is TauCeti's `Realization`. `ComplexThickening K` is the
set of laws whose support is a face of `K`, with the restricted metric; it is defined for any
family of finite sets, so that the Vietoris–Rips and Čech complexes can be used for every real
`r`, including `VR_<(X; 0)`, which has no faces. This encoding is confirmed by the author.

**Complexes.** `vietorisRipsLt X r` and `vietorisRipsLe X r` consist of the nonempty finite sets
whose pairwise distances are `< r`, respectively `≤ r`. A nonempty finite set is a face of
`cechLt X r` when the open balls `B_X(x, r)` of its points have a common point of `X`, and of
`cechLe X r` when the closures of these balls do, as printed.

**Thickenings and `d_GH`.** "`Z` is an `r`-thickening of `X`" is encoded by an isometric
embedding `f : X → Z` such that every point of `Z` has extended distance at most `r` from the
range of `f` (`IsRThickening r f`); for `K^m` the embedding is `x ↦ δ_x`. `d_GH(X, Y)` is the
correspondence formulation `½ inf_R dis R` (`correspondenceEGHDist`, vendored from PaperLib),
defined for all metric spaces with values in `[0, ∞]`. This encoding is confirmed by the author.

**Examples.** In `exampleSet` the points `(1/n, 0)` and `(1/n, 1)` are indexed by `k = n − 1 ∈ ℕ`,
and so are the laws `μ_n = exampleSeq (n − 1)`. The function of Remarks 3.8 and 5.1 is
`exampleFun (x, y) = y / x²` (with `0 / 0 = 0`), which on `X` vanishes on the points `(x, 0)` and
takes the value `n²` at `(1/n, 1)`. In Remark 5.1 the induced map to `ℝ¹` is the integral
`Σ λᵢ f(xᵢ)` (`TopComb.FiniteProbability.linearExt`).

**Karcher means.** The Karcher mean of a law `μ` of `K^m` is a Fréchet barycenter of exponent `2` of
the associated probability measure `μ.toMeasure` (`TauCeti.IsFrechetBarycenter 2`), that is, a
minimizer of `y ↦ ∫ d(y, x)² dμ(x)` over `X`, with `X` carrying its Borel σ-algebra; for a finite
law this function is `karcherFun μ y = Σ λᵢ d(y, xᵢ)²` (`isFrechetBarycenter_two_iff`). "The Karcher
mean is well-defined and unique" is `∃! y, TauCeti.IsFrechetBarycenter 2 μ.1.toMeasure y`, and the
continuity of `g` is stated as the existence of a continuous map that sends every law to its Karcher
mean.

**Sections 5, 6 and D.** `S^n` is the unit sphere of a finite-dimensional real inner product space
`E` of positive dimension with the angle metric (`AngSphere E`; `E = ℝ^{n+1}` gives `S^n`), and `πf`
is `μ ↦ f(μ)/‖f(μ)‖`; for the Euclidean metric, a law on `Metric.sphere (0 : E) 1` is first carried
to `AngSphere E` by the identity of the sphere. A simplicial complex is locally finite when every
vertex lies in finitely many faces. "Discrete" is the discrete topology. A persistent homology
module is a filtration, as a functor from the poset of scales to `TopCat` whose maps are the
inclusions, followed by the singular homology functor in degree `i` with coefficients in an object
of any category with homology. A crushing (Hausmann) is a continuous map `F : X × [0, 1] → X` with
the properties (i), (ii) of Section B. In Examples C.1 and C.2, `S^0` is `Bool` with the discrete
topology, `ℝ²` is `EuclideanSpace ℝ (Fin 2)` and `ℝ³` with the `ℓ¹` metric is
`PiLp 1 (fun _ : Fin 3 => ℝ)`. "Without isolated points" is `(𝓝[≠] x).NeBot` for every `x`.
For the circle, `E` is two-dimensional and `r_1 = 2π/3` (Euclidean metric: `√3`). A regular
triangle is a set of three points at mutual distance `r_1`, and `W` is the set of laws of
`VR^m_≤(S¹; r_1)` whose support is a regular triangle; `VR^m_≤(S¹; r_1) ∖ W` is the subtype of the
laws not in `W`. In Theorem 5.4 for `n = 1`, `S³` is the unit sphere of `ℝ⁴`
(`TopComb.Examples.Sphere 3`). `SO(2)` is Mathlib's group of `2 × 2` real orthogonal matrices of
determinant `1`, with the topology of the entries, and `A_3` is the subgroup generated by the
rotation by `2π/3`, the rotation group of the regular triangle with vertices
`(cos (2πk/3), sin (2πk/3))`; it acts on `SO(2)` by left multiplication, and `SO(2)/A_3` is the
orbit space with the quotient topology. `Σ² M` is the join `S¹ ∗ M` (`TopComb.QuotientJoin`, the
quotient of `S¹ × M × [0, 1]`), as in the proof of Theorem 5.4, where joining with `S^n` gives the
iterated suspension. In the paragraph before Proposition 5.3 and in Example C.3 the circle has
circumference `1` and `r_1 = 1/3`; the statements use the unit circle, the same metric space scaled
by `2π`, with `r_1 = 2π/3`.

**Appendix A.** `VR^m(X; ∞)`, the thickening of the complex of all finite subsets of `X`, is the
space `TopComb.FiniteProbability X` of all finitely supported probability laws on `X`. The common
metric space `Z` of the proofs is the disjoint union `X ⊔ Y` glued along a correspondence
(`TopComb.correspondenceGlueMetric`), and the thickenings embed isometrically into the finite laws
on `Z` by push-forward.

## Differences from the paper

**Lemma 3.9.** The paper assumes that `K^m` is a metric `r`-thickening. `lemma_3_9` holds for every
simplicial complex `K` on `X`, without a bound on the diameters of the faces; the hypothesis `hH`
says that `H(μ, t) = (1 − t)μ + t f(μ)` lies in `K^m`. The estimate of its proof,
`d((1 − t)μ + tν, (1 − t')μ' + t'ν') ≤ max {d(μ, μ'), d(ν, ν')} + |t' − t| d(μ', ν')`, is
`lemma_3_9_dist_le` for all finitely supported laws. This version is confirmed by the author.

**Remark 4.3.** The remark concludes that the Karcher mean map `g : VR^m(X; r) → X` is a homotopy
equivalence when every law has a unique Karcher mean, "by the same proof as that of Theorem 4.2".
`remark_4_3_le` and `remark_4_3_lt` assume in addition that the Karcher mean of each law lies
within distance `r` (respectively `< r`) of every point of its support. This is the property that
the proof of Theorem 4.2 uses, where it holds under the hypotheses (i) and (ii) of Section 4. This
version is confirmed by the author.

**Proposition 5.3.** The paper states the proposition for `0 < r < r_n`, for `VR^m_<(S^n; r_n)` and
for `VR^m_≤(S^n; r_n) ∖ W`, with the Euclidean or the geodesic metric. For all `n`,
`proposition_5_3_le` and `proposition_5_3_lt` give the homotopy equivalence `πf`, with homotopy
inverse the Dirac embedding, for the geodesic metric and `0 < r ≤ π/2`, for both conventions;
`proposition_5_3_chordal_le` and `proposition_5_3_chordal_lt` give it for the Euclidean metric and
`0 < r ≤ √2`, the same range of angles. For `n = 1` the statements `proposition_5_3_circle_le`,
`proposition_5_3_circle_lt` and `proposition_5_3_circle_critical`, and their Euclidean versions,
give all three clauses. The remaining cases, for `n ≥ 2`, are listed under "Not formalized". For
`n ≥ 2` this restriction is confirmed by the author. The statements are for the unit sphere of any
finite-dimensional real inner product space of positive dimension, of dimension two for the
circle.

**Theorem 5.4.** The paper states the theorem for all `n ≥ 1`. `theorem_5_4_circle` and
`theorem_5_4_circle_chordal` give it for `n = 1` with the target `S³`, as Remark 5.5 evaluates it,
and `theorem_5_4_circle_join` and `theorem_5_4_circle_chordal_join` with the printed target
`Σ² SO(2)/A_3`, for the geodesic and the Euclidean metric. The cases `n ≥ 2` are listed under "Not
formalized". This restriction is confirmed by the author.

**Proposition 6.3 and Corollary 6.4.** The paper assumes that `K^m` is a metric `r`-thickening.
`proposition_6_3` and `corollary_6_4` assume in addition that, for some `ε > 0`, every two points
at distance less than `ε` lie in a common face. This holds for `VR(X; r)` and `Č(X; r)` with
`r > 0`, which gives Main Theorem (2). Without it the "if" direction does not hold:
for the complex on `ℝ` whose faces are the singletons, `K` is locally finite, `K^m` is `ℝ` and the
weak realization is discrete (`not_continuous_symm_bot_real`). The "only if" direction holds
without the additional hypothesis (`isLocallyFinite_of_continuous_symm`), and the "if" direction
without the diameter bound (`continuous_symm_of_isLocallyFinite`). This correction is confirmed by
the author.

**Remark 6.5.** The remark applies the nerve lemma to the cover by stars "whenever the nerve lemma
applies"; `remark_6_5` assumes that the stars of the vertices are open, the case of Hatcher's
Corollary 4G.3 cited there. This reading is confirmed by the author.

**Corollary 6.10.** The scales are `r > 0`, and `r ≥ 0` for `VR_≤`, where every point of `X` is a
vertex; the statement holds for singular homology with coefficients in any object of a category
with homology. This convention is confirmed by the author.

**Remark A.2.** `remark_A_2_le` and `remark_A_2_lt` assume `0 < ε < r`, as the paper implicitly
does, so that `VR^m(X; r)` is `X` and `Y` has two points. This convention is confirmed by the
author.

**Lemma A.3.** The paper states the equality `d_GH(VR^m(X; ∞), VR^m(Y; ∞)) = d_GH(X, Y)`.
`lemma_A_3_le` gives the inequality `≤` for all metric spaces. The inequality `≥` does not
hold for all pairs: for `X = {0, 1}` and `Y = {0, 1/3, 2/3, 1}` in `ℝ`, `d_GH(X, Y) = 1/3`,
while pairing each law on `X` with the laws on `Y` of the same mean gives
`d_GH(VR^m(X; ∞), VR^m(Y; ∞)) ≤ 1/4` (`lemma_A_3_example`, `lemma_A_3_example_lt`,
`not_forall_correspondenceEGHDist_le_finiteProbability`). This correction is confirmed by the
author.

**Examples C.1 and C.2.** The statements are for scales `0 ≤ r < 1` (`S^0`) and `r ≥ 1`
(contractible). This reading is confirmed by the author. For Example C.2 with the `ℓ¹` metric the
printed crushing has bounded speed `4` (`exampleC2Crushing_boundedSpeed`) rather than `2`; any
bound suffices for Lemma B.1. This correction is confirmed by the author.

**Theorem D.1.** The statement assumes that `X` is nonempty, as the paper implicitly does; the
thickening of the empty space is empty and complete. This convention is confirmed by the author.

**Theorem D.2.** The statement is for an infinite convex subset of any real normed space. The
formal proof supplies the details of the choice of the support points `y_j`.

## Beyond the paper

| Result | Lean | File |
| --- | --- | --- |
| Lemma A.1 for any complexes whose laws are within `r` of a Dirac mass | `correspondenceEGHDist_complexThickening_le` | [`GromovHausdorff.lean`](MetricReconstruction/GromovHausdorff.lean) |
| `d_GH` of two points and a shorter interval | `correspondenceEGHDist_twoPoint_interval` | [`GromovHausdorff.lean`](MetricReconstruction/GromovHausdorff.lean) |
| Lemma A.3: `d_GH(X, Y) = 1/3` and `d_GH(VR^m(X; ∞), VR^m(Y; ∞)) ≤ 1/4` for `X = {0, 1}`, `Y = {0, 1/3, 2/3, 1}` | `lemma_A_3_example`, `lemma_A_3_example_lt`, `not_forall_correspondenceEGHDist_le_finiteProbability` | [`LemmaA3Example.lean`](MetricReconstruction/LemmaA3Example.lean) |
| for maps `φ : X → W`, `ψ : Y → W` to a metric space `W` (for instance isometric embeddings), the Hausdorff distance in `VR^m(W; ∞)` of the push-forwards of `VR^m(X; ∞)` and `VR^m(Y; ∞)` equals the Hausdorff distance `d_H^W(φ(X), ψ(Y))` | `hausdorffEDist_range_map_finiteProbability` | [`CommonSpace.lean`](MetricReconstruction/CommonSpace.lean) |
| laws on `{0, 1/3, 2/3, 1}`: `W₁` is at most the area between the distribution functions and exceeds the distance of the means by at most `1/2` | `dist_cumLaw_le`, `dist_le_abs_positionMean_sub_add` | [`LemmaA3Example.lean`](MetricReconstruction/LemmaA3Example.lean) |
| Lemma B.1 for any complexes preserved by the crushing | `crushingHomotopyEquiv` | [`Crushing.lean`](MetricReconstruction/Crushing.lean) |
| Examples C.1, C.2 for any crushing of bounded speed onto two points at distance `1` | `crushing_twoPoint` | [`CrushingExamples.lean`](MetricReconstruction/CrushingExamples.lean) |
| Proposition 5.3 for complexes containing the needed simplices | `sphereHomotopyEquiv`, `sphereHomotopyEquivOfNeZero` | [`Spheres.lean`](MetricReconstruction/Spheres.lean), [`Circle.lean`](MetricReconstruction/Circle.lean) |
| retractions of the Dirac embedding with the star condition | `retractionHomotopyEquiv` | [`Basic.lean`](MetricReconstruction/Basic.lean) |
| Corollary 6.10 for any monotone family of complexes | `persistentHomologyIso` | [`Persistence.lean`](MetricReconstruction/Persistence.lean) |
| thickenings with dense high-dimensional laws are incomplete | `not_completeSpace_of_forall_exists` | [`Completeness.lean`](MetricReconstruction/Completeness.lean) |

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* `TopComb/MetricThickening/`: finitely supported probability laws with the primal 1-Wasserstein
  metric, couplings and their costs, Dirac masses, integration of bounded continuous functions
  (`TopComb.FiniteProbability.continuous_linearExt`) and convex combinations
  (`TopComb.FiniteProbability.mix`, `dist_mix_mix_le`, `dist_mix_le_abs_sub`, `continuous_mix`);
* `TopComb/MetricThickening/Complex.lean`: metric thickenings of simplicial complexes, the
  Vietoris–Rips and Čech complexes (also as simplicial complexes, `vietorisRipsLtComplex`, …),
  push-forwards along two maps (`TopComb.FiniteProbability.dist_map_map_le`), the Dirac
  embedding (`isRThickening_diracMap`), induced maps (`lipschitzWith_map`) and continuity of
  convex combinations (`continuous_mix_of_continuous`);
* `TopComb/MetricThickening/WeightMoves.lean`: moving mass `c` from `a` to `b` changes a law by at
  most `c · d(a, b)` (`TopComb.FiniteProbability.dist_le_of_weights_eq`);
* `TopComb/MetricThickening/Mass.lean`: a law keeps at least as many support points under small
  perturbations (`TopComb.FiniteProbability.isOpen_lt_card_support`);
* `TopComb/MetricThickening/RealizationComplex.lean`: the barycentric map from the weak
  realization (`continuous_ofRealization`, `isHomeomorph_ofRealization`);
* `TopComb/MetricThickening/SphereMean.lean`: the norm bound of the spherical barycenter
  (`TopComb.MetricThickening.barycenter`, equal to `sphereMean` on the thickening) and the
  support-distance estimate for its normalization in Proposition 5.3
  (`TopComb.MetricThickening.dist_normalize_barycenter_le`);
* `TopComb/MetricThickening/Barycenter.lean` and `TopComb/Discontinuity/`: the angular sphere and
  the normalized barycenter below the regular-simplex angle
  (`TopComb.MetricThickening.normalizedBarycenter`, `barycenter_ne_zero`);
* TauCeti's Fréchet barycenters (`TauCeti.IsFrechetBarycenter`,
  `isFrechetBarycenter_iff_forall_frechetPower_le`) and
  `TopComb/MetricThickening/FiniteMeasure.lean` (the measure of a finite law,
  `TopComb.FiniteProbability.toMeasure`);
* TauCeti's weak realizations: compact subsets meet finitely many open faces
  (`finite_image_support_of_isCompact`) and, for finite vertex stars, the weak topology is that of
  the barycentric coordinates (`isEmbedding_realization_coe_of_finite_vertex_stars`);
* `TopComb/GromovHausdorff/Gluing.lean`: the metric on `X ⊔ Y` glued along a correspondence and
  the common isometric embedding of two spaces at `d_GH < ε`
  (`TopComb.exists_isometry_of_correspondenceEGHDist_lt`); `TopComb/MetricThickening/Isometry.lean`:
  push-forward along an isometry is isometric (`TopComb.FiniteProbability.isometry_map`);
* `TopComb/GromovHausdorff/RThickening.lean` and `TopComb/GromovHausdorff/Hausdorff.lean`:
  `r`-thickenings and `d_GH ≤ r` (`TopComb.IsRThickening.correspondenceEGHDist_le`);
* `TopComb/MetricThickening/CircleThickening.lean`: the homotopy equivalence
  `VR^m_≤(S¹; 2π/3) ≃ S³` of the geodesic circle (`nonempty_circleCriticalHomotopyEquiv`, from
  Proposition 30 and Theorem 23 of arXiv:1907.06276, through the trigonometric moment curve and
  the Carathéodory orbitope), with `vietorisRipsLeIsometryEquiv`, `mapIsometryEquiv`
  (`TopComb/MetricThickening/Isometry.lean`) and the isometry `AngSphere.geoSphereIsometry` of the
  angular and the geodesic sphere, for Theorem 5.4;
* `TopComb/Spaces/GeometricJoin.lean`, `TopComb/Spaces/QuotientJoinTopology.lean` and
  `TopComb/Spaces/SphereJoin.lean`: the join `X ∗ Y`, homeomorphisms of joins
  (`TopComb.QuotientJoin.congr`) and `Sᵃ ∗ Sᵇ ≅ S^{a+b+1}`
  (`TopComb.QuotientJoin.sphereHomeomorph`, through the round parametrization
  `TopComb.SphereJoin.map` of `TopComb/Index/JoinMaps.lean`), for Remark 5.5;
* Mathlib's special orthogonal group (`Matrix.specialOrthogonalGroup`) and primitive cube roots
  of unity (`Complex.isPrimitiveRoot_exp`), for `SO(2)/A_3 ≅ S¹`;
* vendored code: `PaperLib.Topology.MetricSpace.Correspondence` (correspondences and `d_GH`) and
  `PaperLib.AlgebraicTopology.SimplicialComplex.HomotopyNerve` (Hatcher's nerve theorem for open
  covers of pseudometric spaces, `AbstractSimplicialComplex.nerveHomotopyEquiv_of_pseudoMetric`),
  copied verbatim from [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
  ([NOTICE](../../lib/Vendor/PaperLib/NOTICE)).

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean) (the
statement of every result and a `#print axioms` guard for each), and replays the modules of this
package through Lean's kernel with `leanchecker`. It also builds, audits
(`lib/Audit/ThickeningComplex.lean`, `lib/Audit/GromovHausdorffGluing.lean`,
`lib/Audit/ThickeningWeightMoves.lean`, `lib/Audit/SphereSmall.lean`, `lib/Audit/SphereJoin.lean`)
and replays the library modules written for this paper, `MetricThickening/Mass.lean`,
`MetricThickening/SphereMean.lean`, `MetricThickening/SphereSmall.lean` and
`Spaces/SphereJoin.lean`, with `Spaces/QuotientJoinTopology.lean` (homeomorphisms of joins).
[`verification.log`](verification.log) is the output of a run.

## Layout

```
MetricReconstruction.lean                   root module; imports the files below
MetricReconstruction/Basic.lean             Lemmas 3.6, 3.7, 3.9, thickenings, Main Theorem (1)
MetricReconstruction/Frechet.lean           Remark 4.3
MetricReconstruction/Examples.lean          Remarks 3.8, 5.1
MetricReconstruction/Euclidean.lean         Lemma 5.2 and Lipschitz maps to ℝⁿ
MetricReconstruction/Spheres.lean           Proposition 5.3 for r ≤ π/2 and the Euclidean metric
MetricReconstruction/Circle.lean            Proposition 5.3 for the circle
MetricReconstruction/Theorem54.lean         Theorem 5.4 for the circle, Remark 5.5
MetricReconstruction/Realization.lean       Propositions 6.1, 6.2
MetricReconstruction/LocallyFinite.lean     Proposition 6.3, Corollary 6.4, Main Theorem (2)
MetricReconstruction/Nerve.lean             Remarks 6.5, 6.7, Proposition 6.6, Main Theorem (3)
MetricReconstruction/Persistence.lean       Corollary 6.10
MetricReconstruction/GromovHausdorff.lean   Lemma A.1, Remark A.2, Lemma A.3 (≤)
MetricReconstruction/LemmaA3Example.lean    the example for Lemma A.3
MetricReconstruction/CommonSpace.lean       thickenings inside the thickening of a common space
MetricReconstruction/Crushing.lean          Lemma B.1
MetricReconstruction/CrushingExamples.lean  Examples C.1, C.2
MetricReconstruction/Completeness.lean      Theorems D.1, D.2
Audit.lean                                  statements and axiom checks
scripts/verify.sh                           verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
