# Metric reconstruction via optimal transport

> M. Adamaszek, H. Adams, F. Frick, *Metric reconstruction via optimal transport*, SIAM J. Appl.
> Algebra Geom. 2 (2018), [arXiv:1706.04876](https://arxiv.org/abs/1706.04876).

The formalization covers Section 3 (Lemmas 3.6, 3.7, 3.9, Remark 3.8, the thickening properties of
Vietoris–Rips and Čech thickenings and the conventions for scale `0`), Remark 4.3 (with an
additional hypothesis for the homotopy equivalence, see "Differences from the paper"), Remark 5.1,
Lemma 5.2, Proposition 5.3 and Theorem 5.4 for every `n` in both metrics (with a different proof
of Proposition 5.3, see "Differences from the paper"), Remark 5.5, the reduced homology shift
the vanishing, top degree and two-sphere case of Remark 5.6, Propositions 6.1–6.3 and 6.6,
Corollaries 6.4 and 6.10, Remarks 6.5 and 6.7, reconstruction from approximating spaces
for Corollary 6.8, and the interleaving bound
on arbitrary metric spaces and the bottleneck bound in every degree on totally bounded
spaces for both Rips conventions for Corollary 6.13, Main Theorem (1)–(3), Main Theorem (4) for
compact Riemannian manifolds and for complete ones under explicit convexity-radius and scale
bounds (see "Differences from the paper"),
Lemma A.1, Remark A.2, the inequality
`≤` of Lemma A.3, Lemma B.1, Examples C.1 and C.2 at the critical scale, both
Rips results in Example C.3, and Theorems D.1 and D.2. For Lemma A.3 an example
shows that the two sides can differ
(see "Differences from the paper"). Proposition 6.3 and Corollary 6.4 are stated for complexes
containing all short edges, which covers the Vietoris–Rips and Čech complexes (see "Differences
from the paper"). Section 4 also includes Karcher reconstruction for complete CAT(0) spaces and for complete
Riemannian manifolds under explicit sufficient scale bounds. Results that go beyond the paper,
including cases of Conjectures 6.12 and 6.14 and further computations for Remark 5.6, are listed
under "Beyond the paper". The remaining results are listed under "Not formalized".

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
| Section 4, existence of Karcher means on proper metric spaces | `exists_karcherMinimizer` | [`KarcherEnergy.lean`](MetricReconstruction/KarcherEnergy.lean) |
| Section 4, continuity and mean retraction on proper spaces | `continuous_karcherMean_of_proper`, `exists_karcher_homotopyEquiv_of_face` | [`KarcherReconstruction.lean`](MetricReconstruction/KarcherReconstruction.lean) |
| Section 4, proper CAT(0) spaces, uniqueness and reconstruction | `existsUnique_karcherMean_of_catZero`, `vietorisRipsLt_karcher_of_catZero`, `vietorisRipsLe_karcher_of_catZero`, `cechLt_karcher_of_catZero`, `cechLe_karcher_of_catZero` | [`KarcherCATZero.lean`](MetricReconstruction/KarcherCATZero.lean) |
| Section 4, complete CAT(0) spaces, 1-Lipschitz Karcher mean and reconstruction | `exists_karcherMinimizer_of_complete_catZero`, `lipschitzWith_catZeroKarcherMean`, `vietorisRipsLt_karcher_of_complete_catZero`, `vietorisRipsLe_karcher_of_complete_catZero`, `cechLt_karcher_of_complete_catZero`, `cechLe_karcher_of_complete_catZero` | [`KarcherHadamard.lean`](MetricReconstruction/KarcherHadamard.lean) |
| Section 4, radial localization on Riemannian manifolds | `mem_ball_of_karcherMinimizer_of_sectionalCurvatureLE` | [`KarcherRadial.lean`](MetricReconstruction/KarcherRadial.lean) |
| Section 4, Riemannian reconstruction under sufficient scale bounds | `existsUnique_karcherMean_riemannian`, `karcherHomotopyEquiv_riemannian_vietorisRipsLt`, `karcherHomotopyEquiv_riemannian_vietorisRipsLe`, `karcherHomotopyEquiv_riemannian_cechLt`, `karcherHomotopyEquiv_riemannian_cechLe`, `karcherHomotopyEquiv_riemannian_ballCover`, `exists_karcherReconstruction_scale` | [`KarcherRiemannian.lean`](MetricReconstruction/KarcherRiemannian.lean) |
| Section 4, strict Vietoris–Rips reconstruction below the convexity radius | `karcherHomotopyEquiv_riemannian_vietorisRipsLt_of_support_diam_lt` | [`KarcherRipsReconstruction.lean`](MetricReconstruction/KarcherRipsReconstruction.lean) |
| Section 4, closed Vietoris–Rips reconstruction below the convexity radius | `karcherHomotopyEquiv_riemannian_vietorisRipsLe_of_lt_convexityRadius` | [`KarcherPrintedRanges.lean`](MetricReconstruction/KarcherPrintedRanges.lean) |
| Section 4, Čech and ball-cover reconstruction when `3r/2 < ρ(M)` | `karcherHomotopyEquiv_riemannian_cechLt_of_half_triple_lt_convexityRadius`, `karcherHomotopyEquiv_riemannian_cechLe_of_half_triple_lt_convexityRadius`, `karcherHomotopyEquiv_riemannian_ballCover_of_half_triple_lt_convexityRadius` | [`KarcherPrintedRanges.lean`](MetricReconstruction/KarcherPrintedRanges.lean) |
| Section 4, simultaneous endpoints of the Riemannian scale bounds for Vietoris–Rips, Čech and ball covers | `karcherHomotopyEquiv_riemannian_vietorisRipsLt_of_le_convexityRadius`, `karcherHomotopyEquiv_riemannian_vietorisRipsLe_of_le_convexityRadius`, `karcherHomotopyEquiv_riemannian_cechLt_of_half_triple_le_convexityRadius`, `karcherHomotopyEquiv_riemannian_cechLe_of_half_triple_le_convexityRadius`, `karcherHomotopyEquiv_riemannian_ballCover_of_half_triple_le_convexityRadius` | [`KarcherEndpointRanges.lean`](MetricReconstruction/KarcherEndpointRanges.lean) |
| Section 4, support-ball localization and uniqueness and Čech and ball-cover reconstruction when `r√κ ≤ π/3` and `3r/2 ≤ ρ(M)` | `mem_closedBall_of_karcherMinimizer_of_mul_le_pi_div_three`, `existsUnique_karcherMean_riemannian_closedBall_of_mul_le_pi_div_three`, `karcherHomotopyEquiv_riemannian_cechLt_of_mul_le_pi_div_three`, `karcherHomotopyEquiv_riemannian_cechLe_of_mul_le_pi_div_three`, `karcherHomotopyEquiv_riemannian_ballCover_of_mul_le_pi_div_three` | [`KarcherSupportRange.lean`](MetricReconstruction/KarcherSupportRange.lean) |
| Section 4, convexity-radius bound for support-ball localization and uniqueness, Čech thickenings, and variable-radius ball covers | `mem_closedBall_of_karcherMinimizer_of_five_quarters_le_convexityRadius`, `existsUnique_karcherMean_riemannian_closedBall_of_five_quarters_le_convexityRadius`, `karcherHomotopyEquiv_riemannian_cechLt_of_five_quarters_le_convexityRadius`, `karcherHomotopyEquiv_riemannian_cechLe_of_five_quarters_le_convexityRadius`, `karcherHomotopyEquiv_riemannian_ballCover_of_five_quarters_le_convexityRadius` | [`KarcherRadialProjection.lean`](MetricReconstruction/KarcherRadialProjection.lean) |
| Section 4, the Karcher mean of a law supported in an open ball of radius at most `ρ`: the unique minimum of `P_μ` on the closed ball, attained in the open ball | `karcherMinimum_closedBall_printed` | [`KarcherPrintedMinimum.lean`](MetricReconstruction/KarcherPrintedMinimum.lean) |
| Section 4, closed-ball endpoint counterexample | `exists_karcherMinimizer_outside_closedBall_at_convexityRadius_flatTorus`, `exists_nonunique_karcherMean_cechLe_at_convexityRadius_flatTorus` | [`KarcherSupportRangeFlatTorus.lean`](MetricReconstruction/KarcherSupportRangeFlatTorus.lean) |
| Section 4 and Main Theorem (4), Rips reconstruction at both hemisphere endpoints | `exists_tendsto_openSupportBall_of_support_diam_le_hemisphereRadius`, `karcherHomotopyEquiv_riemannian_vietorisRipsLt_of_le_hemisphereRadius`, `karcherHomotopyEquiv_riemannian_vietorisRipsLe_of_le_hemisphereRadius`, `karcherHomotopyEquiv_riemannian_vietorisRipsLe_of_lt_hemisphereRadius` | [`KarcherHemisphereRips.lean`](MetricReconstruction/KarcherHemisphereRips.lean) |
| Section 4, the hemisphere range for support balls and Čech reconstruction | `karcherFun_cos_gap_of_lt_convexityRadius`, `karcherFun_sq_gap_of_lt_convexityRadius`, `existsUnique_karcherMean_riemannian_closedBall_of_lt_hemisphereRadius`, `unique_karcherMean_mem_openBall_of_le_hemisphereRadius`, `karcherHomotopyEquiv_riemannian_cechLe_of_lt_hemisphereRadius`, `karcherHomotopyEquiv_riemannian_cechLt_of_le_hemisphereRadius`, `karcherHomotopyEquiv_riemannian_ballCover_of_le_hemisphereRadius` | [`KarcherHemisphere.lean`](MetricReconstruction/KarcherHemisphere.lean) |
| Section 4, strict convexity-radius localization and reconstruction | `exists_inward_point_dist_lt_of_lt_convexityRadius`, `mem_closedBall_of_karcherMinimizer_of_lt_convexityRadius`, `existsUnique_karcherMean_riemannian_closedBall_of_lt_convexityRadius`, `karcherHomotopyEquiv_riemannian_cechLe_of_lt_convexityRadius`, `unique_karcherMean_mem_openBall_of_le_convexityRadius`, `karcherHomotopyEquiv_riemannian_cechLt_of_le_convexityRadius`, `karcherHomotopyEquiv_riemannian_ballCover_of_le_convexityRadius` | [`KarcherRadialProjection.lean`](MetricReconstruction/KarcherRadialProjection.lean) |
| Section 4, geometric bounds for compact Riemannian manifolds | `exists_pos_sectionalCurvatureLE_of_compactSpace`, `convexityRadius_pos_of_compactSpace` | [`CompactCurvature.lean`](MetricReconstruction/CompactCurvature.lean), [`CompactConvexityRadius.lean`](MetricReconstruction/CompactConvexityRadius.lean) |
| Section 4, strict Rips and Čech reconstruction at sufficiently small scales on compact Riemannian manifolds | `exists_karcherReconstruction_scale_of_compactSpace` | [`LatschevCompact.lean`](MetricReconstruction/LatschevCompact.lean) |
| Main Theorem (4) and Section 4, a uniform compact-manifold ball-cover bound and reconstruction in all four open and closed conventions | `exists_karcherBallCover_reconstruction_scale_of_compactSpace`, `exists_openClosed_karcherReconstruction_scale_of_compactSpace` | [`LatschevCompact.lean`](MetricReconstruction/LatschevCompact.lean) |
| Remark 5.1 | `remark_5_1` | [`Examples.lean`](MetricReconstruction/Examples.lean) |
| Lemma 5.2 | `lemma_5_2` | [`Euclidean.lean`](MetricReconstruction/Euclidean.lean) |
| Section 5, Lipschitz maps to `ℝⁿ` | `lemma_5_2_lipschitzWith` | [`Euclidean.lean`](MetricReconstruction/Euclidean.lean) |
| Proposition 5.3, geodesic metric, below the critical radius and open at the critical radius | `proposition_5_3_subcritical_le`, `proposition_5_3_through_critical_lt` | [`SphereReweight.lean`](MetricReconstruction/SphereReweight.lean) |
| Proposition 5.3, geodesic metric, closed at the critical radius with `W` removed | `proposition_5_3_critical` | [`SphereCritical.lean`](MetricReconstruction/SphereCritical.lean) |
| Proposition 5.3, chordal metric, all three clauses | `proposition_5_3_subcritical_chordal_le`, `proposition_5_3_through_critical_chordal_lt`, `proposition_5_3_critical_chordal` | [`SphereChordal.lean`](MetricReconstruction/SphereChordal.lean) |
| Proposition 5.3, `0 < r ≤ π/2` | `proposition_5_3_le`, `proposition_5_3_lt` | [`Spheres.lean`](MetricReconstruction/Spheres.lean) |
| Proposition 5.3, Euclidean metric, `0 < r ≤ √2` | `proposition_5_3_chordal_le`, `proposition_5_3_chordal_lt` | [`Spheres.lean`](MetricReconstruction/Spheres.lean) |
| Proposition 5.3 for `S¹`, first two clauses | `proposition_5_3_circle_le`, `proposition_5_3_circle_lt` | [`Circle.lean`](MetricReconstruction/Circle.lean) |
| Proposition 5.3 for `S¹`, third clause | `proposition_5_3_circle_critical` | [`Circle.lean`](MetricReconstruction/Circle.lean) |
| Proposition 5.3 for `S¹`, Euclidean metric | `proposition_5_3_circle_chordal_le`, `proposition_5_3_circle_chordal_lt`, `proposition_5_3_circle_chordal_critical` | [`Circle.lean`](MetricReconstruction/Circle.lean) |
| Theorem 5.4, `VR^m_≤(S^n; r_n) ≃ Σ^{n+1}(SO(n+1)/A_{n+2})`, both metrics | `theorem_5_4_geodesic`, `theorem_5_4_chordal` | [`Theorem54General.lean`](MetricReconstruction/Theorem54General.lean) |
| Theorem 5.4 for `n = 1`, `VR^m_≤(S¹; r_1) ≃ S³` | `theorem_5_4_circle`, `theorem_5_4_circle_chordal` | [`Theorem54.lean`](MetricReconstruction/Theorem54.lean) |
| Theorem 5.4 for `n = 1`, `VR^m_≤(S¹; r_1) ≃ Σ² SO(2)/A_3` | `theorem_5_4_circle_join`, `theorem_5_4_circle_chordal_join` | [`Theorem54.lean`](MetricReconstruction/Theorem54.lean) |
| Remark 5.5, `SO(2)/A_3 ≅ S¹` | `orbitSpaceHomeomorph`, `remark_5_5_orbitSpace` | [`Theorem54.lean`](MetricReconstruction/Theorem54.lean) |
| Remark 5.5, `S¹ ∗ S¹ ≅ S³` | `remark_5_5_join`, `TopComb.QuotientJoin.sphereHomeomorph` | [`Theorem54.lean`](MetricReconstruction/Theorem54.lean), [`SphereJoin.lean`](../../lib/TopComb/Spaces/SphereJoin.lean) |
| Remark 5.5, `VR^m_≤(S¹; r_1) ≃ S³` | `theorem_5_4_circle`, `theorem_5_4_circle_chordal` | [`Theorem54.lean`](MetricReconstruction/Theorem54.lean) |
| Remark 5.5, the adjunction model `S¹ ∪_h (D² × S¹)` with `h(x,y) = x` | `circleProjectionAttachmentHomeomorph`, `remark_5_5_circleProjectionAttachment` | [`CircleAdjunction.lean`](MetricReconstruction/CircleAdjunction.lean) |
| Remark 5.6, `H₁(SU(2)/2T; ℤ) ≅ ℤ/3` for the binary tetrahedral subgroup `2T` | `commutator_binaryTetrahedralSubgroup`, `binaryTetrahedralFirstHomologyAddEquiv` | [`TetrahedralAbelianization.lean`](MetricReconstruction/TetrahedralAbelianization.lean), [`TetrahedralFirstHomology.lean`](MetricReconstruction/TetrahedralFirstHomology.lean) |
| Remark 5.6, `SO(3)/A₄ ≅ SU(2)/2T` as spaces and `H₁(SO(3)/A₄; ℤ) ≅ ℤ/3` | `tetrahedralSpaceHomeomorph`, `tetrahedralRotationQuotientFirstHomologyAddEquiv` | [`TetrahedralQuotient.lean`](MetricReconstruction/TetrahedralQuotient.lean) |
| Remark 5.6, reduced homology shift by `n + 1` and vanishing through degree `n + 1` in both metrics | `criticalGeodesicSphereReducedHomologyShiftIso`, `criticalChordalSphereReducedHomologyShiftIso`, `isZero_criticalGeodesicSphereReducedHomology`, `isZero_criticalChordalSphereReducedHomology` | [`JoinSphereHomology.lean`](MetricReconstruction/JoinSphereHomology.lean) |
| Remark 5.6, `H₄ ≅ ℤ/3` for the critical two-sphere thickening in both metrics | `criticalGeodesicTwoSphereFourthHomologyAddEquiv`, `criticalChordalTwoSphereFourthHomologyAddEquiv` | [`JoinSphereHomology.lean`](MetricReconstruction/JoinSphereHomology.lean) |
| Remark 5.6, `H₆ ≅ ℤ` for the critical two-sphere thickening in both metrics | `criticalGeodesicTwoSphereSixthHomologyLinearEquiv`, `criticalChordalTwoSphereSixthHomologyLinearEquiv` | [`TetrahedralHomology.lean`](MetricReconstruction/TetrahedralHomology.lean) |
| Remark 5.6, vanishing in degree five and above degree six for the critical two-sphere thickening | `isZero_criticalGeodesicTwoSphereFifthHomology`, `isZero_criticalChordalTwoSphereFifthHomology`, `isZero_criticalGeodesicTwoSphereHomology_of_six_lt`, `isZero_criticalChordalTwoSphereHomology_of_six_lt` | [`TetrahedralHomology.lean`](MetricReconstruction/TetrahedralHomology.lean) |
| Remark 5.6, integral homology vanishing above the dimension bound for every `n` | `isZero_rotationQuotientHomology_of_dim_lt`, `isZero_criticalGeodesicSphereHomology_of_dim_lt`, `isZero_criticalChordalSphereHomology_of_dim_lt` | [`RotationQuotientHomology.lean`](MetricReconstruction/RotationQuotientHomology.lean) |
| Remark 5.6, the top integral homology of the quotient and its shift for `n ≥ 1` are `ℤ` | `rotationQuotientTopHomologyLinearEquiv`, `criticalGeodesicSphereTopHomologyLinearEquiv`, `criticalChordalSphereTopHomologyLinearEquiv` | [`RotationQuotientTopHomology.lean`](MetricReconstruction/RotationQuotientTopHomology.lean) |
| Section 6, the bijection `K → K^m` | `realization_bijective` | [`Realization.lean`](MetricReconstruction/Realization.lean) |
| Proposition 6.1 | `proposition_6_1` | [`Realization.lean`](MetricReconstruction/Realization.lean) |
| Proposition 6.2 | `proposition_6_2` | [`Realization.lean`](MetricReconstruction/Realization.lean) |
| Proposition 6.3 | `proposition_6_3` | [`LocallyFinite.lean`](MetricReconstruction/LocallyFinite.lean) |
| Corollary 6.4 | `corollary_6_4` | [`LocallyFinite.lean`](MetricReconstruction/LocallyFinite.lean) |
| Remark 6.5, stars and their nerve | `iInter_vertexStar`, `vertexStar_nonempty_iff`, `nerve_vertexStar`, `contractibleSpace_vertexStar`, `remark_6_5` | [`Nerve.lean`](MetricReconstruction/Nerve.lean) |
| Proposition 6.6 | `proposition_6_6` | [`Nerve.lean`](MetricReconstruction/Nerve.lean) |
| Remark 6.7 | `remark_6_7` | [`Nerve.lean`](MetricReconstruction/Nerve.lean) |
| Corollary 6.8, finite target, open and closed Rips thickenings | `finiteTarget_vietorisRips_thickening_reconstruction` | [`DiscreteReconstruction.lean`](MetricReconstruction/DiscreteReconstruction.lean) |
| Corollary 6.8, an enclosing-radius estimate and a common neighbor for Rips faces under small distortion | `exists_small_circumcenter`, `exists_common_rips_neighbor_of_small_distortion` | [`LatschevSpecialCase.lean`](MetricReconstruction/LatschevSpecialCase.lean) |
| Corollary 6.8, nested face centers and subdivision homotopy | `exists_nested_rips_face_centers`, `ripsSubdivision_centerMap_homotopic` | [`LatschevGeometry.lean`](MetricReconstruction/LatschevGeometry.lean), [`LatschevSubdivision.lean`](MetricReconstruction/LatschevSubdivision.lean) |
| Corollary 6.8, sufficiently close finite approximants of a compact Riemannian manifold, both Rips conventions | `corollary_6_8_finiteApprox_of_ghDist`, `exists_finiteApprox_openClosedRips_reconstruction_scale` | [`LatschevFiniteScale.lean`](MetricReconstruction/LatschevFiniteScale.lean) |
| Corollary 6.8, closed ordinary Rips reconstruction with arbitrary approximants and closed metric Rips reconstruction with discrete approximants | `closedRips_realization_reconstruction`, `discreteApprox_closedRips_thickening_reconstruction` | [`LatschevGeneral.lean`](MetricReconstruction/LatschevGeneral.lean) |
| Corollary 6.8, open and closed Rips thickening reconstruction with arbitrary metric approximants | `metricApprox_openClosedRips_thickening_reconstruction`, `corollary_6_8_of_correspondenceEGHDist`, `corollary_6_8_of_ghDist`, `exists_openClosedRips_reconstruction_scale` | [`LatschevGeneralMetric.lean`](MetricReconstruction/LatschevGeneralMetric.lean) |
| Corollary 6.8, positive reconstruction scales from compactness of the Riemannian manifold | `exists_openClosedRips_reconstruction_scale_of_compactSpace`, `exists_openClosedRips_reconstruction_scale_ghDist_of_compactSpace` | [`LatschevCompact.lean`](MetricReconstruction/LatschevCompact.lean) |
| Corollary 6.8, ordinary open Rips reconstruction and open barycentric maps | `cwType_compactRiemannianSpace`, `corollary_6_8_openRealization_of_correspondenceEGHDist`, `exists_openRips_realization_reconstruction_scale_of_compactSpace`, `exists_openBarycentric_homotopyEquiv_scale_of_compactSpace` | [`LatschevOpenRealization.lean`](MetricReconstruction/LatschevOpenRealization.lean) |
| Corollary 6.8, reconstruction below the convexity and hemisphere radii | `exists_uniform_circumradius_factor_of_le_hemisphereDiameter`, `metricApprox_openClosedRips_thickening_reconstruction_of_lt_hemisphereRadius`, `corollary_6_8_of_ghDist_of_lt_hemisphereRadius`, `corollary_6_8_openRealization_of_ghDist_of_lt_hemisphereRadius` | [`LatschevHemisphere.lean`](MetricReconstruction/LatschevHemisphere.lean), [`LatschevGeneralMetric.lean`](MetricReconstruction/LatschevGeneralMetric.lean), [`LatschevOpenRealization.lean`](MetricReconstruction/LatschevOpenRealization.lean) |
| Corollary 6.8, ordinary closed Rips reconstruction below the convexity and hemisphere radii | `closedRips_realization_reconstruction_of_lt_hemisphereRadius`, `corollary_6_8_closedRealization_of_correspondenceEGHDist_of_lt_hemisphereRadius`, `corollary_6_8_closedRealization_of_ghDist_of_lt_hemisphereRadius` | [`LatschevGeneral.lean`](MetricReconstruction/LatschevGeneral.lean), [`LatschevHemisphereGeometry.lean`](MetricReconstruction/LatschevHemisphereGeometry.lean) |
| Section 6, canonical closed Rips comparison and persistent homology for sufficiently close metric approximants | `toThickening_closedRips_homotopyEquiv_of_correspondenceEGHDist_of_lt_hemisphereRadius`, `toThickening_closedRips_homotopyEquiv_of_ghDist_of_lt_hemisphereRadius`, `closedRipsRealizationPersistentHomologyIso_of_correspondenceEGHDist_of_lt_hemisphereRadius` | [`LatschevClosedComparison.lean`](MetricReconstruction/LatschevClosedComparison.lean) |
| Corollary 6.10 | `corollary_6_10_vietorisRipsLt`, `corollary_6_10_vietorisRipsLe`, `corollary_6_10_cechLt`, `corollary_6_10_cechLe` | [`Persistence.lean`](MetricReconstruction/Persistence.lean) |
| Section 6, weak equivalence and persistence at open Rips scales | `toThickening_openRips_isWeakHomotopyEquivalence`, `openRipsRealizationPersistentHomologyIso` | [`OpenRipsWeakEquivalence.lean`](MetricReconstruction/OpenRipsWeakEquivalence.lean) |
| Section 6, canonical open Rips and Čech homotopy equivalences on arbitrary metric spaces | `toThickening_openRips_homotopyEquiv`, `toThickening_openCech_homotopyEquiv` | [`OpenGeneralHomotopyEquivalence.lean`](MetricReconstruction/OpenGeneralHomotopyEquivalence.lean) |
| Section 6, open Rips and Čech homotopy equivalences on separable metric spaces | `toThickening_openRips_homotopyEquiv_of_separable`, `toThickening_openCech_homotopyEquiv_of_separable`, `toThickening_homotopyEquiv_of_open_separable_partition` | [`OpenHomotopyEquivalence.lean`](MetricReconstruction/OpenHomotopyEquivalence.lean) |
| Section 6, open Rips and Čech homotopy equivalences from fine star-finite covers | `toThickening_openRips_homotopyEquiv_of_fine_starFinite_open_covers`, `toThickening_openCech_homotopyEquiv_of_fine_starFinite_open_covers` | [`OpenHomotopyEquivalence.lean`](MetricReconstruction/OpenHomotopyEquivalence.lean) |
| Section 6, open Rips and Čech homotopy equivalences on disjoint unions of separable open subspaces | `toThickening_openRips_homotopyEquiv_of_open_separable_pieces`, `toThickening_openCech_homotopyEquiv_of_open_separable_pieces` | [`OpenSeparablePieces.lean`](MetricReconstruction/OpenSeparablePieces.lean) |
| Section 6, open Rips and Čech homotopy equivalences on nonempty complete CAT(0) spaces | `toThickening_openRips_homotopyEquiv_of_complete_catZero`, `toThickening_openCech_homotopyEquiv_of_complete_catZero` | [`CATZeroRealization.lean`](MetricReconstruction/CATZeroRealization.lean) |
| Section 6, closed Rips and Čech realizations on CAT(0) spaces | `contractibleSpace_vietorisRipsLeRealization_of_catZero`, `contractibleSpace_cechLeRealization_of_catZero`, `toThickening_closedRips_homotopyEquiv_of_complete_catZero`, `toThickening_closedCech_homotopyEquiv_of_complete_catZero` | [`CATZeroClosedRealization.lean`](MetricReconstruction/CATZeroClosedRealization.lean) |
| Section 6, comparison at open Čech scales | `toThickening_openCech_isWeakHomotopyEquivalence`, `openCechRealizationPersistentHomologyIso` | [`OpenRipsWeakEquivalence.lean`](MetricReconstruction/OpenRipsWeakEquivalence.lean) |
| Section 6, comparison for complexes whose faces lie in open sets spanning faces | `toThickening_isWeakHomotopyEquivalence_of_open_face_cover`, `locallyContractibleSpace_thickening_of_open_face_cover` | [`OpenCoverWeakEquivalence.lean`](MetricReconstruction/OpenCoverWeakEquivalence.lean) |
| Interleaving bound for Corollary 6.13, `d_I ≤ 2 d_GH` for finite spaces, closed Rips thickenings | `vietorisRipsLe_thickening_interleavingDist_le` | [`Stability.lean`](MetricReconstruction/Stability.lean) |
| Corollary 6.13, interleaving bound and q-tameness for closed Rips thickenings of totally bounded spaces | `vietorisRipsLe_thickening_interleavingDist_le_of_totallyBounded`, `vietorisRipsLe_thickening_interleavingDist_le_ghDist`, `finiteDimensional_range_vietorisRipsLe_thickening_map` | [`ThickeningStability.lean`](MetricReconstruction/ThickeningStability.lean) |
| Corollaries 6.10 and 6.13, zero interleaving distance between closed Rips realizations and thickenings and stability on arbitrary metric spaces | `vietorisRipsLe_realization_thickening_interleavingDist_eq_zero`, `vietorisRipsLe_thickening_interleavingDist_le_of_metricSpace` | [`RipsRealizationInterleaving.lean`](MetricReconstruction/RipsRealizationInterleaving.lean) |
| Section 6, persistence stability of both Čech conventions on arbitrary metric spaces | `cechLt_thickening_interleavingDist_le`, `cechLe_thickening_interleavingDist_le`, `cechLt_realization_interleavingDist_le`, `cechLe_realization_interleavingDist_le`, `cechLt_realization_thickening_interleavingDist_eq_zero`, `cechLe_realization_thickening_interleavingDist_eq_zero` | [`CechBallInterleaving.lean`](MetricReconstruction/CechBallInterleaving.lean), [`CechWeakInterleaving.lean`](MetricReconstruction/CechWeakInterleaving.lean) |
| Section 6, q-tameness and bottleneck stability for both Čech conventions on totally bounded spaces | `isQTame_cechLt_realization`, `isQTame_cechLe_realization`, `isQTame_cechLt_thickening`, `isQTame_cechLe_thickening`, `cechLt_realization_bottleneckDistance_le`, `cechLe_realization_bottleneckDistance_le`, `cechLt_thickening_bottleneckDistance_le`, `cechLe_thickening_bottleneckDistance_le` | [`CechTamePersistence.lean`](MetricReconstruction/CechTamePersistence.lean) |
| Corollary 6.13, arbitrary metric spaces and open Rips thickenings | `vietorisRipsLtLe_thickening_interleavingDist_eq_zero`, `finiteDimensional_range_vietorisRipsLt_thickening_map`, `vietorisRipsLt_thickening_interleavingDist_le_of_metricSpace` | [`RipsOpenClosedInterleaving.lean`](MetricReconstruction/RipsOpenClosedInterleaving.lean) |
| Corollary 6.13, q-tame rectangle counts and the interleaving box inequality | `IsQTamePersistenceModule.fourCorner`, `persistenceRectangleCount_add_birth`, `persistenceRectangleCount_add_death`, `persistenceRectangleCount_le_of_interleaving`, `closedRipsThickeningPersistence_rectangleCount_le` | [`PersistenceTameDiagram.lean`](MetricReconstruction/PersistenceTameDiagram.lean), [`PersistenceTameDiagramBox.lean`](MetricReconstruction/PersistenceTameDiagramBox.lean), [`RipsTamePersistence.lean`](MetricReconstruction/RipsTamePersistence.lean) |
| Corollary 6.13, finite barcode approximations of positive-degree Rips persistence on totally bounded spaces | `closedRipsThickeningPersistence_exists_interleaving_finiteBarcode`, `openRipsThickeningPersistence_exists_interleaving_finiteBarcode`, `closedRipsThickeningPersistence_finite_approximants_bottleneckDistance_le`, `openRipsThickeningPersistence_finite_approximants_bottleneckDistance_le` | [`RipsTamePersistence.lean`](MetricReconstruction/RipsTamePersistence.lean), [`PersistenceTameDiagramApproximation.lean`](MetricReconstruction/PersistenceTameDiagramApproximation.lean) |
| Corollary 6.13, finite critical-scale indexing and interval decomposition | `vietorisRipsLe_persistentHomologyIso_finiteIndex`, `finitePersistence_existsBarcode` | [`PersistenceFiniteFiltration.lean`](MetricReconstruction/PersistenceFiniteFiltration.lean), [`PersistenceDecomposition.lean`](MetricReconstruction/PersistenceDecomposition.lean) |
| Corollary 6.13, induced matching for injective barcode morphisms with shifted image containment | `exists_inducedMatching_of_injective_barModule` | [`PersistenceInterleavingMatching.lean`](MetricReconstruction/PersistenceInterleavingMatching.lean) |
| Corollary 6.13, finite barcode of closed Rips thickening homology, with finite deaths in positive degrees | `vietorisRipsLe_thickening_existsBarcode`, `vietorisRipsLe_thickening_existsBarcode_finiteDeaths` | [`PersistenceRipsBarcode.lean`](MetricReconstruction/PersistenceRipsBarcode.lean) |
| Corollary 6.13, interleaving-to-bottleneck bound for finite barcodes with finite deaths | `persistenceBottleneckDistance_le_interleavingDist` | [`PersistenceBottleneck.lean`](MetricReconstruction/PersistenceBottleneck.lean) |
| Corollary 6.13 in positive degrees for finite nonempty spaces and closed Rips thickenings | `corollary_6_13_finite_positiveDegree`, `vietorisRipsLe_thickening_bottleneckDistance_le` | [`RipsBottleneck.lean`](MetricReconstruction/RipsBottleneck.lean) |
| Corollary 6.13, attainment for locally finite bar families | `nonempty_persistencePartialMatching_of_larger_shifts`, `nonempty_persistencePartialMatching_iff_bottleneckDistance_le` | [`PersistenceTameMatchingLimit.lean`](MetricReconstruction/PersistenceTameMatchingLimit.lean) |
| Corollary 6.13, locally finite bottleneck matchings | `nonempty_persistencePartialMatching_of_hall`, `nonempty_persistencePartialMatching_of_finite_choices`, `nonempty_persistencePartialMatching_of_finite_restrictions` | [`PersistenceTameMatching.lean`](MetricReconstruction/PersistenceTameMatching.lean) |
| Corollary 6.13, local finiteness of the interior diagram as a bar family | `persistenceInteriorDiagramBar_locallyFinite` | [`PersistenceTameDiagramMatching.lean`](MetricReconstruction/PersistenceTameDiagramMatching.lean) |
| Corollary 6.13, positive rectangle counts have interior diagram points | `PersistenceDiagramRectangle.exists_pos_persistencePointMultiplicity_of_count_pos` | [`PersistenceTameDiagramPointsExistence.lean`](MetricReconstruction/PersistenceTameDiagramPointsExistence.lean) |
| Corollary 6.13, triangle inequality and passage of bottleneck bounds through approximation | `persistenceBottleneckDistance_triangle`, `persistenceBottleneckDistance_le_of_approximations` | [`PersistenceTameMatchingComposition.lean`](MetricReconstruction/PersistenceTameMatchingComposition.lean) |
| Corollary 6.13, exact recovery of rectangle counts | `PersistenceDiagramRectangle.finite_pointSupport`, `PersistenceDiagramRectangle.count_eq_sum_persistencePointMultiplicity` | [`PersistenceTameDiagramPointsRecovery.lean`](MetricReconstruction/PersistenceTameDiagramPointsRecovery.lean) |
| Corollary 6.13, interior point multiplicities | `exists_count_eq_persistencePointMultiplicity`, `sum_persistencePointMultiplicity_le_count`, `finite_persistenceInteriorDiagramLabels_in_window` | [`PersistenceTameDiagramPoints.lean`](MetricReconstruction/PersistenceTameDiagramPoints.lean) |
| Corollary 6.13, positive-degree finite open Rips barcodes and stability | `vietorisRipsLt_thickening_existsRightClosedBarcode_finiteDeaths`, `vietorisRipsLt_thickening_bottleneckDistance_le`, `corollary_6_13_finite_open_positiveDegree` | [`RipsOpenBottleneck.lean`](MetricReconstruction/RipsOpenBottleneck.lean) |
| Corollary 6.13, exact finite open Rips barcodes in every degree | `vietorisRipsLt_thickening_existsRightClosedBarcode`, `vietorisRipsLt_thickening_existsRightClosedBarcode_degreeZero`, `vietorisRipsLt_thickening_bottleneckDistance_le_with_essential`, `corollary_6_13_finite_open` | [`RipsOpenBarcode.lean`](MetricReconstruction/RipsOpenBarcode.lean) |
| Corollary 6.13, finite interval sums with infinite deaths | `nonempty_persistencePartialMatching_of_interleaving_with_essential`, `persistenceBottleneckDistance_le_interleavingDist_with_essential` | [`PersistenceEssentialFinite.lean`](MetricReconstruction/PersistenceEssentialFinite.lean) |
| Corollary 6.13, open and closed Rips bottleneck stability on totally bounded spaces | `corollary_6_13_closed_totallyBounded`, `corollary_6_13_open_totallyBounded`, `nonempty_openClosedRipsDiagramMatching_zero` | [`RipsDiagramStability.lean`](MetricReconstruction/RipsDiagramStability.lean) |
| Corollary 6.13, algebraic stability for arbitrary q-tame modules | `nonempty_persistenceFiniteDiagramMatching_of_qTame_interleaving`, `nonempty_persistenceDiagramMatching_of_qTame_interleaving`, `persistenceDiagramBottleneckDistance_le_interleavingDist` | [`PersistenceTameDiagramStability.lean`](MetricReconstruction/PersistenceTameDiagramStability.lean) |
| Algebraic stability for q-tame modules indexed by ℝ (Chazal, Cohen-Steiner, Glisse, Guibas, Oudot, 2009), with the existence of diagrams | `hasIntervalMatching_of_interleaving`, `intervalBottleneckDistance_le_interleavingDist`, `IsRealQTame.exists_isIntervalDiagram`, `IsIntervalDiagram.hasIntervalMatching_zero` | [`PersistenceRealLineStability.lean`](MetricReconstruction/PersistenceRealLineStability.lean), [`PersistenceRealLineExistence.lean`](MetricReconstruction/PersistenceRealLineExistence.lean) |
| Corollary 6.13, full undecorated diagrams and the finite-essential splitting | `persistenceDiagramBar_locallyFinite`, `persistenceDiagramBottleneckDistance_eq_max` | [`PersistenceTameFullDiagram.lean`](MetricReconstruction/PersistenceTameFullDiagram.lean) |
| Corollary 6.13, upper truncation preserves interleavings and labels below the cutoff | `IsQTamePersistenceModule.truncateAt`, `persistenceTruncateAtInterleaving`, `persistenceFiniteDiagramLabelTruncateAtEquiv`, `persistenceFiniteDiagramLabelTruncateAtEquiv_bar` | [`PersistenceTameTruncation.lean`](MetricReconstruction/PersistenceTameTruncation.lean) |
| Corollary 6.13, stability for eventually zero q-tame modules | `nonempty_persistenceFiniteDiagramMatching_of_interleaving`, `persistenceFiniteDiagramBottleneckDistance_le_interleavingDist` | [`PersistenceTameFiniteDiagramStability.lean`](MetricReconstruction/PersistenceTameFiniteDiagramStability.lean) |
| Corollary 6.13, matching finite grid barcodes to canonical points | `exists_persistenceDiagramGridClean_lt`, `nonempty_persistencePartialMatching_interiorDiagram_gridBarcode` | [`PersistenceTameGridMatching.lean`](MetricReconstruction/PersistenceTameGridMatching.lean) |
| Corollary 6.13, a sampled bar count as a persistence rectangle count | `persistenceShiftImageGridCell_count_eq_natCard` | [`PersistenceTameGridCount.lean`](MetricReconstruction/PersistenceTameGridCount.lean) |
| Corollary 6.13, matching essential bars | `nonempty_persistenceEssentialMatching_of_interleaving`, `persistenceEssentialBottleneckDistance_le_interleavingDist` | [`PersistenceTameEssentialMatching.lean`](MetricReconstruction/PersistenceTameEssentialMatching.lean) |
| Corollary 6.13, essential diagram labels and multiplicities | `IsQTamePersistenceModule.exists_persistenceRank_eq_essentialRank`, `card_persistenceEssentialLabels_le`, `card_persistenceEssentialLabels_eq`, `isEmpty_persistenceEssentialLabel_of_eventually_isZero` | [`PersistenceTameEssential.lean`](MetricReconstruction/PersistenceTameEssential.lean) |
| Corollary 6.13, finite-death diagram including births at zero | `PersistenceDiagramRectangle.isLeast_persistenceFinitePointMultiplicity_birth_zero`, `persistenceFiniteDiagramBar_locallyFinite`, `persistenceFiniteDiagramMatching_of_padAtZero`, `PersistenceDiagramRectangle.count_eq_card_persistenceFiniteDiagramLabels`, `PersistenceDiagramRectangle.countFromZero_eq_card_persistenceFiniteDiagramLabels` | [`PersistenceTameFiniteDiagram.lean`](MetricReconstruction/PersistenceTameFiniteDiagram.lean) |
| Corollary 6.13, all four finite endpoint decorations and exact rectangle counts | `persistenceFinitePointMultiplicity_eq_add_decorations`, `PersistenceDiagramRectangle.count_eq_sum_finiteDecoratedContribution`, `PersistenceDiagramRectangle.countFromZero_eq_sum_finiteDecoratedContribution` | [`PersistenceTameDecoratedFiniteDiagram.lean`](MetricReconstruction/PersistenceTameDecoratedFiniteDiagram.lean) |
| Corollary 6.13, essential birth decorations and recovery of every strict structure-map rank | `card_persistenceEssentialLabels_alive`, `exists_persistenceRank_eq_decoratedCounts` | [`PersistenceTameEssentialDecorations.lean`](MetricReconstruction/PersistenceTameEssentialDecorations.lean), [`PersistenceDecoratedRank.lean`](MetricReconstruction/PersistenceDecoratedRank.lean) |
| Corollary 6.13, canonical labels of q-tame interval sums with positive-length decorated bars | `exists_persistenceFiniteDecoratedLabel_equiv_of_iso_decoratedBarModule`, `exists_persistenceEssentialLabel_equiv_of_iso_decoratedBarModule`, `persistenceDiagramBottleneckDistance_decoratedBarModule_eq` | [`PersistenceDecoratedBarcodeIso.lean`](MetricReconstruction/PersistenceDecoratedBarcodeIso.lean), [`PersistenceTameEssentialBarcode.lean`](MetricReconstruction/PersistenceTameEssentialBarcode.lean), [`PersistenceDecoratedBarcodeMatching.lean`](MetricReconstruction/PersistenceDecoratedBarcodeMatching.lean) |
| Corollary 6.13, translating the birth at zero into the interior | `IsQTamePersistenceModule.padAtZero`, `persistenceRank_padAtZero_add_one`, `persistencePadAtZeroInterleaving` | [`PersistenceTameDiagramPadding.lean`](MetricReconstruction/PersistenceTameDiagramPadding.lean) |
| Corollary 6.13 in degree zero for finite nonempty spaces and closed Rips thickenings | `corollary_6_13_degreeZero`, `ripsDegreeZero_alive_card`, `epi_ripsDegreeZero_map` | [`Bottleneck.lean`](MetricReconstruction/Bottleneck.lean) |
| Corollary 6.13 in degree zero for totally bounded spaces, with exact rank recovery on compact spaces | `corollary_6_13_degreeZero_totallyBounded`, `corollary_6_13_degreeZero_compact`, `ripsDegreeZero_persistenceRank_eq_alive_card_of_compact`, `exists_ripsDegreeZero_persistenceRank_eq_alive_card_right` | [`CompactDegreeZeroBottleneck.lean`](MetricReconstruction/CompactDegreeZeroBottleneck.lean) |
| Lemma A.1 | `lemma_A_1_vietorisRipsLe`, `lemma_A_1_vietorisRipsLt`, `lemma_A_1_cechLe`, `lemma_A_1_cechLt` | [`GromovHausdorff.lean`](MetricReconstruction/GromovHausdorff.lean) |
| Remark A.2 | `remark_A_2_le`, `remark_A_2_lt` | [`GromovHausdorff.lean`](MetricReconstruction/GromovHausdorff.lean) |
| Lemma A.3, the inequality `≤` | `lemma_A_3_le` | [`GromovHausdorff.lean`](MetricReconstruction/GromovHausdorff.lean) |
| Lemma B.1 | `lemma_B_1_vietorisRipsLt`, `lemma_B_1_vietorisRipsLe`, `lemma_B_1_cechLt`, `lemma_B_1_cechLe` | [`Crushing.lean`](MetricReconstruction/Crushing.lean) |
| Example C.1 | `exampleC1Crushing_boundedSpeed`, `example_C_1` | [`CrushingExamples.lean`](MetricReconstruction/CrushingExamples.lean) |
| Example C.2 | `exampleC2Crushing_boundedSpeed`, `example_C_2` | [`CrushingExamples.lean`](MetricReconstruction/CrushingExamples.lean) |
| Examples C.1 and C.2, ordinary closed Rips `H₁` is free abelian of continuum rank at scale `1` | `exampleC1OrdinaryRipsFirstHomology`, `exampleC2OrdinaryRipsFirstHomology`, `exampleC1OrdinaryRipsFirstHomology_rank`, `exampleC2OrdinaryRipsFirstHomology_rank` | [`OrdinaryRipsC1.lean`](MetricReconstruction/OrdinaryRipsC1.lean), [`OrdinaryRipsC2.lean`](MetricReconstruction/OrdinaryRipsC2.lean) |
| Examples C.1 and C.2, ordinary closed Rips homology vanishes above degree one at scale `1` | `isZero_exampleC1OrdinaryRipsHigherHomology`, `isZero_exampleC2OrdinaryRipsHigherHomology` | [`OrdinaryRipsC1.lean`](MetricReconstruction/OrdinaryRipsC1.lean), [`OrdinaryRipsC2.lean`](MetricReconstruction/OrdinaryRipsC2.lean) |
| Example C.3, `VR^m_≤(S¹; 1/3) ≃ S³` (see "Definitions") | `theorem_5_4_circle` | [`Theorem54.lean`](MetricReconstruction/Theorem54.lean) |
| Example C.3, finite orbit sample wedges and vanishing outside degree two in positive degrees for the whole circle | `ordinaryRips_circleOrbitSample_homotopyEquiv`, `simplyConnectedSpace_criticalCircleRips`, `isZero_criticalCircleRipsHomology` | [`OrdinaryRipsC3.lean`](MetricReconstruction/OrdinaryRipsC3.lean) |
| Example C.3, ordinary closed Rips complex at the critical scale has the homotopy type of a wedge of continuum many two-spheres | `criticalCircleRipsSecondHomologyLinearEquiv`, `criticalCircleRipsSecondHomology_rank`, `exampleC3OrdinaryRipsHomotopyEquiv` | [`OrdinaryRipsCircleHomology.lean`](MetricReconstruction/OrdinaryRipsCircleHomology.lean), [`OrdinaryRipsCircleWedge.lean`](MetricReconstruction/OrdinaryRipsCircleWedge.lean) |
| Example C.3, the ordinary realization and metric thickening have distinct homotopy types | `exampleC3_not_homotopyEquiv_thickening` | [`OrdinaryRipsCircleWedge.lean`](MetricReconstruction/OrdinaryRipsCircleWedge.lean) |
| Examples C.1, C.2, the thickenings of two points at distance `1` | `twoPoint_homeomorph`, `twoPoint_contractibleSpace` | [`CrushingExamples.lean`](MetricReconstruction/CrushingExamples.lean) |
| Section D, the skeleta `S_n(K^m)` are closed | `isClosed_skeleton` | [`Completeness.lean`](MetricReconstruction/Completeness.lean) |
| Theorem D.1 | `theorem_D_1` | [`Completeness.lean`](MetricReconstruction/Completeness.lean) |
| Theorem D.2 | `theorem_D_2` | [`Completeness.lean`](MetricReconstruction/Completeness.lean) |

The reduced integral homology of the critical two-sphere thickening is `ℤ/3` in degree
four and `ℤ` in degree six. It vanishes in all other degrees. Further computations for Remark 5.6
are listed under "Beyond the paper".

**Not formalized**

The bottleneck cost for q-tame modules uses the numerical endpoints, and the decorated rank
formula concerns maps between distinct scales.
Remarks 3.2–3.4 and 6.11 and the paragraph on configuration spaces in Section 3 quote results
from the literature. Conjectures 5.7 and 6.9 are not formalized. For Conjectures 6.12 and 6.14
the cases proved are listed under "Beyond the paper"; the endpoint statement of Conjecture 6.12
and the bottleneck bound of Conjecture 6.14 for spaces that are not totally bounded remain open.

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
| persistent homology with coefficients in a field `k` | `closedRipsThickeningPersistence`, `openRipsThickeningPersistence`, `closedCechThickeningPersistence`, `openCechThickeningPersistence`, `closedCechRealizationPersistence`, `openCechRealizationPersistence` | [`RipsTamePersistence.lean`](MetricReconstruction/RipsTamePersistence.lean), [`CechTamePersistence.lean`](MetricReconstruction/CechTamePersistence.lean) |
| interleaving distance `d_I` | `PaperLib.CategoryTheory.interleavingDist` | [`Interleaving.lean`](../../lib/Vendor/PaperLib/AlgebraicTopology/PersistentHomology/Interleaving.lean) |
| q-tame persistence module | `IsQTamePersistenceModule` | [`PersistenceTameDiagram.lean`](MetricReconstruction/PersistenceTameDiagram.lean) |
| bar, persistence diagram of a q-tame module | `PersistenceBar`, `persistenceDiagramBar` | [`PersistenceBarcode.lean`](MetricReconstruction/PersistenceBarcode.lean), [`PersistenceTameFullDiagram.lean`](MetricReconstruction/PersistenceTameFullDiagram.lean) |
| bottleneck distance `d_b` | `persistenceBottleneckDistance`, `persistenceDecoratedDiagramBottleneckDistance` | [`PersistenceStability.lean`](MetricReconstruction/PersistenceStability.lean), [`PersistenceTameDecoratedStability.lean`](MetricReconstruction/PersistenceTameDecoratedStability.lean) |
| Karcher mean of a law | `TauCeti.IsFrechetBarycenter 2` | [`Basic.lean`](https://github.com/TauCetiProject/TauCeti/blob/d91980bd/TauCeti/MeasureTheory/Measure/FrechetMean/Basic.lean) |
| the function `y ↦ ∫ d(y, x)² dμ(x)` | `karcherFun` | [`KarcherEnergy.lean`](MetricReconstruction/KarcherEnergy.lean) |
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

For Theorem 5.4, the iterated suspension is the join with `S^n`. The subgroup
`RegularFrame.simplexRotationGroup` is the image of Mathlib's alternating group under
`RegularFrame.alternatingRotation`, its action by rotations on the reference regular simplex.
The representation is injective. The space `RegularFrame.SimplexRotationQuotient` uses
right multiplication on `SO(n+1)` for the equivalence relation. Group inversion identifies
this quotient with the left-multiplication convention. The homeomorphism
`RegularFrame.simplexModuliHomeomorph` identifies the quotient with the uniform regular
simplex laws. The disk attachment uses disks of half the simplex inradius. Their boundaries
attach to the superlevel set of the barycenter norm, which is homotopy equivalent to the sphere
via the normalized barycenter.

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

**Persistence diagrams.** For Corollary 6.13 and Conjecture 6.14 the persistence modules have
coefficients in a field `k`. A module `V` indexed by the scales `ℝ≥0` is q-tame when each map
`V(s) → V(t)` with `s < t` has finite-dimensional image (`IsQTamePersistenceModule`). Its diagram
(`persistenceDiagramBar`) consists of the bars with finite death, including those born at `0`, and
the essential bars, each with its multiplicity. The bottleneck distance of two families of bars
(`persistenceBottleneckDistance`) is the infimum of the `δ` admitting a partial matching that
moves matched endpoints by at most `δ` and leaves unmatched only bars of length at most `2δ`; it
uses the numerical endpoints and can be infinite. The Rips statements bound
`persistenceBottleneckDistance` of the diagrams `persistenceDiagramBar`. The Čech statements use
`persistenceDecoratedDiagramBottleneckDistance`, whose diagram labels also record whether each
endpoint is open or closed; the cost is again computed from the numerical endpoints. For q-tame
modules the two distances are equal (`persistenceDecoratedDiagramBottleneckDistance_eq`), so both
readings give the same bound. The interleaving distance is PaperLib's `interleavingDist` for the
translations of `ℝ≥0`.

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

**Main Theorem (4), Lemma 4.1 and Theorems 4.2, 4.4.** Main Theorem (4) is stated for complete
Riemannian manifolds with sectional curvature bounded above and below and for `r` sufficiently
small; its proof uses a radius `ρ > 0` for which every ball of radius `ρ` is convex, the hypothesis
(i) of Section 4. The formalization proves it for compact Riemannian manifolds, where compactness
gives a positive upper curvature bound and a positive convexity radius
(`exists_pos_sectionalCurvatureLE_of_compactSpace`, `convexityRadius_pos_of_compactSpace`), in all
four Rips and Čech conventions (`exists_openClosed_karcherReconstruction_scale_of_compactSpace`).
For complete Riemannian manifolds it is proved under the explicit bounds on the convexity radius
`ρ(M)`, an upper sectional-curvature bound `κ > 0` and the scale `r` described in the next
paragraph; no lower curvature bound is used. A complete non-compact manifold whose convexity radius
is zero is not covered, since no positive `ρ` satisfies (i). Lemma 4.1 and Theorems 4.2 and 4.4
follow under these bounds: the continuity of the Karcher mean map is
`continuous_karcherMean_of_proper` (a complete Riemannian manifold is proper), Theorem 4.2 is
`karcherHomotopyEquiv_riemannian_vietorisRipsLt`, `karcherHomotopyEquiv_riemannian_vietorisRipsLe`
and, up to the convexity radius,
`karcherHomotopyEquiv_riemannian_vietorisRipsLt_of_le_convexityRadius` and
`karcherHomotopyEquiv_riemannian_vietorisRipsLe_of_le_convexityRadius`, and Theorem 4.4 is
`karcherHomotopyEquiv_riemannian_cechLt`, `karcherHomotopyEquiv_riemannian_cechLe`,
`karcherHomotopyEquiv_riemannian_cechLt_of_half_triple_le_convexityRadius` and
`karcherHomotopyEquiv_riemannian_cechLe_of_half_triple_le_convexityRadius`. This restriction is
confirmed by the author.

**Riemannian scale bounds.** The reconstruction results for complete Riemannian
manifolds use a positive upper sectional-curvature bound `κ`. For positive `r`, both
Vietoris–Rips conventions, open Čech, and open-ball covers allow `r ≤ ρ(M)` and
`r√κ ≤ π/2`, where `ρ(M)` is the convexity radius and `r` bounds the cover radii.
Closed support-ball localization and uniqueness and closed Čech use `r < ρ(M)` and
`r√κ < π/2`. At `r = ρ(M)`, an equally weighted two-point law on a flat torus has two
global minimizers, one outside the closed support ball. The example meets `r√κ ≤ π/4`.
This reading is confirmed by the author. The paper takes the support of a law in an open
ball of radius at most `ρ` and uses scales `r < ρ`, so closed support balls of radius `ρ(M)`
do not occur in it. For an open support ball of radius at most `ρ ≤ ρ(M)` with
`2ρ√κ < π/2`, the minimum of `P_μ` on the closed ball is unique and lies in the open ball
(`karcherMinimum_closedBall_printed`).

**Approximation in Corollary 6.8.** For a compact Riemannian manifold with positive upper
sectional-curvature bound `κ`, the scale-specific statement uses `0 < r < ρ(M)` and
`r√κ < π/2`. At each such scale one threshold in the extended correspondence
Gromov–Hausdorff distance works for both open and closed Rips thickenings of arbitrary
metric approximants and for the ordinary open realization. The ordinary Gromov–Hausdorff
distance statement covers nonempty compact spaces. Compactness of the Riemannian manifold supplies the curvature bound and
positive convexity radius, hence a positive interval of reconstruction scales.
The ordinary closed realization reconstructs throughout `(R/2, R]` under the same strict bounds
on `R`. A single approximation threshold on that interval makes the canonical map
from the ordinary closed realization to the closed metric thickening a homotopy
equivalence at every scale. The maps induce a natural isomorphism in persistent homology.
[`LatschevClosedComparison.lean`](MetricReconstruction/LatschevClosedComparison.lean).
This reading is confirmed by the author.

**Remark 4.3.** The remark concludes that the Karcher mean map `g : VR^m(X; r) → X` is a homotopy
equivalence when every law has a unique Karcher mean, "by the same proof as that of Theorem 4.2".
`remark_4_3_le` and `remark_4_3_lt` assume in addition that the Karcher mean of each law lies
within distance `r` (respectively `< r`) of every point of its support. This is the property that
the proof of Theorem 4.2 uses, where it holds under the hypotheses (i) and (ii) of Section 4. This
version is confirmed by the author.

**Proposition 5.3.** The theorems use the unit sphere in a finite-dimensional real inner product
space of positive dimension. At the critical radius, `regularSimplexLaws` is the set `W` of laws
whose support is the full vertex set of an inscribed regular simplex. The proof differs from the
printed one. The paper deforms `μ` to `δ_{πf(μ)}` along the straight line, citing Adams and Mirth;
for `n ≥ 2` and scales above `π/2` the segment can leave `VR^m(S^n; r)` (three points on `S²` with
pairwise inner products `−1/4` and masses `12/25, 12/25, 1/25`), so the proof here first
multiplies each mass by the positive part of the inner product of its point with the mean,
renormalizes, and then moves to `δ_{πf(μ)}`. The deformation commutes with all orthogonal maps.
This route is confirmed by the author.

**Theorem 5.4.** The `(n + 1)`-fold suspension `Σ^{n+1}(SO(n+1)/A_{n+2})` is the join
`S^n ∗ SO(n+1)/A_{n+2}` (`QuotientJoin`), as for `n = 1`. The quotient
`RegularFrame.SimplexRotationQuotient n` is taken for right multiplication by the alternating
group acting on the vertices of a reference regular simplex; inversion identifies it with the
quotient for left multiplication. The proof attaches disks of half the inradius of each regular
simplex in place of the whole simplices, which keeps the attached disks disjoint. These
conventions are confirmed by the author.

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
vertex; the finite-space statement holds for singular homology with coefficients in any object
of a category with homology. This convention is confirmed by the author.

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

**Conjectures 6.12 and 6.14.** Conjecture 6.12 asks whether, for a Riemannian manifold `M`, the
persistent homology of `VR^m(M; −)` and of `VR(M; −)` agree up to replacing closed interval
endpoints by open ones or vice versa. Conjecture 6.14 asks whether Corollary 6.13 holds for
infinite metric spaces. The formalization proves the following cases, for metric thickenings
with the 1-Wasserstein metric.

* Open Vietoris–Rips and open Čech, every metric space. At every positive scale the canonical
  barycentric map from the ordinary open realization to the metric thickening is a homotopy
  equivalence (`toThickening_openRips_homotopyEquiv`, `toThickening_openCech_homotopyEquiv`). The
  induced isomorphisms in singular homology with module coefficients are natural in the scale
  (`openRipsRealizationPersistentHomologyIso`, `openCechRealizationPersistentHomologyIso`), so in
  the open convention the two persistence modules are isomorphic. The proof uses a basis in
  countably many disjoint families to construct a good cover of the thickening. It applies to
  complexes with uniformly bounded face diameters in which each face has an open enlargement whose
  nonempty finite subsets are faces.
  [`OpenGeneralHomotopyEquivalence.lean`](MetricReconstruction/OpenGeneralHomotopyEquivalence.lean),
  [`OpenRipsWeakEquivalence.lean`](MetricReconstruction/OpenRipsWeakEquivalence.lean).
* Closed Vietoris–Rips and closed Čech, every metric space, any coefficients. The ordinary and
  metric closed filtrations have zero interleaving distance in every degree, for singular homology
  with coefficients in any object of a category with homology
  (`vietorisRipsLe_realization_thickening_interleavingDist_eq_zero`,
  `cechLe_realization_thickening_interleavingDist_eq_zero`). The open and closed metric Rips
  filtrations also have zero interleaving distance
  (`vietorisRipsLtLe_thickening_interleavingDist_eq_zero`). For totally bounded spaces and field
  coefficients, the ordinary and metric Čech diagrams are at bottleneck distance zero
  (`cechLt_realization_thickening_bottleneckDistance_eq_zero`,
  `cechLe_realization_thickening_bottleneckDistance_eq_zero`). Zero interleaving distance is the
  form in which these statements express agreement up to endpoints; the endpoint statement of
  Conjecture 6.12 itself is not formalized.
  [`RipsRealizationInterleaving.lean`](MetricReconstruction/RipsRealizationInterleaving.lean),
  [`CechWeakInterleaving.lean`](MetricReconstruction/CechWeakInterleaving.lean),
  [`RipsOpenClosedInterleaving.lean`](MetricReconstruction/RipsOpenClosedInterleaving.lean).
* The interleaving bound `d_I ≤ 2 d_GH` for arbitrary metric spaces, with any coefficients, for
  the open and closed Rips thickenings and for both Čech conventions, ordinary and metric
  (`vietorisRipsLe_thickening_interleavingDist_le_of_metricSpace`,
  `vietorisRipsLt_thickening_interleavingDist_le_of_metricSpace`,
  `cechLt_thickening_interleavingDist_le`, `cechLe_thickening_interleavingDist_le`,
  `cechLt_realization_interleavingDist_le`, `cechLe_realization_interleavingDist_le`). No
  tameness hypothesis is needed.
* The bottleneck bound for totally bounded spaces. With coefficients in a field, the persistence
  modules are q-tame, and the bottleneck distance of their full diagrams, essential bars
  included, is at most `2 d_GH` in every degree (`corollary_6_13_closed_totallyBounded`,
  `corollary_6_13_open_totallyBounded`, `cechLt_thickening_bottleneckDistance_le`,
  `cechLe_thickening_bottleneckDistance_le`, `cechLt_realization_bottleneckDistance_le`,
  `cechLe_realization_bottleneckDistance_le`). This is Conjecture 6.14 for totally bounded
  spaces. For other spaces the modules need not be q-tame, and only the interleaving bound is
  proved. [`RipsDiagramStability.lean`](MetricReconstruction/RipsDiagramStability.lean),
  [`CechTamePersistence.lean`](MetricReconstruction/CechTamePersistence.lean).

These questions have been studied in the literature. H. Adams, F. Mémoli, M. Moy and Q. Wang,
*The persistent topology of optimal transport based metric thickenings*, Algebr. Geom. Topol. 24
(2024) 393–447, [arXiv:2109.15061](https://arxiv.org/abs/2109.15061), prove the stability theorem
for Vietoris–Rips and Čech metric thickenings of totally bounded spaces, for the `p`-Wasserstein
thickenings with every `p`, which is Conjecture 6.14 for totally bounded spaces. They also show
that the persistence diagrams of the thickening and of the complex agree up to endpoints for
totally bounded spaces, which answers Conjecture 6.12 in that setting, as M. Moy, *Vietoris–Rips
metric thickenings of the circle*, [arXiv:2206.03539](https://arxiv.org/abs/2206.03539),
summarizes it. The formal bottleneck bound covers the totally bounded case for `p = 1`.
H. Adams, F. Frick and Ž. Virk, *Vietoris thickenings and complexes have isomorphic homotopy
groups*, [arXiv:2206.08812](https://arxiv.org/abs/2206.08812) (formalized in
[`papers/2206.08812`](../2206.08812/README.md)), show that the open complex and the thickening
have isomorphic homotopy groups. P. Gillespie, *Vietoris thickenings and complexes are weakly homotopy equivalent*,
[arXiv:2303.01019](https://arxiv.org/abs/2303.01019), proves that the natural map from the open
Vietoris–Rips complex to the thickening is a weak homotopy equivalence for every metric space.
H. Adams, A. Karassev and Ž. Virk, *Vietoris thickenings and complexes of manifolds are homotopy
equivalent*, [arXiv:2512.23108](https://arxiv.org/abs/2512.23108), prove the homotopy equivalence
for finite-dimensional Polish metric spaces. `toThickening_openRips_homotopyEquiv` and
`toThickening_openCech_homotopyEquiv` state the homotopy equivalence for every metric space; the
literature found so far has it for finite-dimensional Polish spaces and the weak equivalence for
all metric spaces.

**Remark 5.6, further computations.** Remark 5.6 treats the vanishing through degree `n + 1`, the
top degree and the case `n = 2`. The following computations of the homology of the rotation
quotient `SO(n+1)/A_{n+2}` and of the critical thickenings go beyond it.

| Result | Lean | File |
| --- | --- | --- |
| Rational homology comparison with `SO(n+1)` | `rotationQuotientRationalHomologyIso` | [`RotationQuotientHomology.lean`](MetricReconstruction/RotationQuotientHomology.lean) |
| For `n ≥ 3`, vanishing of the quotient's `H₁` and the critical thickenings' `H_{n+2}` | `isZero_rotationQuotientFirstHomology`, `isZero_criticalGeodesicSphereHomology_shiftedFirst`, `isZero_criticalChordalSphereHomology_shiftedFirst` | [`RotationQuotientFirstHomology.lean`](MetricReconstruction/RotationQuotientFirstHomology.lean) |
| For `n ≥ 2`, vanishing of the quotient's rational `H₂` and the critical thickenings' rational `H_{n+3}` | `isZero_rotationQuotientSecondRationalHomology`, `isZero_criticalGeodesicSphereRationalHomology_add_three`, `isZero_criticalChordalSphereRationalHomology_add_three` | [`RotationQuotientSecondHomology.lean`](MetricReconstruction/RotationQuotientSecondHomology.lean) |
| For `n ≥ 2`, `(n+2)!` kills the corresponding integral groups | `factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero`, `factorial_nsmul_id_criticalGeodesicSphereHomology_add_three_eq_zero`, `factorial_nsmul_id_criticalChordalSphereHomology_add_three_eq_zero` | [`RotationQuotientSecondHomology.lean`](MetricReconstruction/RotationQuotientSecondHomology.lean) |
| Binary simplex group homology through degree two and stronger integral `H₂` annihilators | `rotationQuotientLowHomologyIsoBinaryGroup`, `finite_rotationQuotientSecondHomology`, `index_nsmul_id_rotationQuotientSecondHomology_eq_zero`, `div_prime_factorial_nsmul_id_rotationQuotientSecondHomology_eq_zero`, `nsmul24_id_rotationQuotientFourSecondHomology_eq_zero`, `nsmul24_id_rotationQuotientFiveSecondHomology_eq_zero` | [`RotationQuotientGroupHomology.lean`](MetricReconstruction/RotationQuotientGroupHomology.lean) |
| Integral homology one degree below the top | `isZero_rotationQuotientCodimensionOneHomology`, `isZero_criticalGeodesicSphereCodimensionOneHomology`, `isZero_criticalChordalSphereCodimensionOneHomology` | [`RotationQuotientIntegralCodimensionOne.lean`](MetricReconstruction/RotationQuotientIntegralCodimensionOne.lean) |
| Integral `H₂` is annihilated by `3` in dimensions four and five | `exists_quaternionGroupFour_embedding_binarySimplex`, `nsmul3_id_rotationQuotientFourSecondHomology_eq_zero`, `nsmul3_id_rotationQuotientFiveSecondHomology_eq_zero` | [`RotationQuotientBinarySylow.lean`](MetricReconstruction/RotationQuotientBinarySylow.lean), [`QuaternionSpaceFormSecondHomology.lean`](MetricReconstruction/QuaternionSpaceFormSecondHomology.lean) |
| Integral `H₂ ≅ ℤ/3` in dimensions four and five | `rotationQuotientSecondHomology_cyclicThree`, `nontrivial_groupCohomology_alternating_six_or_seven` | [`RotationQuotientSecondExact.lean`](MetricReconstruction/RotationQuotientSecondExact.lean), [`RotationQuotientThreeSylowMackey.lean`](MetricReconstruction/RotationQuotientThreeSylowMackey.lean) |
| Codimension-two rational vanishing and an integral annihilator for `n ≥ 3` | `isZero_rotationQuotientCodimensionTwoRationalHomology`, `factorial_nsmul_id_rotationQuotientCodimensionTwoHomology_eq_zero` and the shifted results | [`RotationQuotientCodimensionTwo.lean`](MetricReconstruction/RotationQuotientCodimensionTwo.lean) |
| Integral homology two degrees below the top vanishes for `n ≥ 3` | `isZero_rotationQuotientCodimensionTwoHomology`, `isZero_criticalGeodesicSphereCodimensionTwoHomology`, `isZero_criticalChordalSphereCodimensionTwoHomology` | [`RotationQuotientCoverChains.lean`](MetricReconstruction/RotationQuotientCoverChains.lean) |
| Reduction of integral codimension two to finite coefficients | `rotationQuotientCodimensionOneZModLinearEquivKerNsmul`, `rotationQuotientCodimensionOneFactorialZModLinearEquiv`, `isZero_rotationQuotientCodimensionTwoHomology_iff_forall_prime` | [`RotationQuotientDualityBockstein.lean`](MetricReconstruction/RotationQuotientDualityBockstein.lean) |
| Rational homology support and rank relations at n = 4 | `isZero_spinFive_fieldHomology_of_notMem`, `isZero_rotationQuotientFourRationalHomology_of_notMem`, `isZero_criticalGeodesicFourSphereRationalHomology_of_notMem`, `isZero_criticalChordalFourSphereRationalHomology_of_notMem`, `finrank_rotationQuotientFourRationalHomology_three_eq`, `finrank_rotationQuotientFourRationalHomology_seven_eq` | [`RotationQuotientRationalFour.lean`](MetricReconstruction/RotationQuotientRationalFour.lean) |
| Finite-field test for integral codimension-two vanishing | `isZero_rotationQuotientCodimensionTwoHomology_iff_forall_prime_field`, `isZero_rotationQuotientCodimensionOneZModHomology_of_coprime`, `isZero_rotationQuotientCodimensionOnePrimeFieldHomology_of_lt` | [`RotationQuotientFiniteCoefficients.lean`](MetricReconstruction/RotationQuotientFiniteCoefficients.lean) |
| Equivariant chain criterion for the finite-field test | `isZero_topPred_coinvariantHomology` | [`RotationQuotientEquivariantHomology.lean`](MetricReconstruction/RotationQuotientEquivariantHomology.lean) |
| Prime torsion in integral codimension three | `rotationQuotientCodimensionThreePrimeTorsionLinearEquivDual`, `factorial_nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientCodimensionThree`, `nsmul9_eq_zero_of_isOfFinAddOrder_rotationQuotientFourHomology_seven`, `nsmul9_eq_zero_of_isOfFinAddOrder_rotationQuotientFiveHomology_twelve` | [`RotationQuotientCodimensionThree.lean`](MetricReconstruction/RotationQuotientCodimensionThree.lean) |
| Integral rank and cyclic torsion in codimension three | `finrank_rotationQuotientCodimensionThreeIntegralHomology`, `rotationQuotientCodimensionThree_torsion_has_generator`, `rotationQuotientCodimensionThreeNineTorsion_equiv_zmod` | [`RotationQuotientIntegralRank.lean`](MetricReconstruction/RotationQuotientIntegralRank.lean), [`RotationQuotientCodimensionThreeCyclic.lean`](MetricReconstruction/RotationQuotientCodimensionThreeCyclic.lean) |
| Integral codimension-three homology `ℤ × ℤ/3` for `n = 4, 5`, with both thickening shifts | `rotationQuotientCodimensionThreeHomology_equiv_int_prod_zmodThree`, `criticalGeodesicSphereCodimensionThreeHomology_equiv_int_prod_zmodThree`, `criticalChordalSphereCodimensionThreeHomology_equiv_int_prod_zmodThree` | [`RotationQuotientCodimensionThreeExact.lean`](MetricReconstruction/RotationQuotientCodimensionThreeExact.lean) |
| Integral homology `ℤ/3` in degree `n + 3` of both critical thickenings for `n = 4, 5` | `criticalGeodesicSphereHomology_add_three_equiv_zmodThree`, `criticalChordalSphereHomology_add_three_equiv_zmodThree` | [`RotationQuotientThirdTorsion.lean`](MetricReconstruction/RotationQuotientThirdTorsion.lean) |
| Extension group description of integral codimension-three torsion for `n ≥ 3` | `rotationQuotientCodimensionThreeUniversalCoefficientEquiv`, `rotationQuotientCodimensionThreeTorsionEquivExt` | [`RotationQuotientCodimensionThreeUniversalCoefficient.lean`](MetricReconstruction/RotationQuotientCodimensionThreeUniversalCoefficient.lean) |
| Exact rational Betti numbers for the four-sphere case | `finrank_rotationQuotientFourRationalHomology`, `finrank_criticalGeodesicFourSphereRationalHomology`, `finrank_criticalChordalFourSphereRationalHomology`, `finrank_rotationQuotientRationalHomology_three` | [`RotationQuotientRationalFour.lean`](MetricReconstruction/RotationQuotientRationalFour.lean) |
| Exact rational Betti numbers for the five-sphere case and stable fourth rational vanishing | `finrank_rotationQuotientFiveRationalHomology`, `finrank_criticalGeodesicFiveSphereRationalHomology`, `finrank_criticalChordalFiveSphereRationalHomology`, `isZero_rotationQuotientFourthRationalHomology` | [`RotationQuotientRationalFive.lean`](MetricReconstruction/RotationQuotientRationalFive.lean) |
| Exact rational Betti numbers for the six-sphere case and stable fifth and sixth rational vanishing | `finrank_rotationQuotientSixRationalHomology`, `finrank_criticalGeodesicSixSphereRationalHomology`, `finrank_criticalChordalSixSphereRationalHomology`, `isZero_rotationQuotientFifthRationalHomology`, `isZero_rotationQuotientSixthRationalHomology` | [`RotationQuotientRationalSix.lean`](MetricReconstruction/RotationQuotientRationalSix.lean) |
| Exact rational Betti numbers for the seven-sphere case | `finrank_rotationQuotientSevenRationalHomology`, `finrank_criticalGeodesicSevenSphereRationalHomology`, `finrank_criticalChordalSevenSphereRationalHomology` | [`RotationQuotientRationalSeven.lean`](MetricReconstruction/RotationQuotientRationalSeven.lean) |
| Rational homology in degrees seven through nine for `n ≥ 8`, with both thickening shifts | `finrank_rotationQuotientSeventhRationalHomology`, `isZero_rotationQuotientEighthRationalHomology`, `finrank_rotationQuotientNinthRationalHomology` | [`RotationQuotientRationalEight.lean`](MetricReconstruction/RotationQuotientRationalEight.lean) |
| Exact rational Betti numbers for the eight-sphere case | `finrank_rotationQuotientEightRationalHomology`, `finrank_criticalGeodesicEightSphereRationalHomology`, `finrank_criticalChordalEightSphereRationalHomology` | [`RotationQuotientRationalNine.lean`](MetricReconstruction/RotationQuotientRationalNine.lean) |
| Exact rational Betti numbers for the nine-sphere case | `finrank_rotationQuotientNineRationalHomology`, `finrank_criticalGeodesicNineSphereRationalHomology`, `finrank_criticalChordalNineSphereRationalHomology` | [`RotationQuotientRationalTen.lean`](MetricReconstruction/RotationQuotientRationalTen.lean) |
| Rational homology in degrees ten and eleven for `n ≥ 8`, with both thickening shifts | `finrank_rotationQuotientTenthEleventhRationalHomology`, `finrank_criticalGeodesicSphereRationalHomology_tenth_eleventh`, `finrank_criticalChordalSphereRationalHomology_tenth_eleventh` | [`RotationQuotientRationalStableExact.lean`](MetricReconstruction/RotationQuotientRationalStableExact.lean) |
| Vanishing twelfth rational homology for `n ≥ 10` and both shifts | `isZero_rotationQuotientTwelfthRationalHomology`, `isZero_criticalGeodesicSphereRationalHomology_twelfth`, `isZero_criticalChordalSphereRationalHomology_twelfth` | [`RotationQuotientRationalTwelve.lean`](MetricReconstruction/RotationQuotientRationalTwelve.lean) |
| Thirteenth rational homology for `n ≥ 8` and both shifts | `finrank_rotationQuotientThirteenthRationalHomology`, `finrank_criticalGeodesicSphereRationalHomology_thirteenth`, `finrank_criticalChordalSphereRationalHomology_thirteenth` | [`RotationQuotientRationalThirteen.lean`](MetricReconstruction/RotationQuotientRationalThirteen.lean) |
| Vanishing integral second homology for `n = 6` and ninth homology of both critical thickenings | `isZero_rotationQuotientSixSecondHomology`, `isZero_criticalGeodesicSixSphereHomology_nine`, `isZero_criticalChordalSixSphereHomology_nine` | [`RotationQuotientSecondSix.lean`](MetricReconstruction/RotationQuotientSecondSix.lean), [`RotationQuotientSixIntegralShifts.lean`](MetricReconstruction/RotationQuotientSixIntegralShifts.lean) |
| Integral second homology vanishes for `n ≥ 6`, as does degree `n + 3` of both thickenings | `isZero_rotationQuotientSecondHomology_of_six_le`, `isZero_criticalGeodesicSphereHomology_add_three_of_six_le`, `isZero_criticalChordalSphereHomology_add_three_of_six_le` | [`RotationQuotientSecondAll.lean`](MetricReconstruction/RotationQuotientSecondAll.lean) |
| Arbitrary abelian coefficients in degree two and codimension two | `isZero_rotationQuotientSecondHomology_coefficients`, `isZero_rotationQuotientCodimensionTwoHomology_coefficients`, `rotationQuotientCodimensionTwoHomology_equiv_threeTorsion` | [`RotationQuotientSecondCoefficients.lean`](MetricReconstruction/RotationQuotientSecondCoefficients.lean) |
| Rank and binary-deck comparison in third integral homology | `finrank_rotationQuotientThirdIntegralHomology`, `exists_rotationQuotientThirdHomology_surjection_binaryGroup` | [`RotationQuotientThirdCore.lean`](MetricReconstruction/RotationQuotientThirdCore.lean) |
| Torsion bound in third integral homology and annihilator in degree four for `n = 4` | `factorial_nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientThirdHomology`, `nsmul720_id_rotationQuotientFourFourthHomology_eq_zero` | [`RotationQuotientThirdIntegral.lean`](MetricReconstruction/RotationQuotientThirdIntegral.lean) |
| Integral fourth homology and torsion in the shifted third homology for `n ≥ 4` | `finite_rotationQuotientFourthHomology`, `factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero`, `factorial_nsmul_id_criticalGeodesicSphereHomology_add_five_eq_zero`, `factorial_nsmul_id_criticalChordalSphereHomology_add_five_eq_zero` | [`RotationQuotientIntegralStable.lean`](MetricReconstruction/RotationQuotientIntegralStable.lean) |
| Integral homology four below the top for `n ≥ 4` | `rotationQuotientCodimensionFourHomologyEquivThirdTorsionExt`, `factorial_nsmul_id_rotationQuotientCodimensionFourHomology_eq_zero` | [`RotationQuotientIntegralStableDuality.lean`](MetricReconstruction/RotationQuotientIntegralStableDuality.lean) |
| Finite CW type and finitely generated integral homology of the simplex rotation quotients | `finiteCWType_simplexRotationQuotient`, `finite_rotationQuotientIntegralHomology` | [`RotationQuotientFiniteCW.lean`](MetricReconstruction/RotationQuotientFiniteCW.lean) |
| Free and torsion splitting in integral degree three and codimension three for `n ≥ 4` | `rotationQuotientThirdHomology_prod_torsion`, `rotationQuotientCodimensionThreeHomology_equiv_int_prod_ext` | [`RotationQuotientThirdSplit.lean`](MetricReconstruction/RotationQuotientThirdSplit.lean), [`RotationQuotientCodimensionThreeExtended.lean`](MetricReconstruction/RotationQuotientCodimensionThreeExtended.lean) |
| Codimension-three integral homology `ℤ` for the six-sphere quotient and both critical thickenings | `rotationQuotientSixHomology_eighteen_equiv_int`, `criticalGeodesicSixSphereHomology_twentyFive_equiv_int`, `criticalChordalSixSphereHomology_twentyFive_equiv_int` | [`RotationQuotientSixCodimensionThreeExact.lean`](MetricReconstruction/RotationQuotientSixCodimensionThreeExact.lean) |
| Codimension-three integral homology is infinite cyclic for `n ≥ 6` | `rotationQuotientCodimensionThreeHomology_equiv_int_of_six_le`, `criticalGeodesicSphereCodimensionThreeHomology_equiv_int_of_six_le`, `criticalChordalSphereCodimensionThreeHomology_equiv_int_of_six_le` | [`RotationQuotientSecondAll.lean`](MetricReconstruction/RotationQuotientSecondAll.lean) |
| Degree-three stability and nonvanishing for the rotation quotients | `nonempty_rotationQuotientRationalHomology_threeIso`, `finrank_rotationQuotientRationalHomology_three_pos`, `finrank_criticalGeodesicSphereRationalHomology_add_four_pos`, `finrank_criticalChordalSphereRationalHomology_add_four_pos` | [`RotationQuotientRationalFour.lean`](MetricReconstruction/RotationQuotientRationalFour.lean) |
| Rank two for rational `H₃` of the three-sphere rotation quotient and rational `H₇` of both critical thickenings | `finrank_rotationQuotientThreeRationalHomology_three`, `finrank_criticalGeodesicThreeSphereRationalHomology_seven`, `finrank_criticalChordalThreeSphereRationalHomology_seven` | [`RotationQuotientCodimensionTwo.lean`](MetricReconstruction/RotationQuotientCodimensionTwo.lean) |
| Integral `H₂` vanishes for the three-sphere rotation quotient and integral `H₆` for both critical thickenings | `isZero_rotationQuotientThreeHomology_two`, `isZero_criticalGeodesicThreeSphereHomology_six`, `isZero_criticalChordalThreeSphereHomology_six` | [`RotationQuotientThreeIntegral.lean`](MetricReconstruction/RotationQuotientThreeIntegral.lean) |
| Integral `H₀ ≅ ℤ` and `H₃ ≅ ℤ × ℤ` for the three-sphere rotation quotient, and the degree-seven groups of both critical thickenings | `rotationQuotientThreeZerothHomologyLinearEquiv`, `rotationQuotientThreeThirdHomologyLinearEquiv`, `criticalGeodesicThreeSphereSeventhHomologyLinearEquiv`, `criticalChordalThreeSphereSeventhHomologyLinearEquiv` | [`RotationQuotientThreeThirdHomology.lean`](MetricReconstruction/RotationQuotientThreeThirdHomology.lean) |
| Integral `H₄` vanishes for the three-sphere rotation quotient and integral `H₈` for both critical thickenings | `isZero_rotationQuotientThreeHomology_four`, `isZero_rotationQuotientThreeHomology_of_ne`, `isZero_criticalGeodesicThreeSphereHomology_eight`, `isZero_criticalChordalThreeSphereHomology_eight` | [`RotationQuotientThreeCodimensionTwo.lean`](MetricReconstruction/RotationQuotientThreeCodimensionTwo.lean) |
| Vanishing first and second integral cohomology of the rotation quotient for `n ≥ 3` | `isZero_rotationQuotientFirstCohomology`, `isZero_rotationQuotientSecondCohomology` | [`RotationQuotientIntegralCohomology.lean`](MetricReconstruction/RotationQuotientIntegralCohomology.lean) |
| Remark 5.6, rational homology in the ten-sphere case | `finrank_rotationQuotientTenRationalHomology`, `finrank_criticalGeodesicTenSphereRationalHomology`, `finrank_criticalChordalTenSphereRationalHomology` | [`RotationQuotientRationalEleven.lean`](MetricReconstruction/RotationQuotientRationalEleven.lean) |
| Remark 5.6, rational homology in the eleven-sphere case | `finrank_rotationQuotientElevenRationalHomology`, `finrank_criticalGeodesicElevenSphereRationalHomology`, `finrank_criticalChordalElevenSphereRationalHomology` | [`RotationQuotientRationalSpinTwelve.lean`](MetricReconstruction/RotationQuotientRationalSpinTwelve.lean) |
| Remark 5.6, fourteenth rational homology for n at least eight | `finrank_rotationQuotientFourteenthRationalHomology`, `finrank_criticalGeodesicSphereRationalHomology_fourteenth`, `finrank_criticalChordalSphereRationalHomology_fourteenth` | [`RotationQuotientRationalFourteen.lean`](MetricReconstruction/RotationQuotientRationalFourteen.lean) |
| Remark 5.6, positive-degree shifts with abelian coefficients | `criticalGeodesicSphereHomologySuccIsoCoefficients`, `criticalChordalSphereHomologySuccIsoCoefficients` | [`JoinSphereHomologyCoefficients.lean`](MetricReconstruction/JoinSphereHomologyCoefficients.lean) |
| Remark 5.6, second homology with abelian coefficients in dimensions three through five | `isZero_rotationQuotientThreeSecondHomology_coefficients`, `isZero_rotationQuotientThreeFourthHomology_coefficients`, `rotationQuotientSecondHomology_equiv_quotSMulTopThree` | [`RotationQuotientSecondExceptional.lean`](MetricReconstruction/RotationQuotientSecondExceptional.lean) |
| Remark 5.6, coefficient groups of the critical thickenings in dimensions four and five | `criticalGeodesicSphereHomology_add_three_equiv_quotSMulTopThree`, `criticalChordalSphereHomology_add_three_equiv_quotSMulTopThree`, `criticalGeodesicSphereCodimensionTwoHomology_equiv_threeTorsion`, `criticalChordalSphereCodimensionTwoHomology_equiv_threeTorsion` | [`RotationQuotientSecondExceptionalShifts.lean`](MetricReconstruction/RotationQuotientSecondExceptionalShifts.lean) |
| Remark 5.6, codimension-four homology and third homology torsion | `rotationQuotientCodimensionFourHomologyEquivThirdTorsion`, `criticalGeodesicSphereCodimensionFourHomologyEquivThirdTorsion`, `criticalChordalSphereCodimensionFourHomologyEquivThirdTorsion` | [`RotationQuotientIntegralFourth.lean`](MetricReconstruction/RotationQuotientIntegralFourth.lean) |
| Remark 5.6, fourth integral homology of the binary simplex group and quotient | `rotationQuotientFourthHomologyIsoBinaryGroup`, `div_prime_factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero`, `injective_prime_nsmul_rotationQuotientFourthHomology_of_not_sq_dvd` | [`RotationQuotientIntegralPrimeFourth.lean`](MetricReconstruction/RotationQuotientIntegralPrimeFourth.lean) |
| Remark 5.6, torsion in third homology and the deck group | `nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientThirdHomology_of_deckHomology` | [`RotationQuotientIntegralPrimeThird.lean`](MetricReconstruction/RotationQuotientIntegralPrimeThird.lean) |
| Latschev (2001) and Adams–Karassev–Virk (arXiv:2512.23108), reconstruction for `0 < r ≤ R` | `open_realization_reconstruction_Ioc`, `rips_metric_reconstruction_Ioc` | [`OpenReconstruction.lean`](MetricReconstruction/OpenReconstruction.lean) |
| Gillespie (arXiv:2303.01019) and Adams–Karassev–Virk, comparison for uniformly bounded open covers and ambient Čech complexes. The Lean statements need no finite-dimensional or Polish hypothesis; this generality comes from the comparison theorem of this package. | `open_cover_toThickening`, `vietoris_homology_cohomology_iso`, `ambient_cech_toThickening` | [`OpenVietoris.lean`](MetricReconstruction/OpenVietoris.lean) |
| Adams–Mirth ([Lemma 3.3 and Theorem 3.4](https://arxiv.org/abs/1709.02492)). With ambient Euclidean distances and `0 < r < τ` below the reach, the metric thickening is homotopy equivalent to the set, for both the strict and the closed metric thickening. Projecting the barycenter, as in the printed proof, gives a strong deformation retraction onto the Dirac copy. | `PositiveReach.adams_mirth_theorem_3_4_lt`, `PositiveReach.adams_mirth_theorem_3_4_le` | [`PositiveReach.lean`](MetricReconstruction/PositiveReach.lean) |

The three-sphere rotation quotient has integral homology `ℤ` in degrees zero and six,
`ℤ × ℤ` in degree three, and zero in every other degree. By the homology shift, either
critical three-sphere thickening has reduced integral homology `ℤ × ℤ` in degree seven
and `ℤ` in degree ten, with zero groups in every other degree.
The four- and five-sphere quotients have integral homology `ℤ × ℤ/3` in degrees seven
and twelve respectively, and `ℤ/3` in degree two. Both critical thickenings inherit
these groups after shifting degrees by `n + 1`.

Write `d = n(n + 1)/2` for the dimension of the rotation quotient. For `n ≥ 6`
its integral homology vanishes in degree two and is infinite cyclic in degree
`d − 3`. The corresponding degrees for each critical thickening are `n + 3` and
`d + n − 2`. For example, at `n = 7` the quotient has zero second homology and
infinite cyclic homology in degree 25. Each critical thickening has zero tenth
homology and infinite cyclic homology in degree 33.

With any abelian coefficient group `M`, the quotient has zero homology in
degrees two and `d − 2` for `n = 3` and `n ≥ 6`. For `n = 4, 5` these groups
are `M/3M` and the subgroup of `M` killed by three, respectively. The shift
by `n + 1` in positive degrees holds with arbitrary abelian coefficients for
both metrics.

For `n ≥ 4`, the third integral homology of the quotient splits as `ℤ × T`,
where `T` is finite. Its fourth homology is finite, and its homology in degree
`d − 4` is isomorphic to `Ext¹(T, ℤ)`, hence noncanonically to `T` by finite
character duality. Multiplication by `(n + 2)!` kills
`T`, the fourth homology and the group in degree `d − 4`. For either critical
thickening this gives the same bound on torsion in degree `n + 4` and on the
entire group in degree `n + 5`.

For `n ≥ 4` the fourth integral homology is isomorphic to that of the binary
simplex group. Transfer to a cyclic subgroup of order `m` gives the annihilator
`(n + 2)! / m`. In particular, a prime that divides `(n + 2)!` only once
cannot occur in fourth homology. At `n = 4, 5` multiplication by six kills
the group. Every annihilator of third integral homology of the binary
simplex group also kills `T`.

The five-sphere rotation quotient has rational Betti numbers one in degrees `0, 3, 5, 7, 8,
10, 12, 15` and zero elsewhere. The corresponding degrees for either critical thickening
are `0, 9, 11, 13, 14, 16, 18, 21`.
The six-sphere quotient has rational Betti numbers one in degrees `0, 3, 7, 10, 11, 14, 18, 21`
and zero elsewhere. The corresponding degrees for either critical thickening are
`0, 10, 14, 17, 18, 21, 25, 28`. The quotient has zero second integral homology and
infinite cyclic integral homology in degree eighteen. In either critical thickening the
corresponding degrees are nine and twenty-five. The fifth and sixth rational homology groups
of the quotient vanish for all sphere dimensions at least six.
For the seven-sphere quotient, the rational Betti number is two in degrees
`7, 10, 14, 18, 21` and one in degrees `0, 3, 11, 17, 25, 28`. The corresponding
sets for either critical thickening are `15, 18, 22, 26, 29` and
`0, 11, 19, 25, 33, 36`. All other rational Betti numbers are zero.
For `n ≥ 8` the seventh rational Betti number of the quotient is one and the eighth is
zero. The ninth Betti number is one at `n = 9` and zero for all other `n ≥ 8`. The two
critical thickenings have the corresponding groups in degrees `n + 8`, `n + 9` and `n + 10`.
For `n = 8` the quotient has rational Betti number two in degree `18` and one in degrees
`0, 3, 7, 10, 11, 14, 15, 21, 22, 25, 26, 29, 33, 36`. All other rational Betti numbers
are zero. For either critical eight-sphere thickening the positive-degree groups are
shifted by nine.
For `n = 9` the quotient has rational Betti number two in degrees `18, 27` and
one in degrees `0, 3, 7, 9, 10, 11, 12, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25,
26, 29, 30, 31, 33, 34, 35, 36, 38, 42, 45`. It is zero elsewhere. Either
critical thickening has the positive-degree groups shifted by ten.

The following table lists all nonzero rational Betti numbers of the
quotients for `n = 10, 11`. For either critical thickening, keep degree
zero and add `n + 1` to every positive degree.

| Sphere dimension | Betti number | Degrees in the rotation quotient |
| --- | --- | --- |
| 10 | 1 | 0, 3, 7, 10, 11, 14, 15, 19, 21, 25, 30, 34, 36, 40, 41, 44, 45, 48, 52, 55 |
| 10 | 2 | 18, 22, 26, 29, 33, 37 |
| 11 | 1 | 0, 3, 7, 10, 15, 19, 32, 34, 47, 51, 56, 59, 63, 66 |
| 11 | 2 | 11, 14, 21, 25, 30, 36, 41, 45, 52, 55 |
| 11 | 3 | 18, 22, 26, 40, 44, 48 |
| 11 | 4 | 29, 33, 37 |

For `n = 10` the quotient has Poincaré polynomial
`(1 + t³)(1 + t⁷)(1 + t¹¹)(1 + t¹⁵)(1 + t¹⁹)`. In the rational cohomology
of `Spin(11)`, multiplication by a nonzero primitive class of degree three,
seven or eleven has equal kernel and image in each degree. The resulting
rank identities, Poincaré duality and the orbit exact sequence determine
all coefficients.

For `n = 11` the polynomial acquires one more factor `1 + t¹¹`. Each
degree-ten class of the fiber is a product of classes in degrees three
and seven, so it pulls back to zero on the equator. This makes the two
chart maps agree on homology in the Mayer–Vietoris calculation.

For every `n ≥ 8` the tenth quotient Betti number is one and the eleventh is
one except at `n = 11`, where it is two. The twelfth is one at `n = 9` and
zero otherwise. The thirteenth is one at `n = 13` and zero otherwise. The
fourteenth is two at `n = 11` and one otherwise. In the two thickenings
these ranks occur in degrees `n + 11` through `n + 15`, respectively.

The paper does not determine the intermediate homology of the rotation quotients for
`n ≥ 3`. Among these groups, the isomorphism types of the torsion subgroup `T` of third
integral homology and of fourth integral homology for `n ≥ 4`, and the full rational Betti
tables for `n ≥ 12`, are not determined here.

**Binary simplex groups.** For `n ≥ 6`, every central extension of the inverse
image of `A_{n+2}` in `Spin(n+1)` with kernel of prime exponent splits.
The proof lifts the three-cycles through a fixed pair of vertices. At the prime
two each generator has a unique cubic lift. At odd primes one can choose
lifts that are inverted by swapping the two fixed vertices and a second pair
of vertices outside the cycle. In both cases the products of distinct lifts
have a common central square of order two. A normal form bounds the order of
the generated subgroup by `(n+2)!`, so its surjection onto the binary simplex
group is an isomorphism.
[`RotationQuotientSecondSplitBasic.lean`](MetricReconstruction/RotationQuotientSecondSplitBasic.lean),
[`RotationQuotientSecondSplit.lean`](MetricReconstruction/RotationQuotientSecondSplit.lean),
[`RotationQuotientSecondSplitOdd.lean`](MetricReconstruction/RotationQuotientSecondSplitOdd.lean).

**Spin orbit bundles.** For `n ≥ 3`, if `Spin(n)` has finite-dimensional
rational homology in every degree and its rational homology vanishes in
degree `n − 1`, the Poincaré polynomial of `Spin(n+1)` is that of `Spin(n)`
multiplied by `1 + tⁿ`. The two punctured-sphere charts of the orbit bundle
have an overlap homotopy equivalent to `S^{n−1} × Spin(n)`. The vanishing
makes the transition function induce the same homology map as a constant
map into the fiber group. The two inclusion maps therefore agree after
identifying the homology of each chart with that of the fiber. The
Mayer–Vietoris sequence gives the rank formula.
[`RotationQuotientRationalTen.lean`](MetricReconstruction/RotationQuotientRationalTen.lean),
[`RotationQuotientRationalTenMV.lean`](MetricReconstruction/RotationQuotientRationalTenMV.lean).

The ordinary closed Rips and Čech realizations of a nonempty CAT(0) space are contractible
at every positive scale. On each finite subcomplex, moving a farthest vertex a short distance
toward a fixed point preserves its incident faces. On complete CAT(0) spaces the canonical
closed comparison maps are homotopy equivalences. [`CATZeroClosedRealization.lean`](MetricReconstruction/CATZeroClosedRealization.lean).

Capping with the homological orientation gives Poincaré duality with arbitrary integer-module
coefficients on finite-dimensional oriented Hausdorff manifolds without boundary. Ordinary
singular cohomology satisfies the same duality on compact manifolds. The proof starts on
convex charts, glues over binary covers by Mayer–Vietoris, and passes to directed unions.
[`PoincareDuality.lean`](../../lib/TopComb/Cohomology/PoincareDuality.lean),
[`CapDualityConvexChart.lean`](../../lib/TopComb/Cohomology/CapDualityConvexChart.lean),
[`CapDualityOpenCover.lean`](../../lib/TopComb/Cohomology/CapDualityOpenCover.lean),
[`DualityOpenUnion.lean`](../../lib/TopComb/Cohomology/DualityOpenUnion.lean).
For the simplex rotation quotient with `n ≥ 3`, the compact form identifies `H^p` with
`H_q` in every pair of complementary degrees using the quotient orientation.
[`RotationQuotientPoincareDuality.lean`](MetricReconstruction/RotationQuotientPoincareDuality.lean).
The quotient's rational homology is finite-dimensional in every degree for `n ≥ 2`.
For `n ≥ 3`, complementary rational homology groups are linearly isomorphic.
[`RotationQuotientRationalDuality.lean`](MetricReconstruction/RotationQuotientRationalDuality.lean).

The cohomology library gives chain and cochain representative formulas for the Mayer–Vietoris
connecting maps and decomposes relative cycles on a finite open cover.
[`DualityDirectedUnion.lean`](../../lib/TopComb/Cohomology/DualityDirectedUnion.lean),
[`DualityMayerVietorisChains.lean`](../../lib/TopComb/Cohomology/DualityMayerVietorisChains.lean),
[`DualityCochainSupports.lean`](../../lib/TopComb/Cohomology/DualityCochainSupports.lean),
[`DualitySmallChains.lean`](../../lib/TopComb/Cohomology/DualitySmallChains.lean).

The simplicial relative cap product agrees with the topological cap product under the small-chain
excision comparison. Its chain boundary splits with the Mayer–Vietoris signs in an embedded
simplicial subset. The compact-support duality map can therefore be evaluated on a fundamental
cycle carried by a small pair.
[`SimplicialRelativeCapExcision.lean`](../../lib/TopComb/Cohomology/SimplicialRelativeCapExcision.lean),
[`CapBoundarySupports.lean`](../../lib/TopComb/Cohomology/CapBoundarySupports.lean),
[`CapDualitySupports.lean`](../../lib/TopComb/Cohomology/CapDualitySupports.lean).

Cap duality intertwines the cohomological and homological Mayer–Vietoris connecting maps
on a binary open cover, with sign `−(−1)^p` in cohomological degree `p`.
[`CapDualityMayerVietorisGlobal.lean`](../../lib/TopComb/Cohomology/CapDualityMayerVietorisGlobal.lean).

For complementary simplicial supports, the relative Mayer–Vietoris boundary is represented
by the coboundary of a split cochain. At the chain level, restriction to an ambient simplicial
subcomplex gives a split inclusion on relative chains. The connecting map for the direct small
pair agrees with the singular complementary-support connecting map under the excision comparisons.
The descended coboundary of a split cochain therefore represents the singular boundary on the
small pair.
[`ComplementMayerVietorisCochains.lean`](../../lib/TopComb/Cohomology/ComplementMayerVietorisCochains.lean),
[`RelativeChainRestriction.lean`](../../lib/TopComb/Cohomology/RelativeChainRestriction.lean),
[`SingularComplementPairComparison.lean`](../../lib/TopComb/Cohomology/SingularComplementPairComparison.lean),
[`SingularComplementSplit.lean`](../../lib/TopComb/Cohomology/SingularComplementSplit.lean).

A split fundamental cycle also yields a representative of the induced fundamental class on
the overlap. For a split cap chain, the left boundary gives the signed homological
Mayer–Vietoris connecting class. A relative cap class can be computed by capping a chain
lift and projecting to relative homology.
[`DualityOverlapChains.lean`](../../lib/TopComb/Cohomology/DualityOverlapChains.lean),
[`CapMayerVietorisChains.lean`](../../lib/TopComb/Cohomology/CapMayerVietorisChains.lean),
[`CapOnChainLift.lean`](../../lib/TopComb/Cohomology/CapOnChainLift.lean).

The singular Mayer–Vietoris boundary of a relative cap class has the signed overlap
formula for coherent split representatives. For compactly supported cohomology classes,
the connecting cocycle on a small pair represents the excision restriction of the relative
boundary class.
[`CapCoverComparison.lean`](../../lib/TopComb/Cohomology/CapCoverComparison.lean),
[`SingularComplementRepresentative.lean`](../../lib/TopComb/Cohomology/SingularComplementRepresentative.lean),
[`CompactSupportBoundaryExcision.lean`](../../lib/TopComb/Cohomology/CompactSupportBoundaryExcision.lean),
[`CapDualityMayerVietoris.lean`](../../lib/TopComb/Cohomology/CapDualityMayerVietoris.lean).

**Complete CAT(0) spaces.** Strong convexity of squared distance makes any minimizing sequence
Cauchy and gives the variance inequality `F_μ(y) + d(y, z)² ≤ F_μ(z)` at its limit `y`. This gives
uniqueness and containment in every open or closed ball containing the support. The Reshetnyak
quadrilateral inequality gives the 1-Lipschitz bound in first-Wasserstein distance. The Dirac
embedding and the mean are homotopy inverses for both Vietoris–Rips and Čech conventions at
every positive scale. [`KarcherHadamard.lean`](MetricReconstruction/KarcherHadamard.lean),
[`CATZero.lean`](../../lib/TopComb/Convex/CATZero.lean).

**Covers by balls of varying radii.** The metric thickening uses finite subsets of one ball
of the cover as faces. The sufficient curvature and convexity bounds may be imposed at a common
upper bound on all the radii. Under those hypotheses the mean and the Dirac embedding are
homotopy inverses.

| Result | Lean | File |
| --- | --- | --- |
| Adams–Mémoli–Moy–Wang, Theorem B, finite metric spaces. For real p ≥ 1 the strict p-diameter filtration of finite laws has interleaving distance in singular homology at most twice the Gromov–Hausdorff distance between the nonempty spaces. | `powerRips_interleaving_of_edistortion_le`, `powerRips_interleavingDist_le_ghDist` | [`PowerRipsStability.lean`](MetricReconstruction/PowerRipsStability.lean) |
| The critical geodesic Vietoris–Rips metric thickening of `S^n` is `(n + 1)`-connected | `isConnBelow_criticalGeodesicThickening` | [`CriticalConnectivity.lean`](MetricReconstruction/CriticalConnectivity.lean) |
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
| Adams–Mirth, Theorem 4.5. For a Euclidean subset of reach at least τ and 0 < r < τ, the ambient and intrinsic Čech thickenings with open or closed balls are homotopy equivalent to the set; the printed proof gives a strong deformation retraction onto the Dirac copy, which is the form proved here. The paper uses scale 2r. | `PositiveReach.adams_mirth_theorem_4_5_ambient_lt`, `PositiveReach.adams_mirth_theorem_4_5_ambient_le`, `PositiveReach.adams_mirth_theorem_4_5_intrinsic_lt`, `PositiveReach.adams_mirth_theorem_4_5_intrinsic_le` | [`PositiveReachCech.lean`](MetricReconstruction/PositiveReachCech.lean) |

### Related results

Stability of persistence diagrams and Hausmann's theorem:

| Result | Lean | File |
| --- | --- | --- |
| Cohen-Steiner, Edelsbrunner and Harer (2007): stability of the diagrams of sublevel sets, distance functions and homology inference | `sublevel_bottleneckDistance_le_norm`, `infDist_bottleneckDistance_le`, `homology_inference` | [`SublevelStability.lean`](MetricReconstruction/SublevelStability.lean) |
| Chazal, de Silva and Oudot (arXiv:1207.3885): q-tameness and stability for Dowker and ambient Čech filtrations | `isQTameReal_dowker`, `isQTameReal_ambientCech`, `ambientCech_bottleneckDistance_le` | [`GeometricComplexStability.lean`](MetricReconstruction/GeometricComplexStability.lean) |
| Stability for metric spaces with functions, after Chazal et al. (2009) | `isQTameReal_functionRips`, `functionRips_bottleneckDistance_le` | [`GeometricComplexStability.lean`](MetricReconstruction/GeometricComplexStability.lean) |
| q-tameness of Vietoris–Rips filtrations and countable dimension in the open convention (arXiv:1207.3885) | `isQTame_vietorisRipsLe_realization`, `rank_homology_vietorisRipsLt_le_aleph0` | [`OpenRipsCountable.lean`](MetricReconstruction/OpenRipsCountable.lean) |
| Hausmann (1995): Vietoris–Rips complexes of complete and compact Riemannian manifolds at small scales | `nonempty_homotopyEquiv_realization_vietorisRipsLt`, `exists_realization_vietorisRipsLt_scale` | [`HausmannRealization.lean`](MetricReconstruction/HausmannRealization.lean) |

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
* `TopComb/MetricThickening/CriticalSphere/`: the proofs of Lemmas 3.6, 3.7 and 3.9, Main
  Theorem (1), Proposition 5.3, Theorem 5.4 and Remark 5.5, the homology shift of Remark 5.6 and
  part of the homology of the rotation quotients, written for this package and moved into the
  library, where they are also used for arXiv:2612.10355. The modules of this package with the
  same file names restate them under the names of this package (see "Layout");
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
The modules of `lib/TopComb/MetricThickening/CriticalSphere/` are replayed by the check of the
library, `../../lib/scripts/verify.sh`.
[`verification.log`](verification.log) is the output of a run.

## Layout

```
MetricReconstruction.lean                   root module; imports the files below
MetricReconstruction/PowerRipsStability.lean    Stability of persistent homology for finite p
MetricReconstruction/Basic.lean             Lemmas 3.6, 3.7, 3.9, thickenings, Main Theorem (1)
MetricReconstruction/Frechet.lean           Remark 4.3
MetricReconstruction/KarcherEnergy.lean     Finite-law energy, existence, and localization
MetricReconstruction/KarcherLocalization.lean Measure-theoretic Karcher mean wrappers
MetricReconstruction/KarcherReconstruction.lean Continuity and reconstruction on proper spaces
MetricReconstruction/KarcherCATZero.lean    Reconstruction on proper CAT(0) spaces
MetricReconstruction/KarcherRadial.lean     Riemannian localization by radial descent
MetricReconstruction/KarcherRiemannian.lean Riemannian reconstruction and ball covers
MetricReconstruction/KarcherRipsRadial.lean  Localization using the support diameter
MetricReconstruction/KarcherRipsReconstruction.lean Strict Vietoris–Rips reconstruction
MetricReconstruction/KarcherPrintedRanges.lean  Riemannian scale bounds for closed Rips, Čech and ball covers
MetricReconstruction/KarcherEndpointRanges.lean  Reconstruction at the endpoint scale bounds
MetricReconstruction/KarcherSupportRange.lean  Čech and ball-cover reconstruction up to the π/3 curvature scale
MetricReconstruction/KarcherRadialProjection.lean  Radial projection and the 5r/4 convexity-radius bound
MetricReconstruction/KarcherSupportRangeFlatTorus.lean  Counterexample at the closed convexity-radius endpoint
MetricReconstruction/KarcherPrintedMinimum.lean  The Karcher mean of Section 4 in the printed form
MetricReconstruction/CompactCurvature.lean  Uniform sectional-curvature upper bound on compact manifolds
MetricReconstruction/CompactConvexityRadius.lean  Positive convexity radius on compact manifolds
MetricReconstruction/LatschevCompact.lean  Compact-manifold reconstruction scales and uniform ball covers
MetricReconstruction/Examples.lean          Remarks 3.8, 5.1
MetricReconstruction/Euclidean.lean         Lemma 5.2 and Lipschitz maps to ℝⁿ
MetricReconstruction/Spheres.lean           Proposition 5.3 for r ≤ π/2 and the Euclidean metric
MetricReconstruction/Circle.lean            Proposition 5.3 for the circle
MetricReconstruction/Reweight.lean          Normalized reweighting of finite laws
MetricReconstruction/FinitePartitionIntegration.lean  Integration of finite partitions of unity
MetricReconstruction/ThickeningHomotopy.lean  Homotopies obtained by mixing laws with a common face
MetricReconstruction/SphereReweight.lean    Proposition 5.3 below the critical radius and open at it
MetricReconstruction/SphereCritical.lean    Proposition 5.3 on the geodesic critical complement
MetricReconstruction/SphereChordal.lean     Proposition 5.3 for the chordal metric
MetricReconstruction/CriticalMean.lean      Inradius and mean estimates at the critical radius
MetricReconstruction/CriticalDisks.lean     The disk family over the simplex parameter space
MetricReconstruction/CriticalOuter.lean     Retraction of the barycenter superlevel set
MetricReconstruction/DiskJoin.lean          The join as a pushout along a sphere projection
MetricReconstruction/CriticalJoin.lean      The critical thickening as a join
MetricReconstruction/SimplexFrames.lean     Linear isometries between labeled regular simplices
MetricReconstruction/SimplexRotations.lean  The alternating subgroup of the rotation group
MetricReconstruction/SimplexModuli.lean     The homeomorphism from the rotation quotient
MetricReconstruction/Theorem54General.lean  Theorem 5.4 for both metrics
MetricReconstruction/Theorem54.lean         Theorem 5.4 for the circle, Remark 5.5
MetricReconstruction/CircleAdjunction.lean  Solid-torus attachment in Remark 5.5
MetricReconstruction/TetrahedralAbelianization.lean  Abelianization of the binary tetrahedral group
MetricReconstruction/TetrahedralFirstHomology.lean  H₁ of the binary tetrahedral spherical space form
MetricReconstruction/TetrahedralQuotient.lean  Identification of the tetrahedral rotation quotient
MetricReconstruction/JoinSphereHomology.lean  Reduced homology shift and H₄ at the critical two-sphere scale
MetricReconstruction/TetrahedralHomology.lean  Remaining integral homology groups at the critical two-sphere scale
MetricReconstruction/RotationQuotientHomology.lean  Dimension bounds and rational homology of rotation quotients
MetricReconstruction/RotationQuotientFirstHomology.lean  First integral homology in dimensions n ≥ 3
MetricReconstruction/RotationQuotientTopHomology.lean  Top integral homology and the shifts
MetricReconstruction/RotationQuotientSecondHomology.lean  Second rational homology vanishing
MetricReconstruction/RotationQuotientCubicRelabelling.lean  Ordered pairs of cubic generators
MetricReconstruction/RotationQuotientCrossPair.lean  Double transpositions on a common set of four vertices
MetricReconstruction/RotationQuotientCubicInversions.lean  Involutions in the pointwise stabilizer of three vertices
MetricReconstruction/RotationQuotientCubicLifts.lean  Cubic lifts reversed by conjugation
MetricReconstruction/RotationQuotientSecondSplitBasic.lean  Cubic normal form and splitting by counting
MetricReconstruction/RotationQuotientSecondSplit.lean  Central extensions with kernel of exponent two
MetricReconstruction/RotationQuotientSecondSplitOdd.lean  Central extensions with kernel of odd exponent
MetricReconstruction/RotationQuotientSecondOdd.lean  Prime factors of second homology annihilators
MetricReconstruction/RotationQuotientSecondOddConsequences.lean  Duality and shifts under the splitting criterion
MetricReconstruction/RotationQuotientSecondAllPrimes.lean  Splitting at every prime for n ≥ 6
MetricReconstruction/RotationQuotientSecondAll.lean  Integral second homology and codimension three for n ≥ 6
MetricReconstruction/RotationQuotientSecondCoefficients.lean  Abelian coefficients in degree two and codimension two
MetricReconstruction/RotationQuotientIntegralStable.lean  Integral fourth homology and shifted torsion bounds
MetricReconstruction/RotationQuotientIntegralStableDuality.lean  Fourth cohomology and codimension-four homology
MetricReconstruction/RotationQuotientIntegralCodimensionOne.lean  Integral and rational homology one degree below the top
MetricReconstruction/RotationQuotientIntegralCohomology.lean  The first two integral cohomology groups
MetricReconstruction/RotationQuotientCodimensionTwo.lean  Rational vanishing and integral torsion bound in codimension two
MetricReconstruction/RotationQuotientDualityBockstein.lean  Finite-coefficient model for codimension-two torsion
MetricReconstruction/RotationQuotientRationalFour.lean  Rational vanishing and Betti-number relations at n = 4
MetricReconstruction/RotationQuotientRationalTenKunneth.lean  Equality of homology maps on products
MetricReconstruction/RotationQuotientRationalTenMV.lean  Mayer–Vietoris ranks for matching surjections
MetricReconstruction/RotationQuotientRationalTen.lean  Spin orbit rank formula and the Betti table at n = 9
MetricReconstruction/RationalPrimitiveObstruction.lean  Pullbacks of primitive classes
MetricReconstruction/RotationQuotientRationalTwelveInclusion.lean  Homology of the Spin subgroup inclusion
MetricReconstruction/RotationQuotientRationalTwelve.lean  Twelfth rational homology for n ≥ 10
MetricReconstruction/RotationQuotientRationalThirteen.lean  Thirteenth rational homology for n ≥ 8
MetricReconstruction/JoinSphereHomologyCoefficients.lean  Join shifts with arbitrary abelian coefficients
MetricReconstruction/RotationQuotientSecondExceptional.lean  Degree two and codimension two with abelian coefficients at n = 3, 4, 5
MetricReconstruction/RotationQuotientSecondExceptionalShifts.lean  Critical thickening groups with abelian coefficients at n = 4, 5
MetricReconstruction/RotationQuotientIntegralFourth.lean  Finite character duality and torsion in degree three
MetricReconstruction/RotationQuotientIntegralPrimeChains.lean  Tate cohomology of cycles and fourth homology of coinvariants
MetricReconstruction/RotationQuotientIntegralPrimeFourth.lean  Fourth homology of the binary simplex group and cyclic transfer
MetricReconstruction/RotationQuotientIntegralPrimeThird.lean  Deck group annihilators for third homology torsion
MetricReconstruction/RotationQuotientRationalFactorRank.lean  Rank identities for exact cup multiplication
MetricReconstruction/RotationQuotientRationalFactorEleven.lean  Primitive classes and degree-ten products in Spin(11)
MetricReconstruction/RotationQuotientRationalElevenNumerical.lean  Rank equations for the orbit over the ten-sphere
MetricReconstruction/RotationQuotientRationalEleven.lean  Wang sequence and the full rational Betti table at n = 10
MetricReconstruction/RotationQuotientRationalSpinTwelve.lean  The full rational Betti table at n = 11
MetricReconstruction/RotationQuotientRationalFourteenSlant.lean  Slant products and surjectivity of pullbacks
MetricReconstruction/RotationQuotientRationalFourteen.lean  Fourteenth rational homology for n ≥ 8
MetricReconstruction/CriticalConnectivity.lean  Connectivity of the critical geodesic thickening
MetricReconstruction/Realization.lean       Propositions 6.1, 6.2
MetricReconstruction/LocallyFinite.lean     Proposition 6.3, Corollary 6.4, Main Theorem (2)
MetricReconstruction/Nerve.lean             Remarks 6.5, 6.7, Proposition 6.6, Main Theorem (3)
MetricReconstruction/DiscreteReconstruction.lean  Corollary 6.8 for finite targets
MetricReconstruction/LatschevSpecialCase.lean  Enclosing radius and common Rips neighbors
MetricReconstruction/LatschevGeometry.lean  Circumcenters and nested Rips faces
MetricReconstruction/LatschevSubdivision.lean  Subdivision homotopy from nested centers
MetricReconstruction/LatschevFinite.lean    Reconstruction for finite closed Rips approximants
MetricReconstruction/LatschevFiniteScale.lean  Finite approximation in both conventions using Gromov–Hausdorff distance
MetricReconstruction/LatschevGeneralRealization.lean  Homotopies on weak realizations and comparison on discrete metric spaces
MetricReconstruction/LatschevGeneralSubdivision.lean  Subdivision homotopies on arbitrary vertex sets
MetricReconstruction/LatschevGeneral.lean  Closed ordinary Rips reconstruction
MetricReconstruction/LatschevGeneralMetric.lean  Open and closed Rips thickening reconstruction for arbitrary approximants
MetricReconstruction/Persistence.lean       Corollary 6.10
MetricReconstruction/OpenRipsWeakEquivalence.lean  Canonical weak homotopy equivalence and open Rips persistence
MetricReconstruction/RipsOpenBarcode.lean  Exact finite open Rips barcodes and stability in every degree
MetricReconstruction/PersistenceEssentialFinite.lean  Finite interval sum matching with infinite deaths
MetricReconstruction/RipsDiagramStability.lean  All-degree bottleneck stability of open and closed Rips thickenings
MetricReconstruction/PersistenceTameDiagramStability.lean  Algebraic stability of full undecorated q-tame diagrams
MetricReconstruction/PersistenceRealLineDiagram.lean  Diagrams of persistence modules indexed by the real numbers
MetricReconstruction/PersistenceRealLineStability.lean  Algebraic stability for modules indexed by the real numbers
MetricReconstruction/PersistenceRealLineExistence.lean  Existence and uniqueness of these diagrams
MetricReconstruction/PersistenceTameFullDiagram.lean  Full diagram and independent bottleneck bounds for its two parts
MetricReconstruction/PersistenceTameTruncation.lean  Common upper truncation and preservation of bars before the cutoff
MetricReconstruction/PersistenceTameFiniteDiagramStability.lean  Canonical diagram matching for eventually zero q-tame modules
MetricReconstruction/PersistenceTameGridMatching.lean  Grid approximation by matching within separated cells
MetricReconstruction/PersistenceTameGridCount.lean  Multiplicity of a grid barcode endpoint pair
MetricReconstruction/PersistenceTameEssentialMatching.lean  Same-cost matching of the essential rank levels
MetricReconstruction/PersistenceTameEssential.lean  Essential ranks, births, and multiplicities
MetricReconstruction/PersistenceTameFiniteDiagram.lean  Finite-death diagram, with birth-zero multiplicities and exact clean rectangle counts
MetricReconstruction/PersistenceTameDiagramPadding.lean  Zero padding and translation of persistence modules
MetricReconstruction/LatschevOpenRealization.lean  Ordinary open Rips reconstruction and open barycentric homotopy equivalences
MetricReconstruction/OpenCoverWeakEquivalence.lean  Local contractibility and weak homotopy comparison via open spanning sets
MetricReconstruction/RotationQuotientFiniteCoefficients.lean  Prime-field comparison for codimension-two homology
MetricReconstruction/KarcherHemisphereRips.lean  Open and closed Rips reconstruction through the hemisphere radius
MetricReconstruction/KarcherHemisphere.lean  Karcher energy gap, uniqueness and Čech and ball-cover reconstruction
MetricReconstruction/Stability.lean         Interleaving bound for Corollary 6.13
MetricReconstruction/Bottleneck.lean        Degree-zero finite bottleneck stability for Corollary 6.13
MetricReconstruction/ThickeningStability.lean  Interleaving stability and q-tameness on totally bounded spaces
MetricReconstruction/RipsRealizationInterleaving.lean  Comparison of ordinary and metric Rips persistence
MetricReconstruction/RipsOpenClosedInterleaving.lean  Open and closed Rips comparison and interleaving stability
MetricReconstruction/CompactDegreeZeroBottleneck.lean  Degree-zero stability on totally bounded spaces
MetricReconstruction/PersistenceTameDiagram.lean  Q-tame shifted images and rectangle counts
MetricReconstruction/PersistenceTameDiagramBox.lean  The interleaving box inequality
MetricReconstruction/PersistenceTameDiagramGrid.lean  Approximation by finite barcodes
MetricReconstruction/PersistenceTameDiagramApproximation.lean  Bottleneck stability of finite approximations
MetricReconstruction/PersistenceTameMatchingLimit.lean  Attainment at finite bottleneck distance
MetricReconstruction/PersistenceTameMatching.lean  Infinite Hall and finite-restriction matching criteria
MetricReconstruction/PersistenceTameDiagramMatching.lean  Local finiteness of the interior diagram bar family
MetricReconstruction/PersistenceTameDiagramPointsExistence.lean  Existence of diagram points in positive-count rectangles
MetricReconstruction/PersistenceTameMatchingComposition.lean  Composition and bounds under approximation
MetricReconstruction/PersistenceTameDiagramPointsRecovery.lean  Exact counts of rectangles with zero boundary multiplicity
MetricReconstruction/PersistenceTameDiagramPoints.lean  Canonical interior multiplicity and local finiteness
MetricReconstruction/RipsOpenBottleneckInterval.lean  Open-birth, closed-death interval modules
MetricReconstruction/RipsOpenBottleneck.lean  Exact open Rips barcodes and finite positive-degree stability
MetricReconstruction/RipsTamePersistence.lean  Q-tame rectangle counts and approximations for Rips thickenings
MetricReconstruction/PersistenceRank.lean  Rank inequalities and discrete rank inversion
MetricReconstruction/PersistenceBarcode.lean  Interval-sum persistence modules
MetricReconstruction/PersistenceDecomposition.lean  Barcode decomposition on a finite line
MetricReconstruction/PersistenceFiniteFiltration.lean  Pullback to the critical scales of a finite metric space
MetricReconstruction/PersistenceRipsBarcode.lean  Rips barcode endpoints in metric scale
MetricReconstruction/PersistenceMatching.lean  Matching ordered finite bar families
MetricReconstruction/PersistenceInterleavingMatching.lean  Induced matching for injective barcode morphisms
MetricReconstruction/PersistenceEpimorphismMatching.lean  Induced matching for surjective barcode morphisms
MetricReconstruction/PersistenceStability.lean  Persistence images and composition of induced matchings
MetricReconstruction/PersistenceImageBarcode.lean  Barcode decomposition of pointwise images
MetricReconstruction/PersistenceDelay.lean  Translation of a barcode and the interleaving morphism
MetricReconstruction/PersistenceBottleneck.lean  Algebraic bottleneck bound for finite bars
MetricReconstruction/RipsBottleneck.lean  Finite Rips bottleneck stability in positive degree
MetricReconstruction/OrdinaryRipsMatching.lean   Homology of two contractible layers joined by matching edges
MetricReconstruction/OrdinaryRipsC1.lean    Ordinary Rips homology for Example C.1
MetricReconstruction/OrdinaryRipsC2.lean    Ordinary Rips homology for Example C.2
MetricReconstruction/OrdinaryRipsC3.lean    Finite orbit sample wedges and homology vanishing for Example C.3
MetricReconstruction/OrdinaryRipsCircleRetraction.lean  Threshold maps and two-orbit inclusions
MetricReconstruction/OrdinaryRipsTriangularBasis.lean   Triangular spanning criterion over ℤ
MetricReconstruction/OrdinaryRipsCircleHomology.lean   Integral second homology of the critical circle Rips complex
MetricReconstruction/OrdinaryRipsCircleWedge.lean      Wedge equivalence for Example C.3
MetricReconstruction/GromovHausdorff.lean   Lemma A.1, Remark A.2, Lemma A.3 (≤)
MetricReconstruction/LemmaA3Example.lean    the example for Lemma A.3
MetricReconstruction/CommonSpace.lean       thickenings inside the thickening of a common space
MetricReconstruction/Crushing.lean          Lemma B.1
MetricReconstruction/CrushingExamples.lean  Examples C.1, C.2
MetricReconstruction/Completeness.lean      Theorems D.1, D.2
Audit.lean                                  statements and axiom checks
scripts/verify.sh                           verification of this package
MetricReconstruction/OpenReconstruction.lean    Reconstruction on a half-open scale interval
MetricReconstruction/OpenVietoris.lean          Open covers, ambient Čech and induced maps
MetricReconstruction/PositiveReach.lean         Euclidean Rips thickenings below the reach
MetricReconstruction/PositiveReachCech.lean     Čech reconstruction below the reach
MetricReconstruction/RealPersistence.lean              persistence modules over the real numbers
MetricReconstruction/SublevelStability.lean            stability for sublevel sets of functions
MetricReconstruction/GeometricComplexStability.lean    stability for Dowker, Čech and witness complexes
MetricReconstruction/OpenRipsCountable.lean            Vietoris–Rips homology of totally bounded spaces
MetricReconstruction/HausmannRealization.lean          Hausmann's theorem for Riemannian manifolds
```

The following modules restate results proved in the modules of
[`lib/TopComb/MetricThickening/CriticalSphere/`](../../lib/TopComb/MetricThickening/CriticalSphere/)
with the same file name, under the names of this package (namespace `TopComb.CriticalSphere` in the
library): `Basic`, `Circle`, `CriticalConnectivity`, `CriticalDisks`, `CriticalJoin`,
`CriticalMean`, `CriticalOuter`, `DiskJoin`, `JoinSphereHomology`, `JoinSphereHomologyCoefficients`,
`RationalLowDegreeProducts`, `Reweight`, `RotationQuotientCodimensionTwo`,
`RotationQuotientFiniteCW`, `RotationQuotientFirstHomology`, `RotationQuotientGroupHomology`,
`RotationQuotientHomology`, `RotationQuotientIntegralCodimensionOne`,
`RotationQuotientIntegralRank`, `RotationQuotientRationalFive`, `RotationQuotientRationalFour`,
`RotationQuotientRationalSeven`, `RotationQuotientRationalSix`, `RotationQuotientSecondHomology`,
`RotationQuotientSpinFiveIntegral`, `RotationQuotientThirdCore`, `RotationQuotientThirdIntegral`,
`RotationQuotientTopHomology`, `SimplexFrames`, `SimplexModuli`, `SimplexRotations`,
`SphereChordal`, `SphereCritical`, `SphereReweight`, `Spheres`, `TetrahedralAbelianization`,
`TetrahedralFirstHomology`, `TetrahedralHomology`, `TetrahedralQuotient`, `Theorem54`,
`Theorem54General`.

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI
coding agents under the direction of Florian Frick. Its correctness is checked by machine (build,
axiom audit, kernel replay); the correspondence of the Lean statements with the paper is
described above.
