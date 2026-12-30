# Torus weights and symmetric restrictions of forms and norms

**Resolves two conjectures of Finashin and Kharlamov on linear subspaces of hypersurfaces.**

This package contains new results. The labels (Theorem A, Lemma 2.1, …) are those of a manuscript with
the same title that has not been published in a journal or on the arXiv. The package has the definitions and statements (a)–(c) of the
introduction, Theorems A–F, and the lemmas, propositions and remarks of Sections 2–6. The rest is
listed under "Not formalized".

Every result is proved without `sorry` and without literature hypotheses, and depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`. Names without a namespace are in `SymRestr`.
[`formalization.yaml`](formalization.yaml) records the same information in machine-readable form.

## Results

| Paper | Lean | File |
| --- | --- | --- |
| Theorem A, upper bound for fields | `theorem_A_fields` | [`TheoremAUpper.lean`](SymRestr/TheoremAUpper.lean) |
| Theorem A, upper bound for forms | `theorem_A_upper`, `threshold_torus_le` | [`TheoremAUpper.lean`](SymRestr/TheoremAUpper.lean) |
| Theorem A, dimension count | `theorem_A_lower`, `not_alwaysRestricts_torus` | [`TorusLower.lean`](SymRestr/TorusLower.lean) |
| Rank of `E_d` | `two_mul_card_weightIndex`, `finrank_quotient_torus` | [`TorusLower.lean`](SymRestr/TorusLower.lean) |
| (2.1), zeros and equivariance | `formSection_eq_zero_iff`, `formSection_comp` | [`Section.lean`](SymRestr/Section.lean) |
| Lemma 2.1(i), for the torus | `exists_torus_restriction`, `exists_coeffForm_eq_zero` | [`TheoremAUpper.lean`](SymRestr/TheoremAUpper.lean) |
| Lemma 2.1(ii) | `lemma_2_1_ii` | [`Section.lean`](SymRestr/Section.lean) |
| Lemma 2.1(ii), for other equivariant surjections | `isOpen_dense_no_restriction` | [`GenericForms.lean`](SymRestr/GenericForms.lean) |
| Remark after Lemma 2.1, convex bodies | `eventually_isSmoothConvexBody`, `exists_smoothConvexBodies` | [`ConvexForms.lean`](SymRestr/ConvexForms.lean), [`Section.lean`](SymRestr/Section.lean) |
| Lemma 2.2(i) | `mul_stiefelProd_not_mem` | [`Ideal.lean`](SymRestr/Lib/Torus/Ideal.lean) |
| Invariant forms of the torus | `isInvariant_torus_iff` | [`Weights.lean`](SymRestr/Weights.lean) |
| Torus weights on forms | `weightMap_surjective`, `weightMap_eq_zero_iff`, `weightMap_comp_rotation` | [`Weights.lean`](SymRestr/Weights.lean) |
| (2.4), degree in every variable | `degreeOf_prod_weight` | [`TheoremAUpper.lean`](SymRestr/TheoremAUpper.lean) |
| Theorem of Klartag and Novikov | `klartag_novikov`, `exists_zero_signs` | [`SignChanges.lean`](SymRestr/SignChanges.lean) |
| (2.5) | `sign_restriction`, `sign_restriction_forms` | [`SignChanges.lean`](SymRestr/SignChanges.lean) |
| Lemma 3.1 | `lemma_3_1` | [`AlternatingProducts.lean`](SymRestr/AlternatingProducts.lean) |
| Theorem B(i), upper bound | `theorem_B_i_fields`, `theorem_B_i_upper` | [`TheoremB.lean`](SymRestr/TheoremB.lean) |
| Theorem B(i), lower bound | `theorem_B_i_lower` | [`TheoremB.lean`](SymRestr/TheoremB.lean) |
| Theorem B(i), values of `n_{T²}` | `theorem_B_i_odd`, `theorem_B_i_even`, `theorem_B_i_quartics`, `theorem_B_i_sextic` | [`TheoremB.lean`](SymRestr/TheoremB.lean) |
| Theorem B(ii) | `theorem_B_ii`, `theorem_B_ii_fields`, `theorem_B_ii_lower`, `four_mul_tau` | [`TheoremBOdd.lean`](SymRestr/TheoremBOdd.lean) |
| Theorem B(ii), cubic and quintic forms | `tau_cubic`, `tau_quintic` | [`TheoremBOdd.lean`](SymRestr/TheoremBOdd.lean) |
| Theorem B(iii), upper bound | `theorem_B_iii_fields`, `theorem_B_iii_upper` | [`TheoremBQuadratic.lean`](SymRestr/TheoremBQuadratic.lean) |
| Theorem B(iii), lower bound | `theorem_B_iii_lower` | [`TheoremBQuadratic.lean`](SymRestr/TheoremBQuadratic.lean) |
| Theorem B(iii), values of `n_{Tˢ}` | `theorem_B_iii_odd`, `theorem_B_iii_even` | [`TheoremBQuadratic.lean`](SymRestr/TheoremBQuadratic.lean) |
| Remark 3.3 | `remark_3_3_fields`, `remark_3_3_upper`, `remark_3_3_lower`, `remark_3_3_odd`, `remark_3_3_sextic` | [`Constancy.lean`](SymRestr/Constancy.lean) |
| Introduction, (a) | `intro_a`, `intro_a_generic`, `intro_a_convex` | [`QuarticForms.lean`](SymRestr/QuarticForms.lean) |
| Introduction, (c) | `intro_c`, `intro_c_generic`, `intro_c_convex` | [`QuarticForms.lean`](SymRestr/QuarticForms.lean) |
| Convex bodies for Theorem B and Remark 3.3 | `theorem_B_i_convex`, `theorem_B_iii_convex`, `remark_3_3_convex` | [`QuarticForms.lean`](SymRestr/QuarticForms.lean) |
| Theorem A, `s = 1` | `theorem_A_one` | [`TheoremAPlanes.lean`](SymRestr/TheoremAPlanes.lean) |
| Theorem A, common planes for `s = 1` | `exists_common_plane`, `exists_common_plane_even`, `exists_common_plane_odd` | [`TheoremAPlanes.lean`](SymRestr/TheoremAPlanes.lean) |
| Common compressions of symmetric matrices | `compression_iff` | [`TheoremAPlanes.lean`](SymRestr/TheoremAPlanes.lean) |
| Theorem A, order `Θ_d(s + ms^{d-1})` | `theorem_A_order` | [`TheoremAOrder.lean`](SymRestr/TheoremAOrder.lean) |
| Theorem A, ratio of the bounds | `theorem_A_ratio`, `theorem_A_ratio_tendsto`, `lowerBound_le_threshold` | [`TheoremAOrder.lean`](SymRestr/TheoremAOrder.lean) |
| Asymptotics of `D_d(s)` | `weightDegree_asymptotic`, `torusRank_asymptotic` | [`TheoremAOrder.lean`](SymRestr/TheoremAOrder.lean) |
| Lemma 4.1 | `lemma_4_1`, `lemma_4_1_disjoint`, `lemma_4_1_unique`, `lemma_4_1_quadratic` | [`OneCircle.lean`](SymRestr/OneCircle.lean) |
| Theorem C, upper bound for odd `m` | `theorem_C_upper`, `theorem_C_fields` | [`TheoremC.lean`](SymRestr/TheoremC.lean) |
| Theorem C, lower bound for all `m` | `theorem_C_lower`, `le_threshold_circle_quadratic` | [`TheoremC.lean`](SymRestr/TheoremC.lean) |
| Theorem C, threshold for odd `m` | `theorem_C`, `threshold_circle_quadratic` | [`TheoremC.lean`](SymRestr/TheoremC.lean) |
| Proposition 4.2 | `proposition_4_2_fields`, `proposition_4_2_lower`, `threshold_circle_quartic` | [`QuarticCircle.lean`](SymRestr/QuarticCircle.lean) |
| Introduction, (b) | `introduction_b`, `introduction_b_convex` | [`QuarticCircle.lean`](SymRestr/QuarticCircle.lean) |
| Theorem C, upper bound | `theorem_C_all_upper`, `theorem_C_all_fields`, `theorem_C_fields_even` | [`TheoremCEven.lean`](SymRestr/TheoremCEven.lean) |
| Theorem C, threshold | `theorem_C_all`, `threshold_circle_quadratic_all` | [`TheoremCEven.lean`](SymRestr/TheoremCEven.lean) |
| Inscribed rectangles and sign changes | `exists_rectangle_iff`, `common_rectangles_iff`, `common_squares_iff` | [`Squares.lean`](SymRestr/Squares.lean) |
| Proposition 4.3 | `proposition_4_3`, `proposition_4_3_rectangles`, `proposition_4_3_squares` | [`Squares.lean`](SymRestr/Squares.lean) |
| Squares, `m = 2^{a+1}` | `threshold_sign_two_pow`, `common_squares_two_pow`, `exists_no_common_squares`, `threshold_circle_plane` | [`SquaresValues.lean`](SymRestr/SquaresValues.lean) |
| Regular polygons | `circle_of_regular_polygon`, `common_regular_polygons_iff` | [`RegularPolygons.lean`](SymRestr/RegularPolygons.lean) |
| Measure of a cap | `two_mul_toSphere_cap_le` | [`CapMeasure.lean`](SymRestr/Lib/CapMeasure.lean) |
| Proposition 6.3 | `proposition_6_3`, `le_dimension` | [`Cylinders.lean`](SymRestr/Cylinders.lean) |
| Theorem F, optimal order for `k = 2` | `theorem_F_order_sharp`, `theorem_F_order_sharp_norms` | [`Cylinders.lean`](SymRestr/Cylinders.lean) |
| Remark 6.4 | `remark_6_4_rank_one`, `remark_6_4`, `remark_6_4_torus` | [`RankOne.lean`](SymRestr/RankOne.lean) |
| Signed count of the zeros of a torus-equivariant map | `exists_isZeroTransversal`, `sum_zeroSign_eq_coeff` | [`Degree.lean`](SymRestr/Lib/SignedCount/Degree.lean), [`Main.lean`](SymRestr/Lib/SignedCount/Main.lean) |
| Lemma 6.1 | `lemma_6_1_i`, `lemma_6_1_i_lipschitz`, `lemma_6_1_ii_contDiff`, `lemma_6_1_ii`, `lemma_6_1_iii` | [`BodyEncoding.lean`](SymRestr/Lib/BodyEncoding.lean) |
| Lemma 6.2 | `lemma_6_2`, `lemma_6_2_forms` | [`JacksonKernel.lean`](SymRestr/Lib/JacksonKernel.lean) |
| Theorem F | `theorem_F` | [`TheoremF.lean`](SymRestr/TheoremF.lean) |
| Theorem F, `k = 2` with the optimal order | `theorem_F_two` | [`TheoremFOrder.lean`](SymRestr/TheoremFOrder.lean) |
| (5.1) | `cumulant_estimate` | [`Cumulant.lean`](SymRestr/Lib/Cumulant.lean) |
| Theorem D, formula, for the coefficient | `theorem_D_formula` | [`TheoremD.lean`](SymRestr/TheoremD.lean) |
| Theorem D, asymptotics, for the coefficient | `theorem_D_asymptotic`, `theorem_D_tendsto` | [`TheoremDAsymptotics.lean`](SymRestr/TheoremDAsymptotics.lean) |
| Theorem D, cubic forms | `realCountCoeff_cubic`, `realCountCoeff_cubic_one`, `realCountCoeff_cubic_two`, `realCountCoeff_cubic_three`, `realCountCoeff_cubic_asymptotic`, `log_realCountCoeff_cubic` | [`TheoremDExamples.lean`](SymRestr/TheoremDExamples.lean) |
| Theorem D, one form | `varV_bounds`, `log_realCountCoeff_one_form` | [`TheoremDExamples.lean`](SymRestr/TheoremDExamples.lean) |
| Lemma 5.1, for the coefficient | `lemma_5_1` | [`TheoremE.lean`](SymRestr/TheoremE.lean) |
| Theorem E, for the coefficient | `theorem_E_asymptotic`, `theorem_E_tendsto` | [`TheoremEAsymptotics.lean`](SymRestr/TheoremEAsymptotics.lean) |
| Consequences of Theorem E | `log_complexCountCoeff_one_form`, `complexCountCoeff_lines`, `log_complexCountCoeff_four` | [`TheoremEExamples.lean`](SymRestr/TheoremEExamples.lean) |
| Rank `321489` and signature `189` | `complexCountCoeff_four_three` | [`TheoremEValue.lean`](SymRestr/TheoremEValue.lean) |
| Generic forms have nondegenerate zero subspaces | `isOpen_dense_forall_isNondegenerateOn` | [`GenericZeros.lean`](SymRestr/Lib/GenericZeros.lean) |
| Number of complex subspaces | `finite_ncard_eq_coeff`, `exists_isOpen_dense_ncard`, `existsUnique_isGenericCount`, `complexSubspaceCount_eq` | [`Count.lean`](SymRestr/ComplexSubspaces/Count.lean) |
| Theorem E | `theorem_E`, `theorem_E_generic` | [`TheoremE.lean`](SymRestr/ComplexSubspaces/TheoremE.lean) |
| Lemma 5.1 for the number of subspaces | `complexSubspaceCount_eq_integral` | [`TheoremE.lean`](SymRestr/ComplexSubspaces/TheoremE.lean) |
| Consequences of Theorem E for the number of subspaces | `log_complexSubspaceCount_one_form`, `complexSubspaceCount_lines`, `complexSubspaceCount_four_three` | [`TheoremE.lean`](SymRestr/ComplexSubspaces/TheoremE.lean) |
| Signed number of real subspaces of dimension 4 | `signed_count_subspaces`, `abs_signed_count_subspaces`, `subspaceSign_eq_frameSign`, `isOpen_dense_nondegenerate_subspaces` | [`Count.lean`](SymRestr/RealSubspaces/Count.lean) |
| Lower bound for the number of real subspaces, cubic forms | `realCountCoeff_le_ncard`, `isOpen_dense_subspaces`, `isOpen_dense_cubic_one`, `isOpen_dense_cubic_two`, `isOpen_dense_cubic_three` | [`Count.lean`](SymRestr/RealSubspaces/Count.lean) |
| Theorem D | `theorem_D`, `theorem_D_count_asymptotic`, `existsUnique_isSignedCount`, `realSubspaceCount_eq` | [`TheoremD.lean`](SymRestr/RealSubspaces/TheoremD.lean) |
| Consequences of Theorem D for the signed number | `realSubspaceCount_cubic`, `realSubspaceCount_cubic_asymptotic`, `log_realSubspaceCount_one_form` | [`TheoremD.lean`](SymRestr/RealSubspaces/TheoremD.lean) |
| Comparison of the complex and the real numbers | `log_complexSubspaceCount_four_real`, `log_complexSubspaceCount_two` | [`TheoremD.lean`](SymRestr/RealSubspaces/TheoremD.lean) |
| Signed count of lines after Theorem A | `signed_count_lines_hypersurface`, `doubleFactorial_le_ncard_lines`, `isOpen_dense_lines_hypersurface`, `signed_count_lines` | [`Lines.lean`](SymRestr/RealSubspaces/Lines.lean) |
| Lemma 2.2(ii) for sections with nondegenerate zeros | `lemma_2_2_ii` | [`Main.lean`](SymRestr/FlagCount/Main.lean) |
| Lemma 2.2(ii) for homogeneous polynomials | `lemma_2_2_ii_linear` | [`Homogeneous.lean`](SymRestr/FlagCount/Homogeneous.lean) |
| (2.2) | `formula_2_3` | [`Main.lean`](SymRestr/FlagCount/Main.lean) |
| Remark 3.2, the coefficients | `remark_3_2` | [`Parity.lean`](SymRestr/FlagCount/Parity.lean) |

**Not formalized:** the existence of a section without zeros in Remark 3.2; the value of the
constant term in the proof of Theorem B(iii); the results of other authors that are only quoted for
comparison; Section 7.

## Definitions

| Paper | Lean | File |
| --- | --- | --- |
| forms `𝒫_d(V)` | `Form` | [`Forms.lean`](SymRestr/Forms.lean) |
| common `G`-symmetric restriction | `IsInvariant`, `HasCommonRestriction` | [`Forms.lean`](SymRestr/Forms.lean) |
| `n_G(d₁, …, dₘ)` | `AlwaysRestricts`, `threshold` | [`Forms.lean`](SymRestr/Forms.lean) |
| continuous field over `G_k⁺(ℝⁿ)` | `OrientedSubspace`, `FormField` | [`Fields.lean`](SymRestr/Fields.lean) |
| continuous field over `G_k(ℝⁿ)` | `UnorientedFormField` | [`Fields.lean`](SymRestr/Fields.lean) |
| torus `Tˢ` | `CSpace`, `torusRotation`, `torusGroup` | [`Isometries.lean`](SymRestr/Lib/Torus/Isometries.lean), [`Weights.lean`](SymRestr/Weights.lean) |
| `D_d(s)` | `weightDegree` | [`TheoremAUpper.lean`](SymRestr/TheoremAUpper.lean) |
| `rk E_d` | `torusRank` | [`TorusLower.lean`](SymRestr/TorusLower.lean) |
| orthogonal complex structure, `e^{tJ}`, circle | `IsOrthogonalComplexStructure`, `expCircle`, `circleGroup` | [`OneCircle.lean`](SymRestr/OneCircle.lean) |
| `p₊(n)`, `ρ(p)` | `pPlus`, `rho` | [`Numbers.lean`](../../lib/TopComb/PhaseRetrieval/Numbers.lean) |
| inscribed rectangle | `IsInscribedRectangle` | [`Squares.lean`](SymRestr/Squares.lean) |
| vertices of a regular polygon | `polygonVertex` | [`RegularPolygons.lean`](SymRestr/RegularPolygons.lean) |
| zero subspaces of real and complex forms | `realZeroSubspaces`, `zeroSubspaces` | [`Defs.lean`](SymRestr/RealSubspaces/Defs.lean), [`Frames.lean`](SymRestr/ComplexSubspaces/Frames.lean) |
| nondegenerate zero subspace | `IsNondegenerateOn` | [`GenericZeros.lean`](SymRestr/Lib/GenericZeros.lean) |
| local sign of a real zero subspace | `subspaceSign` | [`Defs.lean`](SymRestr/RealSubspaces/Defs.lean) |
| `N_ℝ(d₁, …, dₘ)` | `IsSignedCount`, `realSubspaceCount` | [`TheoremD.lean`](SymRestr/RealSubspaces/TheoremD.lean) |
| `N_ℂ(d₁, …, dₘ; k)` | `IsGenericCount`, `complexSubspaceCount` | [`Count.lean`](SymRestr/ComplexSubspaces/Count.lean) |
| complex forms on `ℂⁿ` | `CForm` | [`Forms.lean`](SymRestr/ComplexSubspaces/Forms.lean) |
| `Fl_{n,s}` as a quotient, sections, signs of zeros | `stiefelFrames`, `IsStiefelEquivariant`, `stiefelSign` | [`Stiefel.lean`](SymRestr/FlagCount/Stiefel.lean), [`Extension.lean`](SymRestr/FlagCount/Extension.lean), [`Main.lean`](SymRestr/FlagCount/Main.lean) |
| coefficient for `N_ℝ(d₁, …, dₘ)` | `realCountCoeff` | [`TheoremD.lean`](SymRestr/TheoremD.lean) |
| `c_d`, `g_d`, `v_d` | `factorC`, `polyG`, `varV` | [`TheoremD.lean`](SymRestr/TheoremD.lean) |
| coefficient for `N_ℂ(d₁, …, dₘ; k)` | `complexCountCoeff` | [`TheoremE.lean`](SymRestr/TheoremE.lean) |
| `M_d`, `a_d`, `a` | `monomialCount`, `varA`, `varASum` | [`TheoremE.lean`](SymRestr/TheoremE.lean), [`TheoremECharacteristic.lean`](SymRestr/TheoremECharacteristic.lean) |
| continuous field of convex bodies over `G_k⁺(ℝⁿ)`, `G_k(ℝⁿ)` | `BodyField`, `UnorientedBodyField` | [`BodyFields.lean`](SymRestr/BodyFields.lean) |
| norm, `‖y‖_K` | `IsNorm`, `BodyField.gauge` | [`InvariantNorm.lean`](SymRestr/Lib/InvariantNorm.lean), [`BodyFields.lean`](SymRestr/BodyFields.lean) |
| orthogonal decomposition into planes, `SO(W₁) × ⋯ × SO(Wₛ)` | `IsPlaneDecomposition`, `IsPlaneRotation` | [`PlaneRotations.lean`](SymRestr/PlaneRotations.lean) |
| `Ψ_L(u) = dist(Ru, L)²` | `encoding` | [`BodyEncoding.lean`](SymRestr/Lib/BodyEncoding.lean) |
| origin-symmetric convex body, common round section | `IsSymmetricConvexBody`, `HasCommonRoundSection` | [`Cylinders.lean`](SymRestr/Cylinders.lean) |
| sign changes, `D^±_d(k)` | `signGroup`, `signDegree` | [`SignChanges.lean`](SymRestr/SignChanges.lean) |

**Forms.** A form of degree `d` on a Euclidean space is a function `y ↦ M(y, …, y)` for a
multilinear form `M` in `d` variables. On `ℝⁿ` these are the homogeneous polynomials of degree `d`
(`mem_formSpace_iff_polynomial`).

**Fields.** A field of forms is continuous if `P_{X(ℝᵏ)} ∘ X` depends continuously on the linear
isometry `X : ℝᵏ → ℝⁿ`, where `X(ℝᵏ)` has the orientation given by `X`. This is continuity for the
topology of the Grassmannian as a quotient of the space of isometries.

**Fields of convex bodies.** Continuity means that the convex body `X⁻¹(K(X(ℝᵏ)))` in `ℝᵏ` depends
continuously on the linear isometry `X : ℝᵏ → ℝⁿ` in the Hausdorff metric. The norm `‖y‖_K` is
Mathlib's Minkowski functional.

**The space `ℝ^{2s}`.** It is `ℂˢ` with its real inner product, as in Section 2.3.

**`p₊(n)`.** In the library it is defined with positive semidefinite matrices. The least number of
positive definite matrices is the same (`pPlus_posDef_isLeast`).

**`n_G(d₁, …, dₘ)`.** The number is an infimum in `ℕ`; it is `0` if no `n` has the property.

## Differences from the paper

**Section 1.** The group `G` is any group of linear isometries, not necessarily closed. The degrees
`dᵢ` may be `0`, and the number `m` of forms may be `0`.

**(2.1).** The section takes values in the quotient of the forms by the invariant forms, in place of
the orthogonal complement of the invariant forms.

**Lemma 2.1(i).** The hypothesis is not stated by a class in the cohomology of the flag manifold.
For the torus it says that the product of the linear forms of all weights, times
`∏ xᵢ ∏_{i<j} (xᵢ² - xⱼ²)`, does not lie in the ideal `(x₁ⁿ, …, xₛⁿ)` of `ℚ[x₁, …, xₛ]`. For the
group of sign changes the criterion is `exists_zero_signs`.

**Lemma 2.1(ii).** In place of the group `H` the statement has a linear space `𝔥` of skew operators
whose exponentials normalize `G`. For the Lie algebra of `H` the number
`kn - k(k+1)/2 - dim 𝔥` is the dimension of the base.

**Theorem A.** The dimension count is stated as `2sn < ∑ᵢ rk E_{dᵢ} + 2s(s+1)`, that is,
`∑ᵢ rk E_{dᵢ} > 2s(n - s - 1)`.

**Remark after Lemma 2.1.** That `{P ≤ 1}` is a smooth strictly convex body means that it is compact
and strictly convex with `0` in its interior, and that the polynomial `P` has no critical point on
its boundary `{P = 1}` (`IsSmoothConvexBody`).

**Lemma 2.2(i).** A nonzero polynomial whose monomials `x₁^{a₁} ⋯ xₛ^{aₛ}` satisfy `aⱼ ≤ n - 2j`
does not lie in the ideal `(x₁ⁿ, …, xₛⁿ)` after multiplication by `∏ xᵢ ∏_{i<j} (xᵢ² - xⱼ²)`.

**Theorem B.** The degrees `2rᵢ` may be `0`. In (ii) the number `τ` is the natural number `tau d`,
with `4τ = ∑ᵢ C(dᵢ + 3, 3)` for odd degrees (`four_mul_tau`). `theorem_B_i_even` and
`theorem_B_iii_even` hold for any parity; they are the statements for even `A` and even `m`.

**Theorem A, asymptotics.** The order `Θ_d(s + ms^{d-1})` means that constants `c, C > 0` depending
only on `d` bound the quotient from below and above. The ratio of the bounds differs from `d` by at
most `K_d / s`, uniformly in `m ≥ 1`.

**Lemma 4.1.** The bijection between `Λ` and `(V, J)` is stated as existence and uniqueness in both
directions. The extension `q_ℂ` is defined through `q` on real and imaginary parts; for
`q(y) = ∑ a_{jk} y_j y_k` it is `∑ a_{jk} z_j z_k` (`complexQuad_eq_sum`).

**Theorem C.** The condition `n ≥ ⌈((m+3)r + m + 1)/2⌉` is written `(m+3)r + m + 1 ≤ 2n` in the
statement `theorem_C_all_fields`. The theorems of `TheoremC.lean` are for odd `m`, except for the
lower bound, those of `TheoremCEven.lean` for all `m ≥ 1`.

**Regular polygons.** The threshold `m + 2` is necessary also if the polygons in the common plane
may be rotated individually (`le_of_common_regular_polygons`).

**Lemma 2.2(ii), (2.2).** The integral over `Fl_{n,s}` is not defined in Lean. For a product of
`s(n - s - 1)` integral linear forms it is replaced by the signed number of the zeros of a section
of the corresponding sum of line bundles, that is, of an equivariant map on the Stiefel manifold
with nondegenerate zeros. For all homogeneous polynomials the formula is stated as the only linear
functional with these values (`lemma_2_2_ii_linear`). The sign is `+` for the orientation used in
`stiefelSign`. That this orientation depends continuously on the flag is explained there, but it is
not a theorem.

**Remark 3.2.** `remark_3_2` says that both coefficients vanish and that the signed number of zeros
is `0`.

**Theorem D.** `N_ℝ(d₁, …, dₘ)` is the absolute value of the sum of the local signs, for all forms
such that every zero subspace of dimension 4 is nondegenerate. The local sign is the sign of the
determinant of `Hom(V, V^⊥) → ⨁ Sym^{dᵢ} V*` in orthonormal frames; no Euler class of a bundle is
used. That the assumption holds for an open dense set of forms is a separate theorem
(`isOpen_dense_nondegenerate_subspaces`). The number is equal to `realCountCoeff d`, the absolute
value of the difference of two coefficients in (2.2) for `x² e(E)`. If all degrees are `1`, then
`b = 0` and `[t^{b/2-1}]g` is `0`.

**Lines after Theorem A.** `signed_count_lines` is for several forms of odd degrees, with the number
`∏ dᵢ!!`.

**Lemma 5.1, Theorem E.** The left side of Lemma 5.1 is the coefficient of `(y₁ ⋯ y_k)^{n-1}` in
`Φ ∏_{i≠j} (yᵢ - yⱼ)`, divided by `k!`, and `Φ` is any polynomial. `complexCountCoeff k d` is this
coefficient for `Φ = ∏ F_{dᵢ}`. `N_ℂ(d₁, …, dₘ; k)` is the number of subspaces for an open dense set
of tuples of forms; that this number exists and is equal to the coefficient is proved
(`existsUnique_isGenericCount`, `complexSubspaceCount_eq`), not quoted. The results hold for
`k ≥ 1`.

**Asymptotics.** That a statement is uniform in the number of forms and their degrees is expressed
by a bound that depends only on `ε`, and also by a limit along a filter on the tuples of all
lengths.

**Lemma 6.1.** It holds in every finite-dimensional Euclidean space, also for `R₀ = 0`.

**Lemma 6.2.** The function `ψ` is continuous, and its derivative along every unit-speed great
circle exists and is `Γ`-Lipschitz. That `ψ` is `C¹` is not needed.

**Theorem F.** One constant `C_k` serves (i) and (ii). For `k = 2` the statement in (i) includes
`νᵢ(y) = c |y|`.

**Proposition 6.3.** The estimate `n ≥ c_k m ε^{-(k-1)/2}` holds for all `ε > 0`, with
`c_k = ½ 3^{-(k-1)/2}`.

**Remark 6.4.** The parameter is `κ = nC²`, where `C` is the distortion. The norms `νᵢ` may be
seminorms.

Proofs that differ from the text are listed in [`PROOF-DIFFERENCES.md`](PROOF-DIFFERENCES.md).

## Dependencies

This package requires [`lib/`](../../lib/README.md) by path, with Lean `v4.36.0`, Mathlib and
[TauCeti](https://github.com/TauCetiProject/TauCeti) at the revisions pinned there. It uses:

* the cohomology of the classifying space of the torus and the classes of characters
  (`TopComb.TorusWeights`);
* `TopComb.Products.exists_zero_stiefel_of_not_mem_span` for sign changes;
* `TopComb.IsDiffImage` for the dimension count in Lemma 2.1(ii);
* `TopComb/PhaseRetrieval` for phase retrieval by positive definite matrices.

It also requires [`papers/2609.26723`](../../papers/2609.26723/README.md) for the values
`p₊(2^a + 1) = 2^{a+1} + 1` and `p₊(2^a + 2) = 2^{a+1} + 2`.

## Building and checking

```bash
../../scripts/fetch-cache.sh    # prebuilt Mathlib and TauCeti oleans (shared .lake/packages)
lake build                      # this package and the packages it requires
scripts/verify.sh               # build, axiom audit, kernel replay of this package's modules
```

`scripts/verify.sh` builds the package with warnings as errors, runs [`Audit.lean`](Audit.lean)
(the statement of every result and a `#print axioms` guard for each), and replays the modules
of this package through Lean's kernel with `leanchecker`.

## Layout

```
SymRestr/Forms.lean           forms, symmetric restrictions, n_G
SymRestr/Fields.lean          continuous fields of forms over Grassmannians
SymRestr/Products.lean        products of forms, powers of the norm
SymRestr/Polynomials.lean     forms as homogeneous polynomials, complex coordinates
SymRestr/ConvexForms.lean     forms near a power of the norm
SymRestr/GenericForms.lean    generic forms without restrictions of a given kind
SymRestr/Section.lean         the section (2.1), Lemma 2.1(ii)
SymRestr/Weights.lean         torus weights on forms
SymRestr/TheoremAUpper.lean   Theorem A, upper bound
SymRestr/TorusLower.lean      ranks, Theorem A, dimension count
SymRestr/TheoremAPlanes.lean  Theorem A for s = 1, common compressions
SymRestr/TheoremAOrder.lean   Theorem A, asymptotics
SymRestr/AlternatingProducts.lean  Lemma 3.1, criterion for two planes
SymRestr/TheoremB*.lean       Theorem B
SymRestr/Constancy.lean       Remark 3.3
SymRestr/QuarticForms.lean    statements (a) and (c), convex bodies
SymRestr/OneCircle.lean       complex structures, Lemma 4.1
SymRestr/CircleWeights.lean   weights and ranks for one circle
SymRestr/TheoremC*.lean       Theorem C
SymRestr/QuarticCircle.lean   Proposition 4.2, statement (b)
SymRestr/Squares*.lean        inscribed rectangles and squares, Proposition 4.3
SymRestr/RegularPolygons.lean inscribed regular polygons
SymRestr/Cylinders.lean       Proposition 6.3, optimal order in Theorem F
SymRestr/RankOne.lean         Remark 6.4
SymRestr/TheoremD*.lean       Theorem D for the coefficient
SymRestr/TheoremE*.lean       Theorem E for the coefficient, Lemma 5.1
SymRestr/ComplexSubspaces/    number of complex subspaces, Theorem E
SymRestr/RealSubspaces/       signed number of real subspaces and of lines, Theorem D
SymRestr/FlagCount/           Lemma 2.2(ii), (2.2), coefficients in Remark 3.2
SymRestr/BodyFields.lean      continuous fields of convex bodies
SymRestr/PlaneRotations.lean  rotations of orthogonal planes
SymRestr/TheoremF*.lean       Theorem F
SymRestr/SignChanges.lean     sign changes, theorem of Klartag and Novikov
SymRestr/Lib/                 spaces of isometries, local slices, zeros of torus-equivariant maps,
                              constant terms, products of Schur polynomials, caps of spheres,
                              signed counts of zeros (SignedCount/), generic zeros,
                              Lemmas 6.1 and 6.2,
                              forms of a body, (5.1), local limits, a Gaussian integral
Audit.lean                    statements and axiom checks
scripts/verify.sh             verification of this package
```

## License and authorship

Released under the Apache License 2.0 ([`LICENSE`](LICENSE)). The Lean code was written by AI coding
agents under the direction of Florian Frick. Its correctness is checked by machine (build, axiom
audit, kernel replay); the correspondence of the Lean statements with the text is described above.
