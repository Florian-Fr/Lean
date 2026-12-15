module

public import TopComb.MetricThickening.Circle.Cones
public import ThickeningsOrbitopes.Defs
public import ThickeningsOrbitopes.SignPattern
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# Cones over points of the symmetric moment curve (Lemmas 24, 25, Theorem 26, Remark 27,
Corollary 29)

Section 5 of arXiv:1907.06276 studies how the cones spanned by points of the symmetric moment
curve `sm_{2k}` intersect.

* `ThickeningsOrbitopes.lemma_24`: Farkas' lemma, for a real `m × n` matrix `A` with columns
  `a_i` and `v ∈ ℝ^m`: exactly one of `Ax = v` for some `x ≥ 0`, and `a_iᵀ y ≥ 0` for all `i`
  with `vᵀ y < 0` for some `y`.
* `ThickeningsOrbitopes.lemma_25`: a vector `y` with `u_iᵀ y ≥ 0` and `v_iᵀ y < 0` separates the
  cones over the `u_i` and over the `v_i`: they meet only in `0`.
* `ThickeningsOrbitopes.theorem_26`: for `v_1, …, v_{2k−1}` with no two equal or antipodal and the
  points `u_1, …, u_{4k−2}` of `{v_l} ∪ {v_l + π}` in counterclockwise order, a raked homogeneous
  trigonometric polynomial of degree `2k − 1` vanishes at the `u_i` and has the sign `(−1)^i` on
  `(u_i, u_{i+1})_{S¹}`.
* `ThickeningsOrbitopes.remark_27`: the same in coordinates, with a vector `y ∈ ℝ^{2k}`.
* `ThickeningsOrbitopes.corollary_29`: a nonnegative combination of points `sm_4(t_i)` with the
  `t_i` in an arc of length at most `2π/3` vanishes only if all coefficients vanish.

Lemma 24 is proved by induction on the number of columns (a projection argument), not cited.
Theorem 26 uses the polynomial `∏_l sin(v_l − t)` of the paper, but shows that it is a raked
polynomial of degree exactly `2k − 1` by multiplying out the factors (product-to-sum formulas)
instead of the determinant of Lemma 16; its signs come from the factorization
`sin(v − t) = 2 sin((v − t)/2) sin((v + π − t)/2)`. Corollary 29 is derived from Theorem 5
(`TopComb.Circle.zero_notMem_convexHull_symTrigMoment`), since an arc of length `2π/3` has
diameter less than `4π/5`, instead of from case (i) of Proposition 28.

The proofs are in the library module `TopComb.MetricThickening.Circle.Cones` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.farkas_finset]
alias farkas_finset := TopComb.CircleThickening.farkas_finset

@[inherit_doc TopComb.CircleThickening.farkas_alternative]
alias lemma_24 := TopComb.CircleThickening.farkas_alternative

@[inherit_doc TopComb.CircleThickening.cone_inter_eq_zero_of_separator]
alias lemma_25 := TopComb.CircleThickening.cone_inter_eq_zero_of_separator

@[inherit_doc TopComb.CircleThickening.weights_eq_zero_of_moment_sum_eq_zero]
alias corollary_29 := TopComb.CircleThickening.weights_eq_zero_of_moment_sum_eq_zero

@[inherit_doc TopComb.CircleThickening.prod_sin_sub_top]
alias prod_sin_sub_top := TopComb.CircleThickening.prod_sin_sub_top

@[inherit_doc TopComb.CircleThickening.symTrigMoment_castLE]
alias symTrigMoment_castLE := TopComb.CircleThickening.symTrigMoment_castLE

@[inherit_doc TopComb.CircleThickening.exists_rakedPoly_eq_prod_sin]
alias exists_rakedPoly_eq_prod_sin := TopComb.CircleThickening.exists_rakedPoly_eq_prod_sin

@[inherit_doc TopComb.CircleThickening.rakedPoly_smul]
alias rakedPoly_smul := TopComb.CircleThickening.rakedPoly_smul

@[inherit_doc TopComb.CircleThickening.sin_sub_eq_mul_half]
alias sin_sub_eq_mul_half := TopComb.CircleThickening.sin_sub_eq_mul_half

@[inherit_doc TopComb.CircleThickening.prod_sin_sub_eq_prod_half]
alias prod_sin_sub_eq_prod_half := TopComb.CircleThickening.prod_sin_sub_eq_prod_half

@[inherit_doc TopComb.CircleThickening.sign_prod_sin_half]
alias sign_prod_sin_half := TopComb.CircleThickening.sign_prod_sin_half

@[inherit_doc TopComb.CircleThickening.exists_rakedPoly_alternating_signs]
alias theorem_26 := TopComb.CircleThickening.exists_rakedPoly_alternating_signs

@[inherit_doc TopComb.CircleThickening.exists_momentSeparator_alternating_signs]
alias remark_27 := TopComb.CircleThickening.exists_momentSeparator_alternating_signs

end ThickeningsOrbitopes
