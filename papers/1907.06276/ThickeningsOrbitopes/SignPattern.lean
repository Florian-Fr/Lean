module

public import TopComb.MetricThickening.Circle.SignPattern
public import ThickeningsOrbitopes.Arc
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# The sign pattern of the numbers `α_i` (Lemma 19)

For points `t_0, …, t_{2k}` of the circle with no two equal or antipodal, arXiv:1907.06276
(Section 4) considers the numbers `α_i(t_0, …, t_{2k}) = ∏_{j ≠ i} sin(t_j − t_i)`
(`ThickeningsOrbitopes.alphaProd`) and the counts `χ(t_i) = #{t_j ∈ (t_i + π, t_i)_{S¹}}`
(`ThickeningsOrbitopes.chiCount`). Lemma 19: the `α_i` all have the same sign if and only if
`χ(t_i) = k` for all `i` (`ThickeningsOrbitopes.lemma_19`).

The proof follows the paper: `sign α_i = (−1)^{χ(t_i)}`, `Σ_i χ(t_i) = k(2k+1)`, and along the
points in counterclockwise order `χ` increases by at most one from each point to the next. The
last step is shown for all configurations (a point `t_j ≠ t_i` in the half circle clockwise of the
next point `t_{i+1}` is in the half circle clockwise of `t_i`), so the case of points in a
semicircle needs no separate treatment. The counterclockwise order is obtained by sorting the
representatives in `[0, 2π)`.

The proofs are in the library module `TopComb.MetricThickening.Circle.SignPattern` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.alphaProd, reducible]
alias alphaProd := TopComb.CircleThickening.alphaProd

@[inherit_doc TopComb.CircleThickening.chiCount, reducible]
alias chiCount := TopComb.CircleThickening.chiCount

@[inherit_doc TopComb.CircleThickening.sign_prod_eq_neg_one_pow]
alias sign_prod_eq_neg_one_pow := TopComb.CircleThickening.sign_prod_eq_neg_one_pow

@[inherit_doc TopComb.CircleThickening.sin_sub_ne_zero_of_angle]
alias sin_sub_ne_zero_of_angle := TopComb.CircleThickening.sin_sub_ne_zero_of_angle

@[inherit_doc TopComb.CircleThickening.chiCount_eq]
alias chiCount_eq := TopComb.CircleThickening.chiCount_eq

@[inherit_doc TopComb.CircleThickening.sign_alphaProd]
alias sign_alphaProd := TopComb.CircleThickening.sign_alphaProd

@[inherit_doc TopComb.CircleThickening.two_mul_sum_chiCount]
alias two_mul_sum_chiCount := TopComb.CircleThickening.two_mul_sum_chiCount

@[inherit_doc TopComb.CircleThickening.sin_sub_neg_of_gap]
alias sin_sub_neg_of_gap := TopComb.CircleThickening.sin_sub_neg_of_gap

@[inherit_doc TopComb.CircleThickening.neg_one_pow_eq_neg_one_pow_iff]
alias neg_one_pow_eq_neg_one_pow_iff := TopComb.CircleThickening.neg_one_pow_eq_neg_one_pow_iff

@[inherit_doc TopComb.CircleThickening.sign_alphaProd_eq_iff_chiCount]
alias lemma_19 := TopComb.CircleThickening.sign_alphaProd_eq_iff_chiCount

end ThickeningsOrbitopes
