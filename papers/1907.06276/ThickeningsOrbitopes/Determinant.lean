module

public import TopComb.MetricThickening.Circle.Determinant
public import ThickeningsOrbitopes.Defs
public import Batteries.Tactic.Alias

@[expose] public section

/-!
# The determinant of moment vectors (Lemma 16, Corollary 17)

`momentMatrix k t` is the matrix whose columns are the moment vectors
`sm_{2k}(t_j) = TopComb.Circle.symTrigMoment k (t j)`. For `2k` angles its determinant is
`κ ∏_{j<l} sin(t_l − t_j)` with a nonzero constant `κ` depending only on `k` (Lemma 16 of
arXiv:1907.06276, `lemma_16`); deleting the `i`-th column of the matrix of `2k + 1` moment vectors
gives Corollary 17 (`corollary_17`).

The proof follows the paper. Over `ℂ`, a constant matrix (`coeffMatrix k`) turns the rows
`cos(nt), sin(nt)` into the rows `e^{±int}` (`coeffMatrix_mul_momentMatrix`), with the exponents
`2a − (2k − 1)`, `0 ≤ a < 2k`, in increasing order (`expMatrix k t`). Factoring `e^{−(2k−1)it_j}`
from column `j` leaves a Vandermonde matrix in `e^{2it_j}`, and pairing the factors gives
`det (expMatrix k t) = ∏_{j<l} 2i sin(t_l − t_j)` (`det_expMatrix`). The constant `κ` is
`(2i)^{k(2k−1)} / det (coeffMatrix k)`; it is nonzero and real because the determinant is nonzero
at the angles `t_j = jπ/(2k + 1)`. Its absolute value is `2^{2k(k−1)}`, as the paper computes
(`lemma_16_constant`): the rows of `coeffMatrix k` are orthogonal of squared length `2`.

The proofs are in the library module `TopComb.MetricThickening.Circle.Determinant` (namespace
`TopComb.CircleThickening`); the names here are aliases of the library names.
-/

noncomputable section

namespace ThickeningsOrbitopes

@[inherit_doc TopComb.CircleThickening.momentMatrix, reducible]
alias momentMatrix := TopComb.CircleThickening.momentMatrix

@[inherit_doc TopComb.CircleThickening.prod_pairs_mul_eq_pow]
alias prod_pairs_mul_eq_pow := TopComb.CircleThickening.prod_pairs_mul_eq_pow

@[inherit_doc TopComb.CircleThickening.cexp_ofReal_mul_I]
alias cexp_ofReal_mul_I := TopComb.CircleThickening.cexp_ofReal_mul_I

@[inherit_doc TopComb.CircleThickening.expMatrix, reducible]
alias expMatrix := TopComb.CircleThickening.expMatrix

@[inherit_doc TopComb.CircleThickening.det_expMatrix]
alias det_expMatrix := TopComb.CircleThickening.det_expMatrix

@[inherit_doc TopComb.CircleThickening.freqIdx, reducible]
alias freqIdx := TopComb.CircleThickening.freqIdx

@[inherit_doc TopComb.CircleThickening.freqIdx_lt]
alias freqIdx_lt := TopComb.CircleThickening.freqIdx_lt

@[inherit_doc TopComb.CircleThickening.coeffMatrix, reducible]
alias coeffMatrix := TopComb.CircleThickening.coeffMatrix

@[inherit_doc TopComb.CircleThickening.sum_coeffMatrix]
alias sum_coeffMatrix := TopComb.CircleThickening.sum_coeffMatrix

@[inherit_doc TopComb.CircleThickening.coeffMatrix_mul_momentMatrix]
alias coeffMatrix_mul_momentMatrix := TopComb.CircleThickening.coeffMatrix_mul_momentMatrix

@[inherit_doc TopComb.CircleThickening.det_coeffMatrix_mul]
alias det_coeffMatrix_mul := TopComb.CircleThickening.det_coeffMatrix_mul

@[inherit_doc TopComb.CircleThickening.prod_sin_ne_zero]
alias prod_sin_ne_zero := TopComb.CircleThickening.prod_sin_ne_zero

@[inherit_doc TopComb.CircleThickening.det_momentMatrix_eq]
alias det_momentMatrix_eq := TopComb.CircleThickening.det_momentMatrix_eq

@[inherit_doc TopComb.CircleThickening.det_momentMatrix_eq_prod_sin]
alias lemma_16 := TopComb.CircleThickening.det_momentMatrix_eq_prod_sin

@[inherit_doc TopComb.CircleThickening.coeffMatrix_mul_conjTranspose]
alias coeffMatrix_mul_conjTranspose := TopComb.CircleThickening.coeffMatrix_mul_conjTranspose

@[inherit_doc TopComb.CircleThickening.normSq_det_coeffMatrix]
alias normSq_det_coeffMatrix := TopComb.CircleThickening.normSq_det_coeffMatrix

@[inherit_doc TopComb.CircleThickening.two_pow_exponent]
alias two_pow_exponent := TopComb.CircleThickening.two_pow_exponent

@[inherit_doc TopComb.CircleThickening.det_momentMatrix_eq_prod_sin_explicit]
alias lemma_16_constant := TopComb.CircleThickening.det_momentMatrix_eq_prod_sin_explicit

@[inherit_doc TopComb.CircleThickening.prod_pairs_succAbove]
alias prod_pairs_succAbove := TopComb.CircleThickening.prod_pairs_succAbove

@[inherit_doc TopComb.CircleThickening.det_momentMatrix_minor]
alias corollary_17 := TopComb.CircleThickening.det_momentMatrix_minor

end ThickeningsOrbitopes
