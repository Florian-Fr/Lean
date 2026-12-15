module

public import TopComb.MetricThickening.Circle.Defs
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

/-!
# The determinant of moment vectors (Lemma 16, Corollary 17)

`momentMatrix k t` is the matrix whose columns are the moment vectors
`sm_{2k}(t_j) = TopComb.Circle.symTrigMoment k (t j)`. For `2k` angles its determinant is
`κ ∏_{j<l} sin(t_l − t_j)` with a nonzero constant `κ` depending only on `k` (Lemma 16 of
arXiv:1907.06276, `det_momentMatrix_eq_prod_sin`); deleting the `i`-th column of the matrix of
`2k + 1` moment vectors gives Corollary 17 (`det_momentMatrix_minor`).

The proof follows the paper. Over `ℂ`, a constant matrix (`coeffMatrix k`) turns the rows
`cos(nt), sin(nt)` into the rows `e^{±int}` (`coeffMatrix_mul_momentMatrix`), with the exponents
`2a − (2k − 1)`, `0 ≤ a < 2k`, in increasing order (`expMatrix k t`). Factoring `e^{−(2k−1)it_j}`
from column `j` leaves a Vandermonde matrix in `e^{2it_j}`, and pairing the factors gives
`det (expMatrix k t) = ∏_{j<l} 2i sin(t_l − t_j)` (`det_expMatrix`). The constant `κ` is
`(2i)^{k(2k−1)} / det (coeffMatrix k)`; it is nonzero and real because the determinant is nonzero
at the angles `t_j = jπ/(2k + 1)`. Its absolute value is `2^{2k(k−1)}`, as the paper computes
(`det_momentMatrix_eq_prod_sin_explicit`): the rows of `coeffMatrix k` are orthogonal of squared
length `2`.
-/

noncomputable section

namespace TopComb.CircleThickening

open TopComb.Circle Matrix Finset Complex

/-- The `2k × |ι|` matrix whose columns are the moment vectors `sm_{2k}(t_j)`; for
`ι = Fin (2k + 1)` it is the matrix `M_{2k}` of arXiv:1907.06276, Section 4. -/
def momentMatrix (k : ℕ) {ι : Type*} (t : ι → ℝ) : Matrix (Fin (2 * k)) ι ℝ :=
  Matrix.of fun i j => symTrigMoment k (t j) i

/-- Each element appears in `n − 1` of the pairs `j < l`. -/
theorem prod_pairs_mul_eq_pow {M : Type*} [CommMonoid M] {n : ℕ} (u : Fin n → M) :
    ∏ j : Fin n, ∏ l ∈ Ioi j, (u j * u l) = ∏ j : Fin n, u j ^ (n - 1) := by
  simp_rw [prod_mul_distrib, prod_const, Fin.card_Ioi]
  rw [prod_comm' (t' := univ) (s' := fun l => Iio l) (by intro x y; simp [and_comm])]
  simp_rw [prod_const, Fin.card_Iio, ← prod_mul_distrib, ← pow_add]
  refine prod_congr rfl fun j _ => ?_
  congr 1
  omega

/-- Euler's formula for a real angle, with real cosine and sine. -/
theorem cexp_ofReal_mul_I (x : ℝ) :
    cexp (x * I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * I := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]

/-- The matrix with entries `e^{i(2a − (2k−1))t_j}`. -/
def expMatrix (k : ℕ) (t : Fin (2 * k) → ℝ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ :=
  Matrix.of fun a j => cexp (((2 * ((a : ℕ) : ℝ) - (2 * k - 1)) * t j : ℝ) * I)

theorem det_expMatrix (k : ℕ) (t : Fin (2 * k) → ℝ) :
    (expMatrix k t).det =
      ∏ j : Fin (2 * k), ∏ l ∈ Ioi j, (2 * I * (Real.sin (t l - t j) : ℂ)) := by
  set u : Fin (2 * k) → ℂ := fun j => cexp (-(t j : ℂ) * I)
  set v : Fin (2 * k) → ℂ := fun j => cexp (2 * (t j : ℂ) * I)
  have h1 : expMatrix k t = (Matrix.of fun j a => u j ^ (2 * k - 1) * vandermonde v j a)ᵀ := by
    ext a j
    have hk : 1 ≤ 2 * k := by have := j.2; omega
    simp only [expMatrix, transpose_apply, of_apply, vandermonde_apply, u, v,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast [Nat.cast_sub hk]
    ring
  rw [h1, det_transpose, det_mul_column, det_vandermonde, ← prod_pairs_mul_eq_pow,
    ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun l _ => ?_
  have h2 : (2 * I * (Real.sin (t l - t j) : ℂ)) =
      cexp ((t l - t j : ℝ) * I) - cexp ((-(t l - t j) : ℝ) * I) := by
    rw [cexp_ofReal_mul_I, cexp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [h2]
  simp only [u, v, mul_sub, ← Complex.exp_add]
  push_cast
  ring_nf

/-- The index `m` of the frequency `2m + 1` of row `a` of `expMatrix`. -/
def freqIdx (k : ℕ) (a : Fin (2 * k)) : ℕ :=
  if k ≤ (a : ℕ) then a - k else k - 1 - a

theorem freqIdx_lt (k : ℕ) (a : Fin (2 * k)) : freqIdx k a < k := by
  unfold freqIdx
  have := a.2
  split_ifs <;> omega

/-- The constant matrix with `coeffMatrix k * momentMatrix k t = expMatrix k t`: row `a`
combines `cos(nt)` and `sin(nt)`, `n = 2 freqIdx k a + 1`, to `e^{±int}`. -/
def coeffMatrix (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ :=
  Matrix.of fun a i =>
    if (i : ℕ) / 2 = freqIdx k a then
      (if (i : ℕ) % 2 = 0 then 1 else if k ≤ (a : ℕ) then I else -I)
    else 0

theorem sum_coeffMatrix {k : ℕ} (a : Fin (2 * k)) (g : Fin (2 * k) → ℂ) :
    ∑ i, coeffMatrix k a i * g i =
      g ⟨2 * freqIdx k a, by have := freqIdx_lt k a; omega⟩ +
        (if k ≤ (a : ℕ) then I else -I) *
          g ⟨2 * freqIdx k a + 1, by have := freqIdx_lt k a; omega⟩ := by
  rw [Fintype.sum_eq_add ⟨2 * freqIdx k a, by have := freqIdx_lt k a; omega⟩
    ⟨2 * freqIdx k a + 1, by have := freqIdx_lt k a; omega⟩ (by simp [Fin.ext_iff])]
  · have h1 : 2 * freqIdx k a / 2 = freqIdx k a := by omega
    have h2 : (2 * freqIdx k a + 1) / 2 = freqIdx k a := by omega
    have h3 : (2 * freqIdx k a + 1) % 2 = 1 := by omega
    simp [coeffMatrix, h1, h2, h3]
  · intro x hx
    have : (x : ℕ) / 2 ≠ freqIdx k a := by
      intro h
      rcases (by omega : (x : ℕ) = 2 * freqIdx k a ∨ (x : ℕ) = 2 * freqIdx k a + 1) with h' | h'
      · exact hx.1 (Fin.ext h')
      · exact hx.2 (Fin.ext h')
    simp [coeffMatrix, this]

theorem coeffMatrix_mul_momentMatrix (k : ℕ) (t : Fin (2 * k) → ℝ) :
    coeffMatrix k * (momentMatrix k t).map ((↑) : ℝ → ℂ) = expMatrix k t := by
  ext a j
  rw [Matrix.mul_apply, sum_coeffMatrix]
  have h1 : 2 * freqIdx k a / 2 = freqIdx k a := by omega
  have h2 : (2 * freqIdx k a + 1) / 2 = freqIdx k a := by omega
  have h3 : (2 * freqIdx k a + 1) % 2 = 1 := by omega
  simp only [map_apply, momentMatrix, of_apply, symTrigMoment, expMatrix, h1, h2, h3,
    Nat.mul_mod_right, ite_true, one_ne_zero, ite_false]
  rw [cexp_ofReal_mul_I]
  unfold freqIdx
  split_ifs with ha
  · have : ((2 * ((a : ℕ) - k) + 1 : ℕ) : ℝ) = 2 * ((a : ℕ) : ℝ) - (2 * k - 1) := by
      push_cast [Nat.cast_sub ha]
      ring
    rw [this]
    ring
  · have hk : 1 + (a : ℕ) ≤ k := by omega
    have : ((2 * (k - 1 - (a : ℕ)) + 1 : ℕ) : ℝ) = -(2 * ((a : ℕ) : ℝ) - (2 * k - 1)) := by
      rw [Nat.sub_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk]
      push_cast
      ring
    rw [this, neg_mul, Real.cos_neg, Real.sin_neg]
    push_cast
    ring

/-- The determinant identity over `ℂ`, before the constant is normalized. -/
theorem det_coeffMatrix_mul (k : ℕ) (t : Fin (2 * k) → ℝ) :
    (coeffMatrix k).det * ((momentMatrix k t).det : ℂ) =
      (∏ j : Fin (2 * k), ∏ _l ∈ Ioi j, (2 * I)) *
        ((∏ j : Fin (2 * k), ∏ l ∈ Ioi j, Real.sin (t l - t j) : ℝ) : ℂ) := by
  have h := congrArg Matrix.det (coeffMatrix_mul_momentMatrix k t)
  rw [det_mul, det_expMatrix] at h
  have h' : ((momentMatrix k t).det : ℂ) = ((momentMatrix k t).map ((↑) : ℝ → ℂ)).det :=
    Complex.ofRealHom.map_det _
  rw [h', h]
  push_cast
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j _ => prod_mul_distrib

/-- Angles at which no two moment vectors are equal or antipodal. -/
theorem prod_sin_ne_zero (k : ℕ) :
    ∏ j : Fin (2 * k), ∏ l ∈ Ioi j,
      Real.sin ((l : ℕ) * (Real.pi / (2 * k + 1)) - (j : ℕ) * (Real.pi / (2 * k + 1))) ≠ 0 := by
  refine prod_ne_zero_iff.2 fun j _ => prod_ne_zero_iff.2 fun l hl => ?_
  have hl' : (j : ℕ) < l := by simpa using hl
  have hlk : (l : ℕ) < 2 * k := l.2
  have hpos : (0 : ℝ) < 2 * k + 1 := by positivity
  apply ne_of_gt
  apply Real.sin_pos_of_pos_of_lt_pi
  · rw [← sub_mul]
    apply mul_pos (sub_pos.2 (by exact_mod_cast hl')) (div_pos Real.pi_pos hpos)
  · rw [← sub_mul, mul_div, div_lt_iff₀ hpos]
    have : ((l : ℕ) : ℝ) - (j : ℕ) < 2 * k + 1 := by
      have : ((l : ℕ) : ℝ) < 2 * k := by exact_mod_cast hlk
      have : (0 : ℝ) ≤ (j : ℕ) := by positivity
      linarith
    nlinarith [Real.pi_pos]

theorem det_momentMatrix_eq (k : ℕ) :
    ∃ κ : ℝ, κ ≠ 0 ∧ (κ : ℂ) = (∏ j : Fin (2 * k), ∏ _l ∈ Ioi j, (2 * I)) / (coeffMatrix k).det ∧
      ∀ t : Fin (2 * k) → ℝ,
        (momentMatrix k t).det = κ * ∏ j : Fin (2 * k), ∏ l ∈ Ioi j, Real.sin (t l - t j) := by
  set t0 : Fin (2 * k) → ℝ := fun j => (j : ℕ) * (Real.pi / (2 * k + 1))
  set P : (Fin (2 * k) → ℝ) → ℝ := fun t => ∏ j : Fin (2 * k), ∏ l ∈ Ioi j, Real.sin (t l - t j)
  set c : ℂ := ∏ j : Fin (2 * k), ∏ _l ∈ Ioi j, (2 * I)
  have hP0 : P t0 ≠ 0 := prod_sin_ne_zero k
  have hc : c ≠ 0 := prod_ne_zero_iff.2 fun j _ => prod_ne_zero_iff.2 fun l _ => by simp
  have key : ∀ t, (coeffMatrix k).det * ((momentMatrix k t).det : ℂ) = c * (P t : ℂ) :=
    det_coeffMatrix_mul k
  have h0 : (coeffMatrix k).det * ((momentMatrix k t0).det : ℂ) ≠ 0 := by
    rw [key]; exact mul_ne_zero hc (by exact_mod_cast hP0)
  have hQ : (coeffMatrix k).det ≠ 0 := left_ne_zero_of_mul h0
  have hA0 : (momentMatrix k t0).det ≠ 0 := by exact_mod_cast right_ne_zero_of_mul h0
  refine ⟨(momentMatrix k t0).det / P t0, div_ne_zero hA0 hP0, ?_, fun t => ?_⟩
  · rw [eq_div_iff hQ]
    push_cast
    rw [div_mul_eq_mul_div, div_eq_iff (by exact_mod_cast hP0), mul_comm, key]
  · apply Complex.ofReal_injective
    have hP0' : (P t0 : ℂ) ≠ 0 := by exact_mod_cast hP0
    rw [Complex.ofReal_mul, Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hP0']
    apply mul_left_cancel₀ hQ
    linear_combination (P t0 : ℂ) * key t - (P t : ℂ) * key t0

/-- **Lemma 16** of arXiv:1907.06276. The determinant of the `2k × 2k` matrix with columns
`sm_{2k}(t_1), …, sm_{2k}(t_{2k})` is `κ ∏_{j<l} sin(t_l − t_j)` for a nonzero constant `κ`
depending only on `k`. -/
theorem det_momentMatrix_eq_prod_sin (k : ℕ) : ∃ κ : ℝ, κ ≠ 0 ∧ ∀ t : Fin (2 * k) → ℝ,
    (momentMatrix k t).det =
      κ * ∏ j : Fin (2 * k), ∏ l : Fin (2 * k) with j < l, Real.sin (t l - t j) := by
  obtain ⟨κ, hκ, -, h⟩ := det_momentMatrix_eq k
  refine ⟨κ, hκ, fun t => ?_⟩
  simp_rw [filter_lt_eq_Ioi]
  exact h t

theorem coeffMatrix_mul_conjTranspose (k : ℕ) :
    coeffMatrix k * (coeffMatrix k)ᴴ = (2 : ℂ) • (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℂ) := by
  ext a b
  have h := sum_coeffMatrix a (fun i => star (coeffMatrix k b i))
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply]
  rw [h]
  clear h
  have h1 : 2 * freqIdx k a / 2 = freqIdx k a := by omega
  have h2 : (2 * freqIdx k a + 1) / 2 = freqIdx k a := by omega
  have h3 : (2 * freqIdx k a + 1) % 2 = 1 := by omega
  simp only [coeffMatrix, of_apply, h1, h2, h3, Nat.mul_mod_right]
  rw [Matrix.smul_apply, Matrix.one_apply]
  have hinj : freqIdx k a = freqIdx k b → (k ≤ (a : ℕ) ↔ k ≤ (b : ℕ)) → a = b := by
    intro hm hk
    apply Fin.ext
    unfold freqIdx at hm
    have := a.2
    have := b.2
    split_ifs at hm <;> omega
  by_cases hab : a = b
  · subst hab
    by_cases ha : k ≤ (a : ℕ) <;> simp [ha, Complex.ext_iff] <;> norm_num
  · have : ¬ (freqIdx k a = freqIdx k b ∧ (k ≤ (a : ℕ) ↔ k ≤ (b : ℕ))) :=
      fun h => hab (hinj h.1 h.2)
    by_cases hm : freqIdx k a = freqIdx k b <;> by_cases ha : k ≤ (a : ℕ) <;>
      by_cases hb : k ≤ (b : ℕ) <;> simp [hm, ha, hb, hab] at this ⊢

theorem normSq_det_coeffMatrix (k : ℕ) : Complex.normSq (coeffMatrix k).det = 4 ^ k := by
  have h := congrArg Matrix.det (coeffMatrix_mul_conjTranspose k)
  rw [det_mul, det_conjTranspose, det_smul, det_one, Fintype.card_fin, mul_one, Complex.star_def,
    Complex.mul_conj] at h
  have h4 : (2 : ℂ) ^ (2 * k) = ((4 ^ k : ℝ) : ℂ) := by
    rw [pow_mul]
    norm_num
  exact_mod_cast h.trans h4

theorem two_pow_exponent (k : ℕ) : 2 * k * (2 * k - 1) = 2 * (2 * k * (k - 1)) + 2 * k := by
  rcases k with _ | k
  · simp
  · have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [this, Nat.add_sub_cancel]
    ring

/-- The constant of Lemma 16 of arXiv:1907.06276 is `κ = ±2^{2k(k−1)}`, as computed in the proof of
the paper. -/
theorem det_momentMatrix_eq_prod_sin_explicit (k : ℕ) :
    ∃ κ : ℝ, (κ = 2 ^ (2 * k * (k - 1)) ∨ κ = -(2 ^ (2 * k * (k - 1)))) ∧
      ∀ t : Fin (2 * k) → ℝ, (momentMatrix k t).det =
        κ * ∏ j : Fin (2 * k), ∏ l : Fin (2 * k) with j < l, Real.sin (t l - t j) := by
  obtain ⟨κ, -, hc, h⟩ := det_momentMatrix_eq k
  refine ⟨κ, ?_, fun t => ?_⟩
  · rw [← sq_eq_sq_iff_eq_or_eq_neg]
    have h1 := congrArg Complex.normSq hc
    rw [Complex.normSq_ofReal, map_div₀, normSq_det_coeffMatrix] at h1
    rw [map_prod, prod_congr rfl fun j _ => map_prod Complex.normSq _ _] at h1
    have h4 : Complex.normSq (2 * I) = 2 * 2 := by simp [Complex.normSq_apply]
    have hp := prod_pairs_mul_eq_pow (fun _ : Fin (2 * k) => (2 : ℝ))
    rw [h4, hp, prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm (2 * k - 1),
      two_pow_exponent, pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k,
      mul_div_cancel_right₀ _ (by positivity)] at h1
    rw [sq, h1, ← pow_mul]
    ring_nf
  · simp_rw [filter_lt_eq_Ioi]
    exact h t

/-- The pairs `j < l` of `Fin n`, mapped by `i.succAbove`, are the pairs `j < l` of `Fin (n + 1)`
avoiding `i`. -/
theorem prod_pairs_succAbove {M : Type*} [CommMonoid M] {n : ℕ} (i : Fin (n + 1))
    (f : Fin (n + 1) → Fin (n + 1) → M) :
    ∏ j : Fin n, ∏ l : Fin n with j < l, f (i.succAbove j) (i.succAbove l) =
      ∏ j : Fin (n + 1), ∏ l : Fin (n + 1) with j < l ∧ j ≠ i ∧ l ≠ i, f j l := by
  simp_rw [prod_filter]
  rw [Fin.prod_univ_succAbove _ i]
  simp only [ne_eq, not_true_eq_false, and_false, false_and, ite_false, prod_const_one, one_mul]
  refine prod_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_succAbove _ i]
  simp [Fin.succAbove_ne, Fin.succAbove_lt_succAbove_iff]

/-- **Corollary 17** of arXiv:1907.06276. Deleting the `i`-th column of the `2k × (2k + 1)` matrix
`M_{2k}` with columns `sm_{2k}(t_0), …, sm_{2k}(t_{2k})` leaves a matrix `M_{2k,i}` of
determinant `κ ∏_{j<l, j,l≠i} sin(t_l − t_j)`, for a nonzero constant `κ` depending only on `k`.
-/
theorem det_momentMatrix_minor (k : ℕ) : ∃ κ : ℝ, κ ≠ 0 ∧
    ∀ (t : Fin (2 * k + 1) → ℝ) (i : Fin (2 * k + 1)),
      ((momentMatrix k t).submatrix id i.succAbove).det =
        κ * ∏ j : Fin (2 * k + 1), ∏ l : Fin (2 * k + 1) with j < l ∧ j ≠ i ∧ l ≠ i,
          Real.sin (t l - t j) := by
  obtain ⟨κ, hκ, h⟩ := det_momentMatrix_eq_prod_sin k
  refine ⟨κ, hκ, fun t i => ?_⟩
  rw [← prod_pairs_succAbove i (fun j l => Real.sin (t l - t j))]
  exact h (t ∘ i.succAbove)

end TopComb.CircleThickening
