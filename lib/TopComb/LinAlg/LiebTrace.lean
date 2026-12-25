module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# The trace exponential and Lieb's theorem

For real symmetric matrices `L` and `K` let
`traceDivergence L K = tr (e^L (L - K)) - tr e^L + tr e^K`, the relative entropy of the positive
definite matrices `e^L` and `e^K`. It is nonnegative (`traceDivergence_nonneg`), which gives the
monotonicity of the trace exponential (`trace_exp_le_trace_exp`), and it is a jointly convex
function of `(e^L, e^K)`: it has a supporting linear functional at every point
(`exists_supporting_traceDivergence`). As a consequence, for a random symmetric matrix `X` and a
symmetric matrix `H`, `E tr exp (H + X) ≤ tr exp (H + log E e^X)` (`integral_trace_exp_add_le`), the
form of Lieb's concavity theorem that is used for sums of independent random matrices.

The supporting functional comes from the formula
`x log (x / a) - x + a = ∫₀¹ (1 - s) (x - a)² / ((1 - s) a + s x) ds` for positive numbers and from
`y² / u = max_z (2 y z - u z²)`, applied to the eigenvalues of the two matrices.

References: E. H. Lieb, *Convex trace functions and the Wigner–Yanase–Dyson conjecture*, Adv. Math.
11 (1973), 267–288; J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Found.
Comput. Math. 12 (2012), 389–434.
-/

open Matrix NormedSpace MeasureTheory

namespace TopComb

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectral theorem for real symmetric matrices, with an orthogonal matrix `U`. -/
theorem exists_orthogonal_diagonal {A : Matrix n n ℝ} (hA : Aᵀ = A) :
    ∃ (U : Matrix n n ℝ) (a : n → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A = U * diagonal a * Uᵀ := by
  have h : A.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hA]
  have hUU : (h.eigenvectorUnitary : Matrix n n ℝ)ᵀ * h.eigenvectorUnitary = 1 := by
    have := Unitary.coe_star_mul_self h.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨h.eigenvectorUnitary, h.eigenvalues, hUU, mul_eq_one_comm.1 hUU, ?_⟩
  have := h.spectral_theorem
  rwa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at this

theorem exp_orthogonal_diagonal {U : Matrix n n ℝ} (hU : Uᵀ * U = 1) (a : n → ℝ) :
    exp (U * diagonal a * Uᵀ) = U * diagonal (fun i => Real.exp (a i)) * Uᵀ := by
  have h1 : U⁻¹ = Uᵀ := inv_eq_left_inv hU
  have h2 : IsUnit U := IsUnit.of_mul_eq_one _ (mul_eq_one_comm.1 hU)
  rw [← h1, Matrix.exp_conj _ _ h2, Matrix.exp_diagonal]
  congr 3
  ext i
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]

/-- Every positive definite matrix is the exponential of a symmetric matrix. -/
theorem exists_exp_eq_of_posDef {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∃ K : Matrix n n ℝ, Kᵀ = K ∧ exp K = A := by
  have hAt : Aᵀ = A := by
    rw [← conjTranspose_eq_transpose_of_trivial, hA.isHermitian.eq]
  obtain ⟨U, a, hU, hU', hAU⟩ := exists_orthogonal_diagonal hAt
  have hD : diagonal a = Uᵀ * A * U := by
    rw [hAU]
    calc diagonal a = (Uᵀ * U) * diagonal a * (Uᵀ * U) := by rw [hU, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  have hpos : ∀ i, 0 < a i := fun i => by
    have hinj : Function.Injective U.mulVec := fun v w h => by
      have := congrArg (Uᵀ *ᵥ ·) h
      simpa [hU] using this
    have h1 : (Uᵀ * A * U).PosDef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same hinj
    rw [← hD, posDef_diagonal_iff] at h1
    exact h1 i
  refine ⟨U * diagonal (fun i => Real.log (a i)) * Uᵀ, ?_, ?_⟩
  · simp [mul_assoc]
  · rw [exp_orthogonal_diagonal hU, hAU]
    simp_rw [Real.exp_log (hpos _)]

theorem transpose_exp_of_symm {A : Matrix n n ℝ} (hA : Aᵀ = A) : (exp A)ᵀ = exp A := by
  rw [← exp_transpose, hA]

/-- The exponential of a symmetric matrix is positive definite. -/
theorem posDef_exp {A : Matrix n n ℝ} (hA : Aᵀ = A) : (exp A).PosDef := by
  obtain ⟨U, a, hU, hU', hAU⟩ := exists_orthogonal_diagonal hA
  have hinj : Function.Injective Uᵀ.mulVec := fun v w h => by
    have := congrArg (U *ᵥ ·) h
    simpa [hU'] using this
  have h1 : (diagonal fun i => Real.exp (a i)).PosDef :=
    posDef_diagonal_iff.2 fun i => Real.exp_pos _
  rw [hAU, exp_orthogonal_diagonal hU]
  simpa [conjTranspose_eq_transpose_of_trivial] using h1.conjTranspose_mul_mul_same hinj

/-- The relative entropy `tr (e^L (L - K)) - tr e^L + tr e^K` of `e^L` and `e^K`. -/
noncomputable def traceDivergence (L K : Matrix n n ℝ) : ℝ :=
  trace (exp L * (L - K)) - trace (exp L) + trace (exp K)

private theorem trace_mul_two_bases (U V : Matrix n n ℝ) (x a : n → ℝ) :
    trace (V * diagonal x * Vᵀ * (U * diagonal a * Uᵀ)) =
      ∑ i, ∑ j, (Uᵀ * V) i j ^ 2 * (x j * a i) := by
  have h : trace (V * diagonal x * Vᵀ * (U * diagonal a * Uᵀ)) =
      trace (diagonal a * (Uᵀ * V) * (diagonal x * (Uᵀ * V)ᵀ)) := by
    rw [trace_mul_comm, transpose_mul, transpose_transpose, trace_mul_comm (diagonal a * _)]
    rw [show diagonal x * (Vᵀ * U) * (diagonal a * (Uᵀ * V)) =
      diagonal x * Vᵀ * (U * diagonal a * Uᵀ) * V by simp only [mul_assoc], trace_mul_comm _ V,
      trace_mul_comm]
    simp only [mul_assoc]
  rw [h, trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diagonal_mul, diagonal_mul, transpose_apply]
  ring

private theorem traceDivergence_eq_sum {U V : Matrix n n ℝ} (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1) (l k : n → ℝ) :
    traceDivergence (V * diagonal l * Vᵀ) (U * diagonal k * Uᵀ) =
      ∑ i, ∑ j, (Uᵀ * V) i j ^ 2 *
        (Real.exp (l j) * (l j - k i) - Real.exp (l j) + Real.exp (k i)) := by
  have h1 : ∀ x : n → ℝ, trace (V * diagonal x * Vᵀ) = ∑ i, ∑ j, (Uᵀ * V) i j ^ 2 * (x j * 1) :=
    fun x => by
      rw [← trace_mul_two_bases U V x fun _ => 1]
      simp [hU']
  have h2 : ∀ a : n → ℝ, trace (U * diagonal a * Uᵀ) = ∑ i, ∑ j, (Uᵀ * V) i j ^ 2 * (1 * a i) :=
    fun a => by
      rw [← trace_mul_two_bases U V (fun _ => 1) a]
      simp [hV']
  have h3 : V * diagonal (fun i => Real.exp (l i)) * Vᵀ * (V * diagonal l * Vᵀ) =
      V * diagonal (fun i => Real.exp (l i) * l i) * Vᵀ := by
    rw [← diagonal_mul_diagonal]
    calc _ = V * diagonal (fun i => Real.exp (l i)) * (Vᵀ * V) * diagonal l * Vᵀ := by
          simp only [mul_assoc]
      _ = _ := by
          rw [hV, mul_one]
          simp only [mul_assoc]
  rw [traceDivergence, exp_orthogonal_diagonal hV, exp_orthogonal_diagonal hU, mul_sub, trace_sub,
    h3, h1, h1, h2, trace_mul_two_bases]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Klein's inequality**: the relative entropy is nonnegative. -/
theorem traceDivergence_nonneg {L K : Matrix n n ℝ} (hL : Lᵀ = L) (hK : Kᵀ = K) :
    0 ≤ traceDivergence L K := by
  obtain ⟨V, l, hV, hV', rfl⟩ := exists_orthogonal_diagonal hL
  obtain ⟨U, k, hU, hU', rfl⟩ := exists_orthogonal_diagonal hK
  rw [traceDivergence_eq_sum hU hU' hV hV']
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) ?_
  have h1 := Real.add_one_le_exp (k i - l j)
  have h2 : Real.exp (k i) = Real.exp (l j) * Real.exp (k i - l j) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2]
  nlinarith [Real.exp_pos (l j)]

/-- The trace of the product of two positive semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ trace (A * B) := by
  have hAt : Aᵀ = A := by
    rw [← conjTranspose_eq_transpose_of_trivial, hA.isHermitian.eq]
  obtain ⟨U, a, hU, hU', hAU⟩ := exists_orthogonal_diagonal hAt
  have hD : diagonal a = Uᵀ * A * U := by
    rw [hAU]
    calc diagonal a = (Uᵀ * U) * diagonal a * (Uᵀ * U) := by rw [hU, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  have ha : ∀ i, 0 ≤ a i := fun i => by
    have h1 : (Uᵀ * A * U).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same U
    rw [← hD, posSemidef_diagonal_iff] at h1
    exact h1 i
  have h2 : (Uᵀ * B * U).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hB.conjTranspose_mul_mul_same U
  have h3 : trace (A * B) = trace (diagonal a * (Uᵀ * B * U)) := by
    rw [hAU, mul_assoc, mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  rw [h3, trace]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [diag_apply, diagonal_mul]
  exact mul_nonneg (ha i) h2.diag_nonneg

/-- The trace exponential is monotone: if `K - L` is positive semidefinite, then `tr e^L ≤ tr e^K`.
-/
theorem trace_exp_le_trace_exp {L K : Matrix n n ℝ} (hL : Lᵀ = L) (hK : Kᵀ = K)
    (h : (K - L).PosSemidef) : trace (exp L) ≤ trace (exp K) := by
  have h1 := traceDivergence_nonneg hL hK
  have h2 := trace_mul_nonneg (posDef_exp hL).posSemidef h
  have h3 : trace (exp L * (L - K)) = -trace (exp L * (K - L)) := by
    rw [← trace_neg, ← mul_neg, neg_sub]
  rw [traceDivergence, h3] at h1
  linarith

/-! ### Joint convexity -/

private theorem convex_pos {x a s : ℝ} (hx : 0 < x) (ha : 0 < a) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    0 < (1 - s) * a + s * x := by
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    linarith
  · nlinarith [mul_pos h hx, mul_nonneg (sub_nonneg.2 h1) ha.le]

private theorem integral_scalar {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    ∫ s in (0 : ℝ)..1, (1 - s) * (x - a) ^ 2 / ((1 - s) * a + s * x) =
      x * (Real.log x - Real.log a) - x + a := by
  have hu : ∀ s ∈ Set.uIcc (0 : ℝ) 1, 0 < (1 - s) * a + s * x := fun s hs => by
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact convex_pos hx ha hs.1 hs.2
  have h1 : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => x * Real.log ((1 - s) * a + s * x) - ((1 - s) * a + s * x))
      ((1 - s) * (x - a) ^ 2 / ((1 - s) * a + s * x)) s := fun s hs => by
    have h2 : HasDerivAt (fun s : ℝ => (1 - s) * a + s * x) (x - a) s := by
      refine ((((hasDerivAt_id' s).const_sub 1).mul_const a).add
        ((hasDerivAt_id' s).mul_const x)).congr_deriv ?_
      ring
    have h3 := hu s hs
    convert ((h2.log h3.ne').const_mul x).sub h2 using 1
    field_simp
    ring
  have h2 : ContinuousOn (fun s : ℝ => (1 - s) * (x - a) ^ 2 / ((1 - s) * a + s * x))
      (Set.uIcc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => (hu s hs).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1 h2.intervalIntegrable]
  simp
  ring

/-- The integrand of the supporting functional. -/
private noncomputable def phi (Z : ℝ → Matrix n n ℝ) (X A : Matrix n n ℝ) (s : ℝ) : ℝ :=
  (1 - s) * (2 * trace ((X - A) * (Z s)ᵀ) - (1 - s) * trace ((Z s)ᵀ * A * Z s) -
    s * trace (Z s * X * (Z s)ᵀ))

private theorem phi_eq_sum {U V : Matrix n n ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (x a : n → ℝ)
    (z : ℝ → Matrix n n ℝ) (s : ℝ) :
    phi (fun s => U * z s * Vᵀ) (V * diagonal x * Vᵀ) (U * diagonal a * Uᵀ) s =
      ∑ i, ∑ j, (1 - s) * (2 * ((Uᵀ * V) i j * (x j - a i)) * z s i j -
        ((1 - s) * a i + s * x j) * z s i j ^ 2) := by
  have h1 : trace (V * diagonal x * Vᵀ * (U * z s * Vᵀ)ᵀ) =
      ∑ i, ∑ j, (Uᵀ * V) i j * x j * z s i j := by
    have : trace (V * diagonal x * Vᵀ * (U * z s * Vᵀ)ᵀ) =
        trace (Uᵀ * V * diagonal x * (z s)ᵀ) := by
      rw [transpose_mul, transpose_mul, transpose_transpose]
      calc _ = trace (V * diagonal x * (Vᵀ * V) * (z s)ᵀ * Uᵀ) := by simp only [mul_assoc]
        _ = _ := by
          rw [hV, mul_one, trace_mul_comm]
          simp only [mul_assoc]
    rw [this, trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_diagonal, transpose_apply]
  have h2 : trace (U * diagonal a * Uᵀ * (U * z s * Vᵀ)ᵀ) =
      ∑ i, ∑ j, a i * (Uᵀ * V) i j * z s i j := by
    have : trace (U * diagonal a * Uᵀ * (U * z s * Vᵀ)ᵀ) =
        trace (diagonal a * (Uᵀ * V) * (z s)ᵀ) := by
      rw [transpose_mul, transpose_mul, transpose_transpose]
      calc _ = trace (U * (diagonal a * (Uᵀ * V) * (z s)ᵀ * Uᵀ)) := by simp only [mul_assoc]
        _ = trace (diagonal a * (Uᵀ * V) * (z s)ᵀ * (Uᵀ * U)) := by
          rw [trace_mul_comm]
          simp only [mul_assoc]
        _ = _ := by rw [hU, mul_one]
    rw [this, trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [diagonal_mul, transpose_apply]
  have h3 : trace ((U * z s * Vᵀ)ᵀ * (U * diagonal a * Uᵀ) * (U * z s * Vᵀ)) =
      ∑ i, ∑ j, a i * z s i j ^ 2 := by
    have : trace ((U * z s * Vᵀ)ᵀ * (U * diagonal a * Uᵀ) * (U * z s * Vᵀ)) =
        trace (diagonal a * z s * (z s)ᵀ) := by
      rw [transpose_mul, transpose_mul, transpose_transpose]
      calc _ = trace (V * ((z s)ᵀ * (Uᵀ * U) * diagonal a * (Uᵀ * U) * z s * Vᵀ)) := by
            simp only [mul_assoc]
        _ = trace ((z s)ᵀ * (diagonal a * z s) * (Vᵀ * V)) := by
            rw [hU, mul_one, mul_one, trace_mul_comm]
            simp only [mul_assoc]
        _ = _ := by rw [hV, mul_one, trace_mul_comm]
    rw [this, trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diagonal_mul, transpose_apply]
    ring
  have h4 : trace (U * z s * Vᵀ * (V * diagonal x * Vᵀ) * (U * z s * Vᵀ)ᵀ) =
      ∑ i, ∑ j, x j * z s i j ^ 2 := by
    have : trace (U * z s * Vᵀ * (V * diagonal x * Vᵀ) * (U * z s * Vᵀ)ᵀ) =
        trace (z s * diagonal x * (z s)ᵀ) := by
      rw [transpose_mul, transpose_mul, transpose_transpose]
      calc _ = trace (U * (z s * (Vᵀ * V) * diagonal x * (Vᵀ * V) * (z s)ᵀ * Uᵀ)) := by
            simp only [mul_assoc]
        _ = trace (z s * diagonal x * (z s)ᵀ * (Uᵀ * U)) := by
            rw [hV, mul_one, mul_one, trace_mul_comm]
            simp only [mul_assoc]
        _ = _ := by rw [hU, mul_one]
    rw [this, trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_diagonal, transpose_apply]
    ring
  rw [phi, sub_mul (V * _ * _), trace_sub, h1, h2, h3, h4]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem sum_integral_scalar {U V : Matrix n n ℝ} (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hV : Vᵀ * V = 1) (hV' : V * Vᵀ = 1) (l k : n → ℝ) :
    ∫ s in (0 : ℝ)..1, ∑ i, ∑ j, (Uᵀ * V) i j ^ 2 * ((1 - s) *
        (Real.exp (l j) - Real.exp (k i)) ^ 2 /
          ((1 - s) * Real.exp (k i) + s * Real.exp (l j))) =
      traceDivergence (V * diagonal l * Vᵀ) (U * diagonal k * Uᵀ) ∧
    IntervalIntegrable (fun s : ℝ => ∑ i, ∑ j, (Uᵀ * V) i j ^ 2 * ((1 - s) *
        (Real.exp (l j) - Real.exp (k i)) ^ 2 /
          ((1 - s) * Real.exp (k i) + s * Real.exp (l j)))) volume 0 1 := by
  have h1 : ∀ i j, IntervalIntegrable (fun s : ℝ => (Uᵀ * V) i j ^ 2 * ((1 - s) *
      (Real.exp (l j) - Real.exp (k i)) ^ 2 /
        ((1 - s) * Real.exp (k i) + s * Real.exp (l j)))) volume 0 1 := fun i j => by
    refine (ContinuousOn.mul continuousOn_const (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun s hs => ?_)).intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact (convex_pos (Real.exp_pos _) (Real.exp_pos _) hs.1 hs.2).ne'
  have h2 : ∀ i, IntervalIntegrable (fun s : ℝ => ∑ j, (Uᵀ * V) i j ^ 2 * ((1 - s) *
      (Real.exp (l j) - Real.exp (k i)) ^ 2 /
        ((1 - s) * Real.exp (k i) + s * Real.exp (l j)))) volume 0 1 := fun i => by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun j _ => h1 i j
  refine ⟨?_, by simpa only [Finset.sum_fn] using
    IntervalIntegrable.sum Finset.univ fun i _ => h2 i⟩
  rw [traceDivergence_eq_sum hU hU' hV hV', intervalIntegral.integral_finsetSum fun i _ => h2 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => h1 i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_scalar (Real.exp_pos _) (Real.exp_pos _),
    Real.log_exp, Real.log_exp]

omit [DecidableEq n] in
private theorem continuous_phi {Z : ℝ → Matrix n n ℝ} (hZ : Continuous Z) (X A : Matrix n n ℝ) :
    Continuous (phi Z X A) := by
  unfold phi
  have h1 : Continuous fun s => (Z s)ᵀ := hZ.matrix_transpose
  have h2 : Continuous fun s => trace ((X - A) * (Z s)ᵀ) :=
    (continuous_const.matrix_mul h1).matrix_trace
  have h3 : Continuous fun s => trace ((Z s)ᵀ * A * Z s) :=
    ((h1.matrix_mul continuous_const).matrix_mul hZ).matrix_trace
  have h4 : Continuous fun s => trace (Z s * X * (Z s)ᵀ) :=
    ((hZ.matrix_mul continuous_const).matrix_mul h1).matrix_trace
  fun_prop

private theorem integral_phi_le {Z : ℝ → Matrix n n ℝ} (hZ : Continuous Z) {L K : Matrix n n ℝ}
    (hL : Lᵀ = L) (hK : Kᵀ = K) :
    ∫ s in (0 : ℝ)..1, phi Z (exp L) (exp K) s ≤ traceDivergence L K := by
  obtain ⟨V, l, hV, hV', rfl⟩ := exists_orthogonal_diagonal hL
  obtain ⟨U, k, hU, hU', rfl⟩ := exists_orthogonal_diagonal hK
  obtain ⟨h1, h2⟩ := sum_integral_scalar hU hU' hV hV' l k
  rw [← h1]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_phi hZ _ _).intervalIntegrable _ _) h2 fun s hs => ?_
  have h3 : Z = fun s => U * (Uᵀ * Z s * V) * Vᵀ := by
    funext s
    calc Z s = (U * Uᵀ) * Z s * (V * Vᵀ) := by rw [hU', hV', one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  rw [h3, exp_orthogonal_diagonal hV, exp_orthogonal_diagonal hU, phi_eq_sum hU hV]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hu : 0 < (1 - s) * Real.exp (k i) + s * Real.exp (l j) :=
    convex_pos (Real.exp_pos _) (Real.exp_pos _) hs.1 hs.2
  set u := (1 - s) * Real.exp (k i) + s * Real.exp (l j)
  set y := (Uᵀ * V) i j * (Real.exp (l j) - Real.exp (k i)) with hy
  set z := (Uᵀ * Z s * V) i j
  have h6 : (Uᵀ * V) i j ^ 2 * ((1 - s) * (Real.exp (l j) - Real.exp (k i)) ^ 2 / u) =
      (1 - s) * (y ^ 2 / u) := by
    rw [hy]
    ring
  rw [h6]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hs.2)
  rw [le_div_iff₀ hu]
  nlinarith [sq_nonneg (y - u * z)]

private theorem exists_integral_phi_eq {L K : Matrix n n ℝ} (hL : Lᵀ = L) (hK : Kᵀ = K) :
    ∃ Z : ℝ → Matrix n n ℝ, Continuous Z ∧
      ∫ s in (0 : ℝ)..1, phi Z (exp L) (exp K) s = traceDivergence L K := by
  obtain ⟨V, l, hV, hV', rfl⟩ := exists_orthogonal_diagonal hL
  obtain ⟨U, k, hU, hU', rfl⟩ := exists_orthogonal_diagonal hK
  let c : ℝ → ℝ := fun s => max 0 (min 1 s)
  let u : n → n → ℝ → ℝ := fun i j s => (1 - c s) * Real.exp (k i) + c s * Real.exp (l j)
  have hu : ∀ i j s, 0 < u i j s := fun i j s =>
    convex_pos (Real.exp_pos _) (Real.exp_pos _) (le_max_left _ _)
      (max_le zero_le_one (min_le_left _ _))
  have hc : Continuous c := by fun_prop
  let z : ℝ → Matrix n n ℝ := fun s => Matrix.of fun i j =>
    (Uᵀ * V) i j * (Real.exp (l j) - Real.exp (k i)) / u i j s
  have hz : Continuous z := continuous_matrix fun i j =>
    continuous_const.div (by fun_prop) fun s => (hu i j s).ne'
  refine ⟨fun s => U * z s * Vᵀ,
    (continuous_const.matrix_mul hz).matrix_mul continuous_const, ?_⟩
  rw [← (sum_integral_scalar hU hU' hV hV' l k).1]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  have hcs : c s = s := by simp [c, hs.1, hs.2]
  rw [exp_orthogonal_diagonal hV, exp_orthogonal_diagonal hU, phi_eq_sum hU hV]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : (1 - s) * Real.exp (k i) + s * Real.exp (l j) = u i j s := by simp only [u, hcs]
  have h2 := (hu i j s).ne'
  rw [h1]
  simp only [z, Matrix.of_apply]
  field_simp
  ring

/-- **Joint convexity of the relative entropy.** At every pair `(e^L₀, e^K₀)` the relative entropy
has a supporting linear functional, so that it is a jointly convex function of `(e^L, e^K)`. -/
theorem exists_supporting_traceDivergence {L₀ K₀ : Matrix n n ℝ} (hL₀ : L₀ᵀ = L₀) (hK₀ : K₀ᵀ = K₀) :
    ∃ f : Matrix n n ℝ × Matrix n n ℝ →ₗ[ℝ] ℝ,
      f (exp L₀, exp K₀) = traceDivergence L₀ K₀ ∧
      ∀ L K : Matrix n n ℝ, Lᵀ = L → Kᵀ = K → f (exp L, exp K) ≤ traceDivergence L K := by
  obtain ⟨Z, hZ, h⟩ := exists_integral_phi_eq hL₀ hK₀
  have hi : ∀ X A, IntervalIntegrable (phi Z X A) volume 0 1 := fun X A =>
    (continuous_phi hZ X A).intervalIntegrable _ _
  refine ⟨{ toFun := fun p => ∫ s in (0 : ℝ)..1, phi Z p.1 p.2 s
            map_add' := fun p q => ?_
            map_smul' := fun c p => ?_ }, h, fun L K hL hK => integral_phi_le hZ hL hK⟩
  · rw [← intervalIntegral.integral_add (hi _ _) (hi _ _)]
    congr 1
    funext s
    simp only [phi, Prod.fst_add, Prod.snd_add, add_sub_add_comm, add_mul, mul_add, trace_add]
  · rw [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    simp only [phi, Prod.smul_fst, Prod.smul_snd, ← smul_sub, smul_mul_assoc, mul_smul_comm,
      trace_smul, smul_eq_mul]
    ring

/-! ### Random matrices -/

section Random

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

omit [DecidableEq n] in
theorem linearMap_matrix_apply (f : Matrix n n ℝ →ₗ[ℝ] ℝ) : ∃ c : n → n → ℝ,
    ∀ (X : Matrix n n ℝ), f X = ∑ i, ∑ j, X i j * c i j := by
  classical
  refine ⟨fun i j => f (Matrix.single i j 1), fun X => ?_⟩
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

omit [DecidableEq n] in
/-- A linear functional commutes with the entrywise integral of a matrix. -/
theorem integral_linearMap_matrix {X : Ω → Matrix n n ℝ}
    (hX : ∀ i j, Integrable (fun ω => X ω i j) μ) (f : Matrix n n ℝ →ₗ[ℝ] ℝ) :
    Integrable (fun ω => f (X ω)) μ ∧
      ∫ ω, f (X ω) ∂μ = f (Matrix.of fun i j => ∫ ω, X ω i j ∂μ) := by
  obtain ⟨c, hc⟩ := linearMap_matrix_apply f
  have h1 : ∀ i j, Integrable (fun ω => X ω i j * c i j) μ := fun i j => (hX i j).mul_const _
  have h2 : ∀ i, Integrable (fun ω => ∑ j, X ω i j * c i j) μ := fun i =>
    integrable_finsetSum _ fun j _ => h1 i j
  simp only [hc]
  refine ⟨integrable_finsetSum _ fun i _ => h2 i, ?_⟩
  rw [integral_finsetSum _ fun i _ => h2 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h1 i j]
  exact Finset.sum_congr rfl fun j _ => integral_mul_const _ _

/-- The mean of a random exponential of symmetric matrices is the exponential of a symmetric matrix.
-/
theorem exists_exp_eq_integral [IsProbabilityMeasure μ] {X : Ω → Matrix n n ℝ}
    (hXt : ∀ ω, (X ω)ᵀ = X ω) (hX : ∀ i j, Integrable (fun ω => exp (X ω) i j) μ) :
    ∃ K : Matrix n n ℝ, Kᵀ = K ∧ exp K = Matrix.of fun i j => ∫ ω, exp (X ω) i j ∂μ := by
  refine exists_exp_eq_of_posDef (PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_)
  · ext i j
    simp only [conjTranspose_apply, of_apply, star_trivial]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only
    rw [← transpose_apply (exp (X ω)), transpose_exp_of_symm (hXt ω)]
  · let f : Matrix n n ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun Y => star v ⬝ᵥ (Y *ᵥ v)
        map_add' := fun Y Z => by rw [add_mulVec, dotProduct_add]
        map_smul' := fun c Y => by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply] }
    obtain ⟨h1, h2⟩ := integral_linearMap_matrix hX f
    change 0 < f _
    rw [← h2]
    have hpos : ∀ ω, 0 < f (exp (X ω)) := fun ω => (posDef_exp (hXt ω)).dotProduct_mulVec_pos hv
    rw [integral_pos_iff_support_of_nonneg (fun ω => (hpos ω).le) h1]
    have h3 : Function.support (fun ω => f (exp (X ω))) = Set.univ :=
      Set.eq_univ_of_forall fun ω => (hpos ω).ne'
    rw [h3, measure_univ]
    exact one_pos

/-- **Lieb's theorem for random matrices.** For a random symmetric matrix `X`, a symmetric matrix
`H` and the symmetric matrix `K` with `e^K = E e^X`, the mean of `tr exp (H + X)` is at most
`tr exp (H + K)`. -/
theorem integral_trace_exp_add_le [IsProbabilityMeasure μ] {X : Ω → Matrix n n ℝ}
    (hXt : ∀ ω, (X ω)ᵀ = X ω) (hX : ∀ i j, Integrable (fun ω => exp (X ω) i j) μ)
    {H : Matrix n n ℝ} (hH : Hᵀ = H) (hHX : ∀ i j, Integrable (fun ω => exp (H + X ω) i j) μ)
    {K : Matrix n n ℝ} (hKt : Kᵀ = K) (hK : exp K = Matrix.of fun i j => ∫ ω, exp (X ω) i j ∂μ) :
    ∫ ω, trace (exp (H + X ω)) ∂μ ≤ trace (exp (H + K)) := by
  have hHXt : ∀ ω, (H + X ω)ᵀ = H + X ω := fun ω => by rw [transpose_add, hH, hXt]
  obtain ⟨L, hLt, hL⟩ := exists_exp_eq_integral hHXt hHX
  obtain ⟨f, hf, hle⟩ := exists_supporting_traceDivergence hLt hKt
  let f₁ : Matrix n n ℝ →ₗ[ℝ] ℝ := f ∘ₗ LinearMap.inl ℝ _ _
  let f₂ : Matrix n n ℝ →ₗ[ℝ] ℝ := f ∘ₗ LinearMap.inr ℝ _ _
  have hf12 : ∀ Y A, f (Y, A) = f₁ Y + f₂ A := fun Y A => by
    simp only [f₁, f₂, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
    rw [← map_add]
    simp
  let g : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun Y => trace (Y * H) - trace Y
      map_add' := fun Y Z => by
        rw [add_mul, trace_add, trace_add]
        ring
      map_smul' := fun c Y => by
        rw [smul_mul_assoc, trace_smul, trace_smul, RingHom.id_apply, smul_sub] }
  obtain ⟨i1, e1⟩ := integral_linearMap_matrix hHX f₁
  obtain ⟨i2, e2⟩ := integral_linearMap_matrix hX f₂
  obtain ⟨i3, e3⟩ := integral_linearMap_matrix hHX g
  obtain ⟨i4, e4⟩ := integral_linearMap_matrix hX (traceLinearMap n ℝ ℝ)
  obtain ⟨-, e5⟩ := integral_linearMap_matrix hHX (traceLinearMap n ℝ ℝ)
  have h1 : ∫ ω, (f₁ (exp (H + X ω)) + f₂ (exp (X ω))) ∂μ ≤
      ∫ ω, (g (exp (H + X ω)) + traceLinearMap n ℝ ℝ (exp (X ω))) ∂μ := by
    refine integral_mono (i1.add i2) (i3.add i4) fun ω => ?_
    have := hle _ _ (hHXt ω) (hXt ω)
    rw [hf12, traceDivergence, add_sub_cancel_right] at this
    exact this
  rw [integral_add i1 i2, integral_add i3 i4, e1, e2, e3, e4, ← hL, ← hK, ← hf12, hf,
    traceDivergence] at h1
  simp only [traceLinearMap_apply] at h1 e5
  rw [e5, ← hL]
  have h2 := traceDivergence_nonneg hLt (show (H + K)ᵀ = H + K by rw [transpose_add, hH, hKt])
  rw [traceDivergence] at h2
  have h3 : g (exp L) = trace (exp L * H) - trace (exp L) := rfl
  rw [h3] at h1
  rw [mul_sub, trace_sub] at h1 h2
  rw [mul_add, trace_add] at h2
  linarith

end Random

end TopComb
