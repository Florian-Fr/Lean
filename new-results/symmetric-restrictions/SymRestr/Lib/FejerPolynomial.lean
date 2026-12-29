module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Fejér kernel as a polynomial in the cosine

The function `(sin(Nθ/2) / sin(θ/2))² = (1 - cos Nθ) / (1 - cos θ)` is a polynomial of degree
`N - 1` in `cos θ`.

* `SymRestr.fejer N`: this polynomial, with `SymRestr.fejer_mul`: `F_N(x)(1 - x) = 1 - T_N(x)` for
  the Chebyshev polynomial `T_N`;
* `SymRestr.natDegree_fejer_le`: its degree is at most `N - 1`;
* `SymRestr.fejer_nonneg`, `SymRestr.fejer_le`, `SymRestr.le_fejer`: for `-1 ≤ x ≤ 1`,
  `0 ≤ F_N(x) ≤ 4N² / (1 + N²(1 - x))`, and `F_N(x) ≥ 4N²/π²` if `N²(1 - x) ≤ 2`.
-/

@[expose] public section

noncomputable section

open Polynomial Real

namespace SymRestr

/-- The polynomial `F_N` with `F_N(cos θ) = (sin(Nθ/2) / sin(θ/2))²`. -/
def fejer (N : ℕ) : ℝ[X] := (Chebyshev.T ℝ N - 1) /ₘ (X - C 1)

theorem fejer_mul (N : ℕ) : (X - C 1) * fejer N = Chebyshev.T ℝ N - 1 :=
  mul_divByMonic_eq_iff_isRoot.2 (by simp [IsRoot, Chebyshev.T_eval_one])

theorem natDegree_fejer_le (N : ℕ) : (fejer N).natDegree ≤ N - 1 := by
  rw [fejer, natDegree_divByMonic _ (monic_X_sub_C 1), natDegree_X_sub_C]
  refine Nat.sub_le_sub_right ((natDegree_sub_le _ _).trans ?_) 1
  simp [Chebyshev.natDegree_T]

theorem eval_fejer_mul (N : ℕ) (x : ℝ) :
    (fejer N).eval x * (1 - x) = 1 - (Chebyshev.T ℝ N).eval x := by
  have h := congrArg (eval x) (fejer_mul N)
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_one] at h
  linarith

theorem eval_fejer_one (N : ℕ) : (fejer N).eval 1 = (N : ℝ) ^ 2 := by
  have h := congrArg (fun p : ℝ[X] => eval 1 (derivative p)) (fejer_mul N)
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, derivative_one,
    Chebyshev.T_derivative_eq_U] at h
  simp only [sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
    add_zero, Chebyshev.U_eval_one] at h
  rw [h]
  simp
  ring

/-- `1 - cos Nθ ≤ N²(1 - cos θ)`. -/
theorem one_sub_cos_nat_mul_le (N : ℕ) (θ : ℝ) :
    1 - cos (N * θ) ≤ (N : ℝ) ^ 2 * (1 - cos θ) := by
  have h (n : ℕ) (x : ℝ) : |sin (n * x)| ≤ n * |sin x| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, sin_add]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 := abs_cos_le_one x
      have h2 := abs_cos_le_one (n * x)
      nlinarith [abs_nonneg (sin (n * x)), abs_nonneg (sin x)]
  have h1 (x : ℝ) : 1 - cos x = 2 * |sin (x / 2)| ^ 2 := by
    rw [sq_abs, sin_sq_eq_half_sub, mul_div_cancel₀ x two_ne_zero]
    ring
  rw [h1, h1, mul_div_assoc]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (h N (θ / 2)) 2
  linarith

theorem fejer_nonneg (N : ℕ) {x : ℝ} (hx : -1 ≤ x) (hx' : x ≤ 1) : 0 ≤ (fejer N).eval x := by
  rcases hx'.eq_or_lt with rfl | h
  · rw [eval_fejer_one]
    positivity
  have h1 := eval_fejer_mul N x
  rw [← cos_arccos hx hx', Chebyshev.T_real_cos] at h1
  have h2 := cos_le_one (((N : ℤ) : ℝ) * arccos x)
  rw [cos_arccos hx hx'] at h1
  exact nonneg_of_mul_nonneg_left (h1.symm ▸ sub_nonneg.2 h2) (sub_pos.2 h)

/-- The upper bound of the kernel. -/
theorem fejer_le (N : ℕ) {x : ℝ} (hx : -1 ≤ x) (hx' : x ≤ 1) :
    (fejer N).eval x * (1 + (N : ℝ) ^ 2 * (1 - x)) ≤ 4 * (N : ℝ) ^ 2 := by
  rcases hx'.eq_or_lt with rfl | h
  · rw [eval_fejer_one, sub_self, mul_zero, add_zero, mul_one]
    nlinarith [sq_nonneg (N : ℝ)]
  have h1 := eval_fejer_mul N x
  rw [← cos_arccos hx hx', Chebyshev.T_real_cos] at h1
  have h2 := one_sub_cos_nat_mul_le N (arccos x)
  have h3 := neg_one_le_cos (((N : ℤ) : ℝ) * arccos x)
  rw [cos_arccos hx hx'] at h1 h2
  rw [Int.cast_natCast] at h1 h3
  have h4 : 0 < 1 - x := sub_pos.2 h
  have h5 : (fejer N).eval x ≤ (N : ℝ) ^ 2 := by
    rw [← mul_le_mul_iff_left₀ h4, h1]
    exact h2
  have h6 : (N : ℝ) ^ 2 * ((fejer N).eval x * (1 - x)) ≤ (N : ℝ) ^ 2 * 2 := by
    rw [h1]
    gcongr
    linarith
  nlinarith [sq_nonneg (N : ℝ)]

/-- The lower bound of the kernel near `θ = 0`. -/
theorem le_fejer (N : ℕ) {x : ℝ} (hx : -1 ≤ x) (hx' : x ≤ 1) (h : (N : ℝ) ^ 2 * (1 - x) ≤ 2) :
    4 / π ^ 2 * (N : ℝ) ^ 2 ≤ (fejer N).eval x := by
  have hπ : 4 / π ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [pi_gt_three]
  rcases hx'.eq_or_lt with rfl | hlt
  · rw [eval_fejer_one]
    exact mul_le_of_le_one_left (sq_nonneg _) hπ
  set θ := arccos x with hθ
  have h0 : 0 ≤ θ := arccos_nonneg x
  have h1 := eval_fejer_mul N x
  have hc : cos θ = x := cos_arccos hx hx'
  rw [← hc, Chebyshev.T_real_cos, Int.cast_natCast] at h1
  have h2 := cos_le_one_sub_mul_cos_sq (x := θ) (by rw [abs_of_nonneg h0]; exact arccos_le_pi x)
  have h4 : (N * θ) ^ 2 ≤ π ^ 2 := by
    have h5 : 2 / π ^ 2 * (N * θ) ^ 2 ≤ 2 := by
      have h6 : (N : ℝ) ^ 2 * (2 / π ^ 2 * θ ^ 2) ≤ (N : ℝ) ^ 2 * (1 - x) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      calc _ = (N : ℝ) ^ 2 * (2 / π ^ 2 * θ ^ 2) := by ring
        _ ≤ _ := h6.trans h
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h5
    linarith
  have h5 := cos_le_one_sub_mul_cos_sq (x := N * θ) (abs_le_of_sq_le_sq h4 pi_nonneg)
  have h6 := one_sub_sq_div_two_le_cos (x := θ)
  have h7 : 0 < 1 - x := sub_pos.2 hlt
  rw [← mul_le_mul_iff_left₀ h7, ← hc, h1, hc]
  calc 4 / π ^ 2 * (N : ℝ) ^ 2 * (1 - x) ≤ 4 / π ^ 2 * (N : ℝ) ^ 2 * (θ ^ 2 / 2) := by
        gcongr
        linarith
    _ = 2 / π ^ 2 * (N * θ) ^ 2 := by ring
    _ ≤ _ := by linarith

end SymRestr
