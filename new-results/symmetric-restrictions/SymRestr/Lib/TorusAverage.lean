module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Coefficients of polynomials as averages over tori

* `SymRestr.torusBox k`: the box `[-π, π]ᵏ`;
* `SymRestr.torusPoint θ`: the point `(e^{iθ₁}, …, e^{iθ_k})`;
* `SymRestr.integral_eval_torusPoint`: a coefficient of a polynomial in `k` variables is an integral
  over `[-π, π]ᵏ`;
* `SymRestr.integral_eval_anchored`: a coefficient of a homogeneous polynomial in `r + 1` variables
  is an integral over `[-π, π]ʳ`, with the first variable equal to `1`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Real

namespace SymRestr

/-- The integral of `e^{int}` over `[-π, π]`. -/
theorem integral_exp_int (n : ℤ) :
    ∫ t in Set.Icc (-π) π, Complex.exp (Complex.I * (n * t)) =
      (if n = 0 then 2 * π else 0 : ℂ) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  split_ifs with h
  · simp [h]
    ring
  · have h1 : (Complex.I * n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 h)
    simp only [← mul_assoc]
    rw [integral_exp_mul_complex h1]
    have h2 : Complex.exp (Complex.I * n * (π : ℝ)) = Complex.exp (Complex.I * n * (-π : ℝ)) := by
      rw [show Complex.I * n * (π : ℝ) = Complex.I * n * (-π : ℝ) + n * (2 * π * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h2, sub_self, zero_div]

/-- The box `[-π, π]ᵏ`. -/
def torusBox (k : ℕ) : Set (Fin k → ℝ) := Set.univ.pi fun _ => Set.Icc (-π) π

theorem isCompact_torusBox (k : ℕ) : IsCompact (torusBox k) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem mem_torusBox {k : ℕ} {θ : Fin k → ℝ} : θ ∈ torusBox k ↔ ∀ j, |θ j| ≤ π := by
  simp only [torusBox, Set.mem_univ_pi, Set.mem_Icc, abs_le]

/-- The point `(e^{iθ₁}, …, e^{iθ_k})`. -/
def torusPoint {k : ℕ} (θ : Fin k → ℝ) (j : Fin k) : ℂ := Complex.exp (Complex.I * θ j)

theorem continuous_torusPoint {k : ℕ} : Continuous (torusPoint (k := k)) := by
  unfold torusPoint
  fun_prop

theorem norm_torusPoint {k : ℕ} (θ : Fin k → ℝ) (j : Fin k) : ‖torusPoint θ j‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem torusPoint_ne_zero {k : ℕ} (θ : Fin k → ℝ) (j : Fin k) : torusPoint θ j ≠ 0 :=
  Complex.exp_ne_zero _

/-- The integral of a character of the torus. -/
theorem integral_torus_character {k : ℕ} (n : Fin k → ℤ) :
    ∫ θ in torusBox k, ∏ j, Complex.exp (Complex.I * (n j * θ j)) =
      if n = 0 then (2 * π : ℂ) ^ k else 0 := by
  have h1 : (volume : Measure (Fin k → ℝ)).restrict (torusBox k) =
      Measure.pi fun _ => volume.restrict (Set.Icc (-π) π) := by
    rw [torusBox, volume_pi, Measure.restrict_pi_pi]
  rw [h1, integral_fintype_prod_eq_prod fun j (t : ℝ) => Complex.exp (Complex.I * (n j * t))]
  simp only [integral_exp_int]
  split_ifs with h
  · simp [h]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

/-- **Coefficients as averages over a torus.** -/
theorem integral_eval_torusPoint {k : ℕ} (p : MvPolynomial (Fin k) ℂ) (m : Fin k →₀ ℕ) :
    ∫ θ in torusBox k, MvPolynomial.eval (torusPoint θ) p *
      ∏ j, Complex.exp (-(Complex.I * (m j * θ j))) = (2 * π) ^ k * p.coeff m := by
  have h1 (θ : Fin k → ℝ) : MvPolynomial.eval (torusPoint θ) p *
      ∏ j, Complex.exp (-(Complex.I * (m j * θ j))) = ∑ e ∈ p.support, p.coeff e *
        ∏ j, Complex.exp (Complex.I * (((e j : ℤ) - m j : ℤ) * θ j)) := by
    rw [MvPolynomial.eval_eq', sum_mul]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [torusPoint, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [h1]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, integral_torus_character]
    have h2 (e : Fin k →₀ ℕ) : (fun j => (e j : ℤ) - m j) = 0 ↔ e = m := by
      rw [funext_iff, Finsupp.ext_iff]
      simp [sub_eq_zero]
    simp only [h2, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · ring
    · rw [MvPolynomial.notMem_support_iff.1 h, mul_zero]
  · intro e _
    exact (by fun_prop : Continuous fun θ : Fin k → ℝ => p.coeff e *
      ∏ j, Complex.exp (Complex.I * (((e j : ℤ) - m j : ℤ) * θ j)))
        |>.continuousOn.integrableOn_compact (isCompact_torusBox k)

/-- **Coefficients of homogeneous polynomials** as averages over a torus with the first variable
equal to `1`. -/
theorem integral_eval_anchored {r D : ℕ} {p : MvPolynomial (Fin (r + 1)) ℂ} (hp : p.IsHomogeneous D)
    {m : Fin (r + 1) →₀ ℕ} (hm : ∑ j, m j = D) :
    ∫ θ in torusBox r, MvPolynomial.eval (torusPoint (Fin.cons 0 θ : Fin (r + 1) → ℝ)) p *
      ∏ j, Complex.exp (-(Complex.I * (m j * (Fin.cons 0 θ : Fin (r + 1) → ℝ) j))) =
        (2 * π) ^ r * p.coeff m := by
  have h1 (θ : Fin r → ℝ) : MvPolynomial.eval (torusPoint (Fin.cons 0 θ : Fin (r + 1) → ℝ)) p *
      ∏ j, Complex.exp (-(Complex.I * (m j * (Fin.cons 0 θ : Fin (r + 1) → ℝ) j))) =
        ∑ e ∈ p.support, p.coeff e *
          ∏ j : Fin r, Complex.exp (Complex.I * (((e j.succ : ℤ) - m j.succ : ℤ) * θ j)) := by
    rw [MvPolynomial.eval_eq', sum_mul]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_assoc, ← prod_mul_distrib, Fin.prod_univ_succ]
    simp only [torusPoint, Fin.cons_zero, Fin.cons_succ, Complex.ofReal_zero, mul_zero, neg_zero,
      Complex.exp_zero, one_pow, mul_one, one_mul]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [h1]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, integral_torus_character]
    have h2 (e : Fin (r + 1) →₀ ℕ) (he : e ∈ p.support) :
        (fun j : Fin r => (e j.succ : ℤ) - m j.succ) = 0 ↔ e = m := by
      constructor
      · intro h
        have h3 (j : Fin r) : e j.succ = m j.succ := by
          have := congrFun h j
          simp only [Pi.zero_apply, sub_eq_zero] at this
          exact_mod_cast this
        have h4 : ∑ j, e j = D := by
          have := hp (MvPolynomial.mem_support_iff.1 he)
          rw [← this, ← Finsupp.degree_eq_sum]
          exact DFunLike.congr_fun Finsupp.degree_eq_weight_one e
        rw [Fin.sum_univ_succ] at h4 hm
        simp only [h3] at h4
        ext j
        refine Fin.cases ?_ (fun j => h3 j) j
        omega
      · rintro rfl
        funext j
        simp
    rw [sum_congr rfl fun e he => by rw [ite_cond_congr (propext (h2 e he))]]
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · ring
    · rw [MvPolynomial.notMem_support_iff.1 h, mul_zero]
  · intro e _
    exact (by fun_prop : Continuous fun θ : Fin r → ℝ => p.coeff e *
      ∏ j : Fin r, Complex.exp (Complex.I * (((e j.succ : ℤ) - m j.succ : ℤ) * θ j))).continuousOn
        |>.integrableOn_compact (isCompact_torusBox r)

end SymRestr
