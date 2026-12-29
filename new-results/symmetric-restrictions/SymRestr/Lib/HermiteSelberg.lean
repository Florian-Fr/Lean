module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-!
# The Gaussian integral of the square of the Vandermonde determinant

* `SymRestr.integral_hermite_mul_hermite`: the Hermite polynomials are orthogonal for the weight
  `e^{-x²/2}`, with the squared norms `√(2π) n!`;
* `SymRestr.vandProd v`: the product `∏_{i<j} (v_j - v_i)`;
* `SymRestr.integral_vandProd_sq`: `∫_{ℝᵏ} Δ(η)² e^{-|η|²/2} dη = (2π)^{k/2} ∏_{j=1}^k j!`;
* `SymRestr.integral_vandProd_cons_sq`: the value of the integral `I_k` in the proof of Theorem E of
  the manuscript, over the first coordinate equal to zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Real

namespace SymRestr

/-! ### Orthogonality of the Hermite polynomials -/

/-- A polynomial times `e^{-cx²}` is integrable. -/
theorem integrable_eval_mul_exp (p : Polynomial ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable fun x : ℝ => p.eval x * rexp (-(c * x ^ 2)) := by
  have h1 (n : ℕ) : Integrable fun x : ℝ => x ^ n * rexp (-(c * x ^ 2)) := by
    have := integrable_rpow_mul_exp_neg_mul_sq hc (s := n) (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith)
    simpa only [rpow_natCast, neg_mul] using this
  simp only [Polynomial.eval_eq_sum, Polynomial.sum, sum_mul]
  refine integrable_finsetSum _ fun n _ => ?_
  simp only [mul_assoc]
  exact (h1 n).const_mul _

/-- The Gaussian integral of a polynomial. -/
def gaussInt (p : Polynomial ℝ) : ℝ := ∫ x : ℝ, p.eval x * rexp (-(1 / 2 * x ^ 2))

theorem gaussInt_add (p q : Polynomial ℝ) : gaussInt (p + q) = gaussInt p + gaussInt q := by
  simp only [gaussInt, Polynomial.eval_add, add_mul]
  exact integral_add (integrable_eval_mul_exp p (by norm_num))
    (integrable_eval_mul_exp q (by norm_num))

/-- Integration by parts: the Gaussian integral of `p' - x p` is zero. -/
theorem gaussInt_derivative (p : Polynomial ℝ) :
    gaussInt p.derivative = gaussInt (Polynomial.X * p) := by
  have h1 : ∫ x : ℝ, (p.derivative - Polynomial.X * p).eval x * rexp (-(1 / 2 * x ^ 2)) = 0 := by
    refine integral_eq_zero_of_hasDerivAt_of_integrable
      (f := fun x => p.eval x * rexp (-(1 / 2 * x ^ 2))) (fun x => ?_)
      (integrable_eval_mul_exp _ (by norm_num)) (integrable_eval_mul_exp _ (by norm_num))
    have h2 : HasDerivAt (fun x : ℝ => -(1 / 2 * x ^ 2)) (-x) x := by
      refine (((hasDerivAt_id x).fun_pow 2).const_mul (1 / 2)).fun_neg.congr_deriv ?_
      simp
    refine ((Polynomial.hasDerivAt p x).fun_mul h2.exp).congr_deriv ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    ring
  have h3 : p.derivative = (p.derivative - Polynomial.X * p) + Polynomial.X * p := by ring
  rw [h3, gaussInt_add]
  exact add_eq_right.2 h1

/-- The Hermite polynomials with real coefficients. -/
def hermiteR (n : ℕ) : Polynomial ℝ := (Polynomial.hermite n).map (Int.castRingHom ℝ)

theorem hermiteR_monic (n : ℕ) : (hermiteR n).Monic := (Polynomial.hermite_monic n).map _

theorem natDegree_hermiteR (n : ℕ) : (hermiteR n).natDegree = n := by
  rw [hermiteR, (Polynomial.hermite_monic n).natDegree_map, Polynomial.natDegree_hermite]

theorem hermiteR_succ (n : ℕ) :
    hermiteR (n + 1) = Polynomial.X * hermiteR n - (hermiteR n).derivative := by
  simp [hermiteR, Polynomial.hermite_succ, Polynomial.derivative_map]

/-- `∫ He_n q e^{-x²/2} = ∫ q⁽ⁿ⁾ e^{-x²/2}`. -/
theorem gaussInt_hermiteR_mul (n : ℕ) (q : Polynomial ℝ) :
    gaussInt (hermiteR n * q) = gaussInt (Polynomial.derivative^[n] q) := by
  induction n generalizing q with
  | zero => simp [hermiteR]
  | succ n ih =>
    have h1 : hermiteR (n + 1) * q + (hermiteR n * q).derivative =
        Polynomial.X * (hermiteR n * q) + hermiteR n * q.derivative := by
      rw [hermiteR_succ, Polynomial.derivative_mul]
      ring
    have h2 := congrArg gaussInt h1
    rw [gaussInt_add, gaussInt_add, gaussInt_derivative, add_comm] at h2
    rw [add_left_cancel h2, ih, Function.iterate_succ_apply]

/-- **Orthogonality of the Hermite polynomials** for the weight `e^{-x²/2}`. -/
theorem integral_hermite_mul_hermite (m n : ℕ) :
    ∫ x : ℝ, (hermiteR m).eval x * (hermiteR n).eval x * rexp (-(1 / 2 * x ^ 2)) =
      if m = n then √(2 * π) * n.factorial else 0 := by
  -- the case `n ≤ m`
  have key (m n : ℕ) (h : n ≤ m) : gaussInt (hermiteR m * hermiteR n) =
      if m = n then √(2 * π) * n.factorial else 0 := by
    rw [gaussInt_hermiteR_mul]
    split_ifs with hmn
    · subst hmn
      have h1 : Polynomial.derivative^[m] (hermiteR m) = Polynomial.C (m.factorial : ℝ) := by
        have h2 : (Polynomial.derivative^[m] (hermiteR m)).natDegree = 0 :=
          Nat.le_zero.1 ((Polynomial.natDegree_iterate_derivative _ _).trans
            (by rw [natDegree_hermiteR, Nat.sub_self]))
        rw [Polynomial.eq_C_of_natDegree_eq_zero h2, Polynomial.coeff_iterate_derivative, zero_add,
          Nat.descFactorial_self]
        have h3 := (hermiteR_monic m).coeff_natDegree
        rw [natDegree_hermiteR] at h3
        rw [h3, nsmul_eq_mul, mul_one]
      rw [h1, gaussInt]
      simp only [Polynomial.eval_C]
      rw [integral_const_mul]
      have h4 := integral_gaussian (1 / 2)
      simp only [neg_mul] at h4
      rw [h4, show π / (1 / 2) = 2 * π by ring, mul_comm]
    · rw [Polynomial.iterate_derivative_eq_zero (by rw [natDegree_hermiteR]; omega), gaussInt]
      simp
  have h1 (m n : ℕ) : ∫ x : ℝ, (hermiteR m).eval x * (hermiteR n).eval x *
      rexp (-(1 / 2 * x ^ 2)) = gaussInt (hermiteR m * hermiteR n) := by
    simp only [gaussInt, Polynomial.eval_mul]
  rw [h1]
  rcases le_total n m with h | h
  · exact key m n h
  · rw [mul_comm, key n m h]
    simp only [eq_comm (a := n)]
    split_ifs with h2
    · rw [h2]
    · rfl

/-! ### The integral of the squared determinant -/

/-- The product `Δ(v) = ∏_{i<j} (v_j - v_i)`. -/
def vandProd {R : Type*} [CommRing R] {k : ℕ} (v : Fin k → R) : R := ∏ i, ∏ j ∈ Ioi i, (v j - v i)

theorem vandProd_eq_det {k : ℕ} (v : Fin k → ℝ) :
    vandProd v = ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℝ) *
      ∏ i, (hermiteR (σ i)).eval (v i) := by
  rw [vandProd, ← Matrix.det_vandermonde, Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v
    (fun j => hermiteR j) (fun j => natDegree_hermiteR _) fun j => hermiteR_monic _,
    ← Matrix.det_transpose, Matrix.det_apply']
  rfl

/-- The products in the expansion of `Δ(η)² e^{-|η|²/2}`. -/
theorem vandProd_sq_mul_exp {k : ℕ} (v : Fin k → ℝ) :
    vandProd v ^ 2 * rexp (-(1 / 2 * ∑ i, v i ^ 2)) =
      ∑ σ : Equiv.Perm (Fin k), ∑ ρ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign ρ : ℝ)) *
          ∏ i, ((hermiteR (σ i)).eval (v i) * (hermiteR (ρ i)).eval (v i) *
            rexp (-(1 / 2 * v i ^ 2))) := by
  have h1 : rexp (-(1 / 2 * ∑ i, v i ^ 2)) = ∏ i, rexp (-(1 / 2 * v i ^ 2)) := by
    rw [← exp_sum, sum_neg_distrib, mul_sum]
  rw [h1, sq, vandProd_eq_det, sum_mul_sum, sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun ρ _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib]
  ring

theorem integrable_hermite_prod {k : ℕ} (σ ρ : Equiv.Perm (Fin k)) :
    Integrable fun v : Fin k → ℝ => ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign ρ : ℝ)) *
      ∏ i, ((hermiteR (σ i)).eval (v i) * (hermiteR (ρ i)).eval (v i) *
        rexp (-(1 / 2 * v i ^ 2))) := by
  refine Integrable.const_mul ?_ _
  refine Integrable.fintype_prod (f := fun i (x : ℝ) => (hermiteR (σ i)).eval x *
    (hermiteR (ρ i)).eval x * rexp (-(1 / 2 * x ^ 2))) fun i => ?_
  have := integrable_eval_mul_exp (hermiteR (σ i) * hermiteR (ρ i)) (c := 1 / 2) (by norm_num)
  simpa only [Polynomial.eval_mul] using this

theorem integrable_vandProd_sq (k : ℕ) :
    Integrable fun v : Fin k → ℝ => vandProd v ^ 2 * rexp (-(1 / 2 * ∑ i, v i ^ 2)) := by
  simp only [vandProd_sq_mul_exp]
  exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun ρ _ =>
    integrable_hermite_prod σ ρ

theorem factorial_mul_prod_factorial (k : ℕ) :
    (k.factorial : ℝ) * ∏ j ∈ range k, (j.factorial : ℝ) =
      ∏ j ∈ range k, ((j + 1).factorial : ℝ) := by
  rw [mul_comm, ← prod_range_succ (fun j => (j.factorial : ℝ)), prod_range_succ']
  simp

/-- `∫_{ℝᵏ} Δ(η)² e^{-|η|²/2} dη = (2π)^{k/2} ∏_{j=1}^k j!`. -/
theorem integral_vandProd_sq (k : ℕ) :
    ∫ v : Fin k → ℝ, vandProd v ^ 2 * rexp (-(1 / 2 * ∑ i, v i ^ 2)) =
      √(2 * π) ^ k * ∏ j ∈ range k, ((j + 1).factorial : ℝ) := by
  simp only [vandProd_sq_mul_exp]
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun ρ _ => integrable_hermite_prod σ ρ]
  have h1 (σ : Equiv.Perm (Fin k)) : ∫ v : Fin k → ℝ, ∑ ρ : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign ρ : ℝ)) *
        ∏ i, ((hermiteR (σ i)).eval (v i) * (hermiteR (ρ i)).eval (v i) *
          rexp (-(1 / 2 * v i ^ 2))) = √(2 * π) ^ k * ∏ j ∈ range k, (j.factorial : ℝ) := by
    rw [integral_finsetSum _ fun ρ _ => integrable_hermite_prod σ ρ, sum_eq_single σ]
    · rw [integral_const_mul]
      rw [integral_fintype_prod_volume_eq_prod fun i (x : ℝ) => (hermiteR (σ i)).eval x *
        (hermiteR (σ i)).eval x * rexp (-(1 / 2 * x ^ 2))]
      simp only [integral_hermite_mul_hermite, ite_true]
      have h2 : ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ)) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [h2, one_mul, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        Equiv.prod_comp σ fun i : Fin k => ((i : ℕ).factorial : ℝ),
        Fin.prod_univ_eq_prod_range fun i => (i.factorial : ℝ)]
    · intro ρ _ hρ
      obtain ⟨i, hi⟩ : ∃ i, σ i ≠ ρ i := by
        by_contra! h
        exact hρ (Equiv.ext fun i => (h i).symm)
      rw [integral_const_mul]
      rw [integral_fintype_prod_volume_eq_prod fun i (x : ℝ) => (hermiteR (σ i)).eval x *
        (hermiteR (ρ i)).eval x * rexp (-(1 / 2 * x ^ 2)), prod_eq_zero (mem_univ i), mul_zero]
      rw [integral_hermite_mul_hermite, ite_eq_right]
      exact fun h => hi (Fin.ext h)
    · exact fun h => absurd (mem_univ _) h
  simp only [h1]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_left_comm]
  rw [factorial_mul_prod_factorial]

/-! ### The integral over the hyperplane `η₀ = 0` -/

/-- The quadratic form `|w|² - (∑ w_j)²/(r + 1)` on `ℝʳ`. -/
def quadQ {r : ℕ} (w : Fin r → ℝ) : ℝ := ∑ j, w j ^ 2 - (∑ j, w j) ^ 2 / (r + 1)

theorem vandProd_add_const {R : Type*} [CommRing R] {k : ℕ} (v : Fin k → R) (a : R) :
    vandProd (fun i => v i + a) = vandProd v := by
  simp only [vandProd, add_sub_add_right_eq_sub]

/-- The substitution `η = (t, t + w)` in `Δ(η)² e^{-|η|²/2}`. -/
theorem vandProd_shift {r : ℕ} (t : ℝ) (w : Fin r → ℝ) :
    vandProd (Fin.cons t (fun j => w j + t) : Fin (r + 1) → ℝ) ^ 2 *
        rexp (-(1 / 2 * ∑ i, (Fin.cons t (fun j => w j + t) : Fin (r + 1) → ℝ) i ^ 2)) =
      vandProd (Fin.cons 0 w : Fin (r + 1) → ℝ) ^ 2 * rexp (-(1 / 2 * quadQ w)) *
        rexp (-((r + 1) / 2) * (t + (∑ j, w j) / (r + 1)) ^ 2) := by
  have h1 : (Fin.cons t (fun j => w j + t) : Fin (r + 1) → ℝ) =
      fun i => (Fin.cons 0 w : Fin (r + 1) → ℝ) i + t := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [h1, vandProd_add_const, mul_assoc, ← exp_add]
  congr 2
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, zero_add, add_sq, sum_add_distrib, ← sum_mul,
    ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, quadQ]
  have : (r : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- **The constant in Theorem E.** For `k = r + 1`,
`I_k = ∫_{ℝ^{k-1}} e^{-Q(w)/2} Δ(0, w)² dw = √k (2π)^{(k-1)/2} ∏_{j=1}^k j!`. -/
theorem integral_vandProd_cons_sq (r : ℕ) :
    ∫ w : Fin r → ℝ, vandProd (Fin.cons 0 w : Fin (r + 1) → ℝ) ^ 2 * rexp (-(1 / 2 * quadQ w)) =
      √(r + 1) * √(2 * π) ^ r * ∏ j ∈ range (r + 1), ((j + 1).factorial : ℝ) := by
  let F (v : Fin (r + 1) → ℝ) : ℝ := vandProd v ^ 2 * rexp (-(1 / 2 * ∑ i, v i ^ 2))
  have hF : Integrable F := integrable_vandProd_sq (r + 1)
  let S (p : ℝ × (Fin r → ℝ)) : ℝ × (Fin r → ℝ) := (p.1, fun j => p.2 j + p.1)
  have hS : MeasurePreserving S ((volume : Measure ℝ).prod volume) (volume.prod volume) := by
    refine (MeasurePreserving.id volume).skew_product (g := fun t (w : Fin r → ℝ) j => w j + t)
      (by fun_prop) (.of_forall fun t => ?_)
    exact (measurePreserving_add_right volume (fun _ : Fin r => t)).map_eq
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0).symm
  have he : MeasurePreserving e ((volume : Measure ℝ).prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0).symm
  have he' (p : ℝ × (Fin r → ℝ)) : e p = Fin.cons p.1 p.2 := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero]
    rfl
  have hT : MeasurePreserving (e ∘ S) ((volume : Measure ℝ).prod volume) volume := he.comp hS
  have hTF (p : ℝ × (Fin r → ℝ)) : F ((e ∘ S) p) =
      vandProd (Fin.cons 0 p.2 : Fin (r + 1) → ℝ) ^ 2 * rexp (-(1 / 2 * quadQ p.2)) *
        rexp (-((r + 1) / 2) * (p.1 + (∑ j, p.2 j) / (r + 1)) ^ 2) := by
    rw [← vandProd_shift, Function.comp_apply, he']
  have hint : Integrable (fun p => F ((e ∘ S) p)) ((volume : Measure ℝ).prod volume) :=
    (hT.integrable_comp hF.aestronglyMeasurable).2 hF
  have h1 : ∫ p, F ((e ∘ S) p) ∂((volume : Measure ℝ).prod volume) = ∫ v, F v := by
    rw [← hT.map_eq, integral_map hT.measurable.aemeasurable]
    rw [hT.map_eq]
    exact hF.aestronglyMeasurable
  rw [integral_prod_symm _ hint] at h1
  simp only [hTF] at h1
  have h2 (w : Fin r → ℝ) : ∫ t : ℝ, vandProd (Fin.cons 0 w : Fin (r + 1) → ℝ) ^ 2 *
      rexp (-(1 / 2 * quadQ w)) * rexp (-((r + 1) / 2) * (t + (∑ j, w j) / (r + 1)) ^ 2) =
      vandProd (Fin.cons 0 w : Fin (r + 1) → ℝ) ^ 2 * rexp (-(1 / 2 * quadQ w)) *
        √(2 * π / (r + 1)) := by
    rw [integral_const_mul, integral_add_right_eq_self fun t : ℝ => rexp (-((r + 1) / 2) * t ^ 2),
      integral_gaussian]
    congr 2
    field_simp
  simp only [h2] at h1
  rw [integral_mul_const, integral_vandProd_sq] at h1
  have h3 : (0 : ℝ) < r + 1 := by positivity
  rw [sqrt_div (by positivity), mul_div_assoc', div_eq_iff (sqrt_pos.2 h3).ne'] at h1
  have h4 : √(2 * π) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  refine mul_right_cancel₀ h4 (h1.trans ?_)
  ring

end SymRestr
