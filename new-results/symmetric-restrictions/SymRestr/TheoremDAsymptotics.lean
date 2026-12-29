module

public import SymRestr.Lib.Cumulant
public import SymRestr.Lib.LocalLimit
public import SymRestr.Lib.TorusAverage
public import SymRestr.TheoremD
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The asymptotics of Theorem D

For odd degrees `d₁, …, dₘ` let `N_ℝ(d)` be the coefficient `SymRestr.realCountCoeff d` and
`σ² = ∑ v_{dᵢ}`. Then `N_ℝ(d) ~ √(2/(πσ²)) ∏ c_{dᵢ} g_{dᵢ}(1)` as `σ → ∞`, uniformly in the number
of the forms and in their degrees.

* `SymRestr.integral_eval_exp`: a coefficient of a polynomial as an average over the circle;
* `SymRestr.realCountCoeff_eq_integral`: `N_ℝ(d)` as an integral of the characteristic function of a
  sum of independent Bernoulli variables;
* `SymRestr.theorem_D_tendsto`: the limit along the filter `σ → ∞` on all tuples of odd degrees;
* `SymRestr.theorem_D_asymptotic`: the same with `ε` and `σ₀`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter Topology Real

namespace SymRestr

/-! ### Coefficients as integrals -/

/-- A coefficient of a polynomial is an average over the unit circle. -/
theorem integral_eval_exp (G : Polynomial ℂ) (k : ℕ) :
    ∫ t in Set.Icc (-π) π, G.eval (Complex.exp (Complex.I * t)) *
      Complex.exp (-(Complex.I * (k * t))) = 2 * π * G.coeff k := by
  have h1 (t : ℝ) : G.eval (Complex.exp (Complex.I * t)) * Complex.exp (-(Complex.I * (k * t))) =
      ∑ i ∈ G.support, G.coeff i * Complex.exp (Complex.I * (((i : ℤ) - k : ℤ) * t)) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp only [h1]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, integral_exp_int, sub_eq_zero, Nat.cast_inj]
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · ring
    · rw [Polynomial.notMem_support_iff.1 h, mul_zero]
  · intro i _
    exact (by fun_prop : Continuous fun t : ℝ => G.coeff i *
      Complex.exp (Complex.I * (((i : ℤ) - k : ℤ) * t))).integrableOn_Icc

/-! ### The Bernoulli variables -/

section Bernoulli

/-- The probability `p = u²/(u² + v²)`. -/
def pairProb (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) ^ 2 / ((p.1 : ℝ) ^ 2 + p.2 ^ 2)

/-- The index set of the factors of `g = ∏ g_{dᵢ}`. -/
def factorIndex {m : ℕ} (d : Fin m → ℕ) : Finset (Σ _ : Fin m, ℕ × ℕ) :=
  univ.sigma fun i => oddPairs (d i)

/-- The characteristic function `E e^{it(Σ - b/2)}` of the centered sum of independent Bernoulli
variables with the parameters `u²/(u² + v²)`, one for each factor of `g`. -/
def realChar {m : ℕ} (d : Fin m → ℕ) (t : ℝ) : ℂ :=
  ∏ l ∈ factorIndex d, (∑ j : Fin 2, ((![1 - pairProb l.2, pairProb l.2] j : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((![-(t * pairProb l.2), t * (1 - pairProb l.2)] j : ℝ) : ℂ))) ^
      pairMult (d l.1) l.2

/-- The variance `σ² = ∑ v_{dᵢ}`. -/
def varSum {m : ℕ} (d : Fin m → ℕ) : ℝ := ∑ i, varV (d i)

variable {m : ℕ} {d : Fin m → ℕ}

theorem sq_add_sq_pos {p : ℕ × ℕ} {k : ℕ} (hp : p ∈ oddPairs k) :
    0 < (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
  have := (mem_oddPairs.1 hp).1
  have h : (0 : ℝ) < p.1 := by exact_mod_cast this
  positivity

theorem pairProb_nonneg (p : ℕ × ℕ) : 0 ≤ pairProb p := by
  unfold pairProb
  positivity

theorem pairProb_le_one (p : ℕ × ℕ) : pairProb p ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem pairProb_mul {p : ℕ × ℕ} {k : ℕ} (hp : p ∈ oddPairs k) :
    pairProb p * (1 - pairProb p) =
      (p.1 : ℝ) ^ 2 * p.2 ^ 2 / ((p.1 : ℝ) ^ 2 + p.2 ^ 2) ^ 2 := by
  have := (sq_add_sq_pos hp).ne'
  unfold pairProb
  field_simp
  ring

/-- The mean of the sum of the Bernoulli variables of one form is `b_d / 2`. -/
theorem sum_pairProb (k : ℕ) :
    ∑ p ∈ oddPairs k, (pairMult k p : ℝ) * pairProb p = (degG k : ℝ) / 2 := by
  have h1 := sum_oddPairs_swap k fun p => (pairMult k p : ℝ) * pairProb p
  have h2 : ∑ p ∈ oddPairs k, ((pairMult k p : ℝ) * pairProb p +
      pairMult k p.swap * pairProb p.swap) = degG k := by
    rw [degG, Nat.cast_sum]
    refine sum_congr rfl fun p hp => ?_
    have := (sq_add_sq_pos hp).ne'
    have h3 : (p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2 ≠ 0 := by rwa [add_comm]
    rw [pairMult_swap, ← mul_add]
    unfold pairProb
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [add_comm ((p.2 : ℝ) ^ 2) ((p.1 : ℝ) ^ 2), ← add_div, div_self this, mul_one]
  rw [sum_add_distrib, h1] at h2
  linarith

theorem sum_pairProb_factorIndex :
    ∑ l ∈ factorIndex d, (pairMult (d l.1) l.2 : ℝ) * pairProb l.2 =
      ((∑ i, degG (d i) : ℕ) : ℝ) / 2 := by
  rw [factorIndex, sum_sigma, Nat.cast_sum, sum_div]
  exact sum_congr rfl fun i _ => sum_pairProb (d i)

theorem varSum_eq : varSum d =
    ∑ l ∈ factorIndex d, (pairMult (d l.1) l.2 : ℝ) * (pairProb l.2 * (1 - pairProb l.2)) := by
  rw [factorIndex, sum_sigma]
  exact sum_congr rfl fun i _ => sum_congr rfl fun p hp => by rw [pairProb_mul hp]

theorem varSum_nonneg : 0 ≤ varSum d := by
  unfold varSum varV
  positivity

/-- The factors of `realChar`. -/
theorem sum_bernoulli_eq (p t : ℝ) :
    ∑ j : Fin 2, ((![1 - p, p] j : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((![-(t * p), t * (1 - p)] j : ℝ) : ℂ)) =
    (p * Complex.exp (Complex.I * t) + (1 - p)) * Complex.exp (-(Complex.I * (t * p))) := by
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [add_mul, mul_assoc, ← Complex.exp_add]
  push_cast
  rw [add_comm]
  congr 3
  · ring
  · ring

/-- `g(e^{it}) e^{-itb/2} = g(1) ψ(t)`. -/
theorem eval_exp_eq (t : ℝ) {k : ℕ} (hk : ∑ i, degG (d i) = k + k) :
    ((∏ i, polyG (d i)).map (Nat.castRingHom ℂ)).eval (Complex.exp (Complex.I * t)) *
      Complex.exp (-(Complex.I * (k * t))) =
    (((∏ i, polyG (d i)).eval 1 : ℕ) : ℂ) * realChar d t := by
  have h1 : (k : ℂ) * t = ∑ l ∈ factorIndex d, (pairMult (d l.1) l.2 : ℂ) * (t * pairProb l.2) := by
    have h2 := sum_pairProb_factorIndex (d := d)
    rw [hk] at h2
    push_cast at h2
    have h3 : (k : ℝ) * t = ∑ l ∈ factorIndex d, (pairMult (d l.1) l.2 : ℝ) *
        (t * pairProb l.2) := by
      rw [show (k : ℝ) = ((k : ℝ) + k) / 2 by ring, ← h2, sum_mul]
      exact sum_congr rfl fun l _ => by ring
    exact_mod_cast h3
  rw [h1, mul_sum, ← sum_neg_distrib, Complex.exp_sum, realChar]
  have h4 (x : ℂ) : ((∏ i, polyG (d i)).map (Nat.castRingHom ℂ)).eval x =
      ∏ l ∈ factorIndex d, ((l.2.1 : ℂ) ^ 2 * x + (l.2.2 : ℂ) ^ 2) ^ pairMult (d l.1) l.2 := by
    rw [Polynomial.map_prod, Polynomial.eval_prod, factorIndex, prod_sigma]
    refine prod_congr rfl fun i _ => ?_
    rw [polyG, Polynomial.map_prod, Polynomial.eval_prod]
    simp
  have h5 : (((∏ i, polyG (d i)).eval 1 : ℕ) : ℂ) =
      ∏ l ∈ factorIndex d, ((l.2.1 : ℂ) ^ 2 + (l.2.2 : ℂ) ^ 2) ^ pairMult (d l.1) l.2 := by
    have := h4 1
    simp only [mul_one] at this
    rw [← this, Polynomial.eval_map, Polynomial.eval₂_at_one]
    rfl
  rw [h4, h5, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun l hl => ?_
  have h6 := (sq_add_sq_pos (mem_sigma.1 hl).2).ne'
  have h7 : (l.2.1 : ℂ) ^ 2 + (l.2.2 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h6
  rw [sum_bernoulli_eq, mul_pow, ← Complex.exp_nat_mul,
    ← mul_assoc (((l.2.1 : ℂ) ^ 2 + (l.2.2 : ℂ) ^ 2) ^ _),
    ← mul_pow ((l.2.1 : ℂ) ^ 2 + (l.2.2 : ℂ) ^ 2)]
  congr 2
  · unfold pairProb
    push_cast
    field_simp
    ring
  · ring

/-- **The coefficient as an integral.** `N_ℝ(d) = ∏ c_{dᵢ} g_{dᵢ}(1) · (P(Σ = b/2) +
P(Σ = b/2 - 1))` with the probabilities written as integrals of the characteristic function. -/
theorem realCountCoeff_eq_integral (hd : ∀ i, Odd (d i)) :
    ((realCountCoeff d : ℝ) : ℂ) = (∏ i, ((factorC (d i) * (polyG (d i)).eval 1 : ℕ) : ℂ)) *
      ((2 * π)⁻¹ * ∫ t in Set.Icc (-π) π, realChar d t * (1 + Complex.exp (Complex.I * t))) := by
  obtain ⟨⟨k, hk⟩, h⟩ := theorem_D_formula hd rfl rfl
  have hk' : ∑ i, degG (d i) = k + k := by rw [← natDegree_prod_polyG, hk]
  set G := ∏ i, polyG (d i) with hG
  let H : Polynomial ℂ := (1 + Polynomial.X) * G.map (Nat.castRingHom ℂ)
  have h1 : H.coeff k = G.coeff k + if k = 0 then 0 else (G.coeff (k - 1) : ℂ) := by
    simp only [H, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_map]
    rcases k with _ | k
    · simp
    · simp [Polynomial.coeff_X_mul]
  have h2 : (realCountCoeff d : ℂ) = (∏ i, (factorC (d i) : ℂ)) * H.coeff k := by
    rw [h, h1, hk, show (k + k) / 2 = k by omega]
    push_cast
    congr 2
    by_cases h0 : k = 0
    · simp [h0]
    · simp [h0]
  have h3 := integral_eval_exp H k
  have h4 (t : ℝ) : H.eval (Complex.exp (Complex.I * t)) * Complex.exp (-(Complex.I * (k * t))) =
      ((G.eval 1 : ℕ) : ℂ) * (realChar d t * (1 + Complex.exp (Complex.I * t))) := by
    rw [← mul_assoc (((G.eval 1 : ℕ) : ℂ)), ← eval_exp_eq t hk']
    simp only [H, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
    ring
  simp only [h4] at h3
  rw [integral_const_mul] at h3
  have h5 : ((∏ i, (polyG (d i)).eval 1 : ℕ) : ℂ) = ((G.eval 1 : ℕ) : ℂ) := by
    rw [hG, Polynomial.eval_prod]
  have hπ : (2 * π : ℂ) ≠ 0 := by simp [pi_ne_zero]
  rw [Complex.ofReal_ratCast, h2, eq_comm]
  push_cast at h5 ⊢
  rw [prod_mul_distrib, h5]
  calc _ = (∏ i, (factorC (d i) : ℂ)) * ((2 * π : ℂ)⁻¹ * (((G.eval 1 : ℕ) : ℂ) *
        ∫ t in Set.Icc (-π) π, realChar d t * (1 + Complex.exp (Complex.I * t)))) := by ring
    _ = _ := by rw [h3, inv_mul_cancel_left₀ hπ]

/-! ### Decay and expansion -/

theorem continuous_realChar : Continuous (realChar d) := by
  unfold realChar
  refine continuous_finsetProd _ fun l _ => .pow (continuous_finsetSum _ fun j _ => ?_) _
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one] <;>
    fun_prop

/-- `|1 - p + p e^{it}|² = 1 - 2p(1-p)(1 - cos t)`, so the factor is at most
`exp(-2p(1-p)t²/π²)` for `|t| ≤ π`. -/
theorem norm_bernoulli_le {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : |t| ≤ π) :
    ‖(p * Complex.exp (Complex.I * t) + (1 - p)) * Complex.exp (-(Complex.I * (t * p)))‖ ≤
      rexp (-(p * (1 - p) * (2 / π ^ 2 * t ^ 2))) := by
  have h1 : ‖Complex.exp (-(Complex.I * (t * p)))‖ = 1 := by
    rw [show -(Complex.I * (t * p)) = Complex.I * ((-(t * p) : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_exp_I_mul_ofReal _
  rw [norm_mul, h1, mul_one]
  have h2 : ‖(p * Complex.exp (Complex.I * t) + (1 - p) : ℂ)‖ ^ 2 =
      1 - 2 * (p * (1 - p)) * (1 - cos t) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_comm Complex.I]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination p ^ 2 * sin_sq_add_cos_sq t
  have h3 := cos_le_one_sub_mul_cos_sq ht
  have h4 : 0 ≤ p * (1 - p) := mul_nonneg hp (by linarith)
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  rw [h2, ← Real.exp_nat_mul]
  refine le_trans ?_ (Real.add_one_le_exp _)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

/-- `|ψ(t)| ≤ exp(-2σ²t²/π²)` for `|t| ≤ π`. -/
theorem norm_realChar_le {t : ℝ} (ht : |t| ≤ π) :
    ‖realChar d t‖ ≤ rexp (-(varSum d * (2 / π ^ 2 * t ^ 2))) := by
  rw [realChar, norm_prod, varSum_eq, sum_mul, ← sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => ?_
  rw [sum_bernoulli_eq, norm_pow, show -(pairMult (d l.1) l.2 * (pairProb l.2 *
    (1 - pairProb l.2)) * (2 / π ^ 2 * t ^ 2)) = pairMult (d l.1) l.2 * -(pairProb l.2 *
    (1 - pairProb l.2) * (2 / π ^ 2 * t ^ 2)) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_bernoulli_le (pairProb_nonneg _) (pairProb_le_one _) ht) _

/-- `ψ(t) = exp(-½σ²t² + O(σ²|t|³))` for `|t| ≤ ½`. -/
theorem realChar_eq_exp {t : ℝ} (ht : |t| ≤ 1 / 2) : ∃ R : ℂ, ‖R‖ ≤ 1 * |t| ^ 3 * varSum d ∧
    realChar d t = Complex.exp (-(varSum d * t ^ 2 : ℝ) / 2 + R) := by
  have h0 (l : Σ _ : Fin m, ℕ × ℕ) := pairProb_nonneg l.2
  have h1 (l : Σ _ : Fin m, ℕ × ℕ) := pairProb_le_one l.2
  obtain ⟨R, hR, h⟩ := exists_prod_char_eq_exp (factorIndex d) (fun l => pairMult (d l.1) l.2)
    (p := fun l => ![1 - pairProb l.2, pairProb l.2])
    (y := fun l => ![-(t * pairProb l.2), t * (1 - pairProb l.2)]) (η := |t|)
    (fun l _ j => by fin_cases j <;> simp [h0 l, h1 l]) (fun l _ => by simp [Fin.sum_univ_two])
    ht (fun l _ j => by
      fin_cases j
      · simpa [abs_mul, abs_of_nonneg (h0 l)] using
          mul_le_of_le_one_right (abs_nonneg t) (h1 l)
      · have : |1 - pairProb l.2| ≤ 1 := abs_le.2 ⟨by linarith [h1 l], by linarith [h0 l]⟩
        simpa [abs_mul] using mul_le_of_le_one_right (abs_nonneg t) this)
    (fun l _ => by simp [Fin.sum_univ_two]; ring)
  have h2 : ∑ l ∈ factorIndex d, (pairMult (d l.1) l.2 : ℝ) *
      ∑ j, ![1 - pairProb l.2, pairProb l.2] j *
        ![-(t * pairProb l.2), t * (1 - pairProb l.2)] j ^ 2 = varSum d * t ^ 2 := by
    rw [varSum_eq, sum_mul]
    refine sum_congr rfl fun l _ => ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [h2] at hR h
  refine ⟨R, hR.trans (le_of_eq ?_), h⟩
  rw [← sq_abs t]
  ring

end Bernoulli

/-! ### Theorem D -/

/-- The right side `√(2/(πσ²)) ∏ c_{dᵢ} g_{dᵢ}(1)` of the asymptotics in Theorem D. -/
def realCountMain {m : ℕ} (d : Fin m → ℕ) : ℝ :=
  √(2 / (π * varSum d)) * ∏ i, ((factorC (d i) * (polyG (d i)).eval 1 : ℕ) : ℝ)

theorem factorC_mul_eval_pos (d : ℕ) : 0 < factorC d * (polyG d).eval 1 := by
  refine Nat.mul_pos (prod_pos fun u hu => pow_pos ?_ _) ?_
  · have := (mem_Icc.1 (mem_filter.1 hu).1).1
    omega
  · rw [polyG, Polynomial.eval_prod]
    refine prod_pos fun p hp => ?_
    have h1 : 0 < p.1 ^ 2 := pow_pos (mem_oddPairs.1 hp).1 _
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    positivity

/-- The filter `σ → ∞` on the tuples of odd degrees of all lengths. -/
def sigmaToInfty : Filter (Σ m : ℕ, Fin m → ℕ) :=
  comap (fun a => varSum a.2) atTop ⊓ 𝓟 {a | ∀ i, Odd (a.2 i)}

/-- **Theorem D, the asymptotics.** The quotient of `N_ℝ(d)` and `√(2/(πσ²)) ∏ c_{dᵢ} g_{dᵢ}(1)`
tends to `1` as `σ → ∞`, where `d` runs through the tuples of odd degrees of all lengths. -/
theorem theorem_D_tendsto :
    Tendsto (fun a : Σ m : ℕ, Fin m → ℕ => (realCountCoeff a.2 : ℝ) / realCountMain a.2)
      sigmaToInfty (𝓝 1) := by
  have hA : Tendsto (fun a : Σ m : ℕ, Fin m → ℕ => varSum a.2) sigmaToInfty atTop :=
    tendsto_comap.mono_left inf_le_left
  have hodd : ∀ᶠ a in sigmaToInfty, ∀ i, Odd (a.2 i) :=
    (eventually_principal.2 fun _ h => h : ∀ᶠ a in 𝓟 {a : Σ m : ℕ, Fin m → ℕ |
      ∀ i, Odd (a.2 i)}, ∀ i, Odd (a.2 i)).filter_mono inf_le_right
  have hcg : sigmaToInfty.IsCountablyGenerated := by
    unfold sigmaToInfty
    infer_instance
  have hlim := tendsto_integral_local_limit (μ := (volume : Measure ℝ)) hA
    (measurableSet_Icc (a := -π) (b := π)) (Icc_mem_nhds (by linarith [pi_pos]) pi_pos)
    (ψ := fun a => realChar a.2) (.of_forall fun a => continuous_realChar)
    (Q := fun t => t ^ 2) (q := fun t => 2 / π ^ 2 * t ^ 2)
    (fun s t => by simp [mul_pow]) (fun s t => by simp [mul_pow]; ring)
    (.of_forall fun a t ht => norm_realChar_le (abs_le.2 ht)) (r := 1 / 2) (K := 1) (by norm_num)
    (.of_forall fun a t ht => realChar_eq_exp ht)
    (W := fun t => 1 + Complex.exp (Complex.I * t)) (P := fun _ => 2) (by fun_prop)
    (P' := fun _ => 2) (N := 0) (fun w => by
      have h1 : Tendsto (fun s : ℝ => s⁻¹ • w) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const w
      have h2 : Tendsto (fun t : ℝ => 1 + Complex.exp (Complex.I * t)) (𝓝 0) (𝓝 2) := by
        have : Continuous fun t : ℝ => 1 + Complex.exp (Complex.I * t) := by fun_prop
        have h := this.tendsto 0
        rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_add_one_eq_two] at h
        exact h
      refine (h2.comp h1).congr fun s => ?_
      rw [pow_zero, one_mul, Function.comp_apply])
    (fun s _ w => by
      rw [pow_zero, one_mul]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_exp_I_mul_ofReal, norm_one]
      norm_num)
    (by
      have := (integrable_exp_neg_mul_sq (b := 2 / π ^ 2) (by positivity)).const_mul 2
      simpa only [neg_mul] using this)
  have hint : ∫ w : ℝ, Complex.exp (-((w ^ 2 : ℝ) : ℂ) / 2) * 2 = ((2 * √(2 * π) : ℝ) : ℂ) := by
    have h1 : ∀ w : ℝ, Complex.exp (-((w ^ 2 : ℝ) : ℂ) / 2) * 2 =
        ((rexp (-(1 / 2) * w ^ 2) * 2 : ℝ) : ℂ) := fun w => by
      push_cast
      congr 2
      ring
    simp only [h1]
    rw [integral_complex_ofReal, integral_mul_const, integral_gaussian]
    push_cast
    rw [show π / (1 / 2) = 2 * π by ring]
    ring
  rw [hint, Module.finrank_self] at hlim
  -- the constant
  have h2 : Tendsto (fun a : Σ m : ℕ, Fin m → ℕ => ((realCountCoeff a.2 : ℝ) / realCountMain a.2 :
      ℂ)) sigmaToInfty (𝓝 1) := by
    have h3 := hlim.const_mul (((2 * π)⁻¹ * √(π / 2) : ℝ) : ℂ)
    have h4 : (((2 * π)⁻¹ * √(π / 2) : ℝ) : ℂ) * ((2 * √(2 * π) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, show (2 * π)⁻¹ * √(π / 2) * (2 * √(2 * π)) =
        (2 * π)⁻¹ * 2 * (√(π / 2) * √(2 * π)) by ring, ← sqrt_mul (by positivity),
        show π / 2 * (2 * π) = π ^ 2 by ring, sqrt_sq pi_pos.le]
      have := pi_ne_zero
      rw [show (2 * π)⁻¹ * 2 * π = 1 by field_simp, Complex.ofReal_one]
    rw [h4] at h3
    refine h3.congr' ?_
    filter_upwards [hodd, hA.eventually_gt_atTop 0] with a ha1 ha2
    have h5 : (∏ i, ((factorC (a.2 i) * (polyG (a.2 i)).eval 1 : ℕ) : ℂ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (factorC_mul_eval_pos _).ne'
    have h6 : √(2 / (π * varSum a.2)) = (√(varSum a.2) * √(π / 2))⁻¹ := by
      rw [← sqrt_mul ha2.le, ← sqrt_inv]
      congr 1
      field_simp
    have h7 : √(varSum a.2) ≠ 0 := (sqrt_pos.2 ha2).ne'
    have h8 : √(π / 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    rw [realCountCoeff_eq_integral ha1, realCountMain, h6]
    push_cast
    push_cast at h5
    have h7' : (√(varSum a.2) : ℂ) ≠ 0 := by exact_mod_cast h7
    have h8' : (√(π / 2) : ℂ) ≠ 0 := by exact_mod_cast h8
    field_simp
  have h3 := (Complex.continuous_re.tendsto _).comp h2
  refine h3.congr fun a => ?_
  simp only [Function.comp_apply]
  rw [← Complex.ofReal_div, Complex.ofReal_re]

/-- **Theorem D, the asymptotics, uniform form.** For every `ε > 0` there is `σ₀` such that for all
`m` and all odd `d₁, …, dₘ` with `σ ≥ σ₀`, `σ² = ∑ v_{dᵢ}`, the quotient of `N_ℝ(d)` and
`√(2/(πσ²)) ∏ c_{dᵢ} g_{dᵢ}(1)` differs from `1` by at most `ε`. -/
theorem theorem_D_asymptotic {ε : ℝ} (hε : 0 < ε) : ∃ σ₀ : ℝ, ∀ (m : ℕ) (d : Fin m → ℕ),
    (∀ i, Odd (d i)) → σ₀ ≤ √(∑ i, varV (d i)) →
      |(realCountCoeff d : ℝ) /
        (√(2 / (π * ∑ i, varV (d i))) * ∏ i, (factorC (d i) * (polyG (d i)).eval 1 : ℝ)) - 1| ≤
          ε := by
  have h := theorem_D_tendsto.eventually (Metric.closedBall_mem_nhds 1 hε)
  rw [sigmaToInfty, eventually_inf_principal, eventually_comap] at h
  obtain ⟨V, hV⟩ := eventually_atTop.1 h
  refine ⟨√(max V 0), fun m d hd hσ => ?_⟩
  have h1 : V ≤ varSum d :=
    (le_max_left _ _).trans ((sqrt_le_sqrt_iff varSum_nonneg).1 hσ)
  have h2 := hV _ h1 ⟨m, d⟩ rfl hd
  rw [Real.dist_eq, realCountMain] at h2
  push_cast at h2
  exact_mod_cast h2

end SymRestr
