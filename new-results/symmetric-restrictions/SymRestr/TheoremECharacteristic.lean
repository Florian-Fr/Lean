module

public import SymRestr.Lib.Cumulant
public import SymRestr.Lib.LocalLimit
public import SymRestr.TheoremE
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The characteristic function in the proof of Theorem E

Let `k = r + 1` and let `d₁, …, dₘ ≥ 1` be degrees. For every `i` and every `ℓ ∈ ℕᵏ` with
`|ℓ| = dᵢ` let `X_{i,ℓ}` be the vector `e_j` with probability `ℓ_j / dᵢ`, and let `ψ` be the
characteristic function of the centered sum of these independent vectors, as a function on the
hyperplane where one coordinate is zero. This file treats the first coordinate as that one.

* `SymRestr.complexChar r d`: the function `ψ` on `ℝʳ`;
* `SymRestr.complexCountCoeff_eq_integral`: the formula (5.2) of the manuscript for the coefficient
  `N_ℂ(d; k)`;
* `SymRestr.sum_variance`: the covariance, `Var ⟨(0, θ), Σ⟩ = a Q(θ)`;
* `SymRestr.norm_complexChar_le`: the decay (5.3), with the constant `κ_k = 2/(π² k)`;
* `SymRestr.complexChar_eq_exp`: `ψ(θ) = exp(-½ a Q(θ) + O(a |θ|³))` for `|θ| ≤ ¼`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Real

namespace SymRestr

/-- The vector `(0, θ₁, …, θ_r)`. -/
def anchor {r : ℕ} (θ : Fin r → ℝ) : Fin (r + 1) → ℝ := Fin.cons 0 θ

@[simp] theorem anchor_zero {r : ℕ} (θ : Fin r → ℝ) : anchor θ 0 = 0 := rfl

@[simp] theorem anchor_succ {r : ℕ} (θ : Fin r → ℝ) (j : Fin r) : anchor θ j.succ = θ j := rfl

theorem continuous_anchor {r : ℕ} (j : Fin (r + 1)) :
    Continuous fun θ : Fin r → ℝ => anchor θ j := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa using continuous_const
  · simpa using continuous_apply j

/-- The number `a_d = (d-1) M_d / (d (k+1))`. -/
def varA (k d : ℕ) : ℝ := (d - 1) * monomialCount k d / (d * (k + 1))

/-- The number `a = ∑ a_{dᵢ}`. -/
def varASum (k : ℕ) {m : ℕ} (d : Fin m → ℕ) : ℝ := ∑ i, varA k (d i)

theorem varA_nonneg {k d : ℕ} (hd : 1 ≤ d) : 0 ≤ varA k d := by
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold varA
  have h : (0 : ℝ) ≤ d - 1 := by linarith
  positivity

/-- The indices `(i, ℓ)` with `|ℓ| = dᵢ`. -/
def expIndex (r : ℕ) {m : ℕ} (d : Fin m → ℕ) : Finset (Σ _ : Fin m, Fin (r + 1) → ℕ) :=
  univ.sigma fun i => piAntidiag univ (d i)

/-- The mean `⟨p, (0, θ)⟩` for the probability vector `p = ℓ/d`. -/
def expMean {r : ℕ} (d : ℕ) (ℓ : Fin (r + 1) → ℕ) (θ : Fin r → ℝ) : ℝ :=
  ∑ j, (ℓ j / d : ℝ) * anchor θ j

/-- The characteristic function `ψ(θ) = ∏ E e^{i⟨(0,θ), X_{i,ℓ} - E X_{i,ℓ}⟩}`. -/
def complexChar (r : ℕ) {m : ℕ} (d : Fin m → ℕ) (θ : Fin r → ℝ) : ℂ :=
  ∏ l ∈ expIndex r d, ∑ j, ((l.2 j / d l.1 : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((anchor θ j - expMean (d l.1) l.2 θ : ℝ) : ℂ))

variable {r m : ℕ} {d : Fin m → ℕ}

theorem mem_expIndex {l : Σ _ : Fin m, Fin (r + 1) → ℕ} :
    l ∈ expIndex r d ↔ ∑ j, l.2 j = d l.1 := by
  simp [expIndex]

theorem sum_prob_eq_one {k n : ℕ} (hn : 1 ≤ n) {ℓ : Fin k → ℕ} (h : ∑ j, ℓ j = n) :
    ∑ j, (ℓ j / n : ℝ) = 1 := by
  have h1 : ∑ j, (ℓ j : ℝ) = n := by exact_mod_cast h
  rw [← sum_div, h1, div_self (by positivity)]

/-! ### The coefficient as an integral -/

theorem isHomogeneous_weightProd (k d : ℕ) (hk : 1 ≤ k) :
    (weightProd k d).IsHomogeneous (monomialCount k d) := by
  rw [← card_piAntidiag_univ hk, card_eq_sum_ones]
  refine MvPolynomial.IsHomogeneous.prod _ _ _ fun ℓ _ => ?_
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  rw [MvPolynomial.smul_eq_C_mul]
  exact (MvPolynomial.isHomogeneous_X _ j).C_mul _

theorem isHomogeneous_offDiagProd (k : ℕ) (R : Type*) [CommRing R] :
    (offDiagProd k R).IsHomogeneous (k * (k - 1)) := by
  have h : k * (k - 1) = ∑ i : Fin k, ∑ _j ∈ univ.erase i, 1 := by
    simp [card_erase_of_mem]
  rw [h]
  refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ =>
    MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ => ?_
  exact (MvPolynomial.isHomogeneous_X _ i).sub (MvPolynomial.isHomogeneous_X _ j)

/-- `F_d(z) = d^{M_d} ∏ ∑ p_j z_j` with `p = ℓ/d`. -/
theorem eval_map_weightProd {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (z : Fin k → ℂ) :
    MvPolynomial.eval z ((weightProd k n).map (algebraMap ℚ ℂ)) =
      (n : ℂ) ^ monomialCount k n * ∏ ℓ ∈ piAntidiag (univ : Finset (Fin k)) n,
        ∑ j, ((ℓ j / n : ℝ) : ℂ) * z j := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [weightProd, map_prod, map_prod, ← card_piAntidiag_univ hk, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun ℓ _ => ?_
  rw [map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.smul_eq_C_mul]
  simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, map_natCast]
  push_cast
  field_simp

/-- The sum of the means is `(M/k) (θ₁ + ⋯ + θ_r)`. -/
theorem sum_expMean (hd : ∀ i, 1 ≤ d i) (hM : r + 1 ∣ ∑ i, monomialCount (r + 1) (d i))
    (θ : Fin r → ℝ) : ∑ l ∈ expIndex r d, expMean (d l.1) l.2 θ =
      (((∑ i, monomialCount (r + 1) (d i)) / (r + 1) : ℕ) : ℝ) * ∑ j, anchor θ j := by
  have hk : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_div hM hk, expIndex, sum_sigma, Nat.cast_sum, sum_div, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have hdi : (d i : ℝ) ≠ 0 := by exact_mod_cast (by have := hd i; omega : d i ≠ 0)
  simp only [expMean]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul, ← sum_div, sum_piAntidiag_apply (by omega) j]
  field_simp

/-- `∏ F_{dᵢ}(z) (z₁ ⋯ z_k)^{-M/k} = ∏ dᵢ^{M_{dᵢ}} ψ(θ)`, for `z = (1, e^{iθ₁}, …, e^{iθ_r})`. -/
theorem eval_prod_weightProd (hd : ∀ i, 1 ≤ d i) (hM : r + 1 ∣ ∑ i, monomialCount (r + 1) (d i))
    (θ : Fin r → ℝ) :
    MvPolynomial.eval (torusPoint (anchor θ))
        ((∏ i, weightProd (r + 1) (d i)).map (algebraMap ℚ ℂ)) *
      ((∏ j, torusPoint (anchor θ) j) ^ ((∑ i, monomialCount (r + 1) (d i)) / (r + 1)))⁻¹ =
        (∏ i, (d i : ℂ) ^ monomialCount (r + 1) (d i)) * complexChar r d θ := by
  have h1 : ((∏ j, torusPoint (anchor θ) j) ^
      ((∑ i, monomialCount (r + 1) (d i)) / (r + 1)))⁻¹ =
        ∏ l ∈ expIndex r d, Complex.exp (-(Complex.I * (expMean (d l.1) l.2 θ : ℝ))) := by
    simp only [torusPoint]
    rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_nat_mul, ← Complex.exp_neg,
      sum_neg_distrib, ← mul_sum, ← mul_sum]
    congr 2
    have h := sum_expMean hd hM θ
    have h' : ∑ l ∈ expIndex r d, ((expMean (d l.1) l.2 θ : ℝ) : ℂ) =
        (((∑ i, monomialCount (r + 1) (d i)) / (r + 1) : ℕ) : ℂ) * ∑ j, (anchor θ j : ℂ) := by
      exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) h
    rw [h']
    ring
  rw [h1, map_prod, map_prod, prod_congr rfl fun i _ => eval_map_weightProd (by omega) (hd i) _,
    prod_mul_distrib, mul_assoc, complexChar]
  congr 1
  rw [expIndex, prod_sigma, prod_sigma, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun ℓ _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [torusPoint, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **The formula (5.2).** For `k = r + 1`, `k ∣ M` and `dᵢ ≥ 1`, the coefficient `N_ℂ(d; k)` is
`∏ dᵢ^{M_{dᵢ}} / (k! (2π)^{k-1}) ∫ ψ(θ) |Δ(1, e^{iθ})|² dθ` over `[-π, π]^{k-1}`. -/
theorem complexCountCoeff_eq_integral (hd : ∀ i, 1 ≤ d i)
    (hM : r + 1 ∣ ∑ i, monomialCount (r + 1) (d i)) :
    ((complexCountCoeff (r + 1) d : ℚ) : ℂ) =
      (∏ i, (d i : ℂ) ^ monomialCount (r + 1) (d i)) / ((r + 1).factorial * (2 * π) ^ r) *
        ∫ θ in torusBox r, complexChar r d θ *
          ((‖vandProd (torusPoint (anchor θ))‖ ^ 2 : ℝ) : ℂ) := by
  set M := ∑ i, monomialCount (r + 1) (d i) with hMdef
  set Φ := ∏ i, weightProd (r + 1) (d i) with hΦ
  let p : MvPolynomial (Fin (r + 1)) ℂ := Φ.map (algebraMap ℚ ℂ) * offDiagProd (r + 1) ℂ
  have hp : p.IsHomogeneous (M + (r + 1) * r) := by
    refine .mul (.map ?_ _) (isHomogeneous_offDiagProd (r + 1) ℂ)
    exact .prod _ _ _ fun i _ => isHomogeneous_weightProd _ _ (by omega)
  obtain ⟨q, hq⟩ := hM
  have hq' : M / (r + 1) = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
  have h1 := integral_eval_anchored hp (m := constExp (r + 1) (r + 1 + q - 1)) (by
    simp only [constExp, Finsupp.equivFunOnFinite_symm_apply_apply, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, hq]
    rw [show r + 1 + q - 1 = q + r by omega]
    ring)
  have h2 : (complexCountCoeff (r + 1) d : ℂ) = ((r + 1).factorial : ℂ)⁻¹ *
      p.coeff (constExp (r + 1) (r + 1 + q - 1)) := by
    have h3 : p = (Φ * offDiagProd (r + 1) ℚ).map (algebraMap ℚ ℂ) := by
      simp [p, offDiagProd, map_prod]
    rw [h3, MvPolynomial.coeff_map, complexCountCoeff, ← hMdef, hq', ← hΦ, eq_ratCast]
    push_cast
    rfl
  have h4 (θ : Fin r → ℝ) : MvPolynomial.eval (torusPoint (anchor θ)) p *
      ∏ j, Complex.exp (-(Complex.I * (constExp (r + 1) (r + 1 + q - 1) j * anchor θ j))) =
        (∏ i, (d i : ℂ) ^ monomialCount (r + 1) (d i)) * (complexChar r d θ *
          ((‖vandProd (torusPoint (anchor θ))‖ ^ 2 : ℝ) : ℂ)) := by
    have h5 := eval_prod_weightProd hd ⟨q, hq⟩ θ
    rw [← hMdef, hq'] at h5
    rw [eval_mul_offDiagProd (k := r + 1) (n := r + 1 + q) (by omega) (by omega)
      (Φ.map (algebraMap ℚ ℂ)) (anchor θ), Nat.add_sub_cancel_left, h5, mul_assoc]
  change ∫ θ in torusBox r, MvPolynomial.eval (torusPoint (anchor θ)) p *
    ∏ j, Complex.exp (-(Complex.I * (constExp (r + 1) (r + 1 + q - 1) j * anchor θ j))) = _ at h1
  simp only [h4] at h1
  rw [integral_const_mul] at h1
  have hπ : (2 * π : ℂ) ≠ 0 := by simp [pi_ne_zero]
  rw [h2, div_mul_eq_mul_div, h1]
  field_simp

/-! ### Covariance -/

theorem sum_piAntidiag_mul_ite {k n : ℕ} (hk : 1 ≤ k) (i j : Fin k) :
    ∑ ℓ ∈ piAntidiag (univ : Finset (Fin k)) n, (ℓ i : ℝ) * ℓ j =
      mixedMoment k n + if i = j then n * monomialCount k n / k + mixedMoment k n else 0 := by
  split_ifs with h
  · subst h
    rw [sum_congr rfl fun ℓ _ => (sq (ℓ i : ℝ)).symm, sum_piAntidiag_sq hk]
    ring
  · rw [sum_piAntidiag_mul hk h, add_zero]

/-- The sum of the variances for one form: `a_d (|x|² - (∑ x_j)²/k)`. -/
theorem sum_variance_one {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (x : Fin k → ℝ) :
    ∑ ℓ ∈ piAntidiag (univ : Finset (Fin k)) n,
      ∑ j, (ℓ j / n : ℝ) * (x j - ∑ i, (ℓ i / n : ℝ) * x i) ^ 2 =
        varA k n * (∑ j, x j ^ 2 - (∑ j, x j) ^ 2 / k) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h1 : ∀ ℓ ∈ piAntidiag (univ : Finset (Fin k)) n,
      ∑ j, (ℓ j / n : ℝ) * (x j - ∑ i, (ℓ i / n : ℝ) * x i) ^ 2 =
        ∑ j, (ℓ j : ℝ) * (x j ^ 2 / n) - ∑ i, ∑ j, ((ℓ i : ℝ) * ℓ j) * (x i * x j / n ^ 2) := by
    intro ℓ hℓ
    have h2 := sum_prob_eq_one hn (mem_piAntidiag_univ.1 hℓ)
    set μ := ∑ i, (ℓ i / n : ℝ) * x i with hμ
    have h3 : ∑ i, ∑ j, ((ℓ i : ℝ) * ℓ j) * (x i * x j / n ^ 2) = μ * μ := by
      rw [hμ, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      field_simp
    have h4 : ∑ j, (ℓ j / n : ℝ) * (x j - μ) ^ 2 =
        ∑ j, (ℓ j : ℝ) * (x j ^ 2 / n) - 2 * μ * μ + μ ^ 2 * ∑ j, (ℓ j / n : ℝ) := by
      have h5 : 2 * μ * μ = ∑ j, 2 * μ * ((ℓ j / n : ℝ) * x j) := by rw [← mul_sum]
      rw [h5, mul_sum univ _ (μ ^ 2), ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [h4, h3, h2]
    ring
  rw [sum_congr rfl h1, sum_sub_distrib, sum_comm]
  have h5 : ∑ ℓ ∈ piAntidiag (univ : Finset (Fin k)) n,
      ∑ i, ∑ j, ((ℓ i : ℝ) * ℓ j) * (x i * x j / n ^ 2) =
        mixedMoment k n / n ^ 2 * (∑ j, x j) ^ 2 +
          (n * monomialCount k n / k + mixedMoment k n) / n ^ 2 * ∑ j, x j ^ 2 := by
    rw [sum_comm, sq (∑ j, x j), sum_mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp only [← sum_mul, sum_piAntidiag_mul_ite hk, add_mul, sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (mem_univ i), mul_sum]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      ring
    · ring
  rw [h5]
  simp only [← sum_mul, sum_piAntidiag_apply hk]
  rw [← mul_sum, ← sum_div, varA, mixedMoment]
  field_simp
  ring

/-- **The covariance.** The variance of `⟨(0, θ), Σ⟩` is `a Q(θ)` with
`Q(θ) = |θ|² - (∑ θ_j)²/k`. -/
theorem sum_variance (hd : ∀ i, 1 ≤ d i) (θ : Fin r → ℝ) :
    ∑ l ∈ expIndex r d, ∑ j, (l.2 j / d l.1 : ℝ) * (anchor θ j - expMean (d l.1) l.2 θ) ^ 2 =
      varASum (r + 1) d * quadQ θ := by
  rw [expIndex, sum_sigma, varASum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [expMean]
  rw [sum_variance_one (by omega) (hd i)]
  simp [quadQ, Fin.sum_univ_succ]

/-! ### Decay -/

theorem continuous_complexChar : Continuous (complexChar r d) := by
  unfold complexChar expMean
  have h := continuous_anchor (r := r)
  fun_prop

/-- For a probability vector `p` and `θ₀ = 0`,
`|∑ p_j e^{iθ_j}|² ≤ 1 - 2 p₀ ∑_{j>0} p_j (1 - cos θ_j)`. -/
theorem norm_sum_exp_le {p : Fin (r + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1)
    {θ : Fin r → ℝ} (hθ : ∀ j, |θ j| ≤ π) (c : ℝ) :
    ‖∑ j, (p j : ℂ) * Complex.exp (Complex.I * ((anchor θ j - c : ℝ) : ℂ))‖ ≤
      rexp (-(2 / π ^ 2 * ∑ j, p 0 * p j.succ * θ j ^ 2)) := by
  set S : ℂ := ∑ j : Fin r, (p j.succ : ℂ) * Complex.exp (θ j * Complex.I) with hS
  have h1 : ∑ j, (p j : ℂ) * Complex.exp (Complex.I * ((anchor θ j - c : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((-c : ℝ) : ℂ)) * (p 0 + S) := by
    rw [Fin.sum_univ_succ, mul_add, hS, mul_sum]
    congr 1
    · rw [anchor_zero, zero_sub, mul_comm]
    · refine sum_congr rfl fun j _ => ?_
      rw [anchor_succ, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
  rw [h1, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  have h2 : ∑ j : Fin r, p j.succ = 1 - p 0 := by
    rw [Fin.sum_univ_succ] at hp1
    linarith
  have h3 : ‖S‖ ≤ 1 - p 0 := by
    rw [← h2]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_eq_abs,
      abs_of_nonneg (hp _)]
  have h4 : S.re = (1 - p 0) - ∑ j : Fin r, p j.succ * (1 - cos (θ j)) := by
    rw [← h2, ← sum_sub_distrib, hS, Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    ring
  have h5 : ‖(p 0 : ℂ) + S‖ ^ 2 = p 0 ^ 2 + 2 * p 0 * S.re + ‖S‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h6 : ∑ j : Fin r, p 0 * p j.succ * (2 / π ^ 2 * θ j ^ 2) ≤
      p 0 * ∑ j : Fin r, p j.succ * (1 - cos (θ j)) := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hp _)) (hp 0)
    linarith [cos_le_one_sub_mul_cos_sq (hθ j)]
  have h7 : ‖S‖ ^ 2 ≤ (1 - p 0) ^ 2 := by gcongr
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  rw [← Real.exp_nat_mul]
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [h5, h4, mul_sum]
  simp only [mul_left_comm (2 / π ^ 2 : ℝ)]
  push_cast
  nlinarith

/-- **The decay (5.3).** `|ψ(θ)| ≤ exp(-κ_k a |θ|²)` on `[-π, π]^{k-1}`, with `κ_k = 2/(π² k)`. -/
theorem norm_complexChar_le (hd : ∀ i, 1 ≤ d i) {θ : Fin r → ℝ} (hθ : θ ∈ torusBox r) :
    ‖complexChar r d θ‖ ≤
      rexp (-(varASum (r + 1) d * (2 / (π ^ 2 * (r + 1)) * ∑ j, θ j ^ 2))) := by
  have hθ := mem_torusBox.1 hθ
  have h1 : ∑ l ∈ expIndex r d, 2 / π ^ 2 *
      ∑ j : Fin r, (l.2 0 / d l.1 : ℝ) * (l.2 j.succ / d l.1 : ℝ) * θ j ^ 2 =
        varASum (r + 1) d * (2 / (π ^ 2 * (r + 1)) * ∑ j, θ j ^ 2) := by
    rw [expIndex, sum_sigma, varASum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have hdi : (d i : ℝ) ≠ 0 := by exact_mod_cast (by have := hd i; omega : d i ≠ 0)
    rw [← mul_sum, sum_comm]
    have h2 (j : Fin r) : ∑ ℓ ∈ piAntidiag (univ : Finset (Fin (r + 1))) (d i),
        (ℓ 0 / d i : ℝ) * (ℓ j.succ / d i : ℝ) * θ j ^ 2 =
          mixedMoment (r + 1) (d i) / d i ^ 2 * θ j ^ 2 := by
      rw [← sum_mul, ← sum_piAntidiag_mul (by omega) (Fin.succ_ne_zero j).symm, sum_div]
      congr 1
      refine sum_congr rfl fun ℓ _ => ?_
      field_simp
    simp only [h2]
    rw [← mul_sum, varA, mixedMoment]
    have := pi_ne_zero
    push_cast
    have h3 : (r : ℝ) + 1 ≠ 0 := by positivity
    have h4 : (r : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
  rw [← h1, ← sum_neg_distrib, Real.exp_sum, complexChar, norm_prod]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l hl => ?_
  exact norm_sum_exp_le (p := fun j => (l.2 j / d l.1 : ℝ)) (fun j => by positivity)
    (sum_prob_eq_one (hd _) (mem_expIndex.1 hl)) hθ _

/-! ### Expansion near zero -/

theorem abs_anchor_le (θ : Fin r → ℝ) (j : Fin (r + 1)) : |anchor θ j| ≤ ‖θ‖ := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simpa using norm_le_pi_norm θ j

theorem quadQ_le (θ : Fin r → ℝ) : quadQ θ ≤ r * ‖θ‖ ^ 2 := by
  have h1 : ∑ j, θ j ^ 2 ≤ ∑ _j : Fin r, ‖θ‖ ^ 2 := by
    refine sum_le_sum fun j _ => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm θ j) 2
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  exact (sub_le_self _ (by positivity)).trans h1

/-- **The expansion near zero.** `ψ(θ) = exp(-½ a Q(θ) + O(a |θ|³))` for `|θ| ≤ ¼`, with the
maximum norm. -/
theorem complexChar_eq_exp (hd : ∀ i, 1 ≤ d i) {θ : Fin r → ℝ} (hθ : ‖θ‖ ≤ 1 / 4) :
    ∃ R : ℂ, ‖R‖ ≤ 2 * r * ‖θ‖ ^ 3 * varASum (r + 1) d ∧
      complexChar r d θ = Complex.exp (-(varASum (r + 1) d * quadQ θ : ℝ) / 2 + R) := by
  have hp (l : Σ _ : Fin m, Fin (r + 1) → ℕ) (j : Fin (r + 1)) : (0 : ℝ) ≤ l.2 j / d l.1 := by
    positivity
  have hp1 : ∀ l ∈ expIndex r d, ∑ j, (l.2 j / d l.1 : ℝ) = 1 := fun l hl =>
    sum_prob_eq_one (hd _) (mem_expIndex.1 hl)
  have hmean : ∀ l ∈ expIndex r d, |expMean (d l.1) l.2 θ| ≤ ‖θ‖ := by
    intro l hl
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |(l.2 j / d l.1 : ℝ) * anchor θ j| ≤ ∑ j, (l.2 j / d l.1 : ℝ) * ‖θ‖ := by
          refine sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hp l j)]
          exact mul_le_mul_of_nonneg_left (abs_anchor_le θ j) (hp l j)
      _ = ‖θ‖ := by rw [← sum_mul, hp1 l hl, one_mul]
  obtain ⟨R, hR, h⟩ := exists_prod_char_eq_exp (expIndex r d) (fun _ => 1)
    (p := fun l j => (l.2 j / d l.1 : ℝ)) (y := fun l j => anchor θ j - expMean (d l.1) l.2 θ)
    (η := 2 * ‖θ‖) (fun l _ j => hp l j) hp1 (by linarith)
    (fun l hl j => (abs_sub _ _).trans (by linarith [abs_anchor_le θ j, hmean l hl]))
    (fun l hl => by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      rw [hp1 l hl, one_mul]
      exact sub_self _)
  simp only [Nat.cast_one, one_mul, pow_one, sum_variance hd] at hR h
  refine ⟨R, hR.trans ?_, h⟩
  have ha : 0 ≤ varASum (r + 1) d := sum_nonneg fun i _ => varA_nonneg (hd i)
  calc 2 * ‖θ‖ * (varASum (r + 1) d * quadQ θ) ≤
        2 * ‖θ‖ * (varASum (r + 1) d * (r * ‖θ‖ ^ 2)) := by
        gcongr
        exact quadQ_le θ
    _ = _ := by ring

end SymRestr
