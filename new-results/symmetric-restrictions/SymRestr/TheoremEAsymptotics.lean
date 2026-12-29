module

public import SymRestr.TheoremECharacteristic

/-!
# The asymptotics of Theorem E

Let `k ≥ 1`, `a_d = (d-1) M_d / (d (k+1))` with `M_d = C(d+k-1, k-1)`, and `a = ∑ a_{dᵢ}`. For the
coefficient `N_ℂ(d; k)`, `SymRestr.complexCountCoeff k d`,

`N_ℂ(d; k) ~ √k ∏_{j=1}^{k-1} j! / (2π)^{(k-1)/2} · a^{-(k²-1)/2} ∏ dᵢ^{M_{dᵢ}}`

as `a → ∞`, uniformly in the number of the forms and in their degrees `dᵢ ≥ 1`, for the tuples such
that `k` divides `∑ M_{dᵢ}`.

* `SymRestr.theorem_E_tendsto`: the limit along the filter `a → ∞` on these tuples;
* `SymRestr.theorem_E_asymptotic`: the same with `ε` and `A`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter Topology Real

namespace SymRestr

/-! ### The weight `|Δ(1, e^{iθ})|²` near zero -/

theorem norm_exp_sub_exp_eq (a b : ℝ) :
    ‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)‖ =
      ‖Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1‖ := by
  have h : Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b) =
      Complex.exp (Complex.I * b) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

/-- `|e^{ia/s} - e^{ib/s}| s ≤ |a - b|`. -/
theorem mul_norm_exp_sub_le {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    s * ‖Complex.exp (Complex.I * ((s⁻¹ * a : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((s⁻¹ * b : ℝ) : ℂ))‖ ≤ |a - b| := by
  rw [norm_exp_sub_exp_eq, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left norm_exp_I_mul_ofReal_sub_one_le hs.le).trans (le_of_eq ?_)
  rw [norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hs), mul_inv_cancel_left₀ hs.ne']

/-- `s |e^{ia/s} - e^{ib/s}| → |a - b|` as `s → ∞`. -/
theorem tendsto_mul_norm_exp_sub (a b : ℝ) :
    Tendsto (fun s : ℝ => s * ‖Complex.exp (Complex.I * ((s⁻¹ * a : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((s⁻¹ * b : ℝ) : ℂ))‖) atTop (𝓝 |a - b|) := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((t * (a - b) : ℝ) : ℂ)))
      (Complex.I * ((a - b : ℝ) : ℂ)) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => t * (a - b)) (a - b) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (a - b)
    refine (h2.ofReal_comp.const_mul Complex.I).cexp.congr_deriv ?_
    simp
  have h3 := (hasDerivAt_iff_tendsto_slope_zero.1 h1).norm
  have h4 : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  have h5 := h3.comp h4
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_eq_abs] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  simp only [Function.comp_apply, zero_add, zero_mul, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, inv_inv]
  rw [norm_smul, norm_eq_abs, abs_of_pos hs, norm_exp_sub_exp_eq, mul_sub]

variable {r : ℕ}

/-- The number of the pairs `i < j` in `{0, …, r}`. -/
def pairCount (r : ℕ) : ℕ := ∑ i : Fin (r + 1), #(Ioi i)

theorem two_mul_pairCount (r : ℕ) : 2 * pairCount r = (r + 1) * r := by
  have h := prod_erase_eq_prod_Ioi (R := Multiplicative ℕ) (k := r + 1)
    fun _ _ => Multiplicative.ofAdd 1
  have h1 := congrArg Multiplicative.toAdd h
  simp only [toAdd_prod, toAdd_mul, toAdd_ofAdd, sum_const, smul_eq_mul, card_univ,
    Fintype.card_fin, card_erase_of_mem (mem_univ _), Nat.add_sub_cancel, mul_one, ← sum_mul] at h1
  rw [pairCount]
  linarith

theorem pow_mul_norm_vandProd (s : ℝ) (z : Fin (r + 1) → ℂ) :
    s ^ pairCount r * ‖vandProd z‖ = ∏ i, ∏ j ∈ Ioi i, (s * ‖z j - z i‖) := by
  simp only [vandProd, norm_prod, prod_mul_distrib, prod_const]
  rw [pairCount, prod_pow_eq_pow_sum]

theorem torusPoint_anchor_smul (s : ℝ) (w : Fin r → ℝ) (j : Fin (r + 1)) :
    torusPoint (anchor (s⁻¹ • w)) j = Complex.exp (Complex.I * ((s⁻¹ * anchor w j : ℝ) : ℂ)) := by
  have h : anchor (s⁻¹ • w) j = s⁻¹ * anchor w j := by
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  rw [torusPoint, h]

theorem abs_vandProd (v : Fin (r + 1) → ℝ) : |vandProd v| = ∏ i, ∏ j ∈ Ioi i, |v j - v i| := by
  simp only [vandProd, abs_prod]

theorem weight_eq (s : ℝ) (w : Fin r → ℝ) :
    (s : ℂ) ^ ((r + 1) * r) * ((‖vandProd (torusPoint (anchor (s⁻¹ • w)))‖ ^ 2 : ℝ) : ℂ) =
      (((∏ i, ∏ j ∈ Ioi i, (s * ‖torusPoint (anchor (s⁻¹ • w)) j -
        torusPoint (anchor (s⁻¹ • w)) i‖)) ^ 2 : ℝ) : ℂ) := by
  rw [← pow_mul_norm_vandProd, mul_pow, ← pow_mul, mul_comm (pairCount r), two_mul_pairCount]
  push_cast
  rfl

theorem norm_weight_le {s : ℝ} (hs : 0 < s) (w : Fin r → ℝ) :
    ‖(s : ℂ) ^ ((r + 1) * r) * ((‖vandProd (torusPoint (anchor (s⁻¹ • w)))‖ ^ 2 : ℝ) : ℂ)‖ ≤
      vandProd (anchor w) ^ 2 := by
  rw [weight_eq, Complex.norm_real, norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (vandProd _),
    abs_vandProd]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
    prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
  rw [torusPoint_anchor_smul, torusPoint_anchor_smul]
  exact mul_norm_exp_sub_le hs _ _

theorem tendsto_weight (w : Fin r → ℝ) :
    Tendsto (fun s : ℝ => (s : ℂ) ^ ((r + 1) * r) *
      ((‖vandProd (torusPoint (anchor (s⁻¹ • w)))‖ ^ 2 : ℝ) : ℂ)) atTop
        (𝓝 ((vandProd (anchor w) ^ 2 : ℝ) : ℂ)) := by
  simp only [weight_eq, torusPoint_anchor_smul]
  refine (Complex.continuous_ofReal.tendsto _).comp ?_
  rw [← sq_abs, abs_vandProd]
  exact (tendsto_finsetProd _ fun i _ => tendsto_finsetProd _ fun j _ =>
    tendsto_mul_norm_exp_sub _ _).pow 2

theorem continuous_weight :
    Continuous fun θ : Fin r → ℝ => ((‖vandProd (torusPoint (anchor θ))‖ ^ 2 : ℝ) : ℂ) := by
  have h := continuous_anchor (r := r)
  unfold vandProd torusPoint
  fun_prop

/-! ### Integrability -/

/-- A polynomial in several variables times `e^{-c|w|²}` is integrable. -/
theorem integrable_mvPolynomial_mul_exp (p : MvPolynomial (Fin r) ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable fun w : Fin r → ℝ => MvPolynomial.eval w p * rexp (-(c * ∑ j, w j ^ 2)) := by
  have h1 (w : Fin r → ℝ) : MvPolynomial.eval w p * rexp (-(c * ∑ j, w j ^ 2)) =
      ∑ e ∈ p.support, p.coeff e * ∏ j, (w j ^ e j * rexp (-(c * w j ^ 2))) := by
    rw [MvPolynomial.eval_eq', sum_mul]
    refine sum_congr rfl fun e _ => ?_
    rw [prod_mul_distrib, ← exp_sum, sum_neg_distrib, ← mul_sum, mul_assoc]
  simp only [h1]
  refine integrable_finsetSum _ fun e _ => Integrable.const_mul ?_ _
  refine Integrable.fintype_prod (f := fun j (x : ℝ) => x ^ e j * rexp (-(c * x ^ 2))) fun j => ?_
  simpa using integrable_eval_mul_exp (Polynomial.X ^ e j) hc

theorem integrable_vandProd_anchor {c : ℝ} (hc : 0 < c) :
    Integrable fun w : Fin r → ℝ => vandProd (anchor w) ^ 2 * rexp (-(c * ∑ j, w j ^ 2)) := by
  let p : MvPolynomial (Fin r) ℝ :=
    vandProd (Fin.cons 0 MvPolynomial.X : Fin (r + 1) → MvPolynomial (Fin r) ℝ) ^ 2
  have hp (w : Fin r → ℝ) : MvPolynomial.eval w p = vandProd (anchor w) ^ 2 := by
    have h (j : Fin (r + 1)) : MvPolynomial.eval w
        ((Fin.cons 0 MvPolynomial.X : Fin (r + 1) → MvPolynomial (Fin r) ℝ) j) = anchor w j := by
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    simp only [p, vandProd, map_pow, map_prod, map_sub, h]
  simpa only [hp] using integrable_mvPolynomial_mul_exp p hc

/-! ### Theorem E -/

/-- The right side `√k ∏_{j=1}^{k-1} j! / (2π)^{(k-1)/2} · a^{-(k²-1)/2} ∏ dᵢ^{M_{dᵢ}}` of the
asymptotics in Theorem E. -/
def complexCountMain (k : ℕ) {m : ℕ} (d : Fin m → ℕ) : ℝ :=
  √k * (∏ j ∈ Icc 1 (k - 1), (j.factorial : ℝ)) / (2 * π) ^ (((k : ℝ) - 1) / 2) *
    varASum k d ^ (-(((k : ℝ) ^ 2 - 1) / 2)) * ∏ i, (d i : ℝ) ^ monomialCount k (d i)

/-- The filter `a → ∞` on the tuples of degrees `dᵢ ≥ 1` of all lengths such that `k` divides
`∑ M_{dᵢ}`. -/
def varAToInfty (k : ℕ) : Filter (Σ m : ℕ, Fin m → ℕ) :=
  comap (fun x => varASum k x.2) atTop ⊓
    𝓟 {x | (∀ i, 1 ≤ x.2 i) ∧ k ∣ ∑ i, monomialCount k (x.2 i)}

theorem prod_factorial_eq (r : ℕ) : ∏ j ∈ range (r + 1), ((j + 1).factorial : ℝ) =
    (r + 1).factorial * ∏ j ∈ Icc 1 r, (j.factorial : ℝ) := by
  rw [prod_range_succ, mul_comm, ← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
  simp [add_comm]

/-- The local limit: `a^{(k²-1)/2}` times the integral in (5.2) tends to `I_k`. -/
theorem tendsto_integral_complexChar (r : ℕ) :
    Tendsto (fun x : Σ m : ℕ, Fin m → ℕ =>
      ((√(varASum (r + 1) x.2) ^ (r + (r + 1) * r) : ℝ) : ℂ) *
        ∫ θ in torusBox r, complexChar r x.2 θ *
          ((‖vandProd (torusPoint (anchor θ))‖ ^ 2 : ℝ) : ℂ)) (varAToInfty (r + 1))
      (𝓝 ((√(r + 1) * √(2 * π) ^ r * ((r + 1).factorial * ∏ j ∈ Icc 1 r, (j.factorial : ℝ)) : ℝ) :
        ℂ)) := by
  have hA : Tendsto (fun x : Σ m : ℕ, Fin m → ℕ => varASum (r + 1) x.2) (varAToInfty (r + 1))
      atTop := tendsto_comap.mono_left inf_le_left
  have hd : ∀ᶠ x in varAToInfty (r + 1), ∀ i, 1 ≤ x.2 i :=
    (eventually_principal.2 fun _ h => h.1 : ∀ᶠ x in 𝓟 {x : Σ m : ℕ, Fin m → ℕ |
      (∀ i, 1 ≤ x.2 i) ∧ r + 1 ∣ ∑ i, monomialCount (r + 1) (x.2 i)}, ∀ i, 1 ≤ x.2 i).filter_mono
        inf_le_right
  have hcg : (varAToInfty (r + 1)).IsCountablyGenerated := by
    unfold varAToInfty
    infer_instance
  have hκ : (0 : ℝ) < 2 / (π ^ 2 * (r + 1)) := by positivity
  have hB : torusBox r ∈ 𝓝 (0 : Fin r → ℝ) :=
    set_pi_mem_nhds Set.finite_univ fun j _ => Icc_mem_nhds (by simp [pi_pos]) (by simp [pi_pos])
  have hlim := tendsto_integral_local_limit (μ := (volume : Measure (Fin r → ℝ))) hA
    (isCompact_torusBox r).measurableSet hB (ψ := fun x => complexChar r x.2)
    (.of_forall fun x => continuous_complexChar) (Q := quadQ)
    (q := fun θ => 2 / (π ^ 2 * (r + 1)) * ∑ j, θ j ^ 2)
    (fun s θ => by
      simp only [quadQ, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
      ring)
    (fun s θ => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
      ring)
    (hd.mono fun x hx θ hθ => norm_complexChar_le hx hθ) (r := 1 / 4) (K := 2 * r) (by norm_num)
    (hd.mono fun x hx θ hθ => complexChar_eq_exp hx hθ)
    (W := fun θ => ((‖vandProd (torusPoint (anchor θ))‖ ^ 2 : ℝ) : ℂ))
    (P := fun w => ((vandProd (anchor w) ^ 2 : ℝ) : ℂ)) continuous_weight
    (P' := fun w => vandProd (anchor w) ^ 2) (N := (r + 1) * r) tendsto_weight
    (fun s hs w => norm_weight_le hs w) (integrable_vandProd_anchor hκ)
  have hint : ∫ w : Fin r → ℝ, Complex.exp (-(quadQ w : ℂ) / 2) *
      ((vandProd (anchor w) ^ 2 : ℝ) : ℂ) =
      ((√(r + 1) * √(2 * π) ^ r * ((r + 1).factorial * ∏ j ∈ Icc 1 r, (j.factorial : ℝ)) : ℝ) :
        ℂ) := by
    rw [← prod_factorial_eq, ← integral_vandProd_cons_sq, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun w => ?_)
    dsimp only
    rw [mul_comm, Complex.ofReal_mul, anchor, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  rw [hint, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hlim
  exact hlim

/-- **Theorem E.** For `k ≥ 1`, the quotient of `N_ℂ(d; k)` and
`√k ∏_{j=1}^{k-1} j! / (2π)^{(k-1)/2} · a^{-(k²-1)/2} ∏ dᵢ^{M_{dᵢ}}` tends to `1` as `a → ∞`, where
`d` runs through the tuples of degrees `dᵢ ≥ 1` of all lengths such that `k ∣ ∑ M_{dᵢ}`. -/
theorem theorem_E_tendsto {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun x : Σ m : ℕ, Fin m → ℕ => (complexCountCoeff k x.2 : ℝ) / complexCountMain k x.2)
      (varAToInfty k) (𝓝 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hA : Tendsto (fun x : Σ m : ℕ, Fin m → ℕ => varASum (r + 1) x.2) (varAToInfty (r + 1))
      atTop := tendsto_comap.mono_left inf_le_left
  have hd : ∀ᶠ x in varAToInfty (r + 1), (∀ i, 1 ≤ x.2 i) ∧
      r + 1 ∣ ∑ i, monomialCount (r + 1) (x.2 i) :=
    (eventually_principal.2 fun _ h => h : ∀ᶠ x in 𝓟 {x : Σ m : ℕ, Fin m → ℕ |
      (∀ i, 1 ≤ x.2 i) ∧ r + 1 ∣ ∑ i, monomialCount (r + 1) (x.2 i)}, (∀ i, 1 ≤ x.2 i) ∧
        r + 1 ∣ ∑ i, monomialCount (r + 1) (x.2 i)).filter_mono inf_le_right
  set C : ℝ := √(r + 1) * √(2 * π) ^ r * ((r + 1).factorial * ∏ j ∈ Icc 1 r, (j.factorial : ℝ))
    with hC
  have hC0 : 0 < C := by positivity
  have h1 := (tendsto_integral_complexChar r).const_mul ((C⁻¹ : ℝ) : ℂ)
  rw [← hC, ← Complex.ofReal_mul, inv_mul_cancel₀ hC0.ne', Complex.ofReal_one] at h1
  have h2 := (Complex.continuous_re.tendsto _).comp h1
  rw [Complex.one_re] at h2
  refine h2.congr' ?_
  filter_upwards [hd, hA.eventually_gt_atTop 0] with x hx ha
  set a := varASum (r + 1) x.2
  set D : ℝ := ∏ i, (x.2 i : ℝ) ^ monomialCount (r + 1) (x.2 i) with hD
  have hD0 : 0 < D := prod_pos fun i _ => pow_pos (by exact_mod_cast hx.1 i) _
  set J := ∫ θ in torusBox r, complexChar r x.2 θ *
    ((‖vandProd (torusPoint (anchor θ))‖ ^ 2 : ℝ) : ℂ)
  -- the right side of the theorem
  have h3 : complexCountMain (r + 1) x.2 =
      D * C / ((r + 1).factorial * (2 * π) ^ r) * (√a ^ (r + (r + 1) * r))⁻¹ := by
    have h4 : a ^ (-((((r + 1 : ℕ) : ℝ) ^ 2 - 1) / 2)) = (√a ^ (r + (r + 1) * r))⁻¹ := by
      rw [rpow_neg ha.le, sqrt_eq_rpow, ← rpow_natCast (a ^ (1 / 2 : ℝ)), ← rpow_mul ha.le]
      congr 2
      push_cast
      ring
    have h5 : (2 * π) ^ ((((r + 1 : ℕ) : ℝ) - 1) / 2) = √(2 * π) ^ r := by
      rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    have h6 : (2 * π) ^ r = √(2 * π) ^ r * √(2 * π) ^ r := by
      rw [← mul_pow, mul_self_sqrt (by positivity)]
    rw [complexCountMain, h4, h5, hC, h6, Nat.add_sub_cancel]
    have h7 : √(2 * π) ^ r ≠ 0 := by positivity
    rw [← hD]
    push_cast
    field_simp
  have h4 : ((complexCountCoeff (r + 1) x.2 : ℝ) : ℂ) =
      ((D / ((r + 1).factorial * (2 * π) ^ r) : ℝ) : ℂ) * J := by
    rw [Complex.ofReal_ratCast, complexCountCoeff_eq_integral hx.1 hx.2]
    congr 1
    push_cast [hD]
    rfl
  have h5 : (complexCountCoeff (r + 1) x.2 : ℝ) =
      D / ((r + 1).factorial * (2 * π) ^ r) * J.re := by
    have := congrArg Complex.re h4
    rwa [Complex.re_ofReal_mul, Complex.ofReal_re] at this
  rw [Function.comp_apply, Complex.re_ofReal_mul, Complex.re_ofReal_mul, h5, h3]
  have h6 : √a ^ (r + (r + 1) * r) ≠ 0 := pow_ne_zero _ (sqrt_pos.2 ha).ne'
  field_simp
  exact mul_comm _ _

/-- **Theorem E, uniform form.** Let `k ≥ 1`. For every `ε > 0` there is `A` such that for all `m`
and all `d₁, …, dₘ ≥ 1` with `k ∣ ∑ M_{dᵢ}` and `a = ∑ a_{dᵢ} ≥ A` the quotient of `N_ℂ(d; k)` and
`√k ∏_{j=1}^{k-1} j! / (2π)^{(k-1)/2} · a^{-(k²-1)/2} ∏ dᵢ^{M_{dᵢ}}` differs from `1` by at most
`ε`. -/
theorem theorem_E_asymptotic {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ,
    ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 1 ≤ d i) → k ∣ ∑ i, monomialCount k (d i) →
      A ≤ ∑ i, varA k (d i) →
        |(complexCountCoeff k d : ℝ) /
          (√k * (∏ j ∈ Icc 1 (k - 1), (j.factorial : ℝ)) / (2 * π) ^ (((k : ℝ) - 1) / 2) *
            (∑ i, varA k (d i)) ^ (-(((k : ℝ) ^ 2 - 1) / 2)) *
              ∏ i, (d i : ℝ) ^ monomialCount k (d i)) - 1| ≤ ε := by
  have h := (theorem_E_tendsto hk).eventually (Metric.closedBall_mem_nhds 1 hε)
  rw [varAToInfty, eventually_inf_principal, eventually_comap] at h
  obtain ⟨A, hA⟩ := eventually_atTop.1 h
  refine ⟨A, fun m d hd hM ha => ?_⟩
  have h2 := hA _ ha ⟨m, d⟩ rfl ⟨hd, hM⟩
  rwa [Real.dist_eq] at h2

end SymRestr
