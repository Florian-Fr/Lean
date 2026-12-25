module

public import TauCeti.NumberTheory.BernoulliPolynomials
public import TopComb.StageTangent.HalfClasses
public import Mathlib.NumberTheory.ZetaValues

/-!
# The logarithm of the series of the `Â`-class

Let `f_1(x) = (x/2) / sinh(x/2)`. The coefficient of `xʲ` in `log f_1(x)` is `-B_j / (j · j!)` for
`j ≥ 2`, with the Bernoulli numbers `B_j`. The numbers `B_{2k}` with `k ≥ 1` are not zero, since
they are multiples of the values `ζ(2k) > 0`. So the class of a polynomial `P` whose power sums
`s_k` vanish for `0 < k < 2m` has the form `1 + c s_{2m}(P) x^{2m} + …` with a number `c ≠ 0`.

* `TopComb.StageTangent.bernoulli_two_mul_ne_zero`: `B_{2k} ≠ 0` for `k ≥ 1`;
* `TopComb.StageTangent.coeff_logOf_aHatSeries`: the coefficients of `log f_1`;
* `TopComb.StageTangent.coeff_halfClass_localSeries_one`: the coefficients of `f_1(P)^{1/2}`.
-/

@[expose] public section

noncomputable section

open PowerSeries TauCeti

open scoped Nat

namespace TopComb.StageTangent

open CircleSigns

theorem bernoulli_two_mul_ne_zero {k : ℕ} (hk : k ≠ 0) : bernoulli (2 * k) ≠ 0 := by
  intro h
  have h₁ := hasSum_zeta_nat hk
  rw [h, Rat.cast_zero, mul_zero, zero_div] at h₁
  have h₂ : (0 : ℝ) < ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k) :=
    h₁.summable.tsum_pos (fun n ↦ by positivity) 1 (by norm_num)
  rw [h₁.tsum_eq] at h₂
  exact lt_irrefl _ h₂

/-- **The coefficients of the logarithm** of `f_1(x) = (x/2) / sinh(x/2)`. -/
theorem coeff_logOf_aHatSeries {j : ℕ} (hj : 2 ≤ j) :
    coeff j (logOf (aHatSeries ℚ)) = -(bernoulli j / (j * j !)) := by
  let A := aHatSeries ℚ
  let B := bernoulliPowerSeries ℚ
  let h := rescale (2⁻¹ : ℚ) (exp ℚ)
  let k := rescale (-2⁻¹ : ℚ) (exp ℚ)
  have hd (c : ℚ) : d⁄dX (rescale c (exp ℚ)) = C c * rescale c (exp ℚ) := by
    ext n
    rw [coeff_derivative, coeff_C_mul, coeff_rescale, coeff_rescale, coeff_exp, coeff_exp,
      Nat.factorial_succ, pow_succ]
    simp only [eq_ratCast, Rat.cast_id, Nat.cast_mul, Nat.cast_succ]
    field_simp
  have hA : A * (h - k) = X := aHatSeries_mul_sub ℚ
  have hBA : B * h = A := bernoulliPowerSeries_mul_rescale_exp_eq_aHatSeries ℚ
  have hhk : h * k = 1 := by
    have := exp_mul_exp_eq_exp_add (A := ℚ) (2⁻¹ : ℚ) (-2⁻¹)
    rw [add_neg_cancel, rescale_zero] at this
    exact this.trans (by simp)
  have hC : (2 : ℚ⟦X⟧) * C (2⁻¹ : ℚ) = 1 := by
    rw [← map_ofNat (C (R := ℚ)) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have h₁ : d⁄dX A * (h - k) + A * (C (2⁻¹ : ℚ) * (h + k)) = 1 := by
    have h' := congrArg (d⁄dX) hA
    rw [Derivation.leibniz, map_sub, hd, hd, map_neg, derivative_X, smul_eq_mul, smul_eq_mul] at h'
    linear_combination h'
  have h₂ : A * (C (2⁻¹ : ℚ) * (h + k)) = B + C (2⁻¹ : ℚ) * X := by
    linear_combination C (2⁻¹ : ℚ) * hA - 2 * C (2⁻¹ : ℚ) * k * hBA +
      2 * C (2⁻¹ : ℚ) * B * hhk + B * hC
  let t : ℕ → ℚ := fun n ↦ coeff n (1 - B - C (2⁻¹ : ℚ) * X)
  have ht : X * (mk fun n ↦ t (n + 1)) = 1 - B - C (2⁻¹ : ℚ) * X := by
    ext n
    cases n with
    | zero =>
      rw [coeff_zero_X_mul]
      simp [B, bernoulliPowerSeries]
    | succ n => rw [coeff_succ_X_mul, coeff_mk]
  have h₃ : (mk fun n ↦ t (n + 1)) * A = d⁄dX A := by
    refine mul_left_cancel₀ (X_ne_zero (R := ℚ)) ?_
    linear_combination A * ht + A * h₂ - A * h₁ + d⁄dX A * hA
  have h₄ := (logOf_eq_mk_iff (constantCoeff_aHatSeries ℚ) t).2 h₃
  rw [h₄, coeff_mk]
  have h₅ : t j = -(bernoulli j / j !) := by
    have hj₀ : j ≠ 0 := by omega
    have hj₁ : j ≠ 1 := by omega
    simp [t, B, bernoulliPowerSeries, coeff_one, coeff_X, hj₀, hj₁]
  rw [h₅, smul_eq_mul]
  field_simp

/-- The exponential of a power series of order at least `n` is `1 + g` in the degrees up to `n`. -/
theorem coeff_subst_exp_of_order {A : Type*} [CommRing A] [Algebra ℚ A] {g : A⟦X⟧} {n : ℕ}
    (hn : 0 < n) (hg : ∀ j < n, coeff j g = 0) {j : ℕ} (hj : j ≤ n) :
    coeff j ((exp A).subst g) = coeff j (1 + g) := by
  obtain ⟨q, rfl⟩ := X_pow_dvd_iff.2 hg
  have h₀ : HasSubst (X ^ n * q) :=
    .of_constantCoeff_zero' (by rw [map_mul, map_pow, constantCoeff_X, zero_pow hn.ne', zero_mul])
  obtain ⟨p, hp⟩ : (X : A⟦X⟧) ^ 2 ∣ exp A - 1 - X := by
    refine X_pow_dvd_iff.2 fun m hm ↦ ?_
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simp
    · simp [coeff_one]
  have h₁ : exp A = 1 + X + X ^ 2 * p := by linear_combination hp
  rw [h₁, subst_add h₀, subst_add h₀, subst_mul h₀, subst_pow h₀, subst_X h₀,
    ← coe_substAlgHom h₀, map_one, map_add _ (1 + _), add_eq_left]
  have h₂ : X ^ (2 * n) ∣ (X ^ n * q) ^ 2 * substAlgHom h₀ p := ⟨q ^ 2 * substAlgHom h₀ p, by ring⟩
  exact X_pow_dvd_iff.1 h₂ j (by omega)

variable {k : Type} [Field k] [CharZero k] {A : Type} [CommRing A] [Algebra k A]

/-- **The first coefficient of the square root of the `Â`-class.** Let the power sums `s_j` of the
monic polynomial `P` vanish for `0 < j < n`, where `n ≥ 2`. Then
`f_1(P)^{1/2} = 1 - (B_n / (2 n n!)) s_n xⁿ + …`. -/
theorem coeff_halfClass_localSeries_one {P : Polynomial A} {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ j, 0 < j → j < n → powerSum P j = 0) {j : ℕ} (hj : j ≤ n) :
    coeff j (halfClass (localSeries (1 : kˣ)) P) =
      if j = 0 then 1 else if j = n then
        (-(bernoulli n / (2 * n * n !) : ℚ) : k) • powerSum P n else 0 := by
  let _ := ratAlgebra k A
  let _ := ratAlgebra k k
  have hs : localSeries (1 : kˣ) = aHatSeries k := by
    rw [localSeries, ite_eq_left rfl]
    congr 1
    exact Subsingleton.elim _ _
  have h₀ : constantCoeff (aHatSeries k) = 1 := constantCoeff_aHatSeries k
  have h₀' : constantCoeff (aHatSeries k) ≠ 0 := by rw [h₀]; exact one_ne_zero
  have h₁ : constantCoeff (sqrtSeries (aHatSeries k)) = 1 := constantCoeff_sqrtSeries h₀'
  have hN : normalized (aHatSeries k) = aHatSeries k := by
    rw [normalized, h₀, Ring.inverse_one, map_one, one_mul]
  have hl (i : ℕ) : logCoeff (PowerSeries.map (algebraMap k A) (sqrtSeries (aHatSeries k))) i =
      algebraMap k A (2⁻¹ * coeff i (logOf (aHatSeries k))) := by
    rw [← map_logCoeff _ (by rw [h₁]; exact isUnit_one), logCoeff, normalized, h₁,
      Ring.inverse_one, map_one, one_mul, sqrtSeries, logOf_subst_exp (constantCoeff_half_log h₀'),
      hN, coeff_C_mul]
  have hz : logOf (aHatSeries k) = PowerSeries.map (algebraMap ℚ k) (logOf (aHatSeries ℚ)) := by
    rw [map_logOf _ (constantCoeff_aHatSeries ℚ), map_aHatSeries]
  let g : A⟦X⟧ := .mk fun i ↦
    logCoeff (PowerSeries.map (algebraMap k A) (sqrtSeries (aHatSeries k))) i * powerSum P i
  have hg : ∀ i < n, coeff i g = 0 := fun i hi ↦ by
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · rw [coeff_mk, hl, coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf h₀, mul_zero,
        map_zero, zero_mul]
    · rw [coeff_mk, h i hi₀ hi, mul_zero]
  have hc : halfClass (localSeries (1 : kˣ)) P = (exp A).subst g := by
    rw [hs, halfClass, h₀, map_one, one_pow, map_one, one_mul, fieldClass, classSeries,
      constCoeff_map, h₁, map_one, one_pow, map_one, one_mul]
  rw [hc, coeff_subst_exp_of_order (by omega) hg hj, map_add, coeff_one]
  by_cases hj₀ : j = 0
  · rw [ite_eq_left hj₀, ite_eq_left hj₀, hg j (by omega), add_zero]
  rw [ite_eq_right hj₀, ite_eq_right hj₀, zero_add]
  by_cases hjn : j = n
  · rw [ite_eq_left hjn, hjn, coeff_mk, hl, hz, coeff_map, coeff_logOf_aHatSeries hn,
      Algebra.smul_def]
    congr 2
    rw [eq_ratCast]
    push_cast
    field_simp
  · rw [ite_eq_right hjn, hg j (by omega)]

/-- The coefficient `-B_{2m} / (4m (2m)!)` is not zero for `m ≥ 1`. -/
theorem bernoulli_coefficient_ne_zero {m : ℕ} (hm : m ≠ 0) :
    (-(bernoulli (2 * m) / (2 * (2 * m : ℕ) * (2 * m)!) : ℚ) : k) ≠ 0 := by
  refine neg_ne_zero.2 (Rat.cast_ne_zero.2 (div_ne_zero (bernoulli_two_mul_ne_zero hm) ?_))
  positivity

end TopComb.StageTangent
