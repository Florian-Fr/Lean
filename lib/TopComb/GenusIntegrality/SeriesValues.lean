module

public import TopComb.CliffordClasses.LineClasses
public import TopComb.ChernCharacter.LogSeries

/-!
# The class of a Clifford bundle in the first degree

The multiplicative class for the power series `(eˣ - 1)/x` of a complex vector bundle whose power
sums `s_i` vanish for `0 < i < 2k` has the first part `λ_k s_{2k}`, for the coefficient `λ_k` of
`x^{2k}` in the logarithm of `sinh(x/2) / (x/2)`, and half of it is the first part of its square
root.

* `TopComb.expSeries_eq`: `(eˣ - 1)/x = e^{x/2} sinh(x/2) / (x/2)`;
* `TopComb.logCoeff_expSeries`: **the coefficient of the logarithm** in degree `2k`;
* `TopComb.coeff_of_mul_self`: the first part of a square root of a power series;
* `TopComb.ComplexProjectionBundle.HasRank.two_mul_coeff_eq`: **the first part of the square root**.
-/

@[expose] public section

noncomputable section

open PowerSeries CategoryTheory TauCeti
open TopComb.ChernCharacter

namespace TopComb

/-- `(eˣ - 1)/x = e^{x/2} sinh(x/2) / (x/2)`. -/
theorem expSeries_eq (K : Type) [Field K] [CharZero K] :
    expSeries K = rescale (algebraMap ℚ K 2⁻¹) (exp K) * sinhSeries K := by
  have h₁ : algebraMap ℚ K 2⁻¹ + algebraMap ℚ K 2⁻¹ = 1 := by
    rw [← map_add]
    norm_num
  refine mul_left_cancel₀ (X_ne_zero (R := K)) ?_
  rw [X_mul_expSeries, mul_left_comm, X_mul_sinhSeries, mul_sub, exp_mul_exp_eq_exp_add,
    exp_mul_exp_eq_exp_add, h₁, add_neg_cancel, rescale_one, RingHom.id_apply, rescale_zero]
  simp

/-- The logarithm of the exponential series. -/
theorem logOf_exp (K : Type) [Field K] [CharZero K] :
    logOf (exp K) = (PowerSeries.X : K⟦X⟧) := by
  have h := logOf_subst_exp (A := K) (g := (PowerSeries.X : K⟦X⟧)) constantCoeff_X
  rwa [← PowerSeries.map_algebraMap_eq_subst_X, Algebra.algebraMap_self, PowerSeries.map_id] at h

/-- **The coefficient of `x^{2k}`** in the logarithm of `(eˣ - 1)/x` is that in the logarithm of
`sinh(x/2) / (x/2)`. -/
theorem logCoeff_expSeries (K : Type) [Field K] [CharZero K] (k : ℕ) :
    CircleSigns.logCoeff (expSeries K) (2 * k) = logSinhCoeff K k := by
  have h₁ : constantCoeff (rescale (algebraMap ℚ K 2⁻¹) (exp K)) = 1 := by
    rw [CircleSigns.constCoeff_rescale, constantCoeff_exp]
  have h₂ : CircleSigns.normalized (expSeries K) = expSeries K := by
    rw [CircleSigns.normalized, constantCoeff_expSeries]
    simp
  rw [CircleSigns.logCoeff, h₂, expSeries_eq, logOf_mul h₁ (constantCoeff_sinhSeries K),
    CircleSigns.logOf_rescale _ constantCoeff_exp, logOf_exp, map_add, coeff_rescale, coeff_X,
    ite_eq_right (by omega), mul_zero, zero_add, logSinhCoeff]

/-- **The first part of a square root**: if `A² = B`, `A₀ = 1` and `B_i = 0` for `0 < i < n`, then
`2 A_n = B_n`. -/
theorem coeff_of_mul_self {R : Type*} [CommRing R] [Algebra ℝ R] {A B : R⟦X⟧}
    (hA : constantCoeff A = 1) (h : A * A = B) {n : ℕ} (hn : 0 < n)
    (hB : ∀ i, 0 < i → i < n → coeff i B = 0) : (2 : ℝ) • coeff n A = coeff n B := by
  have key (j : ℕ) (hj : 0 < j) (h₀ : ∀ i, 0 < i → i < j → coeff i A = 0) :
      (2 : ℝ) • coeff j A = coeff j B := by
    rw [← h, coeff_mul, Finset.sum_eq_add (0, j) (j, 0) (fun h ↦ hj.ne (congrArg Prod.fst h)),
      coeff_zero_eq_constantCoeff_apply, hA, one_mul, mul_one, two_smul]
    · rintro ⟨a, b⟩ hab ⟨h₁, h₂⟩
      have hab' : a + b = j := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact (h₁ (Prod.ext rfl ((zero_add b).symm.trans hab'))).elim
      · rcases Nat.eq_zero_or_pos b with rfl | hb
        · exact (h₂ (Prod.ext hab' rfl)).elim
        · rw [h₀ a ha (by omega), zero_mul]
    · exact fun h ↦ (h (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add j))).elim
    · exact fun h ↦ (h (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero j))).elim
  refine key n hn fun i ↦ ?_
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi hin
    have h₁ := key i hi fun j hj hji ↦ ih j hji hj (hji.trans hin)
    rw [hB i hi hin] at h₁
    have h₂ := congrArg ((2 : ℝ)⁻¹ • ·) h₁
    simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero (α := ℝ)), one_smul, smul_zero] using h₂

/-- **The first part of the square root** of the multiplicative class for `(eˣ - 1)/x`: if the power
sums `s_i(E)` vanish for `0 < i < 2k`, then `2 A_{2k} = λ_k s_{2k}(E)`. -/
theorem ComplexProjectionBundle.HasRank.two_mul_coeff_eq {X V : Type} [TopologicalSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {E : ComplexProjectionBundle X V} {r : ℕ} (hr : E.HasRank r) {k : ℕ} (hk : k ≠ 0)
    (h : ∀ i, 0 < i → i < 2 * k → hr.evenPowerSum ℝ i = 0)
    {A : (EvenCohomology ℝ (TopCat.of X))⟦X⟧} (hA : constantCoeff A = 1)
    (hA' : A * A = hr.classSeries ℝ (expSeries ℝ)) :
    (2 : ℝ) • coeff (2 * k) A = logSinhCoeff ℝ k • hr.evenPowerSum ℝ (2 * k) := by
  have hf : IsUnit (constantCoeff (expSeries ℝ)) := by
    rw [constantCoeff_expSeries]
    exact isUnit_one
  have h₁ {j : ℕ} (hj : j ≤ 2 * k) := hr.coeff_classSeries_of_powerSum_eq_zero ℝ hf
    (show 0 < 2 * k by omega) h hj
  rw [coeff_of_mul_self hA hA' (show 0 < 2 * k by omega) fun i hi hik ↦ by
    rw [h₁ hik.le, ite_eq_right hi.ne', ite_eq_right hik.ne, smul_zero], h₁ le_rfl,
    ite_eq_right (by omega), ite_eq_left rfl, constantCoeff_expSeries, one_pow, one_smul,
    logCoeff_expSeries ℝ k]

end TopComb
