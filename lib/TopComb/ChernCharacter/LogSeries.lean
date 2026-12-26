module

public import TopComb.ChernClasses.MultiplicativeClasses
public import TopComb.StageTangent.LogCoefficients
public import TopComb.IndexClasses.SeriesCoefficients

/-!
# The logarithms of `x / tanh x` and of `sinh(x/2) / (x/2)`

Let `λ_k` be the coefficient of `x^{2k}` in the logarithm of the power series `sinh(x/2) / (x/2)`.
Since `x / tanh x = S(4x) / S(2x)²` with `S(x) = sinh(x/2) / (x/2)`, the coefficient of `x^{2k}` in
the logarithm of `x / tanh x` is `2^{2k+1} (2^{2k-1} - 1) λ_k`.

* `sinhSeries R`: the series `sinh(x/2) / (x/2)`, with `aHatSeries_mul_sinhSeries`;
* `logSinhCoeff R k`: **the number `λ_k`**, with `logSinhCoeff_eq_bernoulli`:
  `λ_k = B_{2k} / (2k (2k)!)`;
* `coeff_logOf_hirzebruchLSeries`: **the logarithm of `x / tanh x`**;
* `coeff_eq_hirzebruchLSeries`: a power series that satisfies the differential equation of
  `x / tanh x` up to degree `M` has the coefficients of `x / tanh x` up to degree `M`;
* `ComplexProjectionBundle.HasRank.coeff_classSeries_of_powerSum_eq_zero`: **the first class**: if
  the power sums `s_i(E)` are zero for `0 < i < n`, then the multiplicative class of `E` with
  characteristic series `f` is `f_0^r (1 + ℓ_n s_n(E) x^n)` up to degree `n`, `ℓ` the coefficients
  of `log (f / f_0)`.

See G. E. Bredon, *Introduction to Compact Transformation Groups* (1972), VI.8, and F. Hirzebruch,
*Topological Methods in Algebraic Geometry*, §1.
-/

@[expose] public section

noncomputable section

open PowerSeries TauCeti

namespace TopComb.ChernCharacter

section Series

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The power series `sinh(x/2) / (x/2) = ∑ x^{2j} / (4^j (2j+1)!)`. -/
def sinhSeries : R⟦X⟧ :=
  .mk fun n ↦ if Even n then algebraMap ℚ R ((2 ^ n * (n + 1).factorial : ℚ)⁻¹) else 0

theorem X_mul_sinhSeries : PowerSeries.X * sinhSeries R =
    rescale (algebraMap ℚ R 2⁻¹) (exp R) - rescale (-algebraMap ℚ R 2⁻¹) (exp R) := by
  ext n
  rcases n with - | n
  · simp
  rw [coeff_succ_X_mul, sinhSeries, coeff_mk, map_sub, coeff_rescale, coeff_rescale, coeff_exp,
    ← map_neg, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_sub]
  have h : ((2 : ℚ)⁻¹) ^ (n + 1) = (2 ^ n)⁻¹ * 2⁻¹ := by rw [pow_succ, inv_pow]
  rcases Nat.even_or_odd n with hn | hn
  · rw [ite_eq_left hn, (hn.add_one).neg_pow, h]
    congr 1
    field_simp
    ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 hn), hn.add_one.neg_pow, sub_self, map_zero]

theorem constantCoeff_sinhSeries : constantCoeff (sinhSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, sinhSeries, coeff_mk, ite_eq_left Even.zero]
  simp

/-- The series `(x/2) / sinh(x/2)` is the inverse of `sinh(x/2) / (x/2)`. -/
theorem aHatSeries_mul_sinhSeries : aHatSeries R * sinhSeries R = 1 := by
  refine mul_X_cancel ?_
  rw [mul_assoc, mul_comm (sinhSeries R), X_mul_sinhSeries, aHatSeries_mul_sub, one_mul]

theorem map_sinhSeries {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →+* S) : PowerSeries.map φ (sinhSeries R) = sinhSeries S := by
  ext n
  rw [coeff_map, sinhSeries, sinhSeries, coeff_mk, coeff_mk]
  split_ifs
  · rw [← RingHom.comp_apply, Subsingleton.elim (φ.comp (algebraMap ℚ R)) (algebraMap ℚ S)]
  · exact map_zero φ

/-- **The number `λ_k`**: the coefficient of `x^{2k}` in `log (sinh(x/2) / (x/2))`. -/
def logSinhCoeff (k : ℕ) : R := coeff (2 * k) (logOf (sinhSeries R))

theorem map_logSinhCoeff {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →+* S) (k : ℕ) : φ (logSinhCoeff R k) = logSinhCoeff S k := by
  rw [logSinhCoeff, ← coeff_map, CircleSigns.map_logOf φ (constantCoeff_sinhSeries R),
    map_sinhSeries, logSinhCoeff]

/-- `λ_k = B_{2k} / (2k (2k)!)` with the Bernoulli numbers. -/
theorem logSinhCoeff_eq_bernoulli {k : ℕ} (hk : k ≠ 0) : logSinhCoeff R k =
    algebraMap ℚ R (bernoulli (2 * k) / ((2 * k : ℕ) * (2 * k).factorial)) := by
  rw [← map_logSinhCoeff (algebraMap ℚ R)]
  congr 1
  have h := logOf_mul (constantCoeff_aHatSeries ℚ) (constantCoeff_sinhSeries ℚ)
  rw [aHatSeries_mul_sinhSeries, logOf_one] at h
  have h₁ := congrArg (coeff (2 * k)) h
  rw [map_add, StageTangent.coeff_logOf_aHatSeries (by omega), map_zero] at h₁
  rw [logSinhCoeff]
  linear_combination -h₁

theorem logSinhCoeff_ne_zero [Nontrivial R] {k : ℕ} (hk : k ≠ 0) : logSinhCoeff R k ≠ 0 := by
  rw [logSinhCoeff_eq_bernoulli R hk]
  refine (map_ne_zero_iff _ (algebraMap ℚ R).injective).2
    (div_ne_zero (StageTangent.bernoulli_two_mul_ne_zero hk) ?_)
  positivity

/-- `x / tanh x = S(4x) / S(2x)²` with `S(x) = sinh(x/2) / (x/2)`. -/
theorem hirzebruchLSeries_mul_sinhSeries :
    hirzebruchLSeries R * rescale 2 (sinhSeries R) ^ 2 = rescale 4 (sinhSeries R) := by
  let e := exp R
  let e' := rescale (-1 : R) e
  let c := algebraMap ℚ R 2⁻¹
  have hc : c * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  have h₁ : C (2 : R) * PowerSeries.X * rescale 2 (sinhSeries R) = e - e' := by
    have h := congrArg (rescale (2 : R)) (X_mul_sinhSeries R)
    rwa [map_mul, map_sub, rescale_rescale, rescale_rescale, rescale_X, neg_mul, hc,
      rescale_one] at h
  have h₂ : C (4 : R) * PowerSeries.X * rescale 4 (sinhSeries R) = e * e - e' * e' := by
    have h := congrArg (rescale (4 : R)) (X_mul_sinhSeries R)
    have h₃ : c * 4 = 2 := by linear_combination 2 * hc
    rw [map_mul, map_sub, rescale_rescale, rescale_rescale, rescale_X, neg_mul, h₃] at h
    have h₄ := rescale_exp_mul_self (1 : R)
    have h₅ := rescale_exp_mul_self (-1 : R)
    rw [mul_one, rescale_one] at h₄
    rw [mul_neg_one] at h₅
    exact h.trans (congrArg₂ _ h₄.symm h₅.symm)
  have h₃ : hirzebruchLSeries R * (e - e') = PowerSeries.X * (e + e') :=
    hirzebruchLSeries_mul_sub R
  have h₄ : (C (2 : R)) ^ 2 = C 4 := by rw [← map_pow]; norm_num
  have h₅ : IsUnit (C (4 : R)) := by
    refine IsUnit.map _ ?_
    rw [← map_ofNat (algebraMap ℚ R) 4]
    exact (isUnit_iff_ne_zero.2 (by norm_num)).map _
  refine h₅.mul_left_cancel (mul_X_cancel (mul_X_cancel ?_))
  linear_combination (hirzebruchLSeries R * (C (2 : R) * PowerSeries.X * rescale 2 (sinhSeries R) +
    (e - e'))) * h₁ + (e - e') * h₃ - PowerSeries.X * h₂ -
    (hirzebruchLSeries R * rescale 2 (sinhSeries R) ^ 2 * PowerSeries.X ^ 2) * h₄

/-- **The logarithm of `x / tanh x`**: for `k ≥ 1` the coefficient of `x^{2k}` is
`2^{2k+1} (2^{2k-1} - 1) λ_k`. -/
theorem coeff_logOf_hirzebruchLSeries {k : ℕ} (hk : k ≠ 0) :
    coeff (2 * k) (logOf (hirzebruchLSeries R)) =
      2 ^ (2 * k + 1) * (2 ^ (2 * k - 1) - 1) * logSinhCoeff R k := by
  have hS := constantCoeff_sinhSeries R
  have hS' (c : R) : constantCoeff (rescale c (sinhSeries R)) = 1 := by
    rw [CircleSigns.constCoeff_rescale, hS]
  have h := congrArg (fun F ↦ coeff (2 * k) (logOf F)) (hirzebruchLSeries_mul_sinhSeries R)
  rw [pow_two, logOf_mul (constantCoeff_hirzebruchLSeries R) (by rw [map_mul, hS', one_mul]),
    logOf_mul (hS' 2) (hS' 2), CircleSigns.logOf_rescale 2 hS, CircleSigns.logOf_rescale 4 hS,
    map_add, map_add, coeff_rescale, coeff_rescale] at h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [logSinhCoeff]
  have h₄ : (4 : R) ^ (2 * j.succ) = 2 ^ (2 * j.succ + 1) * 2 ^ (2 * j.succ - 1) := by
    rw [show (4 : R) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [h₄] at h
  linear_combination h

/-- The logarithms of two power series that agree up to degree `M` agree up to degree `M`. -/
theorem coeff_logOf_congr {f g : R⟦X⟧} (hg : constantCoeff g = 1) {M : ℕ}
    (h : ∀ m ≤ M, coeff m f = coeff m g) : ∀ m ≤ M, coeff m (logOf f) = coeff m (logOf g) := by
  intro m hm
  obtain ⟨q, hq⟩ : (PowerSeries.X : R⟦X⟧) ^ (M + 1) ∣ f - g :=
    X_pow_dvd_iff.2 fun i hi ↦ by rw [map_sub, h i (by omega), sub_self]
  obtain ⟨u, hu⟩ : ∃ u, g * u = 1 :=
    isUnit_iff_exists_inv.1 (isUnit_iff_constantCoeff.2 (hg ▸ isUnit_one))
  have h₁ : f = g * (1 + PowerSeries.X ^ (M + 1) * (q * u)) := by
    linear_combination hq - PowerSeries.X ^ (M + 1) * q * hu
  have h₂ : constantCoeff (1 + PowerSeries.X ^ (M + 1) * (q * u) : R⟦X⟧) = 1 := by simp
  have h₃ : (1 + PowerSeries.X ^ (M + 1) * (q * u) : R⟦X⟧) - 1 =
      PowerSeries.X ^ (M + 1) * (q * u) := by ring
  have h₄ : HasSubst (PowerSeries.X ^ (M + 1) * (q * u) : R⟦X⟧) :=
    .of_constantCoeff_zero' (by simp)
  obtain ⟨p, hp⟩ : (PowerSeries.X : R⟦X⟧) ∣ PowerSeries.log R := by
    rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, coeff_log, ite_eq_left rfl]
  rw [h₁, logOf_mul hg h₂, map_add, add_eq_left, logOf_eq, h₃, hp, subst_mul h₄, subst_X h₄,
    mul_assoc]
  exact X_pow_dvd_iff.1 (dvd_mul_right _ _) m (by omega)

end Series

/-! ### The differential equation -/

section Ode

open IndexClasses

theorem eul_exp (c : ℝ) : eul (rescale c (exp ℝ)) = C c * PowerSeries.X * rescale c (exp ℝ) := by
  ext n
  rcases n with - | n
  · simp [coeff_eul]
  rw [coeff_eul, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_rescale, coeff_rescale, coeff_exp,
    coeff_exp, Nat.factorial_succ, pow_succ]
  simp only [eq_ratCast]
  push_cast
  field_simp

/-- The differential equation of `T = x / tanh x`: `x T' = T - T² + x²`. -/
theorem eul_hirzebruchLSeries : eul (hirzebruchLSeries ℝ) =
    hirzebruchLSeries ℝ - hirzebruchLSeries ℝ ^ 2 + PowerSeries.X ^ 2 := by
  let e := exp ℝ
  let e' := rescale (-1 : ℝ) e
  let T := hirzebruchLSeries ℝ
  have h : T * (e - e') = PowerSeries.X * (e + e') := hirzebruchLSeries_mul_sub ℝ
  have he : eul e = PowerSeries.X * e := by
    have := eul_exp 1
    rwa [rescale_one, map_one, one_mul] at this
  have he' : eul e' = -(PowerSeries.X * e') := by
    refine (eul_exp (-1)).trans ?_
    rw [map_neg, map_one]
    ring
  have hX : eul PowerSeries.X = PowerSeries.X := by simp [eul]
  have hadd (F G : PowerSeries ℝ) : eul (F + G) = eul F + eul G := by simp [eul, mul_add]
  have hsub (F G : PowerSeries ℝ) : eul (F - G) = eul F - eul G := by simp [eul, mul_sub]
  have h₁ := congrArg eul h
  rw [eul_mul, eul_mul, hadd, hsub, he, he', hX] at h₁
  have hne : e - e' ≠ 0 := fun h₀ ↦ by
    have := congrArg (coeff 1) h₀
    simp [e, e', coeff_rescale] at this
  refine mul_right_cancel₀ hne ?_
  linear_combination h₁ + (T - 1) * h

/-- **The solution of the differential equation is unique**: a power series that satisfies the
equation of `x / tanh x` up to degree `M` has the coefficients of `x / tanh x` up to degree `M`. -/
theorem coeff_eq_hirzebruchLSeries {g : PowerSeries ℝ} {M : ℕ} (hg : constantCoeff g = 1)
    (hD : ∀ k ≤ M, coeff k (eul g - g + g ^ 2 - PowerSeries.X ^ 2) = 0) :
    ∀ k ≤ M, coeff k g = coeff k (hirzebruchLSeries ℝ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hg,
      constantCoeff_hirzebruchLSeries]
  set T := hirzebruchLSeries ℝ
  have hT : constantCoeff T = 1 := constantCoeff_hirzebruchLSeries ℝ
  have h₁ : eul g - g + g ^ 2 - PowerSeries.X ^ 2 =
      eul g - eul T - (g - T) + (g - T) * (g + T) := by
    rw [eul_hirzebruchLSeries]
    ring
  have h₂ := hD k hk
  have h₃ : coeff k ((g - T) * (g + T)) = coeff k (g - T) * 2 := by
    rw [coeff_mul, Finset.sum_eq_single (k, 0)]
    · rw [coeff_zero_eq_constantCoeff_apply, map_add, hg, hT]
      norm_num
    · rintro ⟨a, b⟩ hp hne
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      dsimp only at hp' ⊢
      have ha : a < k := lt_of_le_of_ne (by omega) fun h ↦ hne (by
        subst h
        exact Prod.ext rfl (by dsimp only; omega))
      rw [map_sub, ih a ha (by omega), sub_self, zero_mul]
    · exact fun h ↦ absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero _)) h
  rw [h₁, map_add, h₃, map_sub, map_sub, coeff_eul, coeff_eul, map_sub] at h₂
  have h₄ : ((k : ℝ) + 1) * (coeff k g - coeff k T) = 0 := by linear_combination h₂
  exact sub_eq_zero.1 ((mul_eq_zero.1 h₄).resolve_left (by positivity))

end Ode

/-! ### Classes with vanishing power sums -/

/-- The multiplicative class of a polynomial with vanishing power sums `s_i`, `0 < i < n`, up to
degree `n`. -/
theorem coeff_classSeries_of_powerSum_eq_zero {A : Type*} [CommRing A] [Algebra ℚ A] {f : A⟦X⟧}
    (hf : IsUnit (constantCoeff f)) {P : Polynomial A} {n : ℕ} (hn : 0 < n)
    (h : ∀ i, 0 < i → i < n → CircleSigns.powerSum P i = 0) {j : ℕ} (hj : j ≤ n) :
    coeff j (CircleSigns.classSeries f P) = constantCoeff f ^ P.natDegree *
      (if j = 0 then 1 else if j = n then
        CircleSigns.logCoeff f n * CircleSigns.powerSum P n else 0) := by
  rw [CircleSigns.classSeries, coeff_C_mul, StageTangent.coeff_subst_exp_of_order hn (fun i hi ↦ by
    rw [coeff_mk]
    rcases Nat.eq_zero_or_pos i with rfl | h₀
    · rw [CircleSigns.logCoeff_zero hf, zero_mul]
    · rw [h i h₀ hi, mul_zero]) hj, map_add, coeff_one, coeff_mk]
  congr 1
  split_ifs with h₀ h₁
  · subst h₀
    rw [CircleSigns.logCoeff_zero hf, zero_mul, add_zero]
  · rw [h₁, zero_add]
  · rw [h j (by omega) (by omega), mul_zero, add_zero]

end TopComb.ChernCharacter

namespace TopComb.ComplexProjectionBundle

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {E : ComplexProjectionBundle X V} {r : ℕ} (K : Type) [CommRing K]
  [Algebra ℚ K] (hr : E.HasRank r)

/-- **The first class.** If the power sums `s_i(E)` are zero for `0 < i < n`, then up to degree `n`
the multiplicative class of `E` with characteristic series `f` is `f_0^r (1 + ℓ_n s_n(E) x^n)`,
where `ℓ_n` is the coefficient of `x^n` in `log (f / f_0)`. -/
theorem HasRank.coeff_classSeries_of_powerSum_eq_zero {f : K⟦X⟧} (hf : IsUnit (constantCoeff f))
    {n : ℕ} (hn : 0 < n) (h : ∀ i, 0 < i → i < n → hr.evenPowerSum K i = 0) {j : ℕ} (hj : j ≤ n) :
    coeff j (hr.classSeries K f) = constantCoeff f ^ r •
      (if j = 0 then 1 else if j = n then CircleSigns.logCoeff f n • hr.evenPowerSum K n
        else 0) := by
  let _ := EvenCohomology.algebraRat K (TopCat.of X)
  nontriviality EvenCohomology K (TopCat.of X)
  refine (ChernCharacter.coeff_classSeries_of_powerSum_eq_zero (isUnit_constantCoeff_map _ hf) hn h
    hj).trans ?_
  rw [(hr.isMonicOfRank_chernPoly K).natDegree_eq, CircleSigns.constCoeff_map, ← map_pow,
    ← Algebra.smul_def, ← CircleSigns.map_logCoeff _ hf, ← Algebra.smul_def]
  rfl

end TopComb.ComplexProjectionBundle
