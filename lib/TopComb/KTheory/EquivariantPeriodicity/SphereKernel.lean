module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Nat.Choose.Sum

/-!
# The kernel of the projection onto homogeneous polynomials on the three-sphere

The points `s = (√t, √(1 - t) e^{2πiθ})`, `(t, θ) ∈ [0, 1]²`, of the unit sphere in `ℂ²` represent
all points of the projective line. For the product of the Lebesgue measures the monomials
`s₀ᵏ s₁ⁿ⁻ᵏ` of degree `n` are orthogonal, and the orthogonal projection onto their span is the
integral operator with the kernel `Kₙ(s, t) = (n + 1) ⟨s, t⟩ⁿ`.

* `SphereKernel.integral_dualMonomial_mul_monomial`: the dual basis of the monomials.
* `SphereKernel.kernel_eq_sum`: `Kₙ(s, t) = ∑ₖ sᵏ · (dual of the monomial k)(t)`.
* `SphereKernel.integral_norm_kernel_le`: `∫ |Kₙ(s, t)| dt ≤ 2` for all `n` and `s`.
* `SphereKernel.eventually_integral_kernel_mul_le`: the kernels are concentrated on the pairs
  `(s, t)` with `|⟨s, t⟩| = 1`, that is, near the pairs with the same image in the projective line.

These are the facts on the Berezin–Toeplitz quantization of the two-sphere which are used for Bott
periodicity. Compare M. F. Atiyah, *Bott periodicity and the index of elliptic operators*, Quart. J.
Math. 19 (1968), 113–140, for the formal part of the argument.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex Finset
open scoped Real ComplexConjugate

namespace TopComb.SphereKernel

/-- The parameter space `[0, 1] × [0, 1]` of the points of the projective line. -/
abbrev Param : Type := unitInterval × unitInterval

/-- The first coordinate `√t`. -/
def coordZero (s : Param) : ℂ := (√(s.1 : ℝ) : ℝ)

/-- The second coordinate `√(1 - t) e^{2πiθ}`. -/
def coordOne (s : Param) : ℂ := (√(1 - (s.1 : ℝ)) : ℝ) * cexp (2 * π * I * (s.2 : ℝ))

theorem continuous_coordZero : Continuous coordZero := by unfold coordZero; fun_prop

theorem continuous_coordOne : Continuous coordOne := by unfold coordOne; fun_prop

theorem conj_mul_coordZero (s : Param) : conj (coordZero s) * coordZero s = (s.1 : ℝ) := by
  rw [coordZero, conj_ofReal, ← ofReal_mul, Real.mul_self_sqrt s.1.2.1]

theorem conj_exp_mul (x : ℝ) : conj (cexp (2 * π * I * x)) * cexp (2 * π * I * x) = 1 := by
  rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq]
  have h : (2 * π * I * x : ℂ) = ((2 * π * x : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, norm_exp_ofReal_mul_I]
  simp

theorem conj_mul_coordOne (s : Param) :
    conj (coordOne s) * coordOne s = ((1 - (s.1 : ℝ) : ℝ) : ℂ) := by
  have h : √(1 - (s.1 : ℝ)) * √(1 - (s.1 : ℝ)) = 1 - (s.1 : ℝ) :=
    Real.mul_self_sqrt (sub_nonneg.2 s.1.2.2)
  rw [coordOne, map_mul, conj_ofReal, mul_mul_mul_comm, conj_exp_mul, mul_one, ← ofReal_mul, h]

/-! ### Integrals over the unit interval -/

theorem integral_unitInterval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x : unitInterval, f x = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact integral_subtype measurableSet_Icc f

theorem integral_exp_int {k : ℤ} (hk : k ≠ 0) :
    ∫ x : unitInterval, cexp (2 * π * I * k * ((x : ℝ) : ℂ)) = 0 := by
  have h0 : (2 * π * I * k : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, hk]
  rw [integral_unitInterval fun x : ℝ ↦ cexp (2 * π * I * k * (x : ℂ)),
    integral_exp_mul_complex h0]
  have h1 : cexp (2 * π * I * k) = 1 := by
    rw [mul_comm]
    exact exp_int_mul_two_pi_mul_I k
  simp [h1]

/-- The integral `∫ tᵃ (1 - t)ᵇ dt = a! b! / (a + b + 1)!`. -/
theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b = a.factorial * b.factorial / (a + b + 1).factorial := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, Nat.factorial_zero, Nat.cast_one,
      add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    have := Nat.cast_ne_zero (R := ℝ) |>.2 a.factorial_ne_zero
    field_simp
    simp
  | succ b ih =>
    have h1 (x : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ (a + 1) * (1 - x) ^ (b + 1))
        ((a + 1) * (x ^ a * (1 - x) ^ (b + 1)) - (b + 1) * (x ^ (a + 1) * (1 - x) ^ b)) x := by
      have h2 := (hasDerivAt_pow (a + 1) x).mul (((hasDerivAt_id x).const_sub 1).pow (b + 1))
      refine h2.congr_deriv ?_
      simp only [Pi.pow_apply, id, Nat.add_sub_cancel]
      push_cast
      ring
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun x _ ↦ h1 x) (by apply Continuous.intervalIntegrable; fun_prop)
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ih (a + 1)] at h2
    have h3 : (a + 1 + b + 1).factorial = (a + (b + 1) + 1).factorial := by congr 1; ring
    rw [h3] at h2
    have h4 : ((a + (b + 1) + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h5 : (a + 1 : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff h4]
    refine mul_left_cancel₀ h5 ?_
    simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul] at h2
    rw [sub_eq_zero] at h2
    rw [← mul_assoc, h2]
    field_simp
    push_cast [Nat.factorial_succ]
    ring

/-! ### Monomials -/

/-- The monomial `s₀ᵏ s₁ⁿ⁻ᵏ`. -/
def monomial (n k : ℕ) (s : Param) : ℂ := coordZero s ^ k * coordOne s ^ (n - k)

/-- The dual `(n + 1) C(n, k) conj (s₀ᵏ s₁ⁿ⁻ᵏ)` of the monomial for the pairing `∫ f g`. -/
def dualMonomial (n k : ℕ) (s : Param) : ℂ := (n + 1) * n.choose k * conj (monomial n k s)

theorem continuous_monomial (n k : ℕ) : Continuous (monomial n k) :=
  (continuous_coordZero.pow k).mul (continuous_coordOne.pow (n - k))

theorem continuous_dualMonomial (n k : ℕ) : Continuous (dualMonomial n k) :=
  continuous_const.mul (continuous_conj.comp (continuous_monomial n k))

theorem integral_conj_monomial_mul {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) (hjk : j ≠ k) :
    ∫ s, conj (monomial n j s) * monomial n k s = 0 := by
  have h (s : Param) : conj (monomial n j s) * monomial n k s =
      ((√(s.1 : ℝ) ^ (j + k) * √(1 - (s.1 : ℝ)) ^ ((n - j) + (n - k)) : ℝ) : ℂ) *
        cexp (2 * π * I * ((j - k : ℤ) : ℂ) * ((s.2 : ℝ) : ℂ)) := by
    have h1 : cexp (2 * π * I * ((j - k : ℤ) : ℂ) * ((s.2 : ℝ) : ℂ)) =
        conj (cexp (2 * π * I * ((s.2 : ℝ) : ℂ))) ^ (n - j) *
          cexp (2 * π * I * ((s.2 : ℝ) : ℂ)) ^ (n - k) := by
      rw [← exp_conj, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      congr 1
      simp only [map_mul, conj_ofReal, conj_I, Complex.conj_ofNat]
      push_cast [Nat.cast_sub hj, Nat.cast_sub hk]
      ring
    rw [h1, monomial, monomial, coordZero, coordOne]
    simp only [map_mul, map_pow, conj_ofReal, ofReal_mul, ofReal_pow]
    ring
  simp only [h]
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_mul
    (μ := (volume : Measure unitInterval)) (ν := (volume : Measure unitInterval))
    (fun t : unitInterval ↦ ((√(t : ℝ) ^ (j + k) * √(1 - (t : ℝ)) ^ ((n - j) + (n - k)) : ℝ) : ℂ))
    (fun θ : unitInterval ↦ cexp (2 * π * I * ((j - k : ℤ) : ℂ) * ((θ : ℝ) : ℂ))),
    integral_exp_int (by rw [sub_ne_zero]; exact_mod_cast hjk), mul_zero]

theorem integral_conj_monomial_mul_self {n k : ℕ} (hk : k ≤ n) :
    ∫ s, conj (monomial n k s) * monomial n k s = ((n + 1) * n.choose k : ℂ)⁻¹ := by
  have h (s : Param) : conj (monomial n k s) * monomial n k s =
      (((s.1 : ℝ) ^ k * (1 - (s.1 : ℝ)) ^ (n - k) : ℝ) : ℂ) * (1 : ℂ) := by
    rw [monomial, map_mul, map_pow, map_pow, mul_mul_mul_comm, ← mul_pow, ← mul_pow,
      conj_mul_coordZero, conj_mul_coordOne]
    push_cast
    ring
  simp only [h]
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_mul
    (μ := (volume : Measure unitInterval)) (ν := (volume : Measure unitInterval))
    (fun t : unitInterval ↦ (((t : ℝ) ^ k * (1 - (t : ℝ)) ^ (n - k) : ℝ) : ℂ)) (fun _ ↦ (1 : ℂ))]
  have h1 : ∫ t : unitInterval, (((t : ℝ) ^ k * (1 - (t : ℝ)) ^ (n - k) : ℝ) : ℂ) =
      ((k.factorial * (n - k).factorial / (n + 1).factorial : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, integral_unitInterval fun t : ℝ ↦ t ^ k * (1 - t) ^ (n - k),
      integral_pow_mul_one_sub_pow, Nat.add_sub_cancel' hk]
  rw [h1]
  have h2 : (n.choose k : ℂ) * (k.factorial * (n - k).factorial) = n.factorial := by
    exact_mod_cast (mul_assoc _ _ _).symm.trans (Nat.choose_mul_factorial_mul_factorial hk)
  have h3 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h4 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h5 : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk).ne'
  simp only [integral_const, probReal_univ, one_smul, mul_one]
  push_cast [Nat.factorial_succ]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq (mul_ne_zero h4 h3)]
  linear_combination (n + 1 : ℂ) * h2

theorem integral_dualMonomial_mul_monomial {n j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) :
    ∫ s, dualMonomial n j s * monomial n k s = if j = k then 1 else 0 := by
  simp only [dualMonomial, mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  split_ifs with h
  · subst h
    rw [integral_conj_monomial_mul_self hj, ← mul_assoc, mul_inv_cancel₀]
    exact mul_ne_zero (by exact_mod_cast n.succ_ne_zero)
      (Nat.cast_ne_zero.2 (Nat.choose_pos hj).ne')
  · rw [integral_conj_monomial_mul hj hk h, mul_zero, mul_zero]

/-! ### The kernel -/

/-- The hermitian product `⟨s, t⟩ = s₀ conj t₀ + s₁ conj t₁`. -/
def pairing (s t : Param) : ℂ := coordZero s * conj (coordZero t) + coordOne s * conj (coordOne t)

/-- The kernel `Kₙ(s, t) = (n + 1) ⟨s, t⟩ⁿ`. -/
def kernel (n : ℕ) (s t : Param) : ℂ := (n + 1) * pairing s t ^ n

theorem continuous_pairing : Continuous fun p : Param × Param ↦ pairing p.1 p.2 :=
  ((continuous_coordZero.comp continuous_fst).mul
    (continuous_conj.comp (continuous_coordZero.comp continuous_snd))).add
      ((continuous_coordOne.comp continuous_fst).mul
        (continuous_conj.comp (continuous_coordOne.comp continuous_snd)))

theorem continuous_kernel (n : ℕ) : Continuous fun p : Param × Param ↦ kernel n p.1 p.2 :=
  continuous_const.mul (continuous_pairing.pow n)

theorem continuous_kernel_right (n : ℕ) (s : Param) : Continuous (kernel n s) :=
  (continuous_kernel n).comp (continuous_const.prodMk continuous_id)

theorem kernel_eq_sum (n : ℕ) (s t : Param) :
    kernel n s t = ∑ k ∈ range (n + 1), monomial n k s * dualMonomial n k t := by
  rw [kernel, pairing, add_pow, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [dualMonomial, monomial, map_mul, map_pow]
  ring

theorem pairing_self (s : Param) : pairing s s = 1 := by
  rw [pairing, mul_comm, conj_mul_coordZero, mul_comm, conj_mul_coordOne]
  push_cast
  ring

theorem conj_pairing (s t : Param) : conj (pairing s t) = pairing t s := by
  simp only [pairing, map_add, map_mul, conj_conj]
  ring

theorem norm_pairing_le (s t : Param) : ‖pairing s t‖ ≤ 1 := by
  have h0 (s : Param) : ‖coordZero s‖ ^ 2 = (s.1 : ℝ) := by
    have := conj_mul_coordZero s
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq] at this
    exact_mod_cast this
  have h1 (s : Param) : ‖coordOne s‖ ^ 2 = 1 - (s.1 : ℝ) := by
    have := conj_mul_coordOne s
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq] at this
    exact_mod_cast this
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
  nlinarith [h0 s, h0 t, h1 s, h1 t, sq_nonneg (‖coordZero s‖ - ‖coordZero t‖),
    sq_nonneg (‖coordOne s‖ - ‖coordOne t‖)]

theorem integrable_of_continuous {E : Type*} [NormedAddCommGroup E] {f : Param → E}
    (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- **The reproducing property** `∫ Kₙ(s, t) Kₙ(t, r) dt = Kₙ(s, r)`. -/
theorem integral_kernel_mul_kernel (n : ℕ) (s r : Param) :
    ∫ t, kernel n s t * kernel n t r = kernel n s r := by
  have h (t : Param) : kernel n s t * kernel n t r = ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
      monomial n j s * dualMonomial n k r * (dualMonomial n j t * monomial n k t) := by
    rw [kernel_eq_sum, kernel_eq_sum, sum_mul_sum]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
  simp only [h]
  have hc (j k : ℕ) : Integrable fun t ↦
      monomial n j s * dualMonomial n k r * (dualMonomial n j t * monomial n k t) :=
    integrable_of_continuous (continuous_const.mul
      ((continuous_dualMonomial n j).mul (continuous_monomial n k)))
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hc j k, kernel_eq_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hc j k, sum_eq_single_of_mem j hj fun k hk hkj ↦ ?_]
  · rw [integral_const_mul, integral_dualMonomial_mul_monomial (mem_range_succ_iff.1 hj)
      (mem_range_succ_iff.1 hj), ite_eq_left rfl, mul_one]
  · rw [integral_const_mul, integral_dualMonomial_mul_monomial (mem_range_succ_iff.1 hj)
      (mem_range_succ_iff.1 hk), ite_eq_right hkj.symm, mul_zero]

theorem integral_norm_pairing_pow_even (m : ℕ) (s : Param) :
    (m + 1) * ∫ t, ‖pairing s t‖ ^ (2 * m) = 1 := by
  have h (t : Param) : kernel m s t * kernel m t s =
      (((m + 1) * ((m + 1) * ‖pairing s t‖ ^ (2 * m)) : ℝ) : ℂ) := by
    have h1 : pairing s t * pairing t s = ((‖pairing s t‖ ^ 2 : ℝ) : ℂ) := by
      rw [← conj_pairing s t, mul_conj, normSq_eq_norm_sq]
    rw [kernel, kernel, mul_mul_mul_comm, ← mul_pow, h1, pow_mul]
    push_cast
    ring
  have h1 := integral_kernel_mul_kernel m s s
  simp only [h] at h1
  have h3 := (integral_complex_ofReal
    (f := fun t ↦ (m + 1 : ℝ) * ((m + 1) * ‖pairing s t‖ ^ (2 * m)))).symm.trans h1
  rw [kernel, pairing_self, one_pow, mul_one, integral_const_mul, integral_const_mul] at h3
  have h2 : (m + 1 : ℝ) * ((m + 1) * ∫ t, ‖pairing s t‖ ^ (2 * m)) = m + 1 := by exact_mod_cast h3
  exact mul_left_cancel₀ (by positivity : (m + 1 : ℝ) ≠ 0) (h2.trans (mul_one _).symm)

/-- `∫ |⟨s, t⟩|ⁿ dt ≤ 2 / (n + 1)`. -/
theorem integral_norm_pairing_pow_le (n : ℕ) (s : Param) :
    (n + 1) * ∫ t, ‖pairing s t‖ ^ n ≤ 2 := by
  have hc (n : ℕ) : Integrable fun t ↦ ‖pairing s t‖ ^ n := integrable_of_continuous
    ((continuous_pairing.comp (continuous_const.prodMk continuous_id)).norm.pow n)
  have h1 : ∫ t, ‖pairing s t‖ ^ n ≤ ∫ t, ‖pairing s t‖ ^ (2 * (n / 2)) :=
    integral_mono (hc _) (hc _) fun t ↦
      pow_le_pow_of_le_one (norm_nonneg _) (norm_pairing_le s t) (Nat.mul_div_le n 2)
  have h2 := integral_norm_pairing_pow_even (n / 2) s
  have h3 : (n + 1 : ℝ) ≤ 2 * ((n / 2 : ℕ) + 1) := by
    have : n + 1 ≤ 2 * (n / 2 + 1) := by omega
    exact_mod_cast this
  have h4 : 0 ≤ ∫ t, ‖pairing s t‖ ^ (2 * (n / 2)) := integral_nonneg fun t ↦ by positivity
  calc (n + 1) * ∫ t, ‖pairing s t‖ ^ n ≤ (n + 1) * ∫ t, ‖pairing s t‖ ^ (2 * (n / 2)) := by gcongr
    _ ≤ 2 * ((n / 2 : ℕ) + 1) * ∫ t, ‖pairing s t‖ ^ (2 * (n / 2)) := by gcongr
    _ = 2 := by rw [mul_assoc, h2, mul_one]

theorem norm_kernel (n : ℕ) (s t : Param) : ‖kernel n s t‖ = (n + 1) * ‖pairing s t‖ ^ n := by
  rw [kernel, norm_mul, norm_pow]
  congr 1
  exact_mod_cast Complex.norm_natCast (n + 1)

/-- The kernels `Kₙ` are uniformly bounded as operators on the continuous functions. -/
theorem integral_norm_kernel_le (n : ℕ) (s : Param) : ∫ t, ‖kernel n s t‖ ≤ 2 := by
  simp only [norm_kernel]
  rw [integral_const_mul]
  exact integral_norm_pairing_pow_le n s

/-- **Concentration of the kernels.** Let `F` be a continuous function on `X × [0,1]² × [0,1]²`, `X`
compact, with `F(x, s, t) = 0` if `|⟨s, t⟩| = 1`. Then `∫ |Kₙ(s, t)| |F(x, s, t)| dt` tends to zero,
uniformly in `x` and `s`. -/
theorem eventually_integral_kernel_mul_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F : X → Param → Param → ℝ} (hF : Continuous fun p : X × Param × Param ↦ F p.1 p.2.1 p.2.2)
    (h0 : ∀ x s t, 0 ≤ F x s t) (h : ∀ x s t, ‖pairing s t‖ = 1 → F x s t = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ x s, ∫ t, ‖kernel n s t‖ * F x s t ≤ ε := by
  obtain ⟨C, hC⟩ := (isCompact_range hF).bddAbove
  replace hC (x s t) : F x s t ≤ max C 0 := (hC ⟨(x, s, t), rfl⟩).trans (le_max_left _ _)
  -- the pairs with `F ≥ ε / 4` have `|⟨s, t⟩| ≤ ρ < 1`
  obtain ⟨ρ, h1, h2, h3⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ x s t, ε / 4 ≤ F x s t → ‖pairing s t‖ ≤ ρ := by
    let A : Set (X × Param × Param) := {p | ε / 4 ≤ F p.1 p.2.1 p.2.2}
    have hA : IsCompact A := (isClosed_le continuous_const hF).isCompact
    have hp : Continuous fun p : X × Param × Param ↦ ‖pairing p.2.1 p.2.2‖ :=
      (continuous_pairing.comp continuous_snd).norm
    rcases A.eq_empty_or_nonempty with hA' | hA'
    · refine ⟨0, le_rfl, one_pos, fun x s t hx ↦ ?_⟩
      exact absurd (show (x, s, t) ∈ A from hx) (hA' ▸ Set.notMem_empty _)
    · obtain ⟨p, hp1, hp2⟩ := hA.exists_isMaxOn hA' hp.continuousOn
      refine ⟨_, norm_nonneg _, lt_of_le_of_ne (norm_pairing_le _ _) fun hp3 ↦ ?_,
        fun x s t hx ↦ hp2 (show (x, s, t) ∈ A from hx)⟩
      have h4 : ε / 4 ≤ F p.1 p.2.1 p.2.2 := hp1
      rw [h _ _ _ hp3] at h4
      linarith
  have h4 : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ρ ^ n * max C 0) Filter.atTop
      (nhds 0) := by
    have h5 := tendsto_self_mul_const_pow_of_lt_one h1 h2
    have h6 := tendsto_pow_atTop_nhds_zero_of_lt_one h1 h2
    have h7 := (h5.add h6).mul_const (max C 0)
    rw [add_zero, zero_mul] at h7
    refine h7.congr fun n ↦ ?_
    push_cast
    ring
  filter_upwards [h4.eventually (gt_mem_nhds (half_pos hε))] with n hn x s
  have hc : Continuous fun t ↦ ‖kernel n s t‖ := (continuous_kernel_right n s).norm
  have hc' : Continuous fun t ↦ F x s t :=
    hF.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have key (t : Param) : ‖kernel n s t‖ * F x s t ≤ ‖kernel n s t‖ * (ε / 4) + ε / 2 := by
    rcases le_or_gt (ε / 4) (F x s t) with h5 | h5
    · have h6 : ‖kernel n s t‖ * F x s t ≤ ((n + 1 : ℕ) : ℝ) * ρ ^ n * max C 0 := by
        rw [norm_kernel]
        push_cast
        gcongr
        exacts [h0 x s t, h3 x s t h5, hC x s t]
      have : 0 ≤ ‖kernel n s t‖ * (ε / 4) := by positivity
      linarith
    · have : ‖kernel n s t‖ * F x s t ≤ ‖kernel n s t‖ * (ε / 4) := by gcongr
      linarith
  calc ∫ t, ‖kernel n s t‖ * F x s t ≤ ∫ t, (‖kernel n s t‖ * (ε / 4) + ε / 2) :=
        integral_mono (integrable_of_continuous (hc.mul hc'))
          (integrable_of_continuous ((hc.mul continuous_const).add continuous_const)) key
    _ = (∫ t, ‖kernel n s t‖) * (ε / 4) + ε / 2 := by
        rw [integral_add (f := fun t ↦ ‖kernel n s t‖ * (ε / 4)) (g := fun _ ↦ ε / 2)
          (integrable_of_continuous (hc.mul continuous_const))
          (integrable_of_continuous continuous_const), integral_mul_const, integral_const,
          probReal_univ, one_smul]
    _ ≤ ε := by
        have := integral_norm_kernel_le n s
        nlinarith

end TopComb.SphereKernel
