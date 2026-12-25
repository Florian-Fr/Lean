module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Closed sectors of the plane and continuous roots

For `a ≥ 2` let `T_a ⊆ ℂ` be the closed sector of the points with argument between `-π/a` and
`π/a` (`TopComb.closedSector a`). The `a`-th power maps the upper half of `T_a` homeomorphically
onto the closed upper half plane, and the lower half onto the closed lower half plane.

* `TopComb.upperRoot a`, the inverse map on the closed upper half plane, and
  `TopComb.lowerRoot a`, the one on the closed lower half plane; they are given by principal
  powers of `∓iζ`, a point with nonnegative real part, hence they are continuous there.
* `TopComb.sectorRoot a s ζ`, the `a`-th root of `ζ` in `T_a`, in the upper half for `s ≥ 0` and
  in the lower half for `s < 0`. For maps `s : X → ℝ` and `ζ : X → ℂ` with `ζ` in the closed
  upper half plane where `s ≥ 0`, in the closed lower half plane where `s ≤ 0`, and `ζ ≥ 0` where
  `s = 0`, the map `x ↦ sectorRoot a (s x) (ζ x)` is continuous
  (`TopComb.continuous_sectorRoot`).
-/

@[expose] public section

noncomputable section

open Complex Set Topology
open scoped Real ComplexConjugate

namespace TopComb

variable (a : ℕ)

/-- **The closed sector** `|arg z| ≤ π / a`. -/
def closedSector : Set ℂ := {z | |arg z| ≤ π / a}

/-- **The root on the closed upper half plane**: `ρ e^{iφ} ↦ ρ^{1/a} e^{iφ/a}`, `0 ≤ φ ≤ π`. -/
def upperRoot (ζ : ℂ) : ℂ := (-I * ζ) ^ ((a : ℂ)⁻¹) * exp ((π / (2 * a) : ℝ) * I)

/-- **The root on the closed lower half plane**: `ρ e^{-iφ} ↦ ρ^{1/a} e^{-iφ/a}`,
`0 ≤ φ ≤ π`. -/
def lowerRoot (ζ : ℂ) : ℂ := (I * ζ) ^ ((a : ℂ)⁻¹) * exp ((-(π / (2 * a)) : ℝ) * I)

variable {a}

theorem isClosed_closedSector (ha : 1 ≤ a) : IsClosed (closedSector a) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h : closedSector a = {z : ℂ | ‖z‖ * Real.cos (π / a) ≤ z.re} := by
    ext z
    have hpa : π / a ≤ π := div_le_self Real.pi_pos.le ha'
    have h0 : 0 ≤ π / a := by positivity
    rw [closedSector, mem_ofPred_eq, mem_ofPred_eq]
    rcases eq_or_ne z 0 with rfl | hz
    · simp [h0]
    · rw [← norm_mul_cos_arg z, ← Real.cos_abs z.arg,
        mul_le_mul_iff_right₀ (norm_pos_iff.2 hz)]
      exact (Real.strictAntiOn_cos.le_iff_ge ⟨h0, hpa⟩ ⟨abs_nonneg _, abs_arg_le_pi z⟩).symm
  rw [h]
  exact isClosed_le (by fun_prop) (by fun_prop)

theorem inv_re_pos (ha : 1 ≤ a) : 0 < ((a : ℂ)⁻¹).re := by
  rw [← ofReal_natCast, ← ofReal_inv, ofReal_re]
  positivity

theorem continuousOn_upperRoot (ha : 1 ≤ a) : ContinuousOn (upperRoot a) {ζ | 0 ≤ ζ.im} := by
  intro ζ hζ
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ continuousAt_const)
  exact ContinuousAt.comp (f := fun ζ : ℂ => -I * ζ) (g := fun x : ℂ => x ^ ((a : ℂ)⁻¹))
    (continuousAt_cpow_const_of_re_pos (Or.inl (by simpa using hζ)) (inv_re_pos ha))
    (by fun_prop)

theorem continuousOn_lowerRoot (ha : 1 ≤ a) : ContinuousOn (lowerRoot a) {ζ | ζ.im ≤ 0} := by
  intro ζ hζ
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ continuousAt_const)
  exact ContinuousAt.comp (f := fun ζ : ℂ => I * ζ) (g := fun x : ℂ => x ^ ((a : ℂ)⁻¹))
    (continuousAt_cpow_const_of_re_pos (Or.inl (by simpa using hζ)) (inv_re_pos ha))
    (by fun_prop)

/-- The principal power of a point in polar coordinates. -/
theorem polar_cpow_inv {r θ : ℝ} (hr : 0 ≤ r) (h₁ : -π < θ) (h₂ : θ ≤ π) (ha : 1 ≤ a) :
    ((r : ℂ) * exp (θ * I)) ^ ((a : ℂ)⁻¹) =
      ((r ^ ((a : ℝ)⁻¹) : ℝ) : ℂ) * exp ((θ / a : ℝ) * I) := by
  rcases hr.eq_or_lt with rfl | hr
  · have : (a : ℝ)⁻¹ ≠ 0 := by positivity
    have h' : (a : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (by omega))
    rw [ofReal_zero, zero_mul, zero_cpow h', Real.zero_rpow this, ofReal_zero, zero_mul]
  · have hne : (r : ℂ) * exp (θ * I) ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.2 hr.ne') (exp_ne_zero _)
    rw [cpow_def_of_ne_zero hne, log_ofReal_mul hr (exp_ne_zero _), log_exp (by simpa using h₁)
      (by simpa using h₂), add_mul, exp_add, ofReal_cpow hr.le, cpow_def_of_ne_zero
      (ofReal_ne_zero.2 hr.ne'), ofReal_log hr.le]
    congr 2
    · push_cast; rfl
    · push_cast; ring

theorem upperRoot_polar {r φ : ℝ} (hr : 0 ≤ r) (h₀ : 0 ≤ φ) (h₁ : φ ≤ π) (ha : 1 ≤ a) :
    upperRoot a (r * exp (φ * I)) = ((r ^ ((a : ℝ)⁻¹) : ℝ) : ℂ) * exp ((φ / a : ℝ) * I) := by
  have e : -I * ((r : ℂ) * exp (φ * I)) = r * exp ((φ - π / 2 : ℝ) * I) := by
    rw [ofReal_sub, sub_mul, exp_sub, ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I, div_I]
    ring
  have ha' : (a : ℝ) ≠ 0 := by positivity
  rw [upperRoot, e, polar_cpow_inv hr (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ha,
    mul_assoc, ← exp_add, ← add_mul, ← ofReal_add]
  congr 4
  field_simp
  ring

theorem lowerRoot_polar {r φ : ℝ} (hr : 0 ≤ r) (h₀ : -π ≤ φ) (h₁ : φ ≤ 0) (ha : 1 ≤ a) :
    lowerRoot a (r * exp (φ * I)) = ((r ^ ((a : ℝ)⁻¹) : ℝ) : ℂ) * exp ((φ / a : ℝ) * I) := by
  have e : I * ((r : ℂ) * exp (φ * I)) = r * exp ((φ + π / 2 : ℝ) * I) := by
    rw [ofReal_add, add_mul, exp_add, ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I]
    ring
  have ha' : (a : ℝ) ≠ 0 := by positivity
  rw [lowerRoot, e, polar_cpow_inv hr (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ha,
    mul_assoc, ← exp_add, ← add_mul, ← ofReal_add]
  congr 4
  field_simp
  ring

/-- A point of the closed upper half plane in polar coordinates. -/
theorem exists_polar_of_im_nonneg {ζ : ℂ} (h : 0 ≤ ζ.im) :
    ∃ r φ : ℝ, 0 ≤ r ∧ 0 ≤ φ ∧ φ ≤ π ∧ ζ = r * exp (φ * I) :=
  ⟨‖ζ‖, arg ζ, norm_nonneg _, arg_nonneg_iff.2 h, arg_le_pi _, (norm_mul_exp_arg_mul_I ζ).symm⟩

/-- A point of the closed lower half plane in polar coordinates. -/
theorem exists_polar_of_im_nonpos {ζ : ℂ} (h : ζ.im ≤ 0) :
    ∃ r φ : ℝ, 0 ≤ r ∧ -π ≤ φ ∧ φ ≤ 0 ∧ ζ = r * exp (φ * I) := by
  obtain ⟨r, φ, hr, h₀, h₁, e⟩ := exists_polar_of_im_nonneg (ζ := conj ζ) (by simpa using h)
  refine ⟨r, -φ, hr, by linarith, by linarith, ?_⟩
  rw [← conj_conj ζ, e, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I]
  push_cast
  ring_nf

theorem rpow_inv_mul_exp_pow {r φ : ℝ} (hr : 0 ≤ r) (ha : 1 ≤ a) :
    (((r ^ ((a : ℝ)⁻¹) : ℝ) : ℂ) * exp ((φ / a : ℝ) * I)) ^ a = r * exp (φ * I) := by
  have ha' : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [mul_pow, ← ofReal_pow, Real.rpow_inv_natCast_pow hr (by omega), ← exp_nat_mul]
  congr 2
  push_cast
  field_simp

theorem arg_polar_le {r θ : ℝ} (hr : 0 ≤ r) (hθ : |θ| ≤ π / a) (ha : 2 ≤ a) :
    (r : ℂ) * exp (θ * I) ∈ closedSector a := by
  rcases hr.eq_or_lt with rfl | hr
  · simp only [closedSector, ofReal_zero, zero_mul, arg_zero, abs_zero, mem_ofPred_eq]
    positivity
  · have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have h : π / a < π := div_lt_self Real.pi_pos (by linarith)
    have h' := abs_le.1 hθ
    rw [closedSector, mem_ofPred_eq, exp_mul_I, arg_mul_cos_add_sin_mul_I hr
      ⟨by linarith, by linarith⟩]
    exact hθ

variable (a) in
/-- **The `a`-th root in the closed sector**, in the upper half for `s ≥ 0` and in the lower half
for `s < 0`. -/
def sectorRoot (s : ℝ) (ζ : ℂ) : ℂ := if 0 ≤ s then upperRoot a ζ else lowerRoot a ζ

theorem sectorRoot_spec (ha : 2 ≤ a) {s : ℝ} {ζ : ℂ} (hu : 0 ≤ s → 0 ≤ ζ.im)
    (hl : s ≤ 0 → ζ.im ≤ 0) : sectorRoot a s ζ ^ a = ζ ∧ sectorRoot a s ζ ∈ closedSector a := by
  have ha' : (0 : ℝ) < a := by positivity
  unfold sectorRoot
  split_ifs with hs
  · obtain ⟨r, φ, hr, h₀, h₁, rfl⟩ := exists_polar_of_im_nonneg (hu hs)
    rw [upperRoot_polar hr h₀ h₁ (by omega)]
    refine ⟨rpow_inv_mul_exp_pow hr (by omega), arg_polar_le (by positivity) ?_ ha⟩
    rw [abs_of_nonneg (by positivity)]
    gcongr
  · obtain ⟨r, φ, hr, h₀, h₁, rfl⟩ := exists_polar_of_im_nonpos (hl (not_le.1 hs).le)
    rw [lowerRoot_polar hr h₀ h₁ (by omega)]
    refine ⟨rpow_inv_mul_exp_pow hr (by omega), arg_polar_le (by positivity) ?_ ha⟩
    rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg h₁ ha'.le), ← neg_div]
    gcongr
    linarith

theorem upperRoot_eq_lowerRoot (ha : 1 ≤ a) {ζ : ℂ} (h₁ : ζ.im = 0) (h₂ : 0 ≤ ζ.re) :
    upperRoot a ζ = lowerRoot a ζ := by
  have e : ζ = (ζ.re : ℂ) * exp ((0 : ℝ) * I) := by
    rw [ofReal_zero, zero_mul, exp_zero, mul_one]
    exact Complex.ext rfl h₁
  rw [e, upperRoot_polar h₂ le_rfl Real.pi_pos.le ha,
    lowerRoot_polar h₂ (by linarith [Real.pi_pos]) le_rfl ha]

theorem continuous_sectorRoot (ha : 1 ≤ a) {X : Type*} [TopologicalSpace X] {s : X → ℝ}
    {ζ : X → ℂ} (hs : Continuous s) (hζ : Continuous ζ) (h₁ : ∀ x, 0 ≤ s x → 0 ≤ (ζ x).im)
    (h₂ : ∀ x, s x ≤ 0 → (ζ x).im ≤ 0) (h₃ : ∀ x, s x = 0 → 0 ≤ (ζ x).re) :
    Continuous fun x => sectorRoot a (s x) (ζ x) := by
  refine continuous_if_le continuous_const hs
    ((continuousOn_upperRoot ha).comp hζ.continuousOn fun x hx => h₁ x hx)
    ((continuousOn_lowerRoot ha).comp hζ.continuousOn fun x hx => h₂ x hx) fun x hx => ?_
  exact upperRoot_eq_lowerRoot ha (le_antisymm (h₂ x hx.ge) (h₁ x hx.le)) (h₃ x hx.symm)

theorem sectorRoot_one (ha : 1 ≤ a) (s : ℝ) : sectorRoot a s 1 = 1 := by
  have e : (1 : ℂ) = ((1 : ℝ) : ℂ) * exp ((0 : ℝ) * I) := by simp
  have h : upperRoot a 1 = 1 := by
    rw [e, upperRoot_polar zero_le_one le_rfl Real.pi_pos.le ha]
    simp
  unfold sectorRoot
  rw [← upperRoot_eq_lowerRoot ha one_im (by simp), h, ite_self]

/-- The real points of the closed sector are nonnegative. -/
theorem arg_eq_zero_of_mem (ha : 2 ≤ a) {z : ℂ} (hz : z ∈ closedSector a) (h : z.im = 0) :
    arg z = 0 := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hlt : π / a < π := div_lt_self Real.pi_pos (by linarith)
  refine arg_eq_zero_iff.2 ⟨?_, h⟩
  by_contra hre
  have h' := arg_eq_pi_iff.2 ⟨not_le.1 hre, h⟩
  have hz' : |arg z| ≤ π / a := hz
  rw [h', abs_of_pos Real.pi_pos] at hz'
  linarith

/-- **The power of a point of the closed sector**: its imaginary part has the sign of the
imaginary part of the point, it is nonnegative for a point on the real axis, and the point is its
`TopComb.sectorRoot`. -/
theorem closedSector_pow (ha : 2 ≤ a) {z : ℂ} (hz : z ∈ closedSector a) :
    (0 ≤ z.im → 0 ≤ (z ^ a).im) ∧ (z.im ≤ 0 → (z ^ a).im ≤ 0) ∧ (z.im = 0 → 0 ≤ (z ^ a).re) ∧
      sectorRoot a z.im (z ^ a) = z := by
  have ha' : (0 : ℝ) < a := by positivity
  have hz' : |arg z| ≤ π / a := hz
  obtain ⟨hl, hu⟩ := abs_le.1 hz'
  have hl' : -π ≤ a * arg z := by
    have := mul_le_mul_of_nonneg_left hl ha'.le
    rwa [mul_neg, mul_div_cancel₀ _ ha'.ne'] at this
  have hu' : a * arg z ≤ π := by
    have := mul_le_mul_of_nonneg_left hu ha'.le
    rwa [mul_div_cancel₀ _ ha'.ne'] at this
  have hr : 0 ≤ ‖z‖ ^ a := by positivity
  have e : z ^ a = ((‖z‖ ^ a : ℝ) : ℂ) * exp ((a * arg z : ℝ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z, mul_pow, ← exp_nat_mul]
    push_cast
    ring_nf
  have hroot : (((‖z‖ ^ a) ^ ((a : ℝ)⁻¹) : ℝ) : ℂ) * exp ((a * arg z / a : ℝ) * I) = z := by
    rw [Real.pow_rpow_inv_natCast (norm_nonneg _) (by omega), mul_div_cancel_left₀ _ ha'.ne',
      norm_mul_exp_arg_mul_I]
  have him : (z ^ a).im = ‖z‖ ^ a * Real.sin (a * arg z) := by
    rw [e, im_ofReal_mul, exp_ofReal_mul_I_im]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · rw [him]
    exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg ha'.le (arg_nonneg_iff.2 h)) hu')
  · rw [him]
    refine mul_nonpos_of_nonneg_of_nonpos hr (Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ hl')
    rcases h.lt_or_eq with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos ha'.le (arg_neg_iff.2 h).le
    · have h0 : arg z = 0 := arg_eq_zero_of_mem ha hz h
      rw [h0, mul_zero]
  · have h0 : arg z = 0 := arg_eq_zero_of_mem ha hz h
    rw [e, h0, mul_zero, ofReal_zero, zero_mul, exp_zero, mul_one, ofReal_re]
    exact hr
  · unfold sectorRoot
    split_ifs with h
    · rw [e, upperRoot_polar hr (mul_nonneg ha'.le (arg_nonneg_iff.2 h)) hu' (by omega), hroot]
    · rw [e, lowerRoot_polar hr hl' (mul_nonpos_of_nonneg_of_nonpos ha'.le
        (arg_neg_iff.2 (not_le.1 h)).le) (by omega), hroot]

end TopComb
