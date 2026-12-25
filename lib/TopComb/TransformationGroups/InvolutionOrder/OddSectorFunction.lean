module

public import TopComb.TransformationGroups.InvolutionOrder.OddSignChanges

/-!
# A function on a sector of the plane

For `p ≥ 3` let `σ_p(w) = min(Im w, -Im(e^{-2πi/p} w))` for `w ∈ ℂ`; it is positive if and only if
`w` lies in the open sector of the arguments between `0` and `2π/p`. For `p = 2` put
`σ_2(w) = Im w`.

* `TopComb.sectorFn`, `TopComb.sectorFn_smul`: the function and its homogeneity;
* `TopComb.pow_of_sectorFn_eq_zero`: if `σ_p(w) = 0`, then `w^p ≥ 0`;
* `TopComb.exists_int_of_sectorFn_pos`: if `w` and `e^{iψ} w` lie in the open sector, then `ψ` is
  nearer than `2π/p` to a multiple of `2π`;
* `TopComb.sectorArm`: the points `x cos (π/p) + i x sin (π/p)` for `x ≥ 0` and their conjugates
  for `x ≤ 0`; their `p`-th powers are `-|x|^p`, and `σ_p` has the sign of `x` at them.
-/

@[expose] public section

noncomputable section

open Set Function

open scoped Real

namespace TopComb

/-- **The function `σ_p`** of a complex number: `σ_p(w) = min(Im w, -Im(e^{-2πi/p} w))` for `p ≠ 2`,
and `σ_2(w) = Im w`. -/
def sectorFn (p : ℕ) (w : ℂ) : ℝ :=
  if p = 2 then w.im else min w.im (w.re * Real.sin (2 * π / p) - w.im * Real.cos (2 * π / p))

theorem sectorFn_two (w : ℂ) : sectorFn 2 w = w.im := ite_eq_left rfl

theorem sectorFn_of_ne {p : ℕ} (hp : p ≠ 2) (w : ℂ) :
    sectorFn p w = min w.im (w.re * Real.sin (2 * π / p) - w.im * Real.cos (2 * π / p)) :=
  ite_eq_right hp

theorem continuous_sectorFn (p : ℕ) : Continuous (sectorFn p) := by
  unfold sectorFn
  split_ifs <;> fun_prop

/-- `σ_p(c w) = c σ_p(w)` for `c ≥ 0`. -/
theorem sectorFn_smul (p : ℕ) {c : ℝ} (hc : 0 ≤ c) (w : ℂ) :
    sectorFn p (c * w) = c * sectorFn p w := by
  by_cases hp : p = 2
  · rw [hp, sectorFn_two, sectorFn_two, Complex.im_ofReal_mul]
  · rw [sectorFn_of_ne hp, sectorFn_of_ne hp, mul_min_of_nonneg _ _ hc, Complex.im_ofReal_mul,
      Complex.re_ofReal_mul]
    congr 1
    ring

theorem two_pi_div_mem {p : ℕ} (hp : 3 ≤ p) : 0 < 2 * π / p ∧ 2 * π / p < π := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hπ := Real.pi_pos
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- **The zeros of `σ_p`**, `p ≥ 2`: if `σ_p(w) = 0`, then `w^p` is a nonnegative real number, and
it is zero only for `w = 0`. -/
theorem pow_of_sectorFn_eq_zero {p : ℕ} (hp : 2 ≤ p) {w : ℂ} (h : sectorFn p w = 0) :
    ∃ r : ℝ, 0 ≤ r ∧ w ^ p = r ∧ (r = 0 → w = 0) := by
  have hreal : ∀ x : ℝ, w = x → 0 ≤ x ^ p → ∃ r : ℝ, 0 ≤ r ∧ w ^ p = r ∧ (r = 0 → w = 0) :=
    fun x hx h0 => ⟨x ^ p, h0, by rw [hx, Complex.ofReal_pow], fun h1 => by
      rw [hx, eq_zero_of_pow_eq_zero h1, Complex.ofReal_zero]⟩
  by_cases hp2 : p = 2
  · subst hp2
    rw [sectorFn_two] at h
    exact hreal w.re (Complex.ext rfl h) (sq_nonneg _)
  obtain ⟨h1, h2⟩ := two_pi_div_mem (p := p) (by omega)
  have hs := Real.sin_pos_of_pos_of_lt_pi h1 h2
  rw [sectorFn_of_ne hp2] at h
  rcases min_choice w.im (w.re * Real.sin (2 * π / p) - w.im * Real.cos (2 * π / p)) with h3 | h3
  · have h4 : w.im = 0 := h3.symm.trans h
    have h5 := h.symm.le.trans (min_le_right _ _)
    rw [h4, zero_mul, sub_zero] at h5
    exact hreal w.re (Complex.ext rfl h4) (pow_nonneg (nonneg_of_mul_nonneg_left h5 hs) p)
  · have h4 := h3.symm.trans h
    have h5 : 0 ≤ w.im := h.symm.le.trans (min_le_left _ _)
    set θ := 2 * π / (p : ℝ) with hθ
    let q : ℝ := w.im / Real.sin θ
    have hw : w = q * Complex.exp (θ * Complex.I) := by
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        change _ = w.im / Real.sin θ * _
        field_simp
        linarith
      · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        change _ = w.im / Real.sin θ * _
        field_simp
    have hpθ : (p : ℂ) * (θ * Complex.I) = 2 * π * Complex.I := by
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [hθ]
      push_cast
      field_simp
    refine ⟨q ^ p, pow_nonneg (div_nonneg h5 hs.le) p, ?_, fun h6 => ?_⟩
    · rw [hw, mul_pow, ← Complex.exp_nat_mul, hpθ, Complex.exp_two_pi_mul_I, mul_one,
        Complex.ofReal_pow]
    · rw [hw, eq_zero_of_pow_eq_zero h6, Complex.ofReal_zero, zero_mul]

/-- **The points with `σ_p > 0`**, `p ≥ 3`, are those with an argument between `0` and `2π/p`. -/
theorem exists_polar_of_sectorFn_pos {p : ℕ} (hp : 3 ≤ p) {w : ℂ} (h : 0 < sectorFn p w) :
    ∃ α : ℝ, 0 < α ∧ α < 2 * π / p ∧ w = ‖w‖ * Complex.exp (α * Complex.I) := by
  rw [sectorFn_of_ne (by omega), lt_min_iff] at h
  obtain ⟨h1, h2⟩ := two_pi_div_mem hp
  have hw : w = ‖w‖ * Complex.exp (w.arg * Complex.I) := (Complex.norm_mul_exp_arg_mul_I w).symm
  have hre : w.re = ‖w‖ * Real.cos w.arg := by
    conv_lhs => rw [hw, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : w.im = ‖w‖ * Real.sin w.arg := by
    conv_lhs => rw [hw, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have h3 : 0 < w.arg := by
    by_contra! h3
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le h3 (Complex.neg_pi_lt_arg w).le
    have h4 := h.1
    rw [him] at h4
    nlinarith [norm_nonneg w]
  refine ⟨w.arg, h3, ?_, hw⟩
  by_contra! h4
  have h5 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := 2 * π / p - w.arg) (by linarith)
    (by linarith [Complex.arg_le_pi w])
  have h6 := h.2
  rw [hre, him, show ‖w‖ * Real.cos w.arg * Real.sin (2 * π / p) -
    ‖w‖ * Real.sin w.arg * Real.cos (2 * π / p) = ‖w‖ * Real.sin (2 * π / p - w.arg) by
      rw [Real.sin_sub]; ring] at h6
  nlinarith [norm_nonneg w]

/-- **Two points of the open sector**: if `σ_p(w) > 0` and `σ_p(e^{iψ} w) > 0`, `p ≥ 3`, then
`|ψ - 2πn| < 2π/p` for an integer `n`. -/
theorem exists_int_of_sectorFn_pos {p : ℕ} (hp : 3 ≤ p) {w : ℂ} (h : 0 < sectorFn p w) {ψ : ℝ}
    (h' : 0 < sectorFn p (Complex.exp (ψ * Complex.I) * w)) :
    ∃ n : ℤ, |ψ - 2 * π * n| < 2 * π / p := by
  obtain ⟨α, h1, h2, h3⟩ := exists_polar_of_sectorFn_pos hp h
  obtain ⟨β, h4, h5, h6⟩ := exists_polar_of_sectorFn_pos hp h'
  have hw : w ≠ 0 := by
    rintro rfl
    rw [sectorFn_of_ne (by omega)] at h
    simp at h
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at h6
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
  have h7 : Complex.exp ((ψ + α - β : ℝ) * Complex.I) = 1 := by
    have h8 : Complex.exp (ψ * Complex.I) * Complex.exp (α * Complex.I) =
        Complex.exp (β * Complex.I) := by
      refine mul_left_cancel₀ hn ?_
      rw [← h6]
      exact (mul_left_comm _ _ _).trans (congrArg _ h3.symm)
    rw [show ((ψ + α - β : ℝ) : ℂ) * Complex.I = ψ * Complex.I + α * Complex.I - β * Complex.I by
      push_cast; ring, Complex.exp_sub, Complex.exp_add, h8, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h7
  have h8 : ψ + α - β = 2 * π * n := by
    have h9 : (n : ℂ) * (2 * π * Complex.I) = ((2 * π * n : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (hn.trans h9))
  exact ⟨n, abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-- **The points** `|x| cos (π/p) + i x sin (π/p)`, that is, `|x| e^{± iπ/p}` with the sign
of `x`. -/
def sectorArm (p : ℕ) (x : ℝ) : ℂ := ⟨|x| * Real.cos (π / p), x * Real.sin (π / p)⟩

theorem continuous_sectorArm (p : ℕ) : Continuous (sectorArm p) := by
  have h : sectorArm p = fun x : ℝ => ((|x| * Real.cos (π / p) : ℝ) : ℂ) +
      ((x * Real.sin (π / p) : ℝ) : ℂ) * Complex.I :=
    funext fun x => (Complex.re_add_im (sectorArm p x)).symm
  rw [h]
  fun_prop

theorem sectorArm_pow {p : ℕ} (hp : p ≠ 0) (x : ℝ) : sectorArm p x ^ p = -(|x| ^ p : ℝ) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rcases le_total 0 x with hx | hx
  · have h : sectorArm p x = |x| * Complex.exp ((π / p : ℝ) * Complex.I) := by
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        rfl
      · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, abs_of_nonneg hx]
        rfl
    rw [h, mul_pow, ← Complex.exp_nat_mul, show (p : ℂ) * ((π / p : ℝ) * Complex.I) =
      π * Complex.I by push_cast; field_simp, Complex.exp_pi_mul_I, Complex.ofReal_pow]
    ring
  · have h : sectorArm p x = |x| * Complex.exp ((-(π / p) : ℝ) * Complex.I) := by
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
        rfl
      · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, abs_of_nonpos hx, Real.sin_neg,
          neg_mul_neg]
        rfl
    rw [h, mul_pow, ← Complex.exp_nat_mul, show (p : ℂ) * ((-(π / p) : ℝ) * Complex.I) =
      -(π * Complex.I) by push_cast; field_simp, Complex.exp_neg, Complex.exp_pi_mul_I,
      Complex.ofReal_pow]
    norm_num

/-- **`σ_p` has the sign of `x`** at the point `|x| e^{± iπ/p}`, `p ≥ 2`. -/
theorem sectorFn_sectorArm {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : x ≠ 0) :
    0 < x * sectorFn p (sectorArm p x) := by
  have hπ := Real.pi_pos
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hs : 0 < Real.sin (π / p) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith)
  have him : (sectorArm p x).im = x * Real.sin (π / p) := rfl
  have h0 : 0 < x * (sectorArm p x).im := by
    rw [him, ← mul_assoc]
    exact mul_pos (mul_self_pos.2 hx) hs
  by_cases hp2 : p = 2
  · rw [hp2] at h0 ⊢
    rwa [sectorFn_two]
  · rw [sectorFn_of_ne hp2]
    rcases lt_or_gt_of_ne hx with h1 | h1
    · refine mul_pos_of_neg_of_neg h1 ((min_le_left _ _).trans_lt ?_)
      rw [him]
      exact mul_neg_of_neg_of_pos h1 hs
    · refine mul_pos h1 (lt_min (pos_of_mul_pos_right h0 h1.le) ?_)
      have h2 : 2 * π / p = π / p + π / p := by ring
      have hre : (sectorArm p x).re = x * Real.cos (π / p) := by
        change |x| * _ = _
        rw [abs_of_pos h1]
      rw [him, hre, show x * Real.cos (π / p) * Real.sin (2 * π / p) -
        x * Real.sin (π / p) * Real.cos (2 * π / p) = x * Real.sin (2 * π / p - π / p) by
          rw [Real.sin_sub]; ring, h2, add_sub_cancel_right]
      exact mul_pos h1 hs

end TopComb
