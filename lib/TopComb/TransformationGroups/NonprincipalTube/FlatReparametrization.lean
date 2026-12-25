module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.PolynomialExp

/-!
# Curves with exponentially decaying derivatives

Let `c : (-∞, s₁) → V` be a smooth curve such that `c(s) - p` and all derivatives of `c` are
`O(exp(αs))` for `s → -∞`, with `α > 0`. In the parameter `t` with `s = 1 - 1/t` the curve extends
smoothly to `t ≤ 0` by the constant `p` (`contDiffOn_flatCurve`).
-/

@[expose] public section

noncomputable section

open Set Topology Filter Polynomial
open scoped ContDiff

namespace TopComb.NonprincipalTube

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The curve `c` in the parameter `t` with `s = 1 - 1/t`, extended by the constant `p`. -/
def flatCurve (c : ℝ → V) (p : V) (t : ℝ) : V := if t ≤ 0 then p else c (1 - t⁻¹)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem flatCurve_of_nonpos {c : ℝ → V} {p : V} {t : ℝ} (ht : t ≤ 0) : flatCurve c p t = p :=
  ite_eq_left ht

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem flatCurve_of_pos {c : ℝ → V} {p : V} {t : ℝ} (ht : 0 < t) :
    flatCurve c p t = c (1 - t⁻¹) := ite_eq_right ht.not_ge

/-- The terms in the derivatives of `flatCurve`. -/
def flatTerm (D : ℕ → ℝ → V) (q : ℝ[X]) (j : ℕ) (t : ℝ) : V :=
  if t ≤ 0 then 0 else q.eval t⁻¹ • D j (1 - t⁻¹)

theorem tendsto_eval_mul_exp {α : ℝ} (hα : 0 < α) (q : ℝ[X]) :
    Tendsto (fun x => |q.eval x| * Real.exp (α * (1 - x))) atTop (𝓝 0) := by
  have h1 := (q.comp (C α⁻¹ * X)).tendsto_div_exp_atTop
  have h2 : Tendsto (fun x : ℝ => α * x) atTop atTop := tendsto_id.const_mul_atTop hα
  have h3 := ((h1.comp h2).abs.mul_const (Real.exp α))
  rw [abs_zero, zero_mul] at h3
  refine h3.congr fun x => ?_
  have h4 : α⁻¹ * (α * x) = x := by field_simp
  simp only [Function.comp_apply, eval_comp, eval_mul, eval_C, eval_X, h4, abs_div, Real.abs_exp]
  rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.exp_sub]
  congr 2
  ring

variable {D : ℕ → ℝ → V} {α t₁ : ℝ}

theorem tendsto_flatTerm (hα : 0 < α) {j : ℕ} {B : ℝ}
    (hB : ∀ s ≤ 0, ‖D j s‖ ≤ B * Real.exp (α * s)) (q : ℝ[X]) :
    Tendsto (flatTerm D q j) (𝓝 0) (𝓝 0) := by
  rw [← nhdsLE_sup_nhdsGT, tendsto_sup]
  constructor
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ite_eq_left ht).symm
  · have h1 := ((tendsto_eval_mul_exp hα q).comp tendsto_inv_nhdsGT_zero).mul_const B
    rw [zero_mul] at h1
    refine squeeze_zero_norm' ?_ h1
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := (gt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, h2] with t ht ht1
    have h3 : 1 - t⁻¹ ≤ 0 := sub_nonpos.mpr ((one_le_inv₀ ht).mpr ht1.le)
    rw [flatTerm, ite_eq_right (not_le.mpr ht), norm_smul, Real.norm_eq_abs, Function.comp_apply,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hB _ h3).trans_eq (mul_comm _ _)) (abs_nonneg _)

theorem hasDerivAt_flatTerm (hα : 0 < α)
    (hD : ∀ j t, 0 < t → t < t₁ → HasDerivAt (D j) (D (j + 1) (1 - t⁻¹)) (1 - t⁻¹))
    (hB : ∀ j, ∃ B, ∀ s ≤ 0, ‖D j s‖ ≤ B * Real.exp (α * s)) (q : ℝ[X]) (j : ℕ) {t : ℝ}
    (ht : t < t₁) :
    HasDerivAt (flatTerm D q j)
      (flatTerm D (-(X ^ 2 * derivative q)) j t + flatTerm D (X ^ 2 * q) (j + 1) t) t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · have h1 : flatTerm D q j =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with u hu using ite_eq_left (le_of_lt hu)
    rw [flatTerm, flatTerm, ite_eq_left h.le, ite_eq_left h.le, add_zero]
    exact (hasDerivAt_const t (0 : V)).congr_of_eventuallyEq h1
  · obtain ⟨B, hB⟩ := hB j
    rw [flatTerm, flatTerm, ite_eq_left le_rfl, ite_eq_left le_rfl, add_zero,
      hasDerivAt_iff_tendsto_slope]
    refine ((tendsto_flatTerm hα hB (X * q)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [slope_def_module, sub_zero, flatTerm, flatTerm, flatTerm, ite_eq_left le_rfl, sub_zero]
    split_ifs
    · rw [smul_zero]
    · rw [eval_mul, eval_X, mul_smul]
  · have h0 := h.ne'
    have h1 : flatTerm D q j =ᶠ[𝓝 t] fun u => q.eval u⁻¹ • D j (1 - u⁻¹) := by
      filter_upwards [lt_mem_nhds h] with u hu using ite_eq_right (not_le.mpr hu)
    have h2 : HasDerivAt (fun u : ℝ => u⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv h0
    have h3 : HasDerivAt (fun u : ℝ => 1 - u⁻¹) (t ^ 2)⁻¹ t := by
      simpa using h2.const_sub 1
    have h4 := (q.hasDerivAt t⁻¹).comp t h2
    have h5 := (hD j t h ht).scomp t h3
    rw [flatTerm, flatTerm, ite_eq_right h.not_ge, ite_eq_right h.not_ge]
    refine ((h4.smul h5).congr_of_eventuallyEq h1).congr_deriv ?_
    simp only [Function.comp_apply, eval_neg, eval_mul, eval_pow, eval_X, smul_smul, inv_pow]
    rw [add_comm]
    congr 2 <;> ring

theorem contDiffOn_flatTerm (hα : 0 < α)
    (hD : ∀ j t, 0 < t → t < t₁ → HasDerivAt (D j) (D (j + 1) (1 - t⁻¹)) (1 - t⁻¹))
    (hB : ∀ j, ∃ B, ∀ s ≤ 0, ‖D j s‖ ≤ B * Real.exp (α * s)) (n : ℕ) :
    ∀ (q : ℝ[X]) (j : ℕ), ContDiffOn ℝ n (flatTerm D q j) (Iio t₁) := by
  have hder := fun q j t (ht : t ∈ Iio t₁) => hasDerivAt_flatTerm hα hD hB q j ht
  induction n with
  | zero =>
    intro q j
    exact contDiffOn_zero.mpr fun t ht => (hder q j t ht).continuousAt.continuousWithinAt
  | succ n ih =>
    intro q j
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 by push_cast; rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
    refine ⟨fun t ht => (hder q j t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ((ih _ _).add (ih _ _)).congr fun t ht => (hder q j t ht).deriv

/-- **Smooth extension of an exponentially convergent curve.** If the curve and all its
derivatives converge exponentially for `s → -∞`, it is smooth in the parameter `t` with
`s = 1 - 1/t`, also at `t = 0`. -/
theorem contDiffOn_flatCurve {c : ℝ → V} {p : V} (hα : 0 < α)
    (h0 : ∀ s, D 0 s = c s)
    (hD : ∀ j t, 0 < t → t < t₁ → HasDerivAt (D j) (D (j + 1) (1 - t⁻¹)) (1 - t⁻¹))
    (hB : ∀ j, 1 ≤ j → ∃ B, ∀ s ≤ 0, ‖D j s‖ ≤ B * Real.exp (α * s))
    (hp : ∃ B, ∀ s ≤ 0, ‖c s - p‖ ≤ B * Real.exp (α * s)) :
    ContDiffOn ℝ ∞ (flatCurve c p) (Iio t₁) := by
  let D' : ℕ → ℝ → V := fun j s => if j = 0 then c s - p else D j s
  have hD0 (s) : D' 0 s = c s - p := ite_eq_left rfl
  have hDj (j s) : D' (j + 1) s = D (j + 1) s := ite_eq_right (Nat.succ_ne_zero j)
  have hD' : ∀ j t, 0 < t → t < t₁ → HasDerivAt (D' j) (D' (j + 1) (1 - t⁻¹)) (1 - t⁻¹) := by
    intro j t ht ht'
    rw [hDj]
    cases j with
    | zero =>
      have h1 := (hD 0 t ht ht').sub_const p
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [hD0, h0]
    | succ j => exact (hD (j + 1) t ht ht').congr_of_eventuallyEq (Eventually.of_forall (hDj j))
  have hB' : ∀ j, ∃ B, ∀ s ≤ 0, ‖D' j s‖ ≤ B * Real.exp (α * s) := by
    intro j
    cases j with
    | zero => simpa only [hD0] using hp
    | succ j => simpa only [hDj] using hB (j + 1) (by omega)
  have h1 : flatCurve c p = fun t => p + flatTerm D' 1 0 t := by
    funext t
    unfold flatCurve flatTerm
    split_ifs
    · rw [add_zero]
    · rw [eval_one, one_smul, hD0, add_sub_cancel]
  rw [h1, contDiffOn_infty]
  exact fun n => contDiffOn_const.add (contDiffOn_flatTerm hα hD' hB' n 1 0)

end TopComb.NonprincipalTube
