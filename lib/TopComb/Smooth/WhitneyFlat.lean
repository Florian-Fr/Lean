module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Tactic.Module

/-!
# Functions on the half-space that are flat along the boundary

A function `ψ : ℝ × E → F` is *flat on the half-space* (`TopComb.Whitney.IsFlatHalf`) if it
vanishes for `x < 0` and for every `N` there is a smooth `r_N : ℝ × E → F` with
`ψ(x², y) = (x²)^N r_N(x, y)`. Such a function is smooth on all of `ℝ × E`
(`TopComb.Whitney.IsFlatHalf.contDiff`): its derivative is again flat on the half-space, the
derivative at boundary points being `0` because `ψ(x, y) = O(x²)` there.

This is the gluing step in the proof of Theorem VI.5.1 of G. E. Bredon, *Introduction to Compact
Transformation Groups*: after subtracting a Borel series, the difference between `f` and the
series on `x ≥ 0` extends by `0` to a smooth function on `ℝ × E`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function Asymptotics
open scoped ContDiff

namespace TopComb.Whitney

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Flat on the half-space.** `ψ` vanishes for `x < 0`, and `ψ(x², y) = (x²)^N r_N(x, y)` with
`r_N` smooth, for every `N`. -/
def IsFlatHalf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ψ : ℝ × E → F) : Prop :=
  (∀ p : ℝ × E, p.1 < 0 → ψ p = 0) ∧
    ∀ N : ℕ, ∃ r : ℝ × E → F, ContDiff ℝ ∞ r ∧ ∀ x y, ψ (x ^ 2, y) = (x ^ 2) ^ N • r (x, y)

namespace IsFlatHalf

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : ℝ × E → F}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The values of a flat function through `r_N`: `ψ(x, y) = (max x 0)^N r_N(√x, y)` for
`N ≥ 1`. -/
theorem eq_max {N : ℕ} (hN : N ≠ 0) {r : ℝ × E → F}
    (hr : ∀ x y, ψ (x ^ 2, y) = (x ^ 2) ^ N • r (x, y)) (hψ : ∀ p : ℝ × E, p.1 < 0 → ψ p = 0)
    (p : ℝ × E) : ψ p = (max p.1 0) ^ N • r (√p.1, p.2) := by
  rcases lt_or_ge p.1 0 with h | h
  · rw [hψ p h, max_eq_right h.le, zero_pow hN, zero_smul]
  · have := hr (√p.1) p.2
    rw [Real.sq_sqrt h] at this
    rw [max_eq_left h, ← this]

theorem continuous (hψ : IsFlatHalf ψ) : Continuous ψ := by
  obtain ⟨r, hr, hrr⟩ := hψ.2 1
  have : ψ = fun p => (max p.1 0) ^ 1 • r (√p.1, p.2) :=
    funext (eq_max one_ne_zero hrr hψ.1)
  rw [this]
  exact ((continuous_fst.max continuous_const).pow 1).smul
    (hr.continuous.comp ((Real.continuous_sqrt.comp continuous_fst).prodMk continuous_snd))

theorem eq_zero_of_nonpos (hψ : IsFlatHalf ψ) {p : ℝ × E} (hp : p.1 ≤ 0) : ψ p = 0 := by
  obtain ⟨r, -, hrr⟩ := hψ.2 1
  rw [eq_max one_ne_zero hrr hψ.1 p, max_eq_right hp]
  simp

omit [NormedSpace ℝ E] in
/-- On `x > 0` a flat function is `r₀(√x, y)`. -/
theorem eventuallyEq_of_pos {r : ℝ × E → F}
    (hrr : ∀ x y, ψ (x ^ 2, y) = (x ^ 2) ^ 0 • r (x, y)) {p : ℝ × E} (hp : 0 < p.1) :
    ψ =ᶠ[𝓝 p] fun q => r (√q.1, q.2) := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
  have := hrr (√q.1) q.2
  rw [Real.sq_sqrt (le_of_lt hq), pow_zero, one_smul] at this
  exact this

theorem differentiableAt_of_pos (hψ : IsFlatHalf ψ) {p : ℝ × E} (hp : 0 < p.1) :
    DifferentiableAt ℝ ψ p := by
  obtain ⟨r, hr, hrr⟩ := hψ.2 0
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (eventuallyEq_of_pos hrr hp)
  have hs : DifferentiableAt ℝ (fun q : ℝ × E => ((√q.1, q.2) : ℝ × E)) p :=
    ((Real.hasDerivAt_sqrt hp.ne').differentiableAt.comp p differentiableAt_fst).prodMk
      differentiableAt_snd
  exact (hr.differentiable (by simp) _).comp p hs

/-- **The derivative at a boundary point is `0`.** -/
theorem hasFDerivAt_zero_of_eq_zero (hψ : IsFlatHalf ψ) {p : ℝ × E} (hp : p.1 = 0) :
    HasFDerivAt ψ (0 : ℝ × E →L[ℝ] F) p := by
  obtain ⟨r, hr, hrr⟩ := hψ.2 2
  set ρ : ℝ × E → F := fun q => r (√q.1, q.2)
  have hρ : Continuous ρ :=
    hr.continuous.comp ((Real.continuous_sqrt.comp continuous_fst).prodMk continuous_snd)
  have hψp : ψ p = 0 := hψ.eq_zero_of_nonpos hp.le
  have h1 : (fun q => ψ q) =O[𝓝 p] fun q => ‖q - p‖ ^ 2 := by
    refine IsBigO.of_bound (‖ρ p‖ + 1) ?_
    have hev : ∀ᶠ q in 𝓝 p, ‖ρ q‖ ≤ ‖ρ p‖ + 1 := by
      have := (hρ.norm.tendsto p).eventually (gt_mem_nhds (lt_add_one ‖ρ p‖))
      filter_upwards [this] with q hq using hq.le
    filter_upwards [hev] with q hq
    rw [eq_max two_ne_zero hrr hψ.1 q, norm_smul, norm_pow, Real.norm_eq_abs, norm_pow,
      norm_norm]
    have habs : |max q.1 0| ≤ ‖q - p‖ := by
      calc |max q.1 0| ≤ |q.1| := by
            rcases le_total q.1 0 with h | h
            · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
            · rw [max_eq_left h]
        _ = ‖(q - p).1‖ := by simp [hp, Real.norm_eq_abs]
        _ ≤ ‖q - p‖ := norm_fst_le _
    calc |max q.1 0| ^ 2 * ‖ρ q‖ ≤ ‖q - p‖ ^ 2 * (‖ρ p‖ + 1) := by
          gcongr
      _ = (‖ρ p‖ + 1) * ‖q - p‖ ^ 2 := mul_comm _ _
  have h2 : (fun q : ℝ × E => ‖q - p‖ ^ 2) =o[𝓝 p] fun q => q - p :=
    (isLittleO_norm_pow_id one_lt_two).comp_tendsto
      (by simpa using (tendsto_id (x := 𝓝 p)).sub_const p)
  refine HasFDerivAt.of_isLittleO ?_
  simpa [hψp] using h1.trans_isLittleO h2

/-- The derivative of a flat function: `fderiv ψ` on `x > 0` and `0` elsewhere. -/
def deriv' (ψ : ℝ × E → F) (p : ℝ × E) : ℝ × E →L[ℝ] F :=
  if 0 < p.1 then fderiv ℝ ψ p else 0

theorem hasFDerivAt (hψ : IsFlatHalf ψ) (p : ℝ × E) : HasFDerivAt ψ (deriv' ψ p) p := by
  rcases lt_trichotomy p.1 0 with h | h | h
  · simp only [deriv', show ¬ 0 < p.1 by linarith, ↓reduceIte]
    refine (hasFDerivAt_const (0 : F) p).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with q hq
    exact hψ.1 q hq
  · simp only [deriv', show ¬ 0 < p.1 by linarith, ↓reduceIte]
    exact hψ.hasFDerivAt_zero_of_eq_zero h
  · simp only [deriv', h, ↓reduceIte]
    exact (hψ.differentiableAt_of_pos h).hasFDerivAt

/-- The candidate for `deriv' ψ (x², y) / (x²)^N` built from `r = r_{N+2}`. -/
def derivQuot (N : ℕ) (r : ℝ × E → F) (q : ℝ × E) : ℝ × E →L[ℝ] F :=
  q.1 ^ 2 • (((N : ℝ) + 2) • (ContinuousLinearMap.fst ℝ ℝ E).smulRight (r q) +
    (q.1 / 2) • (fderiv ℝ r q).comp ((ContinuousLinearMap.inl ℝ ℝ E).comp
      (ContinuousLinearMap.fst ℝ ℝ E)) +
    q.1 ^ 2 • (fderiv ℝ r q).comp ((ContinuousLinearMap.inr ℝ ℝ E).comp
      (ContinuousLinearMap.snd ℝ ℝ E)))

theorem contDiff_derivQuot (N : ℕ) {r : ℝ × E → F} (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (derivQuot N r) := by
  have hDr : ContDiff ℝ ∞ (fderiv ℝ r) := hr.fderiv_right (m := ∞) le_rfl
  have hx : ContDiff ℝ ∞ fun q : ℝ × E => q.1 := contDiff_fst
  have h1 : ContDiff ℝ ∞ fun q : ℝ × E =>
      (ContinuousLinearMap.fst ℝ ℝ E).smulRight (r q) := contDiff_const.smulRight hr
  have h2 : ContDiff ℝ ∞ fun q : ℝ × E => (fderiv ℝ r q).comp
      ((ContinuousLinearMap.inl ℝ ℝ E).comp (ContinuousLinearMap.fst ℝ ℝ E)) :=
    hDr.clm_comp contDiff_const
  have h3 : ContDiff ℝ ∞ fun q : ℝ × E => (fderiv ℝ r q).comp
      ((ContinuousLinearMap.inr ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ E)) :=
    hDr.clm_comp contDiff_const
  have h5 := (contDiff_const (c := ((N : ℝ) + 2))).smul h1
  have h6 := (hx.div_const 2).smul h2
  have h7 := (hx.pow 2).smul h3
  exact (hx.pow 2).smul ((h5.add h6).add h7)

/-- **The derivative is flat again.** -/
theorem deriv'_spec (hψ : IsFlatHalf ψ) (N : ℕ) {r : ℝ × E → F} (hr : ContDiff ℝ ∞ r)
    (hrr : ∀ x y, ψ (x ^ 2, y) = (x ^ 2) ^ (N + 2) • r (x, y)) (x : ℝ) (y : E) :
    deriv' ψ (x ^ 2, y) = (x ^ 2) ^ N • derivQuot N r (x, y) := by
  by_cases hx : x = 0
  · subst hx
    simp [deriv', derivQuot]
  have hx2 : 0 < x ^ 2 := by positivity
  simp only [deriv', hx2, ↓reduceIte]
  set q : ℝ × E := (x, y)
  -- the chain rule for `ψ ∘ σ`, `σ(x, y) = (x², y)`
  have hσ : HasFDerivAt (fun q : ℝ × E => ((q.1 ^ 2, q.2) : ℝ × E))
      ((((2 : ℕ) • q.1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ E).prod
        (ContinuousLinearMap.snd ℝ ℝ E)) q :=
    (hasFDerivAt_fst.pow 2).prodMk hasFDerivAt_snd
  have hcomp := (hψ.differentiableAt_of_pos (p := (x ^ 2, y)) hx2).hasFDerivAt.comp q hσ
  have hDr := (hr.differentiable (by simp) q).hasFDerivAt
  have hh : HasFDerivAt (fun q : ℝ × E => (q.1 ^ 2) ^ (N + 2) • r q)
      ((q.1 ^ 2) ^ (N + 2) • fderiv ℝ r q +
        ((((N + 2 : ℕ) • (q.1 ^ 2) ^ (N + 2 - 1)) • (((2 : ℕ) • q.1 ^ (2 - 1)) •
          ContinuousLinearMap.fst ℝ ℝ E))).smulRight (r q)) q :=
    ((hasFDerivAt_fst.pow 2).pow (N + 2)).smul hDr
  have hfun : (ψ ∘ fun q : ℝ × E => ((q.1 ^ 2, q.2) : ℝ × E)) =
      fun q : ℝ × E => (q.1 ^ 2) ^ (N + 2) • r q := by
    funext q; exact hrr q.1 q.2
  rw [hfun] at hcomp
  have hU := hcomp.unique hh
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨b, w⟩ := v
  -- `(b, w) = Dσ (b / (2x), w)`
  set s := b / (2 * x)
  have hb : b = 2 * x * s := by simp only [s]; field_simp
  have hv : ((b, w) : ℝ × E) = ((((2 : ℕ) • q.1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ E).prod
      (ContinuousLinearMap.snd ℝ ℝ E)) (s, w) := by
    simp [q, hb]
  have key := congrArg (fun L : ℝ × E →L[ℝ] F => L (s, w)) hU
  simp only [ContinuousLinearMap.comp_apply] at key
  rw [hv, key]
  have hlin : fderiv ℝ r (x, y) (s, w) =
      s • fderiv ℝ r (x, y) (1, 0) + fderiv ℝ r (x, y) (0, w) := by
    rw [← ContinuousLinearMap.map_smul, ← ContinuousLinearMap.map_add]; simp
  have hlin2 : fderiv ℝ r (x, y) (2 * x * s, 0) = (2 * x * s) • fderiv ℝ r (x, y) (1, 0) := by
    rw [← ContinuousLinearMap.map_smul]; simp
  have e1 : N + 2 - 1 = N + 1 := by omega
  have e2 : (2 : ℕ) - 1 = 1 := rfl
  simp only [derivQuot, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.prod_apply, e1, e2, pow_one, nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_add,
    smul_eq_mul, q]
  rw [hlin, hlin2]
  module

theorem deriv'_isFlatHalf (hψ : IsFlatHalf ψ) : IsFlatHalf (deriv' ψ) := by
  refine ⟨fun p hp => by simp [deriv', show ¬ 0 < p.1 by linarith], fun N => ?_⟩
  obtain ⟨r, hr, hrr⟩ := hψ.2 (N + 2)
  exact ⟨derivQuot N r, contDiff_derivQuot N hr, hψ.deriv'_spec N hr hrr⟩

end IsFlatHalf

/-- Smoothness of flat functions, valued in a universe containing that of `E`. -/
theorem IsFlatHalf.contDiff_nat (n : ℕ) :
    ∀ {G : Type max u v} [NormedAddCommGroup G] [NormedSpace ℝ G] {ψ : ℝ × E → G},
      IsFlatHalf ψ → ContDiff ℝ n ψ := by
  induction n with
  | zero => intro G _ _ ψ hψ; exact contDiff_zero.2 hψ.continuous
  | succ n ih =>
    intro G _ _ ψ hψ
    exact contDiff_succ_iff_hasFDerivAt.2
      ⟨IsFlatHalf.deriv' ψ, ih hψ.deriv'_isFlatHalf, hψ.hasFDerivAt⟩

/-- **Flat functions are smooth.** A function on `ℝ × E` that vanishes for `x < 0` and with
`ψ(x², y) = (x²)^N r_N(x, y)`, `r_N` smooth, for every `N`, is smooth. -/
theorem IsFlatHalf.contDiff {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : ℝ × E → F} (hψ : IsFlatHalf ψ) : ContDiff ℝ ∞ ψ := by
  let e : ULift.{u} F ≃L[ℝ] F := ContinuousLinearEquiv.ulift
  have hψ' : IsFlatHalf (e.symm ∘ ψ) := by
    refine ⟨fun p hp => by simp [hψ.1 p hp], fun N => ?_⟩
    obtain ⟨r, hr, hrr⟩ := hψ.2 N
    exact ⟨e.symm ∘ r, e.symm.contDiff.comp hr, fun x y => by simp [hrr x y]⟩
  have h : ContDiff ℝ ∞ (e.symm ∘ ψ) :=
    contDiff_infty.2 fun n => IsFlatHalf.contDiff_nat.{u, max u v} n hψ'
  have := e.contDiff.comp h
  simpa [Function.comp_def] using this

end TopComb.Whitney
