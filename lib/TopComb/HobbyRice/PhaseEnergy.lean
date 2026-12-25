module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth phases that annihilate a function have no bounded energy for `p > 1`

Every `f ∈ L¹([0,1]; ℂ)` has a smooth real phase `θ` with `∫₀¹ f e^{iθ} = 0`, and for `p = 1` the
seminorm `∫₀¹ |θ'|ᵖ` can be bounded independently of `f`
(`NonlinearLL.exists_real_phase_w11_le` in the package of arXiv:1906.04417). For `p > 1` there is no
bound in terms of a norm of `f`: V. Rutherfoord, *On the Lazarev–Lieb extension of the Hobby–Rice
theorem*, arXiv:1212.5759, Theorem 8.

* `TopComb.HobbyRice.annihilatorEnergy p f`: the infimum `ρ(f)` of `∫₀¹ |θ'|ᵖ` over the smooth
  phases `θ` with `∫₀¹ f e^{iθ} = 0`;
* `TopComb.HobbyRice.shrink n f`: the function `Υₙ f`, `t ↦ f (2ⁿ t)` on `[0, 2⁻ⁿ]` and `0`
  elsewhere;
* `TopComb.HobbyRice.le_annihilatorEnergy_shrink`: `ρ(Υₙ f) ≥ 2^{n(p-1)} ρ(f)`;
* `TopComb.HobbyRice.exists_norm_eq_lt_annihilatorEnergy`: Theorem 8, for a positively homogeneous
  `N` with values in `[0, ∞]`;
* `TopComb.HobbyRice.exists_l1Norm_eq_lt_annihilatorEnergy`: the case of the `L¹` norm;
* `TopComb.HobbyRice.norm_derivWithin_exp_phase`: `|(e^{iθ})'| = |θ'|`, so that these are statements
  about the multiplier `e^{iθ}`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory intervalIntegral
open scoped ENNReal ContDiff

namespace TopComb.HobbyRice

/-- The energy `∫₀¹ |θ'|ᵖ` of a phase. -/
def phaseEnergy (p : ℝ) (θ : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, |derivWithin θ (Icc 0 1) t| ^ p

/-- The quantity `ρ(f)` of arXiv:1212.5759: the infimum of the energies `∫₀¹ |θ'|ᵖ` of the smooth
real phases `θ` on `[0,1]` with `∫₀¹ f e^{iθ} = 0`. -/
def annihilatorEnergy (p : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ⨅ (θ : ℝ → ℝ) (_ : ContDiffOn ℝ ∞ θ (Icc 0 1))
    (_ : ∫ t in (0 : ℝ)..1, f t * Complex.exp ((θ t : ℂ) * Complex.I) = 0),
    ENNReal.ofReal (phaseEnergy p θ)

/-- The function `Υₙ f` of arXiv:1212.5759: `f (2ⁿ t)` for `0 ≤ t ≤ 2⁻ⁿ` and `0` elsewhere. -/
def shrink (n : ℕ) (f : ℝ → ℂ) : ℝ → ℂ :=
  (Icc 0 ((2 : ℝ) ^ n)⁻¹).indicator fun t => f (2 ^ n * t)

theorem phaseEnergy_nonneg (p : ℝ) (θ : ℝ → ℝ) : 0 ≤ phaseEnergy p θ :=
  integral_nonneg zero_le_one fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

theorem continuousOn_energy {p : ℝ} (hp : 0 ≤ p) {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ (Icc 0 1)) :
    ContinuousOn (fun t => |derivWithin θ (Icc 0 1) t| ^ p) (Icc 0 1) :=
  (hθ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)).abs.rpow_const
    fun _ _ => Or.inr hp

/-- `|(e^{iθ})'| = |θ'|`. -/
theorem norm_derivWithin_exp_phase {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖derivWithin (fun t => Complex.exp ((θ t : ℂ) * Complex.I)) (Icc 0 1) t‖ =
      |derivWithin θ (Icc 0 1) t| := by
  have h := (hθ.differentiableOn (by simp) t ht).hasDerivWithinAt
  have h' := (h.ofReal_comp.mul_const Complex.I).cexp
  rw [h'.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht), norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

theorem integral_shrink (n : ℕ) (f : ℝ → ℂ) (g : ℝ → ℂ) :
    ∫ t in (0 : ℝ)..1, shrink n f t * g t =
      ((2 : ℝ) ^ n)⁻¹ • ∫ t in (0 : ℝ)..1, f t * g (t / 2 ^ n) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have h3 : ∫ t in (0 : ℝ)..1, shrink n f t * g t =
      ∫ t in (0 : ℝ)..((2 : ℝ) ^ n)⁻¹, f (2 ^ n * t) * g t := by
    rw [integral_of_le zero_le_one, integral_of_le (inv_nonneg.mpr h2.le),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    have : (fun t => shrink n f t * g t) =
        (Icc 0 ((2 : ℝ) ^ n)⁻¹).indicator fun t => f (2 ^ n * t) * g t := by
      ext t
      by_cases ht : t ∈ Icc 0 ((2 : ℝ) ^ n)⁻¹ <;> simp [shrink, ht]
    rw [this, setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right (Icc_subset_Icc_right h1)]
  have h4 := integral_comp_div (a := (0 : ℝ)) (b := 1) (c := 2 ^ n)
    (fun s => f (2 ^ n * s) * g s) h2.ne'
  have h5 : ∫ t in (0 : ℝ)..1, f t * g (t / 2 ^ n) =
      ∫ t in (0 : ℝ)..1, f (2 ^ n * (t / 2 ^ n)) * g (t / 2 ^ n) :=
    integral_congr fun t _ => by simp only [mul_div_cancel₀ t h2.ne']
  rw [h3, h5, h4, smul_smul, inv_mul_cancel₀ h2.ne', one_smul, zero_div, one_div]

/-- The energy of the stretched phase `t ↦ θ (t / 2ⁿ)`. -/
theorem phaseEnergy_comp_div {p : ℝ} (hp : 0 ≤ p) (n : ℕ) {θ : ℝ → ℝ}
    (hθ : ContDiffOn ℝ ∞ θ (Icc 0 1)) :
    ((2 : ℝ) ^ n) ^ (p - 1) * phaseEnergy p (fun t => θ (t / 2 ^ n)) ≤ phaseEnergy p θ := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, derivWithin (fun t => θ (t / 2 ^ n)) (Icc 0 1) t =
      ((2 : ℝ) ^ n)⁻¹ * derivWithin θ (Icc 0 1) (t / 2 ^ n) := by
    intro t ht
    have hs : t / 2 ^ n ∈ Ioo (0 : ℝ) 1 := ⟨by have := ht.1; positivity, by
      rw [div_lt_one h2]
      exact ht.2.trans_le (one_le_pow₀ one_le_two)⟩
    have hN : Icc (0 : ℝ) 1 ∈ nhds (t / 2 ^ n) := Icc_mem_nhds hs.1 hs.2
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), derivWithin_of_mem_nhds hN]
    have hθ' := ((hθ.differentiableOn (by simp) _ (Ioo_subset_Icc_self hs)).differentiableAt
      hN).hasDerivAt
    have h : HasDerivAt (fun t => θ (t / 2 ^ n)) (deriv θ (t / 2 ^ n) * (1 / 2 ^ n)) t :=
      HasDerivAt.comp (h₂ := θ) t hθ' ((hasDerivAt_id t).div_const (2 ^ n))
    rw [one_div, mul_comm] at h
    exact h.deriv
  have he : phaseEnergy p (fun t => θ (t / 2 ^ n)) =
      ((2 : ℝ) ^ n)⁻¹ ^ p * (2 ^ n * ∫ s in (0 : ℝ)..((2 : ℝ) ^ n)⁻¹,
        |derivWithin θ (Icc 0 1) s| ^ p) := by
    have h4 := integral_comp_div (a := (0 : ℝ)) (b := 1) (c := 2 ^ n)
      (fun s => |derivWithin θ (Icc 0 1) s| ^ p) h2.ne'
    rw [zero_div, one_div, smul_eq_mul] at h4
    rw [← h4, ← intervalIntegral.integral_const_mul, phaseEnergy, integral_of_le zero_le_one,
      integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [hd t ht, abs_mul, abs_of_pos (inv_pos.mpr h2),
      Real.mul_rpow (inv_nonneg.mpr h2.le) (abs_nonneg _)]
  have hle : ∫ s in (0 : ℝ)..((2 : ℝ) ^ n)⁻¹, |derivWithin θ (Icc 0 1) s| ^ p ≤
      phaseEnergy p θ :=
    integral_mono_interval le_rfl (inv_nonneg.mpr h2.le) h1
      (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      ((continuousOn_energy hp hθ).intervalIntegrable_of_Icc zero_le_one)
  have hc : ((2 : ℝ) ^ n) ^ (p - 1) * (((2 : ℝ) ^ n)⁻¹ ^ p * 2 ^ n) = 1 := by
    rw [Real.inv_rpow h2.le, Real.rpow_sub_one h2.ne']
    have := (Real.rpow_pos_of_pos h2 p).ne'
    field_simp
  calc _ = (((2 : ℝ) ^ n) ^ (p - 1) * (((2 : ℝ) ^ n)⁻¹ ^ p * 2 ^ n)) *
        ∫ s in (0 : ℝ)..((2 : ℝ) ^ n)⁻¹, |derivWithin θ (Icc 0 1) s| ^ p := by rw [he]; ring
    _ ≤ _ := by rw [hc, one_mul]; exact hle

/-- The scaling inequality `ρ(Υₙ f) ≥ 2^{n(p-1)} ρ(f)` of arXiv:1212.5759. -/
theorem le_annihilatorEnergy_shrink {p : ℝ} (hp : 0 ≤ p) (n : ℕ) (f : ℝ → ℂ) :
    ENNReal.ofReal (((2 : ℝ) ^ n) ^ (p - 1)) * annihilatorEnergy p f ≤
      annihilatorEnergy p (shrink n f) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  refine le_iInf fun θ => le_iInf fun hθ => le_iInf fun h0 => ?_
  have hs : ContDiffOn ℝ ∞ (fun t => θ (t / 2 ^ n)) (Icc 0 1) :=
    hθ.comp (contDiff_id.div_const _).contDiffOn fun t ht => ⟨by have := ht.1; positivity, by
      change t / 2 ^ n ≤ 1
      rw [div_le_one h2]
      exact ht.2.trans (one_le_pow₀ one_le_two)⟩
  have hz : ∫ t in (0 : ℝ)..1, f t * Complex.exp ((θ (t / 2 ^ n) : ℂ) * Complex.I) = 0 := by
    rw [integral_shrink n f fun t => Complex.exp ((θ t : ℂ) * Complex.I)] at h0
    exact (smul_eq_zero.mp h0).resolve_left (inv_ne_zero h2.ne')
  calc _ ≤ ENNReal.ofReal (((2 : ℝ) ^ n) ^ (p - 1)) *
        ENNReal.ofReal (phaseEnergy p fun t => θ (t / 2 ^ n)) := by
        gcongr
        exact iInf_le_of_le _ (iInf_le_of_le hs (iInf_le _ hz))
    _ = ENNReal.ofReal (((2 : ℝ) ^ n) ^ (p - 1) * phaseEnergy p fun t => θ (t / 2 ^ n)) :=
        (ENNReal.ofReal_mul (Real.rpow_nonneg h2.le _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (phaseEnergy_comp_div hp n hθ)

theorem annihilatorEnergy_const_mul (p : ℝ) {c : ℂ} (hc : c ≠ 0) (f : ℝ → ℂ) :
    annihilatorEnergy p (fun t => c * f t) = annihilatorEnergy p f := by
  have (θ : ℝ → ℝ) : ∫ t in (0 : ℝ)..1, c * f t * Complex.exp ((θ t : ℂ) * Complex.I) = 0 ↔
      ∫ t in (0 : ℝ)..1, f t * Complex.exp ((θ t : ℂ) * Complex.I) = 0 := by
    simp only [mul_assoc, intervalIntegral.integral_const_mul, mul_eq_zero, hc, false_or]
  simp only [annihilatorEnergy, this]

theorem intervalIntegrable_shrink (n : ℕ) {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (shrink n f) volume 0 1 := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one, shrink, IntegrableOn,
    integrable_indicator_iff measurableSet_Icc, IntegrableOn, Measure.restrict_restrict
      measurableSet_Icc, inter_eq_self_of_subset_left (Icc_subset_Icc_right h1)]
  have h := hf.comp_mul_left (c := 2 ^ n)
  rw [zero_div, one_div, intervalIntegrable_iff_integrableOn_Icc_of_le (inv_nonneg.mpr h2.le)] at h
  exact h

/-- **Theorem 8** of V. Rutherfoord, *On the Lazarev–Lieb extension of the Hobby–Rice theorem*,
arXiv:1212.5759. Let `p > 1`, and let `N` be a norm, or any positively homogeneous function with
values in `[0, ∞]`, such that some `f ∈ L¹([0,1]; ℂ)` has `0 < N (Υₙ f) < ∞` for all `n ≥ 1` and
`ρ(f) > 0`. Then for all `l, K > 0` there is `g ∈ L¹([0,1]; ℂ)` with `N g = l` and `ρ(g) > K`: the
energy `∫₀¹ |θ'|ᵖ` of the smooth phases with `∫₀¹ g e^{iθ} = 0` has no bound in terms of `N g`. -/
theorem exists_norm_eq_lt_annihilatorEnergy {p : ℝ} (hp : 1 < p) (N : (ℝ → ℂ) → ℝ≥0∞)
    (hN : ∀ (c : ℝ) (g : ℝ → ℂ), 0 < c → N (fun t => (c : ℂ) * g t) = ENNReal.ofReal c * N g)
    {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1)
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < N (shrink n f)) (hfin : ∀ n : ℕ, 1 ≤ n → N (shrink n f) < ⊤)
    (hρ : 0 < annihilatorEnergy p f) {l : ℝ} (hl : 0 < l) (K : ℝ) :
    ∃ g : ℝ → ℂ, IntervalIntegrable g volume 0 1 ∧ N g = ENNReal.ofReal l ∧
      ENNReal.ofReal K < annihilatorEnergy p g := by
  obtain ⟨n, hn1, hn⟩ : ∃ n : ℕ, 1 ≤ n ∧
      ENNReal.ofReal K < ENNReal.ofReal (((2 : ℝ) ^ n) ^ (p - 1)) * annihilatorEnergy p f := by
    obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hρ
    have hr0' : 0 < r := ENNReal.ofReal_pos.mp hr.1
    have ht : Filter.Tendsto (fun n : ℕ => ((2 : ℝ) ^ n) ^ (p - 1) * r) Filter.atTop
        Filter.atTop :=
      ((tendsto_rpow_atTop (sub_pos.mpr hp)).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).atTop_mul_const hr0'
    obtain ⟨n, hn1, hn⟩ := ((Filter.eventually_ge_atTop 1).and
      (ht.eventually_gt_atTop (max K 0))).exists
    refine ⟨n, hn1, ?_⟩
    calc ENNReal.ofReal K < ENNReal.ofReal (((2 : ℝ) ^ n) ^ (p - 1) * r) :=
          (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (le_max_right _ _) hn)).mpr
            (lt_of_le_of_lt (le_max_left _ _) hn)
      _ = _ := ENNReal.ofReal_mul (by positivity)
      _ ≤ _ := by gcongr; exact hr.2.le
  have h0 := (hpos n hn1).ne'
  have h1 := (hfin n hn1).ne
  have ha : 0 < (N (shrink n f)).toReal := ENNReal.toReal_pos h0 h1
  have hc : 0 < l / (N (shrink n f)).toReal := div_pos hl ha
  refine ⟨fun t => ((l / (N (shrink n f)).toReal : ℝ) : ℂ) * shrink n f t,
    (intervalIntegrable_shrink n hf).const_mul _, ?_, ?_⟩
  · rw [hN _ _ hc]
    nth_rw 2 [← ENNReal.ofReal_toReal h1]
    rw [← ENNReal.ofReal_mul hc.le, div_mul_cancel₀ _ ha.ne']
  · rw [annihilatorEnergy_const_mul p (Complex.ofReal_ne_zero.mpr hc.ne')]
    exact hn.trans_le (le_annihilatorEnergy_shrink (by linarith) n f)

/-! ### The `L¹` norm -/

/-- A smooth phase with `∫₀¹ e^{iθ} = 0` has energy at least `1`. -/
theorem one_le_phaseEnergy {p : ℝ} (hp : 1 ≤ p) {θ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ (Icc 0 1))
    (h0 : ∫ t in (0 : ℝ)..1, Complex.exp ((θ t : ℂ) * Complex.I) = 0) : 1 ≤ phaseEnergy p θ := by
  have hcd := hθ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
  have hint : IntervalIntegrable (fun t => |derivWithin θ (Icc 0 1) t|) volume 0 1 :=
    hcd.abs.intervalIntegrable_of_Icc zero_le_one
  have h1 : 1 ≤ ∫ t in (0 : ℝ)..1, |derivWithin θ (Icc 0 1) t| := by
    by_contra hlt
    have hvar : ∀ t ∈ Icc (0 : ℝ) 1, |θ t - θ 0| ≤ 1 := by
      intro t ht
      have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
      have hF : ∫ s in (0 : ℝ)..t, derivWithin θ (Icc 0 1) s = θ t - θ 0 := by
        refine integral_eq_sub_of_hasDeriv_right_of_le ht.1 (hθ.continuousOn.mono hsub)
          (fun s hs => ?_) ((hcd.mono hsub).intervalIntegrable_of_Icc ht.1)
        have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le ht.2⟩
        have h := (hθ.differentiableOn (by simp) s (Ioo_subset_Icc_self hs')).hasDerivWithinAt
        exact (h.hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)).hasDerivWithinAt
      rw [← hF]
      refine (abs_integral_le_integral_abs ht.1).trans ((integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun _ => abs_nonneg _) hint).trans (not_le.mp hlt).le)
    have hz : ∫ t in (0 : ℝ)..1, Complex.exp (((θ t - θ 0 : ℝ) : ℂ) * Complex.I) = 0 := by
      have : (fun t => Complex.exp (((θ t - θ 0 : ℝ) : ℂ) * Complex.I)) = fun t =>
          Complex.exp (-(θ 0 : ℂ) * Complex.I) * Complex.exp ((θ t : ℂ) * Complex.I) := by
        ext t
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [this, intervalIntegral.integral_const_mul, h0, mul_zero]
    have hc : ContinuousOn (fun t => θ t - θ 0) (Icc 0 1) := hθ.continuousOn.sub continuousOn_const
    have hcc : ContinuousOn (fun t => Complex.exp (((θ t - θ 0 : ℝ) : ℂ) * Complex.I))
        (Icc 0 1) :=
      ((Complex.continuous_ofReal.comp_continuousOn hc).mul continuousOn_const).cexp
    have hci := hcc.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hre := Complex.reCLM.intervalIntegral_comp_comm hci
    rw [hz, map_zero] at hre
    have hcos : Real.cos 1 ≤ ∫ t in (0 : ℝ)..1,
        Complex.reCLM (Complex.exp (((θ t - θ 0 : ℝ) : ℂ) * Complex.I)) := by
      have hm := integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1) zero_le_one
        (intervalIntegrable_const (c := Real.cos 1))
        ((Complex.reCLM.continuous.comp_continuousOn hcc).intervalIntegrable_of_Icc zero_le_one)
        (fun t ht => by
          rw [Function.comp_apply, Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re,
            ← Real.cos_abs (θ t - θ 0)]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
            (by linarith [Real.two_le_pi]) (hvar t ht))
      simpa using hm
    rw [hre] at hcos
    exact absurd Real.cos_one_pos (not_lt.mpr hcos)
  have hb : ∫ t in (0 : ℝ)..1, (1 + p * (|derivWithin θ (Icc 0 1) t| - 1)) ≤ phaseEnergy p θ := by
    refine integral_mono_on zero_le_one
      ((intervalIntegrable_const).add ((hint.sub intervalIntegrable_const).const_mul p))
      ((continuousOn_energy (by linarith) hθ).intervalIntegrable_of_Icc zero_le_one) fun t _ => ?_
    have := one_add_mul_self_le_rpow_one_add (s := |derivWithin θ (Icc 0 1) t| - 1)
      (by linarith [abs_nonneg (derivWithin θ (Icc 0 1) t)]) hp
    rwa [add_sub_cancel] at this
  rw [integral_add intervalIntegrable_const ((hint.sub intervalIntegrable_const).const_mul p),
    intervalIntegral.integral_const_mul, integral_sub hint intervalIntegrable_const] at hb
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hb
  nlinarith

/-- For `p > 1` the energy `∫₀¹ |θ'|ᵖ = ∫₀¹ |(e^{iθ})'|ᵖ` of the smooth phases with
`∫₀¹ g e^{iθ} = 0` has no bound in terms of the `L¹` norm of `g`: the `L¹` case of Theorem 8 of
arXiv:1212.5759. -/
theorem exists_l1Norm_eq_lt_annihilatorEnergy {p : ℝ} (hp : 1 < p) {l : ℝ} (hl : 0 < l) (K : ℝ) :
    ∃ g : ℝ → ℂ, IntervalIntegrable g volume 0 1 ∧
      ∫⁻ t in Icc (0 : ℝ) 1, ‖g t‖ₑ = ENNReal.ofReal l ∧
      ENNReal.ofReal K < annihilatorEnergy p g := by
  have hN (n : ℕ) : ∫⁻ t in Icc (0 : ℝ) 1, ‖shrink n (fun _ => 1) t‖ₑ =
      ENNReal.ofReal ((2 : ℝ) ^ n)⁻¹ := by
    have h1 : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have : (fun t => ‖shrink n (fun _ => 1) t‖ₑ) =
        (Icc 0 ((2 : ℝ) ^ n)⁻¹).indicator fun _ => (1 : ℝ≥0∞) := by
      ext t
      by_cases ht : t ∈ Icc 0 ((2 : ℝ) ^ n)⁻¹ <;> simp [shrink, ht]
    rw [this, lintegral_indicator_const measurableSet_Icc, one_mul,
      Measure.restrict_apply measurableSet_Icc,
      inter_eq_self_of_subset_left (Icc_subset_Icc_right h1), Real.volume_Icc, sub_zero]
  refine exists_norm_eq_lt_annihilatorEnergy hp (fun g => ∫⁻ t in Icc (0 : ℝ) 1, ‖g t‖ₑ)
    (fun c g hc => ?_) (f := fun _ => 1) intervalIntegrable_const (fun n _ => ?_) (fun n _ => ?_)
    ?_ hl K
  · simp only [eNorm_mul]
    rw [lintegral_const_mul' _ _ eNorm_ne_top, ← ofReal_norm,
      Complex.norm_real, Real.norm_of_nonneg hc.le]
  · rw [hN]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  · rw [hN]
    exact ENNReal.ofReal_lt_top
  · refine zero_lt_one.trans_le (le_iInf fun θ => le_iInf fun hθ => le_iInf fun h0 => ?_)
    rw [ENNReal.one_le_ofReal]
    exact one_le_phaseEnergy hp.le hθ (by simpa only [one_mul] using h0)

end TopComb.HobbyRice
