module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Discrepancy of half-spaces for functions on the grid

For every real function `φ` on the grid `{0, …, M - 1}^d` there is a half-space `H` with
`c ∑ φ² ≤ M (∑_H φ)²`, where `c > 0` depends only on `d`
(`TopComb.Discrepancy.exists_halfSpace_sum_sq_le`).

The proof is a Fourier argument. Let `Φ(θ) = ∑ φ(x) exp(i ⟨x, θ⟩)`.

* The integral of `|Φ|²` over the cube `[0, 2π]^d` is `(2π)^d ∑ φ²`
  (`integral_norm_sq_sum_exp`), and the integral of `|Φ(τ θ)|²` over the same cube is at least
  `2^(-d)` times this number for `1 ≤ τ ≤ 2`, since the cube lies in its image under `θ ↦ τ θ`.
* For fixed `θ` the sum `Φ(τ θ)` is an integral over `s` of `exp(i τ s)` times the sum of `φ` over
  the half-space `s ≤ ⟨x, θ⟩`. The parameter `s` runs through an interval of length `O(d M)`. If it
  is cut into unit intervals, orthogonality of the functions `exp(i n τ)` on `[0, 2π]` bounds the
  integral of `|Φ(τ θ)|²` over `1 ≤ τ ≤ 2` by `O(d M)` times the largest square of a sum over a
  half-space (`integral_norm_sq_sum_exp_le`).

For signs `φ` on all `n = M^d` grid points this gives a half-space with a sum of order at least
`n^(1/2 - 1/(2d))`. Lower bounds of this order for half-spaces are proved by another method in
B. Chazelle, J. Matoušek and M. Sharir, *An elementary approach to lower bounds in geometric
discrepancy*, Discrete Comput. Geom. 13 (1995), 363–381.
-/

@[expose] public section

open Finset MeasureTheory Real
open scoped Pointwise

namespace TopComb.Discrepancy

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Orthogonality -/

/-- The square integral of a linear combination of orthogonal functions of equal norm. -/
private theorem integral_norm_sq_sum_of_orthogonal [DecidableEq ι] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (e : ι → α → ℂ) (φ : ι → ℝ) {v : ℝ}
    (hi : ∀ x y, Integrable (fun a => e x a * starRingEnd ℂ (e y a)) μ)
    (he : ∀ x y, ∫ a, e x a * starRingEnd ℂ (e y a) ∂μ = if x = y then (v : ℂ) else 0) :
    ∫ a, ‖∑ x, (φ x : ℂ) * e x a‖ ^ 2 ∂μ = v * ∑ x, φ x ^ 2 := by
  have h : ∀ a, ((‖∑ x, (φ x : ℂ) * e x a‖ ^ 2 : ℝ) : ℂ) =
      ∑ x, ∑ y, ((φ x : ℂ) * φ y) * (e x a * starRingEnd ℂ (e y a)) := by
    intro a
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [h]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hi x y).const_mul _]
  simp_rw [integral_finsetSum _ fun y _ => (hi _ y).const_mul _, integral_const_mul, he]
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  push_cast
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by ring

private theorem integral_exp_mul_conj (m n : ℕ) :
    ∫ t in Set.Icc 0 (2 * π), Complex.exp ((n * t : ℝ) * Complex.I) *
      starRingEnd ℂ (Complex.exp ((m * t : ℝ) * Complex.I)) =
      if n = m then ((2 * π : ℝ) : ℂ) else 0 := by
  have h : ∀ t : ℝ, Complex.exp ((n * t : ℝ) * Complex.I) *
      starRingEnd ℂ (Complex.exp ((m * t : ℝ) * Complex.I)) =
      Complex.exp (((n : ℂ) - m) * Complex.I * t) := by
    intro t
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simp_rw [h]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
  split_ifs with hnm
  · subst hnm
    simp
  · have hc : ((n : ℂ) - m) * Complex.I ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 (by exact_mod_cast hnm)) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (((n : ℂ) - m) * Complex.I * (2 * π : ℝ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨(n : ℤ) - m, by push_cast; ring⟩
    rw [h1]
    simp

/-- Orthogonality on the cube `[0, 2π]^κ`, for distinct vectors `k x` of natural numbers. -/
theorem integral_norm_sq_sum_exp (k : ι → κ → ℕ) (hk : k.Injective) (φ : ι → ℝ) :
    ∫ θ in Set.Icc (0 : κ → ℝ) (fun _ => 2 * π),
      ‖∑ x, (φ x : ℂ) * Complex.exp ((∑ j, k x j * θ j : ℝ) * Complex.I)‖ ^ 2 =
      (2 * π) ^ Fintype.card κ * ∑ x, φ x ^ 2 := by
  classical
  refine integral_norm_sq_sum_of_orthogonal
    (fun x (θ : κ → ℝ) => Complex.exp ((∑ j, k x j * θ j : ℝ) * Complex.I)) φ (fun x y => ?_)
    fun x y => ?_
  · exact ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)
  · have h : ∀ θ : κ → ℝ, Complex.exp ((∑ j, k x j * θ j : ℝ) * Complex.I) *
        starRingEnd ℂ (Complex.exp ((∑ j, k y j * θ j : ℝ) * Complex.I)) =
        ∏ j, (Complex.exp ((k x j * θ j : ℝ) * Complex.I) *
          starRingEnd ℂ (Complex.exp ((k y j * θ j : ℝ) * Complex.I))) := by
      intro θ
      rw [prod_mul_distrib, ← map_prod, ← Complex.exp_sum, ← Complex.exp_sum, ← sum_mul,
        ← sum_mul]
      push_cast
      rfl
    simp_rw [h]
    rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
      integral_fintype_prod_eq_prod (f := fun j (t : ℝ) =>
        Complex.exp ((k x j * t : ℝ) * Complex.I) *
          starRingEnd ℂ (Complex.exp ((k y j * t : ℝ) * Complex.I)))]
    simp only [Pi.zero_apply, integral_exp_mul_conj]
    split_ifs with hxy
    · subst hxy
      simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 (hk.ne hxy)
      exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

/-- Orthogonality on `[0, 2π]`. -/
private theorem integral_norm_sq_sum_range (L : ℕ) (a : ℕ → ℝ) :
    ∫ t in Set.Icc 0 (2 * π),
      ‖∑ n : Fin L, (a n : ℂ) * Complex.exp ((((n : ℕ) : ℝ) * t : ℝ) * Complex.I)‖ ^ 2 =
      2 * π * ∑ n : Fin L, a n ^ 2 := by
  refine integral_norm_sq_sum_of_orthogonal
    (fun (n : Fin L) (t : ℝ) => Complex.exp ((((n : ℕ) : ℝ) * t : ℝ) * Complex.I))
    (fun n => a n) (fun x y => ?_) fun x y => ?_
  · exact ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)
  · rw [integral_exp_mul_conj]
    simp [Fin.ext_iff]

/-! ### One variable -/

private theorem sq_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℂ} (hg : Integrable g μ)
    (hg2 : Integrable (fun a => ‖g a‖ ^ 2) μ) : ‖∫ a, g a ∂μ‖ ^ 2 ≤ ∫ a, ‖g a‖ ^ 2 ∂μ := by
  have h1 : ‖∫ a, g a ∂μ‖ ≤ ∫ a, ‖g a‖ ∂μ := norm_integral_le_integral_norm _
  set m := ∫ a, ‖g a‖ ∂μ with hm
  have h2 : 0 ≤ ∫ a, (‖g a‖ - m) ^ 2 ∂μ := integral_nonneg fun a => sq_nonneg _
  have h3 : ∫ a, (‖g a‖ - m) ^ 2 ∂μ = ∫ a, ‖g a‖ ^ 2 ∂μ - m ^ 2 := by
    have : ∀ a, (‖g a‖ - m) ^ 2 = ‖g a‖ ^ 2 - 2 * m * ‖g a‖ + m ^ 2 := fun a => by ring
    simp_rw [this]
    rw [integral_add (f := fun a => ‖g a‖ ^ 2 - 2 * m * ‖g a‖)
        (hg2.sub (hg.norm.const_mul _)) (integrable_const _),
      integral_sub hg2 (hg.norm.const_mul _), integral_const_mul, ← hm]
    simp
    ring
  have h4 : ‖∫ a, g a ∂μ‖ ^ 2 ≤ m ^ 2 := by gcongr
  linarith

/-- The exponential function as an integral over unit intervals. -/
private theorem exp_eq_one_add_integral {L : ℕ} {u : ℝ} (hu : 0 ≤ u) (huL : u ≤ L) (τ : ℝ) :
    Complex.exp ((τ * u : ℝ) * Complex.I) = 1 + τ * Complex.I * ∑ n : Fin L,
      ∫ σ in Set.Icc (0 : ℝ) 1, if ((n : ℕ) : ℝ) + σ ≤ u then
        Complex.exp ((τ * ((n : ℕ) + σ) : ℝ) * Complex.I) else 0 := by
  let g : ℝ → ℂ := fun s => if s ≤ u then Complex.exp ((τ * s : ℝ) * Complex.I) else 0
  have hg : ∀ s, g s = (Set.Iic u).indicator
      (fun s : ℝ => Complex.exp ((τ * s : ℝ) * Complex.I)) s := fun s => by
    simp [g, Set.indicator_apply]
  have hcont : Continuous fun s : ℝ => Complex.exp ((τ * s : ℝ) * Complex.I) := by fun_prop
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => by
    rw [intervalIntegrable_iff]
    simp only [funext hg]
    exact (hcont.integrableOn_uIoc).indicator measurableSet_Iic
  have h1 : ∀ n : ℕ, (∫ σ in Set.Icc (0 : ℝ) 1, if (n : ℝ) + σ ≤ u then
      Complex.exp ((τ * (n + σ) : ℝ) * Complex.I) else 0) =
      ∫ s in (n : ℝ)..((n + 1 : ℕ) : ℝ), g s := by
    intro n
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    change ∫ σ in (0 : ℝ)..1, g (n + σ) = _
    rw [intervalIntegral.integral_comp_add_left g (n : ℝ)]
    simp
  have h2 : ∑ n : Fin L, (∫ σ in Set.Icc (0 : ℝ) 1, if ((n : ℕ) : ℝ) + σ ≤ u then
      Complex.exp ((τ * ((n : ℕ) + σ) : ℝ) * Complex.I) else 0) = ∫ s in (0 : ℝ)..L, g s := by
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => ∫ σ in Set.Icc (0 : ℝ) 1, if (n : ℝ) + σ ≤ u then
      Complex.exp ((τ * (n + σ) : ℝ) * Complex.I) else 0) L, sum_congr rfl fun n _ => h1 n,
      intervalIntegral.sum_integral_adjacent_intervals (a := fun n : ℕ => (n : ℝ))
        fun n _ => hint _ _]
    simp
  have h3 : ∫ s in (0 : ℝ)..L, g s = ∫ s in (0 : ℝ)..u, Complex.exp ((τ * s : ℝ) * Complex.I) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 u) (hint u L)]
    have h4 : ∫ s in u..L, g s = 0 := by
      rw [intervalIntegral.integral_of_le huL]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      simp [g, not_le.2 hs.1]
    rw [h4, add_zero]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hu] at hs
    simp [g, hs.2]
  rw [h2, h3, ← intervalIntegral.integral_const_mul]
  have h5 : ∀ s ∈ Set.uIcc 0 u, HasDerivAt (fun s : ℝ => Complex.exp ((τ * s : ℝ) * Complex.I))
      (τ * Complex.I * Complex.exp ((τ * s : ℝ) * Complex.I)) s := by
    intro s _
    have h6 : HasDerivAt (fun s : ℝ => ((τ * s : ℝ) : ℂ) * Complex.I) (τ * Complex.I) s := by
      have := (((hasDerivAt_id s).const_mul τ).ofReal_comp).mul_const Complex.I
      simpa using this
    simpa [mul_comm] using h6.cexp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h5
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- **One variable.** Let `u x` be points of `[0, L]` with real weights `φ x`, such that the
square of the weight of every ray `{x | s ≤ u x}` is at most `B`. Then the exponential sum
`∑ φ x exp(i τ u x)` has square integral at most `2 B + 16 π L B` over `1 ≤ τ ≤ 2`. -/
theorem integral_norm_sq_sum_exp_le {L : ℕ} (u φ : ι → ℝ) (hu : ∀ x, 0 ≤ u x) (huL : ∀ x, u x ≤ L)
    {B : ℝ} (hB : ∀ s : ℝ, (∑ x with s ≤ u x, φ x) ^ 2 ≤ B) :
    ∫ τ in Set.Icc (1 : ℝ) 2, ‖∑ x, (φ x : ℂ) * Complex.exp ((τ * u x : ℝ) * Complex.I)‖ ^ 2 ≤
      2 * B + 16 * π * L * B := by
  have hB0 : 0 ≤ B := (sq_nonneg _).trans (hB 0)
  let F : ℝ → ℝ := fun s => ∑ x, if s ≤ u x then φ x else 0
  have hF : ∀ s, F s ^ 2 ≤ B := fun s => by simpa only [F, ← sum_filter] using hB s
  have hF' : ∀ s, |F s| ≤ √B := fun s => abs_le_sqrt (hF s)
  have hFm : Measurable F := Finset.measurable_sum _ fun x _ =>
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  let G : ℝ → ℝ → ℂ := fun τ σ =>
    ∑ n : Fin L, (F ((n : ℕ) + σ) : ℂ) * Complex.exp ((((n : ℕ) : ℝ) * τ : ℝ) * Complex.I)
  have hGm : Measurable fun p : ℝ × ℝ => G p.1 p.2 := by
    refine Finset.measurable_sum _ fun n _ => Measurable.mul ?_ ?_
    · exact Complex.measurable_ofReal.comp (hFm.comp (measurable_const.add measurable_snd))
    · exact Continuous.measurable (by fun_prop)
  have hGb : ∀ τ σ, ‖G τ σ‖ ≤ L * √B := by
    intro τ σ
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _n : Fin L, √B := sum_le_sum fun n _ => by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
          exact hF' _
      _ = _ := by simp
  have hGb2 : ∀ τ σ, ‖‖G τ σ‖ ^ 2‖ ≤ (L * √B) ^ 2 := by
    intro τ σ
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hGb τ σ) 2
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  -- the exponential sum as an integral
  have key : ∀ τ : ℝ, ∑ x, (φ x : ℂ) * Complex.exp ((τ * u x : ℝ) * Complex.I) = F 0 +
      τ * Complex.I * ∫ σ in Set.Icc (0 : ℝ) 1, Complex.exp ((τ * σ : ℝ) * Complex.I) * G τ σ := by
    intro τ
    have hi : ∀ (n : ℕ) (x : ι), IntegrableOn (fun σ : ℝ => if (n : ℝ) + σ ≤ u x then
        Complex.exp ((τ * (n + σ) : ℝ) * Complex.I) else 0) (Set.Icc 0 1) := by
      intro n x
      refine Measure.integrableOn_of_bounded (M := 1) (by simp) ?_ (ae_of_all _ fun σ => ?_)
      · refine (Measurable.ite ?_ (Continuous.measurable (by fun_prop))
          measurable_const).aestronglyMeasurable
        exact measurableSet_le (by fun_prop) measurable_const
      · split_ifs
        · rw [Complex.norm_exp_ofReal_mul_I]
        · simp
    have h1 : ∀ σ : ℝ, Complex.exp ((τ * σ : ℝ) * Complex.I) * G τ σ = ∑ x, (φ x : ℂ) *
        ∑ n : Fin L, if ((n : ℕ) : ℝ) + σ ≤ u x then
          Complex.exp ((τ * ((n : ℕ) + σ) : ℝ) * Complex.I) else 0 := by
      intro σ
      simp only [G, F, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      push_cast
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        ring
      · simp
    simp_rw [h1]
    rw [integral_finsetSum _ fun x _ => (integrable_finsetSum _ fun n _ => hi _ x).const_mul _]
    simp_rw [integral_const_mul, integral_finsetSum _ fun n _ => hi _ _]
    rw [mul_sum]
    have h2 : (F 0 : ℂ) = ∑ x, (φ x : ℂ) := by simp [F, hu]
    rw [h2, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [exp_eq_one_add_integral (hu x) (huL x) τ]
    ring
  have hGorth : ∀ σ, ∫ τ in Set.Icc 0 (2 * π), ‖G τ σ‖ ^ 2 =
      2 * π * ∑ n : Fin L, F ((n : ℕ) + σ) ^ 2 := fun σ =>
    integral_norm_sq_sum_range L fun n => F (n + σ)
  clear_value G F
  -- the pointwise bound
  have hGσ : ∀ τ, Integrable (fun σ => ‖G τ σ‖ ^ 2) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    fun τ => Integrable.of_bound
      ((hGm.comp measurable_prodMk_left).norm.pow_const 2).aestronglyMeasurable _
      (ae_of_all _ (hGb2 τ))
  have hpt : ∀ τ ∈ Set.Icc (1 : ℝ) 2,
      ‖∑ x, (φ x : ℂ) * Complex.exp ((τ * u x : ℝ) * Complex.I)‖ ^ 2 ≤
        2 * B + 8 * ∫ σ in Set.Icc (0 : ℝ) 1, ‖G τ σ‖ ^ 2 := by
    intro τ hτ
    have hn : ∀ σ : ℝ, ‖Complex.exp ((τ * σ : ℝ) * Complex.I) * G τ σ‖ = ‖G τ σ‖ := fun σ => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h1 := sq_integral_le (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
      (g := fun σ => Complex.exp ((τ * σ : ℝ) * Complex.I) * G τ σ)
      (Integrable.of_bound (Measurable.aestronglyMeasurable
        ((Continuous.measurable (by fun_prop)).mul (hGm.comp measurable_prodMk_left))) (L * √B)
        (ae_of_all _ fun σ => (hn σ).trans_le (hGb τ σ))) (by simpa only [hn] using hGσ τ)
    simp only [hn] at h1
    rw [key τ]
    set J := ∫ σ in Set.Icc (0 : ℝ) 1, Complex.exp ((τ * σ : ℝ) * Complex.I) * G τ σ
    have h2 : ‖(F 0 : ℂ) + τ * Complex.I * J‖ ≤ |F 0| + 2 * ‖J‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hτ.1)]
      gcongr
      exact hτ.2
    have h3 : |F 0| ^ 2 ≤ B := by rw [sq_abs]; exact hF 0
    calc _ ≤ (|F 0| + 2 * ‖J‖) ^ 2 := by gcongr
      _ ≤ 2 * |F 0| ^ 2 + 8 * ‖J‖ ^ 2 := by nlinarith [sq_nonneg (|F 0| - 2 * ‖J‖)]
      _ ≤ _ := by gcongr
  -- the integral over `τ`
  have hGp : ∀ s : Set ℝ, volume s ≠ ⊤ → Integrable (Function.uncurry fun τ σ => ‖G τ σ‖ ^ 2)
      ((volume.restrict s).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    intro s hs
    have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs.lt_top⟩
    exact Integrable.of_bound (hGm.norm.pow_const 2).aestronglyMeasurable _
      (ae_of_all _ fun p => hGb2 p.1 p.2)
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Icc 0 (2 * π) :=
    Set.Icc_subset_Icc zero_le_one (by linarith [pi_gt_three])
  have hI2 : IntegrableOn (fun τ => ∫ σ in Set.Icc (0 : ℝ) 1, ‖G τ σ‖ ^ 2) (Set.Icc 0 (2 * π)) :=
    (hGp (Set.Icc 0 (2 * π)) isCompact_Icc.measure_lt_top.ne).integral_prod_left
  have h1 : ∫ τ in Set.Icc (1 : ℝ) 2, ∫ σ in Set.Icc (0 : ℝ) 1, ‖G τ σ‖ ^ 2 ≤
      2 * π * L * B := by
    calc _ ≤ ∫ τ in Set.Icc 0 (2 * π), ∫ σ in Set.Icc (0 : ℝ) 1, ‖G τ σ‖ ^ 2 :=
          setIntegral_mono_set hI2 (ae_of_all _ fun τ => integral_nonneg fun σ => by positivity)
            (ae_of_all _ hsub)
      _ = ∫ σ in Set.Icc (0 : ℝ) 1, ∫ τ in Set.Icc 0 (2 * π), ‖G τ σ‖ ^ 2 :=
          integral_integral_swap (hGp _ isCompact_Icc.measure_lt_top.ne)
      _ = ∫ σ in Set.Icc (0 : ℝ) 1, 2 * π * ∑ n : Fin L, F ((n : ℕ) + σ) ^ 2 := by
          simp_rw [hGorth]
      _ ≤ ∫ _σ in Set.Icc (0 : ℝ) 1, 2 * π * L * B := by
          have hle : ∀ σ : ℝ, 2 * π * ∑ n : Fin L, F ((n : ℕ) + σ) ^ 2 ≤ 2 * π * L * B := by
            intro σ
            rw [mul_assoc (2 * π)]
            gcongr
            calc _ ≤ ∑ _n : Fin L, B := sum_le_sum fun n _ => hF _
              _ = _ := by simp
          refine integral_mono_of_nonneg (ae_of_all _ fun σ => ?_) (integrable_const _)
            (ae_of_all _ hle)
          exact mul_nonneg (by positivity) (sum_nonneg fun n _ => sq_nonneg _)
      _ = _ := by simp
  calc _ ≤ ∫ τ in Set.Icc (1 : ℝ) 2, (2 * B + 8 * ∫ σ in Set.Icc (0 : ℝ) 1, ‖G τ σ‖ ^ 2) := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Icc hpt
        · exact ContinuousOn.integrableOn_compact isCompact_Icc (by fun_prop)
        · exact (integrable_const _).add ((hI2.mono_set hsub).const_mul 8)
    _ = 2 * B + 8 * ∫ τ in Set.Icc (1 : ℝ) 2, ∫ σ in Set.Icc (0 : ℝ) 1, ‖G τ σ‖ ^ 2 := by
        rw [integral_add (integrable_const _) ((hI2.mono_set hsub).const_mul 8),
          integral_const_mul (8 : ℝ)]
        norm_num
    _ ≤ 2 * B + 8 * (2 * π * L * B) := by gcongr
    _ = _ := by ring

/-! ### The grid -/

/-- The cube `[0, 2π]^κ` lies in its image under `θ ↦ τ θ` for `τ ≥ 1`. -/
private theorem setIntegral_le_mul_setIntegral_smul {f : (κ → ℝ) → ℝ} (hf : Continuous f)
    (h0 : ∀ θ, 0 ≤ f θ) {τ : ℝ} (hτ : τ ∈ Set.Icc (1 : ℝ) 2) :
    ∫ θ in Set.Icc (0 : κ → ℝ) (fun _ => 2 * π), f θ ≤
      2 ^ Fintype.card κ * ∫ θ in Set.Icc (0 : κ → ℝ) (fun _ => 2 * π), f (τ • θ) := by
  have hτ0 : 0 < τ := zero_lt_one.trans_le hτ.1
  rw [Measure.setIntegral_comp_smul_of_pos volume f _ hτ0, Module.finrank_fintype_fun_eq_card,
    smul_eq_mul, ← mul_assoc]
  have hsub : Set.Icc (0 : κ → ℝ) (fun _ => 2 * π) ⊆
      τ • Set.Icc (0 : κ → ℝ) (fun _ => 2 * π) := by
    intro θ hθ
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hτ0.ne']
    refine ⟨fun j => ?_, fun j => ?_⟩
    · exact mul_nonneg (inv_nonneg.2 hτ0.le) (hθ.1 j)
    · exact (mul_le_of_le_one_left (hθ.1 j) (inv_le_one_of_one_le₀ hτ.1)).trans (hθ.2 j)
  have h1 : ∫ θ in Set.Icc (0 : κ → ℝ) (fun _ => 2 * π), f θ ≤
      ∫ θ in τ • Set.Icc (0 : κ → ℝ) (fun _ => 2 * π), f θ :=
    setIntegral_mono_set (hf.continuousOn.integrableOn_compact (isCompact_Icc.smul τ))
      (ae_of_all _ h0) (ae_of_all _ hsub)
  refine h1.trans (le_mul_of_one_le_left (integral_nonneg h0) ?_)
  rw [← inv_pow, ← mul_pow]
  refine one_le_pow₀ ?_
  rw [← div_eq_mul_inv, one_le_div hτ0]
  exact hτ.2

/-- If the square of the sum of `φ` over every half-space is at most `B`, then
`∑ φ² ≤ 400 d 2^d M B`. -/
theorem sum_sq_le_of_forall_halfSpace {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (φ : (Fin d → Fin M) → ℝ) {B : ℝ}
    (hB : ∀ (a : Fin d → ℝ) (s : ℝ), (∑ x with s ≤ ∑ i, a i * (x i : ℕ), φ x) ^ 2 ≤ B) :
    ∑ x, φ x ^ 2 ≤ 400 * d * 2 ^ d * M * B := by
  have hB0 : 0 ≤ B := (sq_nonneg _).trans (hB 0 0)
  have hdM : (1 : ℝ) ≤ d * M := by exact_mod_cast Nat.mul_pos hd hM
  let Φ : (Fin d → ℝ) → ℂ := fun θ =>
    ∑ x, (φ x : ℂ) * Complex.exp ((∑ j, ((x j : ℕ) : ℝ) * θ j : ℝ) * Complex.I)
  have hΦ : Continuous Φ := by fun_prop
  let Q : Set (Fin d → ℝ) := Set.Icc 0 fun _ => 2 * π
  have hQ : volume.real Q = (2 * π) ^ d := by
    simp [Q, Measure.real, Real.volume_Icc_pi, ENNReal.toReal_ofReal, pi_pos.le]
  have hQt : volume Q ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  -- orthogonality and scaling
  have h1 : ∫ θ in Q, ‖Φ θ‖ ^ 2 = (2 * π) ^ d * ∑ x, φ x ^ 2 := by
    have := integral_norm_sq_sum_exp (κ := Fin d) (fun (x : Fin d → Fin M) j => (x j : ℕ))
      (fun x y h => funext fun j => Fin.ext (congrFun h j)) φ
    rwa [Fintype.card_fin] at this
  have h2 : ∀ τ ∈ Set.Icc (1 : ℝ) 2, (2 * π) ^ d * ∑ x, φ x ^ 2 ≤
      2 ^ d * ∫ θ in Q, ‖Φ (τ • θ)‖ ^ 2 := by
    intro τ hτ
    rw [← h1]
    simpa using setIntegral_le_mul_setIntegral_smul (f := fun θ => ‖Φ θ‖ ^ 2)
      (by fun_prop) (fun θ => by positivity) hτ
  -- one variable
  have h3 : ∀ θ ∈ Q, ∫ τ in Set.Icc (1 : ℝ) 2, ‖Φ (τ • θ)‖ ^ 2 ≤ 400 * d * M * B := by
    intro θ hθ
    have hθ0 : ∀ x : Fin d → Fin M, 0 ≤ ∑ j, θ j * (x j : ℕ) := fun x =>
      sum_nonneg fun j _ => mul_nonneg (hθ.1 j) (Nat.cast_nonneg _)
    have hθL : ∀ x : Fin d → Fin M, ∑ j, θ j * (x j : ℕ) ≤ (7 * d * M : ℕ) := by
      intro x
      calc _ ≤ ∑ _j : Fin d, (7 : ℝ) * M := sum_le_sum fun j _ => by
            have h4 : θ j ≤ 7 := (hθ.2 j).trans (by linarith [pi_lt_d2])
            have h5 : ((x j : ℕ) : ℝ) ≤ M := by exact_mod_cast (x j).2.le
            exact mul_le_mul h4 h5 (Nat.cast_nonneg _) (by norm_num)
        _ = _ := by simp; ring
    have h6 := integral_norm_sq_sum_exp_le (fun x : Fin d → Fin M => ∑ j, θ j * (x j : ℕ)) φ
      hθ0 hθL (hB θ)
    have h7 : ∀ τ : ℝ, Φ (τ • θ) = ∑ x, (φ x : ℂ) *
        Complex.exp ((τ * ∑ j, θ j * (x j : ℕ) : ℝ) * Complex.I) := by
      intro τ
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      congr 4
      refine sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [h7]
    refine h6.trans ?_
    push_cast
    have h8 : 16 * π * (7 * d * M) * B ≤ 353 * (d * M * B) := by
      have : 0 ≤ d * M * B := by positivity
      nlinarith [pi_lt_d2]
    have h9 : 2 * B ≤ 2 * (d * M * B) := by nlinarith
    have : 0 ≤ d * M * B := by positivity
    linarith
  -- both together
  have hcont : Continuous fun p : ℝ × (Fin d → ℝ) => ‖Φ (p.1 • p.2)‖ ^ 2 := by fun_prop
  have hint : Integrable (Function.uncurry fun (τ : ℝ) (θ : Fin d → ℝ) => ‖Φ (τ • θ)‖ ^ 2)
      ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod (volume.restrict Q)) := by
    rw [Measure.prod_restrict]
    exact hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h10 : (2 * π) ^ d * ∑ x, φ x ^ 2 ≤ 2 ^ d * ((2 * π) ^ d * (400 * d * M * B)) := by
    calc _ = ∫ _τ in Set.Icc (1 : ℝ) 2, (2 * π) ^ d * ∑ x, φ x ^ 2 := by norm_num
      _ ≤ ∫ τ in Set.Icc (1 : ℝ) 2, 2 ^ d * ∫ θ in Q, ‖Φ (τ • θ)‖ ^ 2 :=
          setIntegral_mono_on (integrableOn_const (by simp)) (hint.integral_prod_left.const_mul _)
            measurableSet_Icc h2
      _ = 2 ^ d * ∫ θ in Q, ∫ τ in Set.Icc (1 : ℝ) 2, ‖Φ (τ • θ)‖ ^ 2 := by
          rw [integral_const_mul, integral_integral_swap hint]
      _ ≤ 2 ^ d * ∫ _θ in Q, 400 * d * M * B := by
          exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hint.integral_prod_right
            (integrableOn_const hQt) measurableSet_Icc h3) (by positivity)
      _ = _ := by rw [setIntegral_const, hQ, smul_eq_mul]
  have h11 : (0 : ℝ) < (2 * π) ^ d := by positivity
  refine le_of_mul_le_mul_left (h10.trans_eq ?_) h11
  ring

/-- **Discrepancy of half-spaces on the grid.** There is a constant `c > 0`, which depends only on
`d`, such that every real function `φ` on `{0, …, M - 1}^d` has a half-space `s ≤ ⟨a, x⟩` with
`c ∑ φ² ≤ M (∑ φ)²`, where the second sum is over the grid points in the half-space. -/
theorem exists_halfSpace_sum_sq_le (d : ℕ) (hd : 1 ≤ d) : ∃ c : ℝ, 0 < c ∧
    ∀ (M : ℕ) (φ : (Fin d → Fin M) → ℝ), 1 ≤ M → ∃ (a : Fin d → ℝ) (s : ℝ),
      c * ∑ x, φ x ^ 2 ≤ M * (∑ x with s ≤ ∑ i, a i * (x i : ℕ), φ x) ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨(800 * d * 2 ^ d : ℝ)⁻¹, by positivity, fun M φ hM => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  by_contra! hcon
  have h0 : 0 < ∑ x, φ x ^ 2 := by
    have h1 := (mul_nonneg hM0.le (sq_nonneg _)).trans_lt (hcon 0 0)
    exact pos_of_mul_pos_right h1 (by positivity)
  have h2 := sum_sq_le_of_forall_halfSpace hd hM φ
    (B := (800 * d * 2 ^ d : ℝ)⁻¹ * (∑ x, φ x ^ 2) / M) fun a s => by
      rw [le_div_iff₀ hM0, mul_comm]
      exact (hcon a s).le
  have h3 : 400 * d * 2 ^ d * M * ((800 * d * 2 ^ d : ℝ)⁻¹ * (∑ x, φ x ^ 2) / M) =
      (∑ x, φ x ^ 2) / 2 := by
    field_simp
    norm_num
  linarith

end TopComb.Discrepancy
