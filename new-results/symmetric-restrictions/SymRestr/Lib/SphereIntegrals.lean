module

public import SymRestr.Lib.SphereMeasure
public import SymRestr.Lib.FejerPolynomial
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Integrals of powers of the Fejér kernel over the sphere

Let `F_N(cos θ) = (sin(Nθ/2) / sin(θ/2))²` and `t = ⟨u, v⟩` for unit vectors `u, v ∈ ℝᵏ`, `k ≥ 2`.
The integral of `F_N(t)ᵏ` over `v` in the sphere has order at least `N^{k+1}`, and the integral of
`F_N(t)ᵏ (1 - t)` has order at most `N^{k-1}`:

* `SymRestr.exists_integral_fejer_le`: the ratio of the second integral and the first is at most
  `C N⁻²`, with a constant `C` that depends only on `k`.

The integrals are computed over the unit ball in `ℝ × ℝ^{k-1}`, where `u` is the first coordinate
vector. For the lower bound the ball is replaced by a product of an interval and a cube of side
length of order `1/N`, and for the upper bound by `[-1, 1] × ℝ^{k-1}`.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory RealInnerProductSpace Module

namespace SymRestr

variable {j : ℕ}

/-- The decomposition `ℝ^{j+1} = ℝ × ℝʲ`. -/
def splitCoord (j : ℕ) : EuclideanSpace ℝ (Fin (j + 1)) ≃ᵐ ℝ × (Fin j → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin (j + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0)

theorem measurePreserving_splitCoord (j : ℕ) : MeasurePreserving (splitCoord j) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (j + 1))).trans
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0)

theorem splitCoord_fst (x : EuclideanSpace ℝ (Fin (j + 1))) : (splitCoord j x).1 = x 0 := rfl

theorem splitCoord_snd (x : EuclideanSpace ℝ (Fin (j + 1))) (i : Fin j) :
    (splitCoord j x).2 i = x i.succ := by
  simp [splitCoord, Fin.tail]

theorem norm_sq_eq_split (x : EuclideanSpace ℝ (Fin (j + 1))) :
    ‖x‖ ^ 2 = (splitCoord j x).1 ^ 2 + ∑ i, (splitCoord j x).2 i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, splitCoord_fst]
  simp only [splitCoord_snd]

theorem norm_snd_sq_le (y : Fin j → ℝ) : ‖y‖ ^ 2 ≤ ∑ i, y i ^ 2 := by
  have h0 : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [← Real.le_sqrt (norm_nonneg _) h0]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)

/-- The cosine `⟨e, x / |x|⟩` for the first coordinate vector `e`. -/
theorem inner_direction {x : EuclideanSpace ℝ (Fin (j + 1))} (hx : x ≠ 0) :
    ⟪(spherePole j : EuclideanSpace ℝ (Fin (j + 1))), direction x⟫ = ‖x‖⁻¹ * x 0 := by
  rw [coe_direction hx, inner_smul_right, inner_basePoint]

theorem inner_sphere_mem (u v : USphere (j + 1)) :
    -1 ≤ ⟪(u : EuclideanSpace ℝ (Fin (j + 1))), v⟫ ∧
      ⟪(u : EuclideanSpace ℝ (Fin (j + 1))), v⟫ ≤ 1 := by
  have h := abs_real_inner_le_norm (u : EuclideanSpace ℝ (Fin (j + 1))) v
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul] at h
  exact abs_le.1 h

theorem continuous_eval_inner (p : Polynomial ℝ) (u : USphere (j + 1)) :
    Continuous fun v : USphere (j + 1) =>
      p.eval ⟪(u : EuclideanSpace ℝ (Fin (j + 1))), v⟫ :=
  p.continuous.comp (continuous_const.inner continuous_subtype_val)

/-- With `δ = 1 - t`, the integrand `F_N(t)ᵏ δ` is at most `4ᵏ N^{2k-2} (1 + N²δ)^{1-k}`. -/
theorem fejer_pow_mul_le {N : ℕ} (hN : 0 < N) {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 1) {a : ℝ}
    (ha : 0 ≤ a) (hat : a ^ 2 ≤ 2 * (1 - t)) :
    (fejer N).eval t ^ (j + 1) * (1 - t) ≤
      4 ^ (2 * j + 1) * (N : ℝ) ^ (2 * j) * ((1 + N * a) ^ (2 * j))⁻¹ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set δ := 1 - t with hδ
  have hδ0 : 0 ≤ δ := sub_nonneg.2 h2
  set D := 1 + (N : ℝ) ^ 2 * δ with hD
  have hD0 : 0 < D := by positivity
  have h3 : (fejer N).eval t ≤ 4 * (N : ℝ) ^ 2 / D := (le_div_iff₀ hD0).2 (fejer_le N h1 h2)
  have h4 : (1 + N * a) ^ 2 ≤ 4 * D := by
    have h5 : (N : ℝ) ^ 2 * a ^ 2 ≤ (N : ℝ) ^ 2 * (2 * δ) := by gcongr
    nlinarith [sq_nonneg (1 - N * a)]
  have h5 : δ ≤ D / (N : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity), hD]
    linarith
  calc (fejer N).eval t ^ (j + 1) * δ ≤ (4 * (N : ℝ) ^ 2 / D) ^ (j + 1) * (D / (N : ℝ) ^ 2) := by
        gcongr
        exact fejer_nonneg N h1 h2
    _ = 4 ^ (2 * j + 1) * (N : ℝ) ^ (2 * j) * ((4 * D) ^ j)⁻¹ := by
        rw [div_pow, mul_pow, mul_pow, pow_succ D, pow_succ ((N : ℝ) ^ 2), ← pow_mul,
          show 2 * j + 1 = j + (j + 1) by omega, pow_add 4 j]
        field_simp
        ring
    _ ≤ _ := by
        rw [pow_mul (1 + N * a)]
        gcongr

/-- The upper bound of the integral of `F_N(t)ᵏ (1 - t)`. -/
theorem exists_integral_mul_le (hj : 0 < j) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
    ∫ v, (fejer N).eval ⟪(spherePole j : EuclideanSpace ℝ (Fin (j + 1))), v⟫ ^ (j + 1) *
      (1 - ⟪(spherePole j : EuclideanSpace ℝ (Fin (j + 1))), v⟫) ∂sphereMeasure j ≤
        C * (N : ℝ) ^ j := by
  let φ : (Fin j → ℝ) → ℝ := fun y => ((1 + ‖y‖) ^ (2 * j))⁻¹
  have hφ : Integrable φ := by
    have h := integrable_one_add_norm (E := Fin j → ℝ) (μ := volume) (r := ((2 * j : ℕ) : ℝ)) (by
      rw [finrank_fin_fun]
      exact_mod_cast (by omega : j < 2 * j))
    refine h.congr (.of_forall fun y => ?_)
    simp only [φ]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hφ0 (y) : 0 ≤ φ y := by positivity
  set I := ∫ y, φ y with hI
  have hI0 : 0 ≤ I := integral_nonneg hφ0
  refine ⟨4 ^ (2 * j + 1) * (2 * I) + 1, by positivity, fun N hN => ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let χ : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator 1
  have hχ : Integrable χ :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have hχ0 (t) : 0 ≤ χ t := indicator_nonneg (fun _ _ => zero_le_one) t
  let ψ : ℝ × (Fin j → ℝ) → ℝ := fun p => χ p.1 * φ ((N : ℝ) • p.2)
  have hψ : Integrable ψ := hχ.mul_prod (hφ.comp_smul hN'.ne')
  have hψ0 (p) : 0 ≤ ψ p := mul_nonneg (hχ0 _) (hφ0 _)
  have hψI : ∫ p, ψ p = 2 * (((N : ℝ) ^ j)⁻¹ * I) := by
    refine (integral_prod_mul χ fun y => φ ((N : ℝ) • y)).trans ?_
    rw [Measure.integral_comp_smul, finrank_fin_fun, integral_indicator_one measurableSet_Icc,
      abs_of_pos (by positivity), smul_eq_mul, ← hI, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hc : Continuous fun v : USphere (j + 1) =>
      (fejer N).eval ⟪(spherePole j : EuclideanSpace ℝ (Fin (j + 1))), v⟫ ^ (j + 1) *
        (1 - ⟪(spherePole j : EuclideanSpace ℝ (Fin (j + 1))), v⟫) :=
    ((continuous_eval_inner _ _).pow _).mul
      (continuous_const.sub (continuous_const.inner continuous_subtype_val))
  have hψ' : Integrable (fun x => 4 ^ (2 * j + 1) * (N : ℝ) ^ (2 * j) * ψ (splitCoord j x)) :=
    ((measurePreserving_splitCoord j).integrable_comp_of_integrable hψ).const_mul _
  rw [integral_sphereMeasure hc]
  calc _ ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin (j + 1))) 1,
        4 ^ (2 * j + 1) * (N : ℝ) ^ (2 * j) * ψ (splitCoord j x) := by
        refine setIntegral_mono_on_ae (integrableOn_ball hc) hψ'.integrableOn measurableSet_ball ?_
        filter_upwards [ae_ne_zero] with x hx hx1
        rw [mem_ball_zero_iff] at hx1
        have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
        have hs := norm_sq_eq_split x
        have hs' := norm_snd_sq_le (splitCoord j x).2
        have hχ1 : χ (splitCoord j x).1 = 1 := by
          refine indicator_of_mem (abs_le.1 (abs_le_of_sq_le_sq (?_ : _ ≤ (1 : ℝ) ^ 2)
            zero_le_one)) _
          nlinarith [sq_nonneg ‖(splitCoord j x).2‖]
        simp only [ψ, hχ1, one_mul, φ, norm_smul, Real.norm_of_nonneg hN'.le]
        obtain ⟨h1, h2⟩ := inner_sphere_mem (spherePole j) (direction x)
        refine fejer_pow_mul_le hN h1 h2 (norm_nonneg _) ?_
        rw [inner_direction hx] at h1 h2 ⊢
        set t := ‖x‖⁻¹ * x 0 with ht
        have h3 : ‖x‖ ^ 2 * (1 - t ^ 2) = ∑ i, (splitCoord j x).2 i ^ 2 := by
          have h4 : ‖x‖ * t = x 0 := mul_inv_cancel_left₀ hx0.ne' _
          rw [splitCoord_fst, ← h4] at hs
          linarith
        have h4 : ‖x‖ ^ 2 * (1 - t ^ 2) ≤ 1 * (1 - t ^ 2) := by
          have : 0 ≤ 1 - t ^ 2 := by nlinarith
          gcongr
          exact pow_le_one₀ hx0.le hx1.le
        nlinarith
    _ ≤ ∫ x, 4 ^ (2 * j + 1) * (N : ℝ) ^ (2 * j) * ψ (splitCoord j x) :=
        setIntegral_le_integral hψ' (.of_forall fun x => mul_nonneg (by positivity) (hψ0 _))
    _ = 4 ^ (2 * j + 1) * (2 * I) * (N : ℝ) ^ j := by
        rw [integral_const_mul, (measurePreserving_splitCoord j).integral_comp'
          (g := ψ), hψI, two_mul j, pow_add]
        field_simp
        ring
    _ ≤ _ := by
        gcongr
        linarith

/-- The lower bound of the integral of `F_N(t)ᵏ`. -/
theorem exists_le_integral (hj : 0 < j) : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N →
    c * (N : ℝ) ^ (j + 2) ≤
      ∫ v, (fejer N).eval ⟪(spherePole j : EuclideanSpace ℝ (Fin (j + 1))), v⟫ ^ (j + 1)
        ∂sphereMeasure j := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  refine ⟨(4 / Real.pi ^ 2) ^ (j + 1) * (1 / 4 * (1 / (4 * j)) ^ j), by positivity, fun N hN => ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set r : ℝ := 1 / (8 * j * N) with hr
  have hr0 : 0 < r := by positivity
  have hrN : r * (8 * j * N) = 1 := by rw [hr]; field_simp
  let Q : Set (ℝ × (Fin j → ℝ)) := Icc (1 / 4 : ℝ) (1 / 2) ×ˢ closedBall (0 : Fin j → ℝ) r
  have hQm : MeasurableSet Q := measurableSet_Icc.prod measurableSet_closedBall
  let B : Set (EuclideanSpace ℝ (Fin (j + 1))) := splitCoord j ⁻¹' Q
  have hBm : MeasurableSet B := (splitCoord j).measurable hQm
  have hBv : volume.real B = 1 / 4 * (2 * r) ^ j := by
    rw [measureReal_def, (measurePreserving_splitCoord j).measure_preimage hQm.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      Real.volume_pi_closedBall _ hr0.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by positivity),
      Fintype.card_fin]
    norm_num
  have hBv' : volume B ≠ ⊤ := by
    rw [(measurePreserving_splitCoord j).measure_preimage hQm.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      Real.volume_pi_closedBall _ hr0.le]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hB (x) (hx : x ∈ B) : (1 / 4 ≤ x 0 ∧ x 0 ≤ 1 / 2) ∧
      ‖x‖ ^ 2 ≤ x 0 ^ 2 + 1 / (64 * j * N ^ 2) := by
    obtain ⟨h1, h2⟩ := hx
    refine ⟨h1, ?_⟩
    rw [norm_sq_eq_split, splitCoord_fst]
    gcongr
    calc ∑ i, (splitCoord j x).2 i ^ 2 ≤ ∑ _i : Fin j, r ^ 2 := by
          refine Finset.sum_le_sum fun i _ => sq_le_sq.2 ?_
          rw [abs_of_pos hr0, ← Real.norm_eq_abs]
          exact (norm_le_pi_norm _ i).trans (mem_closedBall_zero_iff.1 h2)
      _ = 1 / (64 * j * N ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hr]
          field_simp
          norm_num
  have hq : 1 / (64 * j * (N : ℝ) ^ 2) ≤ 1 / 64 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith [mul_le_mul hj1 (one_le_pow₀ hN1 (n := 2)) zero_le_one hj'.le]
  have hBball : B ⊆ ball 0 1 := fun x hx => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := hB x hx
    rw [mem_ball_zero_iff]
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
    nlinarith
  have hc : Continuous fun v : USphere (j + 1) =>
      (fejer N).eval ⟪(spherePole j : EuclideanSpace ℝ (Fin (j + 1))), v⟫ ^ (j + 1) :=
    (continuous_eval_inner _ _).pow _
  have h0 (v : USphere (j + 1)) :
      0 ≤ (fejer N).eval ⟪(spherePole j : EuclideanSpace ℝ (Fin (j + 1))), v⟫ ^ (j + 1) :=
    pow_nonneg (fejer_nonneg N (inner_sphere_mem _ _).1 (inner_sphere_mem _ _).2) _
  rw [integral_sphereMeasure hc]
  calc (4 / Real.pi ^ 2) ^ (j + 1) * (1 / 4 * (1 / (4 * j)) ^ j) * (N : ℝ) ^ (j + 2)
      = ∫ _x in B, (4 / Real.pi ^ 2 * (N : ℝ) ^ 2) ^ (j + 1) := by
        rw [setIntegral_const, hBv, smul_eq_mul]
        have h1 : (2 * r) ^ j = (1 / (4 * j)) ^ j * ((N : ℝ) ^ j)⁻¹ := by
          rw [← inv_pow, ← mul_pow]
          congr 1
          rw [hr]
          field_simp
          norm_num
        have h2 : ((N : ℝ) ^ 2) ^ (j + 1) = (N : ℝ) ^ (j + 2) * (N : ℝ) ^ j := by ring
        rw [h1, mul_pow (4 / Real.pi ^ 2), h2]
        field_simp
    _ ≤ ∫ x in B, (fejer N).eval ⟪(spherePole j : EuclideanSpace ℝ (Fin (j + 1))),
          direction x⟫ ^ (j + 1) := by
        refine setIntegral_mono_on (integrableOn_const hBv')
          ((integrableOn_ball hc).mono_set hBball) hBm fun x hx => ?_
        obtain ⟨⟨h1, h2⟩, h3⟩ := hB x hx
        have hx : x ≠ 0 := by
          rintro rfl
          norm_num at h1
        have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
        obtain ⟨h4, h5⟩ := inner_sphere_mem (spherePole j) (direction x)
        refine pow_le_pow_left₀ (by positivity) (le_fejer N h4 h5 ?_) _
        rw [inner_direction hx] at h4 h5 ⊢
        set t := ‖x‖⁻¹ * x 0 with ht
        have h6 : ‖x‖ * t = x 0 := mul_inv_cancel_left₀ hx0.ne' _
        have h7 : 0 ≤ t := by positivity
        -- `1 - t ≤ 1 - t² ≤ 16 (|x|² - x₀²)`
        have h8 : 1 / 16 ≤ ‖x‖ ^ 2 := by nlinarith
        have h9 : ‖x‖ ^ 2 * (1 - t ^ 2) ≤ 1 / (64 * j * N ^ 2) := by
          rw [← h6] at h3
          linarith
        have h10 : 1 / 16 * (1 - t) ≤ 1 / (64 * j * N ^ 2) := by
          refine le_trans ?_ h9
          have : 1 - t ≤ 1 - t ^ 2 := by nlinarith
          exact mul_le_mul h8 this (by linarith) (by positivity)
        rw [le_div_iff₀ (by positivity)] at h10
        have h11 : (N : ℝ) ^ 2 * (1 - t) ≤ j * ((N : ℝ) ^ 2 * (1 - t)) :=
          le_mul_of_one_le_left (mul_nonneg (by positivity) (by linarith)) hj1
        nlinarith
    _ ≤ _ := setIntegral_mono_set (integrableOn_ball hc) (.of_forall fun x => h0 _)
        (.of_forall hBball)

/-- **The concentration of the kernel.** For `k = j + 1 ≥ 2` the integral of `F_N(t)ᵏ (1 - t)` is at
most `C N⁻²` times the integral of `F_N(t)ᵏ`, where `t = ⟨u, v⟩`. -/
theorem exists_integral_fejer_le (hj : 0 < j) : ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (_ : 0 < N) (u : USphere (j + 1)),
      0 < ∫ v, (fejer N).eval ⟪(u : EuclideanSpace ℝ (Fin (j + 1))), v⟫ ^ (j + 1)
        ∂sphereMeasure j ∧
      ∫ v, (fejer N).eval ⟪(u : EuclideanSpace ℝ (Fin (j + 1))), v⟫ ^ (j + 1) *
        (1 - ⟪(u : EuclideanSpace ℝ (Fin (j + 1))), v⟫) ∂sphereMeasure j ≤
      C / (N : ℝ) ^ 2 * ∫ v, (fejer N).eval ⟪(u : EuclideanSpace ℝ (Fin (j + 1))), v⟫ ^ (j + 1)
        ∂sphereMeasure j := by
  obtain ⟨C, hC, h1⟩ := exists_integral_mul_le hj
  obtain ⟨c, hc, h2⟩ := exists_le_integral hj
  refine ⟨C / c, by positivity, fun N hN u => ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- both integrals do not depend on `u`
  have key {f : ℝ → ℝ} (hf : Continuous f) :
      ∫ v : USphere (j + 1), f ⟪(u : EuclideanSpace ℝ (Fin (j + 1))), v⟫ ∂sphereMeasure j =
        ∫ v : USphere (j + 1), f ⟪(spherePole j : EuclideanSpace ℝ (Fin (j + 1))), v⟫
          ∂sphereMeasure j := by
    obtain ⟨g, rfl⟩ := exists_sphereMap_eq (spherePole j) u
    have hc : Continuous fun v : USphere (j + 1) =>
        f ⟪(sphereMap g (spherePole j) : EuclideanSpace ℝ (Fin (j + 1))), v⟫ :=
      hf.comp (continuous_const.inner continuous_subtype_val)
    rw [← integral_comp_sphereMap hc g]
    simp only [coe_sphereMap, g.inner_map_map]
  rw [key (f := fun t => (fejer N).eval t ^ (j + 1)) ((fejer N).continuous.pow _),
    key (f := fun t => (fejer N).eval t ^ (j + 1) * (1 - t))
      (((fejer N).continuous.pow _).mul (continuous_const.sub continuous_id))]
  have h3 := h2 N hN
  refine ⟨lt_of_lt_of_le (by positivity) h3, (h1 N hN).trans ?_⟩
  calc C * (N : ℝ) ^ j = C / c / (N : ℝ) ^ 2 * (c * (N : ℝ) ^ (j + 2)) := by
        rw [pow_add]
        field_simp
    _ ≤ _ := by gcongr

end SymRestr
