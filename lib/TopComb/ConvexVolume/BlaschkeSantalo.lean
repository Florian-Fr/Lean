module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperLib.Geometry.Convex.Polar
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TopComb.ConvexVolume.FunctionalSantalo

/-!
# The Blaschke–Santaló inequality

Let `K` be a convex body in a Euclidean space `E`, and let `K° = {y | ⟪x, y⟫ ≤ 1 for all x ∈ K}` be
its polar. If the centre of gravity of `K` is the origin, then `vol K * vol K° ≤ (vol B)²`, where
`B` is the unit ball. This applies to every convex body with `K = -K`, and every convex body can be
translated so that it applies.

The proof uses the functional inequality `TopComb.ofReal_integral_mul_lintegral_le_two_pi_pow` for
`f x = exp (-‖x‖_K ^ 2 / 2)` and `g y = exp (-‖y‖_{K°} ^ 2 / 2)`, where `‖·‖_K` is the gauge of `K`.
The integrals of `f`, of `g` and of `exp (-‖x‖ ^ 2 / 2)` are the volumes of `K`, `K°` and `B`, up to
one and the same factor.

## Main results

* `TopComb.volume_mul_volume_oneSidedPolar_le`: the inequality for a convex body with centre of
  gravity `0`.
* `TopComb.volume_mul_volume_oneSidedPolar_le_of_neg_mem`: the inequality for `K = -K`.
* `TopComb.volume_mul_volume_polar_centroid_le`: the inequality for the polar with respect to the
  centre of gravity, for every convex body.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2.
* J. Lehec, *A direct proof of the functional Santaló inequality*, C. R. Math. Acad. Sci. Paris 347
  (2009), 55–58.
-/

public section

open MeasureTheory Set Real Module Metric Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {K : Set E}

/-! ### Integration over the dilates of a set -/

/-- The factor in the integration over dilates. -/
private noncomputable def dilateFactor (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * exp (-(r ^ 2 / 2))) * ENNReal.ofReal (r ^ m)

private theorem dilateFactor_ne_top (m : ℕ) : dilateFactor m ≠ ∞ := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := (m + 1 : ℕ))
    (by push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  refine ne_of_eq_of_ne (setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_)
    (h.lintegral_lt_top).ne
  rw [← ENNReal.ofReal_mul (by positivity), rpow_natCast]
  congr 1
  rw [show -(r ^ 2 / 2) = -(1 / 2) * r ^ 2 by ring]
  ring

private theorem setLIntegral_Ioi_gaussian {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ r in Ioi a, ENNReal.ofReal (r * exp (-(r ^ 2 / 2))) =
      ENNReal.ofReal (exp (-(a ^ 2 / 2))) := by
  have hd (x : ℝ) : HasDerivAt (fun r : ℝ ↦ -exp (-(r ^ 2 / 2))) (x * exp (-(x ^ 2 / 2))) x := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -(r ^ 2 / 2)) (-x) x :=
      ((hasDerivAt_pow 2 x).div_const 2).neg.congr_deriv (by push_cast; ring)
    exact h1.exp.neg.congr_deriv (by ring)
  have ht : Tendsto (fun r : ℝ ↦ -exp (-(r ^ 2 / 2))) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine (tendsto_exp_neg_atTop_nhds_zero.comp ?_).neg
    exact (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
  have hi : IntegrableOn (fun r : ℝ ↦ r * exp (-(r ^ 2 / 2))) (Ioi a) := by
    refine integrableOn_Ioi_deriv_of_nonneg (hd a).continuousAt.continuousWithinAt
      (fun x _ ↦ hd x) (fun x (hx : a < x) ↦ ?_) ht
    have : 0 < x := ha.trans_lt hx
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x (hx : a < x) ↦ by
      have : 0 < x := ha.trans_lt hx
      change 0 ≤ x * exp (-(x ^ 2 / 2))
      positivity)),
    integral_Ioi_of_hasDerivAt_of_tendsto (hd a).continuousAt.continuousWithinAt
      (fun x _ ↦ hd x) hi ht]
  simp

/-- If the sublevel sets of `N` are the dilates of `L`, then the integral of `φ exp (-N² / 2)`,
where `φ` is homogeneous of degree `k`, is a multiple of the integral of `φ` over `L`. -/
private theorem lintegral_mul_exp_eq {N : E → ℝ} (hN : Measurable N) (hN0 : ∀ x, 0 ≤ N x)
    {L : Set E} (hL : ∀ r, 0 < r → ∀ x, N x ≤ r ↔ r⁻¹ • x ∈ L) {φ : E → ℝ≥0∞} (hφ : Measurable φ)
    {k : ℕ} (hk : ∀ r, 0 < r → ∀ x, φ (r • x) = ENNReal.ofReal (r ^ k) * φ x) :
    ∫⁻ x, φ x * ENNReal.ofReal (exp (-(N x ^ 2 / 2))) =
      dilateFactor (finrank ℝ E + k) * ∫⁻ x in L, φ x := by
  have hLm : MeasurableSet L := by
    have h1 : L = {x | N x ≤ 1} := by
      ext x
      simpa using (hL 1 one_pos x).symm
    rw [h1]
    exact measurableSet_le hN measurable_const
  set w : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r * exp (-(r ^ 2 / 2))) with hw
  have hwm : Measurable w := by fun_prop
  -- Both sides are the integral of `φ x * w r` over the pairs with `N x ≤ r`.
  have hS : MeasurableSet {p : E × ℝ | N p.1 ≤ p.2} :=
    measurableSet_le (hN.comp measurable_fst) measurable_snd
  set H : E × ℝ → ℝ≥0∞ := {p : E × ℝ | N p.1 ≤ p.2}.indicator fun p ↦ φ p.1 * w p.2 with hH
  have hHm : Measurable H :=
    ((hφ.comp measurable_fst).mul (hwm.comp measurable_snd)).indicator hS
  have h1 (x : E) : ∫⁻ r, H (x, r) = φ x * ENNReal.ofReal (exp (-(N x ^ 2 / 2))) := by
    rw [← setLIntegral_Ioi_gaussian (hN0 x), ← lintegral_const_mul _ hwm,
      setLIntegral_congr Ioi_ae_eq_Ici, ← lintegral_indicator measurableSet_Ici]
    rfl
  have h2 {r : ℝ} (hr : 0 < r) : ∫⁻ x, H (x, r) =
      w r * ENNReal.ofReal (r ^ (finrank ℝ E + k)) * ∫⁻ x in L, φ x := by
    have hmap := Measure.map_addHaar_smul (volume : Measure E) (inv_pos.2 hr).ne'
    rw [inv_pow, inv_inv, abs_of_pos (pow_pos hr _)] at hmap
    have h3 (x : E) : H (x, r) = w r * ENNReal.ofReal (r ^ k) * L.indicator φ (r⁻¹ • x) := by
      have h4 : φ x = ENNReal.ofReal (r ^ k) * φ (r⁻¹ • x) := by
        rw [← hk r hr, smul_inv_smul₀ hr.ne']
      by_cases hx : N x ≤ r
      · rw [hH, indicator_of_mem (show (x, r) ∈ {p : E × ℝ | N p.1 ≤ p.2} from hx),
          indicator_of_mem ((hL r hr x).1 hx), h4]
        ring
      · rw [hH, indicator_of_notMem (show (x, r) ∉ {p : E × ℝ | N p.1 ≤ p.2} from hx),
          indicator_of_notMem (fun h ↦ hx ((hL r hr x).2 h)), mul_zero]
    simp_rw [h3]
    have hsm : Measurable fun x : E ↦ r⁻¹ • x := measurable_const_smul _
    have h4 : Measurable fun x : E ↦ L.indicator φ (r⁻¹ • x) := (hφ.indicator hLm).comp hsm
    rw [lintegral_const_mul _ h4, ← lintegral_map (hφ.indicator hLm) hsm, hmap,
      lintegral_smul_measure, lintegral_indicator hLm, smul_eq_mul, pow_add,
      ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    ring
  have h5 : ∫⁻ r in (Ioi (0 : ℝ))ᶜ, ∫⁻ x, H (x, r) = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioi.compl fun r hr ↦ ?_
    have hr' : r ≤ 0 := not_lt.1 hr
    have h6 : w r = 0 :=
      ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hr' (exp_pos _).le)
    have h7 (x : E) : H (x, r) = 0 := by
      rw [hH, indicator_apply]
      simp [h6]
    simp [h7]
  calc ∫⁻ x, φ x * ENNReal.ofReal (exp (-(N x ^ 2 / 2)))
      = ∫⁻ x, ∫⁻ r, H (x, r) := lintegral_congr fun x ↦ (h1 x).symm
    _ = ∫⁻ r, ∫⁻ x, H (x, r) := lintegral_lintegral_swap hHm.aemeasurable
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x, H (x, r) := by
      rw [← lintegral_add_compl _ measurableSet_Ioi, h5, add_zero]
    _ = ∫⁻ r in Ioi (0 : ℝ), w r * ENNReal.ofReal (r ^ (finrank ℝ E + k)) * ∫⁻ x in L, φ x :=
      setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ h2 hr
    _ = _ := lintegral_mul_const _ (by fun_prop)

private theorem lintegral_exp_eq {N : E → ℝ} (hN : Measurable N) (hN0 : ∀ x, 0 ≤ N x)
    {L : Set E} (hL : ∀ r, 0 < r → ∀ x, N x ≤ r ↔ r⁻¹ • x ∈ L) :
    ∫⁻ x, ENNReal.ofReal (exp (-(N x ^ 2 / 2))) = dilateFactor (finrank ℝ E) * volume L := by
  simpa using lintegral_mul_exp_eq hN hN0 hL (φ := fun _ ↦ 1) measurable_const (k := 0) (by simp)

variable (E) in
private theorem dilateFactor_mul_volume_closedBall :
    (dilateFactor (finrank ℝ E) * volume (closedBall (0 : E) 1)) ^ 2 =
      ENNReal.ofReal ((2 * π) ^ finrank ℝ E) := by
  rw [← lintegral_exp_eq (N := fun x : E ↦ ‖x‖) measurable_norm norm_nonneg fun r hr x ↦ by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_eq_abs, abs_of_pos hr,
      inv_mul_le_one₀ hr]]
  have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := 1 / 2) (by norm_num)
  have h2 : ∀ x : E, -(‖x‖ ^ 2 / 2) = -(1 / 2) * ‖x‖ ^ 2 := fun x ↦ by ring
  have h0 : (0 : ℝ) < π / (1 / 2) := by positivity
  have h3 : Integrable fun x : E ↦ exp (-(1 / 2) * ‖x‖ ^ 2) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [h1]
    exact (rpow_pos_of_pos h0 _).ne'
  simp_rw [h2]
  rw [← ofReal_integral_eq_lintegral_ofReal h3 (.of_forall fun x ↦ (exp_pos _).le), h1,
    ← ENNReal.ofReal_pow (rpow_nonneg h0.le _), ← rpow_natCast, ← rpow_mul h0.le,
    Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, rpow_natCast]
  congr 2
  ring

/-! ### The inequality for convex bodies -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gauge_le_iff (hc : Convex ℝ K) (hcl : IsClosed K) (h0 : K ∈ 𝓝 (0 : E)) (r : ℝ)
    (hr : 0 < r) (x : E) : gauge K x ≤ r ↔ r⁻¹ • x ∈ K := by
  conv_rhs => rw [← hcl.closure_eq, ← gauge_le_one_iff_mem_closure hc h0,
    gauge_smul_of_nonneg (inv_nonneg.2 hr.le), smul_eq_mul, inv_mul_le_one₀ hr]

/-- The case in which the origin is an interior point. -/
private theorem volume_mul_le_of_mem_interior (hK : IsCompact K) (hc : Convex ℝ K)
    (h0 : (0 : E) ∈ interior K) (hx : ∫ x in K, x = 0) :
    volume K * volume (InnerProductSpace.oneSidedPolar K) ≤ volume (closedBall (0 : E) 1) ^ 2 := by
  set C : ConvexBody E := ⟨K, hc, hK, ⟨0, interior_subset h0⟩⟩ with hC
  set K' := InnerProductSpace.oneSidedPolar K with hK'
  have hc' : Convex ℝ K' := InnerProductSpace.convex_oneSidedPolar K
  have hcl' : IsClosed K' := InnerProductSpace.isClosed_oneSidedPolar K
  have hn : K ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.1 h0
  have hn' : K' ∈ 𝓝 (0 : E) := by
    have h1 := C.zero_mem_interior_polarBody h0
    rw [ConvexBody.coe_polarBody] at h1
    exact mem_interior_iff_mem_nhds.1 h1
  have hL := gauge_le_iff hc hK.isClosed hn
  have hL' := gauge_le_iff hc' hcl' hn'
  have hm : Measurable (gauge K) := (continuous_gauge hc hn).measurable
  have hm' : Measurable (gauge K') := (continuous_gauge hc' hn').measurable
  set f : E → ℝ := fun x ↦ exp (-(gauge K x ^ 2 / 2)) with hf
  set g : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (exp (-(gauge K' y ^ 2 / 2))) with hg
  have hfm : Measurable f := by fun_prop
  have hf0 (x : E) : 0 ≤ f x := (exp_pos _).le
  have hfI : ∫⁻ x, ENNReal.ofReal (f x) = dilateFactor (finrank ℝ E) * volume K :=
    lintegral_exp_eq hm (fun x ↦ gauge_nonneg x) hL
  have hgI : ∫⁻ y, g y = dilateFactor (finrank ℝ E) * volume K' :=
    lintegral_exp_eq hm' (fun x ↦ gauge_nonneg x) hL'
  have hfi : Integrable f := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hf0), hfI]
    exact ENNReal.mul_lt_top (dilateFactor_ne_top _).lt_top hK.measure_lt_top
  have hxi : Integrable fun x ↦ f x • x := by
    refine ⟨(hfm.smul measurable_id).aestronglyMeasurable, ?_⟩
    have h1 := lintegral_mul_exp_eq hm (fun x ↦ gauge_nonneg x) hL (φ := fun x ↦ ‖x‖ₑ)
      measurable_eNorm (k := 1) fun r hr x ↦ by
        rw [eNorm_smul, pow_one, Real.eNorm_of_nonneg hr.le]
    have h2 : ∫⁻ x in K, ‖x‖ₑ < ∞ := (continuous_id.continuousOn.integrableOn_compact hK).2
    have h3 (x : E) : ‖f x • x‖ₑ = ‖x‖ₑ * ENNReal.ofReal (exp (-(gauge K x ^ 2 / 2))) := by
      rw [eNorm_smul, Real.eNorm_of_nonneg (hf0 x), mul_comm]
    rw [HasFiniteIntegral]
    simp_rw [h3]
    rw [h1]
    exact ENNReal.mul_lt_top (dilateFactor_ne_top _).lt_top h2
  -- The centre of gravity of `f` is the origin.
  have hbar : ∫ x, f x • x = 0 := by
    refine ext_inner_left ℝ fun u ↦ ?_
    have hKi : IntegrableOn (fun x : E ↦ x) K := continuous_id.continuousOn.integrableOn_compact hK
    rw [inner_zero_right, ← integral_inner hxi]
    have h1 : ∫ x in K, ⟪u, x⟫ = 0 := by rw [integral_inner hKi, hx, inner_zero_right]
    have h2 (v : E) : ∫⁻ x, ENNReal.ofReal ⟪v, f x • x⟫ =
        dilateFactor (finrank ℝ E + 1) * ∫⁻ x in K, ENNReal.ofReal ⟪v, x⟫ := by
      rw [← lintegral_mul_exp_eq hm (fun x ↦ gauge_nonneg x) hL (by fun_prop) (k := 1)
        fun r hr x ↦ by rw [real_inner_smul_right, pow_one, ENNReal.ofReal_mul hr.le]]
      refine lintegral_congr fun x ↦ ?_
      rw [real_inner_smul_right, ENNReal.ofReal_mul (hf0 x), mul_comm]
    have h3 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hKi.const_inner (𝕜 := ℝ) u)
    rw [h1] at h3
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hxi.const_inner (𝕜 := ℝ) u)]
    simp_rw [← inner_neg_left] at h3 ⊢
    rw [h2, h2, ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub, ← h3, mul_zero]
  have hfg (x y : E) : ENNReal.ofReal (f x) * g y ≤ ENNReal.ofReal (exp (-⟪x, y⟫)) := by
    rw [hg, ← ENNReal.ofReal_mul (hf0 x), hf, ← exp_add]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    have h1 (ε : ℝ) (hε : ε ∈ Ioi (0 : ℝ)) :
        ⟪x, y⟫ ≤ (gauge K x + ε) * (gauge K' y + ε) := by
      have hε' : 0 < ε := hε
      have hr : 0 < gauge K x + ε := add_pos_of_nonneg_of_pos (gauge_nonneg x) hε'
      have hs : 0 < gauge K' y + ε := add_pos_of_nonneg_of_pos (gauge_nonneg y) hε'
      have h2 := (hL _ hr x).1 (by linarith)
      have h3 := (hL' _ hs y).1 (by linarith)
      have h4 := InnerProductSpace.mem_oneSidedPolar.1 h3 _ h2
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv,
        inv_mul_le_one₀ (mul_pos hr hs)] at h4
      exact h4
    have h2 : ⟪x, y⟫ ≤ gauge K x * gauge K' y := by
      have h3 : Tendsto (fun ε ↦ (gauge K x + ε) * (gauge K' y + ε)) (𝓝[>] 0)
          (𝓝 ((gauge K x + 0) * (gauge K' y + 0))) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      rw [add_zero, add_zero] at h3
      exact ge_of_tendsto h3 (eventually_mem_nhdsWithin.mono h1)
    nlinarith [sq_nonneg (gauge K x - gauge K' y)]
  have key := ofReal_integral_mul_lintegral_le_two_pi_pow hf0 hfi hxi hbar (by fun_prop) hfg
  rw [ofReal_integral_eq_lintegral_ofReal hfi (.of_forall hf0), hfI, hgI,
    ← dilateFactor_mul_volume_closedBall E] at key
  set c := dilateFactor (finrank ℝ E) with hcdef
  have hct : c ≠ ∞ := dilateFactor_ne_top _
  have hc0 : c ≠ 0 := by
    intro h
    have h1 := dilateFactor_mul_volume_closedBall E
    rw [← hcdef, h, zero_mul, zero_pow two_ne_zero, eq_comm, ENNReal.ofReal_eq_zero] at h1
    exact absurd h1 (not_le.2 (by positivity))
  rw [mul_pow, show c * volume K * (c * volume K') = c ^ 2 * (volume K * volume K') by ring] at key
  exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero 2 hc0) (ENNReal.pow_ne_top hct)).1 key

/-- The centre of gravity of a convex body is an interior point. -/
private theorem zero_mem_interior_of_integral_eq_zero (hK : IsCompact K) (hc : Convex ℝ K)
    (hv : volume K ≠ 0) (hx : ∫ x in K, x = 0) : (0 : E) ∈ interior K := by
  by_contra h0
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior h0
  rw [map_zero] at hφ
  have hKi : IntegrableOn (fun x : E ↦ x) K := continuous_id.continuousOn.integrableOn_compact hK
  have hae : ∀ᵐ x ∂volume.restrict K, φ x < 0 := by
    rw [← Measure.restrict_congr_set
      (interior_ae_eq_of_null_frontier (hc.addHaar_frontier volume))]
    exact (ae_restrict_iff' isOpen_interior.measurableSet).2 (.of_forall hφ)
  have h1 : ∫ x in K, -φ x = 0 := by
    rw [integral_neg, φ.integral_comp_comm hKi, hx, map_zero, neg_zero]
  rw [integral_eq_zero_iff_of_nonneg_ae (hae.mono fun x h ↦ (neg_pos.2 h).le)
    (φ.integrable_comp hKi).neg] at h1
  have h2 : ∀ᵐ x ∂volume.restrict K, False := by
    filter_upwards [hae, h1] with x hx1 hx2
    have hx3 : -φ x = 0 := hx2
    linarith
  rw [ae_iff] at h2
  simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at h2
  exact hv h2

/-- **The Blaschke–Santaló inequality** (J. Matoušek, *Lectures on Discrete Geometry*,
Section 13.2). Let `K` be a compact convex set in a Euclidean space whose centre of gravity is the
origin. Then the product of the volumes of `K` and of its polar `{y | ⟪x, y⟫ ≤ 1 for all x ∈ K}` is
at most the square of the volume of the unit ball. -/
theorem volume_mul_volume_oneSidedPolar_le (hK : IsCompact K) (hc : Convex ℝ K)
    (hx : ∫ x in K, x = 0) :
    volume K * volume (InnerProductSpace.oneSidedPolar K) ≤ volume (closedBall (0 : E) 1) ^ 2 := by
  by_cases hv : volume K = 0
  · rw [hv, zero_mul]
    exact zero_le
  · exact volume_mul_le_of_mem_interior hK hc
      (zero_mem_interior_of_integral_eq_zero hK hc hv hx) hx

/-- **The Blaschke–Santaló inequality for symmetric bodies** (J. Matoušek, *Lectures on Discrete
Geometry*, Section 13.2). If `K` is a compact convex set with `K = -K`, then the product of the
volumes of `K` and of its polar is at most the square of the volume of the unit ball. -/
theorem volume_mul_volume_oneSidedPolar_le_of_neg_mem (hK : IsCompact K) (hc : Convex ℝ K)
    (hs : ∀ x ∈ K, -x ∈ K) :
    volume K * volume (InnerProductSpace.oneSidedPolar K) ≤ volume (closedBall (0 : E) 1) ^ 2 := by
  refine volume_mul_volume_oneSidedPolar_le hK hc ?_
  have h1 : (fun x : E ↦ -x) ⁻¹' K = K := by
    ext x
    exact ⟨fun h ↦ by simpa using hs _ h, fun h ↦ hs x h⟩
  have h2 := (Measure.measurePreserving_neg (volume : Measure E)).setIntegral_preimage_emb
    (MeasurableEquiv.neg E).measurableEmbedding (fun x ↦ x) K
  rw [h1, integral_neg] at h2
  have h3 : (2 : ℝ) • ∫ x in K, x = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h2]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- **The Blaschke–Santaló inequality for the polar with respect to the centre of gravity**
(J. Matoušek, *Lectures on Discrete Geometry*, Section 13.2). Let `K` be a compact convex set and
let `z` be its centre of gravity. Then the product of the volumes of `K` and of
`{y | ⟪x - z, y⟫ ≤ 1 for all x ∈ K}` is at most the square of the volume of the unit ball. -/
theorem volume_mul_volume_polar_centroid_le (hK : IsCompact K) (hc : Convex ℝ K) :
    volume K * volume {y : E | ∀ x ∈ K, ⟪x - ⨍ z in K, z, y⟫ ≤ 1} ≤
      volume (closedBall (0 : E) 1) ^ 2 := by
  by_cases hv : volume K = 0
  · rw [hv, zero_mul]
    exact zero_le
  set z := ⨍ z in K, z with hz
  have hKi : IntegrableOn (fun x : E ↦ x) K := continuous_id.continuousOn.integrableOn_compact hK
  have hmp := measurePreserving_sub_right (volume : Measure E) z
  have hemb := (MeasurableEquiv.subRight z).measurableEmbedding
  set K' : Set E := (fun x ↦ x - z) '' K with hK'
  have hpre : (fun x ↦ x - z) ⁻¹' K' = K := preimage_image_eq _ (sub_left_injective)
  have h1 : volume K' = volume K := by
    rw [← hmp.measure_preimage_emb hemb, hpre]
  have h2 : ∫ x in K', x = 0 := by
    rw [← hmp.setIntegral_preimage_emb hemb, hpre,
      integral_sub hKi (integrableOn_const hK.measure_lt_top.ne), setIntegral_const, hz,
      setAverage_eq, smul_inv_smul₀, sub_self]
    exact (ENNReal.toReal_pos hv hK.measure_lt_top.ne).ne'
  have h3 : InnerProductSpace.oneSidedPolar K' = {y : E | ∀ x ∈ K, ⟪x - z, y⟫ ≤ 1} := by
    ext y
    simp [hK', InnerProductSpace.mem_oneSidedPolar]
  have h4 := volume_mul_volume_oneSidedPolar_le (hK.image (by fun_prop : Continuous fun x ↦ x - z))
    (by simpa only [sub_eq_add_neg, add_comm] using hc.translate (-z)) h2
  rwa [← hK', h1, h3] at h4

end TopComb
