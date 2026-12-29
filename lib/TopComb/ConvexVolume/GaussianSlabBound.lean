module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TopComb.ConvexVolume.SlabComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Lebesgue.GaussianBall

/-!
# A lower bound for the volume of an intersection of slabs with free parameters

Let `K` be the intersection of the slabs `{x | |⟪u i, x⟫| ≤ 1}` in a Euclidean space of dimension
`n`. By the comparison of `TopComb.ConvexVolume.SlabComparison`, the volume of `K` is at least the
integral of `∏ c i exp (-λ i |⟪u i, x⟫| ^ p)`, if `c i ≤ 1` and each factor has integral at most
`2` on the line. By Jensen's inequality for a Gaussian density the integral of `exp (-G)` is at
least `exp (n / 2 - ∫ G(x) exp (-π ‖x‖ ^ 2) dx)`. The moments of the Gaussian density are
`∫ |⟪u, x⟫| ^ p exp (-π ‖x‖ ^ 2) dx = ‖u‖ ^ p m(p)`, where
`m(p) = π ^ (-(p + 1) / 2) Γ((p + 1) / 2)`.

## Main results

* `TopComb.gaussianMoment`: the number `m(p)`.
* `TopComb.integral_abs_inner_rpow_mul_exp`: the moments of the Gaussian density.
* `TopComb.exp_sub_integral_le_lintegral_exp_neg`: Jensen's inequality for the Gaussian density.
* `TopComb.le_volume_slabs`: the lower bound for the volume of `K`.
-/

public section

open MeasureTheory Set Module Real
open scoped ENNReal RealInnerProductSpace

namespace TopComb

/-- The absolute moment `∫ |t| ^ p exp (-π t ^ 2) dt` of the Gaussian density on the line. -/
@[expose] noncomputable def gaussianMoment (p : ℝ) : ℝ :=
  π ^ (-(p + 1) / 2) * Gamma ((p + 1) / 2)

theorem gaussianMoment_pos {p : ℝ} (hp : 0 < p) : 0 < gaussianMoment p :=
  mul_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos (by linarith))

theorem gaussianMoment_two : gaussianMoment 2 = 1 / (2 * π) := by
  have h : Gamma ((2 + 1) / 2) = √π / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    ring
  have h2 : π ^ (-(2 + 1) / 2 : ℝ) = π⁻¹ * (√π)⁻¹ := by
    rw [show (-(2 + 1) / 2 : ℝ) = -1 + -(1 / 2) by norm_num, rpow_add pi_pos, rpow_neg_one,
      rpow_neg pi_pos.le, sqrt_eq_rpow]
  rw [gaussianMoment, h, h2]
  have : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  field_simp

private theorem integral_abs_rpow_mul_exp {p : ℝ} (hp : 0 < p) :
    ∫ t : ℝ, |t| ^ p * exp (-π * |t| ^ (2 : ℝ)) = gaussianMoment p := by
  rw [integral_comp_abs (f := fun t ↦ t ^ p * exp (-π * t ^ (2 : ℝ))),
    integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) pi_pos, gaussianMoment]
  ring

private theorem lintegral_abs_rpow_mul_exp {p : ℝ} (hp : 0 < p) :
    ∫⁻ t : ℝ, ENNReal.ofReal (|t| ^ p * exp (-π * t ^ 2)) = ENNReal.ofReal (gaussianMoment p) := by
  have h := integral_abs_rpow_mul_exp hp
  rw [← h, ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_integral_ne_zero (h ▸ (gaussianMoment_pos hp).ne'))
    (.of_forall fun t ↦ by positivity)]
  refine lintegral_congr fun t ↦ ?_
  rw [rpow_two, sq_abs]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem lintegral_abs_inner_rpow {p : ℝ} (hp : 0 < p) (u : E) :
    ∫⁻ x : E, ENNReal.ofReal (|⟪u, x⟫| ^ p * exp (-π * ‖x‖ ^ 2)) =
      ENNReal.ofReal (‖u‖ ^ p * gaussianMoment p) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [zero_rpow hp.ne']
  set a := ‖u‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 hu
  set e := a⁻¹ • u with he
  have he1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha0.ne']
  have hue : u = a • e := by rw [he, smul_inv_smul₀ ha0.ne']
  have hm : Measurable fun x : E ↦ ENNReal.ofReal (|⟪u, x⟫| ^ p * exp (-π * ‖x‖ ^ 2)) := by
    fun_prop
  rw [lintegral_eq_lintegral_height he1 hm]
  have h1 (r : ℝ) : ∫⁻ y : (ℝ ∙ e)ᗮ, ENNReal.ofReal
      (|⟪u, (y : E) + r • e⟫| ^ p * exp (-π * ‖(y : E) + r • e‖ ^ 2)) =
        ENNReal.ofReal (a ^ p) * ENNReal.ofReal (|r| ^ p * exp (-π * r ^ 2)) := by
    have h2 (y : (ℝ ∙ e)ᗮ) : ENNReal.ofReal
        (|⟪u, (y : E) + r • e⟫| ^ p * exp (-π * ‖(y : E) + r • e‖ ^ 2)) =
          ENNReal.ofReal (a ^ p) * ENNReal.ofReal (|r| ^ p * exp (-π * r ^ 2)) *
            ENNReal.ofReal (exp (-π * ‖y‖ ^ 2)) := by
      have h3 : ⟪(y : E), r • e⟫ = 0 := by
        rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.2,
          mul_zero]
      have h4 : ‖(y : E) + r • e‖ ^ 2 = ‖y‖ ^ 2 + r ^ 2 := by
        rw [norm_add_sq_real, h3, norm_smul, he1, mul_one, norm_eq_abs, sq_abs, Submodule.norm_coe]
        ring
      have h5 : ⟪u, (y : E) + r • e⟫ = a * r := by
        conv_lhs => rw [hue]
        rw [real_inner_smul_left, inner_add_smul_eq he1]
      rw [h4, h5, abs_mul, abs_of_pos ha0, mul_rpow ha0.le (abs_nonneg r), mul_add, exp_add,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    simp only [h2]
    rw [lintegral_const_mul _ (by fun_prop), TauCeti.lintegral_ofReal_exp_neg_pi_mul_sq_norm,
      mul_one]
  simp only [h1]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_abs_rpow_mul_exp hp,
    ← ENNReal.ofReal_mul (by positivity)]

theorem integrable_abs_inner_rpow_mul_exp {p : ℝ} (hp : 0 < p) (u : E) :
    Integrable fun x : E ↦ |⟪u, x⟫| ^ p * exp (-π * ‖x‖ ^ 2) := by
  refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ by positivity), lintegral_abs_inner_rpow hp]
  exact ENNReal.ofReal_lt_top

/-- **Moments of the Gaussian density**: `∫ |⟪u, x⟫| ^ p exp (-π ‖x‖ ^ 2) dx = ‖u‖ ^ p m(p)`. -/
theorem integral_abs_inner_rpow_mul_exp {p : ℝ} (hp : 0 < p) (u : E) :
    ∫ x : E, |⟪u, x⟫| ^ p * exp (-π * ‖x‖ ^ 2) = ‖u‖ ^ p * gaussianMoment p := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ by positivity)
    (integrable_abs_inner_rpow_mul_exp hp u).1, lintegral_abs_inner_rpow hp,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (gaussianMoment_pos hp).le)]

private theorem integrable_exp_and_integral :
    Integrable (fun x : E ↦ exp (-π * ‖x‖ ^ 2)) ∧ ∫ x : E, exp (-π * ‖x‖ ^ 2) = 1 := by
  have h := TauCeti.lintegral_ofReal_exp_neg_pi_mul_sq_norm (E := E)
  have h1 : Integrable (fun x : E ↦ exp (-π * ‖x‖ ^ 2)) := by
    refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ by positivity), h]
    exact ENNReal.one_lt_top
  refine ⟨h1, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ by positivity) h1.1, h,
    ENNReal.toReal_one]

private theorem integrable_sq_and_integral :
    Integrable (fun x : E ↦ ‖x‖ ^ 2 * exp (-π * ‖x‖ ^ 2)) ∧
      ∫ x : E, ‖x‖ ^ 2 * exp (-π * ‖x‖ ^ 2) = finrank ℝ E / (2 * π) := by
  have h (x : E) : ‖x‖ ^ 2 * exp (-π * ‖x‖ ^ 2) =
      ∑ i, |⟪stdOrthonormalBasis ℝ E i, x⟫| ^ (2 : ℝ) * exp (-π * ‖x‖ ^ 2) := by
    rw [← Finset.sum_mul]
    congr 1
    rw [← (stdOrthonormalBasis ℝ E).sum_sq_inner_right x]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [rpow_two, sq_abs]
  simp only [h]
  refine ⟨integrable_finsetSum _ fun i _ ↦ integrable_abs_inner_rpow_mul_exp two_pos _, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ integrable_abs_inner_rpow_mul_exp two_pos _]
  simp only [integral_abs_inner_rpow_mul_exp two_pos, OrthonormalBasis.norm_eq_one, one_rpow,
    one_mul, gaussianMoment_two, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private theorem ofReal_integral_le_lintegral {f : E → ℝ} (hf : Integrable f) :
    ENNReal.ofReal (∫ x, f x) ≤ ∫⁻ x, ENNReal.ofReal (f x) := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ENNReal.ofReal_toReal_le

/-- **Jensen's inequality for the Gaussian density**: the integral of `exp (-G)` over a Euclidean
space of dimension `n` is at least `exp (n / 2 - ∫ G(x) exp (-π ‖x‖ ^ 2) dx)`. -/
theorem exp_sub_integral_le_lintegral_exp_neg {G : E → ℝ}
    (hG : Integrable fun x ↦ G x * exp (-π * ‖x‖ ^ 2)) :
    ENNReal.ofReal (exp (finrank ℝ E / 2 - ∫ x, G x * exp (-π * ‖x‖ ^ 2))) ≤
      ∫⁻ x, ENNReal.ofReal (exp (-G x)) := by
  set c := finrank ℝ E / 2 - ∫ x, G x * exp (-π * ‖x‖ ^ 2) with hc
  obtain ⟨h1, h1'⟩ := integrable_exp_and_integral (E := E)
  obtain ⟨h2, h2'⟩ := integrable_sq_and_integral (E := E)
  have h3 : Integrable fun x : E ↦ exp c * ((1 - c) * exp (-π * ‖x‖ ^ 2) -
      G x * exp (-π * ‖x‖ ^ 2) + π * (‖x‖ ^ 2 * exp (-π * ‖x‖ ^ 2))) :=
    (((h1.const_mul _).sub hG).add (h2.const_mul _)).const_mul _
  have h4 : ∫ x : E, exp c * ((1 - c) * exp (-π * ‖x‖ ^ 2) -
      G x * exp (-π * ‖x‖ ^ 2) + π * (‖x‖ ^ 2 * exp (-π * ‖x‖ ^ 2))) = exp c := by
    have h5 := integral_add ((h1.const_mul (1 - c)).sub hG) (h2.const_mul π)
    have h6 := integral_sub (h1.const_mul (1 - c)) hG
    simp only [Pi.sub_apply] at h5
    rw [integral_const_mul, h5, h6, integral_const_mul, integral_const_mul, h1', h2']
    have : π * (finrank ℝ E / (2 * π)) = finrank ℝ E / 2 := by field_simp
    rw [this, hc]
    ring
  rw [← h4]
  refine (ofReal_integral_le_lintegral h3).trans (lintegral_mono fun x ↦
    ENNReal.ofReal_le_ofReal ?_)
  have h5 := add_one_le_exp (-G x + π * ‖x‖ ^ 2 - c)
  calc exp c * ((1 - c) * exp (-π * ‖x‖ ^ 2) - G x * exp (-π * ‖x‖ ^ 2) +
        π * (‖x‖ ^ 2 * exp (-π * ‖x‖ ^ 2)))
      = exp c * exp (-π * ‖x‖ ^ 2) * ((-G x + π * ‖x‖ ^ 2 - c) + 1) := by ring
    _ ≤ exp c * exp (-π * ‖x‖ ^ 2) * exp (-G x + π * ‖x‖ ^ 2 - c) := by gcongr
    _ = exp (-G x) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring

private theorem lintegral_smul_eq {s : ℝ} (hs : 0 < s) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ENNReal.ofReal (s ^ finrank ℝ E) * ∫⁻ x, f (s • x) := by
  have hn : (0 : ℝ) < s ^ finrank ℝ E := by positivity
  rw [← lintegral_map hf (measurable_const_smul s), Measure.map_addHaar_smul volume hs.ne',
    lintegral_smul_measure, smul_eq_mul, ← mul_assoc, abs_of_pos (by positivity),
    ← ENNReal.ofReal_mul hn.le, mul_inv_cancel₀ hn.ne', ENNReal.ofReal_one, one_mul]

variable {ι : Type*} [Fintype ι]

private theorem le_lintegral_exp_neg_sum {p : ℝ} (hp : 0 < p) (l : ι → ℝ) (u : ι → E) {s : ℝ}
    (hs : 0 < s) :
    ENNReal.ofReal (s ^ finrank ℝ E * exp (finrank ℝ E / 2 -
        s ^ p * gaussianMoment p * ∑ i, l i * ‖u i‖ ^ p)) ≤
      ∫⁻ x : E, ENNReal.ofReal (exp (-∑ i, l i * |⟪u i, x⟫| ^ p)) := by
  have hG (x : E) : (∑ i, l i * |⟪u i, s • x⟫| ^ p) * exp (-π * ‖x‖ ^ 2) =
      ∑ i, l i * s ^ p * (|⟪u i, x⟫| ^ p * exp (-π * ‖x‖ ^ 2)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, abs_mul, abs_of_pos hs, mul_rpow hs.le (abs_nonneg _)]
    ring
  have h1 (i : ι) : Integrable fun x : E ↦ l i * s ^ p * (|⟪u i, x⟫| ^ p * exp (-π * ‖x‖ ^ 2)) :=
    (integrable_abs_inner_rpow_mul_exp hp _).const_mul _
  have h := exp_sub_integral_le_lintegral_exp_neg (E := E)
    (G := fun x ↦ ∑ i, l i * |⟪u i, s • x⟫| ^ p) (by
      simp only [hG]
      exact integrable_finsetSum _ fun i _ ↦ h1 i)
  simp only [hG] at h
  rw [integral_finsetSum _ fun i _ ↦ h1 i] at h
  simp only [integral_const_mul, integral_abs_inner_rpow_mul_exp hp] at h
  rw [lintegral_smul_eq hs (by fun_prop), ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl (le_trans (le_of_eq ?_) h)
  have h2 : s ^ p * gaussianMoment p * ∑ i, l i * ‖u i‖ ^ p =
      ∑ i, l i * s ^ p * (‖u i‖ ^ p * gaussianMoment p) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h2]

private theorem concaveOn_neg_mul_abs_rpow {p l : ℝ} (hp : 1 ≤ p) (hl : 0 ≤ l) :
    ConcaveOn ℝ univ fun t : ℝ ↦ -(l * |t| ^ p) := by
  have h : ConvexOn ℝ univ fun t : ℝ ↦ |t| ^ p := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    refine le_trans ?_ ((convexOn_rpow hp).2 (abs_nonneg x) (abs_nonneg y) ha hb hab)
    refine rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
    simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x) (b * y)
  exact (h.smul hl).neg

/-- **A lower bound for the volume of an intersection of slabs.** Let `p ≥ 1`, and let `c i` and
`l i` be positive numbers with `c i ≤ 1` such that the functions `c i exp (-l i |t| ^ p)` have
integral at most `2` over the line. Then for every `s > 0` the volume of the intersection of the
slabs `{x | |⟪u i, x⟫| ≤ 1}` in a Euclidean space of dimension `n` is at least
`(∏ c i) s ^ n exp (n / 2 - s ^ p m(p) ∑ l i ‖u i‖ ^ p)`. -/
theorem le_volume_slabs {p : ℝ} (hp : 1 ≤ p) {c l : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hc1 : ∀ i, c i ≤ 1) (hl : ∀ i, 0 < l i)
    (h : ∀ i, c i * (l i ^ (-1 / p) * Gamma (1 / p + 1)) ≤ 1) (u : ι → E) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal ((∏ i, c i) * (s ^ finrank ℝ E * exp (finrank ℝ E / 2 -
        s ^ p * gaussianMoment p * ∑ i, l i * ‖u i‖ ^ p))) ≤
      volume {x : E | ∀ i, |⟪u i, x⟫| ≤ 1} := by
  have hp0 : 0 < p := by linarith
  have hint (i : ι) : ∫⁻ t : ℝ, ENNReal.ofReal (c i) * ENNReal.ofReal (exp (-(l i * |t| ^ p))) ≤
      2 := by
    have h1 : ∫ t : ℝ, exp (-(l i * |t| ^ p)) = 2 * (l i ^ (-1 / p) * Gamma (1 / p + 1)) := by
      rw [integral_comp_abs (f := fun t ↦ exp (-(l i * t ^ p))),
        ← integral_exp_neg_mul_rpow hp0 (hl i)]
      simp only [neg_mul]
    have h2 : 0 < 2 * (l i ^ (-1 / p) * Gamma (1 / p + 1)) :=
      mul_pos two_pos (mul_pos (rpow_pos_of_pos (hl i) _) (Gamma_pos_of_pos (by positivity)))
    rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_integral_ne_zero (h1 ▸ h2.ne')) (.of_forall fun t ↦ (exp_pos _).le), h1,
      ← ENNReal.ofReal_mul (hc i).le]
    refine (ENNReal.ofReal_le_ofReal (q := 2) ?_).trans (by simp)
    linarith [h i]
  refine le_trans ?_ (lintegral_prod_comp_inner_le_volume_slabs
    (F := fun i t ↦ ENNReal.ofReal (c i) * ENNReal.ofReal (exp (-(l i * |t| ^ p))))
    (fun i ↦ by fun_prop) (fun i ↦ ?_) (fun i t ↦ by simp only [abs_neg]) (fun i t ↦ ?_) hint u)
  · rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ (hc i).le)]
    refine (mul_le_mul' le_rfl (le_lintegral_exp_neg_sum hp0 l u hs)).trans (le_of_eq ?_)
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun x ↦ ?_
    rw [Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hc i).le,
      ← Finset.sum_neg_distrib, exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (exp_pos _).le]
  · exact (TauCeti.logConcave_const _).mul
      (TauCeti.logConcave_ofReal_exp_iff.2 (concaveOn_neg_mul_abs_rpow hp (hl i).le))
  · refine mul_le_one' (ENNReal.ofReal_le_one.2 (hc1 i)) (ENNReal.ofReal_le_one.2 ?_)
    exact exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (hl i).le (by positivity)))

end TopComb
