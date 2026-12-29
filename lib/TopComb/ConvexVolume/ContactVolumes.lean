module

public import TopComb.BrascampLieb.UnitDecompositions
public import TopComb.Convex.EllipsoidContactPoints
public import TopComb.ConvexVolume.ExtremalSimplices
import Mathlib.Analysis.Convex.Measure
import Mathlib.Probability.Distributions.Exponential
import TopComb.BrascampLieb.RankOne

/-!
# The volume of convex bodies whose largest inscribed ellipsoid is the unit ball

Let `K` be a convex body in an `n`-dimensional Euclidean space whose inscribed ellipsoid of largest
volume is the unit ball. By a theorem of K. Ball the volume of `K` is at most that of the regular
simplex circumscribed about the unit ball, and if `K` is symmetric about the origin, then it is at
most `2 ^ n`, the volume of the circumscribed cube.

By John's theorem there are contact points `uᵢ` and weights `wᵢ > 0` with `∑ wᵢ uᵢ ⊗ uᵢ = 1` and
`∑ wᵢ uᵢ = 0`, and `K` lies in the polytope `⟪uᵢ, x⟫ ≤ 1`. In the symmetric case the volume of the
polytope `|⟪uᵢ, x⟫| ≤ 1` is the integral of `∏ 1_[-1, 1](⟪uᵢ, x⟫) ^ wᵢ`, and the geometric
Brascamp–Lieb inequality bounds it by `2 ^ (∑ wᵢ) = 2 ^ n`.

In the general case the inequality is applied in `E × ℝ`. The unit vectors
`vᵢ = (-√n uᵢ, 1) / √(n + 1)` with the weights `(n + 1) wᵢ / n` are again a decomposition of the
identity. For the functions `f(t) = e ^ (-t)` on `[0, ∞)`, with integral one, the product at
`(x, r)` is `e ^ (-√(n + 1) r)` if `x` lies in the polytope dilated by `r / √n` and zero otherwise.

## Main results

* `TopComb.IsContactDecomposition.volume_le_two_pow`: symmetric convex bodies.
* `TopComb.IsContactDecomposition.volume_le_regularSimplexVolume`: all convex bodies.

## References

* K. Ball, *Volume ratios and a reverse isoperimetric inequality*, J. London Math. Soc. 44 (1991),
  351–359
-/

@[expose] public section

open MeasureTheory Metric Module ProbabilityTheory Set
open scoped ENNReal Nat Pointwise RealInnerProductSpace

namespace TopComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
  {ι : Type*} [Fintype ι] {u : ι → E} {w : ι → ℝ}

/-- The contact points form a decomposition of the identity. -/
theorem IsContactDecomposition.isUnitDecomposition (h : IsContactDecomposition K u w) :
    IsUnitDecomposition u w := ⟨h.norm_eq_one, h.pos, h.sum_inner_smul⟩

/-- The unit vectors `(-√n uᵢ, 1) / √(n + 1)` in `E × ℝ`. -/
private noncomputable def coneNormal (n : ℕ) (u : E) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (-(√n / √(n + 1)) • u, 1 / √(n + 1))

private theorem inner_coneNormal (n : ℕ) (u x : E) (r : ℝ) :
    ⟪coneNormal n u, WithLp.toLp 2 (x, r)⟫ = (r - √n * ⟪u, x⟫) / √(n + 1) := by
  rw [WithLp.prod_inner_apply]
  simp only [coneNormal, real_inner_smul_left]
  simp only [Real.inner_apply]
  ring

variable [FiniteDimensional ℝ E]

private theorem IsContactDecomposition.isUnitDecomposition_coneNormal
    (h : IsContactDecomposition K u w) (hn : finrank ℝ E ≠ 0) :
    IsUnitDecomposition (fun i ↦ coneNormal (finrank ℝ E) (u i))
      fun i ↦ (finrank ℝ E + 1) / finrank ℝ E * w i := by
  set n := finrank ℝ E
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have h1 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have h2 : √(n + 1 : ℝ) ^ 2 = n + 1 := Real.sq_sqrt hn1.le
  have h3 : √(n + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn1).ne'
  refine ⟨fun i ↦ ?_, fun i ↦ mul_pos (by positivity) (h.pos i), fun y ↦ ?_⟩
  · have h4 : ‖coneNormal n (u i)‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖-(√n / √(n + 1)) • u i‖ ^ 2 + ‖1 / √(n + 1 : ℝ)‖ ^ 2 = 1
      simp only [norm_smul, h.norm_eq_one, mul_one, norm_neg, Real.norm_eq_abs, sq_abs, div_pow,
        h1, h2, one_pow]
      field_simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4
  · obtain ⟨⟨x, r⟩, rfl⟩ := (WithLp.toLp_surjective 2 (V := E × ℝ)) y
    simp only [inner_coneNormal]
    have h4 (i) : (n + 1) / n * w i * ((r - √n * ⟪u i, x⟫) / √(n + 1)) =
        (n + 1) / (n * √(n + 1)) * (r * w i) - (n + 1) / (√n * √(n + 1)) * (w i * ⟪u i, x⟫) := by
      have h5 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
      field_simp
      linear_combination -(w i * ⟪u i, x⟫) * h1
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · simp only [coneNormal, WithLp.ofLp_sum, WithLp.ofLp_smul, Prod.fst_sum, Prod.smul_fst, h4]
      have h5 : ∑ i, ((n + 1) / (n * √(n + 1)) * (r * w i) -
          (n + 1) / (√n * √(n + 1)) * (w i * ⟪u i, x⟫)) • -(√n / √(n + 1)) • u i =
          (-((n + 1) / (n * √(n + 1)) * r * (√n / √(n + 1)))) • ∑ i, w i • u i +
          ((n + 1) / (√n * √(n + 1)) * (√n / √(n + 1))) • ∑ i, (w i * ⟪u i, x⟫) • u i := by
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        module
      rw [h5, h.sum_smul_eq_zero, h.sum_inner_smul, smul_zero, zero_add]
      have h6 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
      have h7 : (n + 1) / (√n * √(n + 1)) * (√n / √(n + 1)) = (1 : ℝ) := by
        field_simp
        exact h2.symm
      rw [h7, one_smul]
    · simp only [coneNormal, WithLp.ofLp_sum, WithLp.ofLp_smul, Prod.snd_sum, Prod.smul_snd, h4,
        smul_eq_mul]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, h.sum_weights, h.sum_mul_inner]
      field_simp
      rw [h2]
      ring

variable [MeasurableSpace E] [BorelSpace E]

/-- **Symmetric convex bodies in John's position.** If the unit ball is the inscribed ellipsoid of
largest volume in a symmetric convex body `K`, then the volume of `K` is at most `2 ^ n`, the volume
of the cube circumscribed about the unit ball. The hypothesis on the ball is given in the form of a
contact decomposition. -/
theorem IsContactDecomposition.volume_le_two_pow (h : IsContactDecomposition K u w)
    (hK : Convex ℝ K) (hsymm : ∀ x ∈ K, -x ∈ K) (hB : closedBall (0 : E) 1 ⊆ K) :
    volume K ≤ 2 ^ finrank ℝ E := by
  let f : ℝ → ℝ≥0∞ := (Icc (-1 : ℝ) 1).indicator 1
  have hf : Measurable f := measurable_one.indicator measurableSet_Icc
  have h1 (i) {x : E} (hx : x ∈ K) : ⟪u i, x⟫ ∈ Icc (-1 : ℝ) 1 := by
    have h2 := inner_le_one_of_mem_frontier hK hB (h.norm_eq_one i) (h.mem_frontier i) hx
    have h3 := inner_le_one_of_mem_frontier hK hB (h.norm_eq_one i) (h.mem_frontier i) (hsymm x hx)
    rw [inner_neg_right] at h3
    exact ⟨by linarith, h2⟩
  calc volume K = ∫⁻ x in K, 1 := by simp
    _ = ∫⁻ x in K, ∏ i, f ⟪u i, x⟫ ^ w i := by
        refine (setLIntegral_congr_fun₀ (hK.nullMeasurableSet volume) fun x hx ↦ ?_).symm
        refine Finset.prod_eq_one fun i _ ↦ ?_
        simp [f, indicator_of_mem (h1 i hx)]
    _ ≤ ∫⁻ x, ∏ i, f ⟪u i, x⟫ ^ w i := setLIntegral_le_lintegral _ _
    _ ≤ ∏ i, (∫⁻ t, f t) ^ w i :=
        h.isUnitDecomposition.lintegral_prod_rpow_inner_le fun _ ↦ hf
    _ = 2 ^ finrank ℝ E := by
        have h2 : ∫⁻ t, f t = 2 := by
          rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
          norm_num
        have h3 (s : Finset ι) : ∏ i ∈ s, (2 : ℝ≥0∞) ^ w i = 2 ^ ∑ i ∈ s, w i := by
          classical
          induction s using Finset.induction with
          | empty => simp
          | insert i s hi h4 =>
            rw [Finset.prod_insert hi, Finset.sum_insert hi, h4,
              ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
        rw [h2, ← ENNReal.rpow_natCast, ← h.sum_weights, h3]

/-- **Convex bodies in John's position.** If the unit ball is the inscribed ellipsoid of largest
volume in a convex body `K`, then the volume of `K` is at most that of the regular simplex
circumscribed about the unit ball, whose vertices have the distance `n` from its centre. The
hypothesis on the ball is given in the form of a contact decomposition. -/
theorem IsContactDecomposition.volume_le_regularSimplexVolume (h : IsContactDecomposition K u w)
    (hn : finrank ℝ E ≠ 0) (hK : Convex ℝ K) (hKc : IsCompact K) (hB : closedBall (0 : E) 1 ⊆ K) :
    volume K ≤ ENNReal.ofReal
      (regularSimplexVolume (finrank ℝ E) * (finrank ℝ E : ℝ) ^ finrank ℝ E) := by
  have hd := h.isUnitDecomposition_coneNormal hn
  set n := finrank ℝ E
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  set b := √(n + 1 : ℝ)
  have hb : 0 < b := Real.sqrt_pos.2 hn1
  have hb2 : b ^ 2 = n + 1 := Real.sq_sqrt hn1.le
  let v (i) : WithLp 2 (E × ℝ) := coneNormal n (u i)
  let d (i) : ℝ := (n + 1) / n * w i
  let f : ℝ → ℝ≥0∞ := exponentialPDF 1
  have hf : Measurable f := (measurable_exponentialPDFReal 1).ennreal_ofReal
  let F (p : E × ℝ) : ℝ≥0∞ := ∏ i, f ⟪v i, WithLp.toLp 2 p⟫ ^ d i
  have hF : Measurable F := Finset.measurable_prod _ fun i _ ↦
    (hf.comp ((innerSL ℝ (v i)).continuous.measurable.comp
      (WithLp.volume_preserving_toLp E ℝ).measurable)).pow_const _
  have hF1 : ∫⁻ r, ∫⁻ x, F (x, r) ≤ 1 := by
    rw [← lintegral_prod_symm _ hF.aemeasurable]
    have h1 := (WithLp.volume_preserving_ofLp E ℝ).lintegral_comp hF
    refine h1.symm.trans_le ((hd.lintegral_prod_rpow_inner_le fun _ ↦ hf).trans_eq ?_)
    simp [f, lintegral_exponentialPDF_eq_one]
  -- the integrand on the cone over `K`
  have hval {r : ℝ} (hr : 0 < r) {x : E} (hx : x ∈ (r / √n) • K) :
      F (x, r) = ENNReal.ofReal (Real.exp (-(b * r))) := by
    obtain ⟨y, hy, rfl⟩ := hx
    have h1 (i) : 0 ≤ (r - √n * ⟪u i, (r / √n) • y⟫) / b := by
      rw [real_inner_smul_right, ← mul_assoc, mul_div_cancel₀ _ hsn.ne']
      have h2 := inner_le_one_of_mem_frontier hK hB (h.norm_eq_one i) (h.mem_frontier i) hy
      refine div_nonneg ?_ hb.le
      nlinarith
    have h2 (i) : f ⟪v i, WithLp.toLp 2 ((r / √n) • y, r)⟫ ^ d i =
        ENNReal.ofReal (Real.exp (-(d i * ((r - √n * ⟪u i, (r / √n) • y⟫) / b)))) := by
      have h3 : f ⟪v i, WithLp.toLp 2 ((r / √n) • y, r)⟫ =
          ENNReal.ofReal (Real.exp (-((r - √n * ⟪u i, (r / √n) • y⟫) / b))) := by
        rw [inner_coneNormal]
        change exponentialPDF 1 ((r - √n * ⟪u i, (r / √n) • y⟫) / b) = _
        rw [exponentialPDF_of_nonneg (h1 i), one_mul, one_mul]
      rw [h3, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 2
      ring
    change ∏ i, f ⟪v i, WithLp.toLp 2 ((r / √n) • y, r)⟫ ^ d i = _
    simp only [h2]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
      Finset.sum_neg_distrib]
    congr 3
    have h3 (i) : d i * ((r - √n * ⟪u i, (r / √n) • y⟫) / b) =
        (n + 1) / n * (r / b) * w i -
          (n + 1) / n * (√n / b) * (w i * ⟪u i, (r / √n) • y⟫) := by
      simp only [d]
      ring
    simp only [h3]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h.sum_mul_inner,
      h.sum_weights, mul_zero, sub_zero, ← hb2]
    change b ^ 2 / n * (r / b) * n = b * r
    field_simp
  -- the integral over the cone
  have hγ (r : ℝ) (hr : r ∈ Ici (0 : ℝ)) : gammaPDF (n + 1) b r *
      (ENNReal.ofReal (n ! / (b ^ (n + 1) * √n ^ n)) * volume K) ≤ ∫⁻ x, F (x, r) := by
    rcases (mem_Ici.1 hr).eq_or_lt with rfl | hr
    · have : gammaPDF (n + 1) b 0 = 0 := by
        rw [gammaPDF_of_nonneg le_rfl]
        simp [hn]
      rw [this, zero_mul]
      exact zero_le
    have hrn : 0 < r / √n := div_pos hr hsn
    have h1 : gammaPDF (n + 1) b r * ENNReal.ofReal (n ! / (b ^ (n + 1) * √n ^ n)) =
        ENNReal.ofReal (Real.exp (-(b * r))) * ENNReal.ofReal ((r / √n) ^ n) := by
      rw [gammaPDF_of_nonneg hr.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), Real.Gamma_nat_eq_factorial, add_sub_cancel_right,
        Real.rpow_natCast, ← Nat.cast_succ, Real.rpow_natCast, div_pow]
      congr 1
      field_simp
    calc gammaPDF (n + 1) b r * (ENNReal.ofReal (n ! / (b ^ (n + 1) * √n ^ n)) * volume K)
        = ENNReal.ofReal (Real.exp (-(b * r))) * volume ((r / √n) • K) := by
          rw [← mul_assoc, h1, Measure.addHaar_smul, abs_of_nonneg (by positivity), mul_assoc]
      _ = ∫⁻ x in (r / √n) • K, F (x, r) := by
          rw [← setLIntegral_const]
          exact (setLIntegral_congr_fun (hKc.smul _).measurableSet fun x hx ↦ hval hr hx).symm
      _ ≤ ∫⁻ x, F (x, r) := setLIntegral_le_lintegral _ _
  have h1 : ENNReal.ofReal (n ! / (b ^ (n + 1) * √n ^ n)) * volume K ≤ 1 := by
    refine le_trans ?_ hF1
    calc ENNReal.ofReal (n ! / (b ^ (n + 1) * √n ^ n)) * volume K
        = ∫⁻ r, gammaPDF (n + 1) b r *
            (ENNReal.ofReal (n ! / (b ^ (n + 1) * √n ^ n)) * volume K) := by
          have h2 : Measurable (gammaPDF (n + 1) b) := (measurable_gammaPDFReal _ _).ennreal_ofReal
          rw [lintegral_mul_const _ h2,
            lintegral_gammaPDF_eq_one hn1 hb, one_mul]
      _ ≤ ∫⁻ r, ∫⁻ x, F (x, r) := by
          refine lintegral_mono fun r ↦ ?_
          rcases le_or_gt 0 r with hr | hr
          · exact hγ r hr
          · dsimp only
            rw [gammaPDF_of_neg hr, zero_mul]
            exact zero_le
  have hc : 0 < n ! / (b ^ (n + 1) * √n ^ n) := by positivity
  have h2 : regularSimplexVolume n * (n : ℝ) ^ n = (n ! / (b ^ (n + 1) * √n ^ n))⁻¹ := by
    have h3 := factorial_mul_regularSimplexVolume_sq n
    have h4 := regularSimplexVolume_pos n
    have h5 : (b ^ (n + 1) * √(n : ℝ) ^ n) ^ 2 = (n + 1 : ℝ) ^ (n + 1) * (n : ℝ) ^ n := by
      rw [mul_pow, pow_right_comm, hb2, pow_right_comm, Real.sq_sqrt hn0.le]
    rw [inv_div, eq_div_iff (by positivity), ← pow_left_inj₀ (by positivity) (by positivity)
      two_ne_zero, h5]
    calc (regularSimplexVolume n * (n : ℝ) ^ n * n !) ^ 2
        = (n ! * regularSimplexVolume n) ^ 2 * ((n : ℝ) ^ n) ^ 2 := by ring
      _ = _ := by
        rw [h3]
        field_simp
  rw [h2, ENNReal.ofReal_inv_of_pos hc, ENNReal.le_inv_iff_mul_le, mul_comm]
  exact h1

end TopComb
