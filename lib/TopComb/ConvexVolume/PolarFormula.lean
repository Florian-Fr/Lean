module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Volumes in polar coordinates

Let `p` be a measurable function on the `n`-dimensional Euclidean space that is positive on the unit
sphere and satisfies `p (t x) = t p x` for `t > 0`. The volume of the set `p < 1` is the volume of
the unit ball times the mean of `p⁻ⁿ` on the unit sphere. For the norm of `ℓ_1` this gives the mean
of `(√n / ‖x‖₁)ⁿ`. Its square is at most `(8 / 3)ⁿ`: the ratio of the volume of the crosspolytope to
the volume of the ball that it contains grows only exponentially.

* `TopComb.volume_setOf_lt_one_eq_lintegral`: the formula in polar coordinates.
* `TopComb.lintegral_sum_abs_inv_pow_sq_le`: the mean for the norm of `ℓ_1`.
* `TopComb.pow_le_uniformSphereMeasure_dist_le`: a ball of radius `t ≤ 1` contains at least the
  fraction `(t / 3)ⁿ` of the unit sphere.

## References

* K. Ball, *An elementary introduction to modern convex geometry*, Flavors of Geometry, MSRI Publ.
  31 (1997), 1–58.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 14.4.
-/

public section

open MeasureTheory Metric Module TauCeti.Probability

open scoped ENNReal

namespace TopComb

section Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The volume in polar coordinates.** Let `p` be a measurable function on the `n`-dimensional
Euclidean space `E`, `n ≥ 1`, with `p (t x) = t p x` for `t > 0` and `p > 0` on the unit sphere. The
volume of the set `p < 1` is the volume of the unit ball times the mean of `p⁻ⁿ` on the sphere. -/
theorem volume_setOf_lt_one_eq_lintegral [Nontrivial E] {p : E → ℝ} (hp : Measurable p)
    (hsmul : ∀ (t : ℝ) (x : E), 0 < t → p (t • x) = t * p x) (hpos : ∀ x : E, ‖x‖ = 1 → 0 < p x) :
    volume {x | p x < 1} = volume (ball (0 : E) 1) *
      ∫⁻ u : sphere (0 : E) 1, ENNReal.ofReal (p u)⁻¹ ^ finrank ℝ E ∂uniformSphereMeasure E := by
  have hn : 0 < finrank ℝ E := finrank_pos
  have hn' : (0 : ℝ) < finrank ℝ E := by exact_mod_cast hn
  have hA : MeasurableSet {x | p x < 1} := measurableSet_lt hp measurable_const
  let C : Set (sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) := {q | (q.2 : ℝ) * p q.1 < 1}
  have hC : MeasurableSet C := measurableSet_lt (by fun_prop) measurable_const
  have h1 : volume {x | p x < 1} = ((volume : Measure E).toSphere.prod
      (Measure.volumeIoiPow (finrank ℝ E - 1))) C := by
    rw [← (Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E)).measure_preimage
      hC.nullMeasurableSet, comap_subtype_coe_apply (measurableSet_singleton _).compl]
    have h2 : (Subtype.val '' (homeomorphUnitSphereProd E ⁻¹' C) : Set E) =
        {x | p x < 1} \ {0} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨?_, y.2⟩
        have hy0 : 0 < ‖(y : E)‖ := norm_pos_iff.2 y.2
        have h3 : ‖(y : E)‖ * p (‖(y : E)‖⁻¹ • (y : E)) < 1 := by
          simpa only [Set.mem_preimage, C, Set.mem_ofPred_eq,
            homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe] using hy
        rwa [← hsmul _ _ hy0, smul_inv_smul₀ hy0.ne'] at h3
      · rintro ⟨hx, hx0⟩
        have hy0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
        refine ⟨⟨x, hx0⟩, ?_, rfl⟩
        simp only [Set.mem_preimage, C, Set.mem_ofPred_eq, homeomorphUnitSphereProd_apply_fst_coe,
          homeomorphUnitSphereProd_apply_snd_coe]
        rwa [← hsmul _ _ hy0, smul_inv_smul₀ hy0.ne']
    rw [h2, measure_sdiff_null (measure_singleton _)]
  have h2 : ∀ u : sphere (0 : E) 1, Measure.volumeIoiPow (finrank ℝ E - 1) (Prod.mk u ⁻¹' C) =
      ENNReal.ofReal (finrank ℝ E : ℝ)⁻¹ * ENNReal.ofReal (p u)⁻¹ ^ finrank ℝ E := fun u => by
    have hu : 0 < p u := hpos u (mem_sphere_zero_iff_norm.1 u.2)
    have h3 : Prod.mk u ⁻¹' C = Set.Iio (⟨(p u)⁻¹, inv_pos.2 hu⟩ : Set.Ioi (0 : ℝ)) := by
      ext r
      change (r : ℝ) * p u < 1 ↔ (r : ℝ) < (p u)⁻¹
      rw [← one_div, lt_div_iff₀ hu]
    rw [h3, Measure.volumeIoiPow_apply_Iio, ← ENNReal.ofReal_pow (inv_pos.2 hu).le,
      ← ENNReal.ofReal_mul (inv_pos.2 hn').le, Nat.sub_add_cancel hn]
    congr 1
    have h4 : ((finrank ℝ E - 1 : ℕ) : ℝ) + 1 = finrank ℝ E := by
      exact_mod_cast Nat.sub_add_cancel hn
    rw [h4]
    ring
  have hS0 : (volume : Measure E).toSphere Set.univ ≠ 0 :=
    Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  have hmeas : Measurable fun u : sphere (0 : E) 1 => ENNReal.ofReal (p u)⁻¹ ^ finrank ℝ E := by
    fun_prop
  rw [h1, Measure.prod_apply hC, lintegral_congr h2, lintegral_const_mul _ hmeas,
    uniformSphereMeasure_def, lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [Measure.toSphere_apply_univ, ENNReal.ofReal_inv_of_pos hn', ENNReal.ofReal_natCast]
  have h5 : (finrank ℝ E : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have h6 : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have h7 : volume (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  rw [ENNReal.mul_inv (.inl h5) (.inl (ENNReal.natCast_ne_top _)), mul_left_comm,
    ENNReal.mul_inv_cancel h6 h7, mul_one]

/-- **Balls on the sphere.** For a unit vector `v` of the `n`-dimensional Euclidean space and
`0 < t ≤ 1` the points of the unit sphere at distance at most `t` from `v` have measure at least
`(t / 3)ⁿ`. -/
theorem pow_le_uniformSphereMeasure_dist_le {v : E} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) :
    (t / 3) ^ finrank ℝ E ≤ (uniformSphereMeasure E).real {u | ‖(u : E) - v‖ ≤ t} := by
  have : Nontrivial E := ⟨v, 0, fun h => by simp [h] at hv⟩
  set P := uniformSphereMeasure E
  lift t to NNReal using ht.le
  obtain ⟨N, hN, hc, hcard⟩ := TauCeti.exists_finset_isCover_sphere (E := E) (η := t)
    (by exact_mod_cast ht.ne')
  have hinv : ∀ y ∈ N, P.real {u | ‖(u : E) - y‖ ≤ t} = P.real {u | ‖(u : E) - v‖ ≤ t} :=
    fun y hy => by
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 (hN hy)
    let e : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (y - v))ᗮ.reflection
    have he : e y = v := Submodule.reflection_sub (hy1.trans hv.symm)
    have hm : MeasurableSet {u : sphere (0 : E) 1 | ‖(u : E) - v‖ ≤ t} :=
      measurableSet_le (by fun_prop) measurable_const
    have h1 : P.real ((Subtype.map e fun x hx => by simpa using hx) ⁻¹'
        {u : sphere (0 : E) 1 | ‖(u : E) - v‖ ≤ t}) = P.real {u | ‖(u : E) - v‖ ≤ t} := by
      change _ = (uniformSphereMeasure E).real _
      conv_rhs => rw [← e.map_uniformSphereMeasure]
      rw [map_measureReal_apply _ hm]
      exact Continuous.measurable (by fun_prop)
    rw [← h1]
    congr 1
    ext u
    change ‖(u : E) - y‖ ≤ t ↔ ‖e u - v‖ ≤ t
    rw [← he, ← map_sub, e.norm_map]
  have h2 : (Set.univ : Set (sphere (0 : E) 1)) ⊆ ⋃ y ∈ N, {u | ‖(u : E) - y‖ ≤ t} :=
    fun u _ => by
    obtain ⟨y, hy, h⟩ := hc u.2
    refine Set.mem_biUnion hy ?_
    rw [Set.mem_ofPred_eq, ← dist_eq_norm, dist_edist]
    exact ENNReal.toReal_le_coe_of_le_coe h
  have h3 := (measureReal_mono (μ := P) h2 (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le N _)
  rw [probReal_univ, Finset.sum_congr rfl hinv, Finset.sum_const, nsmul_eq_mul] at h3
  have h4 : (N.card : ℝ) ≤ (3 / t) ^ finrank ℝ E := by
    refine hcard.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    rw [show (3 : ℝ) / t = 1 / t + 2 / t by ring]
    linarith [(one_le_div ht).2 ht1]
  have h5 := h3.trans (mul_le_mul_of_nonneg_right h4 measureReal_nonneg)
  rw [← inv_div, inv_pow, inv_eq_one_div, div_le_iff₀' (by positivity)]
  exact h5

end Polar

/-- The square of the volume ratio of the crosspolytope, by induction in steps of length two. -/
private theorem ratio_bound (n : ℕ) :
    (n : ℝ) ^ n * 4 ^ n * Real.Gamma (n / 2 + 1) ^ 2 / ((n.factorial : ℝ) ^ 2 * Real.pi ^ n) ≤
      (8 / 3) ^ n := by
  have hpi := Real.pi_pos
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h1 : Real.Gamma ((1 : ℕ) / 2 + 1) = √Real.pi / 2 := by
      rw [Nat.cast_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    rw [h1, div_pow, Real.sq_sqrt hpi.le]
    simp only [Nat.cast_one, pow_one, one_mul, Nat.factorial_one]
    rw [div_le_iff₀ (by positivity)]
    linarith
  | more n ih _ =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : Real.Gamma ((0 + 2 : ℕ) / 2 + 1) = 1 := by norm_num
      rw [h1, div_le_iff₀ (by positivity)]
      norm_num
      nlinarith [Real.pi_gt_three]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hG : Real.Gamma (((n + 2 : ℕ) : ℝ) / 2 + 1) = (n / 2 + 1) * Real.Gamma (n / 2 + 1) := by
      rw [← Real.Gamma_add_one (by positivity)]
      congr 1
      push_cast
      ring
    have hF : (((n + 2).factorial : ℕ) : ℝ) = (n + 2) * ((n + 1) * n.factorial) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    -- the quotient of two terms
    have h1 : (1 + 2 / (n : ℝ)) ^ n ≤ 7.39 := by
      have h2 : (1 + 2 / (n : ℝ)) ^ n ≤ Real.exp 2 := by
        calc (1 + 2 / (n : ℝ)) ^ n ≤ Real.exp (2 / n) ^ n := by
              refine pow_le_pow_left₀ (by positivity) ?_ n
              linarith [Real.add_one_le_exp (2 / (n : ℝ))]
          _ = Real.exp 2 := by
              rw [← Real.exp_nat_mul]
              congr 1
              field_simp
      have h3 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3] at h2
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have h2 : ((n : ℝ) + 2) ^ n = n ^ n * (1 + 2 / (n : ℝ)) ^ n := by
      rw [← mul_pow]
      congr 1
      field_simp
    have h3 : ((n : ℝ) + 2) ^ 2 * 4 / ((n + 1) ^ 2 * Real.pi ^ 2) * 7.39 ≤ (8 / 3) ^ 2 := by
      have h4 : (n : ℝ) + 2 ≤ 3 / 2 * (n + 1) := by linarith
      have h5 : ((n : ℝ) + 2) ^ 2 ≤ (3 / 2 * (n + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
      have h6 : 9.85 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h7 : (0 : ℝ) < (n + 1) ^ 2 := by positivity
      nlinarith
    have h4 : ((n + 2 : ℕ) : ℝ) ^ (n + 2) * 4 ^ (n + 2) *
        Real.Gamma (((n + 2 : ℕ) : ℝ) / 2 + 1) ^ 2 /
          (((n + 2).factorial : ℝ) ^ 2 * Real.pi ^ (n + 2)) =
        (n : ℝ) ^ n * 4 ^ n * Real.Gamma (n / 2 + 1) ^ 2 /
            ((n.factorial : ℝ) ^ 2 * Real.pi ^ n) *
          (((n : ℝ) + 2) ^ 2 * 4 / ((n + 1) ^ 2 * Real.pi ^ 2) * (1 + 2 / (n : ℝ)) ^ n) := by
      rw [hG, hF, pow_add _ n 2, pow_add _ n 2, pow_add _ n 2]
      push_cast
      rw [h2]
      have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
      field_simp
      ring
    rw [h4, pow_add]
    refine mul_le_mul ih (le_trans ?_ h3) (by positivity) (by positivity)
    gcongr

section EllOne

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **The volume ratio of the crosspolytope.** For a random unit vector `u` of `ℝⁿ` the mean of
`(√n / ‖u‖₁)ⁿ` is at most `(8 / 3)^(n / 2)`, where `‖u‖₁` is the sum of the absolute values of the
coordinates. -/
theorem lintegral_sum_abs_inv_pow_sq_le :
    (∫⁻ u : sphere (0 : EuclideanSpace ℝ ι) 1,
      ENNReal.ofReal (√(Fintype.card ι) / ∑ i, |(u : EuclideanSpace ℝ ι) i|) ^ Fintype.card ι
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι)) ^ 2 ≤
      ENNReal.ofReal ((8 / 3) ^ Fintype.card ι) := by
  set n := Fintype.card ι with hn
  have hfin : finrank ℝ (EuclideanSpace ℝ ι) = n := finrank_euclideanSpace
  let p : EuclideanSpace ℝ ι → ℝ := fun x => ∑ i, |x i|
  have hpos : ∀ x : EuclideanSpace ℝ ι, ‖x‖ = 1 → 0 < p x := fun x hx => by
    refine (Finset.sum_nonneg fun i _ => abs_nonneg _).lt_of_ne fun h => ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).1 h.symm
    have h2 : x = 0 := by
      ext i
      exact abs_eq_zero.1 (h1 i (Finset.mem_univ i))
    rw [h2, norm_zero] at hx
    exact zero_ne_one hx
  have hp : Measurable p := Continuous.measurable (by fun_prop)
  have h1 := volume_setOf_lt_one_eq_lintegral hp (fun t x ht => by
    simp only [p, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht, Finset.mul_sum]) hpos
  rw [hfin] at h1
  have h2 : volume {x : EuclideanSpace ℝ ι | p x < 1} =
      ENNReal.ofReal (2 ^ n / n.factorial) := by
    have h3 := volume_sum_rpow_lt_one ι le_rfl
    simp only [Real.rpow_one, div_one] at h3
    rw [Real.Gamma_nat_eq_factorial, show (1 : ℝ) + 1 = (1 : ℕ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial, Nat.factorial_one, Nat.cast_one, mul_one] at h3
    rw [← h3, ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).symm.measure_preimage
      (measurableSet_lt hp measurable_const).nullMeasurableSet]
    rfl
  set J := ∫⁻ u : sphere (0 : EuclideanSpace ℝ ι) 1, ENNReal.ofReal (p u)⁻¹ ^ n
    ∂uniformSphereMeasure (EuclideanSpace ℝ ι) with hJ
  have h3 : ∫⁻ u : sphere (0 : EuclideanSpace ℝ ι) 1,
      ENNReal.ofReal (√n / ∑ i, |(u : EuclideanSpace ℝ ι) i|) ^ n
        ∂uniformSphereMeasure (EuclideanSpace ℝ ι) = ENNReal.ofReal √n ^ n * J := by
    rw [hJ, ← lintegral_const_mul' _ _ (by finiteness)]
    refine lintegral_congr fun u => ?_
    rw [← mul_pow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), div_eq_mul_inv]
  rw [h2, EuclideanSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul, ← hn] at h1
  have hG : 0 < Real.Gamma (n / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hV : 0 < √Real.pi ^ n / Real.Gamma (n / 2 + 1) :=
    div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) n) hG
  have h4 : J = ENNReal.ofReal (2 ^ n / n.factorial / (√Real.pi ^ n / Real.Gamma (n / 2 + 1))) := by
    rw [ENNReal.ofReal_div_of_pos hV, h1, mul_comm, ENNReal.mul_div_cancel_right
      (ENNReal.ofReal_pos.2 hV).ne' ENNReal.ofReal_ne_top]
  rw [h3, h4, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans (ratio_bound n))
  have h5 : (√(n : ℝ) ^ n) ^ 2 = (n : ℝ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]
  have h6 : (√Real.pi ^ n) ^ 2 = Real.pi ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  have h7 : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [mul_pow, div_pow, div_pow, div_pow, h5, h6, h7]
  field_simp

end EllOne

end TopComb
