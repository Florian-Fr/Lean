module

public import TopComb.MetricAngles.EuclideanCurves
public import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Tactic.LinearCombination

/-!
# Angles in normed spaces

* `forall_hasAngle_iff_parallelogram`: **in a real normed space all angles between rays from the
  origin exist if and only if the norm satisfies the parallelogram law**, that is, if and only if it
  is the norm of an inner product. So every normed space that is not Euclidean contains two rays
  without an angle.
* `PlaneOfThreePaths`: three shortest paths `a`, `b`, `c` from one point in the plane with the
  maximum norm, such that `b` and `c` form the angle zero, `a` and `c` form the angle `π`, and `a`
  and `b` do not form an angle. So the existence of the angle with a third curve does not pass from
  a curve to another one with the same direction; only the upper angles agree
  (`TopComb.MetricAngles.upperAngle_eq_of_upperAngle_eq_zero`).

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Exercise 3.6.29 and
Proposition 3.6.37.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.MetricAngles

section Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {v w : V} {θ : ℝ}

/-- If two rays form an angle, the law of cosines holds for all pairs of points on them. -/
theorem norm_sub_sq_of_hasAngle_ray (hv : v ≠ 0) (hw : w ≠ 0)
    (h : HasAngle (fun t : ℝ => t • v) (fun t : ℝ => t • w) θ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ‖s • v - t • w‖ ^ 2 =
      s ^ 2 * ‖v‖ ^ 2 + t ^ 2 * ‖w‖ ^ 2 - 2 * (s * t) * (‖v‖ * ‖w‖ * cos θ) := by
  -- the comparison angle is constant on rays of parameters
  have hc : ∀ r > 0, compAngleAt 0 (fun t : ℝ => t • v) (fun t : ℝ => t • w) (r * s, r * t) =
      compAngleAt 0 (fun t : ℝ => t • v) (fun t : ℝ => t • w) (s, t) := fun r hr => by
    have h1 := compAngle_div_sq_mul hr.ne' 0 (dist ((0 : ℝ) • v) (s • v))
      (dist ((0 : ℝ) • w) (t • w)) (dist (s • v) (t • w))
    rw [zero_div] at h1
    rw [compAngleAt, compAngleAt, ← h1]
    simp only [zero_smul, dist_zero_left, mul_smul, norm_smul r, dist_smul₀,
      Real.norm_of_nonneg hr.le]
  have hlim : Tendsto (fun r : ℝ => (r * s, r * t)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝[>] 0) := by
    have h1 {c : ℝ} (hc : 0 < c) : Tendsto (fun r : ℝ => r * c) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using ((continuous_mul_const c).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hr hc
    exact (h1 hs).prodMk (h1 ht)
  have hθ : compAngleAt 0 (fun t : ℝ => t • v) (fun t : ℝ => t • w) (s, t) = θ :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with r hr using (hc r hr).symm)) (h.comp hlim)
  have hm := isModelTriangle_curves (γ := fun t : ℝ => t • v) (η := fun t : ℝ => t • w)
    (by simp only [zero_smul]) s t
  have h2 := hm.cos_compAngle_zero (by simpa using ⟨hs.ne', hv⟩) (by simpa using ⟨ht.ne', hw⟩)
  rw [compAngleAt] at hθ
  simp only [zero_smul, dist_zero_left, norm_smul, Real.norm_of_nonneg hs.le,
    Real.norm_of_nonneg ht.le] at h2 hθ
  rw [hθ, dist_eq_norm] at h2
  have hv' := norm_pos_iff.2 hv
  have hw' := norm_pos_iff.2 hw
  field_simp at h2
  linear_combination h2

/-- If the angles between all rays from the origin of a normed space exist, the norm satisfies the
parallelogram law. -/
theorem parallelogram_of_forall_hasAngle
    (h : ∀ v w : V, ‖v‖ = 1 → ‖w‖ = 1 → ∃ θ, HasAngle (fun t : ℝ => t • v) (fun t : ℝ => t • w) θ)
    (v w : V) : ‖v + w‖ * ‖v + w‖ + ‖v - w‖ * ‖v - w‖ = 2 * (‖v‖ * ‖v‖ + ‖w‖ * ‖w‖) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [zero_add, zero_sub, norm_neg, norm_zero]; ring
  rcases eq_or_ne (v + w) 0 with hvw | hvw
  · obtain rfl : w = -v := (neg_eq_of_add_eq_zero_right hvw).symm
    rw [hvw, sub_neg_eq_add, ← two_smul ℝ v, norm_smul, norm_neg, norm_zero, Real.norm_ofNat]
    ring
  have h' : ∃ θ, HasAngle (fun t : ℝ => t • v) (fun t : ℝ => t • (v + w)) θ := by
    obtain ⟨θ, hθ⟩ := h (‖v‖⁻¹ • v) (‖v + w‖⁻¹ • (v + w)) (norm_smul_inv_norm hv)
      (norm_smul_inv_norm hvw)
    have e {u : V} (hu : u ≠ 0) : (fun t : ℝ => t • u) = fun t => (‖u‖ * t) • ‖u‖⁻¹ • u :=
      funext fun t => by
        rw [smul_smul, mul_right_comm, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu), one_mul]
    refine ⟨θ, ?_⟩
    rw [e hv, e hvw]
    exact (hasAngle_comp_mul_iff (γ := fun t : ℝ => t • ‖v‖⁻¹ • v)
      (η := fun t : ℝ => t • ‖v + w‖⁻¹ • (v + w)) (norm_pos_iff.2 hv) (norm_pos_iff.2 hvw)).2 hθ
  obtain ⟨θ, hθ⟩ := h'
  have h1 := norm_sub_sq_of_hasAngle_ray hv hvw hθ one_pos one_pos
  have h2 := norm_sub_sq_of_hasAngle_ray hv hvw hθ two_pos one_pos
  rw [one_smul, one_smul, show v - (v + w) = -w by abel, norm_neg] at h1
  rw [one_smul, show (2 : ℝ) • v - (v + w) = v - w by rw [two_smul]; abel] at h2
  linear_combination h2 - 2 * h1

/-- **All angles between rays from the origin of a normed space exist if and only if the norm
satisfies the parallelogram law** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Exercise 3.6.29, for every dimension). -/
theorem forall_hasAngle_iff_parallelogram :
    (∀ v w : V, ‖v‖ = 1 → ‖w‖ = 1 → ∃ θ, HasAngle (fun t : ℝ => t • v) (fun t : ℝ => t • w) θ) ↔
      ∀ v w : V, ‖v + w‖ * ‖v + w‖ + ‖v - w‖ * ‖v - w‖ = 2 * (‖v‖ * ‖v‖ + ‖w‖ * ‖w‖) := by
  refine ⟨parallelogram_of_forall_hasAngle, fun h v w hv hw => ?_⟩
  let := InnerProductSpace.ofNorm ℝ h
  have hv' : v ≠ 0 := norm_pos_iff.1 (by rw [hv]; exact one_pos)
  have hw' : w ≠ 0 := norm_pos_iff.1 (by rw [hw]; exact one_pos)
  have key (u : V) : HasDerivWithinAt (fun t : ℝ => t • u) u (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).hasDerivWithinAt
  exact ⟨_, hasAngle_of_hasDerivWithinAt (by simp only [zero_smul]) hv' hw' (key v) (key w)⟩

/-- **A normed space is Euclidean, or it contains two rays without an angle** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 3.6.29). -/
theorem nonempty_innerProductSpace_or_exists_ray :
    Nonempty (InnerProductSpace ℝ V) ∨ ∃ v w : V, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
      ¬ ∃ θ, HasAngle (fun t : ℝ => t • v) (fun t : ℝ => t • w) θ := by
  by_contra! h
  exact h.1.false (InnerProductSpace.ofNorm ℝ (parallelogram_of_forall_hasAngle h.2))

end Normed

/-! ### Three shortest paths in the plane with the maximum norm -/

namespace PlaneOfThreePaths

/-- The segment `s ↦ (-s, s)`. -/
def a (s : ℝ) : ℝ × ℝ := (-s, s)

/-- The parabola `t ↦ (t - 2 t², t)`. -/
def b (t : ℝ) : ℝ × ℝ := (t - 2 * t ^ 2, t)

/-- The segment `u ↦ (u, u)`. -/
def c (u : ℝ) : ℝ × ℝ := (u, u)

theorem isShortestOn_a : IsShortestOn a univ := fun s _ t _ => by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, a, a, max_eq_right]
  rw [neg_sub_neg, abs_sub_comm]

theorem isShortestOn_c : IsShortestOn c univ := fun s _ t _ => by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, c, c, max_self]

theorem isShortestOn_b : IsShortestOn b (Icc 0 (1 / 2)) := fun s hs t ht => by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, b, b, max_eq_right]
  rw [show s - 2 * s ^ 2 - (t - 2 * t ^ 2) = (s - t) * (1 - 2 * (s + t)) by ring, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
  · linarith [hs.2, ht.2]
  · linarith [hs.1, ht.1]

private theorem dist_zero {ζ : ℝ → ℝ × ℝ} (h : IsShortestOn ζ (Icc 0 (1 / 2))) {t : ℝ}
    (ht : t ∈ Ioo 0 (1 / 2)) : dist (ζ 0) (ζ t) = t := h.dist_zero (Ioo_subset_Icc_self ht)

/-- The paths `a` and `c` form the angle `π`. -/
theorem hasAngle_a_c : HasAngle a c π := by
  refine tendsto_const_nhds.congr' ?_
  have hm : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [prod_mem_prod hm hm] with q hq
  have h1 := dist_zero (isShortestOn_a.mono (subset_univ _)) hq.1
  have h2 := dist_zero (isShortestOn_c.mono (subset_univ _)) hq.2
  have hT := isModelTriangle_curves (γ := a) (η := c) (by simp [a, c]) q.1 q.2
  rw [h1, h2] at hT
  rw [compAngleAt, h1, h2, eq_comm, compAngle_eq_pi_iff hT hq.1.1 hq.2.1]
  refine le_antisymm hT.le₃ ?_
  rw [Prod.dist_eq]
  refine le_max_of_le_left ?_
  rw [a, c, Real.dist_eq, abs_sub_comm]
  exact (le_of_eq (by ring)).trans (le_abs_self _)

/-- The paths `b` and `c` form the angle zero. -/
theorem hasAngle_b_c : HasAngle b c 0 := by
  refine tendsto_order.2 ⟨fun x hx => .of_forall fun q => hx.trans_le (compAngleAt_nonneg _ _ _ _),
    fun x hx => ?_⟩
  set y := min (x / 2) π
  have hy : 0 < y := lt_min (half_pos hx) pi_pos
  have hyπ : y ≤ π := min_le_right _ _
  have hk : 0 < 1 - cos y := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hyπ hy
    rw [cos_zero] at this
    linarith
  have hr : 0 < min (1 / 2) ((1 - cos y) / 2) := by positivity
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hr)
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))] with ⟨t, u⟩ hq
  obtain ⟨ht, hu⟩ := hq
  simp only at ht hu
  have ht1 := ht.2.trans_le (min_le_left _ _)
  have ht2 := ht.2.trans_le (min_le_right _ _)
  have h1 := dist_zero isShortestOn_b ⟨ht.1, ht1⟩
  have h2 := dist_zero (isShortestOn_c.mono (subset_univ _)) hu
  have hT := isModelTriangle_curves (γ := b) (η := c) (by simp [b, c]) t u
  rw [h1, h2] at hT
  refine lt_of_le_of_lt ?_ ((min_le_left (x / 2) π).trans_lt (half_lt_self hx))
  rw [compAngleAt]
  simp only [h1, h2]
  rw [compAngle_zero_le_iff hT ht.1 hu.1 ⟨hy.le, hyπ⟩, Prod.dist_eq]
  have h3 : 0 < t * u := mul_pos ht.1 hu.1
  rcases max_choice (dist (b t).1 (c u).1) (dist (b t).2 (c u).2) with h | h <;>
    rw [h, Real.dist_eq, sq_abs, b, c] <;> simp only
  · nlinarith [mul_pos h3 hk, mul_pos h3 (sub_pos.2 ht2), pow_pos ht.1 2, pow_pos ht.1 3,
      mul_pos (pow_pos ht.1 3) (show 0 < 1 - t by linarith)]
  · nlinarith [mul_pos h3 hk]

/-- The paths `a` and `b` do not form an angle. -/
theorem not_hasAngle_a_b (θ : ℝ) : ¬ HasAngle a b θ := by
  intro h
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
  have hs {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 4)) : t ^ 2 ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨by have := ht.1; positivity, by nlinarith [ht.1, ht.2]⟩
  have ht' {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 4)) : t ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨ht.1, by linarith [ht.2]⟩
  have h0 : a 0 = b 0 := by simp [a, b]
  -- along `(t², t)` the comparison angles are zero
  have hθ : θ = 0 := by
    have hlim : Tendsto (fun t : ℝ => (t ^ 2, t)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝[>] 0) := by
      refine Tendsto.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) tendsto_id
      · simpa using ((continuous_pow (M := ℝ) 2).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [hm] with t ht using (hs ht).1
    refine tendsto_nhds_unique (h.comp hlim) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hm] with t ht
    have h1 := dist_zero (isShortestOn_a.mono (subset_univ _)) (hs ht)
    have h2 := dist_zero isShortestOn_b (ht' ht)
    have hT := isModelTriangle_curves h0 (t ^ 2) t
    rw [h1, h2] at hT
    refine le_antisymm (compAngleAt_nonneg _ _ _ _) ?_
    rw [Function.comp_apply, compAngleAt]
    simp only [h1, h2]
    rw [compAngle_zero_le_iff hT (hs ht).1 ht.1 ⟨le_rfl, pi_pos.le⟩, cos_zero, Prod.dist_eq]
    rcases max_choice (dist (a (t ^ 2)).1 (b t).1) (dist (a (t ^ 2)).2 (b t).2) with h | h <;>
      rw [h, Real.dist_eq, sq_abs, a, b] <;> simp only <;> exact le_of_eq (by ring)
  -- along `(t, t)` they are at least `π / 2`
  have hdiag : Tendsto (fun t : ℝ => (t, t)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝[>] 0) :=
    tendsto_id.prodMk tendsto_id
  obtain ⟨t, hlt, ht⟩ := (((tendsto_order.1 (h.comp hdiag)).2 (π / 2)
    (by rw [hθ]; positivity)).and hm).exists
  have h1 := dist_zero (isShortestOn_a.mono (subset_univ _)) (ht' ht)
  have h2 := dist_zero isShortestOn_b (ht' ht)
  have hT := isModelTriangle_curves h0 t t
  rw [h1, h2] at hT
  have hle := hlt.le
  rw [Function.comp_apply, compAngleAt] at hle
  simp only [h1, h2] at hle
  rw [compAngle_zero_le_iff hT ht.1 ht.1 ⟨by positivity, by linarith [pi_pos]⟩, cos_pi_div_two]
    at hle
  have h3 : 2 * t - 2 * t ^ 2 ≤ dist (a t) (b t) := by
    rw [Prod.dist_eq]
    refine le_max_of_le_left ?_
    rw [Real.dist_eq, abs_sub_comm, a, b]
    exact (le_of_eq (by ring)).trans (le_abs_self _)
  have h4 : 0 < 2 * t - 2 * t ^ 2 := by nlinarith [ht.1, ht.2]
  have h5 := pow_le_pow_left₀ h4.le h3 2
  have h6 : (3 / 2 : ℝ) ≤ 2 - 2 * t := by linarith [ht.2]
  nlinarith [mul_pos ht.1 ht.1, pow_le_pow_left₀ (by norm_num) h6 2]

end PlaneOfThreePaths

end TopComb.MetricAngles
