module

public import TopComb.LengthSpaces.AngleBounds
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The first variation of the distance

Let `γ` and `σ` be shortest paths from a point `p`, parametrized by arc length, and `q = σ b` the
end point of `σ`. The first variation formula describes the distance `d(γ t, q)` for small `t > 0`
by the angle `α` between `γ` and `σ`.

* `eventually_dist_le_sub_mul_cos`: in every metric space `d(γ t, q) ≤ d(p, q) - t cos α + o(t)`,
  where `α` is the upper angle.
* `IsCATSpace.hasDerivWithinAt_dist`: in a CAT(κ) space `d(γ t, q) = d(p, q) - t cos α + o(t)`, that
  is, the function has the right derivative `-cos α` at zero.

These are Proposition 4.5.2 and, for curvature at most `κ` in the large, Theorem 4.5.6 of D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001).
-/

@[expose] public section

open Real Set Filter TauCeti
open scoped Topology

namespace TopComb.LengthSpaces

variable {X : Type*} [PseudoMetricSpace X] {κ : ℝ} {γ σ : ℝ → X} {a b : ℝ}

/-- **The first variation inequality** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Proposition 4.5.2): for shortest paths `γ`, `σ` from a common point with upper
angle `α` and every `ε > 0`, `d(γ t, σ b) ≤ b - t (cos α - ε)` for all sufficiently small `t > 0`.
-/
theorem eventually_dist_le_sub_mul_cos (ha : 0 < a) (hb : 0 < b) (hγ : IsShortestOn γ (Icc 0 a))
    (hσ : IsShortestOn σ (Icc 0 b)) (h0 : γ 0 = σ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (γ t) (σ b) ≤ b - t * (cos (upperAngle γ σ) - ε) := by
  set α := upperAngle γ σ
  -- an angle `β > α` with `cos β` close to `cos α`, or `β = π`
  obtain ⟨β, hβ0, hβπ, hβ, hcos⟩ : ∃ β, 0 ≤ β ∧ β ≤ π ∧
      (∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), compAngleAt 0 γ σ q ≤ β) ∧ cos α - ε / 2 ≤ cos β := by
    have h1 : ∀ᶠ β in 𝓝 α, cos α - ε / 2 < cos β :=
      (tendsto_order.1 (continuous_cos.tendsto α)).1 _ (by linarith)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 h1
    have hα := upperAngle_nonneg γ σ
    have h2 := hδ' (y := min (α + δ / 2) π) (by
      have h3 : α ≤ min (α + δ / 2) π := le_min (by linarith) (upperAngle_le_pi γ σ)
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [min_le_left (α + δ / 2) π])
    refine ⟨min (α + δ / 2) π, le_min (by positivity) pi_pos.le, min_le_right _ _, ?_, h2.le⟩
    have h3 : limsup (compAngleAt 0 γ σ) (𝓝[>] 0 ×ˢ 𝓝[>] 0) < α + δ / 2 := by
      change α < α + δ / 2; linarith
    exact (eventually_lt_of_limsup_lt h3 (isBoundedUnder_of ⟨π, compAngleAt_le_pi 0 γ σ⟩)).mono
      fun q hq => le_min hq.le (compAngleAt_le_pi _ _ _ _)
  obtain ⟨δ, hδ, h1⟩ := eventually_prod_nhdsGT.1 hβ
  -- compare with the point `σ (N t)` for a large number `N`
  set N := 1 / ε + 1
  have hN : 1 < N := lt_add_of_pos_left 1 (by positivity)
  have hr : 0 < min (min a δ) (min b δ / N) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have ht0 := ht.1
  obtain ⟨⟨hta, htδ⟩, htN⟩ := (lt_min_iff.1 ht.2).imp_left lt_min_iff.1
  rw [lt_div_iff₀ (by linarith), lt_min_iff] at htN
  have hs : 0 < t * N := by positivity
  have d1 := hγ.dist_zero ⟨ht0.le, hta.le⟩
  have d2 := hσ.dist_zero ⟨hs.le, htN.1.le⟩
  have d3 := hσ _ ⟨hs.le, htN.1.le⟩ b ⟨hb.le, le_rfl⟩
  rw [abs_sub_comm, abs_of_pos (by linarith)] at d3
  have h2 := h1 t ⟨ht0, htδ⟩ _ ⟨hs, htN.2⟩
  rw [compAngleAt] at h2
  simp only [d1, d2] at h2
  have hT : IsModelTriangle 0 t (t * N) (dist (γ t) (σ (t * N))) := by
    refine .of_nonpos le_rfl ?_ ?_ ?_
    · have := dist_triangle_right (γ 0) (γ t) (σ (t * N)); rw [d1, h0, d2] at this; linarith
    · have := dist_triangle (γ 0) (γ t) (σ (t * N)); rw [d1, h0, d2] at this; linarith
    · have := dist_triangle_left (γ t) (σ (t * N)) (γ 0); rw [d1, h0, d2] at this; linarith
  rw [compAngle_zero_le_iff hT ht0 hs ⟨hβ0, hβπ⟩] at h2
  have h3 : dist (γ t) (σ (t * N)) ≤ t * N - t * (cos β - ε / 2) := by
    refine le_of_sq_le_sq (h2.trans ?_) ?_
    · have h4 : ε * N = 1 + ε := by simp only [N]; field_simp
      have h5 := sq_nonneg (cos β - ε / 2)
      have h6 : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith
    · have := cos_le_one β
      nlinarith
  have h4 := dist_triangle (γ t) (σ (t * N)) (σ b)
  rw [d3] at h4
  nlinarith

/-- The first variation inequality in the other direction in CAT(κ) spaces. -/
theorem IsCATSpace.eventually_sub_mul_cos_le_dist [IsCATSpace κ X] (ha : 0 < a) (hb : 0 < b)
    (hb' : √κ * b < π) (hγ : IsShortestOn γ (Icc 0 a)) (hσ : IsShortestOn σ (Icc 0 b))
    (h0 : γ 0 = σ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), b - t * (cos (upperAngle γ σ) + ε) ≤ dist (γ t) (σ b) := by
  set α := upperAngle γ σ
  have hsn := sn_pos hb hb'
  -- the model side, as a function of `t`, and a competitor with smaller derivative at zero
  have hhav (r : ℝ) : HasDerivAt (hav κ) (curvatureSine κ r / 2) r := by
    have h1 := ((hasDerivAt_curvatureSine κ (r / 2)).comp r ((hasDerivAt_id r).div_const 2)).pow 2
    have h2 := sn_add κ (r / 2) (r / 2)
    rw [add_halves] at h2
    refine h1.congr_deriv ?_
    simp only [Function.comp_apply, id]
    rw [h2]; push_cast; ring
  have hD : HasDerivAt (fun t => hav κ (t - b) + curvatureSine κ t * curvatureSine κ b *
    ((1 - cos α) / 2) -
      hav κ (b - t * (cos α + ε))) (curvatureSine κ b / 2 * ε) 0 := by
    have h1 := (hhav (0 - b)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).sub_const b)
    have h2 := ((hasDerivAt_curvatureSine κ 0).mul_const (curvatureSine κ b)).mul_const
      ((1 - cos α) / 2)
    have h3 := (hhav (b - 0 * (cos α + ε))).comp (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).mul_const (cos α + ε)).const_sub b)
    refine ((h1.add h2).sub h3).congr_deriv ?_
    simp
    ring
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), hav κ (b - t * (cos α + ε)) <
      hav κ (t - b) + curvatureSine κ t * curvatureSine κ b * ((1 - cos α) / 2) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hD).mono_left
      (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t (ht : 0 < t) => ht.ne'))
    filter_upwards [(tendsto_order.1 h1).1 0 (by positivity), self_mem_nhdsWithin] with t h2 h3
    rw [slope_def_field] at h2
    have h4 := (div_pos_iff_of_pos_right (by simpa using h3)).1 h2
    simp at h4
    linarith
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), √κ * (2 * (t + b)) < 2 * π ∧ 0 ≤ b - t * (cos α + ε) ∧
      √κ * (b - t * (cos α + ε)) < π := by
    have h1 : Tendsto (fun t : ℝ => √κ * (2 * (t + b))) (𝓝[>] 0) (𝓝 (√κ * (2 * (0 + b)))) :=
      ((by fun_prop : Continuous fun t : ℝ => √κ * (2 * (t + b))).tendsto 0).mono_left
      nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => b - t * (cos α + ε)) (𝓝[>] 0) (𝓝 (b - 0 * (cos α + ε))) :=
      ((by fun_prop : Continuous fun t : ℝ => b - t * (cos α + ε)).tendsto 0).mono_left
      nhdsWithin_le_nhds
    exact ((tendsto_order.1 h1).2 _ (by linarith)).and
      ((((tendsto_order.1 h2).1 0 (by linarith)).mono fun t h => h.le).and
        ((tendsto_order.1 (h2.const_mul √κ)).2 _ (by simpa using hb')))
  filter_upwards [hpos, hsmall, Ioo_mem_nhdsGT ha] with t h1 h2 ht
  have hγt := hγ.mono (Icc_subset_Icc_right ht.2.le)
  have d1 := hγ.dist_zero (Ioo_subset_Icc_self ht)
  have d2 := hσ.dist_zero ⟨hb.le, le_rfl⟩
  have d3 : dist (γ t) (σ b) ≤ t + b := by
    have := dist_triangle_left (γ t) (σ b) (γ 0); rwa [d1, h0, d2] at this
  have hp : √κ * (t + dist (γ t) (σ b) + b) < 2 * π :=
    (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans_lt h2.1
  have hle := IsCATSpace.upperAngle_le (κ := κ) ht.1 hb hγt hσ h0 hp
  have hT : IsModelTriangle κ t b (dist (γ t) (σ b)) := by
    have := dist_triangle_right (γ 0) (γ t) (σ b)
    have h' := dist_triangle (γ 0) (γ t) (σ b)
    rw [d1, h0, d2] at this
    rw [d1, h0, d2] at h'
    exact ⟨by linarith, by linarith, d3, (mul_le_mul_of_nonneg_left (by linarith)
      (sqrt_nonneg κ)).trans_lt h2.1⟩
  have h3 := cos_le_cos_of_nonneg_of_le_pi (upperAngle_nonneg γ σ) (compAngle_le_pi _ _ _ _) hle
  rw [hT.cos_compAngle] at h3
  have h4 := compHav_mul (c := dist (γ t) (σ b)) (hT.sn_pos₁ ht.1).ne' hsn.ne'
  have h5 : (1 - cos α) / 2 * (curvatureSine κ t * curvatureSine κ b) ≤
      hav κ (dist (γ t) (σ b)) - hav κ (t - b) := by
    rw [← h4]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_pos (hT.sn_pos₁ ht.1) hsn).le
  exact (hav_le_hav_iff h2.2.1 dist_nonneg h2.2.2.le hT.lt₃.le).1 (by linarith)

/-- **The first variation formula in CAT(κ) spaces** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Theorem 4.5.6): for shortest paths `γ`, `σ` from a common point, where `σ`
has the length `b < π / √κ`, the function `t ↦ d(γ t, σ b)` has the right derivative `-cos α` at
zero, where `α` is the angle between `γ` and `σ`. -/
theorem IsCATSpace.hasDerivWithinAt_dist [IsCATSpace κ X] (ha : 0 < a) (hb : 0 < b)
    (hb' : √κ * b < π)
    (hγ : IsShortestOn γ (Icc 0 a)) (hσ : IsShortestOn σ (Icc 0 b)) (h0 : γ 0 = σ 0) :
    HasDerivWithinAt (fun t => dist (γ t) (σ b)) (-cos (upperAngle γ σ)) (Ici 0) 0 := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_dist_le_sub_mul_cos ha hb hγ hσ h0 (half_pos hε),
    IsCATSpace.eventually_sub_mul_cos_le_dist ha hb hb' hγ hσ h0 (half_pos hε), self_mem_nhdsWithin]
    with t h1 h2 ht
  have ht : 0 < t := ht
  have d2 : dist (γ 0) (σ b) = b := by rw [h0]; exact hσ.dist_zero ⟨hb.le, le_rfl⟩
  rw [slope_def_field, d2, sub_zero, Real.dist_eq, sub_neg_eq_add, div_add' _ _ _ ht.ne', abs_div,
    abs_of_pos ht, div_lt_iff₀ ht, abs_lt]
  constructor <;> nlinarith

end TopComb.LengthSpaces
