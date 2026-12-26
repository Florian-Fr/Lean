module

public import TopComb.TangentCones.DenseCriterion
public import TopComb.TangentCones.LogMap
public import TopComb.MetricCones.Scaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The tangent cone has nonpositive curvature

* `tendsto_dist_div`: let two shortest paths from `p` form an angle. The distance of their points
  with the parameters `t * r` and `t * s`, divided by `t`, tends to the distance of the
  corresponding points of the tangent cone as `t → 0`.
* `isCATZeroSpace_tangentCone_of_mem_nhds`: **if the curvature of a neighbourhood of `p` is bounded
  above, the tangent cone at `p` is a CAT(0) space** (D. Burago, Y. Burago, S. Ivanov, *A Course in
  Metric Geometry*, 2001, Theorem 9.1.44, for complete locally compact spaces; M. Bridson, A.
  Haefliger, *Metric Spaces of Non-Positive Curvature*, 1999, Chapter II.3). The space need not be
  complete or locally compact.

For the proof one takes two shortest paths from `p` and the midpoint of their points with the
parameters `t * r` and `t * s`. The image of the midpoint under `logMap p`, multiplied by `t⁻¹`, is
nearly a midpoint in the tangent cone for small `t`.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricAngles
open TopComb.MetricCones.KCone TopComb.NormalBalls
open scoped Topology

namespace TopComb.TangentCones

/-! ### Blowing up two shortest paths -/

theorem sideDist_zero_mul {t : ℝ} (ht : 0 < t) (r s θ : ℝ) :
    sideDist 0 (t * r) (t * s) θ = t * sideDist 0 r s θ := by
  simpa using sideDist_div_sq_mul ht 0 r s θ

private theorem tendsto_mul_nhdsGT {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t => t * r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using ((continuous_mul_const r).tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ht hr

section BlowUp

variable {X : Type*} [PseudoMetricSpace X] {p : X}

private theorem eventually_dist_source (γ : ShortestFrom p) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), dist p (γ.toFun (t * r)) = t * r := by
  obtain ⟨a, ha, hγ⟩ := γ.exists_isShortestOn
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * r < a := by
    have : Tendsto (fun t => t * r) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_mul_const r).tendsto 0).mono_left nhdsWithin_le_nhds
    exact this.eventually_lt_const ha
  filter_upwards [h1, self_mem_nhdsWithin] with t h2 h3
  have := hγ.dist_zero ⟨mul_nonneg (le_of_lt h3) hr, h2.le⟩
  rwa [γ.source] at this

/-- **Distances in the tangent cone are limits of quotients of distances.** The angle between the
shortest paths exists, for instance, if the curvature is bounded above or below. -/
theorem tendsto_dist_div {γ η : ShortestFrom p} {θ : ℝ} (hθ : HasAngle γ.toFun η.toFun θ) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Tendsto (fun t => dist (γ.toFun (t * r)) (η.toFun (t * s)) / t) (𝓝[>] 0)
      (𝓝 (dist (mk 0 r (direction γ) : TangentCone p) (mk 0 s (direction η)))) := by
  rcases hr.eq_or_lt with rfl | hr0
  · rw [KCone.mk_zero, dist_apex_left, radius_mk hs (sqrt_zero_mul_le _)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_dist_source η hs, self_mem_nhdsWithin] with t h1 h2
    rw [mul_zero, γ.source, h1, mul_div_cancel_left₀ _ (ne_of_gt h2)]
  rcases hs.eq_or_lt with rfl | hs0
  · rw [KCone.mk_zero, dist_apex_right, radius_mk hr (sqrt_zero_mul_le _)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_dist_source γ hr, self_mem_nhdsWithin] with t h1 h2
    rw [mul_zero, η.source, dist_comm, h1, mul_div_cancel_left₀ _ (ne_of_gt h2)]
  rw [dist_mk_direction hr hs, hθ.upperAngle_eq]
  have h1 : Tendsto (fun t => compAngleAt 0 γ.toFun η.toFun (t * r, t * s)) (𝓝[>] 0) (𝓝 θ) :=
    Tendsto.comp (g := compAngleAt 0 γ.toFun η.toFun) hθ
      ((tendsto_mul_nhdsGT hr0).prodMk (tendsto_mul_nhdsGT hs0))
  have h2 : Tendsto (fun t => sideDist 0 r s (compAngleAt 0 γ.toFun η.toFun (t * r, t * s)))
      (𝓝[>] 0) (𝓝 (sideDist 0 r s θ)) :=
    ((Continuous.sideDist (continuous_const (y := r)) (continuous_const (y := s)) continuous_id
      0).tendsto θ).comp h1
  refine h2.congr' ?_
  filter_upwards [eventually_dist_source γ hr, eventually_dist_source η hs, self_mem_nhdsWithin]
    with t h3 h4 h5
  have h5 : 0 < t := h5
  rw [eq_div_iff h5.ne', mul_comm, ← sideDist_zero_mul h5, compAngleAt, γ.source, η.source, h3, h4]
  refine sideDist_compAngle (IsModelTriangle.of_nonpos le_rfl ?_ ?_ ?_) (by positivity)
    (by positivity)
  · have := dist_triangle p (η.toFun (t * s)) (γ.toFun (t * r))
    rw [h3, h4, dist_comm (η.toFun _)] at this
    exact this
  · have := dist_triangle p (γ.toFun (t * r)) (η.toFun (t * s))
    rwa [h3, h4] at this
  · have := dist_triangle_left (γ.toFun (t * r)) (η.toFun (t * s)) p
    rwa [h3, h4] at this

/-- The points on directions of shortest paths. -/
def geodesicPoints (p : X) : Set (TangentCone p) :=
  {w | ∃ (γ : ShortestFrom p) (r : ℝ), 0 ≤ r ∧ w = mk 0 r (direction γ)}

theorem dense_geodesicPoints [Nonempty (ShortestFrom p)] : Dense (geodesicPoints p) := fun w => by
  have : Nonempty (SpaceOfDirections p) := nonempty_spaceOfDirections_iff.2 ‹_›
  obtain ⟨ξ, hξ⟩ := w.exists_eq_mk
  have hc : Continuous fun ζ : SpaceOfDirections p => mk 0 (radius w) ζ :=
    KCone.continuous_mk.comp (Continuous.prodMk_right (radius w))
  have h1 := image_closure_subset_closure_image hc ⟨ξ, denseRange_direction ξ, rfl⟩
  rw [hξ]
  refine closure_mono ?_ h1
  rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
  exact ⟨γ, _, radius_nonneg w, rfl⟩

theorem subsingleton_tangentCone [h : IsEmpty (ShortestFrom p)] : Subsingleton (TangentCone p) := by
  have he : IsEmpty (SpaceOfDirections p) := by
    rw [← not_nonempty_iff, nonempty_spaceOfDirections_iff, not_nonempty_iff]
    exact h
  have key (w : TangentCone p) : w = apex := by
    rcases w.eq_apex_or_eq_coapex_or_exists with h | h | ⟨-, x, -⟩
    · exact h
    · rw [h, ← radius_eq_zero_iff, radius_coapex, sqrt_zero, div_zero]
    · exact isEmptyElim x
  exact ⟨fun v w => by rw [key v, key w]⟩

end BlowUp

/-! ### The theorem -/

variable {X : Type*} [MetricSpace X] {p : X} {κ ρ : ℝ}

/-- The estimate for the image of a midpoint under the logarithmic map. -/
private theorem dist_logMap_midpoint_sq_le (h : IsCATOn κ (closedBall p ρ)) (hκ : 0 ≤ κ)
    (hρ : 0 < ρ) (hρ' : √κ * ρ < π / 2) {x y z m : X} (hx : x ∈ closedBall p ρ)
    (hy : y ∈ closedBall p ρ) (hz : z ∈ closedBall p ρ) (hm : m ∈ closedBall p ρ)
    (hxy : dist x y ≤ ρ) (hzx : dist z x ≤ ρ) (hzy : dist z y ≤ ρ) (hzm : dist z m ≤ ρ)
    (h1 : dist x m = dist x y / 2) (h2 : dist m y = dist x y / 2) :
    (curvatureSine κ ρ / ρ) ^ 4 * curvatureCosine κ (dist x y / 2) *
      dist (logMap p z) (logMap p m) ^ 2 ≤
        (dist z x ^ 2 + dist z y ^ 2) / 2 - (curvatureSine κ ρ / ρ) ^ 2 * dist x y ^ 2 / 4 := by
  have hπ : √κ * ρ < π := hρ'.trans (half_lt_self pi_pos)
  have hsq := sqrt_nonneg κ
  have hle {t : ℝ} (ht : t ≤ ρ) : √κ * t < π / 2 := (mul_le_mul_of_nonneg_left ht hsq).trans_lt hρ'
  have h3 := h.cs_mul_hav_dist_le hx hy hz h1 h2
    (by rw [dist_comm y z]; linarith [hle hxy, hle hzx, hle hzy, pi_pos])
    (by linarith [hle hzm, pi_pos])
    (by linarith [hle hxy, pi_pos])
  have hq := sn_div_pos hρ hπ
  have h4 := h.mul_dist_logMap_le hκ hρ hρ' hz hm
  set q := curvatureSine κ ρ / ρ
  have hav_le {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ ρ) : hav κ t ≤ t ^ 2 / 4 := by
    have h6 : curvatureSine κ (t / 2) ≤ t / 2 :=
      sn_le_self hκ (by positivity) (by linarith [hle (t := t / 2) (by linarith), pi_pos])
    have h7 : 0 ≤ curvatureSine κ (t / 2) :=
      sn_nonneg (by positivity) (by linarith [hle (t := t / 2) (by linarith), pi_pos])
    rw [hav]
    nlinarith
  have le_hav {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ ρ) : q ^ 2 * t ^ 2 / 4 ≤ hav κ t := by
    have h6 := pow_le_pow_left₀ (mul_nonneg hq.le (by positivity : 0 ≤ t / 2))
      (sn_div_mul_le hκ hρ hπ ⟨by positivity, by linarith⟩) 2
    rw [hav]
    nlinarith
  have hc : 0 < curvatureCosine κ (dist x y / 2) :=
    cs_pos (by positivity) (hle (by linarith [dist_nonneg (x := x) (y := y)]))
  have h8 := hav_le dist_nonneg hzx
  have h9 := hav_le dist_nonneg hzy
  have h10 := le_hav (t := dist x y / 2) (by positivity)
    (by linarith [dist_nonneg (x := x) (y := y)])
  have h11 := le_hav dist_nonneg hzm
  have h12 := pow_le_pow_left₀ (mul_nonneg hq.le dist_nonneg) h4 2
  have h13 := mul_le_mul_of_nonneg_left h12 (mul_nonneg hc.le (sq_nonneg q))
  have h14 := mul_le_mul_of_nonneg_left h11 hc.le
  nlinarith

/-- **Spaces with curvature bounded above have tangent cones of nonpositive curvature:** if the
curvature of a neighbourhood of `p` is at most `κ`, the tangent cone at `p` is a CAT(0) space. The
space need not be complete or locally compact. -/
theorem isCATZeroSpace_tangentCone_of_mem_nhds {U : Set X} (hU : U ∈ 𝓝 p) (hκ : IsCATOn κ U) :
    IsCATZeroSpace (TangentCone p) := by
  rcases isEmpty_or_nonempty (ShortestFrom p) with he | hne
  · have := subsingleton_tangentCone (p := p)
    exact isCATZeroSpace_of_forall_exists fun a c =>
      ⟨a, fun b => by rw [Subsingleton.elim b a, dist_self]; exact sqrt_nonneg _⟩
  wlog hκ0 : 0 ≤ κ generalizing κ
  · exact this (hκ.mono_curvature (le_of_not_ge hκ0)) le_rfl
  refine isCATZeroSpace_of_dense (dense_geodesicPoints (p := p)) ?_
  rintro _ ⟨γ, r, hr, rfl⟩ _ ⟨η, s, hs, rfl⟩
  -- midpoints of the points with the parameters `t * r` and `t * s`
  have hmid : ∀ t : ℝ, ∃ m, ∀ σ : ℝ → X, IsGeodesicSegment σ (γ.toFun (t * r)) (η.toFun (t * s)) →
      dist (γ.toFun (t * r)) m = dist (γ.toFun (t * r)) (η.toFun (t * s)) / 2 ∧
      dist m (η.toFun (t * s)) = dist (γ.toFun (t * r)) (η.toFun (t * s)) / 2 := fun t => by
    by_cases h : ∃ σ : ℝ → X, IsGeodesicSegment σ (γ.toFun (t * r)) (η.toFun (t * s))
    · obtain ⟨σ, hσ⟩ := h
      exact ⟨σ (1 / 2), fun _ _ => hσ.dist_half⟩
    · exact ⟨p, fun σ hσ => absurd ⟨σ, hσ⟩ h⟩
  choose μ hμ using hmid
  refine ⟨fun t => homothety t⁻¹ (logMap p (μ t)), ?_⟩
  rintro _ ⟨σ, u, hu, rfl⟩ ε hε
  -- a ball in which the comparison holds
  obtain ⟨R, hR, hRπ, hRU⟩ : ∃ R > 0, √κ * R < π / 2 ∧ IsCATOn κ (closedBall p R) := by
    obtain ⟨R₀, hR₀, h1⟩ := Metric.mem_nhds_iff.1 hU
    have h2 : Tendsto (fun ρ => √κ * ρ) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (√κ)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 R₀ := Ioo_mem_nhdsGT hR₀
    obtain ⟨R, h4, h5⟩ := ((h2.eventually_lt_const (half_pos pi_pos)).and h3).exists
    exact ⟨R, h5.1, h4, hκ.mono ((closedBall_subset_ball h5.2).trans h1)⟩
  have hπ := pi_pos
  obtain ⟨aγ, haγ, hγ⟩ := γ.exists_isShortestOn
  obtain ⟨aη, haη, hη⟩ := η.exists_isShortestOn
  obtain ⟨aσ, haσ, hσ⟩ := σ.exists_isShortestOn
  set M : ℝ := 2 * (r + s + u) + 1 with hM
  have hM0 : 0 < M := by positivity
  have t0 : Tendsto (fun t => t * M) (𝓝[>] 0) (𝓝[>] 0) := tendsto_mul_nhdsGT hM0
  have tz {m : ℝ} (hm : 0 < m) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * M < m :=
    (t0.mono_right nhdsWithin_le_nhds).eventually_lt_const hm
  -- the limits
  have lA := tendsto_dist_div (hRU.hasAngle_dist_direction hR hRπ σ γ) hu hr
  have lB := tendsto_dist_div (hRU.hasAngle_dist_direction hR hRπ σ η) hu hs
  have lC := tendsto_dist_div (hRU.hasAngle_dist_direction hR hRπ γ η) hr hs
  have lq : Tendsto (fun t => curvatureSine κ (t * M) / (t * M)) (𝓝[>] 0) (𝓝 1) :=
    (tendsto_sn_div κ).comp t0
  have lc : Tendsto (fun t => curvatureCosine κ (dist (γ.toFun (t * r)) (η.toFun (t * s)) / t *
      t / 2)) (𝓝[>] 0) (𝓝 1) := by
    have h1 := (lC.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).div_const 2
    rw [mul_zero, zero_div] at h1
    have h2 := ((contDiff_curvatureCosine κ).continuous.tendsto 0).comp h1
    rwa [curvatureCosine_zero_right] at h2
  have lE := (((((lA.pow 2).add (lB.pow 2)).div_const 2).sub (((lq.pow 2).mul
    (lC.pow 2)).div_const 4)).div ((lq.pow 4).mul lc) (by norm_num)).sqrt
  rw [one_pow, one_pow, one_mul, mul_one, div_one] at lE
  filter_upwards [lE.eventually_le_const (lt_add_of_pos_right (medianBound _ _ _) hε), tz hR,
    tz haγ, tz haη, tz haσ, lc.eventually_const_lt one_half_lt_one, self_mem_nhdsWithin]
    with t hE htR htγ htη htσ htc ht
  have ht : 0 < t := ht
  refine le_trans ?_ hE
  have hle {v : ℝ} (hv : v ≤ M) : t * v ≤ t * M := mul_le_mul_of_nonneg_left hv ht.le
  have hρ : 0 < t * M := mul_pos ht hM0
  have hρπ : √κ * (t * M) < π / 2 :=
    (mul_le_mul_of_nonneg_left htR.le (sqrt_nonneg _)).trans_lt hRπ
  have hC : IsCATOn κ (closedBall p (t * M)) := hRU.mono (closedBall_subset_closedBall htR.le)
  have m0 : p ∈ closedBall p (t * M) := mem_closedBall_self hρ.le
  have hγ' := hγ.mono (Icc_subset_Icc_right ((hle (by linarith : r ≤ M)).trans htγ.le))
  have hη' := hη.mono (Icc_subset_Icc_right ((hle (by linarith : s ≤ M)).trans htη.le))
  have hσ' := hσ.mono (Icc_subset_Icc_right ((hle (by linarith : u ≤ M)).trans htσ.le))
  have d1 := hγ'.dist_zero ⟨by positivity, le_rfl⟩
  have d2 := hη'.dist_zero ⟨by positivity, le_rfl⟩
  have d3 := hσ'.dist_zero ⟨by positivity, le_rfl⟩
  rw [γ.source] at d1
  rw [η.source] at d2
  rw [σ.source] at d3
  have hz := hC.logMap_apply hκ0 hρ hρπ ⟨by positivity, hle (by linarith : u ≤ M)⟩ hσ'
  set x := γ.toFun (t * r)
  set y := η.toFun (t * s)
  set z := σ.toFun (t * u)
  have hx' : x ∈ closedBall p (t * M) := by
    rw [mem_closedBall', d1]; exact hle (by linarith)
  have hy' : y ∈ closedBall p (t * M) := by
    rw [mem_closedBall', d2]; exact hle (by linarith)
  have hz' : z ∈ closedBall p (t * M) := by
    rw [mem_closedBall', d3]; exact hle (by linarith)
  have hxy : dist x y ≤ t * (r + s) := by
    have := dist_triangle_left x y p
    linarith
  have hzx : dist z x ≤ t * (u + r) := by
    have := dist_triangle_left z x p
    linarith
  have hzy : dist z y ≤ t * (u + s) := by
    have := dist_triangle_left z y p
    linarith
  obtain ⟨τ, hτ⟩ := hC.exists_isGeodesicSegment hx' hy' (by
    refine (mul_le_mul_of_nonneg_left (hxy.trans (hle (by linarith))) (sqrt_nonneg _)).trans_lt ?_
    linarith)
  obtain ⟨m1, m2⟩ := hμ t τ hτ
  set m := μ t
  have hpm : dist p m ≤ t * r + t * (r + s) / 2 := by
    have := dist_triangle p x m
    linarith
  have hm' : m ∈ closedBall p (t * M) := by
    rw [mem_closedBall']
    refine hpm.trans ?_
    nlinarith [mul_nonneg ht.le hr, mul_nonneg ht.le hs, mul_nonneg ht.le hu]
  have hzm : dist z m ≤ t * M := by
    have := dist_triangle_left z m p
    nlinarith [mul_nonneg ht.le hr, mul_nonneg ht.le hs, mul_nonneg ht.le hu]
  have key := dist_logMap_midpoint_sq_le hC hκ0 hρ hρπ hx' hy' hz' hm' (hxy.trans (hle (by
    linarith))) (hzx.trans (hle (by linarith))) (hzy.trans (hle (by linarith))) hzm m1 m2
  have hb : (mk 0 u (direction σ) : TangentCone p) = homothety t⁻¹ (logMap p z) := by
    rw [hz, homothety_mk (by positivity) (by positivity), inv_mul_cancel_left₀ ht.ne']
  rw [hb, KCone.dist_homothety (by positivity)]
  have hq := sn_div_pos (κ := κ) hρ (by linarith)
  simp only [Pi.div_apply]
  rw [div_mul_cancel₀ _ ht.ne'] at htc ⊢
  have hcp : 0 < curvatureCosine κ (dist x y / 2) := one_half_pos.trans htc
  refine le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ (by positivity)]
  have e1 : (t⁻¹ * dist (logMap p z) (logMap p m)) ^ 2 * ((curvatureSine κ (t * M) / (t * M)) ^ 4 *
      curvatureCosine κ (dist x y / 2)) = (t⁻¹) ^ 2 * ((curvatureSine κ (t * M) / (t * M)) ^ 4 *
      curvatureCosine κ (dist x y / 2) * dist (logMap p z) (logMap p m) ^ 2) := by ring
  rw [e1]
  refine (mul_le_mul_of_nonneg_left key (sq_nonneg _)).trans_eq ?_
  simp only [div_eq_mul_inv]
  ring

end TopComb.TangentCones
