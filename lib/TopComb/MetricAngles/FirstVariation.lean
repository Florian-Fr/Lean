module

public import TopComb.MetricAngles.VariationInequality
public import TopComb.MetricAngles.Semicontinuity
public import TopComb.AlexandrovSpaces.LocalQuadruples

/-!
# The first variation formula in spaces with a curvature bound

Let `X` be a metric space of curvature at most `κ` or at least `κ`, for some real `κ`. Let `γ` be a
curve with a direction at `p = γ 0`, for example a shortest path, and let `σ` be a shortest path
from `p` that forms the upper angle `α` with `γ`.

* `exists_eventually_dist_le_add` is the local estimate: for a point `σ r` near `p` and all `ε > 0`

  `d(p, y) ≤ d(γ t, y) + d(p, γ t) (cos α + ε)`   for all small `t > 0` and all `y` near `σ r`.

  In a space of curvature at least `κ` it follows from the quadruple condition at the point `γ t`,
  and for curvature at most `κ` from the triangle inequality for angles at `p`.
* `tendsto_dist_dist_div` is **the first variation formula for two moving end points**: if shortest
  paths `σ i` from `γ₁ (t i)` to `γ₂ (t i)` converge to `σ₀`, where `t i → 0+`, then the difference
  quotients of `d(γ₁ t, γ₂ t)` converge to `-v₁ cos α₁ - v₂ cos α₂`, where `v₁`, `v₂` are the
  speeds and `α₁`, `α₂` the angles with `σ₀` at its end points.
* `tendsto_dist_div` is the case of a fixed second end point.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Theorem 4.5.6, Remarks
4.5.9 and 4.5.10. No completeness is needed, and the curves `γ₁`, `γ₂` need not be shortest paths.
-/

@[expose] public section

open Real Set Filter TauCeti Metric TopComb.LengthSpaces TopComb.AlexandrovSpaces
open scoped Topology

namespace TopComb.MetricAngles

variable {X : Type*} [MetricSpace X] {γ σ : ℝ → X} {κ r₀ ε : ℝ}

/-- An angle slightly smaller than `α` with a cosine close to `cos α`. -/
private theorem exists_smaller_angle {α : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ η ∈ Ioo 0 α, cos (α - η) < cos α + ε / 2 := by
  have h1 : Tendsto (fun η => cos (α - η)) (𝓝[>] 0) (𝓝 (cos (α - 0))) :=
    ((by fun_prop : Continuous fun η => cos (α - η)).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [sub_zero] at h1
  obtain ⟨η, h2, h3⟩ := (((tendsto_order.1 h1).2 (cos α + ε / 2) (by linarith)).and
    (Ioo_mem_nhdsGT hα)).exists
  exact ⟨η, h3, h2⟩

private theorem isModelTriangle_of_perimeter {p a b : X}
    (h : √κ * (dist p a + dist p b + dist a b) < 2 * π) :
    IsModelTriangle κ (dist p a) (dist p b) (dist a b) :=
  ⟨dist_triangle_right _ _ _, dist_triangle _ _ _, dist_triangle_left _ _ _, h⟩

/-- A ball in which all triangles have small perimeter. -/
private theorem exists_radius (κ : ℝ) {R : ℝ} (hR : 0 < R) : ∃ R' ∈ Ioc 0 R, ∀ x : ℝ, x < 6 * R' →
    √κ * x < π := by
  have hκ := sqrt_nonneg κ
  refine ⟨min R (π / (6 * (√κ + 1))), ⟨by positivity, min_le_left _ _⟩, fun x hx => ?_⟩
  have h1 : min R (π / (6 * (√κ + 1))) ≤ π / (6 * (√κ + 1)) := min_le_right _ _
  have h2 : x < π / (√κ + 1) := by
    refine hx.trans_le ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (le_of_eq ?_))
    field_simp
  rw [lt_div_iff₀ (by positivity)] at h2
  rcases le_or_gt x 0 with hx0 | hx0
  · exact (mul_nonpos_of_nonneg_of_nonpos hκ hx0).trans_lt pi_pos
  · nlinarith

/-- An upper bound for the comparison angles in the plane of curvature `κ` is a bound for the upper
angle. -/
theorem upperAngle_le_of_eventually_compAngleAt_le {X : Type*} [PseudoMetricSpace X] {γ σ : ℝ → X}
    (κ : ℝ) {c : ℝ} (hγ : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0))) (hσ : Tendsto σ (𝓝[>] 0) (𝓝 (σ 0)))
    (h0 : γ 0 = σ 0) (h : ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), compAngleAt κ γ σ q ≤ c) :
    upperAngle γ σ ≤ c := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  refine limsup_le_of_le isBoundedUnder_ge_compAngleAt.isCoboundedUnder_le ?_
  filter_upwards [h, (tendsto_order.1 (tendsto_compAngleAt_sub_compAngleAt_zero κ hγ hσ h0)).1
    (-δ) (by linarith)] with q h1 h2
  linarith

/-! ### The local estimate -/

section Local

/-- The local estimate for curvature at least `κ`. -/
private theorem estimate_of_curvatureGE [CurvatureGE κ X] (hγ : HasAngle γ γ 0)
    (hγ' : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0))) (hr₀ : 0 < r₀) (hσ : IsShortestOn σ (Icc 0 r₀))
    (h0 : γ 0 = σ 0) (hε : 0 < ε) (hα : 0 < upperAngle γ σ) :
    ∃ r ∈ Ioo 0 r₀, ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (σ r),
      dist (γ 0) q.2 ≤ dist (γ q.1) q.2 + dist (γ 0) (γ q.1) * (cos (upperAngle γ σ) + ε) := by
  set α := upperAngle γ σ
  obtain ⟨η, ⟨hη, hηα⟩, hcos⟩ := exists_smaller_angle hα hε
  obtain ⟨R₀, hR₀, hquad⟩ := CurvatureGE.exists_quadrupleOn_ball (κ := κ) (γ 0)
  obtain ⟨R, ⟨hR, hRR⟩, hper⟩ := exists_radius κ hR₀
  have hσ' : Tendsto σ (𝓝[>] 0) (𝓝 (σ 0)) := (hσ.hasDirection hr₀).tendsto
  have hαπ : α ≤ π := upperAngle_le_pi _ _
  have hdγ := tendsto_dist_start hγ'
  -- a point `e = γ T` and a point `σ r` with a comparison angle close to `α`
  obtain ⟨⟨T, r⟩, ⟨⟨hTr, hTr'⟩, hTe, hr⟩, hT⟩ :
      ∃ q : ℝ × ℝ, ((α - η / 4 < compAngleAt 0 γ σ q ∧
        -(η / 4) < compAngleAt κ γ σ q - compAngleAt 0 γ σ q) ∧ dist (γ 0) (γ q.1) < R ∧
        q.2 ∈ Ioo 0 (min r₀ R)) ∧ ∀ᶠ s in 𝓝[>] 0, compAngleAt κ γ γ (s, q.1) < η / 3 := by
    have h1 : ∃ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ), α - η / 4 < compAngleAt 0 γ σ q :=
      frequently_lt_of_lt_limsup isBoundedUnder_ge_compAngleAt.isCoboundedUnder_le
        (show α - η / 4 < α by linarith)
    have h2 : Tendsto (compAngleAt κ γ γ) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_compAngleAt_sub_compAngleAt_zero κ hγ' hγ' rfl).add hγ
    have h3 : ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝[>] 0, compAngleAt κ γ γ (s, T) < η / 3 := by
      obtain ⟨δ, hδ, h4⟩ := eventually_prod_nhdsGT.1 ((tendsto_order.1 h2).2 (η / 3) (by
        positivity))
      filter_upwards [Ioo_mem_nhdsGT hδ] with T hT
      filter_upwards [Ioo_mem_nhdsGT hδ] with s hs using h4 s hs T hT
    have h4 := (h1.and_eventually ((tendsto_order.1
      (tendsto_compAngleAt_sub_compAngleAt_zero κ hγ' hσ' h0)).1 (-(η / 4)) (by
        linarith))).and_eventually
      (((tendsto_order.1 hdγ).2 R hR).prod_mk (Ioo_mem_nhdsGT (lt_min hr₀ hR)))
    exact (h4.and_eventually (h3.prod_inl _)).exists
  simp only at hTe hr hT
  have hang : α - η / 2 < compAngleAt κ γ σ (T, r) := by linarith
  obtain ⟨hr0, hr⟩ := hr
  obtain ⟨hrr, hrR⟩ := lt_min_iff.1 hr
  refine ⟨r, ⟨hr0, hrr⟩, ?_⟩
  have hσr : dist (γ 0) (σ r) = r := by rw [h0]; exact hσ.dist_zero ⟨hr0.le, hrr.le⟩
  have hae : 0 < dist (γ 0) (γ T) := by
    refine dist_nonneg.lt_of_ne fun h => ?_
    rw [compAngleAt_of_dist_eq_zero_left h.symm] at hang
    linarith
  -- the filter of the pairs with `γ t ≠ γ 0`
  set S : Set (ℝ × X) := {q | 0 < dist (γ 0) (γ q.1)}
  set l := (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (σ r)) ⊓ 𝓟 S with hl
  have hS : ∀ᶠ q in l, 0 < dist (γ 0) (γ q.1) := eventually_inf_principal.2 (.of_forall fun _ h =>
    h)
  have hc : Tendsto (fun q : ℝ × X => γ q.1) l (𝓝 (γ 0)) :=
    (hγ'.comp tendsto_fst).mono_left inf_le_left
  have hb : Tendsto (fun q : ℝ × X => q.2) l (𝓝 (σ r)) := tendsto_snd.mono_left inf_le_left
  have hρ : Tendsto (fun q : ℝ × X => dist (γ 0) (γ q.1)) l (𝓝 0) :=
    (hdγ.comp tendsto_fst).mono_left inf_le_left
  have hbR : ∀ᶠ q in l, q.2 ∈ ball (γ 0) R := hb.eventually (isOpen_ball.mem_nhds (by
    rw [mem_ball, dist_comm, hσr]; exact hrR))
  have hcR : ∀ᶠ q in l, γ q.1 ∈ ball (γ 0) R := hc.eventually (ball_mem_nhds _ hR)
  have haR : γ 0 ∈ ball (γ 0) R := mem_ball_self hR
  have heR : γ T ∈ ball (γ 0) R := by rwa [mem_ball, dist_comm]
  have hperi : ∀ x ∈ ball (γ 0) R, ∀ y ∈ ball (γ 0) R, ∀ z ∈ ball (γ 0) R,
      √κ * (dist x y + dist x z + dist y z) < 2 * π := fun x hx y hy z hz => by
    rw [mem_ball] at hx hy hz
    refine (hper _ ?_).trans (by linarith [pi_pos])
    linarith [dist_triangle_right x y (γ 0), dist_triangle_right x z (γ 0),
      dist_triangle_right y z (γ 0)]
  have hsn {x : ℝ} (hx : 0 < x) (hx' : x < R) : curvatureSine κ x ≠ 0 :=
    (sn_pos hx (hper x (by linarith))).ne'
  -- the angle at `γ t` between `γ 0` and `γ T` is close to `π`
  have h1 := tendsto_div_add_cos_compAngle (κ := κ) (l := l) (d :=
    fun q => dist (γ q.1) (γ T)) hρ hS
    (tendsto_const_nhds (x := dist (γ 0) (γ T))) (hsn hae hTe) (by
      filter_upwards [hcR] with q hq
      exact isModelTriangle_of_perimeter (hperi _ haR _ hq _ heR))
  have h2 := tendsto_div_add_cos_compAngle (κ := κ) (l := l) (u := fun q => dist (γ 0) (γ q.1))
    (y := fun q => dist (γ q.1) (γ T)) (d := fun _ => dist (γ 0) (γ T)) hρ hS
    (hc.dist tendsto_const_nhds) (hsn hae hTe) (by
      filter_upwards [hcR] with q hq
      have := isModelTriangle_of_perimeter (hperi _ hq _ haR _ heR)
      rwa [dist_comm (γ q.1) (γ 0)] at this)
  have h3 := h1.add h2
  rw [add_zero] at h3
  -- the angle at `γ t` between `γ T` and `y` is close to the one at `γ 0`
  have h4 : Tendsto (fun q : ℝ × X => compAngle κ (dist (γ q.1) (γ T)) (dist (γ q.1) q.2)
      (dist (γ T) q.2)) l (𝓝 (compAngleAt κ γ σ (T, r))) := by
    have := tendsto_compAngle (κ := κ) (hc.dist (tendsto_const_nhds (x := γ T))) (hc.dist hb)
      ((tendsto_const_nhds (x := γ T)).dist hb) (hsn hae hTe) (by rw [hσr]; exact hsn hr0 hrR)
    rwa [compAngleAt, ← h0]
  -- the angle at `γ t` between `γ 0` and `y`
  have h5 := tendsto_div_add_cos_compAngle (κ := κ) (l := l) (u := fun q => dist (γ 0) (γ q.1))
    (y := fun q => dist (γ q.1) q.2) (d := fun q => dist (γ 0) q.2) hρ hS (hc.dist hb)
    (by rw [hσr]; exact hsn hr0 hrR) (by
      filter_upwards [hcR, hbR] with q hq hq'
      have := isModelTriangle_of_perimeter (hperi _ hq _ haR _ hq')
      rwa [dist_comm (γ q.1) (γ 0)] at this)
  have hcos1 : cos (η / 2) < cos (η / 3) :=
    cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have hT' : ∀ᶠ q in l, compAngleAt κ γ γ (q.1, T) < η / 3 :=
    (tendsto_fst.eventually hT).filter_mono inf_le_left
  have hpos : ∀ᶠ q in l, 0 < dist (γ q.1) (γ T) ∧ 0 < dist (γ q.1) q.2 :=
    ((tendsto_order.1 (hc.dist tendsto_const_nhds)).1 0 hae).and
      ((tendsto_order.1 (hc.dist hb)).1 0 (by rw [hσr]; exact hr0))
  have key : ∀ᶠ q in l, dist (γ 0) q.2 ≤
      dist (γ q.1) q.2 + dist (γ 0) (γ q.1) * (cos α + ε) := by
    filter_upwards [hS, hcR, hbR, hT', hpos, (tendsto_order.1 h3).2 _ (sub_pos.2 hcos1),
      (tendsto_order.1 h4).1 _ hang, (tendsto_order.1 h5).2 (ε / 2) (by positivity)]
      with q k1 k2 k3 k4 k5 k6 k7 k8
    have e1 : π - η / 2 < compAngle κ (dist (γ 0) (γ q.1)) (dist (γ q.1) (γ T))
        (dist (γ 0) (γ T)) := by
      have m1 : cos (η / 3) < cos (compAngle κ (dist (γ 0) (γ q.1)) (dist (γ 0) (γ T))
          (dist (γ q.1) (γ T))) :=
        cos_lt_cos_of_nonneg_of_le_pi (compAngle_nonneg _ _ _ _) (by linarith) k4
      have m2 : (dist (γ q.1) (γ T) - dist (γ 0) (γ T)) / dist (γ 0) (γ q.1) +
        (dist (γ 0) (γ T) - dist (γ q.1) (γ T)) / dist (γ 0) (γ q.1) = 0 := by ring
      by_contra! hle
      have m3 := cos_le_cos_of_nonneg_of_le_pi (compAngle_nonneg _ _ _ _) (by linarith) hle
      rw [cos_pi_sub] at m3
      linarith
    have e2 := hquad (γ q.1) (ball_subset_ball hRR k2) (γ 0) (ball_subset_ball hRR haR) (γ T)
      (ball_subset_ball hRR heR) q.2 (ball_subset_ball hRR k3) (by rwa [dist_comm]) k5.1 k5.2
      (by have := hperi _ k2 _ haR _ heR; rw [dist_comm (γ T) (γ q.1)]; convert this using 2; ring)
      (by have := hperi _ k2 _ heR _ k3; rw [dist_comm q.2 (γ q.1)]; convert this using 2; ring)
      (by have := hperi _ k2 _ haR _ k3; rw [dist_comm q.2 (γ 0), dist_comm (γ 0) (γ q.1)]
          convert this using 2; ring)
    rw [dist_comm (γ q.1) (γ 0), compAngle_comm _ _ (dist (γ 0) (γ q.1)), dist_comm q.2 (γ 0)] at e2
    have e3 : compAngle κ (dist (γ 0) (γ q.1)) (dist (γ q.1) q.2) (dist (γ 0) q.2) ≤
        π - (α - η) := by linarith
    have e4 := cos_le_cos_of_nonneg_of_le_pi (compAngle_nonneg _ _ _ _) (by linarith) e3
    rw [cos_pi_sub] at e4
    have e5 : (dist (γ 0) q.2 - dist (γ q.1) q.2) / dist (γ 0) (γ q.1) < cos α + ε := by linarith
    rw [div_lt_iff₀ k1] at e5
    linarith
  rw [hl, eventually_inf_principal] at key
  filter_upwards [key] with q hq
  by_cases hqS : q ∈ S
  · exact hq hqS
  · have h6 : dist (γ 0) (γ q.1) = 0 := le_antisymm (not_lt.1 hqS) dist_nonneg
    have h7 := dist_triangle (γ 0) (γ q.1) q.2
    rw [h6] at h7 ⊢
    linarith

/-- The local estimate for curvature at most `κ`. -/
private theorem estimate_of_curvatureLE [CurvatureLE κ X] (hγ : HasAngle γ γ 0)
    (hγ' : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0))) (hr₀ : 0 < r₀) (hσ : IsShortestOn σ (Icc 0 r₀))
    (h0 : γ 0 = σ 0) (hε : 0 < ε) (hα : 0 < upperAngle γ σ) :
    ∃ r ∈ Ioo 0 r₀, ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (σ r),
      dist (γ 0) q.2 ≤ dist (γ q.1) q.2 + dist (γ 0) (γ q.1) * (cos (upperAngle γ σ) + ε) := by
  set α := upperAngle γ σ
  obtain ⟨η, ⟨hη, hηα⟩, hcos⟩ := exists_smaller_angle hα hε
  obtain ⟨U, hU, hUκ⟩ := CurvatureLE.exists_isCATOn (κ := κ) (γ 0)
  obtain ⟨R₀, hR₀, hR₀U⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨R, ⟨hR, hRR⟩, hper⟩ := exists_radius κ hR₀
  have hRU : ball (γ 0) R ⊆ U := (ball_subset_ball hRR).trans hR₀U
  have hαπ : α ≤ π := upperAngle_le_pi _ _
  have hdγ := tendsto_dist_start hγ'
  obtain ⟨r, hr0, hr⟩ := exists_between (lt_min hr₀ hR)
  obtain ⟨hrr, hrR⟩ := lt_min_iff.1 hr
  refine ⟨r, ⟨hr0, hrr⟩, ?_⟩
  have hσr' : IsShortestOn σ (Icc 0 r) := hσ.mono (Icc_subset_Icc_right hrr.le)
  have hσr : dist (γ 0) (σ r) = r := by rw [h0]; exact hσ.dist_zero ⟨hr0.le, hrr.le⟩
  set S : Set (ℝ × X) := {q | 0 < dist (γ 0) (γ q.1)}
  set l := (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (σ r)) ⊓ 𝓟 S with hl
  have hS : ∀ᶠ q in l, 0 < dist (γ 0) (γ q.1) := eventually_inf_principal.2 (.of_forall fun _ h =>
    h)
  have hc : Tendsto (fun q : ℝ × X => γ q.1) l (𝓝 (γ 0)) :=
    (hγ'.comp tendsto_fst).mono_left inf_le_left
  have hb : Tendsto (fun q : ℝ × X => q.2) l (𝓝 (σ r)) := tendsto_snd.mono_left inf_le_left
  have hρ : Tendsto (fun q : ℝ × X => dist (γ 0) (γ q.1)) l (𝓝 0) :=
    (hdγ.comp tendsto_fst).mono_left inf_le_left
  have hσR : σ r ∈ ball (γ 0) R := by rw [mem_ball, dist_comm, hσr]; exact hrR
  have hbR : ∀ᶠ q in l, q.2 ∈ ball (γ 0) R := hb.eventually (isOpen_ball.mem_nhds hσR)
  have hcR : ∀ᶠ q in l, γ q.1 ∈ ball (γ 0) R := hc.eventually (ball_mem_nhds _ hR)
  have haR : γ 0 ∈ ball (γ 0) R := mem_ball_self hR
  have hperi : ∀ x ∈ ball (γ 0) R, ∀ y ∈ ball (γ 0) R, ∀ z ∈ ball (γ 0) R,
      √κ * (dist x y + dist x z + dist y z) < 2 * π := fun x hx y hy z hz => by
    rw [mem_ball] at hx hy hz
    refine (hper _ ?_).trans (by linarith [pi_pos])
    linarith [dist_triangle_right x y (γ 0), dist_triangle_right x z (γ 0),
      dist_triangle_right y z (γ 0)]
  have hsn {x : ℝ} (hx : 0 < x) (hx' : x < R) : curvatureSine κ x ≠ 0 :=
    (sn_pos hx (hper x (by linarith))).ne'
  -- shortest paths from `γ 0` to the points of the ball
  have hseg {y : X} (hy : y ∈ ball (γ 0) R) : ∃ τ : ℝ → X, IsShortestOn τ (Icc 0 (dist (γ 0) y)) ∧
      τ 0 = γ 0 ∧ τ (dist (γ 0) y) = y ∧ MapsTo τ (Icc 0 (dist (γ 0) y)) (ball (γ 0) R) := by
    have hy' : dist (γ 0) y < R := by rwa [mem_ball, dist_comm] at hy
    obtain ⟨g, hg⟩ := hUκ.exists_isGeodesicSegment (hRU haR) (hRU hy) (hper _ (by linarith))
    obtain ⟨τ, t1, t2, t3, -⟩ := exists_isShortestOn hg
    refine ⟨τ, t1, t2, t3, fun s hs => ?_⟩
    rw [mem_ball, dist_comm, ← t2, t1.dist_zero hs]
    exact hs.2.trans_lt hy'
  -- small comparison angles for `γ`
  obtain ⟨δ, hδ, hγδ⟩ := eventually_prod_nhdsGT.1 ((tendsto_order.1 (show
    Tendsto (compAngleAt κ γ γ) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) by
      simpa using (tendsto_compAngleAt_sub_compAngleAt_zero κ hγ' hγ' rfl).add hγ)).2 (η / 3)
    (by positivity))
  have hδ' : ∀ᶠ q in l, q.1 ∈ Ioo 0 δ :=
    (tendsto_fst.eventually (Ioo_mem_nhdsGT hδ)).filter_mono inf_le_left
  -- the angle between `σ` and the shortest path to `y` is small
  have h4 : Tendsto (fun q : ℝ × X => compAngle κ (dist (γ 0) q.2) r (dist q.2 (σ r))) l (𝓝 0) := by
    have := tendsto_compAngle (κ := κ) ((tendsto_const_nhds (x := γ 0)).dist hb)
      (tendsto_const_nhds (x := r)) (hb.dist (tendsto_const_nhds (x := σ r)))
      (by rw [hσr]; exact hsn hr0 hrR) (hsn hr0 hrR)
    rwa [hσr, dist_self, show compAngle κ r r 0 = 0 by simp [compAngle, compHav]] at this
  have h5 := tendsto_div_add_cos_compAngle (κ := κ) (l := l) (u := fun q => dist (γ 0) (γ q.1))
    (y := fun q => dist (γ 0) q.2) (d := fun q => dist (γ q.1) q.2) hρ hS
    (tendsto_const_nhds.dist hb) (by rw [hσr]; exact hsn hr0 hrR) (by
      filter_upwards [hcR, hbR] with q hq hq'
      exact isModelTriangle_of_perimeter (hperi _ haR _ hq _ hq'))
  have hpos : ∀ᶠ q in l, 0 < dist (γ 0) q.2 :=
    (tendsto_order.1 ((tendsto_const_nhds (x := γ 0)).dist hb)).1 0 (by rw [hσr]; exact hr0)
  have key : ∀ᶠ q in l, dist (γ 0) q.2 ≤
      dist (γ q.1) q.2 + dist (γ 0) (γ q.1) * (cos α + ε) := by
    filter_upwards [hS, hcR, hbR, hδ', hpos, (tendsto_order.1 h4).2 (η / 3) (by positivity),
      (tendsto_order.1 h5).1 (-(ε / 2)) (by linarith)] with q k1 k2 k3 k4 k5 k6 k7
    obtain ⟨τ₁, a1, a2, a3, a4⟩ := hseg k2
    obtain ⟨τ₂, b1, b2, b3, b4⟩ := hseg k3
    have d1 := a1.hasDirection k1
    have d2 := b1.hasDirection k5
    have ds := hσr'.hasDirection hr0
    have t1 := d1.upperAngle_triangle hγ' ds.tendsto a2.symm (a2.trans h0)
    have t2 := d2.upperAngle_triangle d1.tendsto ds.tendsto (a2.trans b2.symm) (b2.trans h0)
    have e1 : upperAngle γ τ₁ ≤ η / 3 := by
      refine upperAngle_le_of_eventually_compAngleAt_le κ hγ' d1.tendsto a2.symm ?_
      filter_upwards [prod_mem_prod (inter_mem (Ioo_mem_nhdsGT hδ)
        (hγ'.eventually (ball_mem_nhds _ hR))) (Ioo_mem_nhdsGT k1)] with ⟨s, u⟩ hq
      obtain ⟨⟨hs, hsR⟩, hu⟩ := hq
      simp only at hs hu hsR
      rcases (dist_nonneg (x := γ 0) (y := γ s)).eq_or_lt with h | h
      · rw [compAngleAt_of_dist_eq_zero_left h.symm]; positivity
      have hu' := Ioo_subset_Icc_self hu
      have m0 := a1.dist_zero hu'
      have m1 := hUκ.compAngle_le (p := γ 0) (a := γ q.1) (b := γ s) (a' := τ₁ u) (hRU haR) (hRU k2)
        (hRU hsR) (by
          rw [← a2, m0]
          have := a1 u hu' _ ⟨k1.le, le_rfl⟩
          rw [a3, abs_sub_comm, abs_of_nonneg (by linarith [hu.2])] at this
          rw [this, a2]; ring) (by
          have := hperi _ haR _ k2 _ hsR
          rw [dist_comm (γ s) (γ 0)]; convert this using 2; ring) h (by rw [← a2, m0]; exact hu.1)
      have m2 := (hγδ q.1 k4 s hs).le
      rw [compAngleAt] at m2 ⊢
      refine le_trans (le_of_eq ?_) (m1.trans m2)
      rw [compAngle_comm]
      simp only [a2, dist_comm (γ s) (τ₁ u)]
    have e2 : upperAngle τ₁ τ₂ ≤ compAngle κ (dist (γ 0) (γ q.1)) (dist (γ 0) q.2)
        (dist (γ q.1) q.2) := by
      obtain ⟨θ, hθ, hle⟩ := hUκ.exists_hasAngle k1 k5 a1 b1 (a2.trans b2.symm)
        (fun s hs => hRU (a4 hs)) (fun s hs => hRU (b4 hs)) (by
          rw [a3, b3]; convert hperi _ haR _ k2 _ k3 using 2; ring)
      rw [a3, b3] at hle
      rwa [hθ.upperAngle_eq]
    have e3 : upperAngle τ₂ σ ≤ compAngle κ (dist (γ 0) q.2) r (dist q.2 (σ r)) := by
      obtain ⟨θ, hθ, hle⟩ := hUκ.exists_hasAngle k5 hr0 b1 hσr' (b2.trans h0)
        (fun s hs => hRU (b4 hs)) (fun s hs => hRU (by
          rw [mem_ball, dist_comm, h0, hσr'.dist_zero hs]; exact hs.2.trans_lt hrR)) (by
          rw [b3]; convert hperi _ haR _ k3 _ hσR using 2; rw [hσr]; ring)
      rw [b3] at hle
      rwa [hθ.upperAngle_eq]
    have e4 : α - η ≤ compAngle κ (dist (γ 0) (γ q.1)) (dist (γ 0) q.2) (dist (γ q.1) q.2) := by
      have : α ≤ upperAngle γ τ₁ + upperAngle τ₁ σ := t1
      linarith
    have e5 := cos_le_cos_of_nonneg_of_le_pi (by linarith) (compAngle_le_pi _ _ _ _) e4
    have e6 : -(cos α + ε) < (dist (γ q.1) q.2 - dist (γ 0) q.2) / dist (γ 0) (γ q.1) := by linarith
    rw [lt_div_iff₀ k1] at e6
    linarith
  rw [hl, eventually_inf_principal] at key
  filter_upwards [key] with q hq
  by_cases hqS : q ∈ S
  · exact hq hqS
  · have h6 : dist (γ 0) (γ q.1) = 0 := le_antisymm (not_lt.1 hqS) dist_nonneg
    have h7 := dist_triangle (γ 0) (γ q.1) q.2
    rw [h6] at h7 ⊢
    linarith

/-- **The local estimate for the first variation formula** in a space of curvature at most `κ` or at
least `κ`. The curve `γ` forms the angle zero with itself, `σ` is a shortest path from `γ 0`, and
`α` is the upper angle between them. For every `ε > 0` there is a point `σ r` such that
`d(γ 0, y) ≤ d(γ t, y) + d(γ 0, γ t) (cos α + ε)` for all small `t > 0` and all `y` near `σ r`. -/
theorem exists_eventually_dist_le_add (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) (hγ : HasAngle γ γ 0)
    (hγ' : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0))) (hr₀ : 0 < r₀) (hσ : IsShortestOn σ (Icc 0 r₀))
    (h0 : γ 0 = σ 0) (hε : 0 < ε) :
    ∃ r ∈ Ioo 0 r₀, ∀ᶠ q in 𝓝[>] (0 : ℝ) ×ˢ 𝓝 (σ r),
      dist (γ 0) q.2 ≤ dist (γ q.1) q.2 + dist (γ 0) (γ q.1) * (cos (upperAngle γ σ) + ε) := by
  rcases (upperAngle_nonneg γ σ).eq_or_lt with hα | hα
  · refine ⟨r₀ / 2, ⟨by positivity, by linarith⟩, .of_forall fun q => ?_⟩
    rw [← hα, cos_zero]
    nlinarith [dist_triangle (γ 0) (γ q.1) q.2, dist_nonneg (x := γ 0) (y := γ q.1)]
  · rcases hκ with h | h
    · exact estimate_of_curvatureLE (κ := κ) hγ hγ' hr₀ hσ h0 hε hα
    · exact estimate_of_curvatureGE (κ := κ) hγ hγ' hr₀ hσ h0 hε hα

end Local

/-! ### Shortest paths with moving end points -/

section Segments

variable {ι : Type*} {l : Filter ι} {t : ι → ℝ} {σi : ι → ℝ → X} {σ₀ : ℝ → X} {q₀ : X}

/-- The upper angle does not change if a geodesic segment is parametrized by arc length. -/
theorem upperAngle_segment_div_dist {p q : X} {γ σ : ℝ → X} (h : 0 < dist p q) :
    (upperAngle γ fun s => σ (s / dist p q)) = upperAngle γ σ := by
  simp only [div_eq_inv_mul]
  simpa only [one_mul] using upperAngle_comp_mul (γ := γ) (η := σ) one_pos (inv_pos.2 h)

/-- The local estimate along curves `σi i` that converge pointwise to a geodesic segment `σ₀` which
starts at `γ 0`. -/
theorem exists_eventually_dist_segment_le (hκ : CurvatureLE κ X ∨ CurvatureGE κ X)
    (hγ : HasAngle γ γ 0) (hγ' : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0))) (h₀ : IsGeodesicSegment σ₀ (γ 0) q₀)
    (hne : γ 0 ≠ q₀) (ht : Tendsto t l (𝓝[>] 0))
    (hlim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun i => σi i s) l (𝓝 (σ₀ s))) (hε : 0 < ε) :
    ∃ s ∈ Ioo (0 : ℝ) (1 / 2), ∀ᶠ i in l, dist (γ 0) (σi i s) ≤
      dist (γ (t i)) (σi i s) + dist (γ 0) (γ (t i)) * (cos (upperAngle γ σ₀) + ε) := by
  have hd := dist_pos.2 hne
  obtain ⟨r, hr, h⟩ := exists_eventually_dist_le_add hκ hγ hγ' (half_pos hd)
    (h₀.isShortestOn.mono (Icc_subset_Icc_right (half_le_self hd.le)))
    (by rw [zero_div, h₀.source]) hε
  rw [upperAngle_segment_div_dist hd] at h
  have hs : r / dist (γ 0) q₀ ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨div_pos hr.1 hd, by rw [div_lt_iff₀ hd]; linarith [hr.2]⟩
  exact ⟨_, hs, (ht.prodMk (hlim _ ⟨hs.1.le, by linarith [hs.2]⟩)).eventually h⟩

variable {γ₁ γ₂ : ℝ → X}

/-- **The first variation inequality for two curves**: for every geodesic segment `σ₀` between their
starting points `d(γ₁ t, γ₂ t) ≤ d(γ₁ 0, γ₂ 0) - ρ₁ (cos α₁ - ε) - ρ₂ (cos α₂ - ε)` for all small
`t > 0`, where `ρ₁`, `ρ₂` are the distances from the starting points. There is no condition on the
curvature. -/
theorem eventually_dist_dist_le (h₁ : Tendsto γ₁ (𝓝[>] 0) (𝓝 (γ₁ 0)))
    (h₂ : Tendsto γ₂ (𝓝[>] 0) (𝓝 (γ₂ 0))) (h₀ : IsGeodesicSegment σ₀ (γ₁ 0) (γ₂ 0))
    (hne : γ₁ 0 ≠ γ₂ 0) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (γ₁ t) (γ₂ t) ≤ dist (γ₁ 0) (γ₂ 0) -
      dist (γ₁ 0) (γ₁ t) * (cos (upperAngle γ₁ σ₀) - ε) -
      dist (γ₂ 0) (γ₂ t) * (cos (upperAngle γ₂ fun s => σ₀ (1 - s)) - ε) := by
  have hd := dist_pos.2 hne
  have hd' : 0 < dist (γ₂ 0) (γ₁ 0) := by rwa [dist_comm]
  have hr := h₀.reverse
  have k1 := eventually_dist_le_sub_dist_mul_cos (half_pos hd) h₁
    (h₀.isShortestOn.mono (Icc_subset_Icc_right (half_le_self hd.le)))
    (by rw [zero_div, h₀.source]) hε
  have k2 := eventually_dist_le_sub_dist_mul_cos (half_pos hd') h₂
    (hr.isShortestOn.mono (Icc_subset_Icc_right (half_le_self hd'.le)))
    (by rw [zero_div, hr.source]) hε
  rw [upperAngle_segment_div_dist hd] at k1
  rw [upperAngle_segment_div_dist (σ := fun s => σ₀ (1 - s)) hd'] at k2
  filter_upwards [k1, k2] with t k1 k2
  rw [div_div_cancel_left₀ hd.ne'] at k1
  rw [div_div_cancel_left₀ hd'.ne', show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, dist_comm (γ₂ 0) (γ₁ 0)]
    at k2
  linarith [dist_triangle_right (γ₁ t) (γ₂ t) (σ₀ 2⁻¹)]

/-- **The lower estimate for two curves** in a space with a curvature bound, along convergent
geodesic segments. -/
theorem eventually_dist_le_dist_dist_add (hκ : CurvatureLE κ X ∨ CurvatureGE κ X)
    (h₁ : HasAngle γ₁ γ₁ 0) (h₁' : Tendsto γ₁ (𝓝[>] 0) (𝓝 (γ₁ 0))) (h₂ : HasAngle γ₂ γ₂ 0)
    (h₂' : Tendsto γ₂ (𝓝[>] 0) (𝓝 (γ₂ 0))) (hne : γ₁ 0 ≠ γ₂ 0) (ht : Tendsto t l (𝓝[>] 0))
    (hσ : ∀ᶠ i in l, IsGeodesicSegment (σi i) (γ₁ (t i)) (γ₂ (t i)))
    (hlim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun i => σi i s) l (𝓝 (σ₀ s))) (hε : 0 < ε) :
    ∀ᶠ i in l, dist (γ₁ 0) (γ₂ 0) ≤ dist (γ₁ (t i)) (γ₂ (t i)) +
      dist (γ₁ 0) (γ₁ (t i)) * (cos (upperAngle γ₁ σ₀) + ε) +
      dist (γ₂ 0) (γ₂ (t i)) * (cos (upperAngle γ₂ fun s => σ₀ (1 - s)) + ε) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  have h₀ : IsGeodesicSegment σ₀ (γ₁ 0) (γ₂ 0) :=
    isGeodesicSegment_of_tendsto hσ (h₁'.comp ht) (h₂'.comp ht) hlim
  obtain ⟨s, hs, k1⟩ := exists_eventually_dist_segment_le hκ h₁ h₁' h₀ hne ht hlim hε
  obtain ⟨s', hs', k2⟩ := exists_eventually_dist_segment_le (σi :=
    fun i s => σi i (1 - s)) hκ h₂ h₂'
    h₀.reverse hne.symm ht (fun s hs => hlim _ ⟨by linarith [hs.2], by linarith [hs.1]⟩) hε
  filter_upwards [hσ, k1, k2] with i hi k1 k2
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, by linarith [hs.2]⟩
  have hsI' : 1 - s' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
  have d1 := hi.dist_source_apply hsI
  have d2 := hi.dist_apply_target hsI'
  have d3 := hi.dist_eq s hsI _ hsI'
  rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2, hs'.2])] at d3
  rw [dist_comm (γ₂ (t i))] at k2
  have := dist_triangle4 (γ₁ 0) (σi i s) (σi i (1 - s')) (γ₂ 0)
  rw [dist_comm (σi i (1 - s')) (γ₂ 0)] at this
  linarith

private theorem tendsto_div_of_estimates {f ρ₁ ρ₂ : ι → ℝ} {v₁ v₂ c₁ c₂ : ℝ}
    (ht : ∀ᶠ i in l, 0 < t i) (h₁ : Tendsto (fun i => ρ₁ i / t i) l (𝓝 v₁))
    (h₂ : Tendsto (fun i => ρ₂ i / t i) l (𝓝 v₂))
    (hle : ∀ ε > 0, ∀ᶠ i in l, f i ≤ -(ρ₁ i * (c₁ - ε)) - ρ₂ i * (c₂ - ε))
    (hge : ∀ ε > 0, ∀ᶠ i in l, -(ρ₁ i * (c₁ + ε)) - ρ₂ i * (c₂ + ε) ≤ f i) :
    Tendsto (fun i => f i / t i) l (𝓝 (-(v₁ * c₁) - v₂ * c₂)) := by
  have hN : 0 < |v₁ + v₂| + 1 := by positivity
  have h3 : Tendsto (fun i => f i / t i + ρ₁ i / t i * c₁ + ρ₂ i / t i * c₂) l (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hε' : 0 < ε / (|v₁ + v₂| + 1) := by positivity
    filter_upwards [ht, hle _ hε', hge _ hε', (tendsto_order.1 (h₁.add h₂)).2 (|v₁ + v₂| + 1)
      (by linarith [le_abs_self (v₁ + v₂)])] with i k1 k2 k3 k4
    have k5 : ε / (|v₁ + v₂| + 1) * (ρ₁ i + ρ₂ i) < ε * t i := by
      rw [← add_div, div_lt_iff₀ k1] at k4
      calc _ < ε / (|v₁ + v₂| + 1) * ((|v₁ + v₂| + 1) * t i) := mul_lt_mul_of_pos_left k4 hε'
        _ = ε * t i := by field_simp
    rw [Real.dist_eq, sub_zero, show f i / t i + ρ₁ i / t i * c₁ + ρ₂ i / t i * c₂ =
      (f i + ρ₁ i * c₁ + ρ₂ i * c₂) / t i by ring, abs_div, abs_of_pos k1, div_lt_iff₀ k1, abs_lt]
    constructor <;> linarith
  have h4 := (h3.sub (h₁.mul_const c₁)).sub (h₂.mul_const c₂)
  rw [zero_sub] at h4
  exact h4.congr fun i => by ring

/-- **The first variation formula for two moving end points** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Exercise 4.5.10, for spaces with any curvature bound). The curves
`γ₁`, `γ₂` start at different points, form the angle zero with themselves and have the speeds `v₁`,
`v₂` at `0`. If geodesic segments `σi i` from `γ₁ (t i)` to `γ₂ (t i)`, where `t i → 0+`, converge
pointwise to `σ₀`, then the difference quotients of `d(γ₁ t, γ₂ t)` converge to
`-v₁ cos α₁ - v₂ cos α₂`, where `α₁` is the angle between `γ₁` and `σ₀`, and `α₂` is the angle
between `γ₂` and the segment `σ₀` with the opposite orientation. -/
theorem tendsto_dist_dist_div (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) {v₁ v₂ : ℝ}
    (h₁ : HasAngle γ₁ γ₁ 0) (h₁' : Tendsto γ₁ (𝓝[>] 0) (𝓝 (γ₁ 0)))
    (hv₁ : Tendsto (fun t => dist (γ₁ 0) (γ₁ t) / t) (𝓝[>] 0) (𝓝 v₁)) (h₂ : HasAngle γ₂ γ₂ 0)
    (h₂' : Tendsto γ₂ (𝓝[>] 0) (𝓝 (γ₂ 0)))
    (hv₂ : Tendsto (fun t => dist (γ₂ 0) (γ₂ t) / t) (𝓝[>] 0) (𝓝 v₂)) (hne : γ₁ 0 ≠ γ₂ 0)
    (ht : Tendsto t l (𝓝[>] 0))
    (hσ : ∀ᶠ i in l, IsGeodesicSegment (σi i) (γ₁ (t i)) (γ₂ (t i)))
    (hlim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun i => σi i s) l (𝓝 (σ₀ s))) :
    Tendsto (fun i => (dist (γ₁ (t i)) (γ₂ (t i)) - dist (γ₁ 0) (γ₂ 0)) / t i) l
      (𝓝 (-(v₁ * cos (upperAngle γ₁ σ₀)) - v₂ * cos (upperAngle γ₂ fun s => σ₀ (1 - s)))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have h₀ : IsGeodesicSegment σ₀ (γ₁ 0) (γ₂ 0) :=
    isGeodesicSegment_of_tendsto hσ (h₁'.comp ht) (h₂'.comp ht) hlim
  refine tendsto_div_of_estimates (ht.eventually self_mem_nhdsWithin) (hv₁.comp ht) (hv₂.comp ht)
    (fun ε hε => ?_) fun ε hε => ?_
  · filter_upwards [ht.eventually (eventually_dist_dist_le h₁' h₂' h₀ hne hε)] with i hi
    linarith
  · filter_upwards [eventually_dist_le_dist_dist_add hκ h₁ h₁' h₂ h₂' hne ht hσ hlim hε] with i hi
    linarith

theorem hasAngle_const (p : X) : HasAngle (fun _ : ℝ => p) (fun _ => p) 0 :=
  tendsto_const_nhds.congr fun _ => (compAngleAt_of_dist_eq_zero_left (dist_self p)).symm

/-- **The first variation formula** in a space of curvature at most `κ` or at least `κ` (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 4.5.6 and Exercise 4.5.9). The
curve `γ` forms the angle zero with itself and has the speed `v` at `0`. If geodesic segments `σi i`
from `γ (t i)` to a point `q ≠ γ 0`, where `t i → 0+`, converge pointwise to `σ₀`, then the
difference quotients of `d(γ t, q)` converge to `-v cos α`, where `α` is the angle between `γ` and
`σ₀`. -/
theorem tendsto_dist_div (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) {v : ℝ} {q : X}
    (hγ : HasAngle γ γ 0) (hγ' : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)))
    (hv : Tendsto (fun t => dist (γ 0) (γ t) / t) (𝓝[>] 0) (𝓝 v)) (hne : γ 0 ≠ q)
    (ht : Tendsto t l (𝓝[>] 0)) (hσ : ∀ᶠ i in l, IsGeodesicSegment (σi i) (γ (t i)) q)
    (hlim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun i => σi i s) l (𝓝 (σ₀ s))) :
    Tendsto (fun i => (dist (γ (t i)) q - dist (γ 0) q) / t i) l
      (𝓝 (-(v * cos (upperAngle γ σ₀)))) := by
  have := tendsto_dist_dist_div (γ₂ := fun _ => q) (v₂ := 0) hκ hγ hγ' hv (hasAngle_const q)
    tendsto_const_nhds (by simp) hne ht hσ hlim
  simpa using this

/-- **The first variation formula, normalized by the distance**: for a curve `γ` with a direction,
the quotients `(d(γ t, q) - d(γ 0, q)) / d(γ 0, γ t)` converge to `-cos α` along each family of
geodesic segments from `γ (t i)` to `q` that converges to `σ₀` (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Exercise 4.5.9). -/
theorem HasDirection.tendsto_dist_div_dist (hκ : CurvatureLE κ X ∨ CurvatureGE κ X) {q : X}
    (hγ : HasDirection γ) (hne : γ 0 ≠ q) (ht : Tendsto t l (𝓝[>] 0))
    (hσ : ∀ᶠ i in l, IsGeodesicSegment (σi i) (γ (t i)) q)
    (hlim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun i => σi i s) l (𝓝 (σ₀ s))) :
    Tendsto (fun i => (dist (γ (t i)) q - dist (γ 0) q) / dist (γ 0) (γ (t i))) l
      (𝓝 (-cos (upperAngle γ σ₀))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have h₀ : IsGeodesicSegment σ₀ (γ 0) q :=
    isGeodesicSegment_of_tendsto hσ (hγ.tendsto.comp ht) tendsto_const_nhds hlim
  have hpos := ht.eventually hγ.eventually_pos
  have := tendsto_div_of_estimates (l := l) (t := fun i => dist (γ 0) (γ (t i)))
    (f := fun i => dist (γ (t i)) q - dist (γ 0) q) (ρ₁ := fun i => dist (γ 0) (γ (t i)))
    (ρ₂ := fun _ => 0) (v₁ := 1) (v₂ := 0) (c₁ := cos (upperAngle γ σ₀))
    (c₂ := cos (upperAngle (fun _ : ℝ => q) fun s => σ₀ (1 - s))) hpos
    (tendsto_const_nhds.congr' (hpos.mono fun i hi => (div_self hi.ne').symm)) (by simp)
    (fun ε hε => by
      filter_upwards [ht.eventually (eventually_dist_dist_le (γ₂ := fun _ => q) hγ.tendsto
        tendsto_const_nhds h₀ hne hε)] with i hi
      rw [dist_self] at hi; linarith)
    fun ε hε => by
      filter_upwards [eventually_dist_le_dist_dist_add (γ₂ := fun _ => q) hκ hγ.hasAngle_self
        hγ.tendsto (hasAngle_const q) tendsto_const_nhds hne ht hσ hlim hε] with i hi
      rw [dist_self] at hi; linarith
  simpa using this

end Segments

end TopComb.MetricAngles
