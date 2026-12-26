module

public import TopComb.MetricAngles.Directions
public import TopComb.LengthSpaces.FirstVariation

/-!
# The first variation inequality for curves

Let `γ` be a curve that starts at the point `p` and is continuous at `0`, let `σ` be a shortest path
of length `b` from `p` to `q`, and let `α` be the upper angle between them. No curvature bound is
needed for the inequality

`d(γ t, q) ≤ d(p, q) - d(p, γ t) (cos α - ε)`   for all small `t > 0`

(`eventually_dist_le_sub_dist_mul_cos`). If `d(p, γ t) / t` converges to the speed `v`, the upper
right derivative of `d(γ t, q)` at zero is at most `-v cos α` for each shortest path `σ` from `p` to
`q`, hence at most `-v cos α_min`, where `α_min` is the infimum of the upper angles over all these
shortest paths (`limsup_dist_div_le`, `limsup_dist_div_le_infAngle`). These are Remarks 4.5.3 and
4.5.4 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001).

The file also contains two facts about comparison angles in the plane of curvature `κ`:

* `tendsto_compAngleAt_sub_compAngleAt_zero`: for all curves the comparison angles for the
  curvatures `κ` and `0` have the same behaviour near the starting point;
* `tendsto_div_add_cos_compAngle`: if one side `u` of a triangle converges to zero and the other
  side `y` to a positive number, the third side is `y - u cos θ + o(u)`, where `θ` is the comparison
  angle.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.MetricAngles

/-! ### Comparison angles of thin triangles -/

section Model

variable {ι : Type*} {l : Filter ι} {u y d : ι → ℝ} {r κ : ℝ}

/-- **A triangle with one short side**: if the side `u` converges to zero and the side `y` converges
to `r > 0` with `√κ r < π`, then `(d - y) / u + cos θ` converges to zero, where `d` is the third
side and `θ` is the angle between `u` and `y` in the plane of curvature `κ`. -/
theorem tendsto_div_add_cos_compAngle (hu : Tendsto u l (𝓝 0)) (hu' : ∀ᶠ i in l, 0 < u i)
    (hy : Tendsto y l (𝓝 r)) (hr : curvatureSine κ r ≠ 0)
    (h : ∀ᶠ i in l, IsModelTriangle κ (u i) (y i) (d i)) :
    Tendsto (fun i => (d i - y i) / u i + cos (compAngle κ (u i) (y i) (d i))) l (𝓝 0) := by
  have hsn : Continuous (curvatureSine κ) := (contDiff_curvatureSine κ).continuous
  set v : ι → ℝ := fun i => (d i + u i - y i) / 2
  have hv0 : ∀ᶠ i in l, 0 ≤ v i := h.mono fun i hi => by simp only [v]; linarith [hi.le₂]
  have hv1 : ∀ᶠ i in l, v i ≤ u i := h.mono fun i hi => by simp only [v]; linarith [hi.le₃]
  have hv : Tendsto v l (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    hv0 hv1
  -- the error of the approximation of `sn v` by `v` is small in comparison with `u`
  have hD : (fun x => curvatureSine κ x - x) =o[𝓝 0] fun x : ℝ => x := by
    have := (hasDerivAt_curvatureSine κ 0).isLittleO
    simpa using this
  have hvO : v =O[l] u := Asymptotics.IsBigO.of_bound 1 (by
    filter_upwards [hv0, hv1, hu'] with i h1 h2 h3
    rwa [Real.norm_of_nonneg h1, Real.norm_of_nonneg h3.le, one_mul])
  have he : Tendsto (fun i => (curvatureSine κ (v i) - v i) / u i) l (𝓝 0) :=
    ((hD.comp_tendsto hv).trans_isBigO hvO).tendsto_div_nhds_zero
  have hne : ∀ᶠ i in l, u i ≠ 0 := hu'.mono fun i hi => hi.ne'
  have hA : Tendsto (fun i => u i / curvatureSine κ (u i)) l (𝓝 1) := by
    have h1 := (tendsto_curvatureSine_div_zero κ).comp
      (tendsto_nhdsWithin_iff.2 ⟨hu, hne⟩ : Tendsto u l (𝓝[≠] 0))
    simpa using h1.inv₀ one_ne_zero
  have hB : Tendsto (fun i => curvatureSine κ (y i - u i + v i) / curvatureSine κ (y i)) l
      (𝓝 1) := by
    have h1 := (((hsn.tendsto _).comp ((hy.sub hu).add hv)).div ((hsn.tendsto r).comp hy) hr)
    rw [sub_zero, add_zero, div_self hr] at h1
    exact h1
  have hAB := hA.mul hB
  rw [one_mul] at hAB
  have hbd : IsBoundedUnder (· ≤ ·) l (norm ∘ fun i => v i / u i) := ⟨1, by
    rw [eventually_map]
    filter_upwards [hv0, hv1, hu'] with i h1 h2 h3
    rw [Function.comp_apply, Real.norm_of_nonneg (div_nonneg h1 h3.le)]
    exact (div_le_one h3).2 h2⟩
  have h1 := isBoundedUnder_le_mul_tendsto_zero hbd (by simpa using hAB.const_sub 1)
  have h2 := (h1.sub (he.mul hAB)).const_mul 2
  simp only [zero_mul, sub_zero, mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [h, hu', (((hsn.tendsto r).comp hy).eventually_ne hr)] with i hi h3 h4
  have h5 := (hi.sn_pos₁ h3).ne'
  simp only [Function.comp_apply] at h4
  have h7 : (d i - u i + y i) / 2 = y i - u i + v i := by simp only [v]; ring
  rw [hi.cos_compAngle, compHav, h7]
  change _ = _ + (1 - 2 * (curvatureSine κ (v i) * _ / _))
  have h6 : d i = 2 * v i - u i + y i := by simp only [v]; ring
  rw [h6]
  field_simp
  ring

end Model

/-! ### Comparison angles for curves -/

section Pseudo

variable {X : Type*} [PseudoMetricSpace X] {γ σ : ℝ → X} {b κ : ℝ}

theorem tendsto_dist_start (hγ : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0))) :
    Tendsto (fun t => dist (γ 0) (γ t)) (𝓝[>] 0) (𝓝 0) := by
  simpa using (tendsto_const_nhds (x := γ 0)).dist hγ

/-- For all curves that are continuous at the common starting point, the comparison angles in the
planes of curvature `κ` and `0` are close to each other. -/
theorem tendsto_compAngleAt_sub_compAngleAt_zero (κ : ℝ) (hγ : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)))
    (hσ : Tendsto σ (𝓝[>] 0) (𝓝 (σ 0))) (h0 : γ 0 = σ 0) :
    Tendsto (fun q => compAngleAt κ γ σ q - compAngleAt 0 γ σ q) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
  have h1 := (tendsto_dist_start hγ).comp (tendsto_fst (g := 𝓝[>] (0 : ℝ)))
  have h2 := (tendsto_dist_start hσ).comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)))
  set S : Set (ℝ × ℝ) := {q | 0 < dist (γ 0) (γ q.1) ∧ 0 < dist (σ 0) (σ q.2)}
  have h3 := tendsto_compAngle_sub_compAngle_zero κ (l := (𝓝[>] 0 ×ˢ 𝓝[>] 0) ⊓ 𝓟 S)
    (h1.mono_left inf_le_left) (h2.mono_left inf_le_left)
    (c := fun q => dist (γ q.1) (σ q.2)) (eventually_inf_principal.2 (.of_forall fun q hq => by
      have h := isModelTriangle_curves h0 q.1 q.2
      exact ⟨hq.1, hq.2, h.le₁, h.le₂, h.le₃⟩))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_inf_principal.1 (Metric.tendsto_nhds.1 h3 ε hε)] with q hq
  by_cases hqS : q ∈ S
  · exact hq hqS
  · have h4 : compAngleAt κ γ σ q = 0 ∧ compAngleAt 0 γ σ q = 0 := by
      rcases not_and_or.1 hqS with h | h
      · have := le_antisymm (not_lt.1 h) dist_nonneg
        exact ⟨compAngleAt_of_dist_eq_zero_left this, compAngleAt_of_dist_eq_zero_left this⟩
      · have := le_antisymm (not_lt.1 h) dist_nonneg
        exact ⟨compAngleAt_of_dist_eq_zero_right this, compAngleAt_of_dist_eq_zero_right this⟩
    rw [h4.1, h4.2, sub_self, dist_self]
    exact hε

/-- **The first variation inequality for curves** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Proposition 4.5.2 and Remark 4.5.3): let `γ` be a curve that is continuous
at `0` and `σ` a shortest path from `γ 0` of length `b`, with the upper angle `α`. For every `ε > 0`
and all sufficiently small `t > 0`, `d(γ t, σ b) ≤ b - d(γ 0, γ t) (cos α - ε)`. -/
theorem eventually_dist_le_sub_dist_mul_cos (hb : 0 < b) (hγ : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)))
    (hσ : IsShortestOn σ (Icc 0 b)) (h0 : γ 0 = σ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      dist (γ t) (σ b) ≤ b - dist (γ 0) (γ t) * (cos (upperAngle γ σ) - ε) := by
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
  -- compare with the point `σ (N ρ)` for a large number `N`, where `ρ = d(γ 0, γ t)`
  set N := 1 / ε + 1
  have hN : 1 < N := lt_add_of_pos_left 1 (by positivity)
  have hr : 0 < min b δ / N := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ, (tendsto_order.1 (tendsto_dist_start hγ)).2 _ hr] with t ht htN
  have d4 : dist (σ 0) (σ b) = b := hσ.dist_zero ⟨hb.le, le_rfl⟩
  set ρ := dist (γ 0) (γ t) with hρ
  rcases (dist_nonneg : 0 ≤ ρ).eq_or_lt with h | hρ0
  · have := dist_triangle_left (γ t) (σ b) (γ 0)
    rw [h0, d4, ← h0, ← h, zero_add] at this
    rwa [hρ, ← h, zero_mul, sub_zero]
  rw [lt_div_iff₀ (by linarith), lt_min_iff] at htN
  have hs : 0 < ρ * N := by positivity
  have d2 := hσ.dist_zero ⟨hs.le, htN.1.le⟩
  have d3 := hσ _ ⟨hs.le, htN.1.le⟩ b ⟨hb.le, le_rfl⟩
  rw [abs_sub_comm, abs_of_pos (by linarith)] at d3
  have h2 := h1 t ht _ ⟨hs, htN.2⟩
  have hT := isModelTriangle_curves h0 t (ρ * N)
  rw [compAngleAt] at h2
  simp only [d2, ← hρ] at h2 hT
  rw [compAngle_zero_le_iff hT hρ0 hs ⟨hβ0, hβπ⟩] at h2
  have h3 : dist (γ t) (σ (ρ * N)) ≤ ρ * N - ρ * (cos β - ε / 2) := by
    refine le_of_sq_le_sq (h2.trans ?_) ?_
    · have h4 : ε * N = 1 + ε := by simp only [N]; field_simp
      have h5 := sq_nonneg (cos β - ε / 2)
      have h6 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
      nlinarith
    · have := cos_le_one β
      nlinarith
  have h4 := dist_triangle (γ t) (σ (ρ * N)) (σ b)
  rw [d3] at h4
  nlinarith

/-! ### Upper derivatives -/

/-- **The first variation inequality for the upper derivative** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Remark 4.5.3): if `d(γ 0, γ t) / t` converges to the speed `v`,
then the upper right derivative of the distance from the end point of `σ` is at most `-v cos α`. -/
theorem limsup_dist_div_le (hb : 0 < b) {v : ℝ} (hγ : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)))
    (hv : Tendsto (fun t => dist (γ 0) (γ t) / t) (𝓝[>] 0) (𝓝 v))
    (hσ : IsShortestOn σ (Icc 0 b)) (h0 : γ 0 = σ 0) :
    limsup (fun t => (dist (γ t) (σ b) - dist (γ 0) (σ b)) / t) (𝓝[>] 0) ≤
      -(v * cos (upperAngle γ σ)) := by
  have d4 : dist (γ 0) (σ b) = b := by rw [h0]; exact hσ.dist_zero ⟨hb.le, le_rfl⟩
  have hv0 : 0 ≤ v := ge_of_tendsto hv (by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using by positivity)
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  obtain ⟨ε, hε, hεc⟩ : ∃ ε > 0, -(v * (cos (upperAngle γ σ) - ε)) < c :=
    ⟨(c + v * cos (upperAngle γ σ)) / (v + 1), by apply div_pos <;> linarith, by
      have h1 : 0 < c + v * cos (upperAngle γ σ) := by linarith
      have h2 : v * ((c + v * cos (upperAngle γ σ)) / (v + 1)) < c + v * cos (upperAngle γ σ) := by
        rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]; nlinarith
      linarith⟩
  refine limsup_le_of_le ?_ ?_
  · refine isCoboundedUnder_le_of_eventually_le (𝓝[>] 0) (x := -(v + 1)) ?_
    filter_upwards [(tendsto_order.1 hv).2 (v + 1) (by linarith), self_mem_nhdsWithin] with t h1 ht
    have ht : 0 < t := ht
    rw [div_lt_iff₀ ht] at h1
    rw [le_div_iff₀ ht]
    linarith [dist_triangle (γ 0) (γ t) (σ b)]
  · filter_upwards [eventually_dist_le_sub_dist_mul_cos hb hγ hσ h0 hε, self_mem_nhdsWithin,
      (tendsto_order.1 (hv.mul_const (cos (upperAngle γ σ) - ε)).neg).2 c hεc] with t h1 ht h2
    have ht : 0 < t := ht
    refine le_trans ?_ h2.le
    rw [d4, div_mul_eq_mul_div, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) ht.le

/-- The **infimum of the upper angles** between the curve `γ` and the shortest paths from `γ 0` to
the point `q`. -/
noncomputable def infAngle (γ : ℝ → X) (q : X) : ℝ :=
  sInf {α | ∃ σ : ℝ → X, σ 0 = γ 0 ∧ σ (dist (γ 0) q) = q ∧ IsShortestOn σ (Icc 0 (dist (γ 0) q)) ∧
    upperAngle γ σ = α}

/-- **The first variation inequality with the infimum of the angles** (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Remark 4.5.4): the upper right derivative of the
distance from `q` along the curve `γ` with speed `v` at zero is at most `-v cos α_min`, where
`α_min` is the infimum of the upper angles between `γ` and all shortest paths from `γ 0` to `q`. -/
theorem limsup_dist_div_le_infAngle {q : X} (hq : 0 < dist (γ 0) q) {v : ℝ}
    (hγ : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)))
    (hv : Tendsto (fun t => dist (γ 0) (γ t) / t) (𝓝[>] 0) (𝓝 v))
    (h : ∃ σ : ℝ → X, σ 0 = γ 0 ∧ σ (dist (γ 0) q) = q ∧ IsShortestOn σ (Icc 0 (dist (γ 0) q))) :
    limsup (fun t => (dist (γ t) q - dist (γ 0) q) / t) (𝓝[>] 0) ≤ -(v * cos (infAngle γ q)) := by
  set A := {α | ∃ σ : ℝ → X, σ 0 = γ 0 ∧ σ (dist (γ 0) q) = q ∧
    IsShortestOn σ (Icc 0 (dist (γ 0) q)) ∧ upperAngle γ σ = α}
  have hne : A.Nonempty := by
    obtain ⟨σ, h1, h2, h3⟩ := h
    exact ⟨_, σ, h1, h2, h3, rfl⟩
  have hbdd : BddBelow A := ⟨0, by rintro _ ⟨σ, -, -, -, rfl⟩; exact upperAngle_nonneg _ _⟩
  have := mem_closure_iff_nhdsWithin_neBot.1 (csInf_mem_closure hne hbdd)
  have h4 : Tendsto (fun α => -(v * cos α)) (𝓝[A] sInf A) (𝓝 (-(v * cos (sInf A)))) :=
    (((continuous_cos.tendsto (sInf A)).mono_left nhdsWithin_le_nhds).const_mul v).neg
  refine ge_of_tendsto h4 ?_
  filter_upwards [self_mem_nhdsWithin]
  rintro _ ⟨σ, h1, h2, h3, rfl⟩
  have := limsup_dist_div_le hq hγ hv h3 h1.symm
  rwa [h2] at this

end Pseudo

end TopComb.MetricAngles
