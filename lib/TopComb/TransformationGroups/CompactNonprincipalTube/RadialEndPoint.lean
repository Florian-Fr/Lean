module

public import TopComb.TransformationGroups.CompactNonprincipalTube.RadialFlow

/-!
# End points of the flow lines of a radial function

The speed of the flow lines `Φ z s` of the normalized gradient field of a radial function `f` is at
most a multiple of `f(Φ z s)^α = f(z)^α exp(αs)`. So they converge exponentially for `s → -∞`
(`exists_isEndPoint`), and the end point map is continuous, also at the zero set of `f`
(`IsEndPoint.continuousOn`). In the parameter `t` with `s = 1 - 1/t` the curve is smooth at the end
point `t = 0` (`IsEndPoint.smooth`), and the family of the curves is continuous
(`IsEndPoint.continuousOn_flatCurve`).
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric
open TopComb.NonprincipalTube (InvariantRetraction flatCurve flatCurve_of_pos flatCurve_of_nonpos
  contDiffOn_flatCurve exists_limit_of_exp_bound mul_exp_le_of_nonpos)
open scoped ContDiff RealInnerProductSpace NNReal

namespace TopComb.CompactNonprincipalTube

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ρ : G →* (V ≃L[ℝ] V)} {f a : V → ℝ} {R : V → V}
  {N W : Set V} {c₁ : ℝ} {Φ : V → ℝ → V} {e : V → V}

variable (f N) in
/-- The end points of the flow lines, with exponential convergence. -/
structure IsEndPoint (c₁ : ℝ) (Φ : V → ℝ → V) (e : V → V) : Prop where
  bound : ∃ B, 0 ≤ B ∧ ∃ α, 0 < α ∧ ∀ z ∈ N, 0 < f z →
    f z < c₁ → ∀ s ≤ 0,
      ‖Φ z s - e z‖ ≤ B * f z ^ α * Real.exp (α * s)
  fixed : ∀ z, f z = 0 → e z = z
  smooth : ∀ z ∈ N, 0 < f z →
    f z < c₁ →
      ∃ t₁ > 1, ContDiffOn ℝ ∞ (flatCurve (Φ z) (e z)) (Iio t₁)

/-- **Convergence of the flow lines.** -/
theorem exists_isEndPoint (hf : IsRadialFunction ρ f a R N c₁) (h : InvariantRetraction ρ N W R)
    (hΦ : IsFlowLines ρ f R N c₁ Φ) : ∃ e, IsEndPoint f N c₁ Φ e := by
  classical
  obtain ⟨A, hA, α, hα, ha⟩ := hf.weight_le
  let S : Set V := levelPart f N c₁
  have hiter : ∀ j, ∃ C, 0 ≤ C ∧ ∀ y ∈ S, ‖iterField f R (j + 1) y‖ ≤ C * f y ^ α := by
    intro j
    obtain ⟨C, hC, hb⟩ := (hf.weightedBound_iterField h j 0).norm_le
    refine ⟨C * A, mul_nonneg hC hA, fun y hy => (hb y hy).trans ?_⟩
    rw [zpow_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha y hy) hC
  -- the derivatives of a flow line
  have hmemS : ∀ z ∈ N, 0 < f z → f z < c₁ → ∀ s, f z * Real.exp s ≤ c₁ →
      Φ z s ∈ S := fun z hz h0 h1 s hs =>
    ⟨hΦ.mem z hz h0 h1.le s hs, by
      rw [hΦ.prod z hz h0 h1.le s hs]
      exact ⟨mul_pos h0 (Real.exp_pos s), hs⟩⟩
  have hder : ∀ z ∈ N, 0 < f z → f z < c₁ → ∀ j s, f z * Real.exp s < c₁ →
      HasDerivAt (fun s => iterField f R j (Φ z s)) (iterField f R (j + 1) (Φ z s)) s := by
    intro z hz h0 h1 j s hs
    have h2 := ((hf.contDiffOn_iterField h j).contDiffAt
      ((hf.isOpen_regularSet h).mem_nhds
        (hf.mem_regularSet h (hmemS z hz h0 h1 s hs.le)))).differentiableAt (by simp)
    exact h2.hasFDerivAt.comp_hasDerivAt s (hΦ.hasDerivAt z hz h0 h1.le s hs)
  have hbd : ∀ z ∈ N, 0 < f z → f z < c₁ → ∀ C, ∀ j,
      (∀ y ∈ S, ‖iterField f R (j + 1) y‖ ≤ C * f y ^ α) → ∀ s ≤ 0,
      ‖iterField f R (j + 1) (Φ z s)‖ ≤ C * f z ^ α * Real.exp (α * s) := by
    intro z hz h0 h1 C j hC s hs
    have h2 := (mul_exp_le_of_nonpos h0.le hs).trans h1.le
    refine (hC _ (hmemS z hz h0 h1 s h2)).trans_eq ?_
    rw [hΦ.prod z hz h0 h1.le s h2, Real.mul_rpow h0.le (Real.exp_pos s).le, ← Real.exp_mul,
      mul_comm s α, mul_assoc]
  obtain ⟨C, hC, hC'⟩ := hiter 0
  have hlim : ∀ z ∈ N, 0 < f z → f z < c₁ → ∃ p, ∀ s ≤ 0,
      ‖Φ z s - p‖ ≤ C / α * f z ^ α * Real.exp (α * s) := by
    intro z hz h0 h1
    obtain ⟨p, hp⟩ := exists_limit_of_exp_bound (g := Φ z)
      (mul_nonneg hC (Real.rpow_nonneg h0.le α)) hα
      (fun s hs => hder z hz h0 h1 0 s ((mul_exp_le_of_nonpos h0.le hs).trans_lt h1))
      (hbd z hz h0 h1 C 0 hC')
    refine ⟨p, fun s hs => (hp s hs).trans_eq ?_⟩
    ring
  let e : V → V := fun z =>
    if hz : z ∈ N ∧ 0 < f z ∧ f z < c₁ then (hlim z hz.1 hz.2.1 hz.2.2).choose else z
  have he : ∀ z ∈ N, 0 < f z → f z < c₁ → ∀ s ≤ 0,
      ‖Φ z s - e z‖ ≤ C / α * f z ^ α * Real.exp (α * s) := by
    intro z hz h0 h1
    have h2 : e z = (hlim z hz h0 h1).choose := dite_eq_left ⟨hz, h0, h1⟩
    rw [h2]
    exact (hlim z hz h0 h1).choose_spec
  refine ⟨e, ⟨C / α, by positivity, α, hα, he⟩, fun z hz => ?_, ?_⟩
  · exact dite_eq_right fun h1 => h1.2.1.ne' hz
  · intro z hz h0 h1
    have h2 : ContinuousAt (fun t : ℝ => f z * Real.exp (1 - t⁻¹)) 1 :=
      continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.sub (continuousAt_inv₀ one_ne_zero)))
    have h3 : ∀ᶠ t in 𝓝 (1 : ℝ), f z * Real.exp (1 - t⁻¹) < c₁ :=
      h2.eventually (gt_mem_nhds (by simpa using h1))
    obtain ⟨t₁, ht₁, hlt⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
    refine ⟨t₁, hlt, contDiffOn_flatCurve (D := fun j s => iterField f R j (Φ z s)) hα
      (fun _ => rfl) (fun j t ht ht' => hder z hz h0 h1 j _ ?_) (fun j hj => ?_)
      ⟨_, he z hz h0 h1⟩⟩
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h0.le) ht₁
      exact sub_le_sub_left (inv_anti₀ ht ht'.le) _
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
      obtain ⟨B, -, hB⟩ := hiter j
      exact ⟨_, hbd z hz h0 h1 B j hB⟩

/-- The flow is continuous in the point and the time at the points of `N` with `0 < f < c₁`. -/
theorem IsFlowLines.continuousWithinAt (hf : IsRadialFunction ρ f a R N c₁)
    (hΦ : IsFlowLines ρ f R N c₁ Φ) {z : V}
    (hz : z ∈ N) (h0 : 0 < f z)
    (h1 : f z < c₁) {s : ℝ} (hs : s ≤ 0) :
    ContinuousWithinAt (fun p : V × ℝ => Φ p.1 p.2)
      ({y ∈ N | f y < c₁} ×ˢ Iic 0) (z, s) := by
  have h2 := (mul_exp_le_of_nonpos h0.le hs).trans h1.le
  obtain ⟨Ψ, hΨ, he⟩ := hΦ.smooth z hz h0 h1.le s h2
  refine hΨ.continuous.continuousWithinAt.congr_of_eventuallyEq ?_
    (he.self_of_nhds hz h1.le h2)
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p hp hp'
  exact hp hp'.1.1 hp'.1.2.le
    ((mul_exp_le_of_nonpos (hf.nonneg _) hp'.2).trans hp'.1.2.le)

namespace IsEndPoint

variable (he : IsEndPoint f N c₁ Φ e)

include he

omit [FiniteDimensional ℝ V] in
theorem tendsto {z : V} (hz : z ∈ N) (h0 : 0 < f z)
    (h1 : f z < c₁) : Tendsto (Φ z) atBot (𝓝 (e z)) := by
  obtain ⟨B, -, α, hα, hb⟩ := he.bound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : Tendsto (fun s => B * f z ^ α * Real.exp (α * s)) atBot
      (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hα)).const_mul
      (B * f z ^ α)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
  filter_upwards [eventually_le_atBot 0] with s hs using hb z hz h0 h1 s hs

/-- The end points lie in `N` and `f` vanishes there. -/
theorem mem (hf : IsRadialFunction ρ f a R N c₁) (h : InvariantRetraction ρ N W R)
    (hΦ : IsFlowLines ρ f R N c₁ Φ) {z : V}
    (hz : z ∈ N) (h0 : 0 < f z)
    (h1 : f z < c₁) :
    e z ∈ N ∧ f (e z) = 0 := by
  have ht := he.tendsto hz h0 h1
  have h2 : ∀ᶠ s in atBot, f z * Real.exp s ≤ c₁ := by
    filter_upwards [eventually_le_atBot 0] with s hs
      using (mul_exp_le_of_nonpos h0.le hs).trans h1.le
  have h3 : e z ∈ N :=
    h.isCompact.isClosed.mem_of_tendsto ht (by
      filter_upwards [h2] with s hs using hΦ.mem z hz h0 h1.le s hs)
  refine ⟨h3, tendsto_nhds_unique ((hf.continuous.tendsto _).comp ht) ?_⟩
  have h4 : Tendsto (fun s => f z * Real.exp s) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.const_mul (f z)
  refine h4.congr' ?_
  filter_upwards [h2] with s hs using (hΦ.prod z hz h0 h1.le s hs).symm

/-- The end point is constant along the flow lines. -/
theorem flow (hΦ : IsFlowLines ρ f R N c₁ Φ) {z : V}
    (hz : z ∈ N) (h0 : 0 < f z)
    (h1 : f z < c₁) {s : ℝ} (hs : f z * Real.exp s < c₁) :
    e (Φ z s) = e z := by
  have h2 := hΦ.prod z hz h0 h1.le s hs.le
  have h3 := he.tendsto (hΦ.mem z hz h0 h1.le s hs.le)
    (by rw [h2]; exact mul_pos h0 (Real.exp_pos s)) (by rwa [h2])
  refine tendsto_nhds_unique h3 (((he.tendsto hz h0 h1).comp
    (tendsto_atBot_add_const_left atBot s tendsto_id)).congr' ?_)
  filter_upwards [eventually_le_atBot 0] with t ht
  refine (hΦ.add z hz h0 h1.le s t hs.le ?_).symm
  rw [Real.exp_add, ← mul_assoc]
  exact (mul_exp_le_of_nonpos (mul_pos h0 (Real.exp_pos s)).le ht).trans hs.le

/-- The end point map is equivariant. -/
theorem smul (hf : IsRadialFunction ρ f a R N c₁) (h : InvariantRetraction ρ N W R)
    (hΦ : IsFlowLines ρ f R N c₁ Φ) (n : G) {z : V} (hz : z ∈ N) (h1 : f z < c₁) :
    e (ρ n z) = ρ n (e z) := by
  have h2 : f (ρ n z) = f z := hf.map n z
  rcases (hf.nonneg z).eq_or_lt' with h0 | h0
  · rw [he.fixed z h0, he.fixed _ (h2.trans h0)]
  · refine tendsto_nhds_unique (he.tendsto (h.smul_mem_base n hz) (by rwa [h2])
      (by rwa [h2])) ((((ρ n).continuous.tendsto _).comp (he.tendsto hz h0 h1)).congr' ?_)
    filter_upwards [eventually_le_atBot 0] with s hs
    exact (hΦ.smul n z hz h0 h1.le s ((mul_exp_le_of_nonpos h0.le hs).trans h1.le)).symm

/-- **Continuity of the end point map**, also at the points of the zero set of `f`. -/
theorem continuousOn (hf : IsRadialFunction ρ f a R N c₁) (hΦ : IsFlowLines ρ f R N c₁ Φ) :
    ContinuousOn e {y ∈ N | f y < c₁} := by
  obtain ⟨B, hB, α, hα, hb⟩ := he.bound
  intro z hz
  have hfz : ContinuousAt f z := hf.continuous.continuousAt
  refine continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt hz fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
  have hu' : ∀ {p q : V}, ‖q - p‖ < ε → (p, q) ∈ u := fun {p q} hpq =>
    hεu (by rwa [dist_comm, dist_eq_norm])
  rcases (hf.nonneg z).eq_or_lt' with h0 | h0
  · -- at the zero set the map is close to the identity
    have h1 : ContinuousAt (fun y => B * f y ^ α) z :=
      continuousAt_const.mul (hfz.rpow_const (Or.inr hα.le))
    have h2 : ∀ᶠ y in 𝓝 z, B * f y ^ α < ε := h1.eventually (gt_mem_nhds (by
      change B * f z ^ α < ε
      rw [h0, Real.zero_rpow hα.ne', mul_zero]
      exact hε))
    refine ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds h2) self_mem_nhdsWithin, id,
      continuousWithinAt_id, fun y hy => hu' ?_⟩
    rcases (hf.nonneg y).eq_or_lt' with h3 | h3
    · rwa [he.fixed y h3, id, sub_self, norm_zero]
    · have h4 := hb y hy.2.1 h3 hy.2.2 0 le_rfl
      rw [hΦ.zero, mul_zero, Real.exp_zero, mul_one] at h4
      exact h4.trans_lt hy.1
  · -- elsewhere it is a uniform limit of the time `s` maps of the flow
    have h1 : Tendsto (fun s => B * c₁ ^ α * Real.exp (α * s)) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hα)).const_mul
        (B * c₁ ^ α)
    obtain ⟨s, hs, hs0⟩ :=
      ((h1.eventually (gt_mem_nhds hε)).and (eventually_le_atBot 0)).exists
    refine ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds (hfz.eventually (lt_mem_nhds h0)))
      self_mem_nhdsWithin, fun y => Φ y s, ?_, fun y hy => hu' ?_⟩
    · exact ContinuousWithinAt.comp (g := fun p : V × ℝ => Φ p.1 p.2) (f := fun y => (y, s))
        (hΦ.continuousWithinAt hf hz.1 h0 hz.2 hs0)
        (by fun_prop) fun y hy => ⟨hy, hs0⟩
    · refine (hb y hy.2.1 hy.1 hy.2.2 s hs0).trans_lt (lt_of_le_of_lt ?_ hs)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hB) (Real.exp_pos _).le
      exact Real.rpow_le_rpow hy.1.le hy.2.2.le hα.le

/-- **Continuity of the family of the curves**, also at the end points. -/
theorem continuousOn_flatCurve (hf : IsRadialFunction ρ f a R N c₁)
    (hΦ : IsFlowLines ρ f R N c₁ Φ) :
    ContinuousOn (fun p : V × ℝ => flatCurve (Φ p.1) (e p.1) p.2)
      ({y ∈ N | 0 < f y ∧ f y < c₁} ×ˢ
        Iic 1) := by
  obtain ⟨B, hB, α, hα, hb⟩ := he.bound
  set P := {y ∈ N | 0 < f y ∧ f y < c₁} with hP
  have hsub : ∀ t : ℝ, t ≤ 1 → 0 < t → 1 - t⁻¹ ≤ 0 := fun t ht h0 =>
    sub_nonpos.mpr ((one_le_inv₀ h0).mpr ht)
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  rcases le_or_gt t 0 with h0 | h0
  · have hcont : ContinuousWithinAt (fun p : V × ℝ => e p.1) (P ×ˢ Iic 1) (z, t) :=
      ContinuousWithinAt.comp (g := e) (f := Prod.fst)
        (he.continuousOn hf hΦ z ⟨hz.1, hz.2.2⟩) continuousWithinAt_fst
        fun p hp => ⟨hp.1.1, hp.1.2.2⟩
    refine continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt
      ⟨hz, ht⟩ fun u hu => ?_
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
    -- the function `exp(α(1 - 1/t))` is small for small `t`
    have h1 : Tendsto (fun s => B * c₁ ^ α * Real.exp (α * s)) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hα)).const_mul
        (B * c₁ ^ α)
    obtain ⟨s₀, hs₀⟩ := eventually_atBot.mp (h1.eventually (gt_mem_nhds hε))
    have h2 : Tendsto (fun t : ℝ => 1 - t⁻¹) (𝓝[>] 0) atBot :=
      tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)
    have h3 : ∀ᶠ r in 𝓝 t, 0 < r → 1 - r⁻¹ ≤ s₀ := by
      rcases h0.lt_or_eq with h0 | rfl
      · filter_upwards [gt_mem_nhds h0] with r hr hr' using absurd hr hr'.not_gt
      · exact eventually_nhdsWithin_iff.mp (h2.eventually (eventually_le_atBot s₀))
    refine ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds
      (continuousAt_snd.eventually h3)) self_mem_nhdsWithin, _, hcont, fun p hp => ?_⟩
    apply hεu
    rcases le_or_gt p.2 0 with h4 | h4
    · rwa [flatCurve_of_nonpos h4, dist_self]
    · rw [flatCurve_of_pos h4, dist_eq_norm]
      refine (hb p.1 hp.2.1.1 hp.2.1.2.1 hp.2.1.2.2 _ (hsub _ hp.2.2 h4)).trans_lt
        (lt_of_le_of_lt ?_ (hs₀ _ (hp.1 h4)))
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hB) (Real.exp_pos _).le
      exact Real.rpow_le_rpow hp.2.1.2.1.le hp.2.1.2.2.le hα.le
  · have h1 : ContinuousWithinAt (fun p : V × ℝ => Φ p.1 (1 - p.2⁻¹)) ((P ×ˢ Iic 1) ∩
        {p | 0 < p.2}) (z, t) := by
      refine ContinuousWithinAt.comp (g := fun p : V × ℝ => Φ p.1 p.2)
        (f := fun p : V × ℝ => (p.1, 1 - p.2⁻¹))
        (hΦ.continuousWithinAt hf hz.1 hz.2.1 hz.2.2 (hsub t ht h0)) ?_ ?_
      · exact (continuousAt_fst.prodMk (continuousAt_const.sub
          (continuousAt_snd.inv₀ h0.ne'))).continuousWithinAt
      · exact fun p hp => ⟨⟨hp.1.1.1, hp.1.1.2.2⟩, hsub _ hp.1.2 hp.2⟩
    have h2 : {p : V × ℝ | 0 < p.2} ∈ 𝓝 (z, t) := (isOpen_Ioi.preimage continuous_snd).mem_nhds h0
    refine (h1.congr (fun p hp => flatCurve_of_pos hp.2)
      (flatCurve_of_pos h0)).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds h2))

end IsEndPoint

end TopComb.CompactNonprincipalTube
