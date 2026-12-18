module

public import MetricReconstruction.KarcherHemisphere

@[expose] public section

/-!
# Rips reconstruction below the spherical hemisphere radius

Every support point of a Rips law is the center of a support ball. Applying
support-ball localization at every atom permits adjoining the Karcher mean to
the Rips support. In the closed convention, the sum of support logarithms gives nearby centers
whose open balls still contain the support.
-/

noncomputable section

open Bundle Filter Metric Real Set TopComb TopComb.Jung TauCeti TauCeti.Manifold
open scoped ContDiff ContinuousMap ENNReal InnerProductSpace Manifold Topology BigOperators

namespace MetricReconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Open Rips reconstruction at radii at most the convexity and spherical hemisphere radii. -/
theorem karcherHomotopyEquiv_riemannian_vietorisRipsLt_of_le_hemisphereRadius
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 2) :
    ∃ e : ComplexThickening (vietorisRipsLt M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLt hr) x := by
  have : ProperSpace M := properSpace_of_completeSpace I
  have hs (μ : ComplexThickening (vietorisRipsLt M r))
      (c : M) (hc : c ∈ μ.1.weights.support) :
      ∀ x ∈ μ.1.weights.support, x ∈ ball c r :=
    fun x hx => mem_ball.mpr ((mem_vietorisRipsLt.mp μ.2).2 x hx c hc)
  refine karcherHomotopyEquiv_vietorisRipsLt hr (fun μ => ?_) (fun μ y hy x hx => ?_)
  · obtain ⟨c, hc⟩ := μ.1.support_nonempty
    exact (unique_karcherMean_mem_openBall_of_le_hemisphereRadius hκ hK hρ hrκ (hs μ c hc)).1
  · have hyx := (unique_karcherMean_mem_openBall_of_le_hemisphereRadius hκ hK hρ hrκ
      (hs μ x hx)).2 y hy
    simpa only [dist_comm x y] using mem_ball.mp hyx

omit [MeasurableSpace M] [BorelSpace M] in
/-- The center atom of a closed Rips law is a limit of centers whose open balls of the same
radius contain the law. The sum of the support logarithms points strictly inward at every
atom on the support sphere. -/
theorem exists_tendsto_openSupportBall_of_support_diam_le_hemisphereRadius
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 2)
    {μ : FiniteProbability M} {c : M} (hc : c ∈ μ.weights.support)
    (hd : ∀ x ∈ μ.weights.support, ∀ y ∈ μ.weights.support, dist x y ≤ r) :
    ∃ γ : ℝ → M, Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 c) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ μ.weights.support, x ∈ ball (γ t) r := by
  have hk := sqrt_pos.mpr hκ
  have h2κ : √κ * (2 * r) ≤ π := by linarith
  have hU := isNormalDomain_ball_of_half_le_convexityRadius hκ hK
    (show 0 < 2 * r by positivity) (by convert hρ using 2; ring) h2κ c
  let expc := riemannianExp I M c
  let v := riemannianLog I M c (ball (0 : TangentSpace I c) (2 * r))
  have hbox (x : M) (hx : x ∈ μ.weights.support) : x ∈ ball c (2 * r) :=
    mem_ball.mpr ((hd x hx c hc).trans_lt (by linarith))
  have him (x : M) (hx : x ∈ μ.weights.support) : x ∈ expc '' ball 0 (2 * r) := by
    rw [hU.image_riemannianExp_ball_eq_ball subset_rfl]
    exact hbox x hx
  have he (x : M) (hx : x ∈ μ.weights.support) : expc (v x) = x :=
    riemannianExp_riemannianLog (him x hx)
  have hn (x : M) (hx : x ∈ μ.weights.support) : ‖v x‖ = dist c x :=
    (hU.dist_eq_norm_riemannianLog_of_mem_ball subset_rfl (hbox x hx)).symm
  have hang {d : ℝ} (hd : d ≤ r) : √κ * d ≤ π / 2 :=
    (mul_le_mul_of_nonneg_left hd hk.le).trans hrκ
  have hcosr : 0 ≤ cos (√κ * r) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, show 0 ≤ √κ * r by positivity], hrκ⟩
  have hinner (x) (hx : x ∈ μ.weights.support) (hcx : dist c x = r)
      (b) (hb : b ∈ μ.weights.support) : 0 ≤ ⟪v b, v x⟫_ℝ := by
    by_cases hb0 : v b = 0
    · simp [hb0]
    have hstay {γ : unitInterval → M} (hγ : IsMetricSegment γ (expc (v b)) (expc (v x)))
        (t : unitInterval) : γ t ∈ ball c (2 * r) := by
      rw [he b hb, he x hx] at hγ
      by_cases ht : t = 1
      · rw [ht, hγ.target]
        exact hbox x hx
      have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))
      have htB := mul_le_mul_of_nonneg_left (hd b hb x hx) t.2.1
      rw [mem_ball, dist_comm]
      linarith [dist_triangle c b (γ t), hγ.dist_source t, hd c hc b hb,
        mul_lt_mul_of_pos_right ht' hr]
    have hπ : √κ * dist (expc (v b)) (expc (v x)) ≤ π := by
      rw [he b hb, he x hx]
      linarith [hang (hd b hb x hx), pi_pos]
    have hcomp : cos (√κ * dist (expc (v b)) (expc (v x))) ≤ modelCos κ (v b) (v x) :=
      cos_dist_le_modelCos_of_normalBall_of_segment hκ hK
        ((le_div_iff₀ hk).mpr (by simpa only [mul_comm] using h2κ)) hU
        (riemannianLog_mem (him b hb)) (riemannianLog_mem (him x hx))
        (fun hγ => hstay hγ) hπ
    rw [he b hb, he x hx] at hcomp
    have hcx' : cos (√κ * r) ≤ modelCos κ (v b) (v x) :=
      (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
        (mul_le_mul_of_nonneg_left (hd b hb x hx) hk.le)).trans hcomp
    rw [modelCos, curvatureCosine_of_pos hκ, curvatureCosine_of_pos hκ, hn x hx, hcx] at hcx'
    have hprod := mul_le_mul_of_nonneg_right (cos_le_one (√κ * ‖v b‖)) hcosr
    have hpos : 0 ≤ ⟪modelVec κ (v b), modelVec κ (v x)⟫_ℝ := by
      apply nonneg_of_mul_nonneg_right _ hκ
      linarith only [hcx', hprod]
    have hsine (q) (hq : q ∈ μ.weights.support) (hq0 : v q ≠ 0) :
        0 < curvatureSine κ ‖v q‖ / ‖v q‖ := by
      rw [curvatureSine_of_pos hκ]
      have hqn := norm_pos_iff.mpr hq0
      refine div_pos (div_pos (sin_pos_of_pos_of_lt_pi (mul_pos hk hqn) ?_) hk) hqn
      rw [hn q hq]
      linarith [hang (hd c hc q hq), pi_pos]
    have hx0 : v x ≠ 0 := by
      have : 0 < ‖v x‖ := by rwa [hn x hx, hcx]
      exact norm_pos_iff.mp this
    rw [modelVec, modelVec, real_inner_smul_left, inner_smul_right] at hpos
    exact nonneg_of_mul_nonneg_right
      (nonneg_of_mul_nonneg_right hpos (hsine b hb hb0)) (hsine x hx hx0)
  let w := ∑ x ∈ μ.weights.support, v x
  let γ (t : ℝ) := expc (t • w)
  have hγ0 : γ 0 = c := by simp [γ, expc, riemannianExp_zero]
  have hedom := expDomain_eq_univ_of_completeSpace (I := I) c
  have hexp : Continuous expc := by
    rw [← continuousOn_univ, ← hedom]
    exact continuousOn_riemannianExp c
  have htend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝 c) := by
    rw [← hγ0]
    exact (hexp.comp (continuous_id.smul continuous_const)).continuousAt
  refine ⟨γ, htend.mono_left nhdsWithin_le_nhds, ?_⟩
  have hnear : ∀ x ∈ (μ.weights.support : Set M), ∀ᶠ t in 𝓝[>] (0 : ℝ),
      x ∈ ball (γ t) r := by
    intro x hx
    rcases (hd c hc x hx).lt_or_eq with hlt | hcx
    · have hxc : c ∈ ball x r := mem_ball.mpr hlt
      filter_upwards [(htend.mono_left nhdsWithin_le_nhds).eventually
        (isOpen_ball.mem_nhds hxc)] with t ht
      simpa only [mem_ball, dist_comm x (γ t)] using ht
    · have hw : 0 < ⟪w, v x⟫_ℝ := by
        rw [show w = ∑ b ∈ μ.weights.support, v b by rfl, sum_inner]
        refine Finset.sum_pos' (fun b hb => hinner x hx hcx b hb) ⟨x, hx, ?_⟩
        rw [real_inner_self_eq_norm_sq, hn x hx, hcx]
        positivity
      filter_upwards [eventually_dist_riemannianExp_smul_lt hedom hw] with t ht
      change dist (γ t) (expc (v x)) < ‖v x‖ at ht
      rw [he x hx, hn x hx, hcx] at ht
      exact mem_ball.mpr (by rwa [dist_comm])
  exact (eventually_all_finite μ.weights.support.finite_toSet).2 hnear

/-- Closed Rips reconstruction at radii at most the convexity and spherical hemisphere radii. -/
theorem karcherHomotopyEquiv_riemannian_vietorisRipsLe_of_le_hemisphereRadius
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 2) :
    ∃ e : ComplexThickening (vietorisRipsLe M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLe hr.le) x := by
  have : ProperSpace M := properSpace_of_completeSpace I
  have hs (μ : ComplexThickening (vietorisRipsLe M r))
      (c : M) (hc : c ∈ μ.1.weights.support) :
      ∃ γ : ℝ → M, Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 c) ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ μ.1.weights.support, x ∈ ball (γ t) r :=
    exists_tendsto_openSupportBall_of_support_diam_le_hemisphereRadius hκ hr hK hρ hrκ hc
      (mem_vietorisRipsLe.mp μ.2).2
  refine karcherHomotopyEquiv_vietorisRipsLe hr.le (fun μ => ?_) (fun μ y hy x hx => ?_)
  · obtain ⟨c, hc⟩ := μ.1.support_nonempty
    obtain ⟨γ, -, hγ⟩ := hs μ c hc
    obtain ⟨t, ht⟩ := hγ.exists
    exact (unique_karcherMean_mem_openBall_of_le_hemisphereRadius hκ hK hρ hrκ ht).1
  · obtain ⟨γ, hlim, hγ⟩ := hs μ x hx
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ closedBall y r := by
      filter_upwards [hγ] with t ht
      have h := (unique_karcherMean_mem_openBall_of_le_hemisphereRadius hκ hK hρ hrκ ht).2 y hy
      exact mem_closedBall.mpr (by simpa only [dist_comm (γ t) y] using (mem_ball.mp h).le)
    exact mem_closedBall.mp (isClosed_closedBall.mem_of_tendsto hlim hmem)

/-- Closed Rips reconstruction below the convexity and spherical hemisphere radii. -/
theorem karcherHomotopyEquiv_riemannian_vietorisRipsLe_of_lt_hemisphereRadius
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r < convexityRadius M) (hrκ : √κ * r < π / 2) :
    ∃ e : ComplexThickening (vietorisRipsLe M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_vietorisRipsLe hr.le) x :=
  karcherHomotopyEquiv_riemannian_vietorisRipsLe_of_le_hemisphereRadius hκ hr hK hρ.le hrκ.le

end MetricReconstruction
