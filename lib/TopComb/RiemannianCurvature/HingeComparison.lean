module

public import TopComb.RiemannianCurvature.ModelDistance
public import TopComb.RiemannianMetrics.InjectivityRadius
import TauCeti.Geometry.Manifold.Riemannian.LengthSpace
import TopComb.ModelSpaces.ScaledForms
import TopComb.RiemannianCurvature.LocalLipschitz
import TopComb.RiemannianMetrics.AlmostEuclidean

/-!
# Comparison of distances in exponential coordinates

Let the exponential map at a point `c` of a Riemannian manifold be a diffeomorphism on the ball of
radius `R` in the tangent space, where `√κ R ≤ π`. The pullback of the Riemannian metric to this
ball is compared with the metric of the model space of constant curvature `κ`, which is
`modelSq κ` (`TopComb.RiemannianCurvature.ModelDistance`). If the pullback is at least the metric of
the model space, then the distances satisfy

`modelDist κ u v ≤ dist (exp_c u) (exp_c v)` for `‖u‖ + ‖v‖ < R`,

and the reverse inequality holds if the pullback is at most the metric of the model space. So the
map from the manifold to the model space that preserves the polar coordinates does not increase, or
does not decrease, small distances. Conversely, an inequality for the distances near a vector `x`
implies the inequality of the metrics at `x`.

The proofs compare the lengths of curves. A shortest path of the model space is used as a curve in a
metric space, so its equation is not needed.

This is the metric part of Theorem 6.5.4 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, in every dimension.

## Main results

* `hasMetricDifferentialAt_riemannianExp`: in exponential coordinates the distance of the manifold
  has the pullback metric as its metric differential.
* `modelDist_le_dist_riemannianExp`, `dist_riemannianExp_le_modelDist`: the comparison of distances.
* `modelSq_le_of_eventually_modelDist_le`, `le_modelSq_of_eventually_le_modelDist`: the converse.
-/

public section

open Bundle Manifold Set Filter Topology Asymptotics TauCeti TauCeti.Manifold
open TopComb.RiemannianMetrics TopComb.MetricCones TopComb.Discontinuity
open scoped ContDiff ENNReal Manifold RealInnerProductSpace

noncomputable section

namespace TopComb.RiemannianCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {c : M} {κ R : ℝ} {u v x : TangentSpace I c} {U : Set (TangentSpace I c)}

private theorem exists_forall_of_eventually {X : Type*} [TopologicalSpace X] {x : X}
    {P : X × X → Prop} (h : ∀ᶠ p in 𝓝 (x, x), P p) :
    ∃ W ∈ 𝓝 x, ∀ v ∈ W, ∀ w ∈ W, P (v, w) := by
  rw [nhds_prod_eq] at h
  obtain ⟨W, hW, hWP⟩ := mem_prod_self_iff.1 h
  exact ⟨W, hW, fun v hv w hw ↦ hWP (mk_mem_prod hv hw)⟩

/-! ### The metric differential of a Riemannian manifold -/

/-- In exponential coordinates the distance of a Riemannian manifold has the metric differential
`z ↦ ‖d(exp_c)_x z‖ ^ 2` at every vector `x` of a normal domain. -/
theorem hasMetricDifferentialAt_riemannianExp (hU : IsNormalDomain I M c U) (hx : x ∈ U) :
    HasMetricDifferentialAt (fun v w ↦ dist (riemannianExp I M c v) (riemannianExp I M c w))
      (fun z ↦ ‖mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) x z‖ ^ 2) x := by
  have : FiniteDimensional ℝ (TangentSpace I c) := inferInstanceAs (FiniteDimensional ℝ E)
  have hφ : ContMDiffAt 𝓘(ℝ, TangentSpace I c) I 1 (riemannianExp I M c) x :=
    ((contMDiffOn_riemannianExp (I := I) c).contMDiffAt
      ((isOpen_expDomain c).mem_nhds (hU.subset_expDomain hx))).of_le (by simp)
  obtain ⟨C, hC, hCb⟩ := ContinuousLinearMap.bound
    (mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) x)
  refine IsLittleO.of_bound fun η hη ↦ ?_
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, ε ≤ 1 ∧ 3 * ε * C ^ 2 ≤ η := by
    refine ⟨min 1 (η / (3 * C ^ 2)), by positivity, min_le_left _ _, ?_⟩
    have h1 := min_le_right 1 (η / (3 * C ^ 2))
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  filter_upwards [eventually_abs_dist_sub_norm_coordVector_le hφ
    (hU.injective_mfderiv_riemannianExp hx) hε] with p hp
  have h1 : ‖coordVector I (riemannianExp I M c) x (p.1 - p.2)‖ ≤ C * ‖p.1 - p.2‖ := hCb _
  change |dist (riemannianExp I M c p.1) (riemannianExp I M c p.2) ^ 2 -
    ‖coordVector I (riemannianExp I M c) x (p.1 - p.2)‖ ^ 2| ≤ _
  set d := dist (riemannianExp I M c p.1) (riemannianExp I M c p.2)
  set N := ‖coordVector I (riemannianExp I M c) x (p.1 - p.2)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hd : 0 ≤ d := dist_nonneg
  rw [Real.norm_of_nonneg (by positivity)]
  obtain ⟨h2, h3⟩ := abs_le.1 hp
  have h4 : N ^ 2 ≤ C ^ 2 * ‖p.1 - p.2‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hN h1 2
  have h5 : 3 * ε * N ^ 2 ≤ η * ‖p.1 - p.2‖ ^ 2 := by
    calc 3 * ε * N ^ 2 ≤ 3 * ε * (C ^ 2 * ‖p.1 - p.2‖ ^ 2) := by gcongr
      _ = 3 * ε * C ^ 2 * ‖p.1 - p.2‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  have h6 : ε * N ≤ N := mul_le_of_le_one_left hN hε1
  refine le_trans ?_ h5
  rw [show d ^ 2 - N ^ 2 = (d - N) * (d + N) by ring, abs_mul, abs_of_nonneg (add_nonneg hd hN)]
  calc |d - N| * (d + N) ≤ (ε * N) * (3 * N) := by gcongr; linarith
    _ = 3 * ε * N ^ 2 := by ring

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- The pullback of the Riemannian metric is not degenerate on a normal domain. -/
theorem exists_mul_norm_sq_le_norm_mfderiv_riemannianExp_sq (hU : IsNormalDomain I M c U)
    (hx : x ∈ U) : ∃ a > 0, ∀ z : TangentSpace I c,
      a * ‖z‖ ^ 2 ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) x z‖ ^ 2 := by
  have : FiniteDimensional ℝ (TangentSpace I c) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨K, hK, h⟩ := (coordVector I (riemannianExp I M c) x).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (hU.injective_mfderiv_riemannianExp hx))
  have hK' : (0 : ℝ) < K := hK
  refine ⟨((K : ℝ) ^ 2)⁻¹, by positivity, fun z ↦ ?_⟩
  have h1 : ‖z‖ ≤ K * ‖coordVector I (riemannianExp I M c) x z‖ := by
    have h2 := h.le_mul_norm_sub z 0
    rwa [map_zero, neg_add_eq_sub, neg_add_eq_sub, zero_sub, zero_sub, norm_neg, norm_neg] at h2
  rw [inv_mul_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg z) h1 2

/-! ### Comparison of distances -/

/-- **Comparison of distances for a metric that is at least the metric of the model space.** Let
`exp_c` be a diffeomorphism on the ball of radius `R` with `√κ R ≤ π`. If the pullback of the
Riemannian metric to this ball is at least the metric of the model space of curvature `κ`, then the
distance of `exp_c u` and `exp_c v` is at least that of the corresponding points of the model space,
for `‖u‖ + ‖v‖ < R`. -/
theorem modelDist_le_dist_riemannianExp (hU : IsNormalDomain I M c (Metric.ball 0 R))
    (hR : √κ * R ≤ Real.pi)
    (hle : ∀ x ∈ Metric.ball (0 : TangentSpace I c) R, ∀ z, modelSq κ x z ≤
      ‖mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) x z‖ ^ 2)
    (huv : ‖u‖ + ‖v‖ < R) :
    modelDist κ u v ≤ dist (riemannianExp I M c u) (riemannianExp I M c v) := by
  have hur : ‖u‖ < R := by linarith [norm_nonneg v]
  have hvr : ‖v‖ < R := by linarith [norm_nonneg u]
  have hball : ∀ w : TangentSpace I c, ‖w‖ < R → √κ * ‖w‖ ≤ Real.pi := fun w hw ↦
    (mul_le_mul_of_nonneg_left hw.le (Real.sqrt_nonneg κ)).trans hR
  have hball' : ∀ w : TangentSpace I c, ‖w‖ < R → √κ * ‖w‖ < Real.pi := fun w hw ↦ by
    rcases (Real.sqrt_nonneg κ).eq_or_lt with h | h
    · rw [← h, zero_mul]; exact Real.pi_pos
    · exact (mul_lt_mul_of_pos_left hw h).trans_le hR
  have hdu := hU.dist_riemannianExp_eq_of_mem_ball subset_rfl (mem_ball_zero_iff.2 hur)
  have hdv := hU.dist_riemannianExp_eq_of_mem_ball subset_rfl (mem_ball_zero_iff.2 hvr)
  set y := riemannianExp I M c u
  set y' := riemannianExp I M c v
  have hD : dist y y' < R := by
    have := dist_triangle_left y y' c
    linarith
  -- the estimate with a curve of length less than `L`
  have key : ∀ ε > 0, ∀ L, dist y y' < L → L < R → modelDist κ u v ≤ (1 + ε) * L := by
    intro ε hε L hL hLR
    have : IsLengthSpace M := isLengthSpace I
    obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt_ofReal hL
    have hL0 : 0 < L := dist_nonneg.trans_lt hL
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ riemannianExp I M c '' Metric.ball 0 R := by
      intro t ht
      refine hU.mem_image_riemannianExp_ball subset_rfl ?_
      have h1 : edist y (γ t) + edist (γ t) y' ≤ ENNReal.ofReal L := by
        rw [← hγ.source, ← hγ.target]
        calc _ ≤ eVariationOn γ (Icc 0 t) + eVariationOn γ (Icc t 1) :=
              add_le_add (eVariationOn.edist_le γ (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1))
                (eVariationOn.edist_le γ (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2))
          _ = eVariationOn γ (Icc 0 1) := by
              simpa using eVariationOn.Icc_add_Icc γ ht.1 ht.2 (s := univ) (mem_univ t)
          _ ≤ _ := hlen.le
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
        ENNReal.ofReal_le_ofReal_iff hL0.le] at h1
      have h2 := dist_triangle c y (γ t)
      have h3 := dist_triangle_right c (γ t) y'
      linarith
    set δ : ℝ → TangentSpace I c := fun t ↦ riemannianLog I M c (Metric.ball 0 R) (γ t)
    have hδR : ∀ t ∈ Icc (0 : ℝ) 1, ‖δ t‖ < R := fun t ht ↦
      mem_ball_zero_iff.1 (riemannianLog_mem (hmem t ht))
    have hδγ : ∀ t ∈ Icc (0 : ℝ) 1, riemannianExp I M c (δ t) = γ t := fun t ht ↦
      riemannianExp_riemannianLog (hmem t ht)
    have hδc : ContinuousOn δ (Icc 0 1) :=
      hU.contMDiffOn_riemannianLog.continuousOn.comp hγ.continuousOn hmem
    have hδ0 : δ 0 = u := by
      simp only [δ]
      rw [hγ.source, hU.riemannianLog_riemannianExp (mem_ball_zero_iff.2 hur)]
    have hδ1 : δ 1 = v := by
      simp only [δ]
      rw [hγ.target, hU.riemannianLog_riemannianExp (mem_ball_zero_iff.2 hvr)]
    have h1 := edist_le_mul_eVariationOn (γ := γ) (δ := fun t ↦ modelPoint κ (δ t))
      zero_le_one (C := ENNReal.ofReal (1 + ε)) fun t ht ↦ by
        have hx := mem_ball_zero_iff.2 (hδR t ht)
        obtain ⟨a, ha, hac⟩ := exists_mul_norm_sq_le_norm_mfderiv_riemannianExp_sq hU hx
        obtain ⟨W, hW, hWP⟩ := exists_forall_of_eventually
          ((hasMetricDifferentialAt_modelDist (hball' _ (hδR t ht))).eventually_le
            (hasMetricDifferentialAt_riemannianExp hU hx) (fun _ _ ↦ dist_nonneg)
            (hle _ hx) ha hac hε)
        refine ⟨δ ⁻¹' W ∩ Icc 0 1, inter_mem (hδc t ht hW) self_mem_nhdsWithin,
          fun s hs s' hs' ↦ ?_⟩
        have h2 := hWP _ hs.1 _ hs'.1
        rw [hδγ s hs.2, hδγ s' hs'.2] at h2
        rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (by positivity),
          dist_modelPoint (hball _ (hδR s hs.2)) (hball _ (hδR s' hs'.2))]
        exact ENNReal.ofReal_le_ofReal h2
    simp only [hδ0, hδ1] at h1
    have h2 := h1.trans (mul_le_mul_right hlen.le _)
    rwa [edist_dist, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff
      (by positivity), dist_modelPoint (hball _ hur) (hball _ hvr)] at h2
  have hlim : Tendsto (fun η : ℝ ↦ (1 + η) * (dist y y' + η)) (𝓝[>] 0) (𝓝 (dist y y')) := by
    have h1 : Continuous fun η : ℝ ↦ (1 + η) * (dist y y' + η) := by fun_prop
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hD)] with η hη
  exact key η hη.1 _ (by linarith [hη.1]) (by linarith [hη.2])

/-- **Comparison of distances for a metric that is at most the metric of the model space.** Let
`exp_c` be a diffeomorphism on the ball of radius `R` with `√κ R ≤ π`. If the pullback of the
Riemannian metric to this ball is at most the metric of the model space of curvature `κ`, then the
distance of `exp_c u` and `exp_c v` is at most that of the corresponding points of the model space,
for `‖u‖ + ‖v‖ < R`. -/
theorem dist_riemannianExp_le_modelDist (hU : IsNormalDomain I M c (Metric.ball 0 R))
    (hR : √κ * R ≤ Real.pi)
    (hle : ∀ x ∈ Metric.ball (0 : TangentSpace I c) R, ∀ z,
      ‖mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) x z‖ ^ 2 ≤ modelSq κ x z)
    (huv : ‖u‖ + ‖v‖ < R) :
    dist (riemannianExp I M c u) (riemannianExp I M c v) ≤ modelDist κ u v := by
  rcases subsingleton_or_nontrivial (TangentSpace I c) with hs | hs
  · rw [Subsingleton.elim u v, dist_self]; exact modelDist_nonneg _ _ _
  have hur : ‖u‖ < R := by linarith [norm_nonneg v]
  have hvr : ‖v‖ < R := by linarith [norm_nonneg u]
  have hball : ∀ w : TangentSpace I c, ‖w‖ < R → √κ * ‖w‖ ≤ Real.pi := fun w hw ↦
    (mul_le_mul_of_nonneg_left hw.le (Real.sqrt_nonneg κ)).trans hR
  have hball' : ∀ w : TangentSpace I c, ‖w‖ < R → √κ * ‖w‖ < Real.pi := fun w hw ↦ by
    rcases (Real.sqrt_nonneg κ).eq_or_lt with h | h
    · rw [← h, zero_mul]; exact Real.pi_pos
    · exact (mul_lt_mul_of_pos_left hw h).trans_le hR
  have : IsGeodesicSpace (KCone κ (AngSphere (TangentSpace I c))) :=
    ModelSpaces.isGeodesicSpace_kCone_angSphere κ
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (modelPoint κ u) (modelPoint κ v)
  have hD := modelDist_le_add (hball u hur) (hball v hvr)
  rw [← dist_modelPoint (hball u hur) (hball v hvr)] at hD
  choose δ hδr hδ using fun t ↦ exists_modelPoint_eq (γ t)
  have hδR : ∀ t ∈ Icc (0 : ℝ) 1, ‖δ t‖ < R := by
    intro t ht
    have h1 := KCone.abs_radius_sub_le (γ t) (modelPoint κ u)
    have h2 := KCone.abs_radius_sub_le (γ t) (modelPoint κ v)
    rw [radius_modelPoint (hball u hur), dist_comm, hγ.dist_source_apply ht] at h1
    rw [radius_modelPoint (hball v hvr), hγ.dist_apply_target ht] at h2
    have h3 := (abs_le.1 h1).2
    have h4 := (abs_le.1 h2).2
    rw [hδr]
    linarith
  have hδc : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto δ (𝓝[Icc 0 1] t) (𝓝 (δ t)) := by
    intro t ht
    refine tendsto_of_tendsto_modelDist (hball' _ (hδR t ht)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs using hball _ (hδR s hs)
    · have h1 := tendsto_iff_dist_tendsto_zero.1 (hγ.continuousOn t ht)
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [← dist_modelPoint (hball _ (hδR s hs)) (hball _ (hδR t ht)), hδ, hδ]
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : TangentSpace I c, ‖w‖ < R → γ t = modelPoint κ w →
      δ t = w := by
    intro t ht w hw h
    have h1 : Tendsto (fun _ : ℕ ↦ δ t) atTop (𝓝 w) := by
      refine tendsto_of_tendsto_modelDist (hball' w hw)
        (Eventually.of_forall fun _ ↦ hball _ (hδR t ht)) ?_
      rw [← dist_modelPoint (hball _ (hδR t ht)) (hball w hw), hδ, h, dist_self]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique tendsto_const_nhds h1
  have hδ0 : δ 0 = u := hend 0 (left_mem_Icc.2 zero_le_one) u hur hγ.source
  have hδ1 : δ 1 = v := hend 1 (right_mem_Icc.2 zero_le_one) v hvr hγ.target
  have key : ∀ ε > 0, dist (riemannianExp I M c u) (riemannianExp I M c v) ≤
      (1 + ε) * modelDist κ u v := by
    intro ε hε
    have h1 := edist_le_mul_eVariationOn (γ := γ) (δ := fun t ↦ riemannianExp I M c (δ t))
      zero_le_one (C := ENNReal.ofReal (1 + ε)) fun t ht ↦ by
        have hx := mem_ball_zero_iff.2 (hδR t ht)
        obtain ⟨a, ha, hac⟩ := exists_mul_norm_sq_le_modelSq (hball' _ (hδR t ht))
        obtain ⟨W, hW, hWP⟩ := exists_forall_of_eventually
          ((hasMetricDifferentialAt_riemannianExp hU hx).eventually_le
            (hasMetricDifferentialAt_modelDist (hball' _ (hδR t ht)))
            (fun _ _ ↦ modelDist_nonneg _ _ _) (hle _ hx) ha hac hε)
        refine ⟨δ ⁻¹' W ∩ Icc 0 1, inter_mem (hδc t ht hW) self_mem_nhdsWithin,
          fun s hs s' hs' ↦ ?_⟩
        have h2 := hWP _ hs.1 _ hs'.1
        rw [← dist_modelPoint (hball _ (hδR s hs.2)) (hball _ (hδR s' hs'.2)), hδ, hδ] at h2
        rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal h2
    simp only [hδ0, hδ1] at h1
    rwa [hγ.eVariationOn_eq, edist_dist, edist_dist, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity),
      dist_modelPoint (hball _ hur) (hball _ hvr)] at h1
  have hlim : Tendsto (fun η : ℝ ↦ (1 + η) * modelDist κ u v) (𝓝[>] 0)
      (𝓝 (modelDist κ u v)) := by
    have h1 : Continuous fun η : ℝ ↦ (1 + η) * modelDist κ u v := by fun_prop
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with η hη using key η hη

/-! ### From distances to metrics -/

omit [I.Boundaryless] [IsRiemannianManifold I M] in
private theorem norm_mfderiv_smul_sq (t : ℝ) (z : TangentSpace I c) :
    ‖mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) x (t • z)‖ ^ 2 =
      t ^ 2 * ‖mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) x z‖ ^ 2 := by
  change ‖coordVector I (riemannianExp I M c) x (t • z)‖ ^ 2 =
    t ^ 2 * ‖coordVector I (riemannianExp I M c) x z‖ ^ 2
  rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- If near `x` the distances of the manifold are at least those of the model space, then the
pullback of the Riemannian metric is at least the metric of the model space at `x`. -/
theorem modelSq_le_of_eventually_modelDist_le (hU : IsNormalDomain I M c U) (hx : x ∈ U)
    (hκ : √κ * ‖x‖ < Real.pi)
    (h : ∀ᶠ p : TangentSpace I c × TangentSpace I c in 𝓝 (x, x),
      modelDist κ p.1 p.2 ≤ dist (riemannianExp I M c p.1) (riemannianExp I M c p.2))
    (z : TangentSpace I c) :
    modelSq κ x z ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) x z‖ ^ 2 :=
  (hasMetricDifferentialAt_modelDist hκ).le_of_eventually_le
    (hasMetricDifferentialAt_riemannianExp hU hx) (modelDist_nonneg κ) (modelSq_smul κ x)
    norm_mfderiv_smul_sq h z

/-- If near `x` the distances of the manifold are at most those of the model space, then the
pullback of the Riemannian metric is at most the metric of the model space at `x`. -/
theorem le_modelSq_of_eventually_le_modelDist (hU : IsNormalDomain I M c U) (hx : x ∈ U)
    (hκ : √κ * ‖x‖ < Real.pi)
    (h : ∀ᶠ p : TangentSpace I c × TangentSpace I c in 𝓝 (x, x),
      dist (riemannianExp I M c p.1) (riemannianExp I M c p.2) ≤ modelDist κ p.1 p.2)
    (z : TangentSpace I c) :
    ‖mfderiv 𝓘(ℝ, TangentSpace I c) I (riemannianExp I M c) x z‖ ^ 2 ≤ modelSq κ x z :=
  (hasMetricDifferentialAt_riemannianExp hU hx).le_of_eventually_le
    (hasMetricDifferentialAt_modelDist hκ) (fun _ _ ↦ dist_nonneg) norm_mfderiv_smul_sq
    (modelSq_smul κ x) h z

end TopComb.RiemannianCurvature
