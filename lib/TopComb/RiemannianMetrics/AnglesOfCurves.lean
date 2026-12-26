module

public import TopComb.RiemannianMetrics.InjectivityRadius
public import TopComb.LengthSpaces.Angles
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TopComb.MetricAngles.EuclideanCurves

/-!
# The angle between curves in a Riemannian manifold

Let `p` be a point of a Riemannian manifold. In exponential coordinates at `p` the distance is
almost the Euclidean one: for every `ε > 0` there is a radius `r` with
`|dist (exp_p v) (exp_p w) - ‖v - w‖| ≤ ε * min ‖v‖ ‖w‖` for `‖v‖, ‖w‖ < r`
(`exists_abs_dist_riemannianExp_sub_le`). The error is small compared with the *smaller* of the two
vectors. This is what is needed for the comparison angles of two points whose distances from `p`
tend to zero independently of each other, and it does not follow from the fact that the quotient of
the two distances tends to `1`.

## Main results

* `hasAngle_riemannianExp_comp_iff`: the angle of two curves in the manifold is the angle of their images in
  exponential coordinates.
* `hasAngle_of_hasMFDerivWithinAt`: **the metric angle of two curves with nonzero velocities at
  their common starting point exists and is the angle of the velocities** for the scalar product of
  the tangent space.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 5.1.
-/

@[expose] public section

open Bundle Filter InnerProductGeometry Manifold Metric Set TauCeti TauCeti.Manifold
open TopComb.LengthSpaces
open scoped ContDiff Manifold NNReal Topology

noncomputable section

namespace TopComb.RiemannianMetrics

/-! ### An estimate in inner product spaces -/

section Inner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- If `v` is short compared with `c`, the distance from `v` to `c • e` is almost `c - ⟪v, e⟫`. -/
private theorem norm_smul_sub_le {v e : V} (he : ‖e‖ = 1) {c K : ℝ} (hK : 2 ≤ K)
    (hc : K * ‖v‖ ≤ c) : ‖c • e - v‖ ≤ c - inner ℝ v e + ‖v‖ / K := by
  have hv := norm_nonneg v
  have hi := abs_le.1 (abs_real_inner_le_norm v e)
  rw [he, mul_one] at hi
  have hK0 : (0 : ℝ) < K := by linarith
  have h0 : 0 ≤ c - inner ℝ v e + ‖v‖ / K := by
    have : 0 ≤ ‖v‖ / K := by positivity
    nlinarith
  refine abs_le_of_sq_le_sq' ?_ h0 |>.2
  have h1 : ‖c • e - v‖ ^ 2 = c ^ 2 - 2 * c * inner ℝ v e + ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
      real_inner_comm]
    ring
  rw [h1]
  obtain ⟨d, hd⟩ : ∃ d, d = ‖v‖ / K := ⟨_, rfl⟩
  have hd' : d * K = ‖v‖ := by rw [hd]; field_simp
  rw [← hd]
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have h2 : ‖v‖ ^ 2 ≤ d * c := by nlinarith
  nlinarith [sq_nonneg (inner ℝ v e - d), mul_nonneg hd0 hv]

private theorem sub_inner_le_norm {v e : V} (he : ‖e‖ = 1) (c : ℝ) :
    c - inner ℝ v e ≤ ‖c • e - v‖ := by
  have h := real_inner_le_norm (c • e - v) e
  rw [he, mul_one, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he] at h
  linarith

end Inner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- **Short geodesics are shortest paths**, uniformly near a point `p`: on a small ball of the
tangent space, two vectors on the same line through the origin have the same distance as their
images under the exponential map. -/
theorem exists_forall_dist_riemannianExp_smul (p : M) : ∃ r > 0, ∀ (e : TangentSpace I p) (s t : ℝ),
    ‖s • e‖ < r → ‖t • e‖ < r →
      dist (riemannianExp I M p (s • e)) (riemannianExp I M p (t • e)) = |t - s| * ‖e‖ := by
  obtain ⟨r, hr, W, hW, h⟩ := exists_mem_nhds_forall_isNormalDomain_ball (I := I) p
  have hp := (h p (mem_of_mem_nhds hW)).1
  have hc : ContinuousAt (riemannianExp I M p) 0 :=
    continuousAt_riemannianExp (zero_mem_expDomain (I := I) p)
  obtain ⟨r', hr', hW'⟩ := Metric.mem_nhds_iff.1
    (hc.preimage_mem_nhds (by rwa [riemannianExp_zero]))
  refine ⟨min (r / 2) r', by positivity, fun e s t hs ht ↦ ?_⟩
  rcases eq_or_ne e 0 with rfl | he
  · simp
  have he' : 0 < ‖e‖ := norm_pos_iff.2 he
  have hs' := hs; have ht' := ht
  rw [norm_smul, Real.norm_eq_abs, lt_min_iff] at hs ht
  have hdom : ∀ u : ℝ, |u| * ‖e‖ < r / 2 → u ∈ geodesicInterval I M p e := fun u hu ↦
    mem_geodesicInterval_iff_smul_mem_expDomain.2 (hp.subset_expDomain
      (mem_ball_zero_iff.2 (by rw [norm_smul, Real.norm_eq_abs]; linarith)))
  have hsub : Ioo (-(r / 2 / ‖e‖)) (r / 2 / ‖e‖) ⊆ geodesicInterval I M p e := fun u hu ↦
    hdom u (by rw [← lt_div_iff₀ he']; exact abs_lt.2 hu)
  have hmem : ∀ u : ℝ, |u| * ‖e‖ < r / 2 → u ∈ Ioo (-(r / 2 / ‖e‖)) (r / 2 / ‖e‖) := fun u hu ↦
    abs_lt.1 (by rwa [lt_div_iff₀ he'])
  have hγ : IsGeodesicCurveOn I (maximalGeodesic I M p e) (Ioo (-(r / 2 / ‖e‖)) (r / 2 / ‖e‖)) :=
    (isGeodesicCurveOnFrom_maximalGeodesic p e).isGeodesicCurveOn.mono isOpen_Ioo.uniqueDiffOn hsub
  have hs1 := hmem s hs.1
  have hv : ‖curveVelocity I (maximalGeodesic I M p e) s‖ = ‖e‖ :=
    norm_curveVelocity_maximalGeodesic (hsub hs1)
  have hsW : maximalGeodesic I M p e s ∈ W := by
    rw [← riemannianExp_smul]
    exact hW' (mem_ball_zero_iff.2 (hs'.trans_le (min_le_right _ _)))
  have h1 : |t - s| * ‖e‖ < r := by
    have := abs_sub t s
    nlinarith [mul_le_mul_of_nonneg_right this he'.le]
  rw [riemannianExp_smul, riemannianExp_smul,
    dist_eq_of_isGeodesicCurveOn hγ hs1 (hmem t ht.1) (h _ hsW).1 (by rwa [hv]), hv]

/-- **In exponential coordinates the distance is almost Euclidean**, with an error that is small
compared with the shorter vector. -/
theorem exists_abs_dist_riemannianExp_sub_le (p : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, IsNormalDomain I M p (ball 0 r) ∧ ∀ v ∈ ball (0 : TangentSpace I p) r,
      ∀ w ∈ ball (0 : TangentSpace I p) r,
        |dist (riemannianExp I M p v) (riemannianExp I M p w) - ‖v - w‖| ≤
          ε * min ‖v‖ ‖w‖ := by
  obtain ⟨K, hK, hK2⟩ : ∃ K : ℝ, 2 ≤ K ∧ 2 / K ≤ ε / 2 :=
    ⟨max 2 (4 / ε), le_max_left _ _, by
      rw [div_le_iff₀ (by positivity)]
      calc (2 : ℝ) = ε / 2 * (4 / ε) := by field_simp; norm_num
        _ ≤ _ := by gcongr; exact le_max_right _ _⟩
  have hK0 : 0 < K := by linarith
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * (2 * (1 + K)) ≤ ε / 2 :=
    ⟨min 1 (ε / 2 / (2 * (1 + K))), by positivity, min_le_left _ _, by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, (k : ℝ) = 1 + δ := ⟨⟨1 + δ, by positivity⟩, rfl⟩
  obtain ⟨r₁, hr₁, hn, h₁⟩ := exists_isNormalDomain_ball_dist_riemannianExp_bounds (I := I) p
    (c := k) (by rw [← NNReal.coe_lt_coe, hk]; simpa using hδ)
  obtain ⟨r₂, hr₂, h₂⟩ := exists_forall_dist_riemannianExp_smul (I := I) p
  simp only [hk] at h₁
  set f := riemannianExp I M p with hf
  -- the case in which `v` is the shorter vector
  have key : ∀ v w : TangentSpace I p, ‖w‖ < min r₁ r₂ → ‖v‖ ≤ ‖w‖ →
      |dist (f v) (f w) - ‖v - w‖| ≤ ε * ‖v‖ := by
    intro v w hw hvw
    have hv := norm_nonneg v
    have hmem : ∀ u : TangentSpace I p, ‖u‖ ≤ ‖w‖ → u ∈ ball (0 : TangentSpace I p) r₁ :=
      fun u hu ↦ mem_ball_zero_iff.2 (hu.trans_lt (hw.trans_le (min_le_left _ _)))
    have hb : ∀ u u' : TangentSpace I p, ‖u‖ ≤ ‖w‖ → ‖u'‖ ≤ ‖w‖ →
        |dist (f u) (f u') - ‖u - u'‖| ≤ δ * ‖u - u'‖ := by
      intro u u' hu hu'
      obtain ⟨h3, h4⟩ := h₁ u (hmem u hu) u' (hmem u' hu')
      have h5 : ‖u - u'‖ * (1 - δ) ≤ dist (f u) (f u') := by
        have : 0 ≤ dist (f u) (f u') := dist_nonneg
        nlinarith [norm_nonneg (u - u')]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rcases le_or_gt ‖w‖ (K * ‖v‖) with hwK | hwK
    · refine (hb v w hvw le_rfl).trans ?_
      have h3 : ‖v - w‖ ≤ (1 + K) * ‖v‖ := by linarith [norm_sub_le v w]
      calc δ * ‖v - w‖ ≤ δ * ((1 + K) * ‖v‖) := by gcongr
        _ = δ * (1 + K) * ‖v‖ := by ring
        _ ≤ ε * ‖v‖ := by gcongr; nlinarith
    · have hw0 : 0 < ‖w‖ := (by positivity : 0 ≤ K * ‖v‖).trans_lt hwK
      obtain ⟨e, he⟩ : ∃ e : TangentSpace I p, e = ‖w‖⁻¹ • w := ⟨_, rfl⟩
      have he1 : ‖e‖ = 1 := by
        rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
      have hwe : ‖w‖ • e = w := by rw [he, smul_smul, mul_inv_cancel₀ hw0.ne', one_smul]
      have hKv : 0 ≤ K * ‖v‖ := by positivity
      have hn1 : ‖(K * ‖v‖) • e‖ = K * ‖v‖ := by
        rw [norm_smul, he1, mul_one, Real.norm_of_nonneg hKv]
      have hr2 : ‖w‖ < r₂ := hw.trans_le (min_le_right _ _)
      have hd1 : dist (f ((K * ‖v‖) • e)) (f w) = ‖w‖ - K * ‖v‖ := by
        have := h₂ e (K * ‖v‖) ‖w‖ (by rw [hn1]; linarith) (by rwa [hwe])
        rwa [hwe, he1, mul_one, abs_of_pos (by linarith)] at this
      have hd2 : dist (f (-(K * ‖v‖) • e)) (f w) = ‖w‖ + K * ‖v‖ := by
        have := h₂ e (-(K * ‖v‖)) ‖w‖ (by rw [neg_smul, norm_neg, hn1]; linarith) (by rwa [hwe])
        rwa [hwe, he1, mul_one, abs_of_pos (by linarith), sub_neg_eq_add] at this
      have h3 := norm_smul_sub_le (v := v) he1 hK le_rfl
      have h4 := norm_smul_sub_le (v := -v) he1 hK (c := K * ‖v‖) (by rw [norm_neg])
      rw [inner_neg_left, norm_neg] at h4
      have h5 := norm_smul_sub_le (v := v) he1 hK hwK.le
      have h6 := sub_inner_le_norm (v := v) he1 ‖w‖
      rw [hwe] at h5 h6
      have h7 : ‖v - (K * ‖v‖) • e‖ ≤ (1 + K) * ‖v‖ := by
        have := norm_sub_le v ((K * ‖v‖) • e)
        rw [hn1] at this; linarith
      have h8 : ‖v - -(K * ‖v‖) • e‖ ≤ (1 + K) * ‖v‖ := by
        have := norm_sub_le v (-(K * ‖v‖) • e)
        rw [neg_smul, norm_neg, hn1] at this; rw [neg_smul]; linarith
      have h9 := (abs_le.1 (hb v ((K * ‖v‖) • e) hvw (by rw [hn1]; exact hwK.le))).2
      have h10 := (abs_le.1 (hb v (-(K * ‖v‖) • e) hvw
        (by rw [neg_smul, norm_neg, hn1]; exact hwK.le))).2
      have h11 := dist_triangle (f v) (f ((K * ‖v‖) • e)) (f w)
      have h12 := dist_triangle (f (-(K * ‖v‖) • e)) (f v) (f w)
      rw [dist_comm (f (-(K * ‖v‖) • e)) (f v)] at h12
      have e1 : ‖v - (K * ‖v‖) • e‖ = ‖(K * ‖v‖) • e - v‖ := norm_sub_rev _ _
      have e2 : ‖v - -(K * ‖v‖) • e‖ = ‖(K * ‖v‖) • e - -v‖ := by
        congr 1; rw [neg_smul]; abel
      have e3 : ‖v - w‖ = ‖w - v‖ := norm_sub_rev _ _
      have h13 : δ * ((1 + K) * ‖v‖) ≤ ε / 2 * ‖v‖ := by
        calc δ * ((1 + K) * ‖v‖) = δ * (1 + K) * ‖v‖ := by ring
          _ ≤ ε / 2 * ‖v‖ := by gcongr; nlinarith
      have h14 : 2 * (‖v‖ / K) ≤ ε / 2 * ‖v‖ := by
        calc 2 * (‖v‖ / K) = 2 / K * ‖v‖ := by ring
          _ ≤ _ := by gcongr
      have h15 := mul_le_mul_of_nonneg_left h7 hδ.le
      have h16 := mul_le_mul_of_nonneg_left h8 hδ.le
      have h17 : 0 ≤ ‖v‖ / K := by positivity
      rw [abs_le]
      constructor <;> linarith
  refine ⟨min r₁ r₂, by positivity, hn.ball (ball_subset_ball (min_le_left _ _)) (by positivity),
    fun v hv w hw ↦ ?_⟩
  rw [mem_ball_zero_iff] at hv hw
  rcases le_total ‖v‖ ‖w‖ with h | h
  · rw [min_eq_left h]; exact key v w hw h
  · rw [min_eq_right h, dist_comm, norm_sub_rev]; exact key w v hv h

/-! ### Comparison angles in exponential coordinates -/

theorem hasAngle_iff_tendsto_cos {X : Type*} [PseudoMetricSpace X] {γ η : ℝ → X} {θ : ℝ} :
    HasAngle γ η θ ↔ θ ∈ Icc 0 Real.pi ∧
      Tendsto (fun q ↦ Real.cos (compAngleAt 0 γ η q)) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 (Real.cos θ)) := by
  refine ⟨fun h ↦ ⟨h.mem_Icc, (Real.continuous_cos.tendsto θ).comp h⟩, fun ⟨h, h'⟩ ↦ ?_⟩
  have := (Real.continuous_arccos.tendsto _).comp h'
  rw [Real.arccos_cos h.1 h.2] at this
  exact this.congr fun q ↦ Real.arccos_cos (compAngleAt_nonneg _ _ _ _) (compAngleAt_le_pi _ _ _ _)

/-- **The angle of two curves is the angle of their images in exponential coordinates.** -/
theorem hasAngle_riemannianExp_comp_iff {p : M} {u w : ℝ → TangentSpace I p} {θ : ℝ} (hu0 : u 0 = 0)
    (hw0 : w 0 = 0) (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) (hw : Tendsto w (𝓝[>] 0) (𝓝 0)) :
    HasAngle (riemannianExp I M p ∘ u) (riemannianExp I M p ∘ w) θ ↔ HasAngle u w θ := by
  set f := riemannianExp I M p with hf
  have hf0 : f 0 = p := riemannianExp_zero (I := I) p
  have key : Tendsto (fun q ↦ Real.cos (compAngleAt 0 (f ∘ u) (f ∘ w) q) -
      Real.cos (compAngleAt 0 u w q)) (𝓝[>] 0 ×ˢ 𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨r, hr, hn, h⟩ := exists_abs_dist_riemannianExp_sub_le (I := I) p
      (ε := min 1 (ε / 5)) (by positivity)
    filter_upwards [prod_mem_prod (hu.eventually (ball_mem_nhds _ hr))
      (hw.eventually (ball_mem_nhds _ hr))] with q hq
    obtain ⟨h1, h2⟩ := hq
    have ha : dist ((f ∘ u) 0) ((f ∘ u) q.1) = ‖u q.1‖ := by
      rw [Function.comp_apply, Function.comp_apply, hu0, hf0,
        hn.dist_riemannianExp_eq_of_mem_ball subset_rfl h1]
    have hb : dist ((f ∘ w) 0) ((f ∘ w) q.2) = ‖w q.2‖ := by
      rw [Function.comp_apply, Function.comp_apply, hw0, hf0,
        hn.dist_riemannianExp_eq_of_mem_ball subset_rfl h2]
    have ha' : dist (u 0) (u q.1) = ‖u q.1‖ := by rw [hu0, dist_zero_left]
    have hb' : dist (w 0) (w q.2) = ‖w q.2‖ := by rw [hw0, dist_zero_left]
    have h3 := h _ h1 _ h2
    rw [dist_zero_right, Real.norm_eq_abs]
    rcases (norm_nonneg (u q.1)).eq_or_lt with h0 | hapos
    · rw [← h0, min_eq_left (norm_nonneg _), mul_zero] at h3
      have h4 := sub_eq_zero.1 (abs_nonpos_iff.1 h3)
      rw [compAngleAt, compAngleAt, ha, hb, ha', hb', Function.comp_apply, Function.comp_apply, h4,
        dist_eq_norm, sub_self, abs_zero]
      exact hε
    rcases (norm_nonneg (w q.2)).eq_or_lt with h0 | hbpos
    · rw [← h0, min_eq_right (norm_nonneg _), mul_zero] at h3
      have h4 := sub_eq_zero.1 (abs_nonpos_iff.1 h3)
      rw [compAngleAt, compAngleAt, ha, hb, ha', hb', Function.comp_apply, Function.comp_apply, h4,
        dist_eq_norm, sub_self, abs_zero]
      exact hε
    have m1 := MetricAngles.isModelTriangle_curves (γ := f ∘ u) (η := f ∘ w)
      (by simp only [Function.comp_apply, hu0, hw0]) q.1 q.2
    have m2 := MetricAngles.isModelTriangle_curves (γ := u) (η := w) (by rw [hu0, hw0]) q.1 q.2
    rw [ha, hb] at m1
    rw [ha', hb'] at m2
    rw [compAngleAt, compAngleAt, ha, hb, ha', hb', m1.cos_compAngle_zero hapos hbpos,
      m2.cos_compAngle_zero hapos hbpos, dist_eq_norm (u q.1), Function.comp_apply,
      Function.comp_apply]
    set a := ‖u q.1‖
    set b := ‖w q.2‖
    set c := dist (f (u q.1)) (f (w q.2))
    set C := ‖u q.1 - w q.2‖
    have hC : C ≤ a + b := norm_sub_le _ _
    have hC0 : 0 ≤ C := norm_nonneg _
    have hc0 : 0 ≤ c := dist_nonneg
    have hmin : 0 < min a b := lt_min hapos hbpos
    have h5 : |c - C| ≤ min a b :=
      h3.trans (mul_le_of_le_one_left hmin.le (min_le_left _ _))
    have h6 : |c - C| ≤ ε / 5 * min a b := h3.trans (by gcongr; exact min_le_right _ _)
    have h7 : c + C ≤ 5 * max a b := by
      have := (abs_le.1 h5).2
      have h8 := min_le_max (a := a) (b := b)
      have h9 := le_max_left a b
      have h10 := le_max_right a b
      linarith
    have h8 : (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) - (a ^ 2 + b ^ 2 - C ^ 2) / (2 * a * b) =
        -((c - C) * (c + C)) / (2 * a * b) := by ring
    rw [h8, abs_div, abs_neg, abs_mul, abs_of_nonneg (add_nonneg hc0 hC0),
      abs_of_pos (by positivity : 0 < 2 * a * b), div_lt_iff₀ (by positivity)]
    calc |c - C| * (c + C) ≤ ε / 5 * min a b * (5 * max a b) := by gcongr
      _ = ε * (a * b) := by rw [← min_mul_max a b]; ring
      _ < ε * (2 * a * b) := by have := mul_pos hapos hbpos; nlinarith
  rw [hasAngle_iff_tendsto_cos, hasAngle_iff_tendsto_cos]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using h.sub key
  · simpa using h.add key

omit [IsRiemannianManifold I M] in
/-- The velocity of a curve is its velocity in exponential coordinates at the starting point. -/
theorem _root_.TauCeti.Manifold.IsNormalDomain.hasDerivWithinAt_riemannianLog_comp {p : M}
    {U : Set (TangentSpace I p)} (h : IsNormalDomain I M p U) {γ : ℝ → M} {v : TangentSpace I p}
    {s : Set ℝ} {t : ℝ} (h0 : γ t = p)
    (hγ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ s t ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    HasDerivWithinAt (riemannianLog I M p U ∘ γ) v s t := by
  subst h0
  have h1 := hasDerivWithinAt_comp_curve
    (h.mdifferentiableAt_riemannianLog h.self_mem_image) hγ
  rwa [h.mvfderiv_riemannianLog_self] at h1

/-- **The metric angle between two curves in a Riemannian manifold is the angle of their
velocities.** If two curves start at the same point `p` and have nonzero one-sided velocities `v`
and `w` there, the angle between them in the sense of metric spaces exists and is
`arccos (⟪v, w⟫ / (‖v‖ * ‖w‖))` for the scalar product of the tangent space at `p`. -/
theorem hasAngle_of_hasMFDerivWithinAt {p : M} {γ η : ℝ → M} {v w : TangentSpace I p}
    (hγ0 : γ 0 = p) (hη0 : η 0 = p) (hv : v ≠ 0) (hw : w ≠ 0)
    (hγ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hη : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I η (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)) :
    HasAngle γ η (angle v w) := by
  obtain ⟨r, hr, hn⟩ := exists_isNormalDomain_ball (I := I) p
  set L := riemannianLog I M p (ball 0 r) with hL
  have hL0 : L p = 0 := hn.riemannianLog_self
  have aux {ζ : ℝ → M} {z : TangentSpace I p} (h0 : ζ 0 = p)
      (h : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I ζ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight z)) :
      riemannianExp I M p ∘ (L ∘ ζ) =ᶠ[𝓝[>] 0] ζ := by
    have h1 : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ζ t ∈ riemannianExp I M p '' ball 0 r :=
      h.continuousWithinAt (by rw [h0]; exact hn.image_mem_nhds)
    exact (h1.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)).mono
      fun t ht ↦ riemannianExp_riemannianLog ht
  have h1 := hn.hasDerivWithinAt_riemannianLog_comp hγ0 hγ
  have h3 := hn.hasDerivWithinAt_riemannianLog_comp hη0 hη
  have e1 : (L ∘ γ) 0 = 0 := by rw [Function.comp_apply, hγ0, hL0]
  have e2 : (L ∘ η) 0 = 0 := by rw [Function.comp_apply, hη0, hL0]
  have h5 : HasAngle (L ∘ γ) (L ∘ η) (angle v w) :=
    MetricAngles.hasAngle_of_hasDerivWithinAt (e1.trans e2.symm) hv hw h1 h3
  have h6 := (hasAngle_riemannianExp_comp_iff e1 e2
    (e1 ▸ h1.continuousWithinAt.mono Ioi_subset_Ici_self)
    (e2 ▸ h3.continuousWithinAt.mono Ioi_subset_Ici_self)).2 h5
  have h0 : riemannianExp I M p 0 = p := riemannianExp_zero p
  exact (MetricAngles.hasAngle_congr (by rw [Function.comp_apply, e1, h0, hγ0]) (aux hγ0 hγ)
    (by rw [Function.comp_apply, e2, h0, hη0]) (aux hη0 hη)).1 h6

end TopComb.RiemannianMetrics
