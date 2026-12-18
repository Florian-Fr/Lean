module

public import MetricReconstruction.KarcherSupportRange
import TopComb.Riemannian.KarcherMidpoint

@[expose] public section

/-!
# Radial projection onto a support ball

At a point on the support sphere, hinge comparisons to the center and to an
exterior point use opposite tangent directions. The two bounds show that radial
projection decreases each distance that is below twice the support radius.
A comparison from a point inside the support ball fits both hinges into a normal
ball when `r < ρ(M)` and `√κ * r < π / 2`. This localizes every global Karcher
minimizer of a finite law supported in the closed ball.
-/

noncomputable section

open Bundle Metric Real Set TopComb TopComb.Jung TauCeti TauCeti.Manifold
open scoped ContDiff ContinuousMap ENNReal InnerProductSpace Manifold

namespace MetricReconstruction

private theorem cos_lt_of_inwardHinge {a b u q : ℝ} (ha : 0 < a) (haπ : a ≤ π / 3)
    (hb : 0 < b) (hba : b ≤ a) (hin : cos a ≤ cos a * cos u + sin a * q) :
    cos b * cos u - sin b * q < cos u := by
  have hsina := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have hsinb := sin_pos_of_pos_of_lt_pi hb (by linarith [pi_pos])
  have hbcos : cos b < 1 := by
    simpa only [cos_zero] using
      cos_lt_cos_of_nonneg_of_le_pi (x := 0) le_rfl (by linarith [pi_pos]) hb
  have hab : sin a ≤ sin (a + b) := by
    by_cases h : a + b ≤ π / 2
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h (by linarith)
    · rw [← sin_pi_sub (a + b)]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith)
        (by linarith)
  rw [sin_add] at hab
  have hcoeff : sin a * (1 - cos b) ≤ sin b * cos a := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff (sub_nonneg.mpr (cos_le_one u))
  have hin' : cos a * (1 - cos u) ≤ sin a * q := by linarith
  have hin'' := mul_le_mul_of_nonneg_left hin' hsinb.le
  have hgain := mul_pos hsina (sub_pos.mpr hbcos)
  apply (mul_lt_mul_iff_of_pos_left hsina).mp
  nlinarith only [hmul, hin'', hgain]

private theorem modelCos_smul_unit {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) {u : V} (hu : ‖u‖ = 1) (v : V) :
    modelCos κ (s • u) v =
      cos (√κ * s) * cos (√κ * ‖v‖) +
        sin (√κ * s) * (κ * ⟪u, modelVec κ v⟫_ℝ / √κ) := by
  have hnorm : ‖s • u‖ = s := by simp [norm_smul, hu, Real.norm_of_nonneg hs.le]
  have hv : modelVec κ (s • u) = (sin (√κ * s) / √κ) • u := by
    rw [modelVec, hnorm, curvatureSine_of_pos hκ, smul_smul, div_mul_cancel₀ _ hs.ne']
  rw [modelCos, hnorm, hv, curvatureCosine_of_pos hκ, curvatureCosine_of_pos hκ,
    real_inner_smul_left]
  ring

private theorem modelCos_neg_smul_unit {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) {u : V} (hu : ‖u‖ = 1) (v : V) :
    modelCos κ (-(s • u)) v =
      cos (√κ * s) * cos (√κ * ‖v‖) -
        sin (√κ * s) * (κ * ⟪u, modelVec κ v⟫_ℝ / √κ) := by
  rw [← smul_neg, modelCos_smul_unit hκ hs (by rwa [norm_neg]), inner_neg_left]
  ring

private theorem segment_mem_ball_of_perimeter_lt {X : Type*} [PseudoMetricSpace X]
    {z a b : X} {R : ℝ} (h : dist z a + dist z b + dist a b < 2 * R)
    {γ : unitInterval → X} (hγ : IsMetricSegment γ a b) (t : unitInterval) :
    γ t ∈ ball z R := by
  have ha := hγ.dist_source t
  have hb := hγ.dist_eq t 1
  rw [hγ.target] at hb
  change dist (γ t) b = |(t : ℝ) - 1| * dist a b at hb
  rw [abs_of_nonpos (sub_nonpos.mpr t.2.2)] at hb
  rw [mem_ball, dist_comm]
  linarith [dist_triangle z a (γ t), dist_triangle z b (γ t), dist_comm b (γ t)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private theorem exists_radial_projection {c y : M} {r : ℝ} (hr : 0 < r) (hry : r < dist c y) :
    ∃ (z : M) (u : TangentSpace I z), ‖u‖ = 1 ∧ dist c z = r ∧
      dist z y = dist c y - r ∧ riemannianExp I M z (-(r • u)) = c ∧
      riemannianExp I M z ((dist c y - r) • u) = y := by
  obtain ⟨w, hwy, hwn, hseg⟩ := exists_isMetricSegment (I := I) c y
  let d := dist c y
  have hd : 0 < d := hr.trans hry
  let t : ℝ := r / d
  have ht0 : 0 ≤ t := div_nonneg hr.le hd.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hd).mpr (by simpa [d] using hry.le)
  have htd : t * d = r := div_mul_cancel₀ r hd.ne'
  let σ := maximalGeodesic I M c w
  have he (a : ℝ) : riemannianExp I M c (a • w) = σ a := riemannianExp_smul c w a
  let z := σ t
  have hdom : geodesicInterval I M c w = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace, preimage_univ]
  have hmem (a : ℝ) : a ∈ geodesicInterval I M c w := by simp [hdom]
  let W := curveVelocityWithin I σ (geodesicInterval I M c w) t
  have hWn : ‖W‖ = d := (norm_curveVelocityWithin_maximalGeodesic (hmem t)).trans hwn
  let u := d⁻¹ • W
  have hun : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), hWn, inv_mul_cancel₀ hd.ne']
  have hex (a : ℝ) : riemannianExp I M z (a • W) = σ (t + a) := by
    rw [riemannianExp_smul]
    exact (maximalGeodesic_add (hmem t) (hmem (t + a))).symm
  refine ⟨z, u, hun, ?_, ?_, ?_, ?_⟩
  · change dist c (σ t) = r
    rw [← he t]
    exact (hseg.dist_source ⟨t, ht0, ht1⟩).trans htd
  · have h := hseg.dist_eq ⟨t, ht0, ht1⟩ 1
    rw [hseg.target] at h
    change dist (riemannianExp I M c (t • w)) y = |t - 1| * d at h
    rw [he t, abs_of_nonpos (sub_nonpos.mpr ht1)] at h
    linarith only [h, htd]
  · have hscalar : r * d⁻¹ = t := rfl
    rw [show -(r • u) = (-t) • W by rw [show u = d⁻¹ • W by rfl, smul_smul, hscalar, neg_smul],
      hex, add_neg_cancel, ← he 0, zero_smul, riemannianExp_zero]
  · change riemannianExp I M z ((d - r) • u) = y
    have hscalar : (d - r) * d⁻¹ = 1 - t := by
      rw [sub_mul, mul_inv_cancel₀ hd.ne']
      rfl
    rw [show u = d⁻¹ • W by rfl, smul_smul, hscalar, hex,
      show t + (1 - t) = 1 by ring, ← he 1, one_smul, hwy]

/-- An exterior point at distance at most twice the support radius has a radial
projection that decreases its distance to every sufficiently near support point. -/
theorem exists_radial_projection_dist_lt_of_five_quarters_le_convexityRadius {κ r : ℝ}
    (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (5 * r / 4) ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 3)
    {c y : M} (hry : r < dist c y) (hy : dist c y ≤ 2 * r) :
    ∃ z ∈ closedBall c r, ∀ x ∈ closedBall c r, dist y x < 2 * r → dist z x < dist y x := by
  obtain ⟨z, u, hun, hcz, hzy, hec, hey⟩ := exists_radial_projection (I := I) hr hry
  refine ⟨z, by rw [mem_closedBall, dist_comm, hcz], fun x hx hyx => ?_⟩
  let R := 5 * r / 2
  let d := dist c y - r
  change riemannianExp I M z (d • u) = y at hey
  change dist z y = d at hzy
  have hd : 0 < d := sub_pos.mpr hry
  have hdr : d ≤ r := by dsimp [d]; linarith
  have hk := sqrt_pos.mpr hκ
  have hRπ : √κ * R ≤ π := by dsimp [R]; linarith [pi_pos]
  have hR : R ≤ π / √κ := (le_div_iff₀ hk).mpr (by simpa [mul_comm] using hRπ)
  have hU := isNormalDomain_ball_of_half_le_convexityRadius hκ hK
    (show 0 < R by dsimp [R]; positivity)
    (show ENNReal.ofReal (R / 2) ≤ convexityRadius M by
      dsimp [R]
      convert hρ using 2
      ring) hRπ z
  have hcx : dist c x ≤ r := by rwa [dist_comm]
  have hcz' : dist z c = r := (dist_comm z c).trans hcz
  have hzx : dist z x ≤ 2 * r := by linarith [dist_triangle z c x]
  obtain ⟨v, hv, hvx⟩ := hU.mem_image_riemannianExp_ball subset_rfl
    (show dist z x < R by dsimp [R]; linarith)
  have hvn := hU.dist_riemannianExp_eq_of_mem_ball subset_rfl hv
  rw [hvx] at hvn
  have hnc : ‖-(r • u)‖ = r := by simp [norm_smul, hun, Real.norm_of_nonneg hr.le]
  have hny : ‖d • u‖ = d := by simp [norm_smul, hun, Real.norm_of_nonneg hd.le]
  have hcB : -(r • u) ∈ ball (0 : TangentSpace I z) R := by
    rw [mem_ball_zero_iff, hnc]; dsimp [R]; linarith
  have hyB : d • u ∈ ball (0 : TangentSpace I z) R := by
    rw [mem_ball_zero_iff, hny]; dsimp [R]; linarith
  have hcmpc := cos_dist_le_modelCos_of_normalBall_of_segment hκ hK hR hU hcB hv
    (fun hδ t => segment_mem_ball_of_perimeter_lt
      (z := z) (a := c) (b := x) (R := R) (by dsimp [R]; linarith)
      (by rwa [hec, hvx] at hδ) t)
    (by rw [hec, hvx]; linarith [mul_le_mul_of_nonneg_left hcx hk.le, pi_pos])
  rw [hec, hvx, modelCos_neg_smul_unit hκ hr hun, ← hvn] at hcmpc
  have hcmpy := cos_dist_le_modelCos_of_normalBall_of_segment hκ hK hR hU hyB hv
    (fun hδ t => segment_mem_ball_of_perimeter_lt
      (z := z) (a := y) (b := x) (R := R) (by dsimp [R]; linarith)
      (by rwa [hey, hvx] at hδ) t)
    (by rw [hey, hvx]; linarith [mul_le_mul_of_nonneg_left hyx.le hk.le, pi_pos])
  rw [hey, hvx, modelCos_smul_unit hκ hd hun, ← hvn] at hcmpy
  let q := κ * ⟪u, modelVec κ v⟫_ℝ / √κ
  have hcx' : cos (√κ * r) ≤ cos (√κ * dist c x) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
      (mul_le_mul_of_nonneg_left hcx hk.le)
  have hin : cos (√κ * r) ≤ cos (√κ * r) * cos (√κ * dist z x) + sin (√κ * r) * (-q) := by
    change cos (√κ * dist c x) ≤ cos (√κ * r) * cos (√κ * dist z x) - sin (√κ * r) * q at hcmpc
    linarith only [hcx', hcmpc]
  have hout := cos_lt_of_inwardHinge (mul_pos hk hr) hrκ (mul_pos hk hd)
    (mul_le_mul_of_nonneg_left hdr hk.le) hin
  have hcosLt : cos (√κ * dist y x) < cos (√κ * dist z x) := by
    change cos (√κ * dist y x) ≤ cos (√κ * d) * cos (√κ * dist z x) + sin (√κ * d) * q at hcmpy
    linarith only [hout, hcmpy]
  by_contra! hbad
  have hcosle : cos (√κ * dist z x) ≤ cos (√κ * dist y x) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left hzx hk.le, pi_pos])
      (mul_le_mul_of_nonneg_left hbad hk.le)
  exact hcosLt.not_ge hcosle

/-- A law supported in a closed ball of radius `r` has all global minimizers in
that ball when `5 * r / 4 ≤ ρ(M)` and `√κ * r ≤ π / 3`. -/
theorem mem_closedBall_of_karcherMinimizer_of_five_quarters_le_convexityRadius {κ r : ℝ}
    (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (5 * r / 4) ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 3)
    {μ : FiniteProbability M} {y c : M} (hs : ∀ x ∈ μ.weights.support, x ∈ closedBall c r)
    (hy : ∀ z, karcherFun μ y ≤ karcherFun μ z) : y ∈ closedBall c r := by
  by_contra hny
  have hry : r < dist c y := by rw [dist_comm]; exact not_le.mp hny
  have hnear : ∃ x ∈ μ.weights.support, dist y x ≤ r := by
    by_contra! hbad
    refine (hy c).not_gt (karcherFun_lt_of_forall_support_dist_lt fun x hx => ?_)
    have hcx : dist c x ≤ r := by rw [dist_comm]; exact hs x hx
    exact hcx.trans_lt (hbad x hx)
  obtain ⟨x, hx, hxy⟩ := hnear
  have h2 : dist c y ≤ 2 * r := by
    linarith [dist_triangle c x y, dist_comm c x, dist_comm x y, mem_closedBall.mp (hs x hx)]
  have hr : 0 < r := by linarith
  obtain ⟨z, hz, hproj⟩ :=
    exists_radial_projection_dist_lt_of_five_quarters_le_convexityRadius hκ hr hK hρ hrκ hry h2
  have hle (a : M) (ha : a ∈ μ.weights.support) : dist z a ≤ dist y a := by
    by_cases hya : dist y a < 2 * r
    · exact (hproj a (hs a ha) hya).le
    · have hza : dist z a ≤ 2 * r := by
        linarith [dist_triangle z c a, dist_comm c a, mem_closedBall.mp hz, mem_closedBall.mp (hs a ha)]
      exact hza.trans (not_lt.mp hya)
  have hlt := hproj x (hs x hx) (by linarith)
  have hF : karcherFun μ z < karcherFun μ y := by
    unfold karcherFun FiniteProbability.linearExt Finsupp.sum
    refine Finset.sum_lt_sum (fun a ha => ?_) ⟨x, hx, ?_⟩
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hle a ha) 2) (μ.nonneg a)
    · have hpos := lt_of_le_of_ne (μ.nonneg x) (Finsupp.mem_support_iff.mp hx).symm
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt dist_nonneg (by decide)) hpos
  exact (hy z).not_gt hF


private theorem convexityRadius_of_five_quarters {X : Type*} [MetricSpace X] {r : ℝ}
    (hρ : ENNReal.ofReal (5 * r / 4) ≤ convexityRadius X) :
    ENNReal.ofReal r ≤ convexityRadius X := by
  by_cases hr : 0 ≤ r
  · exact (ENNReal.ofReal_le_ofReal (show r ≤ 5 * r / 4 by linarith)).trans hρ
  · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hr)]

private theorem convexityRadius_lt_of_five_quarters {X : Type*} [MetricSpace X] {r : ℝ}
    (hr : 0 < r) (hρ : ENNReal.ofReal (5 * r / 4) ≤ convexityRadius X) :
    ENNReal.ofReal r < convexityRadius X :=
  ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (show r < 5 * r / 4 by linarith)).trans_le hρ

private theorem localizeSmallerBall {κ r s : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (5 * r / 4) ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 3)
    (hsr : s ≤ r) {μ : FiniteProbability M} {y c : M}
    (hs : ∀ x ∈ μ.weights.support, x ∈ closedBall c s)
    (hy : ∀ z, karcherFun μ y ≤ karcherFun μ z) : y ∈ closedBall c s :=
  mem_closedBall_of_karcherMinimizer_of_five_quarters_le_convexityRadius hκ hK
    ((ENNReal.ofReal_le_ofReal (show 5 * s / 4 ≤ 5 * r / 4 by linarith)).trans hρ)
    ((mul_le_mul_of_nonneg_left hsr (sqrt_nonneg _)).trans hrκ) hs hy

private theorem cos_lt_of_radial_midpoint {h a t u q : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hh : 0 ≤ h) (hm : h < a + t) (hmπ : a + t < π / 2)
    (htu : t ≤ u) (huπ : u ≤ π)
    (hin : cos h ≤ cos a * cos u + sin a * q) :
    cos (2 * t) * cos u - sin (2 * t) * q < cos u := by
  have hsina := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have hsint := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  have hsinb : 0 < sin (2 * t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcosm : 0 < cos (a + t) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hmπ⟩
  have hcost : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hcmh := cos_lt_cos_of_nonneg_of_le_pi hh (by linarith [pi_pos] : a + t ≤ π) hm
  have hcut := cos_le_cos_of_nonneg_of_le_pi ht.le huπ htu
  have hmul : cos (a + t) * cos u < cos h * cos t :=
    (mul_le_mul_of_nonneg_left hcut hcosm.le).trans_lt (mul_lt_mul_of_pos_right hcmh hcost)
  have hsin : sin (a + 2 * t) - sin a = 2 * cos (a + t) * sin t := by
    calc
      sin (a + 2 * t) - sin a = sin ((a + t) + t) - sin ((a + t) - t) := by
        congr 1 <;> congr 1 <;> ring
      _ = _ := by rw [sin_add, sin_sub]; ring
  have hcoef : (sin (a + 2 * t) - sin a) * cos u < sin (2 * t) * cos h := by
    rw [hsin, sin_two_mul]
    have hp := mul_lt_mul_of_pos_left hmul (show 0 < 2 * sin t by positivity)
    nlinarith only [hp]
  have hq := mul_le_mul_of_nonneg_left
    (show cos h - cos a * cos u ≤ sin a * q by linarith only [hin]) hsinb.le
  rw [sin_add] at hcoef
  apply (mul_lt_mul_iff_of_pos_left hsina).mp
  nlinarith only [hcoef, hq]

/-- If a point lies outside the support ball and within twice its radius from
the center, moving inward along a radial geodesic strictly decreases every
distance to the support ball. The inward point is chosen so that the two
comparison hinges fit in a normal ball of radius slightly greater than `2 * r`. -/
theorem exists_inward_point_dist_lt_of_lt_convexityRadius {κ r : ℝ}
    (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r < convexityRadius M) (hrκ : √κ * r < π / 2)
    {c y : M} (hry : r < dist c y) (hy : dist c y ≤ 2 * r) :
    ∃ z ∈ closedBall c r, ∀ x ∈ closedBall c r, dist z x < dist y x := by
  obtain ⟨s', -, hrs', hs'ρ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hρ
  have hk := sqrt_pos.mpr hκ
  have hbound : r < π / (2 * √κ) :=
    (lt_div_iff₀ (show 0 < 2 * √κ by positivity)).mpr (by linarith)
  let s := min s' ((r + π / (2 * √κ)) / 2)
  have hrs : r < s := lt_min (ENNReal.ofReal_lt_ofReal_iff'.mp hrs').1 (by linarith)
  have hsρ : ENNReal.ofReal s ≤ convexityRadius M :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hs'ρ.le
  have hsr : s < π / (2 * √κ) := (min_le_right _ _).trans_lt (by linarith)
  have hsπ : √κ * s < π / 2 := by
    have h := (lt_div_iff₀ (show 0 < 2 * √κ by positivity)).mp hsr
    linarith only [h]
  let R := 2 * s
  let ε := min ((dist c y - r) / 2) (s - r)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hε₁ : ε ≤ (dist c y - r) / 2 := min_le_left _ _
  have hε₂ : ε ≤ s - r := min_le_right _ _
  let a := 2 * r - dist c y + ε
  have ha : 0 < a := by dsimp [a]; linarith
  have har : a < r := by dsimp [a]; linarith
  obtain ⟨z, u, hun, hcz, hzy, hec, hey⟩ :=
    exists_radial_projection (I := I) ha (har.trans hry)
  refine ⟨z, by rw [mem_closedBall, dist_comm, hcz]; exact har.le, fun x hx => ?_⟩
  by_contra! hbad
  let b := dist c y - a
  let t := b / 2
  change dist z y = b at hzy
  change riemannianExp I M z (b • u) = y at hey
  have hb : 0 < b := by dsimp [b]; linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have hcz' : dist z c = a := (dist_comm z c).trans hcz
  have hyz : dist y z = b := (dist_comm y z).trans hzy
  have hcx : dist c x ≤ r := by rwa [mem_closedBall, dist_comm] at hx
  have hzx : dist z x ≤ a + r := by linarith [dist_triangle z c x]
  have htx : t ≤ dist z x := by
    dsimp [t]
    linarith [dist_triangle z x y, dist_comm x y]
  have h2r : √κ * (2 * r) ≤ π := by linarith
  have hRπ : √κ * R ≤ π := by dsimp [R]; linarith
  have hR : R ≤ π / √κ := (le_div_iff₀ hk).mpr (by simpa [mul_comm] using hRπ)
  have hU := isNormalDomain_ball_of_half_le_convexityRadius hκ hK
    (show 0 < R by dsimp [R]; linarith)
    (show ENNReal.ofReal (R / 2) ≤ convexityRadius M by
      simpa only [R, mul_div_cancel_left₀ s (by norm_num : (2 : ℝ) ≠ 0)] using hsρ) hRπ z
  obtain ⟨v, hv, hvx⟩ := hU.mem_image_riemannianExp_ball subset_rfl
    (show dist z x < R by dsimp [R]; linarith)
  have hvn := hU.dist_riemannianExp_eq_of_mem_ball subset_rfl hv
  rw [hvx] at hvn
  have hnc : ‖-(a • u)‖ = a := by simp [norm_smul, hun, Real.norm_of_nonneg ha.le]
  have hny : ‖b • u‖ = b := by simp [norm_smul, hun, Real.norm_of_nonneg hb.le]
  have hcB : -(a • u) ∈ ball (0 : TangentSpace I z) R := by
    rw [mem_ball_zero_iff, hnc]; dsimp [R]; linarith
  have hyB : b • u ∈ ball (0 : TangentSpace I z) R := by
    rw [mem_ball_zero_iff, hny]; dsimp [R, b]; linarith
  have hcπ : √κ * dist c x ≤ π := by
    linarith [mul_le_mul_of_nonneg_left hcx hk.le, pi_pos]
  have hzxπ : √κ * dist z x ≤ π := by
    exact (mul_le_mul_of_nonneg_left (show dist z x ≤ 2 * r by linarith) hk.le).trans h2r
  have hyxπ := (mul_le_mul_of_nonneg_left hbad hk.le).trans hzxπ
  have hcmpc := cos_dist_le_modelCos_of_normalBall_of_segment hκ hK hR hU hcB hv
    (fun hδ j => segment_mem_ball_of_perimeter_lt
      (z := z) (a := c) (b := x) (R := R) (by dsimp [R]; linarith)
      (by rwa [hec, hvx] at hδ) j) (by rwa [hec, hvx])
  rw [hec, hvx, modelCos_neg_smul_unit hκ ha hun, ← hvn] at hcmpc
  have hcmpy := cos_dist_le_modelCos_of_normalBall_of_segment hκ hK hR hU hyB hv
    (fun hδ j => segment_mem_ball_of_perimeter_lt
      (z := z) (a := y) (b := x) (R := R) (by
        dsimp [R]
        have hab : a + b = dist c y := by dsimp [b]; ring
        have haD : a + dist c y = 2 * r + ε := by dsimp [a]; ring
        linarith)
      (by rwa [hey, hvx] at hδ) j) (by rwa [hey, hvx])
  rw [hey, hvx, modelCos_smul_unit hκ hb hun, ← hvn] at hcmpy
  let q := κ * ⟪u, modelVec κ v⟫_ℝ / √κ
  have hcr : cos (√κ * r) ≤ cos (√κ * dist c x) :=
    cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
      (mul_le_mul_of_nonneg_left hcx hk.le)
  have hin : cos (√κ * r) ≤
      cos (√κ * a) * cos (√κ * dist z x) + sin (√κ * a) * (-q) := by
    change cos (√κ * dist c x) ≤
      cos (√κ * a) * cos (√κ * dist z x) - sin (√κ * a) * q at hcmpc
    linarith only [hcr, hcmpc]
  have hat : a + t = r + ε / 2 := by dsimp [t, b, a]; ring
  have hmidt : √κ * r < √κ * a + √κ * t := by
    rw [← mul_add, hat]
    exact mul_lt_mul_of_pos_left (by linarith) hk
  have hmidπ : √κ * a + √κ * t < π / 2 := by
    rw [← mul_add]
    have hmidr : a + t ≤ s := by rw [hat]; linarith
    exact (mul_le_mul_of_nonneg_left hmidr hk.le).trans_lt hsπ
  have hout := cos_lt_of_radial_midpoint (mul_pos hk ha) (mul_pos hk ht) (by positivity)
    hmidt hmidπ (mul_le_mul_of_nonneg_left htx hk.le) hzxπ hin
  have hbt : 2 * (√κ * t) = √κ * b := by dsimp [t]; ring
  rw [hbt] at hout
  have hcosLt : cos (√κ * dist y x) < cos (√κ * dist z x) := by
    change cos (√κ * dist y x) ≤
      cos (√κ * b) * cos (√κ * dist z x) + sin (√κ * b) * q at hcmpy
    linarith only [hout, hcmpy]
  exact hcosLt.not_ge (cos_le_cos_of_nonneg_of_le_pi (by positivity) hzxπ
    (mul_le_mul_of_nonneg_left hbad hk.le))

/-- Every global Karcher minimizer lies in its closed support ball when the
radius is strictly below the convexity radius and `√κ * r < π / 2`. -/
theorem mem_closedBall_of_karcherMinimizer_of_lt_convexityRadius {κ r : ℝ}
    (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r < convexityRadius M) (hrκ : √κ * r < π / 2)
    {μ : FiniteProbability M} {y c : M} (hs : ∀ x ∈ μ.weights.support, x ∈ closedBall c r)
    (hy : ∀ z, karcherFun μ y ≤ karcherFun μ z) : y ∈ closedBall c r := by
  by_contra hny
  have hry : r < dist c y := by rw [dist_comm]; exact not_le.mp hny
  have hnear : ∃ x ∈ μ.weights.support, dist y x ≤ r := by
    by_contra! hbad
    refine (hy c).not_gt (karcherFun_lt_of_forall_support_dist_lt fun x hx => ?_)
    have hcx : dist c x ≤ r := by rw [dist_comm]; exact hs x hx
    exact hcx.trans_lt (hbad x hx)
  obtain ⟨x, hx, hxy⟩ := hnear
  have h2 : dist c y ≤ 2 * r := by
    linarith [dist_triangle c x y, dist_comm c x, dist_comm x y, mem_closedBall.mp (hs x hx)]
  have hr : 0 < r := by linarith
  obtain ⟨z, -, hproj⟩ :=
    exists_inward_point_dist_lt_of_lt_convexityRadius hκ hr hK hρ hrκ hry h2
  exact (hy z).not_gt (karcherFun_lt_of_forall_support_dist_lt fun x hx => hproj x (hs x hx))

private theorem localizeStrictlySmallerBall {κ r s : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal r ≤ convexityRadius M)
    (hrκ : √κ * r ≤ π / 3) (hs : 0 < s) (hsr : s < r) {μ : FiniteProbability M} {y c : M}
    (hsupport : ∀ x ∈ μ.weights.support, x ∈ closedBall c s)
    (hy : ∀ z, karcherFun μ y ≤ karcherFun μ z) : y ∈ closedBall c s :=
  mem_closedBall_of_karcherMinimizer_of_lt_convexityRadius hκ hK
    (((ENNReal.ofReal_lt_ofReal_iff (hs.trans hsr)).mpr hsr).trans_le hρ)
    (((mul_le_mul_of_nonneg_left hsr.le (sqrt_nonneg _)).trans hrκ).trans_lt
      (by linarith [pi_pos])) hsupport hy

variable [MeasurableSpace M] [BorelSpace M]

/-- A finite law in a closed ball admits a unique Karcher mean when
`r < ρ(M)` and `√κ * r ≤ π / 3`. -/
theorem existsUnique_karcherMean_riemannian_closedBall_of_lt_convexityRadius
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r < convexityRadius M) (hrκ : √κ * r ≤ π / 3)
    {μ : FiniteProbability M} {c : M} (hs : ∀ x ∈ μ.weights.support, x ∈ closedBall c r) :
    ∃! y, IsFrechetBarycenter 2 μ.toMeasure y :=
  existsUnique_karcherMean_riemannian_closedBall_of_localizedMinimizers hκ hr hK hρ hrκ
    (mem_closedBall_of_karcherMinimizer_of_lt_convexityRadius hκ hK hρ
      (hrκ.trans_lt (by linarith [pi_pos]))) hs

/-- Closed Čech metric thickenings reconstruct when
`r < ρ(M)` and `√κ * r ≤ π / 3`. -/
theorem karcherHomotopyEquiv_riemannian_cechLe_of_lt_convexityRadius
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r < convexityRadius M) (hrκ : √κ * r ≤ π / 3) :
    ∃ e : ComplexThickening (cechLe M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLe hr) x :=
  karcherHomotopyEquiv_riemannian_cechLe_of_localizedMinimizers hκ hr hK hρ hrκ
    (mem_closedBall_of_karcherMinimizer_of_lt_convexityRadius hκ hK hρ
      (hrκ.trans_lt (by linarith [pi_pos])))

/-- A finite law in an open ball has a unique Karcher mean in the same ball when
`r ≤ ρ(M)` and `√κ * r ≤ π / 3`. -/
theorem unique_karcherMean_mem_openBall_of_le_convexityRadius
    {κ r : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 3)
    {μ : FiniteProbability M} {c : M} (hs : ∀ x ∈ μ.weights.support, x ∈ ball c r) :
    (∃! y, IsFrechetBarycenter 2 μ.toMeasure y) ∧
      ∀ y, IsFrechetBarycenter 2 μ.toMeasure y → y ∈ ball c r :=
  unique_karcherMean_mem_openBall_of_smallerLocalizedMinimizers hκ hK hρ hrκ
    (localizeStrictlySmallerBall hκ hK hρ hrκ) hs

/-- Open Čech metric thickenings reconstruct when
`r ≤ ρ(M)` and `√κ * r ≤ π / 3`. -/
theorem karcherHomotopyEquiv_riemannian_cechLt_of_le_convexityRadius
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 3) :
    ∃ e : ComplexThickening (cechLt M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLt hr) x :=
  karcherHomotopyEquiv_riemannian_cechLt_of_smallerLocalizedMinimizers hκ hr hK hρ hrκ
    (localizeStrictlySmallerBall hκ hK hρ hrκ)

/-- A cover by open balls reconstructs when the upper bound `R` on the radii
satisfies `R ≤ ρ(M)` and `√κ * R ≤ π / 3`. -/
theorem karcherHomotopyEquiv_riemannian_ballCover_of_le_convexityRadius
    {ι : Type*} (c : ι → M) (rad : ι → ℝ) {κ R : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal R ≤ convexityRadius M)
    (hRκ : √κ * R ≤ π / 3) (hrad : ∀ i, rad i ≤ R)
    (hcover : ∀ x, ∃ i, x ∈ ball (c i) (rad i)) :
    ∃ e : ComplexThickening (ballCoverComplex c rad) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, (e.invFun x : FiniteProbability M) = FiniteProbability.dirac x :=
  karcherHomotopyEquiv_riemannian_ballCover_of_smallerLocalizedMinimizers c rad hκ hK hρ
    hRκ hrad (localizeStrictlySmallerBall hκ hK hρ hRκ) hcover

/-- A finite law supported in a closed ball admits a unique Karcher mean under
the bounds `5 * r / 4 ≤ ρ(M)` and `√κ * r ≤ π / 3`. -/
theorem existsUnique_karcherMean_riemannian_closedBall_of_five_quarters_le_convexityRadius
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (5 * r / 4) ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 3)
    {μ : FiniteProbability M} {c : M} (hs : ∀ x ∈ μ.weights.support, x ∈ closedBall c r) :
    ∃! y, IsFrechetBarycenter 2 μ.toMeasure y :=
  existsUnique_karcherMean_riemannian_closedBall_of_localizedMinimizers hκ hr hK
    (convexityRadius_lt_of_five_quarters hr hρ) hrκ
    (mem_closedBall_of_karcherMinimizer_of_five_quarters_le_convexityRadius hκ hK hρ hrκ) hs

/-- Closed Čech metric thickenings reconstruct when `5 * r / 4 ≤ ρ(M)` and
`√κ * r ≤ π / 3`. -/
theorem karcherHomotopyEquiv_riemannian_cechLe_of_five_quarters_le_convexityRadius
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (5 * r / 4) ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 3) :
    ∃ e : ComplexThickening (cechLe M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLe hr) x :=
  karcherHomotopyEquiv_riemannian_cechLe_of_localizedMinimizers hκ hr hK
    (convexityRadius_lt_of_five_quarters hr hρ) hrκ
    (mem_closedBall_of_karcherMinimizer_of_five_quarters_le_convexityRadius hκ hK hρ hrκ)

/-- Open Čech metric thickenings reconstruct when `5 * r / 4 ≤ ρ(M)` and
`√κ * r ≤ π / 3`. -/
theorem karcherHomotopyEquiv_riemannian_cechLt_of_five_quarters_le_convexityRadius
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (5 * r / 4) ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 3) :
    ∃ e : ComplexThickening (cechLt M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLt hr) x :=
  karcherHomotopyEquiv_riemannian_cechLt_of_localizedMinimizers hκ hr hK
    (convexityRadius_of_five_quarters hρ) hrκ (fun _ hsr => localizeSmallerBall hκ hK hρ hrκ hsr)

/-- A cover by open balls gives Karcher mean reconstruction when the upper bound
`R` on the radii satisfies `5 * R / 4 ≤ ρ(M)` and `√κ * R ≤ π / 3`. -/
theorem karcherHomotopyEquiv_riemannian_ballCover_of_five_quarters_le_convexityRadius
    {ι : Type*} (c : ι → M) (rad : ι → ℝ) {κ R : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal (5 * R / 4) ≤ convexityRadius M)
    (hRκ : √κ * R ≤ π / 3) (hrad : ∀ i, rad i ≤ R)
    (hcover : ∀ x, ∃ i, x ∈ ball (c i) (rad i)) :
    ∃ e : ComplexThickening (ballCoverComplex c rad) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, (e.invFun x : FiniteProbability M) = FiniteProbability.dirac x :=
  karcherHomotopyEquiv_riemannian_ballCover_of_localizedMinimizers c rad hκ hK
    (convexityRadius_of_five_quarters hρ) hRκ hrad
    (fun _ hsr => localizeSmallerBall hκ hK hρ hRκ hsr) hcover

end MetricReconstruction
