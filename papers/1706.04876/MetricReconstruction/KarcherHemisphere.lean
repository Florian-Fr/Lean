module

public import MetricReconstruction.KarcherRadialProjection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

/-!
# Karcher means below the spherical hemisphere radius

First variation cancels the weighted tangent term in a spherical hinge based at a
minimizer. The hinge to the support-ball center gives a positive lower bound for
the weighted radial coefficient. The hinge to another candidate then bounds its
energy above the minimum by a positive multiple of one minus the cosine of
the distance.
-/

noncomputable section

open Bundle Filter Metric Real Set TopComb TopComb.Jung TauCeti TauCeti.Manifold
open scoped ContDiff ContinuousMap ENNReal InnerProductSpace Manifold Topology

namespace MetricReconstruction

private theorem cos_sqrt_tangent_sinc {b d : ℝ} (hb : b ∈ Icc 0 π) (hd : d ∈ Icc 0 π) :
    cos b - sinc b / 2 * (d ^ 2 - b ^ 2) ≤ cos d := by
  by_cases h : b = 0
  · rw [h, cos_zero, sinc_zero, zero_pow two_ne_zero, sub_zero]
    have ht := one_sub_sq_div_two_le_cos (x := d)
    linarith only [ht]
  have hb' : 0 < b := lt_of_le_of_ne hb.1 (Ne.symm h)
  have h := cos_sqrt_tangent hb' hb.2
    (show d ^ 2 ∈ Icc 0 (π ^ 2) from ⟨sq_nonneg _, pow_le_pow_left₀ hd.1 hd.2 2⟩)
  rw [sqrt_sq hd.1] at h
  rw [sinc_of_ne_zero hb'.ne']
  convert h using 1
  ring

private theorem modelCos_eq_sinc {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {κ : ℝ} (hκ : 0 < κ) (w v : V) :
    modelCos κ w v =
      cos (√κ * ‖w‖) * cos (√κ * ‖v‖) +
        sinc (√κ * ‖v‖) * (κ * sinc (√κ * ‖w‖) * ⟪w, v⟫_ℝ) := by
  have hv (u : V) : modelVec κ u = sinc (√κ * ‖u‖) • u := by
    by_cases hu : u = 0
    · simp [hu, modelVec]
    have hn : ‖u‖ ≠ 0 := by simpa using hu
    have hs : √κ ≠ 0 := (sqrt_pos.mpr hκ).ne'
    rw [modelVec, curvatureSine_of_pos hκ, sinc_of_ne_zero (mul_ne_zero hs hn)]
    congr 1
    field_simp
  rw [modelCos, curvatureCosine_of_pos hκ, curvatureCosine_of_pos hκ, hv, hv,
    real_inner_smul_left, inner_smul_right]
  ring

private theorem scaled_sq_ge_of_hinge {a b d q : ℝ} (hb : 0 ≤ b) (hbπ : b < π)
    (hd : d ∈ Icc 0 π) (h : cos d ≤ cos a * cos b + sinc b * q) :
    b ^ 2 + 2 * (1 - cos a) * (cos b / sinc b) - 2 * q ≤ d ^ 2 := by
  have hs := sinc_pos (by rwa [abs_of_nonneg hb])
  have ht := (cos_sqrt_tangent_sinc ⟨hb, hbπ.le⟩ hd).trans h
  apply (mul_le_mul_iff_of_pos_left hs).mp
  have hcancel : sinc b * (cos b / sinc b) = cos b := by field_simp
  nlinarith only [ht, hcancel,
    congrArg (fun z : ℝ => 2 * (1 - cos a) * z) hcancel]

private theorem hasDerivAt_mul_sinc_zero (a : ℝ) :
    HasDerivAt (fun t : ℝ => t * sinc (t * a)) 1 0 := by
  by_cases ha : a = 0
  · simpa [ha] using (hasDerivAt_id' (x := (0 : ℝ)))
  have heq (t : ℝ) : t * sinc (t * a) = sin (t * a) / a := by
    by_cases ht : t = 0
    · simp [ht]
    rw [sinc_of_ne_zero (mul_ne_zero ht ha)]
    field_simp
  simp_rw [heq]
  have h := ((hasDerivAt_sin (0 * a)).comp 0 ((hasDerivAt_id (0 : ℝ)).mul_const a)).div_const a
  simpa [ha] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- In a support ball below the convexity and spherical hemisphere radii, the squared-distance
energy increases away from a global minimizer by at least the spherical cosine gap. -/
theorem karcherFun_cos_gap_of_lt_convexityRadius {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal r < convexityRadius M)
    (hrκ : √κ * r < π / 2) {μ : FiniteProbability M} {c y z : M}
    (hs : ∀ x ∈ μ.weights.support, x ∈ closedBall c r)
    (hy : ∀ p, karcherFun μ y ≤ karcherFun μ p) (hz : z ∈ closedBall c r) :
    2 * (1 - cos (√κ * dist y z)) * cos (√κ * r) ≤
      κ * karcherFun μ z - κ * karcherFun μ y := by
  have hk := sqrt_pos.mpr hκ
  have hbound : r < π / (2 * √κ) :=
    (lt_div_iff₀ (show 0 < 2 * √κ by positivity)).mpr (by linarith)
  obtain ⟨s', -, hrs', hs'ρ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hρ
  let s := min s' ((r + π / (2 * √κ)) / 2)
  have hrs : r < s := lt_min (ENNReal.ofReal_lt_ofReal_iff'.mp hrs').1 (by linarith)
  have hsρ : ENNReal.ofReal s < convexityRadius M :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt hs'ρ
  have hsκ : √κ * (2 * s) < π := by
    have hs' : s < π / (2 * √κ) := (min_le_right _ _).trans_lt (by linarith)
    have h := (lt_div_iff₀ (show 0 < 2 * √κ by positivity)).mp hs'
    linarith only [h]
  let D := ball c s
  have hD : GeodesicallyConvex D := geodesicallyConvex_ball_of_lt_convexityRadius
    (hr.trans hrs) hsρ c
  have hsub : closedBall c r ⊆ D := closedBall_subset_ball hrs
  have hyC := mem_closedBall_of_karcherMinimizer_of_lt_convexityRadius hκ hK hρ hrκ hs hy
  have hyD := hsub hyC
  have hcD := mem_ball_self (hr.trans hrs) (x := c)
  have hdist {x x' : M} (hx : x ∈ D) (hx' : x' ∈ D) : dist x x' < 2 * s := by
    linarith [dist_triangle x c x', mem_ball.mp hx, mem_ball.mp hx', dist_comm c x']
  have hangle {x x' : M} (hx : x ∈ D) (hx' : x' ∈ D) : √κ * dist x x' < π :=
    (mul_lt_mul_of_pos_left (hdist hx hx') hk).trans hsκ
  have hU (p : M) := isNormalDomain_ball_of_half_le_convexityRadius hκ hK
    (show 0 < 2 * s by linarith) (show ENNReal.ofReal (2 * s / 2) ≤ convexityRadius M by
      convert hsρ.le using 2
      ring) hsκ.le p
  let expy := riemannianExp I M y
  let v := riemannianLog I M y (ball (0 : TangentSpace I y) (2 * s))
  have himage {x : M} (hx : x ∈ D) : x ∈ expy '' ball 0 (2 * s) := by
    rw [(hU y).image_riemannianExp_ball_eq_ball subset_rfl]
    exact mem_ball.mpr (hdist hx hyD)
  have hve {x : M} (hx : x ∈ D) : expy (v x) = x := riemannianExp_riemannianLog (himage hx)
  have hvn {x : M} (hx : x ∈ D) : ‖v x‖ = dist y x :=
    ((hU y).dist_eq_norm_riemannianLog_of_mem_ball subset_rfl
      (mem_ball.mpr (hdist hx hyD))).symm
  let angle (w : TangentSpace I y) := √κ * ‖w‖
  let coeff (x : M) := cos (angle (v x)) / sinc (angle (v x))
  let L := μ.linearExt coeff
  let B (w : TangentSpace I y) := μ.linearExt (fun x => ⟪w, v x⟫_ℝ)
  have hcomp {w : TangentSpace I y} (hw : w ∈ ball 0 (2 * s)) (hwD : expy w ∈ D)
      {x : M} (hx : x ∈ D) :
      cos (√κ * dist (expy w) x) ≤
        cos (angle w) * cos (angle (v x)) +
          sinc (angle (v x)) * (κ * sinc (angle w) * ⟪w, v x⟫_ℝ) := by
    have hstay {γ : unitInterval → M} (hγ : IsMetricSegment γ (expy w) (expy (v x)))
        (t : unitInterval) : γ t ∈ ball y (2 * s) := by
      rw [hve hx] at hγ
      exact mem_ball.mpr (hdist (hD.mem hwD hx hγ t) hyD)
    have hπ : √κ * dist (expy w) (expy (v x)) ≤ π := by
      rw [hve hx]
      exact (hangle hwD hx).le
    have h : cos (√κ * dist (expy w) (expy (v x))) ≤ modelCos κ w (v x) :=
      cos_dist_le_modelCos_of_normalBall_of_segment hκ hK
        ((le_div_iff₀ hk).mpr (by simpa [mul_comm] using hsκ.le))
        (hU y) hw (riemannianLog_mem (himage hx)) (fun hγ => hstay hγ) hπ
    rw [hve hx, modelCos_eq_sinc hκ] at h
    exact h
  have henergy {w : TangentSpace I y} (hw : w ∈ ball 0 (2 * s)) (hwD : expy w ∈ D) :
      κ * karcherFun μ y + 2 * (1 - cos (angle w)) * L -
        2 * κ * sinc (angle w) * B w ≤ κ * karcherFun μ (expy w) := by
    have hp (x : M) (hx : x ∈ μ.weights.support) :
        κ * dist y x ^ 2 + (2 * (1 - cos (angle w))) * coeff x -
          (2 * κ * sinc (angle w)) * ⟪w, v x⟫_ℝ ≤ κ * dist (expy w) x ^ 2 := by
      have hxD := hsub (hs x hx)
      have ht := scaled_sq_ge_of_hinge (show 0 ≤ angle (v x) by dsimp [angle]; positivity)
        (show angle (v x) < π by dsimp [angle]; rw [hvn hxD]; exact hangle hyD hxD)
        ⟨by positivity, (hangle hwD hxD).le⟩ (hcomp hw hwD hxD)
      dsimp only [angle, coeff] at ht ⊢
      rw [mul_pow, mul_pow, sq_sqrt hκ.le, hvn hxD] at ht
      rw [hvn hxD]
      linarith only [ht]
    have ht := μ.linearExt_mono hp
    simp only [FiniteProbability.linearExt_add, FiniteProbability.linearExt_sub,
      linearExt_const_mul] at ht
    exact ht
  -- The comparison is an equality at `t = 0`, so its lower bound has the energy derivative.
  have hB (w : TangentSpace I y) : B w = 0 := by
    let γ (t : ℝ) := expy (t • w)
    have hγ0 : γ 0 = y := by simp [γ, expy, riemannianExp_zero]
    have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
      have he := contMDiffOn_riemannianExp (I := I) y
      rw [expDomain_eq_univ_of_completeSpace, contMDiffOn_univ] at he
      exact he.comp (contMDiff_iff_contDiff.2 (contDiff_id.smul contDiff_const))
    have hγD : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ D :=
      (hγ.continuous.continuousAt : ContinuousAt γ 0).eventually
        (isOpen_ball.mem_nhds (hγ0.symm ▸ hyD))
    have hγB : ∀ᶠ t in 𝓝 (0 : ℝ), t • w ∈ ball (0 : TangentSpace I y) (2 * s) :=
      ((continuous_id.smul continuous_const).continuousAt :
        ContinuousAt (fun t : ℝ => t • w) 0).eventually
          (isOpen_ball.mem_nhds (by simpa using (show 0 < 2 * s by linarith)))
    have hFdiff : DifferentiableAt ℝ (fun t => κ * karcherFun μ (γ t)) 0 := by
      apply DifferentiableAt.const_mul _ κ
      unfold karcherFun FiniteProbability.linearExt Finsupp.sum
      apply DifferentiableAt.fun_sum
      intro x hx
      apply DifferentiableAt.const_mul _ (μ.weights x)
      have hx' : γ 0 ∈ ball x (2 * s) := mem_ball.mpr (hγ0.symm ▸ hdist hyD (hsub (hs x hx)))
      have hd := ((hU x).contMDiffOn_dist_sq subset_rfl).contMDiffAt (isOpen_ball.mem_nhds hx')
      have h := (hd.comp 0 (hγ 0)).mdifferentiableAt (by simp) |>.differentiableAt
      convert h using 1
      ext t
      exact congrArg (fun d : ℝ => d ^ 2) (dist_comm (γ t) x)
    have hFmin : IsLocalMin (fun t => κ * karcherFun μ (γ t)) 0 :=
      Filter.Eventually.of_forall (fun t => mul_le_mul_of_nonneg_left
        (hγ0.symm ▸ hy (γ t)) hκ.le)
    have hFderiv : HasDerivAt (fun t => κ * karcherFun μ (γ t)) 0 0 :=
      by simpa only [hFmin.deriv_eq_zero] using hFdiff.hasDerivAt
    let a := angle w
    let G (t : ℝ) := κ * karcherFun μ y + (2 * (1 - cos (t * a))) * L -
      (2 * κ * B w) * (t * sinc (t * a))
    have hGderiv : HasDerivAt G (-(2 * κ * B w)) 0 := by
      have hcos := (hasDerivAt_cos (0 * a)).comp 0 ((hasDerivAt_id (0 : ℝ)).mul_const a)
      have hterm := (((hcos.const_sub 1).const_mul 2).mul_const L).const_add (κ * karcherFun μ y)
      have h := hterm.sub ((hasDerivAt_mul_sinc_zero a).const_mul (2 * κ * B w))
      change HasDerivAt
        ((fun t : ℝ => κ * karcherFun μ y + (2 * (1 - cos (t * a))) * L) -
          fun t : ℝ => (2 * κ * B w) * (t * sinc (t * a))) (-(2 * κ * B w)) 0
      exact h.congr_deriv (by simp)
    have hGle : ∀ᶠ t in 𝓝 (0 : ℝ), G t ≤ κ * karcherFun μ (γ t) := by
      filter_upwards [hγB, hγD] with t htB htD
      have ht := henergy htB htD
      have ha : angle (t • w) = |t * a| := by
        change √κ * ‖t • w‖ = |t * a|
        rw [norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (show 0 ≤ a by dsimp [a, angle]; positivity)]
        dsimp [a, angle]
        ring
      have hB : B (t • w) = t * B w := by
        simp only [B, real_inner_smul_left, linearExt_const_mul]
      rw [ha, cos_abs, show sinc |t * a| = sinc (t * a) by
        rcases le_or_gt 0 (t * a) with hn | hn
        · rw [abs_of_nonneg hn]
        · rw [abs_of_neg hn, sinc_neg], hB] at ht
      dsimp [G]
      convert ht using 1
      ring
    have hmin : IsLocalMin (fun t => κ * karcherFun μ (γ t) - G t) 0 := by
      change ∀ᶠ t in 𝓝 (0 : ℝ),
        κ * karcherFun μ (γ 0) - G 0 ≤ κ * karcherFun μ (γ t) - G t
      simpa [G, hγ0, sub_nonneg] using hGle
    have h := hFderiv.sub hGderiv
    have hzero : 0 - -(2 * κ * B w) = 0 := h.deriv.symm.trans hmin.deriv_eq_zero
    have heq : (2 * κ) * B w = 0 := by linarith only [hzero]
    exact (mul_eq_zero.mp heq).resolve_left (by positivity)
  have hcosr : 0 < cos (√κ * r) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, show 0 ≤ √κ * r by positivity], hrκ⟩
  have hL : cos (√κ * r) ≤ L := by
    let w := v c
    have hwD : expy w ∈ D := by
      change expy (v c) ∈ D
      rw [hve hcD]
      exact hcD
    have hp (x : M) (hx : x ∈ μ.weights.support) :
        cos (√κ * r) ≤ cos (angle w) * coeff x +
          (κ * sinc (angle w)) * ⟪w, v x⟫_ℝ := by
      have hxD := hsub (hs x hx)
      have hb := hangle hyD hxD
      have hpos : 0 < sinc (angle (v x)) := by
        apply sinc_pos
        dsimp [angle]
        rw [abs_of_nonneg (by positivity), hvn hxD]
        exact hb
      have hcmp := hcomp (riemannianLog_mem (himage hcD)) hwD hxD
      rw [hve hcD] at hcmp
      have hc' : cos (√κ * r) ≤ cos (√κ * dist c x) := by
        apply cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
        exact mul_le_mul_of_nonneg_left (by simpa only [dist_comm c x] using
          (mem_closedBall.mp (hs x hx))) hk.le
      have hdiv : cos (√κ * r) * sinc (angle (v x)) ≤ cos (√κ * r) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (sinc_le_one _) hcosr.le
      have hd := (hdiv.trans hc').trans hcmp
      apply (mul_le_mul_iff_of_pos_right hpos).mp
      dsimp only [coeff]
      have hcancel := div_mul_cancel₀ (cos (angle (v x))) hpos.ne'
      nlinarith only [hd, congrArg (fun u : ℝ => cos (angle w) * u) hcancel]
    have ht := μ.linearExt_mono hp
    simp only [FiniteProbability.linearExt_add, FiniteProbability.linearExt_const,
      linearExt_const_mul] at ht
    change cos (√κ * r) ≤ cos (angle w) * L + (κ * sinc (angle w)) * B w at ht
    rw [hB, mul_zero, add_zero] at ht
    have ha : angle w ≤ √κ * r := by
      dsimp [w, angle]
      rw [hvn hcD]
      exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hyC) hk.le
    have ha0 : 0 ≤ angle w := by dsimp [angle]; positivity
    have hcosw : 0 < cos (angle w) :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ha.trans_lt hrκ⟩
    have hLpos := (mul_pos_iff_of_pos_left hcosw).mp (hcosr.trans_le ht)
    exact ht.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (cos_le_one (angle w)) hLpos.le)
  have hfinal := henergy (w := v z) (riemannianLog_mem (himage (hsub hz)))
    (show expy (v z) ∈ D by rw [hve (hsub hz)]; exact hsub hz)
  rw [hB, mul_zero, sub_zero, hve (hsub hz)] at hfinal
  dsimp only [angle] at hfinal
  rw [hvn (hsub hz)] at hfinal
  have hmul := mul_le_mul_of_nonneg_left hL
    (show 0 ≤ 2 * (1 - cos (√κ * dist y z)) by linarith [cos_le_one (√κ * dist y z)])
  linarith only [hmul, hfinal]

/-- A quadratic energy gap in a support ball below the convexity and hemisphere radii. -/
theorem karcherFun_sq_gap_of_lt_convexityRadius {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal r < convexityRadius M)
    (hrκ : √κ * r < π / 2) {μ : FiniteProbability M} {c y z : M}
    (hs : ∀ x ∈ μ.weights.support, x ∈ closedBall c r)
    (hy : ∀ p, karcherFun μ y ≤ karcherFun μ p) (hz : z ∈ closedBall c r) :
    4 / π ^ 2 * cos (√κ * r) * dist y z ^ 2 ≤ karcherFun μ z - karcherFun μ y := by
  have hyC := mem_closedBall_of_karcherMinimizer_of_lt_convexityRadius hκ hK hρ hrκ hs hy
  have hyz : dist y z ≤ 2 * r := by
    linarith [dist_triangle y c z, mem_closedBall.mp hyC, mem_closedBall.mp hz, dist_comm c z]
  have hangπ : |√κ * dist y z| ≤ π := by
    rw [abs_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hyz (sqrt_nonneg κ)]
  have hc : 0 < cos (√κ * r) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, show 0 ≤ √κ * r by positivity], hrκ⟩
  have hcos := cos_le_one_sub_mul_cos_sq hangπ
  have hcos' : 2 / π ^ 2 * (√κ * dist y z) ^ 2 ≤ 1 - cos (√κ * dist y z) :=
    by linarith only [hcos]
  have hpow := mul_le_mul_of_nonneg_right hcos'
    (show 0 ≤ 2 * cos (√κ * r) by positivity)
  simp only [mul_pow, sq_sqrt hκ.le] at hpow
  have hgap := karcherFun_cos_gap_of_lt_convexityRadius hκ hr hK hρ hrκ hs hy hz
  apply (mul_le_mul_iff_of_pos_left hκ).mp
  calc
    κ * (4 / π ^ 2 * cos (√κ * r) * dist y z ^ 2) ≤
        (1 - cos (√κ * dist y z)) * (2 * cos (√κ * r)) := by
      convert hpow using 1
      ring
    _ ≤ κ * (karcherFun μ z - karcherFun μ y) := by linarith only [hgap]

variable [MeasurableSpace M] [BorelSpace M]

/-- A finite law supported in a closed ball below the convexity and spherical hemisphere radii
has a unique Karcher mean. -/
theorem existsUnique_karcherMean_riemannian_closedBall_of_lt_hemisphereRadius
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r < convexityRadius M) (hrκ : √κ * r < π / 2)
    {μ : FiniteProbability M} {c : M} (hs : ∀ x ∈ μ.weights.support, x ∈ closedBall c r) :
    ∃! y, IsFrechetBarycenter 2 μ.toMeasure y := by
  have : ProperSpace M := properSpace_of_completeSpace I
  obtain ⟨y, hy⟩ := exists_isFrechetBarycenter_two μ
  refine ⟨y, hy, fun z hz => ?_⟩
  have hymin := (isFrechetBarycenter_two_iff μ y).mp hy
  have hzmin := (isFrechetBarycenter_two_iff μ z).mp hz
  have hzC := mem_closedBall_of_karcherMinimizer_of_lt_convexityRadius hκ hK hρ hrκ hs hzmin
  by_contra hzy
  have hcos : 0 < cos (√κ * r) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, show 0 ≤ √κ * r by positivity], hrκ⟩
  have hpos : 0 < 4 / π ^ 2 * cos (√κ * r) * dist y z ^ 2 := by
    positivity [dist_pos.mpr (Ne.symm hzy)]
  have hgap := karcherFun_sq_gap_of_lt_convexityRadius hκ hr hK hρ hrκ hs hymin hzC
  linarith only [hgap, hpos, hzmin y]

/-- A finite law in an open ball has a unique Karcher mean in that ball when the radius is at
most the convexity and spherical hemisphere radii. -/
theorem unique_karcherMean_mem_openBall_of_le_hemisphereRadius
    {κ r : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 2)
    {μ : FiniteProbability M} {c : M} (hs : ∀ x ∈ μ.weights.support, x ∈ ball c r) :
    (∃! y, IsFrechetBarycenter 2 μ.toMeasure y) ∧
      ∀ y, IsFrechetBarycenter 2 μ.toMeasure y → y ∈ ball c r := by
  obtain ⟨p, hp, hmax⟩ :=
    μ.weights.support.exists_max_image (fun x => dist x c) μ.support_nonempty
  obtain ⟨s, hps, hsr⟩ := exists_between (mem_ball.mp (hs p hp))
  have hs0 := dist_nonneg.trans_lt hps
  have hρs : ENNReal.ofReal s < convexityRadius M :=
    ((ENNReal.ofReal_lt_ofReal_iff (hs0.trans hsr)).mpr hsr).trans_le hρ
  have hsκ : √κ * s < π / 2 :=
    (mul_lt_mul_of_pos_left hsr (sqrt_pos.mpr hκ)).trans_le hrκ
  have hcl (x : M) (hx : x ∈ μ.weights.support) : x ∈ closedBall c s :=
    mem_closedBall.mpr ((hmax x hx).trans hps.le)
  refine ⟨existsUnique_karcherMean_riemannian_closedBall_of_lt_hemisphereRadius hκ hs0 hK hρs
    hsκ hcl, fun y hy => ?_⟩
  have hyC := mem_closedBall_of_karcherMinimizer_of_lt_convexityRadius hκ hK hρs hsκ hcl
    ((isFrechetBarycenter_two_iff μ y).mp hy)
  exact mem_ball.mpr ((mem_closedBall.mp hyC).trans_lt hsr)

/-- Closed Čech reconstruction below the convexity and spherical hemisphere radii. -/
theorem karcherHomotopyEquiv_riemannian_cechLe_of_lt_hemisphereRadius
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r < convexityRadius M) (hrκ : √κ * r < π / 2) :
    ∃ e : ComplexThickening (cechLe M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLe hr) x := by
  have : ProperSpace M := properSpace_of_completeSpace I
  have : IsGeodesicSpace M := isGeodesicSpace_of_completeSpace I
  have hs (μ : ComplexThickening (cechLe M r)) (c : M)
      (hc : ∀ x ∈ μ.1.weights.support, c ∈ closure (ball x r)) :
      ∀ x ∈ μ.1.weights.support, x ∈ closedBall c r := by
    intro x hx
    simpa only [mem_closedBall, dist_comm c x] using
      mem_closedBall.mp (closure_ball_subset_closedBall (hc x hx))
  refine karcherHomotopyEquiv_cechLe hr (fun μ => ?_) (fun μ y hy c hc => ?_)
  · obtain ⟨c, hc⟩ := (mem_cechLe.mp μ.2).2
    exact existsUnique_karcherMean_riemannian_closedBall_of_lt_hemisphereRadius hκ hr hK hρ
      hrκ (hs μ c hc)
  · rw [closure_ball_eq_closedBall_of_isGeodesicSpace y hr, mem_closedBall, dist_comm]
    exact mem_closedBall_of_karcherMinimizer_of_lt_convexityRadius hκ hK hρ hrκ
      (hs μ c hc) ((isFrechetBarycenter_two_iff μ.1 y).mp hy)

/-- Open Čech reconstruction at radii at most the convexity and spherical hemisphere radii. -/
theorem karcherHomotopyEquiv_riemannian_cechLt_of_le_hemisphereRadius
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 2) :
    ∃ e : ComplexThickening (cechLt M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLt hr) x := by
  have : ProperSpace M := properSpace_of_completeSpace I
  have hs (μ : ComplexThickening (cechLt M r)) (c : M)
      (hc : ∀ x ∈ μ.1.weights.support, c ∈ ball x r) :
      ∀ x ∈ μ.1.weights.support, x ∈ ball c r := by
    intro x hx
    simpa only [mem_ball, dist_comm] using hc x hx
  refine karcherHomotopyEquiv_cechLt hr (fun μ => ?_) (fun μ y hy c hc => ?_)
  · obtain ⟨c, hc⟩ := (mem_cechLt.mp μ.2).2
    exact (unique_karcherMean_mem_openBall_of_le_hemisphereRadius hκ hK hρ hrκ (hs μ c hc)).1
  · simpa only [mem_ball, dist_comm c y] using
      (unique_karcherMean_mem_openBall_of_le_hemisphereRadius hκ hK hρ hrκ (hs μ c hc)).2 y hy

/-- A cover by open balls with radii at most the convexity and spherical hemisphere radii
gives a Karcher mean reconstruction. -/
theorem karcherHomotopyEquiv_riemannian_ballCover_of_le_hemisphereRadius
    {ι : Type*} (c : ι → M) (rad : ι → ℝ) {κ R : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal R ≤ convexityRadius M)
    (hRκ : √κ * R ≤ π / 2) (hrad : ∀ i, rad i ≤ R)
    (hcover : ∀ x, ∃ i, x ∈ ball (c i) (rad i)) :
    ∃ e : ComplexThickening (ballCoverComplex c rad) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, (e.invFun x : FiniteProbability M) = FiniteProbability.dirac x := by
  have : ProperSpace M := properSpace_of_completeSpace I
  refine karcherHomotopyEquiv_ballCover_of_uniqueMeans c rad hrad hcover ?_
  intro μ i hi
  exact unique_karcherMean_mem_openBall_of_le_hemisphereRadius hκ hK
    ((ENNReal.ofReal_le_ofReal (hrad i)).trans hρ)
    ((mul_le_mul_of_nonneg_left (hrad i) (sqrt_nonneg _)).trans hRκ) hi

end MetricReconstruction
