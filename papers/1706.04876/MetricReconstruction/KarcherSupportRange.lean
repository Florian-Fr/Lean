module

public import MetricReconstruction.KarcherPrintedRanges
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TopComb.Riemannian.KarcherMidpoint

@[expose] public section

/-!
# Karcher reconstruction when the support radius is at most `π / (3 * √κ)`

A spherical hinge with source distances `d(y,c) ≤ 2r` and `d(y,x) < 3r` has a strict
acute-angle estimate when the opposite side lies in the support ball and
`√κ * r ≤ π / 3`. For uniqueness, the squared-distance midpoint estimate is summed with
the law's weights. The possible negative contributions of distant atoms are controlled
by the total squared-distance energy.
-/

noncomputable section

open Bundle Filter Metric Real Set TopComb TopComb.Jung TauCeti TauCeti.Manifold
open scoped ContDiff ContinuousMap ENNReal InnerProductSpace Manifold Topology

namespace MetricReconstruction

private theorem sin_mul_sub_sq_le_mul_cos {x : ℝ} (hx : 0 ≤ x) (hxπ : x ≤ 2 * π / 3) :
    (1 - (8 / 9 : ℝ) * x ^ 2) * sin x ≤ x * cos x := by
  by_cases h : x ≤ π / 2
  · let F (t : ℝ) := t * cos t - (1 - (8 / 9 : ℝ) * t ^ 2) * sin t
    have hd (t : ℝ) : HasDerivAt F
        ((7 / 9 : ℝ) * t * sin t + (8 / 9 : ℝ) * t ^ 2 * cos t) t := by
      dsimp only [F]
      apply (((hasDerivAt_id' t).fun_mul (hasDerivAt_cos t)).fun_sub
        (((((hasDerivAt_id' t).pow 2).const_mul (8 / 9 : ℝ)).const_sub 1).fun_mul
          (hasDerivAt_sin t))).congr_deriv
      simp only [Nat.cast_ofNat, mul_one, Pi.pow_apply]
      ring
    have hmono : MonotoneOn F (Icc (0 : ℝ) (π / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => by
          have hi : t ∈ Icc (0 : ℝ) (π / 2) := interior_subset ht
          have hsin := sin_nonneg_of_nonneg_of_le_pi hi.1 (by linarith [hi.2, pi_pos])
          have hcos := cos_nonneg_of_mem_Icc
            (show t ∈ Icc (-(π / 2)) (π / 2) from ⟨by linarith [hi.1, pi_pos], hi.2⟩)
          rw [(hd t).deriv]
          exact add_nonneg (by positivity [hi.1, hsin]) (by positivity [hcos])
    have hF := hmono (show (0 : ℝ) ∈ Icc 0 (π / 2) from ⟨le_rfl, by positivity⟩)
      ⟨hx, h⟩ hx
    simpa [F, sub_nonneg] using hF
  · have hcos : -(1 / 2 : ℝ) ≤ cos x := by
      have h' := cos_le_cos_of_nonneg_of_le_pi hx (show 2 * π / 3 ≤ π by linarith [pi_pos]) hxπ
      rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at h'
      exact h'
    have hsqrt : 8 / 5 ≤ √(3 : ℝ) := by
      nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sqrt_nonneg (3 : ℝ)]
    have hsin : 4 / 5 ≤ sin x := by
      have h' := sin_le_sin_of_le_of_le_pi_div_two (x := π / 3) (y := π - x)
        (by linarith [pi_pos]) (by linarith) (by linarith)
      rw [sin_pi_sub, sin_pi_div_three] at h'
      linarith
    have hx' : 3 / 2 ≤ x := by linarith [pi_gt_three]
    have hb : 1 - (8 / 9 : ℝ) * x ^ 2 ≤ -(5 / 8 : ℝ) * x := by
      nlinarith [mul_nonneg hx (sub_nonneg.mpr hx')]
    calc
      (1 - (8 / 9 : ℝ) * x ^ 2) * sin x ≤ (-(5 / 8 : ℝ) * x) * sin x :=
        mul_le_mul_of_nonneg_right hb (by linarith)
      _ ≤ (-(5 / 8 : ℝ) * x) * (4 / 5 : ℝ) :=
        mul_le_mul_of_nonpos_left hsin (by linarith)
      _ = x * (-(1 / 2 : ℝ)) := by ring
      _ ≤ x * cos x := mul_le_mul_of_nonneg_left hcos hx

/-- The tangent bound for the convex cosine of the square root on the angular interval. -/
theorem cos_sqrt_tangent {c u : ℝ} (hc : 0 < c) (hcπ : c ≤ π)
    (hu : u ∈ Icc (0 : ℝ) (π ^ 2)) :
    cos c - sin c / (2 * c) * (u - c ^ 2) ≤ cos (sqrt u) := by
  have hc2 : c ^ 2 ∈ Icc (0 : ℝ) (π ^ 2) := ⟨sq_nonneg _, pow_le_pow_left₀ hc.le hcπ _⟩
  have hd : HasDerivAt (fun t : ℝ => cos (√t)) (-(sin c / (2*c))) (c ^ 2) := by
    apply ((hasDerivAt_cos (√(c ^ 2))).comp _ (hasDerivAt_sqrt (by positivity :
      (c ^ 2) ≠ 0))).congr_deriv
    rw [sqrt_sq hc.le]
    ring
  rcases lt_trichotomy (c ^ 2) u with h | h | h
  · have hs := convexOn_cos_sqrt.le_slope_of_hasDerivAt hc2 hu h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h), sqrt_sq hc.le] at hs
    linarith
  · simp [← h, sqrt_sq hc.le]
  · have hs := convexOn_cos_sqrt.slope_le_of_hasDerivAt hu hc2 h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h), sqrt_sq hc.le] at hs
    linarith

/-- A lower bound on the average squared endpoint angle from the midpoint cosine inequality.
Its coefficient depends on the squared midpoint angle, which can be averaged over a law. -/
theorem sq_midpoint_bound_of_cos_add_le {a b c h : ℝ}
    (ha : a ∈ Icc (0 : ℝ) π) (hb : b ∈ Icc (0 : ℝ) π)
    (hc : c ∈ Icc (0 : ℝ) (2 * π / 3))
    (hcos : cos a + cos b ≤ 2 * cos c * cos h) :
    c ^ 2 + 2 * (1 - cos h) * (1 - (8 / 9 : ℝ) * c ^ 2) ≤ (a ^ 2 + b ^ 2) / 2 := by
  let u := (a ^ 2 + b ^ 2) / 2
  have ha2 : a ^ 2 ∈ Icc (0 : ℝ) (π ^ 2) := ⟨sq_nonneg _, pow_le_pow_left₀ ha.1 ha.2 _⟩
  have hb2 : b ^ 2 ∈ Icc (0 : ℝ) (π ^ 2) := ⟨sq_nonneg _, pow_le_pow_left₀ hb.1 hb.2 _⟩
  have hu : u ∈ Icc (0 : ℝ) (π ^ 2) := ⟨by positivity, by
    dsimp [u]
    linarith [show a ^ 2 ≤ π ^ 2 from ha2.2, show b ^ 2 ≤ π ^ 2 from hb2.2]⟩
  have hJ := convexOn_cos_sqrt.2 ha2 hb2
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul, sqrt_sq ha.1, sqrt_sq hb.1] at hJ
  rw [show 1 / 2 * a ^ 2 + 1 / 2 * b ^ 2 = u by dsimp [u]; ring] at hJ
  have hle : cos (√u) ≤ cos c * cos h := by linarith
  by_cases h0 : c = 0
  · have ht := one_sub_sq_div_two_le_cos (x := √u)
    rw [sq_sqrt hu.1] at ht
    rw [h0, cos_zero, one_mul] at hle
    simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      zero_add, mul_one]
    change 2 * (1 - cos h) ≤ u
    linarith
  · have hc0 : 0 < c := lt_of_le_of_ne hc.1 (Ne.symm h0)
    have hcπ : c < π := (show c ≤ 2 * π / 3 from hc.2).trans_lt (by linarith [pi_pos])
    have hsin := sin_pos_of_pos_of_lt_pi hc0 hcπ
    have ht := (cos_sqrt_tangent hc0 hcπ.le hu).trans hle
    have hb := sin_mul_sub_sq_le_mul_cos hc.1 hc.2
    have hl : 0 ≤ 2 * (1 - cos h) := by linarith [cos_le_one h]
    have ht' : 2 * c * cos c * (1 - cos h) ≤ sin c * (u - c ^ 2) := by
      have hh : cos c * (1 - cos h) ≤ (sin c * (u - c ^ 2)) / (2 * c) := by
        rw [div_mul_eq_mul_div] at ht
        linarith only [ht]
      have hh' := (le_div_iff₀ (show 0 < 2 * c by positivity)).mp hh
      linarith only [hh']
    have hm := mul_le_mul_of_nonneg_left hb hl
    apply (mul_le_mul_iff_of_pos_left hsin).mp
    change sin c * (c ^ 2 + 2 * (1 - cos h) * (1 - 8 / 9 * c ^ 2)) ≤ sin c * u
    nlinarith only [ht', hm]

private theorem cos_mul_cos_lt_of_angle_sum_le_pi {a d v : ℝ}
    (ha : 0 ≤ a) (had : a < d) (hsum : d + a ≤ π) (hv : 0 ≤ v) (hvπ : v < π) :
    cos d * cos v < cos a := by
  by_cases hd : 0 ≤ cos d
  · have hw := mul_le_mul_of_nonneg_left (cos_le_one v) hd
    rw [mul_one] at hw
    exact hw.trans_lt (cos_lt_cos_of_nonneg_of_le_pi ha (by linarith) had)
  · have hcv : -(1 : ℝ) < cos v := by
      simpa only [cos_pi] using cos_lt_cos_of_nonneg_of_le_pi hv le_rfl hvπ
    have h' := mul_lt_mul_of_neg_left hcv (lt_of_not_ge hd)
    rw [mul_neg_one] at h'
    have hcos := cos_le_cos_of_nonneg_of_le_pi ha (by linarith) (by linarith : a ≤ π - d)
    rw [cos_pi_sub] at hcos
    exact h'.trans_le hcos

private theorem inner_pos_of_cos_mul_cos_lt_modelCos {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {κ : ℝ} (hκ : 0 < κ) {w v : V}
    (hw : √κ * ‖w‖ < π) (hv : √κ * ‖v‖ < π)
    (hcos : cos (√κ * ‖w‖) * cos (√κ * ‖v‖) < modelCos κ w v) : 0 < ⟪w, v⟫_ℝ := by
  have hsin (z : V) (hz : √κ * ‖z‖ < π) : 0 ≤ curvatureSine κ ‖z‖ / ‖z‖ := by
    rw [curvatureSine_of_pos hκ]
    exact div_nonneg (div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) hz.le)
      (sqrt_nonneg _)) (norm_nonneg _)
  by_contra! hn
  have hi : ⟪modelVec κ w, modelVec κ v⟫_ℝ ≤ 0 := by
    simp only [modelVec]
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos (hsin w hw)
      (mul_nonpos_of_nonneg_of_nonpos (hsin v hv) hn)
  rw [modelCos, curvatureCosine_of_pos hκ, curvatureCosine_of_pos hκ] at hcos
  linarith [mul_nonpos_of_nonneg_of_nonpos hκ.le hi]

section Energy

variable {X : Type*} [MetricSpace X]

private theorem radius_sq_lt_karcherFun_of_exists_dist_gt {μ : FiniteProbability X} {r : ℝ}
    (hr : 0 ≤ r) {y : X} (hd : ∀ x ∈ μ.weights.support, r ≤ dist y x)
    (hgt : ∃ x ∈ μ.weights.support, r < dist y x) : r ^ 2 < karcherFun μ y := by
  rw [← μ.linearExt_const (r ^ 2)]
  unfold karcherFun FiniteProbability.linearExt Finsupp.sum
  obtain ⟨x, hx, h⟩ := hgt
  refine Finset.sum_lt_sum (fun z hz => ?_) ⟨x, hx, ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr (hd z hz) 2) (μ.nonneg z)
  · have hpos := lt_of_le_of_ne (μ.nonneg x) (Finsupp.mem_support_iff.mp hx).symm
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hr (by decide)) hpos

private theorem karcherMinimizer_eq_atom_of_support_singleton {μ : FiniteProbability X}
    {a y : X} (ha : μ.weights.support = {a})
    (hy : ∀ z, karcherFun μ y ≤ karcherFun μ z) : y = a := by
  have hd : μ = FiniteProbability.dirac a := by
    have h := (Convexity.StdSimplex.support_weights_eq_singleton (w := μ.toStdSimplex)).mp ha
    change μ = ⟨Convexity.StdSimplex.single a⟩
    rw [← h]
  have h := hy a
  simp only [hd, karcherFun, FiniteProbability.linearExt_dirac, dist_self,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := y) (y := a)])

private theorem karcherFun_center_le_radius_sq {X : Type*} [MetricSpace X]
    {r : ℝ} {μ : FiniteProbability X} {c : X}
    (hs : ∀ x ∈ μ.weights.support, x ∈ closedBall c r) : karcherFun μ c ≤ r ^ 2 := by
  rw [karcherFun, ← μ.linearExt_const (r ^ 2)]
  refine μ.linearExt_mono fun x hx => pow_le_pow_left₀ dist_nonneg ?_ _
  rw [dist_comm]
  exact hs x hx

end Energy

private theorem segment_mem_ball_of_dist_add_le {X : Type*} [PseudoMetricSpace X]
    {y c x : X} {r R : ℝ} (hr : 0 < r) (hyc : dist y c + r ≤ R)
    (hcx : dist c x ≤ r) (hx : x ∈ ball y R)
    {δ : unitInterval → X} (hδ : IsMetricSegment δ c x) (t : unitInterval) :
    δ t ∈ ball y R := by
  by_cases ht : t = 1
  · rwa [ht, hδ.target]
  · have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))
    have hdist := hδ.dist_source t
    have hle := mul_le_mul_of_nonneg_left hcx t.2.1
    rw [mem_ball, dist_comm]
    linarith [dist_triangle y c (δ t), mul_lt_mul_of_pos_right ht' hr]

private theorem geodesicallyConvex_closedBall_of_lt_convexityRadius {X : Type*}
    [PseudoMetricSpace X] {r : ℝ} (hρ : ENNReal.ofReal r < convexityRadius X) (c : X) :
    GeodesicallyConvex (closedBall c r) := by
  intro a ha b hb
  obtain ⟨s, -, hrs, hsρ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hρ
  have hrs' := (ENNReal.ofReal_lt_ofReal_iff'.1 hrs).1
  have hs := dist_nonneg.trans_lt ((mem_closedBall.mp ha).trans_lt hrs')
  refine ⟨(geodesicallyConvex_ball_of_lt_convexityRadius hs hsρ c a
    (mem_ball.mpr ((mem_closedBall.mp ha).trans_lt hrs')) b
    (mem_ball.mpr ((mem_closedBall.mp hb).trans_lt hrs'))).1, ?_⟩
  intro γ hγ t
  rw [mem_closedBall]
  by_contra! h
  obtain ⟨u, hru, hu⟩ := exists_between (lt_min hrs' h)
  have huρ := (ENNReal.ofReal_le_ofReal (hu.trans_le (min_le_left _ _)).le).trans_lt hsρ
  have hu0 := dist_nonneg.trans_lt ((mem_closedBall.mp ha).trans_lt hru)
  have hm := (geodesicallyConvex_ball_of_lt_convexityRadius hu0 huρ c).mem
    (mem_ball.mpr ((mem_closedBall.mp ha).trans_lt hru))
    (mem_ball.mpr ((mem_closedBall.mp hb).trans_lt hru)) hγ t
  exact (mem_ball.mp hm).not_ge (hu.trans_le (min_le_right _ _)).le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- Under the bounds `3 * r / 2 ≤ ρ(M)` and `√κ * r ≤ π / 3`, every global
Karcher minimizer of a finite law in a closed ball of radius `r` belongs to that ball. -/
theorem mem_closedBall_of_karcherMinimizer_of_mul_le_pi_div_three {κ r : ℝ}
    (hκ : 0 < κ) (hr : 0 ≤ r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (3 * r / 2) ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 3)
    {μ : FiniteProbability M} {y c : M} (hs : ∀ x ∈ μ.weights.support, x ∈ closedBall c r)
    (hy : ∀ z, karcherFun μ y ≤ karcherFun μ z) :
    y ∈ closedBall c r := by
  obtain ⟨p, hp⟩ := μ.support_nonempty
  by_cases hrz : r = 0
  · have hc : ∀ x ∈ μ.weights.support, x = c :=
      fun x hx => dist_le_zero.mp ((mem_closedBall.mp (hs x hx)).trans (le_of_eq hrz))
    have hsingle := Finset.eq_singleton_iff_unique_mem.mpr ⟨hc p hp ▸ hp, hc⟩
    rw [karcherMinimizer_eq_atom_of_support_singleton hsingle hy]
    exact mem_closedBall_self hr
  have hr0 := lt_of_le_of_ne hr (Ne.symm hrz)
  have hk := sqrt_pos.mpr hκ
  have hFy := (hy c).trans (karcherFun_center_le_radius_sq hs)
  have h2 : dist y c ≤ 2 * r := by
    by_contra! h
    have hdist (x : M) (hx : x ∈ μ.weights.support) : r < dist y x := by
      linarith [dist_triangle y x c, mem_closedBall.mp (hs x hx)]
    exact hFy.not_gt (radius_sq_lt_karcherFun_of_exists_dist_gt hr
      (fun x hx => (hdist x hx).le) ⟨p, hp, hdist p hp⟩)
  have hnear (x : M) (hx : x ∈ μ.weights.support) : x ∈ ball y (3 * r) := by
    rw [mem_ball, dist_comm]
    rcases h2.lt_or_eq with h | h
    · linarith [dist_triangle y c x, dist_comm c x, mem_closedBall.mp (hs x hx)]
    · by_contra! hfar
      have hdist (z : M) (hz : z ∈ μ.weights.support) : r ≤ dist y z := by
        linarith [dist_triangle y z c, mem_closedBall.mp (hs z hz)]
      exact hFy.not_gt (radius_sq_lt_karcherFun_of_exists_dist_gt hr hdist
        ⟨x, hx, by linarith⟩)
  by_contra hout
  have hcy : r < dist y c := not_le.mp hout
  have h3κ : √κ * (3 * r) ≤ π := by linarith
  have hbound : 3 * r ≤ π / √κ := (le_div_iff₀ hk).mpr (by simpa [mul_comm] using h3κ)
  have hexp := expDomain_eq_univ_of_completeSpace (I := I) y
  have hU := isNormalDomain_ball_of_half_le_convexityRadius hκ hK
    (show 0 < 3 * r by positivity) hρ h3κ y
  obtain ⟨w, hwc, hwn⟩ := exists_riemannianExp_eq_and_norm_eq_dist hexp c
  have hwB : w ∈ ball (0 : TangentSpace I y) (3 * r) := by
    rw [mem_ball_zero_iff, hwn]
    linarith
  have hev : ∀ x ∈ (↑μ.weights.support : Set M), ∀ᶠ t in 𝓝[>] (0 : ℝ),
      dist (riemannianExp I M y (t • w)) x < dist y x := by
    intro x hx
    have hxc : dist c x ≤ r := by rw [dist_comm]; exact hs x hx
    obtain ⟨v, hvx, hvn⟩ := exists_riemannianExp_eq_and_norm_eq_dist hexp x
    have hvB : v ∈ ball (0 : TangentSpace I y) (3 * r) := by
      rw [mem_ball_zero_iff, hvn, dist_comm]
      exact hnear x hx
    have hπ : √κ * dist c x ≤ π := by
      have := mul_le_mul_of_nonneg_left hxc hk.le
      nlinarith [pi_pos]
    have hh := cos_dist_le_modelCos_of_normalBall_of_segment hκ hK hbound hU hwB hvB
      (fun hδ t => segment_mem_ball_of_dist_add_le hr0 (by linarith) hxc (hnear x hx)
        (by rwa [hwc, hvx] at hδ) t) (by rwa [hwc, hvx])
    rw [hwc, hvx] at hh
    have hlong : √κ * ‖w‖ < π :=
      (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hwB) hk).trans_le h3κ
    have hvπ : √κ * ‖v‖ < π :=
      (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hvB) hk).trans_le h3κ
    have hshort : √κ * r < √κ * ‖w‖ := by
      rw [hwn]
      exact mul_lt_mul_of_pos_left hcy hk
    have hadd : √κ * ‖w‖ + √κ * r ≤ π := by
      rw [hwn]
      linarith [mul_le_mul_of_nonneg_left h2 hk.le]
    have hprod := cos_mul_cos_lt_of_angle_sum_le_pi (show 0 ≤ √κ * r by positivity)
      hshort hadd (show 0 ≤ √κ * ‖v‖ by positivity) hvπ
    have hcmp : cos (√κ * r) ≤ modelCos κ w v := by
      refine (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
        (mul_le_mul_of_nonneg_left hxc hk.le)).trans hh
    have hangle := inner_pos_of_cos_mul_cos_lt_modelCos hκ hlong hvπ (hprod.trans_le hcmp)
    filter_upwards [eventually_dist_riemannianExp_smul_lt hexp hangle] with t ht
    rwa [hvx, hvn] at ht
  obtain ⟨t, ht⟩ := ((eventually_all_finite μ.weights.support.finite_toSet).2 hev).exists
  exact (hy _).not_gt (karcherFun_lt_of_forall_support_dist_lt ht)


/-- A constant coefficient factors out of the finite weighted average. -/
theorem linearExt_const_mul {X : Type*} (a : ℝ) (f : X → ℝ)
    (μ : FiniteProbability X) :
    μ.linearExt (fun x => a * f x) = a * μ.linearExt f := by
  unfold FiniteProbability.linearExt Finsupp.sum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [MeasurableSpace M] [BorelSpace M]

/-- Strict weighted midpoint comparison gives uniqueness when all minimizers lie
in the support ball. -/
theorem existsUnique_karcherMean_riemannian_closedBall_of_localizedMinimizers
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρr : ENNReal.ofReal r < convexityRadius M) (hrκ : √κ * r ≤ π / 3)
    (hlocal : ∀ {μ : FiniteProbability M} {y c : M},
      (∀ x ∈ μ.weights.support, x ∈ closedBall c r) →
      (∀ z, karcherFun μ y ≤ karcherFun μ z) → y ∈ closedBall c r)
    {μ : FiniteProbability M} {c : M} (hs : ∀ x ∈ μ.weights.support, x ∈ closedBall c r) :
    ∃! y, IsFrechetBarycenter 2 μ.toMeasure y := by
  have : ProperSpace M := properSpace_of_completeSpace I
  have hconv : GeodesicallyConvex (closedBall c r) :=
    geodesicallyConvex_closedBall_of_lt_convexityRadius hρr c
  have hk := sqrt_pos.mpr hκ
  have h2κ : √κ * (2 * r) ≤ 2 * π / 3 := by linarith
  have hR : 2 * r ≤ π / √κ := by
    apply (le_div_iff₀ hk).mpr
    rw [mul_comm]
    linarith [pi_pos]
  obtain ⟨a, ha⟩ := exists_isFrechetBarycenter_two μ
  refine ⟨a, ha, fun b hb => ?_⟩
  by_contra hab
  have hab' : a ≠ b := Ne.symm hab
  have hamin := (isFrechetBarycenter_two_iff μ a).mp ha
  have hbmin := (isFrechetBarycenter_two_iff μ b).mp hb
  have haC := hlocal hs hamin
  have hbC := hlocal hs hbmin
  obtain ⟨γ, hγ, -⟩ := (hconv a haC b hbC).1
  let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let m := γ t
  have hmc := mem_closedBall.mp (hconv.mem haC hbC hγ t)
  have hdist : dist a b ≤ 2 * r := by
    linarith [dist_triangle a c b, mem_closedBall.mp haC, mem_closedBall.mp hbC, dist_comm c b]
  have ham : dist a m ≤ r := by
    have h := hγ.dist_source t
    change dist a m = (1 / 2 : ℝ) * dist a b at h
    linarith
  have hbm : dist b m ≤ r := by
    have h := hγ.dist_eq 1 t
    rw [hγ.target] at h
    change dist b m = |(1 : ℝ) - 1 / 2| * dist a b at h
    norm_num at h
    linarith
  have haB : a ∈ ball m (2 * r) := mem_ball.mpr (by linarith)
  have hbB : b ∈ ball m (2 * r) := mem_ball.mpr (by linarith)
  have hcB : c ∈ ball m (2 * r) := mem_ball.mpr (by linarith [dist_comm c m])
  have hU := isNormalDomain_ball_of_half_le_convexityRadius hκ hK
    (by positivity : 0 < 2 * r) (by convert hρr.le using 2; ring)
    (h2κ.trans (by linarith [pi_pos])) m
  let h := √κ * (dist a b / 2)
  have hhpos : 0 < h := mul_pos hk (half_pos (dist_pos.mpr hab'))
  have hhπ : h ≤ π / 3 := by
    dsimp [h]
    exact (mul_le_mul_of_nonneg_left (by linarith) hk.le).trans hrκ
  have hcosh : cos h < 1 := by
    simpa only [cos_zero] using
      cos_lt_cos_of_nonneg_of_le_pi (x := 0) le_rfl (by linarith [pi_pos]) hhpos
  have hcosh' : 1 / 2 ≤ cos h := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi hhpos.le (by linarith [pi_pos]) hhπ
  have hscaled {d : ℝ} (hd : d ≤ r) : √κ * d ≤ π / 3 :=
    (mul_le_mul_of_nonneg_left hd hk.le).trans hrκ
  have harg (x y : M) (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
      √κ * dist x y ∈ Icc 0 π := by
    have hxy : √κ * dist x y ≤ 2 * π / 3 := by
      apply le_trans (mul_le_mul_of_nonneg_left (dist_triangle x c y) hk.le)
      rw [mul_add]
      have hx' := hscaled (mem_closedBall.mp hx)
      have hy' := hscaled (mem_closedBall.mp hy)
      rw [dist_comm y c] at hy'
      linarith
    exact ⟨by positivity, hxy.trans (by linarith [pi_pos])⟩
  have hca : dist c a ≤ r := by rwa [dist_comm]
  have hcb : dist c b ≤ r := by rwa [dist_comm]
  have hcmpc := cos_add_le_mul_cos_of_normalTriangle hκ hK hR hconv hU haC hbC hcB haB
    ((hscaled hca).trans (by linarith [pi_pos]))
    ((hscaled hcb).trans (by linarith [pi_pos]))
    (segment_mem_ball_of_dist_add_le hr (by linarith) hca haB)
    (segment_mem_ball_of_dist_add_le hr (by linarith) hcb hbB) hγ rfl
  change _ ≤ 2 * cos (√κ * dist c m) * cos h at hcmpc
  have hcmAngle := hscaled (by simpa only [dist_comm] using hmc : dist c m ≤ r)
  have hcmcos : 0 < cos (√κ * dist c m) := cos_pos_of_mem_Ioo
    ⟨by linarith [pi_pos, show 0 ≤ √κ * dist c m by positivity], by linarith [pi_pos]⟩
  have hsq := sq_lt_add_sq_div_two_of_cos_add_lt
    ⟨by positivity, (hscaled hca).trans (by linarith [pi_pos])⟩
    ⟨by positivity, (hscaled hcb).trans (by linarith [pi_pos])⟩
    ⟨by positivity, hcmAngle.trans (by linarith [pi_pos])⟩
    (hcmpc.trans_lt (by simpa only [mul_one] using
      mul_lt_mul_of_pos_left hcosh (mul_pos zero_lt_two hcmcos)))
  have hmcr : dist m c < r := by
    have ha' := pow_le_pow_left₀ dist_nonneg hca 2
    have hb' := pow_le_pow_left₀ dist_nonneg hcb 2
    simp only [mul_pow, sq_sqrt hκ.le] at hsq
    have hsq' := (mul_lt_mul_iff_of_pos_left hκ).mp (show κ * dist c m ^ 2 < κ * r ^ 2 by
      nlinarith [mul_le_mul_of_nonneg_left ha' hκ.le, mul_le_mul_of_nonneg_left hb' hκ.le])
    rw [dist_comm]
    exact lt_of_pow_lt_pow_left₀ 2 hr.le hsq'
  have hsub : closedBall c r ⊆ ball m (2 * r) := by
    intro x hx
    rw [mem_ball]
    linarith [dist_triangle x c m, mem_closedBall.mp hx, dist_comm c m]
  let gain := 2 * (1 - cos h)
  have hGainpos : 0 < gain := by dsimp [gain]; linarith
  have hGainle : gain ≤ 1 := by dsimp [gain]; linarith
  have hpoint (x : M) (hx : x ∈ μ.weights.support) :
      κ * dist m x ^ 2 + gain * (1 - (8 / 9 : ℝ) * (κ * dist m x ^ 2)) ≤
        (1 / 2 : ℝ) * (κ * dist a x ^ 2) + (1 / 2 : ℝ) * (κ * dist b x ^ 2) := by
    have hxc := hs x hx
    have hα := harg x a hxc haC
    have hβ := harg x b hxc hbC
    have hg : √κ * dist x m ∈ Icc (0 : ℝ) (2 * π / 3) :=
      ⟨by positivity, (mul_le_mul_of_nonneg_left (mem_ball.mp (hsub hxc)).le hk.le).trans h2κ⟩
    have hcx := cos_add_le_mul_cos_of_normalTriangle hκ hK hR hconv hU haC hbC
      (hsub hxc) haB hα.2 hβ.2
      (fun hδ u => hsub (hconv.mem hxc haC hδ u))
      (fun hδ u => hsub (hconv.mem hxc hbC hδ u)) hγ rfl
    change _ ≤ 2 * cos (√κ * dist x m) * cos h at hcx
    have hbnd := sq_midpoint_bound_of_cos_add_le hα hβ hg hcx
    change _ + gain * _ ≤ _ at hbnd
    simp only [mul_pow, sq_sqrt hκ.le] at hbnd
    rw [dist_comm x m, dist_comm x a, dist_comm x b] at hbnd
    linarith only [hbnd]
  have hW := μ.linearExt_mono hpoint
  simp only [FiniteProbability.linearExt_add, FiniteProbability.linearExt_sub,
    FiniteProbability.linearExt_const, linearExt_const_mul] at hW
  change κ * karcherFun μ m + gain * (1 - (8 / 9 : ℝ) * (κ * karcherFun μ m)) ≤
    (1 / 2 : ℝ) * (κ * karcherFun μ a) + (1 / 2 : ℝ) * (κ * karcherFun μ b) at hW
  have hF : karcherFun μ a = karcherFun μ b := le_antisymm (hamin b) (hbmin a)
  rw [← hF] at hW
  have hFa : κ * karcherFun μ a ≤ (π / 3) ^ 2 := by
    calc
      κ * karcherFun μ a ≤ κ * r ^ 2 :=
        mul_le_mul_of_nonneg_left ((hamin c).trans (karcherFun_center_le_radius_sq hs)) hκ.le
      _ = (√κ * r) ^ 2 := by rw [mul_pow, sq_sqrt hκ.le]
      _ ≤ (π / 3) ^ 2 := pow_le_pow_left₀ (by positivity) hrκ 2
  have hsmall : (8 / 9 : ℝ) * (κ * karcherFun μ a) < 1 := by
    have hpi := pow_lt_pow_left₀ pi_lt_d2 pi_pos.le (by decide : (2 : ℕ) ≠ 0)
    nlinarith only [hFa, hpi]
  have hcoeff : 0 ≤ 1 - gain * (8 / 9 : ℝ) := by linarith
  have hmono := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hamin m) hκ.le) hcoeff
  have hpos := mul_pos hGainpos (sub_pos.mpr hsmall)
  nlinarith only [hW, hmono, hpos]

/-- Closed Čech reconstruction from localization of closed-ball minimizers. -/
theorem karcherHomotopyEquiv_riemannian_cechLe_of_localizedMinimizers
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r < convexityRadius M) (hrκ : √κ * r ≤ π / 3)
    (hlocal : ∀ {μ : FiniteProbability M} {y c : M},
      (∀ x ∈ μ.weights.support, x ∈ closedBall c r) →
      (∀ z, karcherFun μ y ≤ karcherFun μ z) → y ∈ closedBall c r) :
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
    exact existsUnique_karcherMean_riemannian_closedBall_of_localizedMinimizers
      hκ hr hK hρ hrκ hlocal (hs μ c hc)
  · rw [closure_ball_eq_closedBall_of_isGeodesicSpace y hr, mem_closedBall, dist_comm]
    exact hlocal (hs μ c hc) ((isFrechetBarycenter_two_iff μ.1 y).mp hy)

/-- An open support ball reduces to a strictly smaller closed support ball because the law has
finite support. -/
theorem unique_karcherMean_mem_openBall_of_smallerLocalizedMinimizers
    {κ r : ℝ} (hκ : 0 < κ) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 3)
    (hlocal : ∀ {s : ℝ}, 0 < s → s < r → ∀ {μ : FiniteProbability M} {y c : M},
      (∀ x ∈ μ.weights.support, x ∈ closedBall c s) →
      (∀ z, karcherFun μ y ≤ karcherFun μ z) → y ∈ closedBall c s)
    {μ : FiniteProbability M} {c : M} (hs : ∀ x ∈ μ.weights.support, x ∈ ball c r) :
    (∃! y, IsFrechetBarycenter 2 μ.toMeasure y) ∧
      ∀ y, IsFrechetBarycenter 2 μ.toMeasure y → y ∈ ball c r := by
  obtain ⟨p, hp, hmax⟩ :=
    μ.weights.support.exists_max_image (fun x => dist x c) μ.support_nonempty
  obtain ⟨s, hps, hsr⟩ := exists_between (mem_ball.mp (hs p hp))
  have hs0 := dist_nonneg.trans_lt hps
  have hρs : ENNReal.ofReal s < convexityRadius M :=
    ((ENNReal.ofReal_lt_ofReal_iff (hs0.trans hsr)).mpr hsr).trans_le hρ
  have hsκ : √κ * s ≤ π / 3 :=
    (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg _)).trans hrκ
  have hcl (x : M) (hx : x ∈ μ.weights.support) : x ∈ closedBall c s :=
    mem_closedBall.mpr ((hmax x hx).trans hps.le)
  refine ⟨existsUnique_karcherMean_riemannian_closedBall_of_localizedMinimizers
    hκ hs0 hK hρs hsκ (hlocal hs0 hsr) hcl, fun y hy => ?_⟩
  exact mem_ball.mpr ((mem_closedBall.mp
    (hlocal hs0 hsr hcl ((isFrechetBarycenter_two_iff μ y).mp hy))).trans_lt hsr)

/-- Open Čech reconstruction from localization of minimizers in strictly smaller closed balls. -/
theorem karcherHomotopyEquiv_riemannian_cechLt_of_smallerLocalizedMinimizers
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 3)
    (hlocal : ∀ {s : ℝ}, 0 < s → s < r → ∀ {μ : FiniteProbability M} {y c : M},
      (∀ x ∈ μ.weights.support, x ∈ closedBall c s) →
      (∀ z, karcherFun μ y ≤ karcherFun μ z) → y ∈ closedBall c s) :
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
    exact (unique_karcherMean_mem_openBall_of_smallerLocalizedMinimizers hκ hK hρ hrκ
      hlocal (hs μ c hc)).1
  · simpa only [mem_ball, dist_comm c y] using
      (unique_karcherMean_mem_openBall_of_smallerLocalizedMinimizers hκ hK hρ hrκ
        hlocal (hs μ c hc)).2 y hy

/-- When every law supported in an open ball of a bounded-radius cover has a unique mean in that
ball, the Karcher mean map reconstructs the ambient space. -/
theorem karcherHomotopyEquiv_ballCover_of_uniqueMeans {X : Type*} [MetricSpace X]
    [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {ι : Type*}
    (c : ι → X) (rad : ι → ℝ) {R : ℝ} (hrad : ∀ i, rad i ≤ R)
    (hcover : ∀ x, ∃ i, x ∈ ball (c i) (rad i))
    (hmean : ∀ {μ : FiniteProbability X} {i : ι},
      (∀ x ∈ μ.weights.support, x ∈ ball (c i) (rad i)) →
      (∃! y, IsFrechetBarycenter 2 μ.toMeasure y) ∧
      ∀ y, IsFrechetBarycenter 2 μ.toMeasure y → y ∈ ball (c i) (rad i)) :
    ∃ e : ComplexThickening (ballCoverComplex c rad) ≃ₕ X,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, (e.invFun x : FiniteProbability X) = FiniteProbability.dirac x := by
  classical
  have hsing (x : X) : {x} ∈ ballCoverComplex c rad := by
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨Finset.singleton_nonempty x, i, fun z hz => (Finset.mem_singleton.mp hz).symm ▸ hi⟩
  have hD (s : Finset X) (hs : s ∈ ballCoverComplex c rad) (x : X) (hx : x ∈ s)
      (y : X) (hy : y ∈ s) : dist x y ≤ 2 * R := by
    obtain ⟨-, i, hi⟩ := hs
    have hx' := (mem_ball.mp (hi x hx)).le.trans (hrad i)
    have hy' := (mem_ball.mp (hi y hy)).le.trans (hrad i)
    linarith [dist_triangle x (c i) y, dist_comm (c i) y]
  have hunique (μ : ComplexThickening (ballCoverComplex c rad)) :
      ∃! y, IsFrechetBarycenter 2 μ.1.toMeasure y := by
    obtain ⟨-, i, hi⟩ := μ.2
    exact (hmean hi).1
  have hface (μ : ComplexThickening (ballCoverComplex c rad)) (y : X)
      (hy : IsFrechetBarycenter 2 μ.1.toMeasure y) :
      μ.1.weights.support ∪ {y} ∈ ballCoverComplex c rad := by
    obtain ⟨hn, i, hi⟩ := μ.2
    refine ⟨hn.mono Finset.subset_union_left, i, fun x hx => ?_⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hi x hx
    · rw [Finset.mem_singleton.mp hx]
      exact (hmean hi).2 y hy
  obtain ⟨e, he, hi⟩ := exists_karcher_homotopyEquiv_of_face _ hsing hD hunique hface
  exact ⟨e, he, fun x => congrArg Subtype.val (hi x)⟩

/-- Open-ball-cover reconstruction from localization of minimizers in strictly smaller
closed balls. -/
theorem karcherHomotopyEquiv_riemannian_ballCover_of_smallerLocalizedMinimizers
    {ι : Type*} (c : ι → M) (rad : ι → ℝ) {κ R : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal R ≤ convexityRadius M)
    (hRκ : √κ * R ≤ π / 3) (hrad : ∀ i, rad i ≤ R)
    (hlocal : ∀ {s : ℝ}, 0 < s → s < R → ∀ {μ : FiniteProbability M} {y c : M},
      (∀ x ∈ μ.weights.support, x ∈ closedBall c s) →
      (∀ z, karcherFun μ y ≤ karcherFun μ z) → y ∈ closedBall c s)
    (hcover : ∀ x, ∃ i, x ∈ ball (c i) (rad i)) :
    ∃ e : ComplexThickening (ballCoverComplex c rad) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, (e.invFun x : FiniteProbability M) = FiniteProbability.dirac x := by
  have : ProperSpace M := properSpace_of_completeSpace I
  refine karcherHomotopyEquiv_ballCover_of_uniqueMeans c rad hrad hcover ?_
  intro μ i hi
  exact unique_karcherMean_mem_openBall_of_smallerLocalizedMinimizers hκ hK
    ((ENNReal.ofReal_le_ofReal (hrad i)).trans hρ)
    ((mul_le_mul_of_nonneg_left (hrad i) (sqrt_nonneg _)).trans hRκ)
    (fun hs hslt => hlocal hs (hslt.trans_le (hrad i))) hi

/-- Open Čech reconstruction from localization of closed-ball minimizers. -/
theorem karcherHomotopyEquiv_riemannian_cechLt_of_localizedMinimizers
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal r ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 3)
    (hlocal : ∀ {s : ℝ}, 0 < s → s ≤ r → ∀ {μ : FiniteProbability M} {y c : M},
      (∀ x ∈ μ.weights.support, x ∈ closedBall c s) →
      (∀ z, karcherFun μ y ≤ karcherFun μ z) → y ∈ closedBall c s) :
    ∃ e : ComplexThickening (cechLt M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLt hr) x :=
  karcherHomotopyEquiv_riemannian_cechLt_of_smallerLocalizedMinimizers hκ hr hK hρ hrκ
    (fun hs hslt => hlocal hs hslt.le)

/-- Open-ball-cover reconstruction from localization of closed-ball minimizers. -/
theorem karcherHomotopyEquiv_riemannian_ballCover_of_localizedMinimizers
    {ι : Type*} (c : ι → M) (rad : ι → ℝ) {κ R : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal R ≤ convexityRadius M)
    (hRκ : √κ * R ≤ π / 3) (hrad : ∀ i, rad i ≤ R)
    (hlocal : ∀ {s : ℝ}, 0 < s → s ≤ R → ∀ {μ : FiniteProbability M} {y c : M},
      (∀ x ∈ μ.weights.support, x ∈ closedBall c s) →
      (∀ z, karcherFun μ y ≤ karcherFun μ z) → y ∈ closedBall c s)
    (hcover : ∀ x, ∃ i, x ∈ ball (c i) (rad i)) :
    ∃ e : ComplexThickening (ballCoverComplex c rad) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, (e.invFun x : FiniteProbability M) = FiniteProbability.dirac x :=
  karcherHomotopyEquiv_riemannian_ballCover_of_smallerLocalizedMinimizers c rad hκ hK hρ
    hRκ hrad (fun hs hslt => hlocal hs hslt.le) hcover

/-- A finite law in a closed support ball has a unique Karcher mean when three halves of the
radius is at most the convexity radius and `√κ * r ≤ π / 3`. -/
theorem existsUnique_karcherMean_riemannian_closedBall_of_mul_le_pi_div_three
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (3 * r / 2) ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 3)
    {μ : FiniteProbability M} {c : M} (hs : ∀ x ∈ μ.weights.support, x ∈ closedBall c r) :
    ∃! y, IsFrechetBarycenter 2 μ.toMeasure y := by
  have hρr : ENNReal.ofReal r < convexityRadius M :=
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (show r < 3 * r / 2 by linarith)).trans_le hρ
  exact existsUnique_karcherMean_riemannian_closedBall_of_localizedMinimizers hκ hr hK hρr hrκ
    (mem_closedBall_of_karcherMinimizer_of_mul_le_pi_div_three hκ hr.le hK hρ hrκ) hs

/-- Closed Čech metric thickenings reconstruct under the weak bounds
`3 * r / 2 ≤ ρ(M)` and `√κ * r ≤ π / 3`. -/
theorem karcherHomotopyEquiv_riemannian_cechLe_of_mul_le_pi_div_three
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (3 * r / 2) ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 3) :
    ∃ e : ComplexThickening (cechLe M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLe hr) x := by
  have hρr : ENNReal.ofReal r < convexityRadius M :=
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (show r < 3 * r / 2 by linarith)).trans_le hρ
  exact karcherHomotopyEquiv_riemannian_cechLe_of_localizedMinimizers hκ hr hK hρr hrκ
    (mem_closedBall_of_karcherMinimizer_of_mul_le_pi_div_three hκ hr.le hK hρ hrκ)

/-- Open Čech metric thickenings reconstruct under the weak bounds
`3 * r / 2 ≤ ρ(M)` and `√κ * r ≤ π / 3`. -/
theorem karcherHomotopyEquiv_riemannian_cechLt_of_mul_le_pi_div_three
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : SectionalCurvatureLE I M κ)
    (hρ : ENNReal.ofReal (3 * r / 2) ≤ convexityRadius M) (hrκ : √κ * r ≤ π / 3) :
    ∃ e : ComplexThickening (cechLt M r) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, e.invFun x = ComplexThickening.diracMap (singleton_mem_cechLt hr) x := by
  exact karcherHomotopyEquiv_riemannian_cechLt_of_localizedMinimizers hκ hr hK
    ((ENNReal.ofReal_le_ofReal (show r ≤ 3 * r / 2 by linarith)).trans hρ) hrκ
    (fun hs hsr => mem_closedBall_of_karcherMinimizer_of_mul_le_pi_div_three hκ hs.le hK
      ((ENNReal.ofReal_le_ofReal (show 3 * _ / 2 ≤ 3 * r / 2 by linarith)).trans hρ)
      ((mul_le_mul_of_nonneg_left hsr (sqrt_nonneg _)).trans hrκ))

/-- A cover by open balls gives a Karcher mean reconstruction when three halves of its
radius bound is at most the convexity radius and its radius is at most `π / (3 * √κ)`. -/
theorem karcherHomotopyEquiv_riemannian_ballCover_of_mul_le_pi_div_three
    {ι : Type*} (c : ι → M) (rad : ι → ℝ) {κ R : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal (3 * R / 2) ≤ convexityRadius M)
    (hRκ : √κ * R ≤ π / 3) (hrad : ∀ i, rad i ≤ R)
    (hcover : ∀ x, ∃ i, x ∈ ball (c i) (rad i)) :
    ∃ e : ComplexThickening (ballCoverComplex c rad) ≃ₕ M,
      (∀ μ, IsFrechetBarycenter 2 μ.1.toMeasure (e.toFun μ)) ∧
      ∀ x, (e.invFun x : FiniteProbability M) = FiniteProbability.dirac x := by
  have hρR : ENNReal.ofReal R ≤ convexityRadius M := by
    by_cases hR : 0 ≤ R
    · exact (ENNReal.ofReal_le_ofReal (show R ≤ 3 * R / 2 by linarith)).trans hρ
    · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hR)]
  exact karcherHomotopyEquiv_riemannian_ballCover_of_localizedMinimizers c rad hκ hK hρR hRκ hrad
    (fun hs hsR => mem_closedBall_of_karcherMinimizer_of_mul_le_pi_div_three hκ hs.le hK
      ((ENNReal.ofReal_le_ofReal (show 3 * _ / 2 ≤ 3 * R / 2 by linarith)).trans hρ)
      ((mul_le_mul_of_nonneg_left hsR (sqrt_nonneg _)).trans hRκ)) hcover

end MetricReconstruction
