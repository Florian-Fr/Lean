module

public import TopComb.Riemannian.Jung.Dekster
public import TopComb.Riemannian.Jung.ModelHinge
import TopComb.Riemannian.KarcherMidpoint

/-!
# Strict midpoint convexity of squared Riemannian distance

At the midpoint of a minimizing segment, the logarithms of its endpoints are opposite vectors.
Spherical hinge comparison based at the midpoint bounds the cosine of the distance from a
third point to either endpoint. The angular terms cancel on adding the two bounds. In a convex
normal ball below the spherical half-radius, the resulting cosine inequality implies a strict
midpoint inequality for the squared distance. Nonpositive sectional curvature allows an
arbitrarily small positive comparison curvature.
-/

@[expose] public section

open Bundle Metric Set Real
open scoped ContDiff InnerProductSpace Manifold

namespace TopComb

open TauCeti TauCeti.Manifold Jung

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

private theorem sqrt_mul_norm_modelVec {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {κ : ℝ} (hκ : 0 < κ) (v : V) (hv : √κ * ‖v‖ ≤ π) :
    √κ * ‖modelVec κ v‖ = sin (√κ * ‖v‖) := by
  by_cases hv0 : v = 0
  · simp [hv0, modelVec]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hK : 0 < √κ := sqrt_pos.mpr hκ
  rw [modelVec, norm_smul, Real.norm_eq_abs, curvatureSine_of_pos hκ]
  rw [abs_of_nonneg (div_nonneg (div_nonneg (sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg hK.le hn.le) hv) hK.le) hn.le)]
  field_simp [hK.ne', hn.ne']

/-- Spherical hinge comparison in cosine form when the opposite side lies in the normal
ball, including when that side passes through the hinge center. -/
theorem cos_dist_le_modelCos_of_normalBall_of_segment {κ : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) {m : M} {R : ℝ} (hR : R ≤ π / √κ)
    (hU : IsNormalDomain I M m (ball 0 R))
    {v w : TangentSpace I m} (hv : v ∈ ball 0 R) (hw : w ∈ ball 0 R)
    (hstay : ∀ {γ : unitInterval → M},
      IsMetricSegment γ (riemannianExp I M m v) (riemannianExp I M m w) →
      ∀ t, γ t ∈ ball m R)
    (hxyπ : √κ * dist (riemannianExp I M m v) (riemannianExp I M m w) ≤ π) :
    cos (√κ * dist (riemannianExp I M m v) (riemannianExp I M m w)) ≤ modelCos κ v w := by
  let x := riemannianExp I M m v
  let y := riemannianExp I M m w
  have hk : 0 < √κ := sqrt_pos.mpr hκ
  have hscale (r : ℝ) (hr : r < R) : √κ * r < π := by
    rw [mul_comm]
    exact (lt_div_iff₀ hk).mp (hr.trans_le hR)
  have hvn : ‖v‖ < R := by simpa using hv
  have hwn : ‖w‖ < R := by simpa using hw
  have hmx : dist m x = ‖v‖ := hU.dist_riemannianExp_eq_of_mem_ball subset_rfl hv
  have hmy : dist m y = ‖w‖ := hU.dist_riemannianExp_eq_of_mem_ball subset_rfl hw
  have hexp (a : M) : expDomain I M a = univ :=
    expDomain_eq_univ_of_completeSpace (I := I) a
  obtain ⟨u, hu, hun, hseg⟩ := exists_isMetricSegment (I := I) x y
  change cos (√κ * dist x y) ≤ modelCos κ v w
  by_cases hthrough : ∃ t : unitInterval, riemannianExp I M x ((t : ℝ) • u) = m
  · obtain ⟨t, ht⟩ := hthrough
    have hxt := hseg.dist_source t
    rw [ht, dist_comm x m, hmx] at hxt
    have hty := hseg.dist_eq t 1
    rw [ht, hseg.target, hmy] at hty
    change ‖w‖ = |(t : ℝ) - 1| * dist x y at hty
    rw [abs_of_nonpos (sub_nonpos.mpr t.2.2)] at hty
    have hadd : dist x y = ‖v‖ + ‖w‖ := by linarith
    have hineq := neg_le_of_abs_le (abs_real_inner_le_norm (modelVec κ v) (modelVec κ w))
    have hvS := sqrt_mul_norm_modelVec hκ v (hscale _ hvn).le
    have hwS := sqrt_mul_norm_modelVec hκ w (hscale _ hwn).le
    rw [hadd, mul_add, cos_add, modelCos, curvatureCosine_of_pos hκ, curvatureCosine_of_pos hκ,
      ← hvS, ← hwS]
    rw [show √κ * ‖modelVec κ v‖ * (√κ * ‖modelVec κ w‖) =
        κ * (‖modelVec κ v‖ * ‖modelVec κ w‖) by
      rw [show √κ * ‖modelVec κ v‖ * (√κ * ‖modelVec κ w‖) =
          (√κ) ^ 2 * (‖modelVec κ v‖ * ‖modelVec κ w‖) by ring, sq_sqrt hκ.le]]
    linarith [mul_le_mul_of_nonneg_left hineq hκ.le]
  · have hσ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z ∈ ball (0 : TangentSpace I m) R, z ≠ 0 ∧
        riemannianExp I M m z = riemannianExp I M x (t • u) := by
      intro t ht
      have hmem : riemannianExp I M x (t • u) ∈ riemannianExp I M m '' ball 0 R := by
        rw [hU.image_riemannianExp_ball_eq_ball subset_rfl]
        exact hstay hseg ⟨t, ht⟩
      obtain ⟨z, hz, hze⟩ := hmem
      refine ⟨z, hz, fun hz0 ↦ hthrough ⟨⟨t, ht⟩, ?_⟩, hze⟩
      rw [← hze, hz0, riemannianExp_zero]
    have hR' : ∀ z ∈ ball (0 : TangentSpace I m) R, ‖z‖ < π / √κ := by
      intro z hz
      have hzR : ‖z‖ < R := by simpa using hz
      exact hzR.trans_le hR
    have hc := arccos_modelCos_le_of_hinge hκ hK hU (hexp m) hR' (hexp x) u hσ hv
      rfl hw hu.symm
    rw [hun] at hc
    have hmodel := abs_le_of_sq_le_sq'
      (show modelCos κ v w ^ 2 ≤ (1 : ℝ) ^ 2 by simpa using modelCos_sq_le_one hκ.le v w)
      zero_le_one
    calc
      cos (√κ * dist x y) ≤ cos (arccos (modelCos κ v w)) :=
        cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) hxyπ hc
      _ = modelCos κ v w := cos_arccos hmodel.1 hmodel.2

/-- Spherical hinge comparison in cosine form in a convex normal ball. -/
theorem cos_dist_le_modelCos_of_normalBall {κ : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) {m : M} {R : ℝ} (hR : R ≤ π / √κ)
    (hconv : GeodesicallyConvex (ball m R))
    (hU : IsNormalDomain I M m (ball 0 R))
    {v w : TangentSpace I m} (hv : v ∈ ball 0 R) (hw : w ∈ ball 0 R)
    (hxyπ : √κ * dist (riemannianExp I M m v) (riemannianExp I M m w) ≤ π) :
    cos (√κ * dist (riemannianExp I M m v) (riemannianExp I M m w)) ≤ modelCos κ v w := by
  have himg := hU.image_riemannianExp_ball_eq_ball subset_rfl
  have hx : riemannianExp I M m v ∈ ball m R := himg ▸ mem_image_of_mem _ hv
  have hy : riemannianExp I M m w ∈ ball m R := himg ▸ mem_image_of_mem _ hw
  exact cos_dist_le_modelCos_of_normalBall_of_segment hκ hK hR hU hv hw
    (fun hγ => hconv.mem hx hy hγ) hxyπ

/-- In a complete Riemannian manifold, the exponential vectors to the two ends of a metric
segment are opposite at its midpoint if the segment is unique. Their norm is half the distance
between the endpoints. -/
private theorem exists_opposite_exp_of_metric_midpoint {m x y : M}
    (huniq : ∃! γ : unitInterval → M, IsMetricSegment γ x y)
    {γ : unitInterval → M} (hγ : IsMetricSegment γ x y)
    (hm : γ ⟨1 / 2, by constructor <;> norm_num⟩ = m) :
    ∃ v : TangentSpace I m, riemannianExp I M m (-v) = x ∧ riemannianExp I M m v = y ∧
      ‖v‖ = dist x y / 2 := by
  obtain ⟨w, hw, hwn, hseg⟩ := exists_isMetricSegment (I := I) x y
  let σ := maximalGeodesic I M x w
  have he (t : ℝ) : riemannianExp I M x (t • w) = σ t := riemannianExp_smul x w t
  have hmid : σ (1 / 2) = m := by
    rw [← he (1 / 2)]
    have hsame := huniq.unique hseg hγ
    exact (congrFun hsame ⟨1 / 2, by constructor <;> norm_num⟩).trans hm
  rw [← hmid]
  have hdom : geodesicInterval I M x w = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace, preimage_univ]
  have hmem (t : ℝ) : t ∈ geodesicInterval I M x w := by simp [hdom]
  let V := curveVelocityWithin I σ (geodesicInterval I M x w) (1 / 2)
  have hVn : ‖V‖ = ‖w‖ := norm_curveVelocityWithin_maximalGeodesic (hmem (1 / 2))
  have hex (t : ℝ) : riemannianExp I M (σ (1 / 2)) (t • V) = σ (1 / 2 + t) := by
    rw [riemannianExp_smul]
    exact (maximalGeodesic_add (hmem (1 / 2)) (hmem (1 / 2 + t))).symm
  refine ⟨(1 / 2 : ℝ) • V, ?_, ?_, ?_⟩
  · rw [← neg_smul, hex, add_neg_cancel, ← he 0, zero_smul, riemannianExp_zero]
  · rw [hex, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ← he 1, one_smul, hw]
  · rw [norm_smul, hVn, hwn, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring

/-- Cosine comparison at the midpoint of a geodesic whose two sides to a third point
lie in the comparison normal ball. -/
private theorem cos_add_le_mul_cos_of_normalTriangle_of_unique {K : ℝ} (hK0 : 0 < K)
    (hK' : SectionalCurvatureLE I M K) {R : ℝ} (hKR : R ≤ π / √K)
    {p m x y : M} (huniq : ∃! γ : unitInterval → M, IsMetricSegment γ x y)
    (hU : IsNormalDomain I M m (ball 0 R))
    (hp : p ∈ ball m R) (hx : x ∈ ball m R)
    (hpxπ : √K * dist p x ≤ π) (hpyπ : √K * dist p y ≤ π)
    (hpx : ∀ {δ : unitInterval → M}, IsMetricSegment δ p x → ∀ t, δ t ∈ ball m R)
    (hpy : ∀ {δ : unitInterval → M}, IsMetricSegment δ p y → ∀ t, δ t ∈ ball m R)
    {γ : unitInterval → M} (hγ : IsMetricSegment γ x y)
    (hm : γ ⟨1 / 2, by constructor <;> norm_num⟩ = m) :
    cos (√K * dist p x) + cos (√K * dist p y) ≤
      2 * cos (√K * dist p m) * cos (√K * (dist x y / 2)) := by
  obtain ⟨v, hvx, hvy, hvnorm⟩ := exists_opposite_exp_of_metric_midpoint (I := I) huniq hγ hm
  obtain ⟨w, hw, hwp⟩ := hU.mem_image_riemannianExp_ball subset_rfl
    (show dist m p < R by rwa [dist_comm])
  have hnorm : ‖v‖ < R := by
    rw [hvnorm]
    have hdist := hγ.dist_source ⟨1 / 2, by constructor <;> norm_num⟩
    rw [hm] at hdist
    change dist x m = (1 / 2 : ℝ) * dist x y at hdist
    exact (show dist x y / 2 = dist x m by linarith).trans_lt (mem_ball.mp hx)
  have hv : v ∈ ball (0 : TangentSpace I m) R := by simpa using hnorm
  have hvneg : -v ∈ ball (0 : TangentSpace I m) R := by simpa using hnorm
  have hwm := hU.dist_riemannianExp_eq_of_mem_ball subset_rfl hw
  rw [hwp, dist_comm m p] at hwm
  have hcx := cos_dist_le_modelCos_of_normalBall_of_segment hK0 hK' hKR hU hw hvneg
    (fun hδ => hpx (by rwa [hwp, hvx] at hδ))
    (by rw [hwp, hvx]; exact hpxπ)
  have hcy := cos_dist_le_modelCos_of_normalBall_of_segment hK0 hK' hKR hU hw hv
    (fun hδ => hpy (by rwa [hwp, hvy] at hδ))
    (by rw [hwp, hvy]; exact hpyπ)
  rw [hwp, hvx] at hcx
  rw [hwp, hvy] at hcy
  have hcancel : modelCos K w (-v) + modelCos K w v =
      2 * cos (√K * dist p m) * cos (√K * ‖v‖) := by
    simp only [modelCos, modelVec, norm_neg, smul_neg, inner_neg_right,
      curvatureCosine_of_pos hK0, hwm]
    ring
  rw [← hvnorm, ← hcancel]
  exact add_le_add hcx hcy

/-- Cosine comparison at the midpoint of a geodesic whose two sides to a third point
lie in the comparison normal ball. -/
theorem cos_add_le_mul_cos_of_normalTriangle {K : ℝ} (hK0 : 0 < K)
    (hK' : SectionalCurvatureLE I M K) {R : ℝ} (hKR : R ≤ π / √K)
    {p m x y : M} {s : Set M} (hconv : GeodesicallyConvex s)
    (hU : IsNormalDomain I M m (ball 0 R))
    (hxs : x ∈ s) (hys : y ∈ s)
    (hp : p ∈ ball m R) (hx : x ∈ ball m R)
    (hpxπ : √K * dist p x ≤ π) (hpyπ : √K * dist p y ≤ π)
    (hpx : ∀ {δ : unitInterval → M}, IsMetricSegment δ p x → ∀ t, δ t ∈ ball m R)
    (hpy : ∀ {δ : unitInterval → M}, IsMetricSegment δ p y → ∀ t, δ t ∈ ball m R)
    {γ : unitInterval → M} (hγ : IsMetricSegment γ x y)
    (hm : γ ⟨1 / 2, by constructor <;> norm_num⟩ = m) :
    cos (√K * dist p x) + cos (√K * dist p y) ≤
      2 * cos (√K * dist p m) * cos (√K * (dist x y / 2)) :=
  cos_add_le_mul_cos_of_normalTriangle_of_unique hK0 hK' hKR (hconv x hxs y hys).1
    hU hp hx hpxπ hpyπ hpx hpy hγ hm

/-- Strict midpoint comparison along a unique minimizing geodesic segment when the two sides
to the third point stay in a comparison normal ball. -/
theorem dist_sq_midpoint_lt_of_sectionalCurvatureLE_of_normalTriangle_of_unique {K : ℝ} (hK0 : 0 < K)
    (hK' : SectionalCurvatureLE I M K) {R : ℝ} (hKR : √K * R ≤ π / 2)
    {p m x y : M} (huniq : ∃! γ : unitInterval → M, IsMetricSegment γ x y)
    (hU : IsNormalDomain I M m (ball 0 R))
    (hxy : x ≠ y)
    (hp : p ∈ ball m R) (hx : x ∈ ball m R) (hy : y ∈ ball m R)
    (hpx : ∀ {δ : unitInterval → M}, IsMetricSegment δ p x → ∀ t, δ t ∈ ball m R)
    (hpy : ∀ {δ : unitInterval → M}, IsMetricSegment δ p y → ∀ t, δ t ∈ ball m R)
    {γ : unitInterval → M} (hγ : IsMetricSegment γ x y)
    (hm : γ ⟨1 / 2, by constructor <;> norm_num⟩ = m) :
    dist p m ^ 2 < (dist p x ^ 2 + dist p y ^ 2) / 2 := by
  have hk : 0 < √K := sqrt_pos.mpr hK0
  have hhalf (r : ℝ) (hr : r < R) : √K * r < π / 2 :=
    (mul_lt_mul_of_pos_left hr hk).trans_le hKR
  have hR' : R ≤ π / √K := by
    apply (le_div_iff₀ hk).mpr
    rw [mul_comm]
    linarith [pi_pos]
  have harg (a : M) (ha : a ∈ ball m R) : √K * dist p a ∈ Icc 0 π := by
    refine ⟨mul_nonneg hk.le dist_nonneg, ?_⟩
    have hd := mul_le_mul_of_nonneg_left (dist_triangle p m a) hk.le
    rw [mul_add, dist_comm m a] at hd
    linarith [hhalf _ (mem_ball.mp hp), hhalf _ (mem_ball.mp ha)]
  have hcmp := cos_add_le_mul_cos_of_normalTriangle_of_unique hK0 hK' hR' huniq hU
    hp hx (harg x hx).2 (harg y hy).2 hpx hpy hγ hm
  have hhalfDist : dist x y / 2 < R := by
    have hdist := hγ.dist_source ⟨1 / 2, by constructor <;> norm_num⟩
    rw [hm] at hdist
    change dist x m = (1 / 2 : ℝ) * dist x y at hdist
    linarith [mem_ball.mp hx]
  have hpmπ2 := hhalf _ (mem_ball.mp hp)
  have hcm : 0 < cos (√K * dist p m) := cos_pos_of_mem_Ioo
    ⟨by linarith [mul_nonneg hk.le (dist_nonneg (x := p) (y := m)), pi_pos], hpmπ2⟩
  have hcv : cos (√K * (dist x y / 2)) < 1 := by
    have h := cos_lt_cos_of_nonneg_of_le_pi (x := 0)
      (y := √K * (dist x y / 2)) le_rfl
      (by linarith [hhalf _ hhalfDist, pi_pos]) (mul_pos hk (half_pos (dist_pos.mpr hxy)))
    simpa using h
  have hcos : cos (√K * dist p x) + cos (√K * dist p y) < 2 * cos (√K * dist p m) :=
    hcmp.trans_lt (by simpa using mul_lt_mul_of_pos_left hcv (mul_pos zero_lt_two hcm))
  have hsq := sq_lt_add_sq_div_two_of_cos_add_lt (harg x hx) (harg y hy)
    ⟨mul_nonneg hk.le dist_nonneg, by linarith [pi_pos]⟩ hcos
  simp only [mul_pow, sq_sqrt hK0.le] at hsq
  apply (mul_lt_mul_iff_of_pos_left hK0).mp
  calc
    K * dist p m ^ 2 < (K * dist p x ^ 2 + K * dist p y ^ 2) / 2 := hsq
    _ = K * ((dist p x ^ 2 + dist p y ^ 2) / 2) := by ring

/-- Strict midpoint comparison when the two shorter sides stay in a comparison normal ball.
A convex set containing the endpoints ensures uniqueness of the side whose midpoint is used. -/
theorem dist_sq_midpoint_lt_of_sectionalCurvatureLE_of_normalTriangle {K : ℝ} (hK0 : 0 < K)
    (hK' : SectionalCurvatureLE I M K) {R : ℝ} (hKR : √K * R ≤ π / 2)
    {p m x y : M} {s : Set M} (hconv : GeodesicallyConvex s)
    (hU : IsNormalDomain I M m (ball 0 R))
    (hxs : x ∈ s) (hys : y ∈ s) (hxy : x ≠ y)
    (hp : p ∈ ball m R) (hx : x ∈ ball m R) (hy : y ∈ ball m R)
    (hpx : ∀ {δ : unitInterval → M}, IsMetricSegment δ p x → ∀ t, δ t ∈ ball m R)
    (hpy : ∀ {δ : unitInterval → M}, IsMetricSegment δ p y → ∀ t, δ t ∈ ball m R)
    {γ : unitInterval → M} (hγ : IsMetricSegment γ x y)
    (hm : γ ⟨1 / 2, by constructor <;> norm_num⟩ = m) :
    dist p m ^ 2 < (dist p x ^ 2 + dist p y ^ 2) / 2 :=
  dist_sq_midpoint_lt_of_sectionalCurvatureLE_of_normalTriangle_of_unique hK0 hK' hKR
    (hconv x hxs y hys).1 hU hxy hp hx hy hpx hpy hγ hm

/-- Squared distance to a point is strictly midpoint convex within a geodesically convex
subset of a comparison normal ball. -/
theorem dist_sq_midpoint_lt_of_sectionalCurvatureLE_of_normalBall {K : ℝ} (hK0 : 0 < K)
    (hK' : SectionalCurvatureLE I M K) {R : ℝ} (hKR : √K * R ≤ π / 2)
    {p m x y : M} {s : Set M} (hconv : GeodesicallyConvex s) (hsub : s ⊆ ball m R)
    (hU : IsNormalDomain I M m (ball 0 R))
    (hps : p ∈ s) (hxs : x ∈ s) (hys : y ∈ s) (hxy : x ≠ y)
    {γ : unitInterval → M} (hγ : IsMetricSegment γ x y)
    (hm : γ ⟨1 / 2, by constructor <;> norm_num⟩ = m) :
    dist p m ^ 2 < (dist p x ^ 2 + dist p y ^ 2) / 2 := by
  exact dist_sq_midpoint_lt_of_sectionalCurvatureLE_of_normalTriangle hK0 hK' hKR
    hconv hU hxs hys hxy (hsub hps) (hsub hxs) (hsub hys)
    (fun hδ t => hsub (hconv.mem hps hxs hδ t))
    (fun hδ t => hsub (hconv.mem hps hys hδ t)) hγ hm

/-- Squared distance to a point is strictly midpoint convex on each sufficiently small
Riemannian geodesic segment. The convex ball about the midpoint contains the point and both
endpoints. Its radius is below the spherical half-radius when the upper sectional curvature
bound is positive. -/
theorem dist_sq_midpoint_lt_of_sectionalCurvatureLE {κ : ℝ} (hK : SectionalCurvatureLE I M κ)
    {R : ℝ} (hR : 0 < R) (hbound : 0 < κ → R < π / (2 * √κ))
    {p m x y : M} (hconv : GeodesicallyConvex (ball m R))
    (hp : p ∈ ball m R) (hx : x ∈ ball m R) (hy : y ∈ ball m R) (hxy : x ≠ y)
    {γ : unitInterval → M} (hγ : IsMetricSegment γ x y)
    (hm : γ ⟨1 / 2, by constructor <;> norm_num⟩ = m) :
    dist p m ^ 2 < (dist p x ^ 2 + dist p y ^ 2) / 2 := by
  have hκ' : ∃ κ' : ℝ, 0 < κ' ∧ κ ≤ κ' ∧ R < π / (2 * √κ') := by
    by_cases hk : 0 < κ
    · exact ⟨κ, hk, le_rfl, hbound hk⟩
    · have hpos : 0 < π / (4 * R) := div_pos pi_pos (by positivity)
      refine ⟨(π / (4 * R)) ^ 2, sq_pos_of_pos hpos, (le_of_not_gt hk).trans (sq_nonneg _), ?_⟩
      rw [sqrt_sq hpos.le, lt_div_iff₀ (mul_pos zero_lt_two hpos)]
      calc R * (2 * (π / (4 * R))) = π / 2 := by
             field_simp [hR.ne']
             ring
        _ < π := by linarith [pi_pos]
  obtain ⟨K, hK0, hκK, hKR⟩ := hκ'
  have hK' : SectionalCurvatureLE I M K := hK.mono hκK
  have hk : 0 < √K := sqrt_pos.mpr hK0
  have hhalf (r : ℝ) (hr : r < R) : √K * r < π / 2 := by
    calc
      √K * r < √K * (π / (2 * √K)) := mul_lt_mul_of_pos_left (hr.trans hKR) hk
      _ = π / 2 := by field_simp [hk.ne']
  have hexp : expDomain I M m = univ := expDomain_eq_univ_of_completeSpace (I := I) m
  have hU : IsNormalDomain I M m (ball 0 R) := by
    refine isNormalDomain_ball_of_geodesicallyConvex hR hexp hconv fun v hv ↦
      injective_mfderiv_riemannianExp hK' (by rw [hexp]; trivial) ?_
    intro hvpos
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ by simp [hv0] at hvpos
    rw [sqrt_mul hK0.le, sqrt_sq hvn.le, one_lt_div (mul_pos hk hvn)]
    linarith [hhalf ‖v‖ hv, pi_pos]
  have hKR' : √K * R ≤ π / 2 := by
    have h := (lt_div_iff₀ (mul_pos zero_lt_two hk)).mp hKR
    nlinarith only [h]
  exact dist_sq_midpoint_lt_of_sectionalCurvatureLE_of_normalBall hK0 hK' hKR'
    hconv subset_rfl hU hp hx hy hxy hγ hm

end

end TopComb
