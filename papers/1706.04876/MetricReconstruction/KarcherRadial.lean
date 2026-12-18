module

public import MetricReconstruction.KarcherLocalization
public import TopComb.Riemannian.KarcherComparison

@[expose] public section

/-!
# Radial localization of Karcher means

For a finite law in an open ball of radius `r`, assume `3 * r` is below the convexity radius
and `2 * r` is in the comparison hemisphere for a positive upper curvature bound. A global
Karcher mean lies within `2 * r` of the center. If it lies outside the support ball, hinge
comparison makes the angle at the mean between the center and every atom acute. Moving a small
distance toward the center then decreases every distance to the support by first variation.
-/

open Bundle Filter Metric Real Set TopComb TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace MetricReconstruction

/-- A spherical comparison hinge with opposite distance strictly less than its first radial
length has an acute angle if that radial length lies in the comparison hemisphere. -/
theorem inner_pos_of_cos_lt_modelCos {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {κ : ℝ} (hκ : 0 < κ) {w v : V}
    (hw : √κ * ‖w‖ ≤ π / 2) (hv : √κ * ‖v‖ < π)
    (hcos : cos (√κ * ‖w‖) < Jung.modelCos κ w v) : 0 < ⟪w, v⟫_ℝ := by
  have hc : 0 ≤ cos (√κ * ‖w‖) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [show 0 ≤ √κ * ‖w‖ by positivity, pi_pos], hw⟩
  have hsin (z : V) (hz : √κ * ‖z‖ < π) : 0 ≤ curvatureSine κ ‖z‖ / ‖z‖ := by
    rw [curvatureSine_of_pos hκ]
    exact div_nonneg (div_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity) hz.le)
      (sqrt_nonneg _)) (norm_nonneg _)
  by_contra! hn
  have hi : ⟪Jung.modelVec κ w, Jung.modelVec κ v⟫_ℝ ≤ 0 := by
    simp only [Jung.modelVec]
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    exact mul_nonpos_of_nonneg_of_nonpos (hsin w (by linarith [pi_pos]))
      (mul_nonpos_of_nonneg_of_nonpos (hsin v hv) hn)
  rw [Jung.modelCos, curvatureCosine_of_pos hκ, curvatureCosine_of_pos hκ] at hcos
  have hprod := mul_le_of_le_one_right hc (cos_le_one (√κ * ‖v‖))
  linarith [mul_nonpos_of_nonneg_of_nonpos hκ.le hi]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- From a point between the support ball and its doubled ball one can move nearer
to every point of a finite subset of the support ball. -/
theorem exists_forall_dist_lt_of_subset_ball {κ r : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal (3 * r) < convexityRadius M)
    (hrκ : √κ * (2 * r) ≤ π / 2) {A : Set M} (hA : A.Finite) {c y : M}
    (hs : A ⊆ ball c r) (hcy : r ≤ dist y c) (h2 : dist y c < 2 * r) :
    ∃ z, ∀ x ∈ A, dist z x < dist y x := by
  have hr : 0 < r := by linarith [dist_nonneg (x := y) (y := c)]
  have hk := sqrt_pos.2 hκ
  have h3κ : √κ * (3 * r) < π := by nlinarith [pi_pos]
  have hbound : 3 * r ≤ π / √κ := (le_div_iff₀ hk).mpr (by simpa [mul_comm] using h3κ.le)
  have hexp (p : M) := expDomain_eq_univ_of_completeSpace (I := I) p
  have hconv : GeodesicallyConvex (ball y (3 * r)) :=
    geodesicallyConvex_ball_of_lt_convexityRadius (by positivity) hρ y
  have hU : IsNormalDomain I M y (ball (0 : TangentSpace I y) (3 * r)) := by
    refine Jung.isNormalDomain_ball_of_geodesicallyConvex (by positivity) (hexp y) hconv
      fun v hv => Jung.injective_mfderiv_riemannianExp hK (by rw [hexp y]; trivial) ?_
    intro hpos
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 => by simp [hv0] at hpos
    rw [sqrt_mul hκ.le, sqrt_sq hvn.le, one_lt_div (mul_pos hk hvn)]
    exact (mul_lt_mul_of_pos_left hv hk).trans h3κ
  obtain ⟨w, hwc, hwn⟩ := exists_riemannianExp_eq_and_norm_eq_dist (hexp y) c
  have hwB : w ∈ ball (0 : TangentSpace I y) (3 * r) := by
    rw [mem_ball, dist_zero_right, hwn]
    linarith
  have hev : ∀ x ∈ A, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      dist (riemannianExp I M y (t • w)) x < dist y x := by
    intro x hx
    have hxc : dist c x < r := by rw [dist_comm]; exact hs hx
    obtain ⟨v, hvx, hvn⟩ := exists_riemannianExp_eq_and_norm_eq_dist (hexp y) x
    have hvB : v ∈ ball (0 : TangentSpace I y) (3 * r) := by
      rw [mem_ball, dist_zero_right, hvn]
      linarith [dist_triangle y c x]
    have hshort : √κ * dist c x < √κ * ‖w‖ := by
      rw [hwn]
      exact mul_lt_mul_of_pos_left (hxc.trans_le hcy) hk
    have hlong : √κ * ‖w‖ ≤ π / 2 := by
      rw [hwn]
      exact (mul_le_mul_of_nonneg_left h2.le hk.le).trans hrκ
    have hπ : √κ * dist c x ≤ π := by linarith [pi_pos]
    have hhinge := cos_dist_le_modelCos_of_normalBall hκ hK hbound hconv hU hwB hvB
    rw [hwc, hvx] at hhinge
    have hangle : 0 < ⟪w, v⟫_ℝ := by
      refine inner_pos_of_cos_lt_modelCos hκ hlong
        ((mul_lt_mul_of_pos_left (by simpa using hvB) hk).trans h3κ) ?_
      have hcos := strictAntiOn_cos ⟨by positivity, hπ⟩
        ⟨by positivity, by linarith [pi_pos]⟩ hshort
      exact hcos.trans_le (hhinge hπ)
    filter_upwards [Jung.eventually_dist_riemannianExp_smul_lt (hexp y) hangle] with t ht
    rwa [hvx, hvn] at ht
  obtain ⟨t, ht⟩ := ((eventually_all_finite hA).2 hev).exists
  exact ⟨_, ht⟩

/-- A Karcher minimizer lies in its support ball when its doubled radius lies in the
comparison hemisphere and its tripled radius is below the convexity radius. -/
theorem mem_ball_of_karcherMinimizer_of_sectionalCurvatureLE {κ r : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal (3 * r) < convexityRadius M)
    (hrκ : √κ * (2 * r) ≤ π / 2) {μ : FiniteProbability M} {c y : M}
    (hs : ∀ x ∈ μ.weights.support, x ∈ ball c r)
    (hy : ∀ z, karcherFun μ y ≤ karcherFun μ z) : y ∈ ball c r := by
  by_contra hout
  have hcy : r ≤ dist y c := le_of_not_gt (fun h => hout (mem_ball.mpr h))
  have h2 : dist y c < 2 * r := mem_ball_two_mul_of_karcherMinimizer hs hy
  obtain ⟨z, hz⟩ := exists_forall_dist_lt_of_subset_ball hκ hK hρ hrκ
    μ.weights.support.finite_toSet (fun x hx => hs x hx) hcy h2
  exact (not_lt_of_ge (hy z)) (karcherFun_lt_of_forall_support_dist_lt hz)

end MetricReconstruction
