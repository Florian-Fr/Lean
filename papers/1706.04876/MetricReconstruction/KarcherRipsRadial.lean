module

public import MetricReconstruction.KarcherRadial

@[expose] public section

/-!
# Radial localization for the strict Vietoris–Rips complex

A support point within distance `r` of the mean gives a common convex ball for the support.
This ball is contained in a normal chart at the mean of radius `2 * r`.
-/

open Bundle Filter Metric Real Set TopComb TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace MetricReconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- A finite law of support diameter strictly less than `r` has its Karcher mean within `r`
of every atom when `r` is below the convexity radius and `2 * r` is in the comparison
hemisphere. One atom already lies within `r` of the mean by comparison of the energies.
The convex ball about that atom contains the support and lies in the mean's normal ball
of radius `2 * r`. -/
theorem mem_ball_of_karcherMinimizer_of_support_diam_lt {κ r : ℝ} (hκ : 0 < κ)
    (hK : SectionalCurvatureLE I M κ) (hρ : ENNReal.ofReal r < convexityRadius M)
    (hrκ : √κ * (2 * r) ≤ π / 2) {μ : FiniteProbability M} {c y : M}
    (hs : ∀ a ∈ μ.weights.support, ∀ b ∈ μ.weights.support, dist a b < r)
    (hc : c ∈ μ.weights.support) (hy : ∀ z, karcherFun μ y ≤ karcherFun μ z) :
    y ∈ ball c r := by
  have hr : 0 < r := by simpa using hs c hc c hc
  by_contra hout
  have hcy : r ≤ dist y c := le_of_not_gt (fun h => hout (mem_ball.mpr h))
  obtain ⟨a, ha, hya⟩ : ∃ a ∈ μ.weights.support, dist y a < r := by
    by_contra! hfar
    exact (not_lt_of_ge (hy c)) (karcherFun_lt_of_forall_support_dist_lt
      fun x hx => (hs c hc x hx).trans_le (hfar x hx))
  have hconv (p : M) := geodesicallyConvex_ball_of_lt_convexityRadius hr hρ p
  have hk := sqrt_pos.2 hκ
  have h2κ : √κ * (2 * r) < π := hrκ.trans_lt (by linarith [pi_pos])
  have hexp (p : M) := expDomain_eq_univ_of_completeSpace (I := I) p
  have hU : IsNormalDomain I M y (ball (0 : TangentSpace I y) (2 * r)) := by
    refine Jung.isNormalDomain_ball_of_unique (by positivity) (hexp y) ?_ ?_
    · intro v w he hv hw hvr
      let q := riemannianExp I M y v
      let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
      let p := riemannianExp I M y ((t : ℝ) • v)
      have hseg := isMetricSegment_riemannianExp_smul (I := I) (p := y) (v := v) hv.symm
      have hqy : dist y q = ‖v‖ := hv.symm
      have hpy : y ∈ ball p r := by
        have h := hseg.dist_source t
        change dist y p = 1 / 2 * dist y q at h
        rw [hqy] at h
        exact mem_ball.mpr (by linarith)
      have hpq : q ∈ ball p r := by
        have h := hseg.dist_eq 1 t
        rw [hseg.target] at h
        change dist q p = |(1 : ℝ) - 1 / 2| * dist y q at h
        rw [hqy] at h
        norm_num at h
        exact mem_ball.mpr (by linarith)
      refine (hconv p).eq_of_riemannianExp_eq hpy hpq rfl hv he.symm ?_
      change ‖w‖ = dist y (riemannianExp I M y v)
      rwa [he]
    · intro v hv
      refine Jung.injective_mfderiv_riemannianExp hK (by rw [hexp y]; trivial) ?_
      intro hpos
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 => by simp [hv0] at hpos
      rw [sqrt_mul hκ.le, sqrt_sq hvn.le, one_lt_div (mul_pos hk hvn)]
      exact (mul_lt_mul_of_pos_left hv hk).trans h2κ
  obtain ⟨w, hwc, hwn⟩ := exists_riemannianExp_eq_and_norm_eq_dist (hexp y) c
  have hclose (x : M) (hx : x ∈ ball a r) : x ∈ ball y (2 * r) := by
    have hay : dist a y < r := by rwa [dist_comm a y]
    rw [mem_ball]
    exact (dist_triangle x a y).trans_lt (by linarith [mem_ball.mp hx])
  have hcA : c ∈ ball a r := hs c hc a ha
  have hwB : w ∈ ball (0 : TangentSpace I y) (2 * r) := by
    rw [mem_ball, dist_zero_right, hwn, dist_comm]
    exact hclose c hcA
  have hev : ∀ x ∈ (↑μ.weights.support : Set M), ∀ᶠ t in 𝓝[>] (0 : ℝ),
      dist (riemannianExp I M y (t • w)) x < dist y x := by
    intro x hx
    have hxA : x ∈ ball a r := hs x hx a ha
    obtain ⟨v, hvx, hvn⟩ := exists_riemannianExp_eq_and_norm_eq_dist (hexp y) x
    have hvB : v ∈ ball (0 : TangentSpace I y) (2 * r) := by
      rw [mem_ball, dist_zero_right, hvn, dist_comm]
      exact hclose x hxA
    obtain ⟨u, hux, hun, hseg⟩ := exists_isMetricSegment (I := I) c x
    have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ∃ z ∈ ball (0 : TangentSpace I y) (2 * r),
          z ≠ 0 ∧ riemannianExp I M y z = riemannianExp I M c (t • u) := by
      have hmem : riemannianExp I M c (t • u) ∈ riemannianExp I M y '' ball 0 (2 * r) := by
        rw [hU.image_riemannianExp_ball_eq_ball subset_rfl]
        exact hclose _ ((hconv a).mem hcA hxA hseg ⟨t, ht⟩)
      obtain ⟨z, hz, hze⟩ := hmem
      refine ⟨z, hz, ?_, hze⟩
      rintro rfl
      rw [riemannianExp_zero] at hze
      have hdist := hseg.dist_source ⟨t, ht⟩
      change dist c (riemannianExp I M c (t • u)) = t * dist c x at hdist
      rw [← hze, dist_comm c y] at hdist
      exact (not_lt_of_ge hcy) (hdist.trans_lt
        ((mul_le_of_le_one_left dist_nonneg ht.2).trans_lt (hs c hc x hx)))
    have hnorm (z : TangentSpace I y) (hz : z ∈ ball (0 : TangentSpace I y) (2 * r)) :
        ‖z‖ < π / √κ := by
      rw [mem_ball, dist_zero_right] at hz
      rw [lt_div_iff₀ hk, mul_comm]
      exact (mul_lt_mul_of_pos_left hz hk).trans h2κ
    have hhinge := Jung.arccos_modelCos_le_of_hinge hκ hK hU (hexp y) hnorm (hexp c) u hpath
      hwB hwc hvB (hvx.trans hux.symm)
    have hshort : arccos (Jung.modelCos κ w v) < √κ * ‖w‖ := by
      refine hhinge.trans_lt ?_
      rw [hun, hwn]
      exact mul_lt_mul_of_pos_left ((hs c hc x hx).trans_le hcy) hk
    have hlong : √κ * ‖w‖ ≤ π / 2 :=
      (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hwB).le hk.le).trans hrκ
    have hangle : 0 < ⟪w, v⟫_ℝ := by
      refine inner_pos_of_cos_lt_modelCos hκ hlong
        ((mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hvB) hk).trans h2κ) ?_
      have hcos := strictAntiOn_cos ⟨arccos_nonneg _, arccos_le_pi _⟩
        ⟨by positivity, by linarith [pi_pos]⟩ hshort
      have hmodel := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp
        (Jung.modelCos_sq_le_one hκ.le w v))
      rwa [cos_arccos hmodel.1 hmodel.2] at hcos
    filter_upwards [Jung.eventually_dist_riemannianExp_smul_lt (hexp y) hangle] with t ht
    rwa [hvx, hvn] at ht
  obtain ⟨t, ht⟩ := ((eventually_all_finite μ.weights.support.finite_toSet).2 hev).exists
  exact (not_lt_of_ge (hy _)) (karcherFun_lt_of_forall_support_dist_lt ht)

end MetricReconstruction
