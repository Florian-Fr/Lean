module

public import TopComb.LengthSpaces.CurvatureBounds
public import TopComb.RiemannianCurvature.PointwiseRauch
public import TauCeti.Geometry.Manifold.Riemannian.LengthSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
import TopComb.LengthSpaces.AngleBounds
import TopComb.MetricAngles.EuclideanCurves
import TopComb.RiemannianCurvature.CurvatureAtPoint
import TopComb.RiemannianCurvature.HingeComparison
import TopComb.RiemannianMetrics.AnglesOfCurves

/-!
# Sectional curvature and comparison triangles

A Riemannian manifold has sectional curvature at most `κ` if and only if it is, as a length space, a
space of curvature at most `κ` in the sense of comparison triangles, and similarly for the lower
bounds (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 9.1.10 and
Section 6.5). The manifold has any dimension and need not be complete, and `κ` is any real number.

One direction follows from the comparison of hinges in a normal ball around a point `m` of a side
`[x, y]` of a small triangle: the angles at `m` between `[m, z]` and the two parts of the side have
the sum `π`, and they are at most (at least) the comparison angles. For the other direction, the
comparison of angles in a small neighbourhood of `p` gives the comparison of the metrics in
exponential coordinates at `p`, and the expansion of the metric at `p` contains the sectional
curvatures.

## Main results

* `modelDist_le_dist_riemannianExp_of_forall`, `dist_riemannianExp_le_modelDist_of_forall`: small
  hinges under a bound for the sectional curvatures of the points of a normal ball.
* `exists_isCATOn_ball`, `exists_isCBBOn_ball`: triangles in a small ball satisfy the comparison if
  the sectional curvatures near the centre are bounded by `κ`.
* `IsCATOn.sectionalCurvatureLEAt`, `IsCBBOn.sectionalCurvatureGEAt`: the comparison of the
  triangles in a neighbourhood of a point bounds the sectional curvatures at the point.
* `curvatureLE_iff_sectionalCurvatureLE`, `curvatureGE_iff_sectionalCurvatureGE`.
-/

public section

open Bundle CovariantDerivative Filter InnerProductGeometry Metric Set TauCeti TauCeti.Manifold
open TopComb.CurvatureComparison TopComb.LengthSpaces TopComb.MetricCones TopComb.RiemannianMetrics
open scoped ContDiff Manifold InnerProductSpace Topology

noncomputable section

namespace TopComb.RiemannianCurvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {p c m : M} {κ R : ℝ}

/-! ### Hinges under bounds for the sectional curvature -/

/-- Points of a radial geodesic of a normal ball lie in the ball. -/
private theorem riemannianExp_smul_mem_ball (hU : IsNormalDomain I M c (ball 0 R))
    {v : TangentSpace I c} (hv : ‖v‖ < R) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t • v ∈ ball (0 : TangentSpace I c) R ∧ riemannianExp I M c (t • v) ∈ ball c R := by
  have h1 : ‖t • v‖ < R := by
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2.le).trans_lt hv
  refine ⟨mem_ball_zero_iff.2 h1, ?_⟩
  rwa [mem_ball, dist_comm,
    hU.dist_riemannianExp_eq_of_mem_ball subset_rfl (mem_ball_zero_iff.2 h1)]

private theorem sqrt_mul_lt_pi (hR : √κ * R ≤ Real.pi) {a : ℝ} (ha : a < R) : √κ * a < Real.pi := by
  rcases (Real.sqrt_nonneg κ).eq_or_lt with h | h
  · rw [← h, zero_mul]; exact Real.pi_pos
  · exact (mul_lt_mul_of_pos_left ha h).trans_le hR

/-- **Comparison of hinges for curvature at most `κ`.** Let `exp_c` be a diffeomorphism from the
ball of radius `R` onto the ball of radius `R` about `c`, let the sectional curvatures at the points
of this ball be at most `κ`, and let `R ≤ π / √κ` if `κ > 0`. For `‖u‖ + ‖v‖ < R` the distance of
`exp_c u` and `exp_c v` is at least the third side of the triangle in the plane of curvature `κ`
with the sides `‖u‖`, `‖v‖` and the angle of `u` and `v`. -/
theorem modelDist_le_dist_riemannianExp_of_forall (hU : IsNormalDomain I M c (ball 0 R))
    (hR : √κ * R ≤ Real.pi) (hK : ∀ q ∈ ball c R, SectionalCurvatureLEAt I M κ q)
    {u v : TangentSpace I c} (huv : ‖u‖ + ‖v‖ < R) :
    modelDist κ u v ≤ dist (riemannianExp I M c u) (riemannianExp I M c v) :=
  modelDist_le_dist_riemannianExp hU hR (fun _ hx z ↦ modelSq_le_norm_mfderiv_riemannianExp_sq
    (hU.subset_expDomain hx) (sqrt_mul_lt_pi hR (mem_ball_zero_iff.1 hx))
    (fun _ ht ↦ hK _ (riemannianExp_smul_mem_ball hU (mem_ball_zero_iff.1 hx) ht).2) z) huv

/-- **Comparison of hinges for curvature at least `κ`.** Let `exp_c` be a diffeomorphism from the
ball of radius `R` onto the ball of radius `R` about `c`, let the sectional curvatures at the points
of this ball be at least `κ`, and let `R ≤ π / √κ` if `κ > 0`. For `‖u‖ + ‖v‖ < R` the distance of
`exp_c u` and `exp_c v` is at most the third side of the triangle in the plane of curvature `κ` with
the sides `‖u‖`, `‖v‖` and the angle of `u` and `v`. -/
theorem dist_riemannianExp_le_modelDist_of_forall (hU : IsNormalDomain I M c (ball 0 R))
    (hR : √κ * R ≤ Real.pi) (hK : ∀ q ∈ ball c R, SectionalCurvatureGEAt I M κ q)
    {u v : TangentSpace I c} (huv : ‖u‖ + ‖v‖ < R) :
    dist (riemannianExp I M c u) (riemannianExp I M c v) ≤ modelDist κ u v :=
  dist_riemannianExp_le_modelDist hU hR (fun _ hx z ↦ norm_mfderiv_riemannianExp_sq_le_modelSq
    (hU.subset_expDomain hx) (fun _ ht ↦ hU.injective_mfderiv_riemannianExp
      (riemannianExp_smul_mem_ball hU (mem_ball_zero_iff.1 hx) ht).1)
    (fun _ ht ↦ hK _ (riemannianExp_smul_mem_ball hU (mem_ball_zero_iff.1 hx) ht).2) z) huv

/-! ### Points on a side -/

/-- A point of a normal ball in exponential coordinates. -/
theorem exists_riemannianExp_eq_of_dist_lt (hU : IsNormalDomain I M c (ball 0 R)) {x : M}
    (hx : dist c x < R) : ∃ u : TangentSpace I c, ‖u‖ = dist c x ∧ riemannianExp I M c u = x := by
  obtain ⟨u, hu, rfl⟩ := hU.mem_image_riemannianExp_ball subset_rfl hx
  exact ⟨u, (hU.dist_riemannianExp_eq_of_mem_ball subset_rfl hu).symm, rfl⟩

/-- **The directions from a point of a side to the ends of the side are opposite**: if
`exp_m u` and `exp_m v` have the distance `‖u‖ + ‖v‖`, then the angle of `u` and `v` is `π`. -/
theorem angle_eq_pi_of_dist_riemannianExp_eq (hU : IsNormalDomain I M m (ball 0 R))
    {u v : TangentSpace I m} (hu : ‖u‖ < R) (hv : ‖v‖ < R) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (h : dist (riemannianExp I M m u) (riemannianExp I M m v) = ‖u‖ + ‖v‖) :
    angle u v = Real.pi := by
  have hdu := hU.dist_riemannianExp_eq_of_mem_ball subset_rfl (mem_ball_zero_iff.2 hu)
  have hdv := hU.dist_riemannianExp_eq_of_mem_ball subset_rfl (mem_ball_zero_iff.2 hv)
  -- the equality holds also for the vectors `s u` and `s v`
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, s * (‖u‖ + ‖v‖) ≤
      dist (riemannianExp I M m (s • u)) (riemannianExp I M m (s • v)) := fun s hs ↦ by
    have h1 := dist_riemannianExp_smul_riemannianExp_smul hdu.ge hs (right_mem_Icc.2 zero_le_one)
    have h2 := dist_riemannianExp_smul_riemannianExp_smul hdv.ge hs (right_mem_Icc.2 zero_le_one)
    rw [one_smul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.2)] at h1 h2
    have h3 := dist_triangle4 (riemannianExp I M m u) (riemannianExp I M m (s • u))
      (riemannianExp I M m (s • v)) (riemannianExp I M m v)
    rw [h, dist_comm (riemannianExp I M m u), h1, h2] at h3
    linarith
  have hle : ‖u‖ + ‖v‖ ≤ ‖u - v‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hu' := norm_pos_iff.2 hu0
    obtain ⟨r, hr, -, hb⟩ := exists_abs_dist_riemannianExp_sub_le (I := I) m
      (ε := ε / ‖u‖) (by positivity)
    set s := min 1 (r / (2 * (‖u‖ + ‖v‖)))
    have hs0 : 0 < s := by positivity
    have hs1 : s * (‖u‖ + ‖v‖) < r := by
      have h1 : s ≤ r / (2 * (‖u‖ + ‖v‖)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    have hn : ∀ w : TangentSpace I m, ‖s • w‖ = s * ‖w‖ := fun w ↦ by
      rw [norm_smul, Real.norm_of_nonneg hs0.le]
    have h1 := hb (s • u) (mem_ball_zero_iff.2 (by rw [hn]; nlinarith [norm_nonneg v])) (s • v)
      (mem_ball_zero_iff.2 (by rw [hn]; nlinarith [norm_nonneg v]))
    rw [← smul_sub, hn, hn, hn] at h1
    have h2 := (abs_le.1 h1).2
    have h3 : ε / ‖u‖ * min (s * ‖u‖) (s * ‖v‖) ≤ s * ε := by
      calc ε / ‖u‖ * min (s * ‖u‖) (s * ‖v‖) ≤ ε / ‖u‖ * (s * ‖u‖) := by
            gcongr; exact min_le_left _ _
        _ = s * ε := by field_simp
    have h4 := hs s ⟨hs0.le, min_le_left _ _⟩
    refine le_of_mul_le_mul_left (a := s) ?_ hs0
    linarith
  exact (norm_sub_eq_add_norm_iff_angle_eq_pi hu0 hv0).1 (le_antisymm (norm_sub_le u v) hle)

omit [IsRiemannianManifold I M] in
/-- Uniform normal balls for the comparison of the triangles near a point. -/
private theorem exists_radius (κ : ℝ) (p : M) {P : M → Prop} (hP : ∀ᶠ q in 𝓝 p, P q) :
    ∃ r > 0, √κ * r ≤ Real.pi / 2 ∧ (∀ q ∈ ball p (2 * r), P q) ∧
      ∀ q ∈ ball p r, IsNormalDomain I M q (ball 0 r) := by
  obtain ⟨r₁, hr₁, W, hW, h1⟩ := exists_mem_nhds_forall_isNormalDomain_ball (I := I) p
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 (inter_mem hW hP)
  have hs : 0 < √κ + 1 := by positivity
  have hpi := Real.pi_pos
  refine ⟨min (min r₁ (ε / 2)) (Real.pi / 2 / (√κ + 1)), by positivity, ?_, fun q hq ↦ ?_,
    fun q hq ↦ ?_⟩
  · have h3 := min_le_right (min r₁ (ε / 2)) (Real.pi / 2 / (√κ + 1))
    have h4 : 0 < min (min r₁ (ε / 2)) (Real.pi / 2 / (√κ + 1)) := by positivity
    rw [le_div_iff₀ hs] at h3
    linarith
  · refine (h2 (ball_subset_ball ?_ hq)).2
    linarith [(min_le_left (min r₁ (ε / 2)) (Real.pi / 2 / (√κ + 1))).trans (min_le_right _ _)]
  · have h3 : q ∈ W := (h2 (ball_subset_ball (by
      linarith [(min_le_left (min r₁ (ε / 2)) (Real.pi / 2 / (√κ + 1))).trans (min_le_right _ _)])
      hq)).1
    exact (h1 q h3).1.mono
      (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))) isOpen_ball
      (mem_ball_self (by positivity))
      ((convex_ball _ _).starConvex (mem_ball_self (by positivity)))

/-! ### Triangles near a point -/

/-- The triangle in the model space with the vertices `o`, `exp_o u` and `exp_o v`. -/
private theorem isModelTriangle_modelDist {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u v : V} (h : √κ * (‖u‖ + ‖v‖) < Real.pi) :
    IsModelTriangle κ ‖u‖ ‖v‖ (modelDist κ u v) := by
  have hs := Real.sqrt_nonneg κ
  have hu : √κ * ‖u‖ ≤ Real.pi := by nlinarith [norm_nonneg v]
  have hv : √κ * ‖v‖ ≤ Real.pi := by nlinarith [norm_nonneg u]
  have h1 := modelDist_le_add hu hv
  have h2 := abs_le.1 (abs_norm_sub_norm_le_modelDist hu hv)
  exact ⟨by linarith, by linarith, h1, by nlinarith⟩

private theorem compAngle_modelDist {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) (h : √κ * (‖u‖ + ‖v‖) < Real.pi) :
    compAngle κ ‖u‖ ‖v‖ (modelDist κ u v) = angle u v := by
  have hs := Real.sqrt_nonneg κ
  exact compAngle_sideDist (norm_pos_iff.2 hu) (by nlinarith [norm_nonneg v]) (norm_pos_iff.2 hv)
    (by nlinarith [norm_nonneg u]) ⟨angle_nonneg _ _, angle_le_pi _ _⟩

private theorem isModelTriangle_dist_riemannianExp (hU : IsNormalDomain I M c (ball 0 R))
    {u v : TangentSpace I c} (hu : ‖u‖ < R) (hv : ‖v‖ < R) (h : √κ * (‖u‖ + ‖v‖) < Real.pi) :
    IsModelTriangle κ ‖u‖ ‖v‖ (dist (riemannianExp I M c u) (riemannianExp I M c v)) := by
  have hdu := hU.dist_riemannianExp_eq_of_mem_ball subset_rfl (mem_ball_zero_iff.2 hu)
  have hdv := hU.dist_riemannianExp_eq_of_mem_ball subset_rfl (mem_ball_zero_iff.2 hv)
  have h1 := dist_triangle_left (riemannianExp I M c u) (riemannianExp I M c v) c
  have h2 := dist_triangle c (riemannianExp I M c v) (riemannianExp I M c u)
  have h3 := dist_triangle c (riemannianExp I M c u) (riemannianExp I M c v)
  rw [dist_comm (riemannianExp I M c v)] at h2
  rw [hdu, hdv] at h1 h2 h3
  have hs := Real.sqrt_nonneg κ
  exact ⟨by linarith, by linarith, h1, by nlinarith⟩

/-- Two points near `p` are joined by a shortest path. -/
private theorem exists_isGeodesicSegment_of_dist_lt (hU : IsNormalDomain I M c (ball 0 R)) {x : M}
    (hx : dist c x < R) : ∃ γ : ℝ → M, IsGeodesicSegment γ c x := by
  obtain ⟨u, hu, rfl⟩ := exists_riemannianExp_eq_of_dist_lt hU hx
  exact ⟨_, isGeodesicSegment_maximalGeodesic hu.le⟩

/-- The three vectors at a point `m` of the side `[x, y]` of a small triangle `x y z`. -/
private theorem exists_vectors {r : ℝ}
    (hN : ∀ q ∈ ball p r, IsNormalDomain I M q (ball 0 r)) {x y z m : M} (hx : x ∈ ball p (r / 8))
    (hy : y ∈ ball p (r / 8)) (hz : z ∈ ball p (r / 8)) (hm : dist x m + dist m y = dist x y)
    (h1 : 0 < dist x m) (h2 : 0 < dist m y) (h3 : 0 < dist z m) :
    m ∈ ball p r ∧ ∃ u v w : TangentSpace I m, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
      riemannianExp I M m u = x ∧ riemannianExp I M m v = y ∧ riemannianExp I M m w = z ∧
      ‖u‖ = dist x m ∧ ‖v‖ = dist m y ∧ ‖w‖ = dist z m ∧ ‖w‖ + ‖u‖ < r ∧ ‖w‖ + ‖v‖ < r ∧
      angle w u + angle w v = Real.pi := by
  rw [mem_ball] at hx hy hz
  have hxy := dist_triangle_right x y p
  have hmp := dist_triangle m x p
  have hzm := dist_triangle_right z m p
  rw [dist_comm m x] at hmp
  have hmr : m ∈ ball p r := by rw [mem_ball]; linarith
  obtain ⟨u, hu, hu'⟩ := exists_riemannianExp_eq_of_dist_lt (hN m hmr) (x := x)
    (by rw [dist_comm]; linarith)
  obtain ⟨v, hv, hv'⟩ := exists_riemannianExp_eq_of_dist_lt (hN m hmr) (x := y) (by linarith)
  obtain ⟨w, hw, hw'⟩ := exists_riemannianExp_eq_of_dist_lt (hN m hmr) (x := z)
    (by rw [dist_comm]; linarith)
  rw [dist_comm] at hu hw
  have hu0 : u ≠ 0 := norm_pos_iff.1 (hu ▸ h1)
  have hv0 : v ≠ 0 := norm_pos_iff.1 (hv ▸ h2)
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hw ▸ h3)
  refine ⟨hmr, u, v, w, hu0, hv0, hw0, hu', hv', hw', hu, hv, hw, by linarith, by linarith, ?_⟩
  have h4 := angle_eq_pi_of_dist_riemannianExp_eq (hN m hmr) (u := u) (v := v) (by linarith)
    (by linarith) hu0 hv0 (by rw [hu', hv', hu, hv, hm])
  rw [angle_comm w u, angle_comm w v]
  exact angle_add_angle_eq_pi_of_angle_eq_pi w h4

/-- **Curvature at most `κ` near a point implies the comparison of small triangles.** If the
sectional curvatures at the points of a neighbourhood of `p` are at most `κ`, then the triangles
with vertices in a small ball about `p` satisfy the comparison for curvature at most `κ`. -/
theorem exists_isCATOn_ball (hK : ∀ᶠ q in 𝓝 p, SectionalCurvatureLEAt I M κ q) :
    ∃ ρ > 0, IsCATOn κ (ball p ρ) := by
  obtain ⟨r, hr, hrκ, hK', hN⟩ := exists_radius (I := I) κ p hK
  have hpi := Real.pi_pos
  refine ⟨r / 8, by positivity, isCATOn_iff_pi_le.2 ⟨fun x hx y hy _ ↦ ?_,
    fun x hx y hy z hz m hm _ h1 h2 h3 ↦ ?_⟩⟩
  · exact exists_isGeodesicSegment_of_dist_lt (hN x (ball_subset_ball (by linarith) hx))
      (by linarith [dist_triangle_right x y p, mem_ball.1 hx, mem_ball.1 hy])
  obtain ⟨hmr, u, v, w, hu0, hv0, hw0, rfl, rfl, rfl, hu, hv, hw, hwu, hwv, hang⟩ :=
    exists_vectors hN hx hy hz hm h1 h2 h3
  have hKm : ∀ q ∈ ball m r, SectionalCurvatureLEAt I M κ q := fun q hq ↦ hK' q (by
    rw [mem_ball] at hq hmr ⊢; linarith [dist_triangle q m p])
  have key : ∀ t : TangentSpace I m, t ≠ 0 → ‖w‖ + ‖t‖ < r → angle w t ≤
      compAngle κ ‖w‖ ‖t‖ (dist (riemannianExp I M m w) (riemannianExp I M m t)) := by
    intro t ht hwt
    have hs : √κ * (‖w‖ + ‖t‖) < Real.pi := sqrt_mul_lt_pi (by linarith) hwt
    rw [← compAngle_modelDist hw0 ht hs, compAngle_le_compAngle_iff (isModelTriangle_modelDist hs)
      (isModelTriangle_dist_riemannianExp (hN m hmr) (by linarith [norm_nonneg t])
        (by linarith [norm_nonneg w]) hs) (norm_pos_iff.2 hw0) (norm_pos_iff.2 ht)]
    exact modelDist_le_dist_riemannianExp_of_forall (hN m hmr) (by linarith) hKm hwt
  rw [← hu, ← hv, ← hw]
  linarith [key u hu0 hwu, key v hv0 hwv]

/-- **Curvature at least `κ` near a point implies the comparison of small triangles.** If the
sectional curvatures at the points of a neighbourhood of `p` are at least `κ`, then the triangles
with vertices in a small ball about `p` satisfy the comparison for curvature at least `κ`. -/
theorem exists_isCBBOn_ball (hK : ∀ᶠ q in 𝓝 p, SectionalCurvatureGEAt I M κ q) :
    ∃ ρ > 0, IsCBBOn κ (ball p ρ) := by
  obtain ⟨r, hr, hrκ, hK', hN⟩ := exists_radius (I := I) κ p hK
  have hpi := Real.pi_pos
  refine ⟨r / 8, by positivity, isCBBOn_iff_le_pi.2 ⟨fun x hx y hy _ ↦ ?_,
    fun x hx y hy z hz m hm _ h1 h2 h3 ↦ ?_⟩⟩
  · exact exists_isGeodesicSegment_of_dist_lt (hN x (ball_subset_ball (by linarith) hx))
      (by linarith [dist_triangle_right x y p, mem_ball.1 hx, mem_ball.1 hy])
  obtain ⟨hmr, u, v, w, hu0, hv0, hw0, rfl, rfl, rfl, hu, hv, hw, hwu, hwv, hang⟩ :=
    exists_vectors hN hx hy hz hm h1 h2 h3
  have hKm : ∀ q ∈ ball m r, SectionalCurvatureGEAt I M κ q := fun q hq ↦ hK' q (by
    rw [mem_ball] at hq hmr ⊢; linarith [dist_triangle q m p])
  have key : ∀ t : TangentSpace I m, t ≠ 0 → ‖w‖ + ‖t‖ < r →
      compAngle κ ‖w‖ ‖t‖ (dist (riemannianExp I M m w) (riemannianExp I M m t)) ≤ angle w t := by
    intro t ht hwt
    have hs : √κ * (‖w‖ + ‖t‖) < Real.pi := sqrt_mul_lt_pi (by linarith) hwt
    rw [← compAngle_modelDist hw0 ht hs, compAngle_le_compAngle_iff
      (isModelTriangle_dist_riemannianExp (hN m hmr) (by linarith [norm_nonneg t])
        (by linarith [norm_nonneg w]) hs) (isModelTriangle_modelDist hs) (norm_pos_iff.2 hw0)
        (norm_pos_iff.2 ht)]
    exact dist_riemannianExp_le_modelDist_of_forall (hN m hmr) (by linarith) hKm hwt
  rw [← hu, ← hv, ← hw]
  linarith [key u hu0 hwu, key v hv0 hwv]

/-! ### The curvature at a point from small triangles -/

/-- Radial geodesics with unit speed: they are shortest paths, stay in a ball, and form the angle of
their directions. -/
private theorem radial_data (hU : IsNormalDomain I M c (ball 0 R)) {u v : TangentSpace I c}
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu : ‖u‖ < R) :
    (IsShortestOn (fun s : ℝ ↦ riemannianExp I M c (s • ‖u‖⁻¹ • u)) (Icc 0 ‖u‖)) ∧
    MapsTo (fun s : ℝ ↦ riemannianExp I M c (s • ‖u‖⁻¹ • u)) (Icc 0 ‖u‖) (ball c R) ∧
    riemannianExp I M c (‖u‖ • ‖u‖⁻¹ • u) = riemannianExp I M c u ∧
    HasAngle (fun s : ℝ ↦ riemannianExp I M c (s • ‖u‖⁻¹ • u))
      (fun s : ℝ ↦ riemannianExp I M c (s • ‖v‖⁻¹ • v)) (angle u v) := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h1 : ‖(‖u‖⁻¹ • u)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu'.ne']
  have h2 : ‖u‖ • ‖u‖⁻¹ • u = u := smul_inv_smul₀ hu'.ne' u
  have hd : ∀ w : TangentSpace I c, ‖w‖ < R → dist c (riemannianExp I M c w) = ‖w‖ := fun w hw ↦
    hU.dist_riemannianExp_eq_of_mem_ball subset_rfl (mem_ball_zero_iff.2 hw)
  refine ⟨fun s hs t ht ↦ ?_, fun s hs ↦ ?_, by rw [h2], ?_⟩
  · have := dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc (v := ‖u‖⁻¹ • u) (a := ‖u‖)
      (by rw [h2]; exact hd u hu) hs ht
    rw [this, h1, mul_one]
  · have h3 : ‖s • ‖u‖⁻¹ • u‖ < R := by
      rw [norm_smul, h1, mul_one, Real.norm_of_nonneg hs.1]; exact hs.2.trans_lt hu
    rwa [mem_ball, dist_comm, hd _ h3]
  · have h (w : TangentSpace I c) : HasDerivAt (fun t : ℝ ↦ t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have h' (w : TangentSpace I c) : Tendsto (fun t : ℝ ↦ t • w) (𝓝[>] 0) (𝓝 0) := by
      simpa using (h w).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h3 := (hasAngle_riemannianExp_comp_iff (zero_smul ℝ (‖u‖⁻¹ • u))
      (zero_smul ℝ (‖v‖⁻¹ • v)) (h' _) (h' _)).2
      (MetricAngles.hasAngle_of_hasDerivWithinAt (by simp)
        (smul_ne_zero (inv_ne_zero hu'.ne') hu0) (smul_ne_zero (inv_ne_zero hv'.ne') hv0)
        (h (‖u‖⁻¹ • u)).hasDerivWithinAt (h (‖v‖⁻¹ • v)).hasDerivWithinAt)
    rwa [angle_smul_left_of_pos _ _ (inv_pos.2 hu'), angle_smul_right_of_pos _ _ (inv_pos.2 hv')]
      at h3

private theorem perimeter_lt (hU : IsNormalDomain I M c (ball 0 R))
    {u v : TangentSpace I c} (hu : ‖u‖ < R) (hv : ‖v‖ < R) (h : √κ * (‖u‖ + ‖v‖) < Real.pi) :
    √κ * (‖u‖ + dist (riemannianExp I M c u) (riemannianExp I M c v) + ‖v‖) < 2 * Real.pi := by
  have := (isModelTriangle_dist_riemannianExp hU hu hv h).perimeter_lt
  rwa [add_right_comm] at this

/-- In a neighbourhood of `p` with the comparison for curvature at most `κ`, hinges at `p` satisfy
the comparison. -/
private theorem modelDist_le_of_isCATOn {U : Set M} (hU : U ∈ 𝓝 p) (h : IsCATOn κ U) :
    ∃ r > 0, IsNormalDomain I M p (ball 0 r) ∧ √κ * r ≤ Real.pi / 2 ∧
      ∀ u v : TangentSpace I p, ‖u‖ < r → ‖v‖ < r →
        modelDist κ u v ≤ dist (riemannianExp I M p u) (riemannianExp I M p v) := by
  obtain ⟨r, hr, hrκ, hK', hN⟩ := exists_radius (I := I) κ p hU
  have hNp := hN p (mem_ball_self hr)
  have hpi := Real.pi_pos
  have hs := Real.sqrt_nonneg κ
  have hsub : ball p r ⊆ U := (ball_subset_ball (by linarith)).trans hK'
  have hle : ∀ u : TangentSpace I p, ‖u‖ < r → √κ * ‖u‖ ≤ Real.pi := fun u hu ↦ by nlinarith
  have hd : ∀ w : TangentSpace I p, ‖w‖ < r → dist p (riemannianExp I M p w) = ‖w‖ := fun w hw ↦
    hNp.dist_riemannianExp_eq_of_mem_ball subset_rfl (mem_ball_zero_iff.2 hw)
  refine ⟨r, hr, hNp, hrκ, fun u v hu hv ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [modelDist_zero_left (hle v hv), riemannianExp_zero, hd v hv]
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [modelDist_comm, modelDist_zero_left (hle u hu), riemannianExp_zero, dist_comm, hd u hu]
  have hlt : √κ * (‖u‖ + ‖v‖) < Real.pi :=
    sqrt_mul_lt_pi (R := 2 * r) (by linarith) (by linarith)
  obtain ⟨g1, g2, g3, g4⟩ := radial_data hNp hu0 hv0 hu
  obtain ⟨k1, k2, k3, -⟩ := radial_data hNp hv0 hu0 hv
  obtain ⟨θ, hθ, hθ'⟩ := h.exists_hasAngle (norm_pos_iff.2 hu0) (norm_pos_iff.2 hv0) g1 k1
    (by simp) (g2.mono_right hsub) (k2.mono_right hsub)
    (by simp only [g3, k3]; exact perimeter_lt hNp hu hv hlt)
  simp only [g3, k3] at hθ'
  rw [hθ.unique g4, ← compAngle_modelDist hu0 hv0 hlt] at hθ'
  exact (compAngle_le_compAngle_iff (isModelTriangle_modelDist hlt)
    (isModelTriangle_dist_riemannianExp hNp hu hv hlt) (norm_pos_iff.2 hu0)
    (norm_pos_iff.2 hv0)).1 hθ'

/-- In a neighbourhood of `p` with the comparison for curvature at least `κ`, hinges at `p` satisfy
the comparison. -/
private theorem le_modelDist_of_isCBBOn {U : Set M} (hU : U ∈ 𝓝 p) (h : IsCBBOn κ U) :
    ∃ r > 0, IsNormalDomain I M p (ball 0 r) ∧ √κ * r ≤ Real.pi / 2 ∧
      ∀ u v : TangentSpace I p, ‖u‖ < r → ‖v‖ < r →
        dist (riemannianExp I M p u) (riemannianExp I M p v) ≤ modelDist κ u v := by
  obtain ⟨r, hr, hrκ, hK', hN⟩ := exists_radius (I := I) κ p hU
  have hNp := hN p (mem_ball_self hr)
  have hpi := Real.pi_pos
  have hs := Real.sqrt_nonneg κ
  have hsub : ball p r ⊆ U := (ball_subset_ball (by linarith)).trans hK'
  have hle : ∀ u : TangentSpace I p, ‖u‖ < r → √κ * ‖u‖ ≤ Real.pi := fun u hu ↦ by nlinarith
  have hd : ∀ w : TangentSpace I p, ‖w‖ < r → dist p (riemannianExp I M p w) = ‖w‖ := fun w hw ↦
    hNp.dist_riemannianExp_eq_of_mem_ball subset_rfl (mem_ball_zero_iff.2 hw)
  refine ⟨r, hr, hNp, hrκ, fun u v hu hv ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [modelDist_zero_left (hle v hv), riemannianExp_zero, hd v hv]
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [modelDist_comm, modelDist_zero_left (hle u hu), riemannianExp_zero, dist_comm, hd u hu]
  have hlt : √κ * (‖u‖ + ‖v‖) < Real.pi :=
    sqrt_mul_lt_pi (R := 2 * r) (by linarith) (by linarith)
  obtain ⟨g1, g2, g3, g4⟩ := radial_data hNp hu0 hv0 hu
  obtain ⟨k1, k2, k3, -⟩ := radial_data hNp hv0 hu0 hv
  obtain ⟨θ, hθ, hθ'⟩ := h.exists_hasAngle (norm_pos_iff.2 hu0) (norm_pos_iff.2 hv0) g1 k1
    (by simp) (g2.mono_right hsub) (k2.mono_right hsub)
    (by simp only [g3, k3]; exact perimeter_lt hNp hu hv hlt)
  simp only [g3, k3] at hθ'
  rw [hθ.unique g4, ← compAngle_modelDist hu0 hv0 hlt] at hθ'
  exact (compAngle_le_compAngle_iff (isModelTriangle_dist_riemannianExp hNp hu hv hlt)
    (isModelTriangle_modelDist hlt) (norm_pos_iff.2 hu0) (norm_pos_iff.2 hv0)).1 hθ'

/-- **The comparison for curvature at most `κ` near `p` bounds the sectional curvatures at `p`.** -/
theorem _root_.TopComb.LengthSpaces.IsCATOn.sectionalCurvatureLEAt {U : Set M}
    (h : IsCATOn κ U) (hU : U ∈ 𝓝 p) :
    SectionalCurvatureLEAt I M κ p := by
  obtain ⟨r, hr, hN, hrκ, hd⟩ := modelDist_le_of_isCATOn (I := I) hU h
  refine sectionalCurvatureLEAt_of_eventually ?_
  filter_upwards [ball_mem_nhds (0 : TangentSpace I p) hr] with x hx z
  refine modelSq_le_of_eventually_modelDist_le hN hx
    (sqrt_mul_lt_pi (by linarith [Real.pi_pos]) (mem_ball_zero_iff.1 hx)) ?_ z
  filter_upwards [prod_mem_nhds (isOpen_ball.mem_nhds hx) (isOpen_ball.mem_nhds hx)] with q hq
  exact hd _ _ (mem_ball_zero_iff.1 hq.1) (mem_ball_zero_iff.1 hq.2)

/-- **The comparison for curvature at least `κ` near `p` bounds the sectional curvatures at `p`.**
-/
theorem _root_.TopComb.LengthSpaces.IsCBBOn.sectionalCurvatureGEAt {U : Set M}
    (h : IsCBBOn κ U) (hU : U ∈ 𝓝 p) :
    SectionalCurvatureGEAt I M κ p := by
  obtain ⟨r, hr, hN, hrκ, hd⟩ := le_modelDist_of_isCBBOn (I := I) hU h
  refine sectionalCurvatureGEAt_of_eventually ?_
  filter_upwards [ball_mem_nhds (0 : TangentSpace I p) hr] with x hx z
  refine le_modelSq_of_eventually_le_modelDist hN hx
    (sqrt_mul_lt_pi (by linarith [Real.pi_pos]) (mem_ball_zero_iff.1 hx)) ?_ z
  filter_upwards [prod_mem_nhds (isOpen_ball.mem_nhds hx) (isOpen_ball.mem_nhds hx)] with q hq
  exact hd _ _ (mem_ball_zero_iff.1 hq.1) (mem_ball_zero_iff.1 hq.2)

/-! ### The equivalence -/

variable (I M) in
/-- **Sectional curvature at most `κ`** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Theorem 9.1.10): a Riemannian manifold has sectional curvature at most `κ` if and
only if it is a space of curvature at most `κ` in the sense of comparison triangles. -/
theorem curvatureLE_iff_sectionalCurvatureLE (κ : ℝ) :
    CurvatureLE κ M ↔ SectionalCurvatureLE I M κ := by
  refine ⟨fun h p ↦ ?_, fun h ↦ ⟨fun p ↦ ?_⟩⟩
  · obtain ⟨U, hU, hc⟩ := h.exists_isCATOn p
    exact hc.sectionalCurvatureLEAt hU
  · obtain ⟨ρ, hρ, hc⟩ := exists_isCATOn_ball (I := I) (p := p) (Eventually.of_forall h)
    exact ⟨_, ball_mem_nhds p hρ, hc⟩

variable (I M) in
/-- **Sectional curvature at least `κ`** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Theorem 9.1.10): a Riemannian manifold has sectional curvature at least `κ` if and
only if it is a space of curvature at least `κ` in the sense of comparison triangles. -/
theorem curvatureGE_iff_sectionalCurvatureGE (κ : ℝ) :
    CurvatureGE κ M ↔ SectionalCurvatureGE I M κ := by
  refine ⟨fun h p ↦ ?_, fun h ↦ ⟨fun p ↦ ?_⟩⟩
  · obtain ⟨U, hU, hc⟩ := h.exists_isCBBOn p
    exact hc.sectionalCurvatureGEAt hU
  · obtain ⟨ρ, hρ, hc⟩ := exists_isCBBOn_ball (I := I) (p := p) (Eventually.of_forall h)
    exact ⟨_, ball_mem_nhds p hρ, hc⟩

end TopComb.RiemannianCurvature
