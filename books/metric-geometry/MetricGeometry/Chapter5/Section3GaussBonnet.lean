module

public import TopComb.HyperbolicPlane.Area
public import TopComb.HyperbolicPlane.CurvatureContinuation
public import TopComb.HyperbolicPlane.Homogeneity
public import TopComb.HyperbolicPlane.PolarCoordinates
public import TopComb.HyperbolicPlane.SphericalPolygons
public import TopComb.HyperbolicPlane.Trigonometry

/-!
# Chapter 5, Section 3: the Gauss–Bonnet formula

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Sections 5.3.4 and 5.3.5,
pp. 172–175. The space `ScaledSpace c X` is `X` with the distances multiplied by `|c|`: for `X = ℍ`
it is the hyperbolic plane of curvature `-1 / c²`, and for the unit sphere `AngSphere E` in a
Euclidean space `E` of dimension three it is the sphere of radius `|c|`, of curvature `1 / c²`. The
area is the two-dimensional Hausdorff measure `μHE[2]`. A `ConvexPolygon n` is a convex hyperbolic
polygon with `n` vertices in the plane or on the ideal boundary; the angle at an ideal vertex is
`0`.
-/

@[expose] public section

open Set MeasureTheory Module TauCeti TauCeti.UpperHalfPlane TopComb TopComb.HyperbolicPlane
  TopComb.Discontinuity TopComb.LengthSpaces TopComb.MetricConvergence
open _root_.UpperHalfPlane (interiorAngle interiorAngle_def triangle)
open scoped UpperHalfPlane MatrixGroups ENNReal

noncomputable section

namespace MetricGeometry

/-! ### The Gauss–Bonnet formula -/

/-- **Theorem 5.3.32** (p. 172), the hyperbolic plane of curvature `k = -1 / c²`: for a triangle
with three vertices that do not lie on one line, `∠a + ∠b + ∠c - π = k · Area(T)`. -/
theorem theorem_5_3_32_hyperbolic {c : ℝ} [NeZero c] {A B C : ℍ} (hAB : A ≠ B)
    (hC : C ∉ range (geodesicLine (geodesicBetween A B))) :
    interiorAngle A B C + interiorAngle B C A + interiorAngle C A B - Real.pi =
      -1 / c ^ 2 * (μHE[2] (toScaled c '' triangle A B C)).toReal :=
  (gaussBonnet_triangle hAB hC).symm

/-- **Theorem 5.3.32** (p. 172), the hyperbolic plane of curvature `k = -1 / c²`, where vertices on
the ideal boundary are admitted: `∠a + ∠b + ∠c - π = k · Area(T)`. -/
theorem theorem_5_3_32_ideal {c : ℝ} [NeZero c] (T : ConvexPolygon 3) :
    T.interiorAngle 0 + T.interiorAngle 1 + T.interiorAngle 2 - Real.pi =
      -1 / c ^ 2 * (μHE[2] (toScaled c '' T.carrier)).toReal := by
  rw [gaussBonnet_convexPolygon T, Fin.sum_univ_three]
  norm_num

/-- **Theorem 5.3.32** (p. 172), the sphere of curvature `k = 1 / c²`: for a triangle whose vertices
do not lie on one great circle, `∠a + ∠b + ∠c - π = k · Area(T)`. -/
theorem theorem_5_3_32_spherical {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} [NeZero c] (hE : finrank ℝ E = 3) {u v w : AngSphere E}
    (h : LinearIndependent ℝ ![(u : E), (v : E), (w : E)]) :
    sphericalAngle (u : E) v w + sphericalAngle (v : E) w u + sphericalAngle (w : E) u v -
        Real.pi = 1 / c ^ 2 * (μHE[2] (toScaled c '' sphericalTriangle u v w)).toReal := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  borelize E
  exact (gaussBonnet_sphericalTriangle hE h).symm

/-- The angles in Theorem 5.3.32 (p. 172), the hyperbolic plane: `interiorAngle A B C` is the angle,
as the limit of comparison angles, between the shortest paths from `A` to `B` and to `C`. -/
theorem theorem_5_3_32_angle_hyperbolic (A B C : ℍ) :
    HasAngle (geodesicLine (geodesicBetween A B)) (geodesicLine (geodesicBetween A C))
      (interiorAngle A B C) := by
  rw [interiorAngle_def]
  exact hasAngle_geodesicLine (by
    rw [geodesicLine_geodesicBetween_zero, geodesicLine_geodesicBetween_zero])

/-- The angles in Theorem 5.3.32 (p. 172), the unit sphere: `sphericalAngle u v w` is the angle at
`u` in the spherical law of cosines. -/
theorem theorem_5_3_32_angle_spherical {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v w : AngSphere E) :
    Real.cos (dist v w) = Real.cos (dist u v) * Real.cos (dist u w) +
      Real.sin (dist u v) * Real.sin (dist u w) * Real.cos (sphericalAngle (u : E) v w) :=
  cos_dist_eq_of_sphericalAngle u v w

/-- **Exercise 5.3.33** (p. 173), hyperbolic polygons: for a convex polygon with `n` vertices, which
may lie on the ideal boundary, the sum of the angles minus `(n - 2) π` is `k · Area`. -/
theorem exercise_5_3_33_hyperbolic {c : ℝ} [NeZero c] {n : ℕ} [NeZero n] (P : ConvexPolygon n) :
    ∑ i, P.interiorAngle i - (n - 2) * Real.pi =
      -1 / c ^ 2 * (μHE[2] (toScaled c '' P.carrier)).toReal :=
  (gaussBonnet_convexPolygon P).symm

/-- **Exercise 5.3.33** (p. 173), spherical polygons: for a convex polygon with the vertices `p i`,
`i = 0, …, n - 1`, on the sphere, the sum of the angles minus `(n - 2) π` is `k · Area`. The
vertices are in counterclockwise order for the orientation given by the alternating form `ω`, that
is, every vertex off a side lies strictly to the left of the side. -/
theorem exercise_5_3_33_spherical {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} [NeZero c] (hE : finrank ℝ E = 3) (ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ) {n : ℕ} [NeZero n]
    {p : Fin n → AngSphere E} (hn : 3 ≤ n)
    (hp : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < ω ![(p i : E), (p (i + 1) : E), (p j : E)]) :
    ∑ i, sphericalAngle (p i : E) (p (i - 1)) (p (i + 1)) - (n - 2) * Real.pi =
      1 / c ^ 2 * (μHE[2] (toScaled c ''
        {x : AngSphere E | ∀ i, 0 ≤ ω ![(p i : E), (p (i + 1) : E), (x : E)]})).toReal :=
  (IsConvexSphericalPolygon.gaussBonnet hE ⟨hn, hp⟩).symm

private theorem euclideanHausdorffMeasure_image_toScaled_one (s : Set ℍ) :
    μHE[2] (toScaled 1 '' s) = μHE[2] s := by
  rw [euclideanHausdorffMeasure_image_toScaled]
  simp

/-- **Exercise 5.3.34** (p. 174): the area of a hyperbolic triangle is at most `π`. Equality holds
exactly if all three vertices lie on the ideal boundary. -/
theorem exercise_5_3_34 (T : ConvexPolygon 3) :
    μHE[2] T.carrier ≤ ENNReal.ofReal Real.pi ∧
      (μHE[2] T.carrier = ENNReal.ofReal Real.pi ↔ ∀ i, (T.vertex i).isRight) := by
  have h1 := area_convexPolygon_three_le (c := 1) T
  have h2 := area_convexPolygon_three_eq_iff (c := 1) T
  rw [euclideanHausdorffMeasure_image_toScaled_one, one_pow, one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- **Exercise 5.3.34** (p. 174) for triangles with vertices in the hyperbolic plane: the area is
less than `π`. -/
theorem exercise_5_3_34_triangle {A B C : ℍ} (hAB : A ≠ B)
    (hC : C ∉ range (geodesicLine (geodesicBetween A B))) :
    μHE[2] (triangle A B C) < ENNReal.ofReal Real.pi := by
  have h := area_triangle_lt (c := 1) hAB hC
  rwa [euclideanHausdorffMeasure_image_toScaled_one, one_pow, one_mul] at h

/-- **Remark 5.3.35** (p. 174), the metric coefficient in polar coordinates: with the factor
`1 / √k` the coefficient `G(r)` is `curvatureSine k r ^ 2`. This is `(sin(√k r) / √k)²` for `k > 0`,
`r²` for `k = 0` and `(sinh(√(-k) r) / √(-k))²` for `k < 0`, and it is an analytic function
of `k` on the real line. -/
theorem remark_5_3_35_coefficient (r : ℝ) :
    (∀ k > 0, curvatureSine k r ^ 2 = (Real.sin (√k * r) / √k) ^ 2) ∧
      curvatureSine 0 r ^ 2 = r ^ 2 ∧
      (∀ k < 0, curvatureSine k r ^ 2 = (Real.sinh (√(-k) * r) / √(-k)) ^ 2) ∧
      AnalyticOnNhd ℝ (fun k ↦ curvatureSine k r ^ 2) univ :=
  ⟨fun k hk ↦ by rw [curvatureSine_of_pos hk], by rw [curvatureSine_zero_left],
    fun k hk ↦ by rw [curvatureSine_of_neg hk], (analyticOnNhd_curvatureSine r).pow 2⟩

/-- **Remark 5.3.35** (p. 174), the principle: two analytic functions of the curvature that are
equal for all positive values are equal for all values. -/
theorem remark_5_3_35 {f g : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ)
    (h : ∀ k > 0, f k = g k) (k : ℝ) : f k = g k :=
  congrFun (eq_of_forall_pos_eq hf hg h) k

/-! ### Growth of balls -/

/-- Growth of balls (p. 174): a circle of radius `r` in the hyperbolic plane has the length
`π(eʳ - e⁻ʳ)`. -/
theorem section_5_3_5_length_circle {r : ℝ} (hr : 0 ≤ r) :
    eVariationOn (fun ρ ↦ geodesicPolar r ρ) (Icc 0 (2 * Real.pi)) =
      ENNReal.ofReal (Real.pi * (Real.exp r - Real.exp (-r))) := by
  rw [eVariationOn_circle hr, Real.sinh_eq]
  congr 1
  ring

/-- Growth of balls (p. 174): a ball of radius `r` in the hyperbolic plane has the area
`π(eʳ + e⁻ʳ - 2)`. -/
theorem section_5_3_5_area_ball (z : ℍ) {r : ℝ} (hr : 0 ≤ r) :
    μHE[2] (Metric.ball z r) =
      ENNReal.ofReal (Real.pi * (Real.exp r + Real.exp (-r) - 2)) := by
  rw [← volume_eq_euclideanHausdorffMeasure, volume_ball_upperHalfPlane z hr, Real.cosh_eq]
  congr 1
  ring

/-- Growth of balls (p. 174): the annulus between the concentric circles of the radii `r` and
`r + 1` has a larger area than the ball of radius `r`. -/
theorem section_5_3_5_annulus (z : ℍ) {r : ℝ} (hr : 0 ≤ r) :
    μHE[2] (Metric.ball z r) < μHE[2] (Metric.ball z (r + 1) \ Metric.ball z r) := by
  have h1 : μHE[2] (Metric.ball z r) ≠ ∞ := by
    rw [section_5_3_5_area_ball z hr]
    exact ENNReal.ofReal_ne_top
  rw [measure_sdiff (Metric.ball_subset_ball (by linarith))
      Metric.isOpen_ball.measurableSet.nullMeasurableSet h1,
    section_5_3_5_area_ball z hr, section_5_3_5_area_ball z (by linarith : 0 ≤ r + 1)]
  have h2 : 1 ≤ Real.exp r := Real.one_le_exp hr
  have h3 : 1 + 1 < Real.exp 1 := Real.add_one_lt_exp one_ne_zero
  have h4 : 0 < Real.exp (-(r + 1)) := Real.exp_pos _
  have h5 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h6 : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add]; simp
  have h7 : 0 ≤ Real.exp r + Real.exp (-r) - 2 := by
    nlinarith [sq_nonneg (Real.exp r - 1), Real.exp_pos (-r)]
  have h8 : 0 < (Real.exp (r + 1) + Real.exp (-(r + 1)) - 2 -
      (Real.exp r + Real.exp (-r) - 2)) - (Real.exp r + Real.exp (-r) - 2) := by
    rw [Real.exp_add r 1]
    nlinarith [mul_pos (Real.exp_pos r) (sub_pos.2 h3)]
  rw [← ENNReal.ofReal_sub _ (mul_nonneg Real.pi_pos.le h7), ← mul_sub]
  exact ENNReal.ofReal_lt_ofReal_iff'.2
    ⟨mul_lt_mul_of_pos_left (by linarith) Real.pi_pos, mul_pos Real.pi_pos (by linarith)⟩

/-! ### Congruence by three angles -/

private theorem notMem_range_rotate {A B C : ℍ} (hAB : A ≠ B)
    (hC : C ∉ range (geodesicLine (geodesicBetween A B))) :
    B ≠ C ∧ A ∉ range (geodesicLine (geodesicBetween B C)) := by
  have hAC : A ≠ C := by
    rintro rfl
    exact hC ⟨0, geodesicLine_geodesicBetween_zero A B⟩
  have hBC : B ≠ C := by
    rintro rfl
    exact hC ⟨dist A B, geodesicLine_geodesicBetween_dist A B⟩
  refine ⟨hBC, fun h ↦ ?_⟩
  have h1 := sin_interiorAngle_mul_sinh hAB C
  rw [(sin_interiorAngle_eq_zero_iff hAB.symm).2 h, zero_mul] at h1
  exact (mul_pos (sin_interiorAngle_pos hAC hC) (Real.sinh_pos_iff.2 (dist_pos.2 hAC))).ne' h1

/-- Congruence of triangles by three angles (p. 175): for two hyperbolic triangles with equal
angles there is a motion that maps the first to the second. -/
theorem section_5_3_5_congruence {A B C A' B' C' : ℍ} (hAB : A ≠ B)
    (hC : C ∉ range (geodesicLine (geodesicBetween A B))) (hAB' : A' ≠ B')
    (hC' : C' ∉ range (geodesicLine (geodesicBetween A' B')))
    (hα : interiorAngle A B C = interiorAngle A' B' C')
    (hβ : interiorAngle B C A = interiorAngle B' C' A')
    (hγ : interiorAngle C A B = interiorAngle C' A' B') :
    ∃ F : ℍ ≃ᵢ ℍ, F A = A' ∧ F B = B' ∧ F C = C' := by
  obtain ⟨hBC, hA⟩ := notMem_range_rotate hAB hC
  obtain ⟨hCA, hB⟩ := notMem_range_rotate hBC hA
  obtain ⟨hBC', hA'⟩ := notMem_range_rotate hAB' hC'
  obtain ⟨hCA', -⟩ := notMem_range_rotate hBC' hA'
  exact exists_isometryEquiv_triangle
    (dist_eq_of_interiorAngle_eq hAB hC hAB' hBC' hCA' hα hβ hγ)
    (dist_eq_of_interiorAngle_eq hBC hA hBC' hCA' hAB' hβ hγ hα)
    (dist_eq_of_interiorAngle_eq hCA hB hCA' hAB' hBC' hγ hα hβ)

end MetricGeometry
