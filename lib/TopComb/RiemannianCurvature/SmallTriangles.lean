module

public import TopComb.LengthSpaces.CurvatureBounds
public import TopComb.LengthSpaces.Angles
public import TopComb.MetricCones.ModelTriangle
import TopComb.LengthSpaces.AngleBounds
import TopComb.NormalBalls.AngleInequalities

/-!
# Small hinges and small triangles in spaces of bounded curvature

Consequences of the comparison of triangles in the neighbourhood of a point `p` of a metric space.
If the curvature is at most `κ`, then for two shortest paths of lengths `r`, `s` that form the angle
`θ` the distance of the end points is at least the third side `sideDist κ r s θ` of the triangle in
the plane of curvature `κ`; the angles of a triangle are at most the comparison angles. For
curvature at least `κ` the inequalities are reversed (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Theorem 6.5.6 and Exercise 6.5.7 for surfaces).

A side of a triangle from `a` to `b` is a map `γ` that is a shortest path on `[0, dist a b]` with
`γ 0 = a` and `γ (dist a b) = b`; this is `IsSide γ a b`.

## Main results

* `IsCATOn.sideDist_le_dist`, `IsCBBOn.dist_le_sideDist`: the comparison of hinges.
* `CurvatureLE.exists_mem_nhds_sideDist_le`, `CurvatureGE.exists_mem_nhds_le_sideDist`: all points
  of a small ball are allowed as vertices.
* `CurvatureLE.exists_mem_nhds_angle_sum_le`, `CurvatureGE.exists_mem_nhds_le_angle_sum`: the sum of
  the angles of a small triangle is at most `π` for curvature at most `0`, and at least `π` for
  curvature at least `0`.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.MetricCones
open scoped Topology

namespace TopComb.RiemannianCurvature

variable {X : Type*} [PseudoMetricSpace X] {κ : ℝ} {U : Set X}

/-- The map `γ` is, on the interval `[0, dist a b]`, a shortest path from `a` to `b` that is
parametrized by arc length. -/
structure IsSide (γ : ℝ → X) (a b : X) : Prop where
  /-- The path starts at `a`. -/
  source : γ 0 = a
  /-- The path ends at `b`. -/
  target : γ (dist a b) = b
  /-- The path is a shortest path. -/
  isShortestOn : IsShortestOn γ (Icc 0 (dist a b))

/-- The points of a side between two points of the ball of radius `r / 3` lie in the ball of radius
`r`. -/
theorem IsSide.mapsTo_ball {γ : ℝ → X} {p a b : X} {r : ℝ} (h : IsSide γ a b)
    (ha : a ∈ Metric.ball p (r / 3)) (hb : b ∈ Metric.ball p (r / 3)) :
    MapsTo γ (Icc 0 (dist a b)) (Metric.ball p r) := fun t ht ↦ by
  rw [Metric.mem_ball] at ha hb ⊢
  have h1 := h.isShortestOn.dist_zero ht
  rw [h.source] at h1
  linarith [dist_triangle_left (γ t) p a, dist_triangle_right a b p, ht.2]

/-! ### Hinges -/

/-- **Comparison of hinges for curvature at most `κ`**: if two shortest paths of lengths `a`, `b` in
a set with the comparison of triangles form the angle `θ`, then the distance of their end points is
at least the third side of the triangle in the plane of curvature `κ`. -/
theorem _root_.TopComb.LengthSpaces.IsCATOn.sideDist_le_dist (h : IsCATOn κ U) {γ η : ℝ → X}
    {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hγ : IsShortestOn γ (Icc 0 a))
    (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0) (hγU : MapsTo γ (Icc 0 a) U)
    (hηU : MapsTo η (Icc 0 b) U) (hp : √κ * (a + b) < π) (hθ : HasAngle γ η θ) :
    sideDist κ a b θ ≤ dist (γ a) (η b) := by
  have hs := sqrt_nonneg κ
  have hd1 := hγ.dist_zero (right_mem_Icc.2 ha.le)
  have hd2 := hη.dist_zero (right_mem_Icc.2 hb.le)
  rw [← h0] at hd2
  have h1 := dist_triangle_left (γ a) (η b) (γ 0)
  have h2 := dist_triangle (γ 0) (η b) (γ a)
  have h3 := dist_triangle (γ 0) (γ a) (η b)
  rw [dist_comm (η b)] at h2
  rw [hd1, hd2] at h1 h2 h3
  have hT : IsModelTriangle κ a b (dist (γ a) (η b)) :=
    ⟨by linarith, by linarith, h1, by nlinarith⟩
  obtain ⟨θ', h4, h5⟩ := h.exists_hasAngle ha hb hγ hη h0 hγU hηU (by nlinarith)
  rw [h4.unique hθ] at h5
  have h6 := sideDist_le_sideDist (κ := κ) ha.le (by nlinarith) hb.le (by nlinarith)
    hθ.mem_Icc.1 h5 (compAngle_le_pi _ _ _ _)
  rwa [sideDist_compAngle hT ha hb] at h6

/-- **Comparison of hinges for curvature at least `κ`**: if two shortest paths of lengths `a`, `b`
in a set with the comparison of triangles form the angle `θ`, then the distance of their end points
is at most the third side of the triangle in the plane of curvature `κ`. -/
theorem _root_.TopComb.LengthSpaces.IsCBBOn.dist_le_sideDist (h : IsCBBOn κ U) {γ η : ℝ → X}
    {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hγ : IsShortestOn γ (Icc 0 a))
    (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0) (hγU : MapsTo γ (Icc 0 a) U)
    (hηU : MapsTo η (Icc 0 b) U) (hp : √κ * (a + b) < π) (hθ : HasAngle γ η θ) :
    dist (γ a) (η b) ≤ sideDist κ a b θ := by
  have hs := sqrt_nonneg κ
  have hd1 := hγ.dist_zero (right_mem_Icc.2 ha.le)
  have hd2 := hη.dist_zero (right_mem_Icc.2 hb.le)
  rw [← h0] at hd2
  have h1 := dist_triangle_left (γ a) (η b) (γ 0)
  have h2 := dist_triangle (γ 0) (η b) (γ a)
  have h3 := dist_triangle (γ 0) (γ a) (η b)
  rw [dist_comm (η b)] at h2
  rw [hd1, hd2] at h1 h2 h3
  have hT : IsModelTriangle κ a b (dist (γ a) (η b)) :=
    ⟨by linarith, by linarith, h1, by nlinarith⟩
  obtain ⟨θ', h4, h5⟩ := h.exists_hasAngle ha hb hγ hη h0 hγU hηU (by nlinarith)
  rw [h4.unique hθ] at h5
  have h6 := sideDist_le_sideDist (κ := κ) ha.le (by nlinarith) hb.le (by nlinarith)
    (compAngle_nonneg _ _ _ _) h5 hθ.mem_Icc.2
  rwa [sideDist_compAngle hT ha hb] at h6

/-- In a space of constant curvature `κ` in the large the distance of the end points of a hinge is
the third side of the triangle with this angle. -/
theorem dist_eq_sideDist_of_hasAngle [IsCATSpace κ X] [IsCBBSpace κ X] {γ η : ℝ → X} {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b))
    (h0 : γ 0 = η 0) (hp : √κ * (a + b) < π) (hθ : HasAngle γ η θ) :
    dist (γ a) (η b) = sideDist κ a b θ :=
  le_antisymm
    ((IsCBBSpace.isCBBOn univ).dist_le_sideDist ha hb hγ hη h0 (mapsTo_univ _ _) (mapsTo_univ _ _)
      hp hθ)
    ((IsCATSpace.isCATOn univ).sideDist_le_dist ha hb hγ hη h0 (mapsTo_univ _ _) (mapsTo_univ _ _)
      hp hθ)

/-! ### All small triangles near a point -/

private theorem exists_ball (κ : ℝ) {p : X} (hU : U ∈ 𝓝 p) :
    ∃ r > 0, Metric.ball p r ⊆ U ∧ √κ * (2 * r) ≤ π := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hU
  have hs : 0 < √κ + 1 := by positivity
  refine ⟨min ε (π / 2 / (√κ + 1)), by positivity,
    (Metric.ball_subset_ball (min_le_left _ _)).trans h, ?_⟩
  have h1 := min_le_right ε (π / 2 / (√κ + 1))
  have h2 : 0 < min ε (π / 2 / (√κ + 1)) := by positivity
  rw [le_div_iff₀ hs] at h1
  linarith

private theorem sqrt_mul_add_lt {p a b c : X} {r : ℝ} (hr : √κ * (2 * r) ≤ π)
    (ha : a ∈ Metric.ball p (r / 3)) (hb : b ∈ Metric.ball p (r / 3))
    (hc : c ∈ Metric.ball p (r / 3)) : √κ * (dist c a + dist c b) < π := by
  rw [Metric.mem_ball] at ha hb hc
  have h1 := dist_triangle_right c a p
  have h2 := dist_triangle_right c b p
  rcases (sqrt_nonneg κ).eq_or_lt with h | h
  · rw [← h, zero_mul]; exact pi_pos
  · exact (mul_lt_mul_of_pos_left (by linarith [dist_nonneg (x := a) (y := p)]) h).trans_le hr

/-- **Small hinges for curvature at most `κ`** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Theorem 6.5.6 for surfaces): every point has a neighbourhood such that for `a`,
`b`, `c` in the neighbourhood any two shortest paths from `c` to `a` and `b` form an angle `θ`, and
`dist a b` is at least the third side of the triangle in the plane of curvature `κ` with the angle
`θ` between sides of the lengths `dist c a` and `dist c b`. -/
theorem _root_.TopComb.LengthSpaces.CurvatureLE.exists_mem_nhds_sideDist_le [CurvatureLE κ X]
    (p : X) : ∃ V ∈ 𝓝 p, ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, 0 < dist c a → 0 < dist c b →
      √κ * (dist c a + dist c b) < π ∧ ∀ γ η : ℝ → X, IsSide γ c a → IsSide η c b →
        ∃ θ, HasAngle γ η θ ∧ θ ≤ compAngle κ (dist c a) (dist c b) (dist a b) ∧
          sideDist κ (dist c a) (dist c b) θ ≤ dist a b := by
  obtain ⟨U, hU, h⟩ := CurvatureLE.exists_isCATOn (κ := κ) p
  obtain ⟨r, hr, hrU, hrκ⟩ := exists_ball κ hU
  refine ⟨_, Metric.ball_mem_nhds p (by positivity : 0 < r / 3), fun a ha b hb c hc h1 h2 ↦
    ⟨sqrt_mul_add_lt hrκ ha hb hc, fun γ η hγ hη ↦ ?_⟩⟩
  have hp := sqrt_mul_add_lt hrκ ha hb hc
  have h' := h.mono hrU
  have h0 : γ 0 = η 0 := hγ.source.trans hη.source.symm
  have h3 := dist_triangle_left a b c
  obtain ⟨θ, hθ, hle⟩ := h'.exists_hasAngle h1 h2 hγ.isShortestOn hη.isShortestOn h0
    (hγ.mapsTo_ball hc ha) (hη.mapsTo_ball hc hb)
    (by rw [hγ.target, hη.target]; nlinarith [sqrt_nonneg κ])
  have h4 := h'.sideDist_le_dist h1 h2 hγ.isShortestOn hη.isShortestOn h0
    (hγ.mapsTo_ball hc ha) (hη.mapsTo_ball hc hb) hp hθ
  rw [hγ.target, hη.target] at hle h4
  exact ⟨θ, hθ, hle, h4⟩

/-- **Small hinges for curvature at least `κ`** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Theorem 6.5.6 for surfaces): every point has a neighbourhood such that for
`a`, `b`, `c` in the neighbourhood any two shortest paths from `c` to `a` and `b` form an angle `θ`,
and `dist a b` is at most the third side of the triangle in the plane of curvature `κ` with the
angle `θ` between sides of the lengths `dist c a` and `dist c b`. -/
theorem _root_.TopComb.LengthSpaces.CurvatureGE.exists_mem_nhds_le_sideDist [CurvatureGE κ X]
    (p : X) : ∃ V ∈ 𝓝 p, ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, 0 < dist c a → 0 < dist c b →
      √κ * (dist c a + dist c b) < π ∧ ∀ γ η : ℝ → X, IsSide γ c a → IsSide η c b →
        ∃ θ, HasAngle γ η θ ∧ compAngle κ (dist c a) (dist c b) (dist a b) ≤ θ ∧
          dist a b ≤ sideDist κ (dist c a) (dist c b) θ := by
  obtain ⟨U, hU, h⟩ := CurvatureGE.exists_isCBBOn (κ := κ) p
  obtain ⟨r, hr, hrU, hrκ⟩ := exists_ball κ hU
  refine ⟨_, Metric.ball_mem_nhds p (by positivity : 0 < r / 3), fun a ha b hb c hc h1 h2 ↦
    ⟨sqrt_mul_add_lt hrκ ha hb hc, fun γ η hγ hη ↦ ?_⟩⟩
  have hp := sqrt_mul_add_lt hrκ ha hb hc
  have h' := h.mono hrU
  have h0 : γ 0 = η 0 := hγ.source.trans hη.source.symm
  have h3 := dist_triangle_left a b c
  obtain ⟨θ, hθ, hle⟩ := h'.exists_hasAngle h1 h2 hγ.isShortestOn hη.isShortestOn h0
    (hγ.mapsTo_ball hc ha) (hη.mapsTo_ball hc hb)
    (by rw [hγ.target, hη.target]; nlinarith [sqrt_nonneg κ])
  have h4 := h'.dist_le_sideDist h1 h2 hγ.isShortestOn hη.isShortestOn h0
    (hγ.mapsTo_ball hc ha) (hη.mapsTo_ball hc hb) hp hθ
  rw [hγ.target, hη.target] at hle h4
  exact ⟨θ, hθ, hle, h4⟩

/-! ### The sum of the angles -/

private theorem compAngle_sum {a b c : X} (hab : 0 < dist a b) (hbc : 0 < dist b c)
    (hca : 0 < dist c a) :
    compAngle 0 (dist a b) (dist a c) (dist b c) + compAngle 0 (dist b c) (dist b a) (dist c a) +
      compAngle 0 (dist c a) (dist c b) (dist a b) = π := by
  have hT : IsModelTriangle 0 (dist b c) (dist c a) (dist a b) :=
    ⟨by linarith [dist_triangle_right b c a, dist_comm a b, dist_comm c a],
      by linarith [dist_triangle_right c a b, dist_comm b c],
      by linarith [dist_triangle_right a b c, dist_comm b c, dist_comm c a], by simp [pi_pos]⟩
  have h := NormalBalls.compAngle_zero_sum hT hbc hca hab
  rw [dist_comm a c, dist_comm b a, dist_comm c b, compAngle_comm 0 (dist a b),
    compAngle_comm 0 (dist c a) (dist b c)]
  linarith

/-- **The sum of the angles of a small triangle for curvature at most `0`** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 6.5.7 for surfaces): it is at most `π`. -/
theorem _root_.TopComb.LengthSpaces.CurvatureLE.exists_mem_nhds_angle_sum_le [CurvatureLE 0 X]
    (p : X) : ∃ V ∈ 𝓝 p, ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V,
      0 < dist a b → 0 < dist b c → 0 < dist c a →
      ∀ γab γac γba γbc γca γcb : ℝ → X, IsSide γab a b → IsSide γac a c → IsSide γba b a →
        IsSide γbc b c → IsSide γca c a → IsSide γcb c b →
        upperAngle γab γac + upperAngle γbc γba + upperAngle γca γcb ≤ π := by
  obtain ⟨V, hV, h⟩ := CurvatureLE.exists_mem_nhds_sideDist_le (κ := 0) p
  refine ⟨V, hV, fun a ha b hb c hc hab hbc hca _ _ _ _ _ _ s1 s2 s3 s4 s5 s6 ↦ ?_⟩
  obtain ⟨_, h1, h1', -⟩ := (h b hb c hc a ha hab (by rwa [dist_comm])).2 _ _ s1 s2
  obtain ⟨_, h2, h2', -⟩ := (h c hc a ha b hb hbc (by rwa [dist_comm])).2 _ _ s4 s3
  obtain ⟨_, h3, h3', -⟩ := (h a ha b hb c hc hca (by rwa [dist_comm])).2 _ _ s5 s6
  rw [h1.upperAngle_eq, h2.upperAngle_eq, h3.upperAngle_eq]
  linarith [compAngle_sum hab hbc hca]

/-- **The sum of the angles of a small triangle for curvature at least `0`** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 6.5.7 for surfaces): it is at least `π`. -/
theorem _root_.TopComb.LengthSpaces.CurvatureGE.exists_mem_nhds_le_angle_sum [CurvatureGE 0 X]
    (p : X) : ∃ V ∈ 𝓝 p, ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V,
      0 < dist a b → 0 < dist b c → 0 < dist c a →
      ∀ γab γac γba γbc γca γcb : ℝ → X, IsSide γab a b → IsSide γac a c → IsSide γba b a →
        IsSide γbc b c → IsSide γca c a → IsSide γcb c b →
        π ≤ upperAngle γab γac + upperAngle γbc γba + upperAngle γca γcb := by
  obtain ⟨V, hV, h⟩ := CurvatureGE.exists_mem_nhds_le_sideDist (κ := 0) p
  refine ⟨V, hV, fun a ha b hb c hc hab hbc hca _ _ _ _ _ _ s1 s2 s3 s4 s5 s6 ↦ ?_⟩
  obtain ⟨_, h1, h1', -⟩ := (h b hb c hc a ha hab (by rwa [dist_comm])).2 _ _ s1 s2
  obtain ⟨_, h2, h2', -⟩ := (h c hc a ha b hb hbc (by rwa [dist_comm])).2 _ _ s4 s3
  obtain ⟨_, h3, h3', -⟩ := (h a ha b hb c hc hca (by rwa [dist_comm])).2 _ _ s5 s6
  rw [h1.upperAngle_eq, h2.upperAngle_eq, h3.upperAngle_eq]
  linarith [compAngle_sum hab hbc hca]

end TopComb.RiemannianCurvature
