module

public import MetricGeometry.Chapter4.Section1ModelExamples
public import MetricGeometry.Chapter4.Section6CurvatureDefinitions
public import TopComb.ComparisonTriangles.Euclidean

/-!
# Chapter 4, Section 1: the definitions of nonpositive and nonnegative curvature

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, pp. 103–109: 4.1.1, 4.1.2, 4.1.8,
4.1.9, 4.1.11, 4.1.15.

The space `X` has a strictly intrinsic metric (`IsGeodesicSpace X`), as in the whole chapter. A
shortest path parametrized by arc length is a curve with `IsShortestOn γ (Icc 0 T)`, a side of a
triangle is a geodesic segment on `[0, 1]`. The Euclidean plane is `EuclideanSpace ℝ (Fin 2)`. The
statements say that the definitions of the book are equivalent to `CurvatureLE 0 X` and
`CurvatureGE 0 X`.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.ModelSpaces
  TopComb.NormalBalls TopComb.ComparisonTriangles
open scoped Topology EuclideanGeometry

namespace MetricGeometry

variable {X : Type*} [MetricSpace X]

/-- The Euclidean plane. -/
local notation "𝔼²" => EuclideanSpace ℝ (Fin 2)

/-! ### Comparison triangles -/

/-- **Definition 4.1.8** (p. 107): every triangle has a comparison triangle in the Euclidean plane,
and it is unique up to a rigid motion. Only the distances of the vertices matter. -/
theorem definition_4_1_8 (a b c : X) :
    (∃ a' b' c' : 𝔼², dist a' b' = dist a b ∧ dist b' c' = dist b c ∧ dist a' c' = dist a c) ∧
      ∀ a₁ b₁ c₁ a₂ b₂ c₂ : 𝔼², dist a₁ b₁ = dist a b → dist b₁ c₁ = dist b c →
        dist a₁ c₁ = dist a c → dist a₂ b₂ = dist a b → dist b₂ c₂ = dist b c →
        dist a₂ c₂ = dist a c → ∃ F : 𝔼² ≃ᵢ 𝔼², F a₁ = a₂ ∧ F b₁ = b₂ ∧ F c₁ = c₂ := by
  refine ⟨?_, fun a₁ b₁ c₁ a₂ b₂ c₂ h1 h2 h3 h4 h5 h6 => exists_isometryEquiv_triangle
    isFullyHomogeneous_innerProductSpace (h1.trans h4.symm) (h2.trans h5.symm) (h3.trans h6.symm)⟩
  obtain ⟨a', b', c', h1, h2, h3⟩ := hasModelTriangles_euclideanPlane (dist a b) (dist a c)
    (dist b c) (.of_nonpos le_rfl (by linarith [dist_triangle a c b, dist_comm c b])
      (by linarith [dist_triangle a b c]) (by linarith [dist_triangle b a c, dist_comm b a]))
  exact ⟨a', b', c', h1, h3, h2⟩

/-! ### The distance condition -/

/-- **Definition 4.1.1** (p. 103): for a shortest path `γ : [0, T] → X` and a point `p` there are a
segment `[a, b]` of length `T` and a point `p'` in the Euclidean plane with `|p'a| = d(p, γ 0)` and
`|p'b| = d(p, γ T)`. The comparison function `g₀ t = |p' γ₀(t)|`, where `γ₀` is the segment
parametrized by arc length, does not depend on the choice; its square is given by the formula. -/
theorem definition_4_1_1 {γ : ℝ → X} {T : ℝ} (hT : 0 < T) (hγ : IsShortestOn γ (Icc 0 T)) (p : X) :
    (∃ p' a b : 𝔼², dist a b = T ∧ dist p' a = dist p (γ 0) ∧ dist p' b = dist p (γ T)) ∧
      ∀ p' a b : 𝔼², dist a b = T → dist p' a = dist p (γ 0) → dist p' b = dist p (γ T) →
        (∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
          dist (AffineMap.lineMap a b (s / T) : 𝔼²) (AffineMap.lineMap a b (t / T)) = |s - t|) ∧
        ∀ t ∈ Icc 0 T, dist p' (AffineMap.lineMap a b (t / T)) ^ 2 =
          (1 - t / T) * dist p (γ 0) ^ 2 + t / T * dist p (γ T) ^ 2 - t * (T - t) := by
  constructor
  · obtain ⟨p', a, b, h1, h2, h3⟩ := (definition_4_1_8 p (γ 0) (γ T)).1
    exact ⟨p', a, b, by rw [h2, hγ.dist_zero ⟨hT.le, le_rfl⟩], h1, h3⟩
  · intro p' a b h1 h2 h3
    refine ⟨fun s _ t _ => ?_, fun t ht => ?_⟩
    · rw [dist_lineMap_lineMap, h1, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hT,
        div_mul_cancel₀ _ hT.ne']
    · have ht' : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
      have e1 : dist a (AffineMap.lineMap a b (t / T)) = t / T * dist a b := by
        rw [dist_left_lineMap, norm_of_nonneg ht'.1]
      have e2 : dist (AffineMap.lineMap a b (t / T)) b = (1 - t / T) * dist a b := by
        rw [dist_lineMap_right, norm_of_nonneg (sub_nonneg.2 ht'.2)]
      rw [dist_eq_cevianDist_euclidean (x := a) (y := b) (by rw [e1, e2]; ring), e1, e2,
        cevianDist_zero_left_sq ht' (by linarith [dist_triangle p' b a, dist_comm b a])
          (by linarith [dist_triangle a p' b, dist_comm a p']) (dist_triangle p' a b), h1, h2, h3]
      field_simp

/-- **Definition 4.1.2** (p. 103), the distance condition: `X` is nonpositively (nonnegatively)
curved if and only if every point has a neighbourhood `U` such that for every point `p` and every
shortest path `γ : [0, T] → X` in `U` the comparison function `g₀` of `g t = d(p, γ t)` satisfies
`g₀ ≥ g` (`g₀ ≤ g`). -/
theorem definition_4_1_2 [IsGeodesicSpace X] :
    (CurvatureLE 0 X ↔ ∀ q : X, ∃ U ∈ 𝓝 q, ∀ p ∈ U, ∀ (γ : ℝ → X) (T : ℝ), 0 < T →
      IsShortestOn γ (Icc 0 T) → MapsTo γ (Icc 0 T) U → ∀ p' a b : 𝔼², dist a b = T →
      dist p' a = dist p (γ 0) → dist p' b = dist p (γ T) →
      ∀ t ∈ Icc 0 T, dist p (γ t) ≤ dist p' (AffineMap.lineMap a b (t / T))) ∧
    (CurvatureGE 0 X ↔ ∀ q : X, ∃ U ∈ 𝓝 q, ∀ p ∈ U, ∀ (γ : ℝ → X) (T : ℝ), 0 < T →
      IsShortestOn γ (Icc 0 T) → MapsTo γ (Icc 0 T) U → ∀ p' a b : 𝔼², dist a b = T →
      dist p' a = dist p (γ 0) → dist p' b = dist p (γ T) →
      ∀ t ∈ Icc 0 T, dist p' (AffineMap.lineMap a b (t / T)) ≤ dist p (γ t)) := by
  have hI {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) : t / T ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
  have hJ {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc (0 : ℝ) 1) : t * T ∈ Icc 0 T :=
    ⟨mul_nonneg ht.1 hT.le, mul_le_of_le_one_left hT.le ht.2⟩
  constructor
  · rw [exercise_4_1_10.out 3 1 rfl rfl]
    refine forall_congr' fun q => exists_congr fun U => and_congr_right fun hU =>
      forall₂_congr fun p hp => ⟨fun H γ T hT hγ m p' a b h1 h2 h3 t ht => ?_,
        fun H a b γ hγ m p' a' b' h1 h2 h3 t ht => ?_⟩
    · have := H _ _ _ (hγ.isGeodesicSegment hT.le) (fun t ht => m (hJ hT ht)) p' a b
        (by rw [h1, hγ.dist_zero ⟨hT.le, le_rfl⟩]) h2 h3 (t / T) (hI hT ht)
      rwa [div_mul_cancel₀ _ hT.ne'] at this
    · rcases (dist_nonneg (x := a) (y := b)).eq_or_lt with h0 | h0
      · obtain rfl : a = b := dist_eq_zero.1 h0.symm
        obtain rfl : a' = b' := dist_eq_zero.1 (h1.trans h0.symm)
        have : γ t = a := by
          rw [← dist_eq_zero, dist_comm, hγ.dist_source_apply ht, dist_self, mul_zero]
        rw [AffineMap.lineMap_same_apply, this, h2]
      · have hs := H _ _ h0 hγ.isShortestOn (fun t ht => m (hI h0 ht)) p' a' b' h1
          (by rw [zero_div, hγ.source, h2]) (by rw [div_self h0.ne', hγ.target, h3]) _ (hJ h0 ht)
        rwa [mul_div_cancel_right₀ _ h0.ne'] at hs
  · rw [exercise_4_1_10_nonneg.out 3 1 rfl rfl]
    refine forall_congr' fun q => exists_congr fun U => and_congr_right fun hU =>
      forall₂_congr fun p hp => ⟨fun H γ T hT hγ m p' a b h1 h2 h3 t ht => ?_,
        fun H a b γ hγ m p' a' b' h1 h2 h3 t ht => ?_⟩
    · have := H _ _ _ (hγ.isGeodesicSegment hT.le) (fun t ht => m (hJ hT ht)) p' a b
        (by rw [h1, hγ.dist_zero ⟨hT.le, le_rfl⟩]) h2 h3 (t / T) (hI hT ht)
      rwa [div_mul_cancel₀ _ hT.ne'] at this
    · rcases (dist_nonneg (x := a) (y := b)).eq_or_lt with h0 | h0
      · obtain rfl : a = b := dist_eq_zero.1 h0.symm
        obtain rfl : a' = b' := dist_eq_zero.1 (h1.trans h0.symm)
        have : γ t = a := by
          rw [← dist_eq_zero, dist_comm, hγ.dist_source_apply ht, dist_self, mul_zero]
        rw [AffineMap.lineMap_same_apply, this, h2]
      · have hs := H _ _ h0 hγ.isShortestOn (fun t ht => m (hI h0 ht)) p' a' b' h1
          (by rw [zero_div, hγ.source, h2]) (by rw [div_self h0.ne', hγ.target, h3]) _ (hJ h0 ht)
        rwa [mul_div_cancel_right₀ _ h0.ne'] at hs

/-! ### The triangle condition -/

/-- **Definition 4.1.9** (p. 107), the triangle condition: `X` has nonpositive (nonnegative)
curvature if and only if every point has a neighbourhood `U` such that for all triangles `abc` in
`U` and all points `d` in `[ac]` one has `|db| ≤ |d'b'|` (`|db| ≥ |d'b'|`), where `a'b'c'` is a
comparison triangle and `d'` is the point of `[a'c']` with `|a'd'| = |ad|`. -/
theorem definition_4_1_9 [IsGeodesicSpace X] :
    (CurvatureLE 0 X ↔ ∀ q : X, ∃ U ∈ 𝓝 q, ∀ (a b c : X) (γ₁ γ₂ γ₃ : ℝ → X),
      IsGeodesicSegment γ₁ a c → IsGeodesicSegment γ₂ c b → IsGeodesicSegment γ₃ b a →
      MapsTo γ₁ (Icc 0 1) U → MapsTo γ₂ (Icc 0 1) U → MapsTo γ₃ (Icc 0 1) U →
      ∀ a' b' c' : 𝔼², dist a' b' = dist a b → dist b' c' = dist b c → dist a' c' = dist a c →
      ∀ d ∈ γ₁ '' Icc 0 1, ∀ d' ∈ segment ℝ a' c', dist a' d' = dist a d →
        dist d b ≤ dist d' b') ∧
    (CurvatureGE 0 X ↔ ∀ q : X, ∃ U ∈ 𝓝 q, ∀ (a b c : X) (γ₁ γ₂ γ₃ : ℝ → X),
      IsGeodesicSegment γ₁ a c → IsGeodesicSegment γ₂ c b → IsGeodesicSegment γ₃ b a →
      MapsTo γ₁ (Icc 0 1) U → MapsTo γ₂ (Icc 0 1) U → MapsTo γ₃ (Icc 0 1) U →
      ∀ a' b' c' : 𝔼², dist a' b' = dist a b → dist b' c' = dist b c → dist a' c' = dist a c →
      ∀ d ∈ γ₁ '' Icc 0 1, ∀ d' ∈ segment ℝ a' c', dist a' d' = dist a d →
        dist d' b' ≤ dist d b) :=
  ⟨exercise_4_1_10.out 3 2 rfl rfl, exercise_4_1_10_nonneg.out 3 2 rfl rfl⟩

/-! ### Midpoints -/

/-- A geodesic segment restricted to a subinterval. -/
private theorem isGeodesicSegment_sub {γ : ℝ → X} {x y : X} (h : IsGeodesicSegment γ x y)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    IsGeodesicSegment (fun s => γ (u + s * (v - u))) (γ u) (γ v) := by
  have hI {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : u + s * (v - u) ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  refine ⟨by simp, by simp, fun s hs t ht => ?_⟩
  rw [h.dist_eq _ (hI hs) _ (hI ht), h.dist_eq u ⟨hu, huv.trans hv⟩ v ⟨hu.trans huv, hv⟩,
    ← mul_assoc, abs_sub_comm u v, ← abs_mul]
  congr 2; ring

/-- Shortest paths between points of a ball stay in the ball with the double radius. -/
private theorem mapsTo_double_ball {q x y : X} {r : ℝ} (hx : x ∈ Metric.ball q r)
    (hy : y ∈ Metric.ball q r) {γ : ℝ → X} (h : IsGeodesicSegment γ x y) :
    MapsTo γ (Icc 0 1) (Metric.ball q (2 * r)) := fun t ht => by
  rw [Metric.mem_ball] at *
  have h1 := h.dist_add_dist ht
  linarith [dist_triangle (γ t) x q, dist_triangle (γ t) y q, dist_triangle_right x y q,
    dist_comm x (γ t)]

/-- The distance from a vertex to the midpoint of the opposite side in the plane. -/
private theorem dist_midpoint_sq (a b c : 𝔼²) : dist (midpoint ℝ a c) b ^ 2 =
    (dist a b ^ 2 + dist b c ^ 2) / 2 - dist a c ^ 2 / 4 := by
  have := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq b a c
  rw [dist_comm b a, dist_comm b (midpoint ℝ a c)] at this
  linarith

private theorem midpoint_facts {q : X} {U : Set X} (hU : U ∈ 𝓝 q) [IsGeodesicSpace X] :
    ∃ V ∈ 𝓝 q, ∀ (x y z : X) (γ : ℝ → X), IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) V → z ∈ V →
      ∀ t ∈ Ioo (0 : ℝ) 1, ∃ δ > 0, δ ≤ t ∧ t + δ ≤ 1 ∧ ∃ (σ γ₂ γ₃ : ℝ → X) (a' b' c' : 𝔼²),
        IsGeodesicSegment σ (γ (t - δ)) (γ (t + δ)) ∧ IsGeodesicSegment γ₂ (γ (t + δ)) z ∧
        IsGeodesicSegment γ₃ z (γ (t - δ)) ∧ MapsTo σ (Icc 0 1) U ∧ MapsTo γ₂ (Icc 0 1) U ∧
        MapsTo γ₃ (Icc 0 1) U ∧ dist a' b' = dist (γ (t - δ)) z ∧ dist b' c' = dist z (γ (t + δ)) ∧
        dist a' c' = dist (γ (t - δ)) (γ (t + δ)) ∧ σ (1 / 2) = γ t ∧
        dist (midpoint ℝ a' c') b' ^ 2 = (dist z (γ (t - δ)) ^ 2 + dist z (γ (t + δ)) ^ 2) / 2 -
          (δ * dist x y) ^ 2 := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨Metric.ball q (r / 2), Metric.ball_mem_nhds _ (half_pos hr),
    fun x y z γ hγ m hz t ht => ⟨min t (1 - t), lt_min ht.1 (sub_pos.2 ht.2), min_le_left _ _,
      by linarith [min_le_right t (1 - t)], ?_⟩⟩
  have hδ := lt_min ht.1 (sub_pos.2 ht.2)
  have h1 := min_le_left t (1 - t)
  have h2 := min_le_right t (1 - t)
  set δ := min t (1 - t)
  have m1 : t - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
  have m2 : t + δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
  obtain ⟨γ₂, e2⟩ := IsGeodesicSpace.exists_isGeodesicSegment (γ (t + δ)) z
  obtain ⟨γ₃, e3⟩ := IsGeodesicSpace.exists_isGeodesicSegment z (γ (t - δ))
  obtain ⟨a', b', c', f1, f2, f3⟩ := (definition_4_1_8 (γ (t - δ)) z (γ (t + δ))).1
  have hsub : Metric.ball q (2 * (r / 2)) ⊆ U := by rwa [mul_div_cancel₀ r two_ne_zero]
  have e1 := isGeodesicSegment_sub hγ m1.1 (by linarith : t - δ ≤ t + δ) m2.2
  refine ⟨_, γ₂, γ₃, a', b', c', e1, e2, e3, (mapsTo_double_ball (m m1) (m m2) e1).mono_right hsub,
    (mapsTo_double_ball (m m2) hz e2).mono_right hsub,
    (mapsTo_double_ball hz (m m1) e3).mono_right hsub, f1, f2, f3, ?_, ?_⟩
  · congr 1; ring
  · rw [dist_midpoint_sq, f1, f2, f3, hγ.dist_eq _ m1 _ m2, dist_comm (γ (t - δ)) z,
      show t - δ - (t + δ) = -(2 * δ) by ring, abs_neg, abs_of_pos (by positivity)]
    ring

private theorem continuousOn_sq {x y z : X} {γ : ℝ → X} (h : IsGeodesicSegment γ x y) (d : ℝ) :
    ContinuousOn (fun t => dist z (γ t) ^ 2 - (t * d) ^ 2) (Icc 0 1) :=
  ((continuous_const.dist continuous_id |>.comp_continuousOn
    h.lipschitzOnWith.continuousOn).pow 2).sub (by fun_prop)

private theorem cevian_sq (x y z : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cevianDist 0 (dist z x) (dist z y) (t * dist x y) ((1 - t) * dist x y) ^ 2 =
      (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 :=
  cevianDist_zero_left_sq ht (by linarith [dist_triangle z y x, dist_comm y x])
    (by linarith [dist_triangle x z y, dist_comm x z]) (dist_triangle z x y)

/-- **Exercise 4.1.11** (p. 107): it suffices to require the triangle condition for the midpoint `d`
of the side `[ac]`. Here `d` is `γ₁ (1/2)`, and `d'` is the midpoint of `[a'c']`. -/
theorem exercise_4_1_11 [IsGeodesicSpace X] :
    (CurvatureLE 0 X ↔ ∀ q : X, ∃ U ∈ 𝓝 q, ∀ (a b c : X) (γ₁ γ₂ γ₃ : ℝ → X),
      IsGeodesicSegment γ₁ a c → IsGeodesicSegment γ₂ c b → IsGeodesicSegment γ₃ b a →
      MapsTo γ₁ (Icc 0 1) U → MapsTo γ₂ (Icc 0 1) U → MapsTo γ₃ (Icc 0 1) U →
      ∀ a' b' c' : 𝔼², dist a' b' = dist a b → dist b' c' = dist b c → dist a' c' = dist a c →
      dist (γ₁ (1 / 2)) b ≤ dist (midpoint ℝ a' c') b') ∧
    (CurvatureGE 0 X ↔ ∀ q : X, ∃ U ∈ 𝓝 q, ∀ (a b c : X) (γ₁ γ₂ γ₃ : ℝ → X),
      IsGeodesicSegment γ₁ a c → IsGeodesicSegment γ₂ c b → IsGeodesicSegment γ₃ b a →
      MapsTo γ₁ (Icc 0 1) U → MapsTo γ₂ (Icc 0 1) U → MapsTo γ₃ (Icc 0 1) U →
      ∀ a' b' c' : 𝔼², dist a' b' = dist a b → dist b' c' = dist b c → dist a' c' = dist a c →
      dist (midpoint ℝ a' c') b' ≤ dist (γ₁ (1 / 2)) b) := by
  have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hd {a c : X} {γ : ℝ → X} (h : IsGeodesicSegment γ a c) {a' c' : 𝔼²}
      (e : dist a' c' = dist a c) : dist a' (midpoint ℝ a' c') = dist a (γ (1 / 2)) := by
    rw [h.dist_source_apply h2, dist_left_midpoint, e, norm_of_nonneg zero_le_two, one_div]
  constructor
  · refine ⟨fun H q => ?_, fun H => curvatureLE_iff_forall_segments.2 fun q => ?_⟩
    · obtain ⟨U, hU, h⟩ := definition_4_1_9.1.1 H q
      exact ⟨U, hU, fun a b c γ₁ γ₂ γ₃ h₁ h₂ h₃ m₁ m₂ m₃ a' b' c' e1 e2 e3 => h a b c γ₁ γ₂ γ₃ h₁ h₂
        h₃ m₁ m₂ m₃ a' b' c' e1 e2 e3 _ (mem_image_of_mem _ h2) _ (midpoint_mem_segment a' c')
        (hd h₁ e3)⟩
    · obtain ⟨U, hU, h⟩ := H q
      obtain ⟨V, hV, hf⟩ := midpoint_facts hU
      refine ⟨V, hV, fun x y z γ₁ γ₂ γ₃ h₁ _ h₃ m₁ _ m₃ _ t ht => ?_⟩
      have hz : z ∈ V := h₃.source ▸ m₃ (left_mem_Icc.2 zero_le_one)
      have := le_chord_of_forall_exists_midpoint one_pos (continuousOn_sq (z := z) h₁ (dist x y))
        (fun s hs => by
          obtain ⟨δ, h0, h1, h3, σ, η, ζ, a', b', c', k1, k2, k3, n1, n2, n3, e1, e2, e3, e4, e5⟩ :=
            hf x y z γ₁ h₁ m₁ hz s hs
          refine ⟨δ, h0, h1, h3, ?_⟩
          have := h _ _ _ σ η ζ k1 k2 k3 n1 n2 n3 a' b' c' e1 e2 e3
          rw [e4, dist_comm] at this
          have := pow_le_pow_left₀ dist_nonneg this 2
          rw [e5] at this
          nlinarith) ht
      simp only [div_one, h₁.source, h₁.target] at this
      refine abs_le_of_sq_le_sq' ?_ (cevianDist_nonneg _ _ _ _ _) |>.2
      rw [cevian_sq x y z ht]
      nlinarith
  · refine ⟨fun H q => ?_, fun H => curvatureGE_iff_forall_segments.2 fun q => ?_⟩
    · obtain ⟨U, hU, h⟩ := definition_4_1_9.2.1 H q
      exact ⟨U, hU, fun a b c γ₁ γ₂ γ₃ h₁ h₂ h₃ m₁ m₂ m₃ a' b' c' e1 e2 e3 => h a b c γ₁ γ₂ γ₃ h₁ h₂
        h₃ m₁ m₂ m₃ a' b' c' e1 e2 e3 _ (mem_image_of_mem _ h2) _ (midpoint_mem_segment a' c')
        (hd h₁ e3)⟩
    · obtain ⟨U, hU, h⟩ := H q
      obtain ⟨V, hV, hf⟩ := midpoint_facts hU
      refine ⟨V, hV, fun x y z γ₁ γ₂ γ₃ h₁ _ h₃ m₁ _ m₃ _ t ht => ?_⟩
      have hz : z ∈ V := h₃.source ▸ m₃ (left_mem_Icc.2 zero_le_one)
      have := le_chord_of_forall_exists_midpoint one_pos
        (continuousOn_sq (z := z) h₁ (dist x y)).neg (fun s hs => by
          obtain ⟨δ, h0, h1, h3, σ, η, ζ, a', b', c', k1, k2, k3, n1, n2, n3, e1, e2, e3, e4, e5⟩ :=
            hf x y z γ₁ h₁ m₁ hz s hs
          refine ⟨δ, h0, h1, h3, ?_⟩
          have := h _ _ _ σ η ζ k1 k2 k3 n1 n2 n3 a' b' c' e1 e2 e3
          rw [e4, dist_comm (γ₁ s)] at this
          have := pow_le_pow_left₀ dist_nonneg this 2
          rw [e5] at this
          simp only [Pi.neg_apply]
          nlinarith) ht
      simp only [Pi.neg_apply, div_one, h₁.source, h₁.target] at this
      refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
      rw [cevian_sq x y z ht]
      nlinarith

/-! ### The angle condition -/

/-- **Definition 4.1.15** (p. 108), the angle condition: `X` has nonpositive curvature if and only
if every point has a neighbourhood such that for every triangle in it the angles at the vertices are
defined and are at most the angles of a comparison triangle. It has nonnegative curvature if and
only if every point has a neighbourhood such that for every triangle in it the angles are defined
and are at least the angles of a comparison triangle, and the two angles between a shortest path
`[rs]` and the parts of a shortest path `[pq]` with the inner point `r` have the sum `π`.

A triangle is given by two shortest paths `γ : [0, a] → X`, `η : [0, b] → X` from one vertex and the
opposite side `ζ`, so that the condition for all triangles contains the inequalities at all three
vertices. In the last condition `r = γ 0`. -/
theorem definition_4_1_15 [IsGeodesicSpace X] :
    (CurvatureLE 0 X ↔ ∀ q : X, ∃ U ∈ 𝓝 q, ∀ (γ η ζ : ℝ → X) (a b : ℝ), 0 < a → 0 < b →
      IsShortestOn γ (Icc 0 a) → IsShortestOn η (Icc 0 b) → γ 0 = η 0 →
      IsGeodesicSegment ζ (γ a) (η b) → MapsTo γ (Icc 0 a) U → MapsTo η (Icc 0 b) U →
      MapsTo ζ (Icc 0 1) U → ∀ x y z : 𝔼², dist y x = a → dist y z = b →
      dist x z = dist (γ a) (η b) → ∃ θ, HasAngle γ η θ ∧ θ ≤ ∠ x y z) ∧
    (CurvatureGE 0 X ↔ ∀ q : X, ∃ U ∈ 𝓝 q, (∀ (γ η ζ : ℝ → X) (a b : ℝ), 0 < a → 0 < b →
      IsShortestOn γ (Icc 0 a) → IsShortestOn η (Icc 0 b) → γ 0 = η 0 →
      IsGeodesicSegment ζ (γ a) (η b) → MapsTo γ (Icc 0 a) U → MapsTo η (Icc 0 b) U →
      MapsTo ζ (Icc 0 1) U → ∀ x y z : 𝔼², dist y x = a → dist y z = b →
      dist x z = dist (γ a) (η b) → ∃ θ, HasAngle γ η θ ∧ ∠ x y z ≤ θ) ∧
      ∀ (γ η : ℝ → X) (a b c : ℝ), 0 < a → 0 < b → 0 < c → IsShortestOn γ (Icc (-a) b) →
        IsShortestOn η (Icc 0 c) → γ 0 = η 0 → MapsTo γ (Icc (-a) b) U → MapsTo η (Icc 0 c) U →
        ∃ θ₁ θ₂, HasAngle (fun t => γ (-t)) η θ₁ ∧ HasAngle η γ θ₂ ∧ θ₁ + θ₂ = π) := by
  have hang {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) {x y z : 𝔼²} (h1 : dist y x = a)
      (h2 : dist y z = b) (h3 : dist x z = c) : ∠ x y z = compAngle 0 a b c := by
    rw [angle_eq_compAngle (dist_ne_zero.1 (h1 ▸ ha.ne')).symm
      (dist_ne_zero.1 (h2 ▸ hb.ne')).symm, h1, h2, h3]
  have hper (d : ℝ) : √(0 : ℝ) * d < 2 * π := by rw [sqrt_zero, zero_mul]; positivity
  have hex {γ η : ℝ → X} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : IsShortestOn γ (Icc 0 a))
      (h2 : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0) :
      ∃ x y z : 𝔼², dist y x = a ∧ dist y z = b ∧ dist x z = dist (γ a) (η b) := by
    obtain ⟨y, x, z, e1, e2, e3⟩ := (definition_4_1_8 (γ 0) (γ a) (η b)).1
    exact ⟨x, y, z, by rw [e1, h1.dist_zero ⟨ha.le, le_rfl⟩],
      by rw [e3, h0, h2.dist_zero ⟨hb.le, le_rfl⟩], e2⟩
  constructor
  · rw [exercise_4_6_3_le.out 1 4 rfl rfl]
    refine forall_congr' fun q => exists_congr fun U => and_congr_right fun hU =>
      ⟨fun H γ η ζ a b ha hb h1 h2 h0 h3 m1 m2 m3 x y z e1 e2 e3 => ?_,
        fun H γ η ζ a b ha hb h1 h2 h0 h3 m1 m2 m3 _ => ?_⟩
    · rw [hang ha hb e1 e2 e3]
      exact H γ η ζ a b ha hb h1 h2 h0 h3 m1 m2 m3 (hper _)
    · obtain ⟨x, y, z, e1, e2, e3⟩ := hex ha hb h1 h2 h0
      rw [← hang ha hb e1 e2 e3]
      exact H γ η ζ a b ha hb h1 h2 h0 h3 m1 m2 m3 x y z e1 e2 e3
  · constructor
    · intro hX q
      obtain ⟨U, hU, H, -⟩ := (exercise_4_6_3_ge.out 1 4 rfl rfl).1 hX q
      refine ⟨U, hU, fun γ η ζ a b ha hb h1 h2 h0 h3 m1 m2 m3 x y z e1 e2 e3 => ?_,
        fun γ η a b c ha hb hc h1 h2 h0 _ _ => ?_⟩
      · rw [hang ha hb e1 e2 e3]
        exact H γ η ζ a b ha hb h1 h2 h0 h3 m1 m2 m3 (hper _)
      · have k1 : IsShortestOn (fun t => γ (-t)) (Icc 0 a) := fun u hu v hv => by
          rw [h1 _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ _
            ⟨by linarith [hv.2], by linarith [hv.1]⟩, ← abs_neg]
          congr 1; ring
        obtain ⟨θ₁, i1⟩ := CurvatureGE.exists_hasAngle (κ := 0) ha hc k1 h2 (by simpa using h0)
        obtain ⟨θ₂, i2⟩ := CurvatureGE.exists_hasAngle (κ := 0) hc hb h2
          (h1.mono (Icc_subset_Icc_left (neg_nonpos.2 ha.le))) h0.symm
        refine ⟨θ₁, θ₂, i1, i2, ?_⟩
        rw [← CurvatureGE.upperAngle_add_eq_pi (κ := 0) ha hb hc h1 h2 h0, i2.symm.upperAngle_eq,
          i1.symm.upperAngle_eq, add_comm]
    · refine fun H => (exercise_4_6_3_ge.out 1 4 rfl rfl).2 fun q => ?_
      obtain ⟨U, hU, H, H'⟩ := H q
      refine ⟨U, hU, fun γ η ζ a b ha hb h1 h2 h0 h3 m1 m2 m3 _ => ?_,
        fun γ η a b c ha hb hc h1 h2 h0 m1 m2 => ?_⟩
      · obtain ⟨x, y, z, e1, e2, e3⟩ := hex ha hb h1 h2 h0
        rw [← hang ha hb e1 e2 e3]
        exact H γ η ζ a b ha hb h1 h2 h0 h3 m1 m2 m3 x y z e1 e2 e3
      · obtain ⟨θ₁, θ₂, i1, i2, h⟩ := H' γ η a b c ha hb hc h1 h2 h0 m1 m2
        rw [i2.symm.upperAngle_eq, i1.symm.upperAngle_eq, add_comm, h]

end MetricGeometry
