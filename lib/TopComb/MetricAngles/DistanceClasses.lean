module

public import TopComb.MetricAngles.ConvexityClasses
public import TopComb.LengthSpaces.AngleBounds
public import TopComb.LengthSpaces.UpperBounds

/-!
# Curvature bounds and distance functions along shortest paths

The class `modelDistances κ` consists of the distance functions along lines with unit speed in the
plane of curvature `κ`: if `p` is the point at distance `A` from the point with the parameter `x₀`,
in a direction that forms the angle `θ` with the line, the law of cosines gives its distance from
the point with the parameter `t`.

* `modelDistances_zero`: for `κ = 0` this is the class of the functions `√((t + c)² + h²)`.
* `exists_mem_modelDistances`, `eq_cevianDist_of_mem_modelDistances`: a function of the class with
  given values at two points exists if these values and the distance of the points are the sides of
    a
  triangle, and its values between them are the distances in this triangle.
* `isCATSpace_iff_isConvexRel`, `isCBBSpace_iff_isConcaveRel`: **a geodesic space is a CAT(κ) space
  if
  and only if the distance functions along shortest paths are convex relative to the class
  `modelDistances κ`**, and a CBB(κ) space if and only if they are concave. For `κ > 0` only
    triangles
  with perimeter less than `2π / √κ` are used.
* `curvatureLE_iff_isConvexRel`, `curvatureGE_iff_isConcaveRel`: the same for the local conditions.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 4.4 and Remark
4.4.5; there `κ = 0`. The differential inequalities for these functions are in
`TopComb.CurvatureComparison`.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.MetricAngles

variable {κ : ℝ} {f : ℝ → ℝ}

/-- The **distance functions along lines in the plane of curvature `κ`**: the function with the
parameters `x₀`, `A`, `θ` gives the distance of the point with the parameter `t` on a line from the
point at distance `A` from the point with the parameter `x₀`, in the direction with the angle `θ`.
  -/
def modelDistances (κ : ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ x₀ A θ, f = fun t => havInv κ (hav κ (A - (t - x₀)) +
    curvatureSine κ A * curvatureSine κ (t - x₀) * ((1 - cos θ) / 2))}

theorem nonneg_of_mem_modelDistances (hf : f ∈ modelDistances κ) (t : ℝ) : 0 ≤ f t := by
  obtain ⟨x₀, A, θ, rfl⟩ := hf
  exact havInv_nonneg _ _

theorem sqrt_mul_le_of_mem_modelDistances (hf : f ∈ modelDistances κ) (t : ℝ) : √κ * f t ≤ π := by
  obtain ⟨x₀, A, θ, rfl⟩ := hf
  exact sqrt_mul_havInv_le _ _

private theorem eq_of_hav_eq {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hr' : √κ * r ≤ π)
    (hs' : √κ * s ≤ π) (h : hav κ r = hav κ s) : r = s :=
  le_antisymm ((hav_le_hav_iff hr hs hr' hs').1 h.le) ((hav_le_hav_iff hs hr hs' hr').1 h.ge)

/-- The function `hav κ (f t)` for a function `f` of the class. -/
private theorem exists_hav_eq (hf : f ∈ modelDistances κ) : ∃ a₁ a₂ w, ∀ t,
    hav κ (f t) = (1 - w) * hav κ (a₁ - t) + w * hav κ (a₂ - t) := by
  obtain ⟨x₀, A, θ, rfl⟩ := hf
  refine ⟨A + x₀, x₀ - A, (1 - cos θ) / 2, fun t => ?_⟩
  have h1 : hav κ (A - (t - x₀)) + curvatureSine κ A * curvatureSine κ (t - x₀) *
      ((1 - cos θ) / 2) = (1 - (1 - cos θ) / 2) * hav κ (A + x₀ - t) +
        (1 - cos θ) / 2 * hav κ (x₀ - A - t) := by
    have h2 := hav_add_sub_hav_sub κ A (t - x₀)
    rw [show x₀ - A - t = -(A + (t - x₀)) by ring, hav_neg, show A + x₀ - t = A - (t - x₀) by ring]
    linear_combination (-(1 - cos θ) / 2) * h2
  have h3 : 0 ≤ (1 - cos θ) / 2 := by linarith [cos_le_one θ]
  have h4 : 0 ≤ 1 - (1 - cos θ) / 2 := by linarith [neg_one_le_cos θ]
  have h5 (r : ℝ) : κ * hav κ r ≤ 1 := by
    rcases le_or_gt κ 0 with hκ | hκ
    · exact (mul_nonpos_of_nonpos_of_nonneg hκ (hav_nonneg _ _)).trans zero_le_one
    · have h6 := mul_hav κ r
      rw [curvatureCosine_of_pos hκ] at h6
      linarith [neg_one_le_cos (√κ * r)]
  simp only [h1]
  refine hav_havInv (add_nonneg (mul_nonneg h4 (hav_nonneg _ _)) (mul_nonneg h3 (hav_nonneg _ _)))
    ?_
  nlinarith [mul_le_mul_of_nonneg_left (h5 (A + x₀ - t)) h4,
    mul_le_mul_of_nonneg_left (h5 (x₀ - A - t)) h3]

/-- **The values of a model distance function between two points** are the distances from a vertex
to the points of the opposite side of a triangle in the plane of curvature `κ`. -/
theorem eq_cevianDist_of_mem_modelDistances (hf : f ∈ modelDistances κ) {x y z : ℝ}
    (hz : z ∈ Icc x y) (h : IsModelTriangle κ (f x) (z - x + (y - z)) (f y)) :
    f z = cevianDist κ (f x) (f y) (z - x) (y - z) := by
  have hp : 0 ≤ z - x := sub_nonneg.2 hz.1
  have hq : 0 ≤ y - z := sub_nonneg.2 hz.2
  refine eq_of_hav_eq (nonneg_of_mem_modelDistances hf z) (cevianDist_nonneg _ _ _ _ _)
    (sqrt_mul_le_of_mem_modelDistances hf z) (sqrt_mul_cevianDist_le _ _ _ _ _) ?_
  rcases h.nonneg₂.eq_or_lt with h0 | h0
  · have h1 : z = x := by linarith
    rw [h.hav_cevianDist hp hq, h1]
    simp
  refine mul_left_cancel₀ (h.sn_pos₂ h0).ne' ?_
  rw [h.stewart hp hq]
  obtain ⟨a₁, a₂, w, hw⟩ := exists_hav_eq hf
  have h1 := stewart_aux κ (a₁ - x) (z - x) (y - z)
  have h2 := stewart_aux κ (a₂ - x) (z - x) (y - z)
  rw [show a₁ - x - (z - x) = a₁ - z by ring,
    show a₁ - x - (z - x + (y - z)) = a₁ - y by ring] at h1
  rw [show a₂ - x - (z - x) = a₂ - z by ring,
    show a₂ - x - (z - x + (y - z)) = a₂ - y by ring] at h2
  rw [hw, hw, hw]
  linear_combination (w - 1) * h1 - w * h2

/-- **Existence of a model distance function with given values** at two points `x` and `x + L`, if
the values `A`, `B` and `L` are the sides of a triangle in the plane of curvature `κ`. -/
theorem exists_mem_modelDistances {A L B : ℝ} (h : IsModelTriangle κ A L B) (x : ℝ) :
    ∃ f ∈ modelDistances κ, f x = A ∧ f (x + L) = B := by
  refine ⟨_, ⟨x, A, compAngle κ A L B, rfl⟩, ?_, ?_⟩
  · simp only [sub_self, curvatureSine_zero_right, mul_zero, zero_mul, sub_zero, add_zero]
    refine eq_of_hav_eq (havInv_nonneg _ _) h.nonneg₁ (sqrt_mul_havInv_le _ _) h.lt₁.le ?_
    refine hav_havInv (hav_nonneg _ _) ?_
    have h6 := mul_hav κ A
    rcases le_or_gt κ 0 with hκ | hκ
    · exact (mul_nonpos_of_nonpos_of_nonneg hκ (hav_nonneg _ _)).trans zero_le_one
    · rw [curvatureCosine_of_pos hκ] at h6
      linarith [neg_one_le_cos (√κ * A)]
  · have h1 : (1 - cos (compAngle κ A L B)) / 2 = compHav κ A L B := by rw [h.cos_compAngle]; ring
    have h' : IsModelTriangle κ A (L + 0) B := by rwa [add_zero]
    simp only [add_sub_cancel_left, h1]
    have h2 : havInv κ (hav κ (A - L) + curvatureSine κ A * curvatureSine κ L * compHav κ A L B) =
        cevianDist κ A B L 0 := by rw [cevianDist, add_zero]
    rw [h2]
    rcases h.nonneg₂.eq_or_lt with h0 | h0
    · have h3 : A = B := by linarith [h.le₁, h.le₃]
      refine eq_of_hav_eq (cevianDist_nonneg _ _ _ _ _) h.nonneg₃ (sqrt_mul_cevianDist_le _ _ _ _ _)
        h.lt₃.le ?_
      rw [h'.hav_cevianDist h.nonneg₂ le_rfl, ← h0, h3]
      simp
    · refine eq_of_hav_eq (cevianDist_nonneg _ _ _ _ _) h.nonneg₃ (sqrt_mul_cevianDist_le _ _ _ _ _)
        h.lt₃.le (mul_left_cancel₀ (h'.sn_pos₂ (by linarith)).ne' ?_)
      rw [h'.stewart h.nonneg₂ le_rfl]
      simp

/-- **For `κ = 0` the model distance functions are the functions `√((t + c)² + h²)`.** -/
theorem modelDistances_zero : modelDistances 0 = euclideanDistances := by
  have key (u : ℝ) : 2 * √(u / 4) = √u := by
    rw [sqrt_div' _ (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    ring
  ext f
  constructor
  · rintro ⟨x₀, A, θ, rfl⟩
    refine ⟨-x₀ - A * cos θ, A * sin θ, funext fun t => ?_⟩
    rw [havInv_zero_left, ← key ((t + (-x₀ - A * cos θ)) ^ 2 + (A * sin θ) ^ 2)]
    congr 2
    simp only [hav_zero_left, curvatureSine_zero_left]
    linear_combination (-(A ^ 2) / 4) * sin_sq_add_cos_sq θ
  · rintro ⟨c, h, rfl⟩
    refine ⟨-c, h, π / 2, funext fun t => ?_⟩
    rw [havInv_zero_left, ← key ((t + c) ^ 2 + h ^ 2)]
    congr 2
    simp only [hav_zero_left, curvatureSine_zero_left, cos_pi_div_two]
    ring

/-! ### Distance functions along shortest paths -/

section Spaces

variable {X : Type*} [PseudoMetricSpace X] {U : Set X} {γ : ℝ → X} {a : ℝ} {p : X}

private theorem isModelTriangle_along (ha : 0 ≤ a) (hγ : IsShortestOn γ (Icc 0 a))
    (hper : √κ * (dist p (γ 0) + a + dist p (γ a)) < 2 * π) {x y : ℝ} (hx : x ∈ Icc 0 a)
    (hy : y ∈ Icc 0 a) (hxy : x ≤ y) :
    dist (γ x) (γ y) = y - x ∧ IsModelTriangle κ (dist p (γ x)) (y - x) (dist p (γ y)) := by
  have h1 := hγ x hx y hy
  have h2 := hγ.dist_zero hx
  have h3 := hγ y hy a ⟨ha, le_rfl⟩
  rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h1
  rw [abs_sub_comm, abs_of_nonneg (by linarith [hy.2])] at h3
  refine ⟨h1, ?_, ?_, ?_, (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hper⟩
  · linarith [dist_triangle_right p (γ x) (γ y)]
  · linarith [dist_triangle_left (γ x) (γ y) p]
  · linarith [dist_triangle p (γ x) (γ y)]
  · linarith [dist_triangle p (γ 0) (γ x), dist_triangle_right p (γ y) (γ a)]

/-- Distance functions along shortest paths are convex relative to the model distance functions if
the comparison for curvature at most `κ` holds on a set that contains the path and the point. -/
theorem _root_.TopComb.LengthSpaces.IsCATOn.isConvexRel (h : IsCATOn κ U) (ha : 0 ≤ a)
    (hγ : IsShortestOn γ (Icc 0 a)) (hγU : MapsTo γ (Icc 0 a) U) (hp : p ∈ U)
    (hper : √κ * (dist p (γ 0) + a + dist p (γ a)) < 2 * π) :
    IsConvexRel (modelDistances κ) (Icc 0 a) fun t => dist p (γ t) := by
  intro f hf x hx y hy hxy h1 h2 z hz
  simp only at h1 h2 ⊢
  have hz' : z ∈ Icc 0 a := ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
  obtain ⟨d1, hT⟩ := isModelTriangle_along ha hγ hper hx hy hxy
  have d2 := (isModelTriangle_along ha hγ hper hx hz' hz.1).1
  have d3 := (isModelTriangle_along ha hγ hper hz' hy hz.2).1
  have h3 := h.dist_le (hγU hx) (hγU hy) hp (m := γ z) (by rw [d1, d2, d3]; ring) (by
    have := hT.perimeter_lt
    rw [d1, dist_comm (γ y) p]
    convert this using 2; ring)
  rw [d2, d3, ← h1, ← h2] at h3
  rwa [eq_cevianDist_of_mem_modelDistances hf hz (by
    rwa [h1, h2, show z - x + (y - z) = y - x by ring])]

/-- Distance functions along shortest paths are concave relative to the model distance functions if
the comparison for curvature at least `κ` holds on a set that contains the path and the point. -/
theorem _root_.TopComb.LengthSpaces.IsCBBOn.isConcaveRel (h : IsCBBOn κ U) (ha : 0 ≤ a)
    (hγ : IsShortestOn γ (Icc 0 a)) (hγU : MapsTo γ (Icc 0 a) U) (hp : p ∈ U)
    (hper : √κ * (dist p (γ 0) + a + dist p (γ a)) < 2 * π) :
    IsConcaveRel (modelDistances κ) (Icc 0 a) fun t => dist p (γ t) := by
  intro f hf x hx y hy hxy h1 h2 z hz
  simp only at h1 h2 ⊢
  have hz' : z ∈ Icc 0 a := ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
  obtain ⟨d1, hT⟩ := isModelTriangle_along ha hγ hper hx hy hxy
  have d2 := (isModelTriangle_along ha hγ hper hx hz' hz.1).1
  have d3 := (isModelTriangle_along ha hγ hper hz' hy hz.2).1
  have h3 := h.le_dist (hγU hx) (hγU hy) hp (m := γ z) (by rw [d1, d2, d3]; ring) (by
    have := hT.perimeter_lt
    rw [d1, dist_comm (γ y) p]
    convert this using 2; ring)
  rw [d2, d3, ← h1, ← h2] at h3
  rwa [eq_cevianDist_of_mem_modelDistances hf hz (by
    rwa [h1, h2, show z - x + (y - z) = y - x by ring])]

/-- The model function that agrees with the distance function at the end points of a segment. -/
private theorem exists_model {x y z m : X} (hm : dist x m + dist m y = dist x y)
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    ∃ f ∈ modelDistances κ, f 0 = dist z x ∧ f (dist x y) = dist z y ∧
      f (dist x m) = cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y) := by
  obtain ⟨f, hf, h1, h2⟩ := exists_mem_modelDistances (isModelTriangle_dist hp) 0
  rw [zero_add] at h2
  have h3 : dist x y - dist x m = dist m y := by linarith
  have := eq_cevianDist_of_mem_modelDistances hf (x := 0) (y := dist x y) (z := dist x m)
    ⟨dist_nonneg, by linarith [dist_nonneg (x := m) (y := y)]⟩ (by
      rw [h1, h2, sub_zero, h3]; exact isModelTriangle_dist_add hm hp)
  rw [h1, h2, sub_zero, h3] at this
  exact ⟨f, hf, h1, h2, this⟩

end Spaces

section Geodesic

variable {X : Type*} [MetricSpace X] [IsGeodesicSpace X] {U : Set X}

/-- A shortest path from `x` to `y` through `m`, where `m` lies between `x` and `y`. -/
private theorem exists_path {x y m : X} (hm : dist x m + dist m y = dist x y) (h0 : 0 < dist x y)
    (hU : ∀ γ : ℝ → X, IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) U) :
    ∃ σ : ℝ → X, IsShortestOn σ (Icc 0 (dist x y)) ∧ σ 0 = x ∧ σ (dist x y) = y ∧
      σ (dist x m) = m ∧ MapsTo σ (Icc 0 (dist x y)) U := by
  obtain ⟨γ, h, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq hm
  refine ⟨_, h.isShortestOn, ?_, ?_, ?_, fun s hs => hU γ h ⟨div_nonneg hs.1 dist_nonneg,
    div_le_one_of_le₀ hs.2 dist_nonneg⟩⟩
  · simp only [zero_div, h.source]
  · simp only [div_self h0.ne', h.target]
  · simp only [h.dist_source_apply ht, mul_div_cancel_right₀ _ h0.ne']

private theorem dist_le_of_isConvexRel {x y z m : X}
    (H : ∀ (γ : ℝ → X) (a : ℝ), 0 ≤ a → IsShortestOn γ (Icc 0 a) → MapsTo γ (Icc 0 a) U →
      √κ * (dist z (γ 0) + a + dist z (γ a)) < 2 * π →
      IsConvexRel (modelDistances κ) (Icc 0 a) fun t => dist z (γ t))
    (hU : ∀ γ : ℝ → X, IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) U)
    (hm : dist x m + dist m y = dist x y)
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    dist z m ≤ cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y) := by
  obtain ⟨f, hf, h1, h2, h3⟩ := exists_model hm hp
  have hm0 := dist_nonneg (x := m) (y := y)
  rw [← h3]
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
  · have h4 : dist x m = 0 := le_antisymm (by linarith) dist_nonneg
    rw [h4, h1]
    linarith [dist_triangle z x m]
  · obtain ⟨σ, g2, g3, g4, g5, g6⟩ := exists_path hm h0 hU
    have := H σ _ h0.le g2 g6 (by
      rw [g3, g4, dist_comm z y]; convert hp using 2; ring) f hf 0 ⟨le_rfl, h0.le⟩ _ ⟨h0.le, le_rfl⟩
      h0.le (by simp only [h1, g3]) (by simp only [h2, g4]) (dist x m)
      ⟨dist_nonneg, by linarith⟩
    simp only at this
    rwa [g5] at this

private theorem le_dist_of_isConcaveRel {x y z m : X}
    (H : ∀ (γ : ℝ → X) (a : ℝ), 0 ≤ a → IsShortestOn γ (Icc 0 a) → MapsTo γ (Icc 0 a) U →
      √κ * (dist z (γ 0) + a + dist z (γ a)) < 2 * π →
      IsConcaveRel (modelDistances κ) (Icc 0 a) fun t => dist z (γ t))
    (hU : ∀ γ : ℝ → X, IsGeodesicSegment γ x y → MapsTo γ (Icc 0 1) U)
    (hm : dist x m + dist m y = dist x y)
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y) ≤ dist z m := by
  obtain ⟨f, hf, h1, h2, h3⟩ := exists_model hm hp
  have hm0 := dist_nonneg (x := m) (y := y)
  rw [← h3]
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
  · have h4 : dist x m = 0 := le_antisymm (by linarith) dist_nonneg
    have h5 := dist_triangle_right z x m
    rw [h4, h1]
    linarith
  · obtain ⟨σ, g2, g3, g4, g5, g6⟩ := exists_path hm h0 hU
    have := H σ _ h0.le g2 g6 (by
      rw [g3, g4, dist_comm z y]; convert hp using 2; ring) f hf 0 ⟨le_rfl, h0.le⟩ _ ⟨h0.le, le_rfl⟩
      h0.le (by simp only [h1, g3]) (by simp only [h2, g4]) (dist x m)
      ⟨dist_nonneg, by linarith⟩
    simp only at this
    rwa [g5] at this

/-- **The analytic form of the CAT(κ) condition** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Section 4.4, for every `κ`): a geodesic space is a CAT(κ) space if and only
if the distance functions along shortest paths are convex relative to the distance functions along
lines in the plane of curvature `κ`. For `κ > 0` the triangles have perimeter less than `2π / √κ`.
-/
theorem isCATSpace_iff_isConvexRel : IsCATSpace κ X ↔
    ∀ (p : X) (γ : ℝ → X) (a : ℝ), 0 ≤ a → IsShortestOn γ (Icc 0 a) →
      √κ * (dist p (γ 0) + a + dist p (γ a)) < 2 * π →
      IsConvexRel (modelDistances κ) (Icc 0 a) fun t => dist p (γ t) :=
  ⟨fun h p _ _ ha hγ hper => h.isCATOn_univ.isConvexRel ha hγ (mapsTo_univ _ _) (mem_univ p) hper,
    fun H => ⟨⟨fun _ _ _ => IsGeodesicSpace.exists_isGeodesicSegment _ _, fun {_ _ z _} _ _ _ hm hp
      =>
      dist_le_of_isConvexRel (U := univ) (fun γ a ha hγ _ => H z γ a ha hγ)
        (fun _ _ => mapsTo_univ _ _) hm hp⟩⟩⟩

/-- **The analytic form of the CBB(κ) condition** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Section 4.4, for every `κ`): a geodesic space is a CBB(κ) space if and only
if the distance functions along shortest paths are concave relative to the distance functions along
lines in the plane of curvature `κ`. For `κ > 0` the triangles have perimeter less than `2π / √κ`.
-/
theorem isCBBSpace_iff_isConcaveRel : IsCBBSpace κ X ↔
    ∀ (p : X) (γ : ℝ → X) (a : ℝ), 0 ≤ a → IsShortestOn γ (Icc 0 a) →
      √κ * (dist p (γ 0) + a + dist p (γ a)) < 2 * π →
      IsConcaveRel (modelDistances κ) (Icc 0 a) fun t => dist p (γ t) :=
  ⟨fun h p _ _ ha hγ hper => h.isCBBOn_univ.isConcaveRel ha hγ (mapsTo_univ _ _) (mem_univ p) hper,
    fun H => ⟨⟨fun _ _ _ => IsGeodesicSpace.exists_isGeodesicSegment _ _, fun {_ _ z _} _ _ _ hm hp
      =>
      le_dist_of_isConcaveRel (U := univ) (fun γ a ha hγ _ => H z γ a ha hγ)
        (fun _ _ => mapsTo_univ _ _) hm hp⟩⟩⟩

/-- **The analytic form of an upper curvature bound** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Section 4.4 and Remark 4.4.5): a geodesic space has curvature at most `κ` if
and only if each point has a neighbourhood `U` such that the distance functions of the points of `U`
along the shortest paths in `U` are convex relative to the model distance functions. -/
theorem curvatureLE_iff_isConvexRel : CurvatureLE κ X ↔
    ∀ q : X, ∃ U ∈ 𝓝 q, ∀ p ∈ U, ∀ (γ : ℝ → X) (a : ℝ), 0 ≤ a → IsShortestOn γ (Icc 0 a) →
      MapsTo γ (Icc 0 a) U → √κ * (dist p (γ 0) + a + dist p (γ a)) < 2 * π →
      IsConvexRel (modelDistances κ) (Icc 0 a) fun t => dist p (γ t) := by
  refine ⟨fun h q => ?_, fun H => ⟨fun q => ?_⟩⟩
  · obtain ⟨U, hU, h⟩ := h.exists_isCATOn q
    exact ⟨U, hU, fun p hp γ a ha hγ hγU hper => h.isConvexRel ha hγ hγU hp hper⟩
  · obtain ⟨U, hU, h⟩ := H q
    obtain ⟨V, hV, hVU⟩ := exists_nhds_mapsTo hU
    exact ⟨V, hV, fun _ _ _ => IsGeodesicSpace.exists_isGeodesicSegment _ _,
      fun {x y z m} hx hy hz hm hp => dist_le_of_isConvexRel
        (h z (hVU z hz z hz _ (isGeodesicSegment_const z) (left_mem_Icc.2 zero_le_one)))
        (hVU x hx y hy) hm hp⟩

/-- **The analytic form of a lower curvature bound** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Section 4.4 and Remark 4.4.5): a geodesic space has curvature at least `κ`
if and only if each point has a neighbourhood `U` such that the distance functions of the points of
`U` along the shortest paths in `U` are concave relative to the model distance functions. -/
theorem curvatureGE_iff_isConcaveRel : CurvatureGE κ X ↔
    ∀ q : X, ∃ U ∈ 𝓝 q, ∀ p ∈ U, ∀ (γ : ℝ → X) (a : ℝ), 0 ≤ a → IsShortestOn γ (Icc 0 a) →
      MapsTo γ (Icc 0 a) U → √κ * (dist p (γ 0) + a + dist p (γ a)) < 2 * π →
      IsConcaveRel (modelDistances κ) (Icc 0 a) fun t => dist p (γ t) := by
  refine ⟨fun h q => ?_, fun H => ⟨fun q => ?_⟩⟩
  · obtain ⟨U, hU, h⟩ := h.exists_isCBBOn q
    exact ⟨U, hU, fun p hp γ a ha hγ hγU hper => h.isConcaveRel ha hγ hγU hp hper⟩
  · obtain ⟨U, hU, h⟩ := H q
    obtain ⟨V, hV, hVU⟩ := exists_nhds_mapsTo hU
    exact ⟨V, hV, fun _ _ _ => IsGeodesicSpace.exists_isGeodesicSegment _ _,
      fun {x y z m} hx hy hz hm hp => le_dist_of_isConcaveRel
        (h z (hVU z hz z hz _ (isGeodesicSegment_const z) (left_mem_Icc.2 zero_le_one)))
        (hVU x hx y hy) hm hp⟩

end Geodesic

end TopComb.MetricAngles
