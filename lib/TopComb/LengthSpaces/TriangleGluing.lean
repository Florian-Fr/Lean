module

public import TopComb.LengthSpaces.AlexandrovLemma
public import TopComb.LengthSpaces.AngleBounds

/-!
# Gluing of triangles

Let `c` be a point of the side `xz` of a geodesic triangle `xyz`. If the angles of the triangles
`xyc` and `cyz` are at most the comparison angles in the plane of curvature `κ`, then the same holds
for the triangle `xyz`. This is the step in the proofs of the gluing theorem of Yu. G. Reshetnyak
and of the patchwork of A. D. Alexandrov; see D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001), Section 9.1.5.

The statements refer to one angle at a time, since the two theorems use the triangles in different
orders. `triangleAngle κ p x y` is the comparison angle at `p` for the points `x`, `y`, and
`AngleLE κ p x y` means that the upper angle of two shortest paths from `p` to `x` and `y` is at
most `triangleAngle κ p x y`.

* `pi_le_triangleAngle_add`: the comparison angles of `xyc` and `cyz` at `c` add up to at least `π`.
* `AngleLE.trans_foot`: the angle at `x`, for paths from `x` to `z` that contain `c`.
* `AngleLE.add_apex`: the angle at `y`.
* `isCATSpace_of_angleLE`, `IsCATOn.angleLE`: the angle condition.
-/

@[expose] public section

open Real Set TauCeti

namespace TopComb.LengthSpaces

variable {X : Type*} [MetricSpace X] {κ : ℝ} {p x y z c : X}

/-- The comparison angle at `p` of the triangle `p`, `x`, `y` in the plane of curvature `κ`. -/
noncomputable def triangleAngle (κ : ℝ) (p x y : X) : ℝ :=
    compAngle κ (dist p x) (dist p y) (dist x y)

theorem triangleAngle_comm (κ : ℝ) (p x y : X) : triangleAngle κ p x y = triangleAngle κ p y x := by
  rw [triangleAngle, triangleAngle, compAngle_comm, dist_comm x y]

/-- The angle at `p` of a triangle `p`, `x`, `y` of perimeter less than `2π / √κ` is at most the
comparison angle in the plane of curvature `κ`, for all shortest paths from `p` to `x` and to `y`.
-/
def AngleLE (κ : ℝ) (p x y : X) : Prop :=
  ∀ γ η : ℝ → X, IsShortestOn γ (Icc 0 (dist p x)) → IsShortestOn η (Icc 0 (dist p y)) → γ 0 = p →
  η 0 = p →
    γ (dist p x) = x → η (dist p y) = y → 0 < dist p x → 0 < dist p y →
    √κ * (dist p x + dist x y + dist y p) < 2 * π → upperAngle γ η ≤ triangleAngle κ p x y

theorem AngleLE.symm (h : AngleLE κ p x y) : AngleLE κ p y x := by
  intro γ η hγ hη h0 h0' h1 h1' hx hy hp
  rw [upperAngle_comm, triangleAngle_comm]
  exact h η γ hη hγ h0' h0 h1' h1 hy hx (by
    rwa [dist_comm p x, dist_comm x y, dist_comm y p, add_comm, ← add_assoc, add_right_comm] )

theorem isModelTriangle_dist_left (h : √κ * (dist p x + dist x y + dist y p) < 2 * π) :
    IsModelTriangle κ (dist p x) (dist p y) (dist x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [dist_triangle p y x, dist_comm x y]
  · linarith [dist_triangle p x y]
  · linarith [dist_triangle_left x y p]
  · rwa [add_right_comm, dist_comm p y]

/-- The angle condition for a set `U` with curvature at most `κ`, for paths that lie in `U`. -/
theorem IsCATOn.angleLE_of_between {U : Set X} (h : IsCATOn κ U)
    (hx : ∀ m, dist p m + dist m x = dist p x → m ∈ U)
    (hy : ∀ m, dist p m + dist m y = dist p y → m ∈ U) :
    AngleLE κ p x y := by
  intro γ η hγ hη h0 h0' h1 h1' hx0 hy0 hper
  have hmaps {ζ : ℝ → X} {w : X} (hw : ∀ m, dist p m + dist m w = dist p w → m ∈ U)
      (hζ : IsShortestOn ζ (Icc 0 (dist p w))) (h0 : ζ 0 = p) (h1 : ζ (dist p w) = w) :
      MapsTo ζ (Icc 0 (dist p w)) U := fun t ht => by
    refine hw _ ?_
    have h2 := hζ.dist_zero ht
    have h3 := hζ t ht _ ⟨dist_nonneg, le_rfl⟩
    rw [h0] at h2
    rw [h1, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])] at h3
    linarith
  obtain ⟨θ, hθ, hle⟩ := h.exists_hasAngle hx0 hy0 hγ hη (h0.trans h0'.symm) (hmaps hx hγ h0 h1)
    (hmaps hy hη h0' h1') (by rwa [h1, h1', dist_comm p y])
  rw [hθ.upperAngle_eq, triangleAngle]
  rwa [h1, h1'] at hle

theorem IsCATOn.angleLE {U : Set X} (h : IsCATOn κ U) (hU : ∀ x ∈ U, ∀ y ∈ U, √κ * dist x y < π →
    ∀ m, dist x m + dist m y = dist x y → m ∈ U) (hp : p ∈ U) (hx : x ∈ U) (hy : y ∈ U) :
    AngleLE κ p x y := by
  intro γ η hγ hη h0 h0' h1 h1' hx0 hy0 hper
  have hT := isModelTriangle_dist_left hper
  exact h.angleLE_of_between (hU p hp x hx hT.lt₁) (hU p hp y hy hT.lt₂) γ η hγ hη h0 h0' h1 h1' hx0
    hy0 hper

/-- The comparison angles at the foot `c` of the triangles `xyc` and `cyz` add up to at least `π`.
-/
theorem pi_le_triangleAngle_add
    (hseg : ∀ x y : X, √κ * dist x y < π → ∃ γ : ℝ → X, IsGeodesicSegment γ x y)
    (hc : dist x c + dist c z = dist x z) (hx : 0 < dist c x) (hz : 0 < dist c z)
    (hy : 0 < dist c y)
    (hper : √κ * (dist x y + dist y z + dist z x) < 2 * π) (h₁ : AngleLE κ c x y)
    (h₂ : AngleLE κ c z y) :
    π ≤ triangleAngle κ c x y + triangleAngle κ c z y := by
  have p1 : √κ * (dist c x + dist x y + dist y c) < 2 * π := by
    refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hper
    linarith [dist_triangle y z c, dist_comm c x, dist_comm z c, dist_comm z x]
  have p2 : √κ * (dist c z + dist z y + dist y c) < 2 * π := by
    refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hper
    linarith [dist_triangle y x c, dist_comm y x, dist_comm z y, dist_comm z x]
  have t1 := isModelTriangle_dist_left p1
  have t2 := isModelTriangle_dist_left p2
  obtain ⟨γ₁, g₁⟩ := hseg x c (by rw [dist_comm]; exact t1.lt₁)
  obtain ⟨γ₂, g₂⟩ := hseg c z t2.lt₁
  obtain ⟨γ₃, g₃⟩ := hseg c y t1.lt₂
  obtain ⟨σ, s1, s0, sx, sz⟩ := exists_isShortestOn_through g₁ g₂ hc
  obtain ⟨ζ, z1, z0, zy, -⟩ := exists_isShortestOn g₃
  rw [dist_comm x c] at s1 sx
  have e1 : IsShortestOn σ (Icc 0 (dist c z)) := s1.mono (Icc_subset_Icc_left (by linarith))
  have e2 : IsShortestOn (fun t => σ (-t)) (Icc 0 (dist c x)) := fun u hu v hv => by
    rw [s1 _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ ⟨by linarith [hv.2], by linarith [hv.1]⟩,
      ← abs_neg]
    congr 1; ring
  have e0 : σ (-0) = c := by rw [neg_zero, s0]
  have hπ := upperAngle_le_add hz hy hx e1 z1 e2 (s0.trans z0.symm) (z0.trans e0.symm)
  rw [(hasAngle_pi_of_isShortestOn hx hz s1).upperAngle_eq, upperAngle_comm ζ] at hπ
  have k1 := h₁ _ ζ e2 z1 e0 z0 sx zy hx hy p1
  have k2 := h₂ σ ζ e1 z1 s0 z0 sz zy hz hy p2
  linarith

/-- **The angle condition implies the triangle condition** in a space where points at distance less
than `π / √κ` are joined by geodesic segments. -/
theorem isCATSpace_of_angleLE (hseg : ∀ x y : X, √κ * dist x y < π → ∃ γ :
    ℝ → X, IsGeodesicSegment γ x y)
    (h : ∀ p x y : X, AngleLE κ p x y) : IsCATSpace κ X := by
  refine ⟨isCATOn_iff_pi_le.2 ⟨fun x _ y _ => hseg x y, fun x _ y _ z _ m hm hp hxm hmy hzm => ?_⟩⟩
  have := pi_le_triangleAngle_add hseg hm (by rwa [dist_comm]) hmy (y := z) (by rwa [dist_comm])
    (by refine lt_of_eq_of_lt ?_ hp; rw [dist_comm x z, dist_comm z y, dist_comm y x]; ring)
    (h _ _ _) (h _ _ _)
  rw [triangleAngle, triangleAngle, compAngle_comm, compAngle_comm _ (dist m y)] at this
  rwa [dist_comm x m, dist_comm z m, dist_comm z x, dist_comm z y]

/-- **Gluing of triangles, the angle at an end point of the subdivided side.** -/
theorem AngleLE.trans_foot (hc : dist x c + dist c z = dist x z) (h : AngleLE κ x y c)
    (hfoot : 0 < dist c z → 0 < dist c y → π ≤ triangleAngle κ c x y + triangleAngle κ c z y)
    (hper : √κ * (dist x y + dist y z + dist z x) < 2 * π) (hx : 0 < dist x c) (hy : 0 < dist x y)
    {γ η : ℝ → X} (hγ : IsShortestOn γ (Icc 0 (dist x y))) (hη : IsShortestOn η (Icc 0 (dist x z)))
    (h0 : γ 0 = x) (h0' : η 0 = x) (h1 : γ (dist x y) = y) (h1' : η (dist x c) = c) :
    upperAngle γ η ≤ triangleAngle κ x y z := by
  have hT := isModelTriangle_dist_left hper
  have p1 : √κ * (dist x y + dist y c + dist c x) < 2 * π := by
    refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hper
    linarith [dist_triangle y z c, dist_comm c x, dist_comm z c, dist_comm z x]
  have p2 : √κ * (dist c z + dist z y + dist y c) < 2 * π := by
    refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hper
    linarith [dist_triangle y x c, dist_comm y x, dist_comm z y, dist_comm z x]
  have t1 := isModelTriangle_dist_left p1
  have t2 := isModelTriangle_dist_left p2
  have hle := h γ η hγ (hη.mono (Icc_subset_Icc_right
    (by linarith [dist_nonneg (x := c) (y := z)])))
    h0 h0' h1 h1' hy hx p1
  rcases (dist_nonneg (x := c) (y := z)).eq_or_lt with hz | hz
  · rwa [← dist_eq_zero.1 hz.symm]
  refine hle.trans ?_
  rw [← hc] at hT
  rw [triangleAngle, triangleAngle, ← hc, ← le_cevianDist_iff_compAngle_le hT hy hx hz.le t1]
  rcases (dist_nonneg (x := c) (y := y)).eq_or_lt with hcy | hcy
  · rw [dist_comm y c, ← hcy]; exact cevianDist_nonneg _ _ _ _ _
  have := hfoot hz hcy
  rw [triangleAngle, triangleAngle, compAngle_comm, compAngle_comm _ (dist c z)] at this
  rw [dist_comm y c, le_cevianDist_iff_pi_le hT hx hz hcy ?_ ?_]
  · rwa [dist_comm x c, dist_comm y z]
  · rw [dist_comm c y]; exact t1.rotate.swap.rotate.swap.rotate.swap
  · rw [dist_comm y z]; exact t2.swap

/-- **Gluing of triangles, the angle at the vertex opposite to the subdivided side.** -/
theorem AngleLE.add_apex (hseg : ∀ x y : X, √κ * dist x y < π → ∃ γ :
    ℝ → X, IsGeodesicSegment γ x y)
    (hc : dist x c + dist c z = dist x z) (h₁ : AngleLE κ y x c) (h₂ : AngleLE κ y z c)
    (hfoot : 0 < dist c x → 0 < dist c z → 0 < dist c y →
      π ≤ triangleAngle κ c x y + triangleAngle κ c z y) : AngleLE κ y x z := by
  intro γ η hγ hη h0 h0' h1 h1' hx hz hper
  have hT := isModelTriangle_dist_left hper
  have p1 : √κ * (dist y x + dist x c + dist c y) < 2 * π := by
    refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hper
    linarith [dist_triangle c z y]
  have p2 : √κ * (dist y z + dist z c + dist c y) < 2 * π := by
    refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hper
    linarith [dist_triangle c x y, dist_comm c z, dist_comm c x, dist_comm y x, dist_comm y z]
  have t1 := isModelTriangle_dist_left p1
  have t2 := isModelTriangle_dist_left p2
  rcases (dist_nonneg (x := c) (y := x)).eq_or_lt with hcx | hcx
  · obtain rfl := dist_eq_zero.1 hcx.symm
    exact h₂.symm γ η hγ hη h0 h0' h1 h1' hx hz hper
  rcases (dist_nonneg (x := c) (y := z)).eq_or_lt with hcz | hcz
  · obtain rfl := dist_eq_zero.1 hcz.symm
    exact h₁ γ η hγ hη h0 h0' h1 h1' hx hz hper
  rcases (dist_nonneg (x := c) (y := y)).eq_or_lt with hcy | hcy
  · obtain rfl := dist_eq_zero.1 hcy.symm
    have : triangleAngle κ c x z = π := by
      rw [triangleAngle, compAngle_eq_pi_iff hT hx hz, dist_comm c x, hc]
    rw [this]
    exact upperAngle_le_pi _ _
  rw [dist_comm] at hcy
  obtain ⟨γ₃, g₃⟩ := hseg y c t1.lt₂
  obtain ⟨ζ, z1, z0, zy, -⟩ := exists_isShortestOn g₃
  have k := upperAngle_le_add hx hcy hz hγ z1 hη (h0.trans z0.symm) (z0.trans h0'.symm)
  have k1 := h₁ γ ζ hγ z1 h0 z0 h1 zy hx hcy p1
  have k2 := h₂ η ζ hη z1 h0' z0 h1' zy hz hcy p2
  rw [upperAngle_comm ζ] at k
  refine (k.trans (add_le_add k1 k2)).trans ?_
  have hf := hfoot hcx hcz (by rwa [dist_comm])
  rw [triangleAngle, triangleAngle] at hf ⊢
  rw [triangleAngle, ← hc]
  rw [← hc] at hT
  have := compAngle_add_compAngle_le t1 (dist_comm c z ▸ t2) hT hx hz hcy (by rwa [dist_comm]) hcz
    (by rwa [dist_comm x c, dist_comm y c, dist_comm y x, dist_comm y z])
  rwa [dist_comm z c]

end TopComb.LengthSpaces
