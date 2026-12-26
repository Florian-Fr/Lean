module

public import TopComb.LengthSpaces.ComparisonAngle
public import TopComb.LengthSpaces.Geodesics
public import TauCeti.Topology.MetricSpace.CATZero
public import TauCeti.Topology.MetricSpace.CBBZero

/-!
# Curvature bounds for metric spaces

Let `κ` be a real number. A metric space has curvature at most `κ` in the large, or is a CAT(κ)
space, if the distance from a vertex of a geodesic triangle to a point of the opposite side is at
most the corresponding distance in a triangle with the same side lengths in the plane of constant
curvature `κ`. It has curvature at least `κ` in the large, or is a CBB(κ) space, if this distance is
at least the distance in the plane. This file contains the definitions, in the large and locally,
and their first properties.

## The definition

The distance in the model plane is `cevianDist κ a b p q` (`TopComb.LengthSpaces.ComparisonAngle`),
an explicit function of the lengths `a`, `b` of the sides at the vertex and of the parts `p`, `q`
into which the point divides the opposite side. A point `m` of a shortest path from `x` to `y` is
described by `dist x m + dist m y = dist x y`. So the comparison is an inequality between the
distances of four points:

`dist z m ≤ cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y)`.

It is required for triangles of perimeter less than `2π / √κ` if `κ > 0`; for `κ ≤ 0` the condition
`√κ * perimeter < 2 * π` is empty, because `√κ = 0`. This is the triangle condition of D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Definitions 4.1.9, 4.6.2, 4.6.6 and 9.1.1.

* `IsCATOn κ U`, `IsCBBOn κ U`: the comparison for triangles with vertices in the set `U`; points of
  `U` at distance less than `π / √κ` are joined by a geodesic segment of the space. Both conditions
  pass to subsets.
* `IsCATSpace κ X`, `IsCBBSpace κ X`: the comparison for the whole space.
* `CurvatureLE κ X`, `CurvatureGE κ X`: every point has a neighbourhood `U` with `IsCATOn κ U` or
  `IsCBBOn κ U`.

## Main results

* `isCATSpace_zero_iff`, `isCBBSpace_zero_iff`: for `κ = 0` these are the classes of TauCeti.
* `IsCATOn.pi_le_add`, `IsCATOn.compAngle_le`, `IsCATOn.compAngle_le_compAngle`: comparison of
  angles, and comparison for two points on two sides; the same for `IsCBBOn`.
* `isCATOn_iff_pi_le`, `isCATOn_iff_compAngle_le`, `isCBBOn_iff_le_pi`, `isCBBOn_iff_le_compAngle`:
  these conditions are equivalent to the definition.
* `IsCATOn.mono_curvature`, `IsCBBOn.anti_curvature`: a bound `κ` implies the weaker bounds.
* `IsCATOn.image`, `IsCBBOn.image`: a dilation with factor `l` changes the bound `κ` to `κ / l ^ 2`.
-/

@[expose] public section

open Real Set TauCeti

namespace TopComb.LengthSpaces

variable {X : Type*} [PseudoMetricSpace X] {κ κ' : ℝ} {U V : Set X}

/-! ### Definitions -/

/-- **Curvature at most `κ` on a set `U`** in the sense of comparison triangles: two points of `U`
at distance less than `π / √κ` are joined by a geodesic segment of `X`, and for `x`, `y`, `z` in `U`
such that the triangle has perimeter less than `2π / √κ`, a point `m` between `x` and `y` is at most
as far from `z` as the corresponding point in the triangle with the same sides in the plane of
curvature `κ`. For `κ ≤ 0` there is no condition on the distances and perimeters. -/
structure IsCATOn (κ : ℝ) (U : Set X) : Prop where
  exists_isGeodesicSegment {x y : X} (hx : x ∈ U) (hy : y ∈ U) (h : √κ * dist x y < π) :
    ∃ γ : ℝ → X, IsGeodesicSegment γ x y
  dist_le {x y z m : X} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hm : dist x m + dist m y = dist x y)
    (h : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    dist z m ≤ cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y)

/-- **Curvature at least `κ` on a set `U`** in the sense of comparison triangles: two points of `U`
at distance less than `π / √κ` are joined by a geodesic segment of `X`, and for `x`, `y`, `z` in `U`
such that the triangle has perimeter less than `2π / √κ`, a point `m` between `x` and `y` is at
least as far from `z` as the corresponding point in the triangle with the same sides in the plane of
curvature `κ`. For `κ ≤ 0` there is no condition on the distances and perimeters. -/
structure IsCBBOn (κ : ℝ) (U : Set X) : Prop where
  exists_isGeodesicSegment {x y : X} (hx : x ∈ U) (hy : y ∈ U) (h : √κ * dist x y < π) :
    ∃ γ : ℝ → X, IsGeodesicSegment γ x y
  le_dist {x y z m : X} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hm : dist x m + dist m y = dist x y)
    (h : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y) ≤ dist z m

/-- **CAT(κ) spaces**, or spaces of curvature at most `κ` in the large (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Definition 4.6.6): the triangle comparison holds for
all triangles of perimeter less than `2π / √κ`. For `κ = 0` this is TauCeti's `IsCATZeroSpace`
(`isCATSpace_zero_iff`). -/
class IsCATSpace (κ : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop where
  isCATOn_univ : IsCATOn κ (univ : Set X)

/-- **CBB(κ) spaces**, or spaces of curvature at least `κ` in the large (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Definition 4.6.6): the triangle comparison holds for
all triangles of perimeter less than `2π / √κ`. For `κ = 0` this is TauCeti's `IsCBBZeroSpace`
(`isCBBSpace_zero_iff`).

For `κ > 0` the definition contains no bound for the diameter. Lines, rays, segments longer than
`π / √κ` and circles longer than `2π / √κ` satisfy it, because their triangles of perimeter less
than `2π / √κ` are degenerate; some authors exclude these spaces. A statement that needs
`dist x y ≤ π / √κ` has this inequality as a hypothesis. -/
class IsCBBSpace (κ : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop where
  isCBBOn_univ : IsCBBOn κ (univ : Set X)

/-- **Spaces of curvature at most `κ`** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Definitions 4.6.2 and 9.1.1): every point has a neighbourhood in which the triangle
comparison with the plane of curvature `κ` holds. -/
class CurvatureLE (κ : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop where
  exists_isCATOn (p : X) : ∃ U ∈ nhds p, IsCATOn κ U

/-- **Spaces of curvature at least `κ`** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Definition 4.6.2): every point has a neighbourhood in which the triangle comparison
with the plane of curvature `κ` holds. -/
class CurvatureGE (κ : ℝ) (X : Type*) [PseudoMetricSpace X] : Prop where
  exists_isCBBOn (p : X) : ∃ U ∈ nhds p, IsCBBOn κ U

theorem IsCATOn.mono (h : IsCATOn κ V) (hUV : U ⊆ V) : IsCATOn κ U :=
  ⟨fun hx hy => h.exists_isGeodesicSegment (hUV hx) (hUV hy),
    fun hx hy hz => h.dist_le (hUV hx) (hUV hy) (hUV hz)⟩

theorem IsCBBOn.mono (h : IsCBBOn κ V) (hUV : U ⊆ V) : IsCBBOn κ U :=
  ⟨fun hx hy => h.exists_isGeodesicSegment (hUV hx) (hUV hy),
    fun hx hy hz => h.le_dist (hUV hx) (hUV hy) (hUV hz)⟩

theorem IsCATSpace.isCATOn [h : IsCATSpace κ X] (U : Set X) : IsCATOn κ U :=
  h.isCATOn_univ.mono (subset_univ U)

theorem IsCBBSpace.isCBBOn [h : IsCBBSpace κ X] (U : Set X) : IsCBBOn κ U :=
  h.isCBBOn_univ.mono (subset_univ U)

instance (priority := 100) IsCATSpace.curvatureLE [IsCATSpace κ X] : CurvatureLE κ X :=
  ⟨fun _ => ⟨univ, Filter.univ_mem, IsCATSpace.isCATOn _⟩⟩

instance (priority := 100) IsCBBSpace.curvatureGE [IsCBBSpace κ X] : CurvatureGE κ X :=
  ⟨fun _ => ⟨univ, Filter.univ_mem, IsCBBSpace.isCBBOn _⟩⟩

theorem CurvatureLE.exists_ball [CurvatureLE κ X] (p : X) :
    ∃ r > 0, IsCATOn κ (Metric.ball p r) := by
  obtain ⟨U, hU, h⟩ := CurvatureLE.exists_isCATOn (κ := κ) p
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  exact ⟨r, hr, h.mono hrU⟩

theorem CurvatureGE.exists_ball [CurvatureGE κ X] (p : X) :
    ∃ r > 0, IsCBBOn κ (Metric.ball p r) := by
  obtain ⟨U, hU, h⟩ := CurvatureGE.exists_isCBBOn (κ := κ) p
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  exact ⟨r, hr, h.mono hrU⟩

/-- For `κ ≤ 0` a CAT(κ) space is a geodesic space. -/
theorem IsCATSpace.isGeodesicSpace [IsCATSpace κ X] (hκ : κ ≤ 0) : IsGeodesicSpace X :=
  ⟨fun x y => (IsCATSpace.isCATOn (κ := κ) univ).exists_isGeodesicSegment (mem_univ x) (mem_univ y)
    (by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; exact pi_pos)⟩

/-- For `κ ≤ 0` a CBB(κ) space is a geodesic space. -/
theorem IsCBBSpace.isGeodesicSpace [IsCBBSpace κ X] (hκ : κ ≤ 0) : IsGeodesicSpace X :=
  ⟨fun x y => (IsCBBSpace.isCBBOn (κ := κ) univ).exists_isGeodesicSegment (mem_univ x) (mem_univ y)
    (by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; exact pi_pos)⟩

/-! ### Triangles in a metric space -/

/-- The sides `[z, x]`, `[x, y]`, `[z, y]` of a triangle of small perimeter are the sides of a
triangle in the model plane. -/
theorem isModelTriangle_dist {x y z : X} (h : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    IsModelTriangle κ (dist z x) (dist x y) (dist z y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dist_comm x y, add_comm]; exact dist_triangle _ _ _
  · rw [dist_comm z x]; exact dist_triangle _ _ _
  · exact dist_triangle _ _ _
  · rw [dist_comm z y]
    convert h using 2
    ring

theorem isModelTriangle_dist_add {x y z m : X} (hm : dist x m + dist m y = dist x y)
    (h : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    IsModelTriangle κ (dist z x) (dist x m + dist m y) (dist z y) := by
  rw [hm]; exact isModelTriangle_dist h

/-- A point `m` between `x` and `y` cuts off a triangle of at most the same perimeter. -/
theorem perimeter_left_lt {x y z m : X} (hm : dist x m + dist m y = dist x y)
    (h : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    √κ * (dist x m + dist m z + dist z x) < 2 * π := by
  refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt h
  linarith [dist_triangle m y z]

theorem perimeter_swap {x y z : X} (h : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    √κ * (dist y x + dist x z + dist z y) < 2 * π := by
  rw [dist_comm y x, dist_comm x z, dist_comm z y]
  convert h using 2
  ring

theorem perimeter_rotate {x y z : X} (h : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    √κ * (dist y z + dist z x + dist x y) < 2 * π := by
  convert h using 2
  ring

theorem between_swap {x y m : X} (hm : dist x m + dist m y = dist x y) :
    dist y m + dist m x = dist y x := by
  rw [dist_comm y m, dist_comm m x, dist_comm y x, add_comm, hm]

/-- The comparison in a CAT(κ) space for a point of a geodesic segment. -/
theorem IsCATOn.dist_apply_le (h : IsCATOn κ U) {x y z : X} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) {γ : ℝ → X} (hγ : IsGeodesicSegment γ x y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist z (γ t) ≤ cevianDist κ (dist z x) (dist z y) (t * dist x y) ((1 - t) * dist x y) := by
  have := h.dist_le hx hy hz (hγ.dist_add_dist ht) hp
  rwa [hγ.dist_source_apply ht, hγ.dist_apply_target ht] at this

/-- The comparison in a CBB(κ) space for a point of a geodesic segment. -/
theorem IsCBBOn.le_dist_apply (h : IsCBBOn κ U) {x y z : X} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) {γ : ℝ → X} (hγ : IsGeodesicSegment γ x y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cevianDist κ (dist z x) (dist z y) (t * dist x y) ((1 - t) * dist x y) ≤ dist z (γ t) := by
  have := h.le_dist hx hy hz (hγ.dist_add_dist ht) hp
  rwa [hγ.dist_source_apply ht, hγ.dist_apply_target ht] at this

/-! ### The case `κ = 0` -/

private theorem cevianDist_zero_sq {x y z m : X} (hm : dist x m + dist m y = dist x y)
    (h : 0 < dist x y) :
    cevianDist 0 (dist z x) (dist z y) (dist x m) (dist m y) ^ 2 =
      (1 - dist x m / dist x y) * dist z x ^ 2 + dist x m / dist x y * dist z y ^ 2 -
        dist x m / dist x y * (1 - dist x m / dist x y) * dist x y ^ 2 := by
  have h1 := dist_nonneg (x := m) (y := y)
  have h2 : dist x m / dist x y ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h).2 (by linarith)⟩
  have h3 := cevianDist_zero_left_sq (a := dist z x) (b := dist z y) (d := dist x y) h2
    (by rw [dist_comm x y, add_comm]; exact dist_triangle _ _ _)
    (by rw [dist_comm z x]; exact dist_triangle _ _ _) (dist_triangle _ _ _)
  rwa [sub_mul, one_mul, div_mul_cancel₀ _ h.ne', show dist x y - dist x m = dist m y by linarith]
    at h3

/-- **CAT(0) spaces are TauCeti's CAT(0) spaces**, which are defined by the inequality of Bruhat and
Tits for midpoints. -/
theorem isCATSpace_zero_iff {X : Type*} [MetricSpace X] : IsCATSpace 0 X ↔ IsCATZeroSpace X := by
  constructor
  · intro h
    have := h.isGeodesicSpace le_rfl
    refine { toIsGeodesicSpace := this, dist_sq_le_of_dist_eq_half := fun {x y m} hx hy z => ?_ }
    have hm : dist x m + dist m y = dist x y := by rw [hx, hy, add_halves]
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
    · have h1 : x = y := dist_eq_zero.1 h0.symm
      have h2 : x = m := dist_eq_zero.1 (by rw [hx, ← h0, zero_div])
      subst h1 h2
      simp
    have h1 := h.isCATOn_univ.dist_le (mem_univ x) (mem_univ y) (mem_univ z) hm
      (by rw [sqrt_zero, zero_mul]; positivity)
    have h2 := pow_le_pow_left₀ dist_nonneg h1 2
    rw [cevianDist_zero_sq hm h0, hx, div_right_comm, div_self h0.ne'] at h2
    linarith
  · intro h
    refine ⟨⟨fun {x y} _ _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y,
      fun {x y z m} _ _ _ hm hp => ?_⟩⟩
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
    · have h1 : x = y := dist_eq_zero.1 h0.symm
      have h3 := dist_nonneg (x := m) (y := y)
      have h2 : x = m := dist_eq_zero.1 (le_antisymm (by linarith) dist_nonneg)
      subst h1 h2
      have h4 := isModelTriangle_dist (κ := 0) (x := x) (y := x) (z := z) hp
      rw [dist_self, IsModelTriangle.cevianDist_zero_left_part (q := 0) (by simpa using h4)]
    obtain ⟨γ, hγ, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq hm
    refine le_of_sq_le_sq ?_ (cevianDist_nonneg _ _ _ _ _)
    rw [cevianDist_zero_sq hm h0, hγ.dist_source_apply ht, mul_div_cancel_right₀ _ h0.ne']
    exact hγ.dist_sq_le z ht

/-- **CBB(0) spaces are TauCeti's CBB(0) spaces**, which are defined by the reverse of the
inequality of Bruhat and Tits for midpoints. -/
theorem isCBBSpace_zero_iff {X : Type*} [MetricSpace X] : IsCBBSpace 0 X ↔ IsCBBZeroSpace X := by
  constructor
  · intro h
    have := h.isGeodesicSpace le_rfl
    refine { toIsGeodesicSpace := this, le_dist_sq_of_dist_eq_half := fun {x y m} hx hy z => ?_ }
    have hm : dist x m + dist m y = dist x y := by rw [hx, hy, add_halves]
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
    · have h1 : x = y := dist_eq_zero.1 h0.symm
      have h2 : x = m := dist_eq_zero.1 (by rw [hx, ← h0, zero_div])
      subst h1 h2
      simp
    have h1 := h.isCBBOn_univ.le_dist (mem_univ x) (mem_univ y) (mem_univ z) hm
      (by rw [sqrt_zero, zero_mul]; positivity)
    have h2 := pow_le_pow_left₀ (cevianDist_nonneg _ _ _ _ _) h1 2
    rw [cevianDist_zero_sq hm h0, hx, div_right_comm, div_self h0.ne'] at h2
    linarith
  · intro h
    refine ⟨⟨fun {x y} _ _ _ => IsGeodesicSpace.exists_isGeodesicSegment x y,
      fun {x y z m} _ _ _ hm hp => ?_⟩⟩
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
    · have h1 : x = y := dist_eq_zero.1 h0.symm
      have h3 := dist_nonneg (x := m) (y := y)
      have h2 : x = m := dist_eq_zero.1 (le_antisymm (by linarith) dist_nonneg)
      subst h1 h2
      have h4 := isModelTriangle_dist (κ := 0) (x := x) (y := x) (z := z) hp
      rw [dist_self, IsModelTriangle.cevianDist_zero_left_part (q := 0) (by simpa using h4)]
    obtain ⟨γ, hγ, t, ht, rfl⟩ := exists_isGeodesicSegment_apply_eq hm
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [cevianDist_zero_sq hm h0, hγ.dist_source_apply ht, mul_div_cancel_right₀ _ h0.ne']
    exact hγ.le_dist_sq z ht

instance {X : Type*} [MetricSpace X] [h : IsCATZeroSpace X] : IsCATSpace 0 X :=
    isCATSpace_zero_iff.2 h

instance {X : Type*} [MetricSpace X] [h : IsCBBZeroSpace X] : IsCBBSpace 0 X :=
    isCBBSpace_zero_iff.2 h

/-! ### Comparison of angles -/

section Angles

variable {x y z m a b a' b' p : X}

private theorem parts_isModelTriangle (hm : dist x m + dist m y = dist x y)
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    IsModelTriangle κ (dist z m) (dist x m) (dist z x) ∧
      IsModelTriangle κ (dist z m) (dist m y) (dist z y) := by
  constructor
  · rw [dist_comm x m]
    exact isModelTriangle_dist (perimeter_swap (perimeter_left_lt hm hp))
  · refine isModelTriangle_dist ?_
    refine (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg κ)).trans_lt hp
    linarith [dist_triangle_right z m x, dist_comm x m, dist_comm m x]

/-- **Adjacent comparison angles for curvature at most `κ`**: at a point `m ≠ z` strictly between
`x` and `y` the comparison angles towards `z` add up to at least `π`. -/
theorem IsCATOn.pi_le_add (h : IsCATOn κ U) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hm : dist x m + dist m y = dist x y) (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π)
    (hxm : 0 < dist x m) (hym : 0 < dist m y) (hzm : 0 < dist z m) :
    π ≤ compAngle κ (dist z m) (dist x m) (dist z x) +
    compAngle κ (dist z m) (dist m y) (dist z y) :=
  (le_cevianDist_iff_pi_le (isModelTriangle_dist_add hm hp) hxm hym hzm
    (parts_isModelTriangle hm hp).1
    (parts_isModelTriangle hm hp).2).1 (h.dist_le hx hy hz hm hp)

/-- **Adjacent comparison angles for curvature at least `κ`**: at a point `m ≠ z` strictly between
`x` and `y` the comparison angles towards `z` add up to at most `π`. -/
theorem IsCBBOn.add_le_pi (h : IsCBBOn κ U) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hm : dist x m + dist m y = dist x y) (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π)
    (hxm : 0 < dist x m) (hym : 0 < dist m y) (hzm : 0 < dist z m) :
    compAngle κ (dist z m) (dist x m) (dist z x) + compAngle κ (dist z m) (dist m y) (dist z y)
      ≤ π :=
  (cevianDist_le_iff_le_pi (isModelTriangle_dist_add hm hp) hxm hym hzm
    (parts_isModelTriangle hm hp).1
    (parts_isModelTriangle hm hp).2).1 (h.le_dist hx hy hz hm hp)

private theorem hinge_isModelTriangle (ha : dist p a' + dist a' a = dist p a)
    (hp : √κ * (dist p a + dist a b + dist b p) < 2 * π) :
    IsModelTriangle κ (dist p a') (dist p b) (dist a' b) := by
  have h := isModelTriangle_dist (perimeter_left_lt ha hp)
  rw [dist_comm p b, dist_comm a' b]
  exact h.swap

/-- **Monotonicity of comparison angles for curvature at most `κ`.** If `a'` lies between `p` and
`a`, the comparison angle at `p` of the triangle with the vertices `p`, `a'`, `b` is at most that of
the triangle with the vertices `p`, `a`, `b`. -/
theorem IsCATOn.compAngle_le (h : IsCATOn κ U) (hpU : p ∈ U) (haU : a ∈ U) (hbU : b ∈ U)
    (ha : dist p a' + dist a' a = dist p a) (hp : √κ * (dist p a + dist a b + dist b p) < 2 * π)
    (hb : 0 < dist p b) (ha' : 0 < dist p a') :
    compAngle κ (dist p a') (dist p b) (dist a' b) ≤
    compAngle κ (dist p a) (dist p b) (dist a b) := by
  have h1 := h.dist_le hpU haU hbU ha hp
  have h2 := isModelTriangle_dist_add ha hp
  have h3 := (hinge_isModelTriangle ha hp).swap
  rw [dist_comm p b, dist_comm a' b] at h3
  rw [dist_comm] at hb
  rw [le_cevianDist_iff_compAngle_le h2 hb ha' dist_nonneg h3, ha] at h1
  rwa [compAngle_comm, compAngle_comm _ (dist p a), dist_comm p b, dist_comm a' b, dist_comm a b]

/-- **Monotonicity of comparison angles for curvature at least `κ`.** If `a'` lies between `p` and
`a`, the comparison angle at `p` of the triangle with the vertices `p`, `a'`, `b` is at least that
of the triangle with the vertices `p`, `a`, `b`. -/
theorem IsCBBOn.le_compAngle (h : IsCBBOn κ U) (hpU : p ∈ U) (haU : a ∈ U) (hbU : b ∈ U)
    (ha : dist p a' + dist a' a = dist p a) (hp : √κ * (dist p a + dist a b + dist b p) < 2 * π)
    (hb : 0 < dist p b) (ha' : 0 < dist p a') :
    compAngle κ (dist p a) (dist p b) (dist a b) ≤
    compAngle κ (dist p a') (dist p b) (dist a' b) := by
  have h1 := h.le_dist hpU haU hbU ha hp
  have h2 := isModelTriangle_dist_add ha hp
  have h3 := (hinge_isModelTriangle ha hp).swap
  rw [dist_comm p b, dist_comm a' b] at h3
  rw [dist_comm] at hb
  rw [cevianDist_le_iff_le_compAngle h2 hb ha' dist_nonneg h3, ha] at h1
  rwa [compAngle_comm, compAngle_comm _ (dist p a'), dist_comm p b, dist_comm a' b, dist_comm a b]

/-- **Comparison for two points on two sides, for curvature at most `κ`** (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Definition 4.3.1 and Exercise 4.3.8). If `a'` lies
between `p` and `a`, and `b'` between `p` and `b`, the comparison angle at `p` for `a'`, `b'` is at
most that for `a`, `b`. The point `a'` has to belong to the set `U`. -/
theorem IsCATOn.compAngle_le_compAngle (h : IsCATOn κ U) (hpU : p ∈ U) (haU : a ∈ U) (hbU : b ∈ U)
    (haU' : a' ∈ U) (ha : dist p a' + dist a' a = dist p a) (hb : dist p b' + dist b' b = dist p b)
    (hp : √κ * (dist p a + dist a b + dist b p) < 2 * π) (ha' : 0 < dist p a')
    (hb' : 0 < dist p b') :
    compAngle κ (dist p a') (dist p b') (dist a' b') ≤
    compAngle κ (dist p a) (dist p b) (dist a b) := by
  have hb0 : 0 < dist p b := by linarith [dist_nonneg (x := b') (y := b)]
  refine le_trans ?_ (h.compAngle_le hpU haU hbU ha hp hb0 ha')
  have hp' : √κ * (dist p b + dist b a' + dist a' p) < 2 * π := by
    have := perimeter_rotate (perimeter_rotate (perimeter_swap (perimeter_left_lt ha hp)))
    convert this using 2
    ring
  have := h.compAngle_le hpU hbU haU' hb hp' ha' hb'
  rwa [compAngle_comm, compAngle_comm _ (dist p b), dist_comm b' a', dist_comm b a'] at this

/-- **Comparison for two points on two sides, for curvature at least `κ`** (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Definition 4.3.1 and Exercise 4.3.8). If `a'` lies
between `p` and `a`, and `b'` between `p` and `b`, the comparison angle at `p` for `a'`, `b'` is at
least that for `a`, `b`. The point `a'` has to belong to the set `U`. -/
theorem IsCBBOn.compAngle_le_compAngle (h : IsCBBOn κ U) (hpU : p ∈ U) (haU : a ∈ U) (hbU : b ∈ U)
    (haU' : a' ∈ U) (ha : dist p a' + dist a' a = dist p a) (hb : dist p b' + dist b' b = dist p b)
    (hp : √κ * (dist p a + dist a b + dist b p) < 2 * π) (ha' : 0 < dist p a')
    (hb' : 0 < dist p b') :
    compAngle κ (dist p a) (dist p b) (dist a b) ≤
    compAngle κ (dist p a') (dist p b') (dist a' b') := by
  have hb0 : 0 < dist p b := by linarith [dist_nonneg (x := b') (y := b)]
  refine (h.le_compAngle hpU haU hbU ha hp hb0 ha').trans ?_
  have hp' : √κ * (dist p b + dist b a' + dist a' p) < 2 * π := by
    have := perimeter_rotate (perimeter_rotate (perimeter_swap (perimeter_left_lt ha hp)))
    convert this using 2
    ring
  have := h.le_compAngle hpU hbU haU' hb hp' ha' hb'
  rwa [compAngle_comm, compAngle_comm _ (dist p b'), dist_comm b' a', dist_comm b a'] at this

end Angles

/-! ### Equivalent conditions -/

section Equivalence

/-- The comparison holds with equality if `m` has distance zero from the vertex `x`. -/
theorem dist_eq_cevianDist_of_left {x y z m : X} (hm : dist x m + dist m y = dist x y)
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) (h0 : dist x m = 0) :
    dist z m = cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y) := by
  have h1 := isModelTriangle_dist_add hm hp
  rw [h0] at h1 ⊢
  rw [h1.cevianDist_zero_left_part]
  refine le_antisymm ?_ ?_
  · linarith [dist_triangle z x m]
  · linarith [dist_triangle z m x, dist_comm m x]

private theorem cevianDist_dist_swap {x y z m : X} (hm : dist x m + dist m y = dist x y)
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y) =
      cevianDist κ (dist z y) (dist z x) (dist y m) (dist m x) := by
  rw [(isModelTriangle_dist_add hm hp).cevianDist_swap dist_nonneg dist_nonneg, dist_comm m y,
    dist_comm x m]

/-- The comparison holds with equality if `m` has distance zero from the vertex `y`. -/
theorem dist_eq_cevianDist_of_right {x y z m : X} (hm : dist x m + dist m y = dist x y)
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) (h0 : dist m y = 0) :
    dist z m = cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y) := by
  rw [cevianDist_dist_swap hm hp]
  exact dist_eq_cevianDist_of_left (between_swap hm) (perimeter_swap hp) (by rwa [dist_comm])

/-- **The angle form of the bound `≤ κ`.** Curvature at most `κ` on `U` means: short segments exist,
and at every point `m ≠ z` strictly between `x` and `y` the comparison angles towards `z` add up to
at least `π`. -/
theorem isCATOn_iff_pi_le : IsCATOn κ U ↔
    (∀ x ∈ U, ∀ y ∈ U, √κ * dist x y < π → ∃ γ : ℝ → X, IsGeodesicSegment γ x y) ∧
    ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ m, dist x m + dist m y = dist x y →
      √κ * (dist x y + dist y z + dist z x) < 2 * π → 0 < dist x m → 0 < dist m y → 0 < dist z m →
      π ≤ compAngle κ (dist z m) (dist x m) (dist z x) +
        compAngle κ (dist z m) (dist m y) (dist z y) := by
  refine ⟨fun h => ⟨fun x hx y hy => h.exists_isGeodesicSegment hx hy,
    fun x hx y hy z hz m hm hp => h.pi_le_add hx hy hz hm hp⟩, fun h => ⟨fun hx hy => h.1 _ hx _ hy,
    fun {x y z m} hx hy hz hm hp => ?_⟩⟩
  rcases (dist_nonneg (x := x) (y := m)).eq_or_lt with h1 | h1
  · exact (dist_eq_cevianDist_of_left hm hp h1.symm).le
  rcases (dist_nonneg (x := m) (y := y)).eq_or_lt with h2 | h2
  · exact (dist_eq_cevianDist_of_right hm hp h2.symm).le
  rcases (dist_nonneg (x := z) (y := m)).eq_or_lt with h3 | h3
  · rw [← h3]; exact cevianDist_nonneg _ _ _ _ _
  exact (le_cevianDist_iff_pi_le (isModelTriangle_dist_add hm hp) h1 h2 h3
    (parts_isModelTriangle hm hp).1
    (parts_isModelTriangle hm hp).2).2 (h.2 x hx y hy z hz m hm hp h1 h2 h3)

/-- **The angle form of the bound `≥ κ`.** Curvature at least `κ` on `U` means: short segments
exist, and at every point `m ≠ z` strictly between `x` and `y` the comparison angles towards `z` add
up to at most `π`. -/
theorem isCBBOn_iff_le_pi : IsCBBOn κ U ↔
    (∀ x ∈ U, ∀ y ∈ U, √κ * dist x y < π → ∃ γ : ℝ → X, IsGeodesicSegment γ x y) ∧
    ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ m, dist x m + dist m y = dist x y →
      √κ * (dist x y + dist y z + dist z x) < 2 * π → 0 < dist x m → 0 < dist m y → 0 < dist z m →
      compAngle κ (dist z m) (dist x m) (dist z x) +
        compAngle κ (dist z m) (dist m y) (dist z y) ≤ π := by
  refine ⟨fun h => ⟨fun x hx y hy => h.exists_isGeodesicSegment hx hy,
    fun x hx y hy z hz m hm hp => h.add_le_pi hx hy hz hm hp⟩, fun h => ⟨fun hx hy => h.1 _ hx _ hy,
    fun {x y z m} hx hy hz hm hp => ?_⟩⟩
  rcases (dist_nonneg (x := x) (y := m)).eq_or_lt with h1 | h1
  · exact (dist_eq_cevianDist_of_left hm hp h1.symm).ge
  rcases (dist_nonneg (x := m) (y := y)).eq_or_lt with h2 | h2
  · exact (dist_eq_cevianDist_of_right hm hp h2.symm).ge
  rcases (dist_nonneg (x := z) (y := m)).eq_or_lt with h3 | h3
  · -- The point `m` has distance zero from `z`; the triangle is degenerate.
    have e1 : dist z x = dist x m := by
      refine le_antisymm ?_ ?_
      · linarith [dist_triangle z m x, dist_comm x m]
      · linarith [dist_triangle_left x m z, dist_comm z x]
    have e2 : dist z y = dist m y := by
      refine le_antisymm ?_ ?_
      · linarith [dist_triangle z m y]
      · linarith [dist_triangle_left m y z]
    have h4 := isModelTriangle_dist_add hm hp
    rw [e1, e2] at h4 ⊢
    rw [← h3]
    exact h4.cevianDist_self.le
  exact (cevianDist_le_iff_le_pi (isModelTriangle_dist_add hm hp) h1 h2 h3
    (parts_isModelTriangle hm hp).1
    (parts_isModelTriangle hm hp).2).2 (h.2 x hx y hy z hz m hm hp h1 h2 h3)

/-- **The monotonicity form of the bound `≤ κ`.** Curvature at most `κ` on `U` means: short segments
exist, and the comparison angle at `p` of a triangle with vertices `p`, `a`, `b` does not increase
if `a` moves towards `p` on a shortest path. -/
theorem isCATOn_iff_compAngle_le : IsCATOn κ U ↔
    (∀ x ∈ U, ∀ y ∈ U, √κ * dist x y < π → ∃ γ : ℝ → X, IsGeodesicSegment γ x y) ∧
    ∀ p ∈ U, ∀ a ∈ U, ∀ b ∈ U, ∀ a', dist p a' + dist a' a = dist p a →
      √κ * (dist p a + dist a b + dist b p) < 2 * π → 0 < dist p b → 0 < dist p a' →
      compAngle κ (dist p a') (dist p b) (dist a' b) ≤
      compAngle κ (dist p a) (dist p b) (dist a b) := by
  refine ⟨fun h => ⟨fun x hx y hy => h.exists_isGeodesicSegment hx hy,
    fun p hp a ha b hb a' ha' hper => h.compAngle_le hp ha hb ha' hper⟩,
    fun h => ⟨fun hx hy => h.1 _ hx _ hy, fun {x y z m} hx hy hz hm hp => ?_⟩⟩
  rcases (dist_nonneg (x := x) (y := m)).eq_or_lt with h1 | h1
  · exact (dist_eq_cevianDist_of_left hm hp h1.symm).le
  have h4 := isModelTriangle_dist_add hm hp
  rcases (dist_nonneg (x := z) (y := x)).eq_or_lt with h2 | h2
  · have e := h4.abs_sub_le_cevianDist dist_nonneg dist_nonneg
    rw [← h2, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at e
    rw [← h2]
    linarith [dist_triangle z x m]
  have h3 := h.2 x hx y hy z hz m hm hp (by rwa [dist_comm]) h1
  have h5 := (hinge_isModelTriangle hm hp).swap
  rw [dist_comm x z, dist_comm m z] at h5
  rw [le_cevianDist_iff_compAngle_le h4 h2 h1 dist_nonneg h5, hm]
  rwa [compAngle_comm, compAngle_comm _ (dist x y), dist_comm x z, dist_comm m z, dist_comm y z]
    at h3

/-- **The monotonicity form of the bound `≥ κ`.** Curvature at least `κ` on `U` means: short
segments exist, and the comparison angle at `p` of a triangle with vertices `p`, `a`, `b` does not
decrease if `a` moves towards `p` on a shortest path. -/
theorem isCBBOn_iff_le_compAngle : IsCBBOn κ U ↔
    (∀ x ∈ U, ∀ y ∈ U, √κ * dist x y < π → ∃ γ : ℝ → X, IsGeodesicSegment γ x y) ∧
    ∀ p ∈ U, ∀ a ∈ U, ∀ b ∈ U, ∀ a', dist p a' + dist a' a = dist p a →
      √κ * (dist p a + dist a b + dist b p) < 2 * π → 0 < dist p b → 0 < dist p a' →
      compAngle κ (dist p a) (dist p b) (dist a b) ≤
      compAngle κ (dist p a') (dist p b) (dist a' b) := by
  refine ⟨fun h => ⟨fun x hx y hy => h.exists_isGeodesicSegment hx hy,
    fun p hp a ha b hb a' ha' hper => h.le_compAngle hp ha hb ha' hper⟩,
    fun h => ⟨fun hx hy => h.1 _ hx _ hy, fun {x y z m} hx hy hz hm hp => ?_⟩⟩
  rcases (dist_nonneg (x := x) (y := m)).eq_or_lt with h1 | h1
  · exact (dist_eq_cevianDist_of_left hm hp h1.symm).ge
  have h4 := isModelTriangle_dist_add hm hp
  rcases (dist_nonneg (x := z) (y := x)).eq_or_lt with h2 | h2
  · have e := h4.cevianDist_le_add dist_nonneg dist_nonneg
    linarith [dist_triangle_left x m z]
  have h3 := h.2 x hx y hy z hz m hm hp (by rwa [dist_comm]) h1
  have h5 := (hinge_isModelTriangle hm hp).swap
  rw [dist_comm x z, dist_comm m z] at h5
  rw [cevianDist_le_iff_le_compAngle h4 h2 h1 dist_nonneg h5, hm]
  rwa [compAngle_comm, compAngle_comm _ (dist x m), dist_comm x z, dist_comm m z, dist_comm y z]
    at h3

end Equivalence

/-! ### Dependence on `κ` -/

section Curvature

/-- **An upper curvature bound implies the larger ones** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Exercises 4.6.4 and 4.6.9). -/
theorem IsCATOn.mono_curvature (h : IsCATOn κ U) (hκ : κ ≤ κ') : IsCATOn κ' U := by
  have hs : √κ ≤ √κ' := sqrt_le_sqrt hκ
  refine ⟨fun hx hy hd => h.exists_isGeodesicSegment hx hy
    ((mul_le_mul_of_nonneg_right hs dist_nonneg).trans_lt hd), fun hx hy hz hm hp => ?_⟩
  refine (h.dist_le hx hy hz hm ((mul_le_mul_of_nonneg_right hs (by positivity)).trans_lt hp)).trans
    ?_
  exact (isModelTriangle_dist_add hm hp).cevianDist_mono_curvature dist_nonneg dist_nonneg hκ

theorem IsCATSpace.mono_curvature [IsCATSpace κ X] (hκ : κ ≤ κ') : IsCATSpace κ' X :=
  ⟨(IsCATSpace.isCATOn univ).mono_curvature hκ⟩

theorem CurvatureLE.mono_curvature [CurvatureLE κ X] (hκ : κ ≤ κ') : CurvatureLE κ' X :=
  ⟨fun p => (CurvatureLE.exists_isCATOn (κ := κ) p).imp fun _ h => ⟨h.1, h.2.mono_curvature hκ⟩⟩

/-- **A lower curvature bound implies the smaller ones** on a set whose triangles have perimeter
less than `2π / √κ`. For `κ ≤ 0` the condition on the perimeters is empty. -/
theorem IsCBBOn.anti_curvature (h : IsCBBOn κ U) (hκ : κ' ≤ κ)
    (hU : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    IsCBBOn κ' U := by
  refine ⟨fun {x y} hx hy _ => h.exists_isGeodesicSegment hx hy ?_,
    fun {x y z m} hx hy hz hm _ => ?_⟩
  · have := hU x hx y hy x hx
    rw [dist_self, dist_comm y x] at this
    linarith
  · have hp := hU x hx y hy z hz
    exact ((isModelTriangle_dist_add hm hp).cevianDist_mono_curvature dist_nonneg dist_nonneg
      hκ).trans
      (h.le_dist hx hy hz hm hp)

/-- For `κ ≤ 0` a CBB(κ) space is a CBB(κ') space for all `κ' ≤ κ`. -/
theorem IsCBBSpace.anti_curvature [IsCBBSpace κ X] (h0 : κ ≤ 0) (hκ : κ' ≤ κ) : IsCBBSpace κ' X :=
  ⟨(IsCBBSpace.isCBBOn univ).anti_curvature hκ fun _ _ _ _ _ _ => by
    rw [sqrt_eq_zero_of_nonpos h0, zero_mul]; positivity⟩

/-- Every point has a neighbourhood in which all triangles have perimeter less than `2π / √κ`. -/
theorem exists_ball_perimeter_lt (κ : ℝ) (p : X) :
    ∃ r > 0, ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r,
    ∀ z ∈ Metric.ball p r, √κ * (dist x y + dist y z + dist z x) < 2 * π := by
  refine ⟨π / (3 * (√κ + 1)), by positivity, fun x hx y hy z hz => ?_⟩
  rw [Metric.mem_ball] at hx hy hz
  have h1 : dist x y + dist y z + dist z x < 6 * (π / (3 * (√κ + 1))) := by
    linarith [dist_triangle_right x y p, dist_triangle_right y z p, dist_triangle_right z x p]
  have h2 : 6 * (π / (3 * (√κ + 1))) = 2 * π / (√κ + 1) := by field_simp; norm_num
  rw [h2, lt_div_iff₀ (by positivity)] at h1
  have h3 : 0 ≤ dist x y + dist y z + dist z x := by positivity
  linarith

theorem CurvatureGE.anti_curvature [CurvatureGE κ X] (hκ : κ' ≤ κ) : CurvatureGE κ' X := by
  refine ⟨fun p => ?_⟩
  obtain ⟨r, hr, h⟩ := CurvatureGE.exists_ball (κ := κ) p
  obtain ⟨s, hs, h'⟩ := exists_ball_perimeter_lt κ p
  refine ⟨Metric.ball p (min r s), Metric.ball_mem_nhds _ (lt_min hr hs), ?_⟩
  refine (h.mono (Metric.ball_subset_ball (min_le_left _ _))).anti_curvature hκ
    fun x hx y hy z hz => ?_
  have hsub := Metric.ball_subset_ball (x := p) (min_le_right r s)
  exact h' x (hsub hx) y (hsub hy) z (hsub hz)

end Curvature

/-! ### Dilations -/

section Dilation

variable {Y : Type*} [PseudoMetricSpace Y] {f : X → Y} {l : ℝ}

private theorem IsGeodesicSegment.comp_dilation (hf : ∀ x y, dist (f x) (f y) = l * dist x y)
    {γ : ℝ → X}
    {x y : X} (hγ : IsGeodesicSegment γ x y) : IsGeodesicSegment (f ∘ γ) (f x) (f y) where
  source := by rw [Function.comp_apply, hγ.source]
  target := by rw [Function.comp_apply, hγ.target]
  dist_eq s hs t ht := by
    rw [Function.comp_apply, Function.comp_apply, hf, hf, hγ.dist_eq s hs t ht]
    ring

private theorem dilation_perimeter (hl : 0 < l) (hf : ∀ x y, dist (f x) (f y) = l * dist x y)
    {x y z : X}
    (h : √(κ / l ^ 2) * (dist (f x) (f y) + dist (f y) (f z) + dist (f z) (f x)) < 2 * π) :
    √κ * (dist x y + dist y z + dist z x) < 2 * π := by
  rwa [hf, hf, hf, ← mul_add, ← mul_add, sqrt_div_sq_mul hl] at h

/-- **Dilations and upper curvature bounds.** A surjective map that multiplies all distances by
`l > 0` changes the bound `κ` to `κ / l ^ 2`. -/
theorem IsCATOn.image (h : IsCATOn κ U) (hl : 0 < l) (hf : ∀ x y, dist (f x) (f y) = l * dist x y)
    (hsurj : Function.Surjective f) : IsCATOn (κ / l ^ 2) (f '' U) := by
  constructor
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hd
    rw [hf, sqrt_div_sq_mul hl] at hd
    obtain ⟨γ, hγ⟩ := h.exists_isGeodesicSegment hx hy hd
    exact ⟨_, IsGeodesicSegment.comp_dilation hf hγ⟩
  · rintro _ _ _ m ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩ hm hp
    obtain ⟨m, rfl⟩ := hsurj m
    rw [hf, hf, hf, ← mul_add] at hm
    have hm' := mul_left_cancel₀ hl.ne' hm
    have hp' := dilation_perimeter hl hf hp
    rw [hf, hf, hf, hf, hf, cevianDist_div_sq_mul hl (isModelTriangle_dist_add hm' hp') dist_nonneg
      dist_nonneg]
    exact mul_le_mul_of_nonneg_left (h.dist_le hx hy hz hm' hp') hl.le

/-- **Dilations and lower curvature bounds.** A surjective map that multiplies all distances by
`l > 0` changes the bound `κ` to `κ / l ^ 2`. -/
theorem IsCBBOn.image (h : IsCBBOn κ U) (hl : 0 < l) (hf : ∀ x y, dist (f x) (f y) = l * dist x y)
    (hsurj : Function.Surjective f) : IsCBBOn (κ / l ^ 2) (f '' U) := by
  constructor
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hd
    rw [hf, sqrt_div_sq_mul hl] at hd
    obtain ⟨γ, hγ⟩ := h.exists_isGeodesicSegment hx hy hd
    exact ⟨_, IsGeodesicSegment.comp_dilation hf hγ⟩
  · rintro _ _ _ m ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩ hm hp
    obtain ⟨m, rfl⟩ := hsurj m
    rw [hf, hf, hf, ← mul_add] at hm
    have hm' := mul_left_cancel₀ hl.ne' hm
    have hp' := dilation_perimeter hl hf hp
    rw [hf, hf, hf, hf, hf, cevianDist_div_sq_mul hl (isModelTriangle_dist_add hm' hp') dist_nonneg
      dist_nonneg]
    exact mul_le_mul_of_nonneg_left (h.le_dist hx hy hz hm' hp') hl.le

/-- A surjective map that multiplies all distances by `l > 0` maps a CAT(κ) space to a CAT(κ / l²)
space. -/
theorem IsCATSpace.of_dilation [IsCATSpace κ X] (hl : 0 < l)
    (hf : ∀ x y, dist (f x) (f y) = l * dist x y)
    (hsurj : Function.Surjective f) : IsCATSpace (κ / l ^ 2) Y :=
  ⟨by
    have h := (IsCATSpace.isCATOn (κ := κ) (univ : Set X)).image hl hf hsurj
    rwa [image_univ_of_surjective hsurj] at h⟩

/-- A surjective map that multiplies all distances by `l > 0` maps a CBB(κ) space to a CBB(κ / l²)
space. -/
theorem IsCBBSpace.of_dilation [IsCBBSpace κ X] (hl : 0 < l)
    (hf : ∀ x y, dist (f x) (f y) = l * dist x y)
    (hsurj : Function.Surjective f) : IsCBBSpace (κ / l ^ 2) Y :=
  ⟨by
    have h := (IsCBBSpace.isCBBOn (κ := κ) (univ : Set X)).image hl hf hsurj
    rwa [image_univ_of_surjective hsurj] at h⟩

theorem IsCATSpace.of_isometryEquiv [IsCATSpace κ X] (e : X ≃ᵢ Y) : IsCATSpace κ Y := by
  simpa using IsCATSpace.of_dilation (κ := κ) one_pos (f := e) (by simp [e.dist_eq]) e.surjective

theorem IsCBBSpace.of_isometryEquiv [IsCBBSpace κ X] (e : X ≃ᵢ Y) : IsCBBSpace κ Y := by
  simpa using IsCBBSpace.of_dilation (κ := κ) one_pos (f := e) (by simp [e.dist_eq]) e.surjective

/-- A subset of a CAT(κ) space in which points at distance less than `π / √κ` are joined by geodesic
segments is a CAT(κ) space. More generally this holds for a space that embeds isometrically. -/
theorem IsCATSpace.of_isometry [IsCATSpace κ Y] (hf : Isometry f)
    (hX : ∀ x y : X, √κ * dist x y < π → ∃ γ : ℝ → X, IsGeodesicSegment γ x y) : IsCATSpace κ X :=
  ⟨⟨fun {x y} _ _ hd => hX x y hd, fun {x y z m} _ _ _ hm hp => by
    simp only [← hf.dist_eq] at hm hp ⊢
    exact (IsCATSpace.isCATOn univ).dist_le (mem_univ _) (mem_univ _) (mem_univ _) hm hp⟩⟩

/-- A subset of a CBB(κ) space in which points at distance less than `π / √κ` are joined by geodesic
segments is a CBB(κ) space. More generally this holds for a space that embeds isometrically. -/
theorem IsCBBSpace.of_isometry [IsCBBSpace κ Y] (hf : Isometry f)
    (hX : ∀ x y : X, √κ * dist x y < π → ∃ γ : ℝ → X, IsGeodesicSegment γ x y) : IsCBBSpace κ X :=
  ⟨⟨fun {x y} _ _ hd => hX x y hd, fun {x y z m} _ _ _ hm hp => by
    simp only [← hf.dist_eq] at hm hp ⊢
    exact (IsCBBSpace.isCBBOn univ).le_dist (mem_univ _) (mem_univ _) (mem_univ _) hm hp⟩⟩

end Dilation

end TopComb.LengthSpaces
