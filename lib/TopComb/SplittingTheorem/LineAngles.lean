module

public import TopComb.SplittingTheorem.Quadratic
public import TopComb.LengthSpaces.Angles
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Triangles with a side on a line

Let `γ` be a line in a geodesic space `X` of nonnegative curvature in the sense of Alexandrov, let
`x` and `y` be points of `γ`, and `p` a point of `X`.

* `apply_eq_of_isGeodesicSegment`: the only shortest path from `x` to `y` is the part of `γ`.
* `dist_eq_lineMap`: the distances between the points of a shortest path from `x` to `p` and the
  points of a shortest path from `x` to `y` are those of a Euclidean triangle.
* `hasAngle_of_line`: the angle at `x` between the two shortest paths exists and equals the angle of
  the Euclidean comparison triangle.

These are Lemma 10.5.4 and Corollary 10.5.5 in D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry* (2001).
-/

@[expose] public section

open Set TauCeti Filter TopComb.LengthSpaces
open scoped Topology Real

namespace TopComb.SplittingTheorem

variable {X : Type*} [MetricSpace X] [IsCBBZeroSpace X] {γ : ℝ → X}

/-- A shortest path between two points of a line is a part of the line. -/
theorem apply_eq_of_isGeodesicSegment (hγ : Isometry γ) {a b : ℝ} {τ : ℝ → X}
    (hτ : IsGeodesicSegment τ (γ a) (γ b)) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    τ v = γ ((1 - v) * a + v * b) := by
  have h1 := hτ.dist_source_apply hv
  have h2 := hτ.dist_apply_target hv
  rw [dist_comm] at h1
  rw [hγ.dist_eq, Real.dist_eq] at h1 h2
  have h3 := abs_sub_footParam_le hγ (τ v) a
  have h4 := abs_sub_footParam_le hγ (τ v) b
  have h5 := abs_sub_abs_le_abs_sub (a - footParam γ (τ v)) (b - footParam γ (τ v))
  have h6 := abs_sub (a - footParam γ (τ v)) (b - footParam γ (τ v))
  rw [sub_sub_sub_cancel_right] at h6
  -- The nearest point on the line has the same distances from `γ a` and `γ b` as `τ v`.
  have e1 : dist (τ v) (γ a) = |a - footParam γ (τ v)| := le_antisymm (by linarith) h3
  have e2 : dist (τ v) (γ b) = |b - footParam γ (τ v)| := le_antisymm (by linarith) h4
  have h7 := dist_line_sq hγ (τ v) a
  rw [e1, sq_abs] at h7
  have h8 : τ v = γ (footParam γ (τ v)) :=
    dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  have e3 : (a - footParam γ (τ v)) ^ 2 = v ^ 2 * (a - b) ^ 2 := by
    rw [← sq_abs, ← e1, h1, mul_pow, sq_abs]
  have e4 : (b - footParam γ (τ v)) ^ 2 = (1 - v) ^ 2 * (a - b) ^ 2 := by
    rw [← sq_abs, ← e2, h2, mul_pow, sq_abs]
  have h9 : (footParam γ (τ v) - ((1 - v) * a + v * b)) ^ 2 = 0 := by
    linear_combination (1 - v) * e3 + v * e4
  have h10 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h9)
  rwa [h10] at h8

/-- **Triangles with a side on a line**: the distance between points of the two sides that meet at a
vertex on the line is given by the law of cosines of the Euclidean plane. -/
theorem dist_sq_of_line (hγ : Isometry γ) {p x y : X} (hx : x ∈ range γ) (hy : y ∈ range γ)
    {σ τ : ℝ → X} (hσ : IsGeodesicSegment σ x p) (hτ : IsGeodesicSegment τ x y) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    dist (σ u) (τ v) ^ 2 = (u * dist x p) ^ 2 + (v * dist x y) ^ 2 -
      u * v * (dist x p ^ 2 + dist x y ^ 2 - dist p y ^ 2) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have h1 := dist_sq_eq_of_isGeodesicSegment hγ hσ.reverse (u := 1 - u)
    ⟨sub_nonneg.2 hu.2, by linarith [hu.1]⟩ ((1 - v) * a + v * b)
  rw [sub_sub_cancel, dist_line_sq hγ p] at h1
  rw [apply_eq_of_isGeodesicSegment hγ hτ hv, h1, hγ.dist_eq, mul_pow, mul_pow, Real.dist_eq,
    sq_abs,
    dist_comm (γ a) p, dist_line_sq hγ p a, dist_line_sq hγ p b]
  ring

/-- The distance between points of two sides of a triangle in a Euclidean space. -/
theorem dist_lineMap_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P Q R : E)
    (u v : ℝ) : dist (AffineMap.lineMap Q P u) (AffineMap.lineMap Q R v) ^ 2 =
      (u * dist Q P) ^ 2 + (v * dist Q R) ^ 2 -
        u * v * (dist Q P ^ 2 + dist Q R ^ 2 - dist P R ^ 2) := by
  have e : AffineMap.lineMap Q P u - AffineMap.lineMap Q R v = u • (P - Q) - v • (R - Q) := by
    simp [AffineMap.lineMap_apply]
  rw [dist_eq_norm, e, dist_comm Q P, dist_comm Q R, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    ← sub_sub_sub_cancel_right P R Q, norm_sub_sq_real, norm_sub_sq_real (P - Q), norm_smul,
    norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- **Triangles with a side on a line are flat** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Corollary 10.5.5): if `x` and `y` are points of a line `γ`, then the
distances between the points of the sides `[x, p]` and `[x, y]` are those of a Euclidean triangle `P
Q R` with the same side lengths. -/
theorem dist_eq_lineMap (hγ : Isometry γ) {p x y : X} (hx : x ∈ range γ) (hy : y ∈ range γ)
    {σ τ : ℝ → X} (hσ : IsGeodesicSegment σ x p) (hτ : IsGeodesicSegment τ x y) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P Q R : E} (h1 : dist Q P = dist x p)
    (h2 : dist Q R = dist x y) (h3 : dist P R = dist p y) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    dist (σ u) (τ v) = dist (AffineMap.lineMap Q P u) (AffineMap.lineMap Q R v) :=
  (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by
    rw [dist_sq_of_line hγ hx hy hσ hτ hu hv, dist_lineMap_sq, h1, h2, h3])

/-- **Angles at a line** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Lemma 10.5.4): let `x` and `y` be different points of a line in a space of nonnegative curvature,
and `p` a point different from `x`. Then the angle at `x` between shortest paths to `p` and to `y`
equals the angle of the Euclidean comparison triangle. -/
theorem hasAngle_of_line (hγ : Isometry γ) {p x y : X} (hx : x ∈ range γ) (hy : y ∈ range γ)
    (hxp : x ≠ p) (hxy : x ≠ y) {α β : ℝ → X} (hα : IsShortestOn α (Icc 0 (dist x p)))
    (hβ : IsShortestOn β (Icc 0 (dist x y))) (hα0 : α 0 = x) (hα1 : α (dist x p) = p)
    (hβ0 : β 0 = x) (hβ1 : β (dist x y) = y) :
    HasAngle α β (compAngle 0 (dist x p) (dist x y) (dist p y)) := by
  have hD : 0 < dist x p := dist_pos.2 hxp
  have hB : 0 < dist x y := dist_pos.2 hxy
  have hσ := hα.isGeodesicSegment hD.le
  have hτ := hβ.isGeodesicSegment hB.le
  rw [hα0, hα1] at hσ
  rw [hβ0, hβ1] at hτ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hD) (Ioo_mem_nhdsGT hB)] with ⟨s, t⟩ ⟨hs, ht⟩
  have e1 := hα.dist_zero (Ioo_subset_Icc_self hs)
  have e2 := hβ.dist_zero (Ioo_subset_Icc_self ht)
  have e3 := dist_sq_of_line hγ hx hy hσ hτ (u := s / dist x p) (v := t / dist x y)
    ⟨(div_pos hs.1 hD).le, (div_le_one hD).2 hs.2.le⟩
    ⟨(div_pos ht.1 hB).le, (div_le_one hB).2 ht.2.le⟩
  simp only [div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hB.ne'] at e3
  rw [compAngleAt, e1, e2]
  have m1 : IsModelTriangle 0 (dist x p) (dist x y) (dist p y) :=
    .of_nonpos le_rfl (by linarith [dist_triangle_right x p y]) (dist_triangle x p y)
      (dist_triangle_left p y x)
  have m2 : IsModelTriangle 0 s t (dist (α s) (β t)) := by
    refine .of_nonpos le_rfl ?_ ?_ ?_
    · have := dist_triangle_right (α 0) (α s) (β t)
      rw [e1, hα0, ← hβ0, e2] at this
      linarith
    · have := dist_triangle (β 0) (α s) (β t)
      rwa [e2, hβ0, ← hα0, e1] at this
    · have := dist_triangle_left (α s) (β t) (α 0)
      rwa [e1, hα0, ← hβ0, e2] at this
  refine Real.injOn_cos ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩
    ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩ ?_
  rw [m1.cos_compAngle_zero hD hB, m2.cos_compAngle_zero hs.1 ht.1, e3]
  have := hs.1
  have := ht.1
  field_simp
  ring

end TopComb.SplittingTheorem
