module

public import TopComb.Convex.SmallestDisk
public import Mathlib.Geometry.Euclidean.Angle.Sphere
public import Mathlib.Geometry.Euclidean.Triangle

/-!
# Jung's inequality in the plane from an acute triangle

This is the proof of H. W. E. Jung for the plane. On the smallest circle around a compact set `S`
there are two points of `S` that are the ends of a diameter, or three points of `S` that form an
acute triangle. In the first case the radius is at most half the diameter of the set. In the second
case let `a` be a side of the triangle whose opposite angle `α` is at least `60°`. Then the radius
is `a / (2 sin α)`, where `sin α ≥ √3 / 2`. So the radius is at most the diameter of the set divided by
`√3`, and in the case of equality all angles are `60°` and all sides are equal to the diameter.

* `TopComb.Jung.dist_eq_two_mul_mul_sin_angle`: the sides of a triangle in terms of the radius of
  the circle through its vertices.
* `TopComb.Jung.circumradius_le_of_acute_triangle`: Jung's inequality.
* `TopComb.Jung.exists_equilateral_of_circumradius_eq`: the case of equality.

The module `TopComb.Riemannian.Jung.PlanarJung` has another proof, for bounded sets, by the
inequality for all dimensions.

## Reference

* H. W. E. Jung, *Über den kleinsten Kreis, der eine ebene Figur einschließt*, J. Reine Angew. Math.
  137 (1910), 310–313, Problem II.
-/

@[expose] public section

open Bornology Metric Set Module
open scoped EuclideanGeometry

namespace TopComb.Jung

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The sides of a triangle.** If the vertices of a triangle in the plane have distance `R` from a
point `c`, then every side is `2 R` times the sine of the opposite angle. -/
theorem dist_eq_two_mul_mul_sin_angle (hE : finrank ℝ E = 2) {x y z c : E} {R : ℝ}
    (h : AffineIndependent ℝ ![x, y, z]) (hx : dist x c = R) (hy : dist y c = R)
    (hz : dist z c = R) :
    dist y z = 2 * R * Real.sin (∠ y x z) ∧ dist x z = 2 * R * Real.sin (∠ x y z) ∧
      dist x y = 2 * R * Real.sin (∠ x z y) := by
  have : FiniteDimensional ℝ E := finite_of_finrank_eq_succ hE
  let t : Affine.Triangle ℝ E := ⟨![x, y, z], h⟩
  have htop : affineSpan ℝ (range t.points) = ⊤ :=
    h.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [hE])
  have hR : R = t.circumradius := t.eq_circumradius_of_dist_eq (p := c)
    (htop ▸ AffineSubspace.mem_top ℝ E c) (by intro i; fin_cases i <;> assumption)
  have key {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      dist (t.points i) (t.points k) =
        2 * R * Real.sin (∠ (t.points i) (t.points j) (t.points k)) := by
    have h1 := t.dist_div_sin_angle_eq_two_mul_circumradius hij hik hjk
    have h2 : Real.sin (∠ (t.points i) (t.points j) (t.points k)) ≠ 0 := fun h0 ↦ by
      rw [h0, div_zero, ← hR] at h1
      have h3 (l : Fin 3) : t.points l = c := by
        refine dist_le_zero.1 (le_of_eq ?_)
        have : dist (t.points l) c = R := by fin_cases l <;> assumption
        linarith
      exact hik (h.injective ((h3 i).trans (h3 k).symm))
    rw [hR, ← h1, div_mul_cancel₀ _ h2]
  exact ⟨key (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide),
    key (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide),
    key (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)⟩

omit [InnerProductSpace ℝ E] in
private theorem circumradius_pos {S : Set E} (hS : IsCompact S) (hnt : S.Nontrivial) {c : E}
    (hc : IsCircumcenter S c) : 0 < circumradius S := by
  refine (circumradius_nonneg S).lt_of_ne fun h ↦ ?_
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  have h1 (v) (hv : v ∈ S) : v = c :=
    dist_le_zero.1 ((dist_le_radiusAt hS.isBounded hv c).trans_eq (hc.trans h.symm))
  exact hxy ((h1 x hx).trans (h1 y hy).symm)

private theorem lt_diam_of_midpoint {S : Set E} (hS : IsCompact S) (hR : 0 < circumradius S)
    {x y c : E} (hx : x ∈ S) (hy : y ∈ S) (hxc : dist x c = circumradius S)
    (hm : c = midpoint ℝ x y) : √3 * circumradius S < diam S := by
  have h1 : dist x y = 2 * circumradius S := by
    rw [← hxc, hm, dist_left_midpoint (𝕜 := ℝ), Real.norm_ofNat]
    ring
  have h2 : √3 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  calc √3 * circumradius S < 2 * circumradius S := by gcongr
    _ = dist x y := h1.symm
    _ ≤ diam S := dist_le_diam_of_mem hS.isBounded hx hy

private theorem angle_sum {x y z : E} (h : AffineIndependent ℝ ![x, y, z]) :
    ∠ y x z + ∠ x y z + ∠ x z y = Real.pi := by
  have hxy : y ≠ x := fun e ↦ absurd (h.injective (a₁ := 0) (a₂ := 1) e.symm) (by decide)
  have h1 := EuclideanGeometry.angle_add_angle_add_angle_eq_pi z hxy
  rw [EuclideanGeometry.angle_comm y z x, EuclideanGeometry.angle_comm z x y] at h1
  linarith

/-- **Jung's inequality in the plane**, with the proof of H. W. E. Jung, *Über den kleinsten Kreis,
der eine ebene Figur einschließt* (1910), Problem II: the radius of the smallest circle that
contains a compact set `S` is at most the diameter of `S` divided by `√3`. -/
theorem circumradius_le_of_acute_triangle (hE : finrank ℝ E = 2) {S : Set E} (hS : IsCompact S)
    (hnt : S.Nontrivial) : circumradius S ≤ diam S / √3 := by
  have : FiniteDimensional ℝ E := finite_of_finrank_eq_succ hE
  obtain ⟨c, hc⟩ := exists_isCircumcenter_of_proper hS.isBounded hnt.nonempty
  have hR := circumradius_pos hS hnt hc
  rw [le_div_iff₀ (by positivity), mul_comm]
  obtain ⟨x, hx, y, hy, hxc, -, hm⟩ | ⟨x, hx, y, hy, z, hz, hxc, hyc, hzc, hai, h1, h2, h3⟩ :=
    exists_diameter_or_acute_triangle hE hS hnt hc
  · exact (lt_diam_of_midpoint hS hR hx hy hxc hm).le
  have hsum := angle_sum hai
  obtain ⟨e1, e2, e3⟩ := dist_eq_two_mul_mul_sin_angle hE hai hxc hyc hzc
  have key {u v : E} (hu : u ∈ S) (hv : v ∈ S) {α : ℝ} (h60 : Real.pi / 3 ≤ α)
      (h90 : α < Real.pi / 2) (he : dist u v = 2 * circumradius S * Real.sin α) :
      √3 * circumradius S ≤ diam S := by
    have h4 : √3 / 2 ≤ Real.sin α := by
      rw [← Real.sin_pi_div_three]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h90.le h60
    calc √3 * circumradius S = 2 * circumradius S * (√3 / 2) := by ring
      _ ≤ 2 * circumradius S * Real.sin α := by gcongr
      _ = dist u v := he.symm
      _ ≤ diam S := dist_le_diam_of_mem hS.isBounded hu hv
  rcases le_or_gt (Real.pi / 3) (∠ y x z) with h | h
  · exact key hy hz h h1 e1
  rcases le_or_gt (Real.pi / 3) (∠ x y z) with h' | h'
  · exact key hx hz h' h2 e2
  · exact key hx hy (by linarith) h3 e3

/-- **The case of equality in Jung's inequality in the plane**, with the proof of H. W. E. Jung: if
the radius of the smallest circle around a compact set `S` with at least two points is the diameter
of `S` divided by `√3`, then `S` contains the vertices of an equilateral triangle whose sides are
equal to the diameter. -/
theorem exists_equilateral_of_circumradius_eq (hE : finrank ℝ E = 2) {S : Set E}
    (hS : IsCompact S) (hnt : S.Nontrivial) (h : circumradius S = diam S / √3) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, dist x y = diam S ∧ dist x z = diam S ∧ dist y z = diam S := by
  have : FiniteDimensional ℝ E := finite_of_finrank_eq_succ hE
  obtain ⟨c, hc⟩ := exists_isCircumcenter_of_proper hS.isBounded hnt.nonempty
  have hR := circumradius_pos hS hnt hc
  have hD : √3 * circumradius S = diam S := by
    rw [h, mul_div_cancel₀ _ (by positivity)]
  obtain ⟨x, hx, y, hy, hxc, -, hm⟩ | ⟨x, hx, y, hy, z, hz, hxc, hyc, hzc, hai, h1, h2, h3⟩ :=
    exists_diameter_or_acute_triangle hE hS hnt hc
  · exact absurd hD (lt_diam_of_midpoint hS hR hx hy hxc hm).ne
  have hsum := angle_sum hai
  obtain ⟨e1, e2, e3⟩ := dist_eq_two_mul_mul_sin_angle hE hai hxc hyc hzc
  -- no angle is larger than `60°`, since the opposite side is at most the diameter
  have key {u v : E} (hu : u ∈ S) (hv : v ∈ S) {α : ℝ} (h90 : α < Real.pi / 2)
      (he : dist u v = 2 * circumradius S * Real.sin α) : α ≤ Real.pi / 3 := by
    by_contra! h60
    have h4 : √3 / 2 < Real.sin α := by
      rw [← Real.sin_pi_div_three]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) h90.le h60
    refine (dist_le_diam_of_mem hS.isBounded hu hv).not_gt ?_
    calc diam S = 2 * circumradius S * (√3 / 2) := by rw [← hD]; ring
      _ < 2 * circumradius S * Real.sin α := by gcongr
      _ = dist u v := he.symm
  have k1 := key hy hz h1 e1
  have k2 := key hx hz h2 e2
  have k3 := key hx hy h3 e3
  have hs : 2 * circumradius S * Real.sin (Real.pi / 3) = diam S := by
    rw [Real.sin_pi_div_three, ← hD]
    ring
  refine ⟨x, hx, y, hy, z, hz, ?_, ?_, ?_⟩
  · rw [e3, show ∠ x z y = Real.pi / 3 by linarith, hs]
  · rw [e2, show ∠ x y z = Real.pi / 3 by linarith, hs]
  · rw [e1, show ∠ y x z = Real.pi / 3 by linarith, hs]

end TopComb.Jung
