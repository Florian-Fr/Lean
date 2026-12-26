module

public import TopComb.Globalization.Overview

/-!
# Chapter 10, Section 3: Toponogov's theorem

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, p. 360: 10.3.1, 10.3.2.

A space of curvature at least `κ` is a metric space `X` with
`TopComb.LengthSpaces.CurvatureGE κ X`: every point has a neighbourhood in which the comparison with
triangles in the plane of curvature `κ` holds. The comparison in the large concerns all triangles
of perimeter less than `2π / √κ`; for `κ ≤ 0` this is no condition, because `√κ = 0`. The number
`cevianDist κ a b p q` is the distance in the plane of curvature `κ` from the vertex of a triangle
with the sides `a`, `b`, `p + q` to the point of the opposite side that divides it into parts of
lengths `p` and `q`.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces TopComb.Globalization
open scoped Topology

namespace MetricGeometry

variable {X : Type*} [MetricSpace X] {κ : ℝ}

/-- **Theorem 10.3.1** (Toponogov's theorem, p. 360). In a complete length space of curvature at
least `κ` the comparison holds in the large: if `m` is a point of a shortest path from `x` to `y`,
and the triangle `x`, `y`, `z` has perimeter less than `2π / √κ`, then the distance from `z` to `m`
is at least the corresponding distance in the comparison triangle. The space need not be locally
compact. -/
theorem theorem_10_3_1 [CompleteSpace X] [IsLengthSpace X] [CurvatureGE κ X] {x y z m : X}
    (hm : dist x m + dist m y = dist x y)
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y) ≤ dist z m :=
  cevianDist_le_dist_of_curvatureGE hm hp

/-- **Theorem 10.3.1** (p. 360), for complete spaces in which any two points are joined by a
shortest path: curvature at least `κ` and curvature at least `κ` in the large are equivalent. -/
theorem theorem_10_3_1_geodesic [CompleteSpace X] [IsGeodesicSpace X] :
    CurvatureGE κ X ↔ IsCBBSpace κ X :=
  isCBBSpace_iff_curvatureGE.symm

/-- **Theorem 10.3.1** (p. 360), for complete locally compact length spaces, the case that is proved
in the book. -/
theorem theorem_10_3_1_locallyCompact [CompleteSpace X] [LocallyCompactSpace X] [IsLengthSpace X] :
    CurvatureGE κ X ↔ IsCBBSpace κ X :=
  ⟨fun _ => isCBBSpace_of_curvatureGE_of_locallyCompact, fun _ => inferInstance⟩

/-- **Theorem 10.3.1** (p. 360) for the quadruple condition of Proposition 10.1.1: if every point of
a complete length space has a neighbourhood `U` such that the comparison angles of any four points
of `U` satisfy the quadruple condition, then the condition holds for all points `p`, `a`, `b`, `c`
with `a`, `b`, `c` different from `p`. Shortest paths need not exist. -/
theorem theorem_10_3_1_quadruple [CompleteSpace X] [IsLengthSpace X]
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, QuadrupleOn κ U) {p a b c : X} (ha : a ≠ p) (hb : b ≠ p) (hc : c ≠ p)
    (hab : √κ * (dist p a + dist a b + dist b p) < 2 * π)
    (hbc : √κ * (dist p b + dist b c + dist c p) < 2 * π)
    (hca : √κ * (dist p c + dist c a + dist a p) < 2 * π) :
    compAngle κ (dist p a) (dist p b) (dist a b) + compAngle κ (dist p b) (dist p c) (dist b c) +
      compAngle κ (dist p c) (dist p a) (dist c a) ≤ 2 * π :=
  quadrupleOn_univ_of_forall_nhds h p (mem_univ _) a (mem_univ _) b (mem_univ _) c (mem_univ _)
    (dist_pos.2 ha.symm) (dist_pos.2 hb.symm) (dist_pos.2 hc.symm) hab hbc hca

/-- **Remark 10.3.2** (p. 360): in an Alexandrov space of curvature at least `κ > 0` there is no
triangle of perimeter greater than `2π / √κ`. -/
theorem remark_10_3_2 [IsAlexandrov κ X] (hκ : 0 < κ) (x y z : X) :
    dist x y + dist y z + dist z x ≤ 2 * π / √κ :=
  (le_div_iff₀' (sqrt_pos.2 hκ)).2 (IsAlexandrov.perimeter_le κ x y z)

/-- **Remark 10.3.2** (p. 360), triangles of perimeter `2π / √κ`: if two sides are shorter than
`π / √κ`, then the angle between them is `π`. So the comparison in the large contains no further
condition for these triangles. -/
theorem remark_10_3_2_perimeter_eq [IsCBBSpace κ X] {γ η : ℝ → X} {a b : ℝ} (hκ : 0 < κ)
    (ha : 0 < a) (hb : 0 < b) (ha' : a < π / √κ) (hb' : b < π / √κ)
    (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = η 0)
    (hp : a + dist (γ a) (η b) + b = 2 * π / √κ) : upperAngle γ η = π := by
  have hk := sqrt_pos.2 hκ
  by_contra hne
  have := perimeter_lt_of_upperAngle_lt ha hb ((lt_div_iff₀' hk).1 ha') ((lt_div_iff₀' hk).1 hb')
    hγ hη h0 ((upperAngle_le_pi _ _).lt_of_ne hne)
  rw [hp, mul_div_cancel₀ _ hk.ne'] at this
  exact this.false

end MetricGeometry
