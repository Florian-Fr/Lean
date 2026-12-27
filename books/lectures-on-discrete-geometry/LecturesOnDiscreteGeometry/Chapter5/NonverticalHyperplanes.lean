module

public import TopComb.Convex.CoordinateDuality

/-!
# Chapter 5: The duality of points and nonvertical hyperplanes

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.1, p. 81.

The points are those of `ℝ^(d+1)`, and the last coordinate is the height. The hyperplane
`{x | x_(d+1) = a_1 x_1 + … + a_d x_d - a_(d+1)}` of a point `a` is `TopComb.Vertical.dual a`, and
the point of a nonvertical hyperplane `h` is `TopComb.Vertical.dualPoint h`. A point is above `h` if
`h` contains a point with the same first `d` coordinates and a smaller last coordinate. -/

public section

open Module Set TopComb.Vertical

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-- **Definition 5.1.4** (p. 81). Every hyperplane of `ℝ^(d+1)` that is not parallel to the last
coordinate axis is the set of the points `x` with `x_(d+1) = a_1 x_1 + … + a_d x_d - a_(d+1)` for
exactly one point `a`. The second duality assigns `a` to this hyperplane and the hyperplane to `a`.
-/
theorem definition_5_1_4 :
    (∀ a x : EuclideanSpace ℝ (Fin (d + 1)), x ∈ dual a ↔
      x (Fin.last d) = ∑ i : Fin d, a i.castSucc * x i.castSucc - a (Fin.last d)) ∧
      (∀ h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1))),
        (h : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty → finrank ℝ h.direction = d →
          EuclideanSpace.single (Fin.last d) (1 : ℝ) ∉ h.direction → ∃! a, dual a = h) ∧
      (∀ a : EuclideanSpace ℝ (Fin (d + 1)), IsNonvertical (dual a) ∧ dualPoint (dual a) = a) ∧
      ∀ h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1))), IsNonvertical h →
        dual (dualPoint h) = h := by
  refine ⟨fun _ _ => mem_dual, fun h h1 h2 h3 => ?_,
    fun a => ⟨isNonvertical_dual a, dualPoint_dual a⟩, fun _ hh => dual_dualPoint hh⟩
  obtain ⟨a, ha⟩ := isNonvertical_iff_exists.1 ⟨h1, h2, h3⟩
  exact ⟨a, ha, fun b hb => dual_injective (hb.trans ha.symm)⟩

/-- **Above and below** (p. 81), the properties (i) and (ii'). Let `h` be a nonvertical hyperplane
of `ℝ^(d+1)`. A point `p` is in `h` if and only if the point of `h` is in the hyperplane of `p`, and
`p` is above `h` if and only if the point of `h` is above the hyperplane of `p`. The same holds for
"below", and exactly one of the three cases occurs. -/
theorem page_81_above_below {h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1)))}
    (hh : IsNonvertical h) (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (p ∈ h ↔ dualPoint h ∈ dual p) ∧ (IsAbove p h ↔ IsAbove (dualPoint h) (dual p)) ∧
      (IsBelow p h ↔ IsBelow (dualPoint h) (dual p)) ∧
      (IsAbove p h ∨ p ∈ h ∨ IsBelow p h) ∧ (IsBelow p h ↔ ¬IsAbove p h ∧ p ∉ h) ∧
      (IsAbove p h ↔ ¬IsBelow p h ∧ p ∉ h) :=
  ⟨mem_iff_dualPoint_mem hh, isAbove_iff_dualPoint_isAbove hh, isBelow_iff_dualPoint_isBelow hh,
    hh.trichotomy p, hh.isBelow_iff, hh.isAbove_iff⟩

/-- **The second duality in the plane** (p. 81). The line of the point `(a, b)` is `y = a x - b`,
and the point `(u, v)` is above it if and only if `v > a u - b`. -/
theorem page_81_plane (a q : EuclideanSpace ℝ (Fin 2)) :
    (q ∈ dual (d := 1) a ↔ q 1 = a 0 * q 0 - a 1) ∧
      (IsAbove (d := 1) q (dual a) ↔ a 0 * q 0 - a 1 < q 1) :=
  ⟨mem_dual_plane, isAbove_dual_plane⟩

end LecturesOnDiscreteGeometry
