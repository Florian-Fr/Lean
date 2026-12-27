module

public import TopComb.NumberTheory.LatticePointsNearRays

/-!
# Chapter 2: The regular forest

J. Matoušek, *Lectures on Discrete Geometry*, Section 2.1, p. 18.

The trees are closed discs of radius `0.08` about the integer points different from the origin in
the disc of radius `13` about the origin.
-/

public section

namespace LecturesOnDiscreteGeometry

/-- **Example 2.1.2** (p. 18). Trees of diameter `0.16` grow at all integer points except the origin
in a disc of diameter `26` about the origin. Every ray from the origin, with direction `u`, meets
one of the trees, within distance `13` from the origin: there is no view out of the forest. -/
theorem example_2_1_2 {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ∃ z : Fin 2 → ℤ, z ≠ 0 ∧ ‖(!₂[(z 0 : ℝ), (z 1 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ ≤ 13 ∧
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 13 ∧ dist (t • u) !₂[(z 0 : ℝ), (z 1 : ℝ)] ≤ 0.08 := by
  obtain ⟨z, hz, hn, t, h0, ht, hd⟩ := TopComb.exists_int_dist_ray_le (ε := 0.08) (R := 12.5)
    (by norm_num) (by norm_num) (by norm_num) hu
  refine ⟨z, hz, ?_, t, h0, ht.trans (by norm_num), hd⟩
  exact abs_le_of_sq_le_sq' (hn.trans (by norm_num)) (by norm_num) |>.2

end LecturesOnDiscreteGeometry
