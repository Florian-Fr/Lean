module

public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.Convex
public import GeodesicComplexity.OctaFold

@[expose] public section

/-! # Reflection bounds for three successive contacts

For the opposite faces in Section 3.3 of arXiv:2508.19362, reflect the part of the broken
line after each contact in the corresponding side. Its four lengths are unchanged. If their
sum is the distance to the reflected image, strict convexity determines all three contacts.
-/

noncomputable section

namespace GeodesicComplexity.Octahedron


private theorem eq_line_of_bounds {x u z : Vec} {a D : ℝ}
    (hD : D ≤ dist x z) (h₁ : dist x u ≤ a * D) (h₂ : dist u z ≤ (1 - a) * D) :
    u = AffineMap.lineMap x z a := by
  have ht := dist_triangle x u z
  have he : dist x z = D := by linarith
  apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
  · rw [he]
    linarith
  · rw [he]
    linarith

private theorem straight_contacts {x u v w z : Vec} {a b c D : ℝ}
    (hD : D ≤ dist x z) (h₁ : dist x u ≤ a * D) (h₂ : dist u v ≤ (b - a) * D)
    (h₃ : dist v w ≤ (c - b) * D) (h₄ : dist w z ≤ (1 - c) * D) :
    u = AffineMap.lineMap x z a ∧ v = AffineMap.lineMap x z b ∧
    w = AffineMap.lineMap x z c := by
  refine ⟨eq_line_of_bounds hD h₁ ?_, eq_line_of_bounds hD ?_ ?_, eq_line_of_bounds hD ?_ h₄⟩
  · linarith [dist_triangle4 u v w z]
  · linarith [dist_triangle x u v]
  · linarith [dist_triangle v w z]
  · linarith [dist_triangle4 x u v w]

variable {R : ℝ} {x u v w y : Vec} {p : Equiv.Perm (Fin 3)}

/-- Reflect each successive portion across the side on which it starts. The three lengths
following the first contact are preserved by these reflections. -/
theorem reflection_distances (hu : ∑ j, u j = R) (hv : ∑ j, v j = R)
    (hw : ∑ j, w j = R) (hy : ∑ j, y j = R)
    (hu0 : u (p 0) = 0) (hv0 : v (p 1) = 0) (hw0 : w (p 2) = 0) :
    dist u (bounce (p 0) v) = dist u v ∧
    dist (bounce (p 0) v) (bounce (p 0) (bounce (p 1) w)) = dist v w ∧
    dist (bounce (p 0) (bounce (p 1) w)) (imagePoint p y) = dist w y := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [bounce_fixed hu0] using dist_bounce (p 0) (hu.trans hv.symm)
  · rw [dist_bounce (p 0) (by rw [sum_bounce, hv, hw])]
    simpa only [bounce_fixed hv0] using dist_bounce (p 1) (hv.trans hw.symm)
  · unfold imagePoint
    rw [dist_bounce (p 0) (by simp only [sum_bounce, hw, hy]),
      dist_bounce (p 1) (by rw [sum_bounce, hw, hy])]
    simpa only [bounce_fixed hw0] using dist_bounce (p 2) (hw.trans hy.symm)

/-- The distance to the image in the unfolding is a lower bound for every broken line
meeting the sides in the prescribed order (Section 3.3 of arXiv:2508.19362). -/
theorem reflection_le (hx : ∑ j, x j = R) (hu : ∑ j, u j = R) (hv : ∑ j, v j = R)
    (hw : ∑ j, w j = R) (hy : ∑ j, y j = R)
    (hu0 : u (p 0) = 0) (hv0 : v (p 1) = 0) (hw0 : w (p 2) = 0) :
    dist x (imagePoint p y) ≤ dist x u + dist u v + dist v w + dist w y := by
  subst R
  obtain ⟨h₁, h₂, h₃⟩ := reflection_distances hu hv hw hy hu0 hv0 hw0
  rw [← h₁, ← h₂, ← h₃]
  exact (dist_triangle _ (bounce (p 0) (bounce (p 1) w)) _).trans
    (add_le_add (dist_triangle4 x u (bounce (p 0) v) _) le_rfl)

/-- Equality forces all three unfolded contacts to lie at their prescribed times on the
segment to the image (Section 3.3 of arXiv:2508.19362). -/
theorem reflection_eq (hx : ∑ j, x j = R) (hu : ∑ j, u j = R) (hv : ∑ j, v j = R)
    (hw : ∑ j, w j = R) (hy : ∑ j, y j = R)
    (hu0 : u (p 0) = 0) (hv0 : v (p 1) = 0) (hw0 : w (p 2) = 0)
    {a b c D : ℝ} (hD : D ≤ dist x (imagePoint p y))
    (h₁ : dist x u ≤ a * D) (h₂ : dist u v ≤ (b - a) * D)
    (h₃ : dist v w ≤ (c - b) * D) (h₄ : dist w y ≤ (1 - c) * D) :
    u = AffineMap.lineMap x (imagePoint p y) a ∧
    bounce (p 0) v = AffineMap.lineMap x (imagePoint p y) b ∧
    bounce (p 0) (bounce (p 1) w) = AffineMap.lineMap x (imagePoint p y) c := by
  subst R
  obtain ⟨huv, hvw, hwy⟩ := reflection_distances hu hv hw hy hu0 hv0 hw0
  exact straight_contacts hD h₁ (huv.trans_le h₂) (hvw.trans_le h₃) (hwy.trans_le h₄)

end GeodesicComplexity.Octahedron
