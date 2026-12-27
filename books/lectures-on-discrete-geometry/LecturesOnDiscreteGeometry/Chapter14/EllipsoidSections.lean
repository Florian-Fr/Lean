module

public import TopComb.Convex.EllipsoidSections

/-!
# Chapter 14: Spherical sections of ellipsoids

J. Matoušek, *Lectures on Discrete Geometry*, Section 14.4, p. 342.
-/

public section

open Metric Module TopComb

namespace LecturesOnDiscreteGeometry

/-- **Lemma 14.4.1** (p. 342). Every ellipsoid `E = {c + T x | ‖x‖ ≤ 1}` in `ℝ^n` with `n ≥ 2k - 1`
has a `k`-dimensional section through its centre that is a ball: there are a `k`-flat `L` that
contains `c` and a number `r > 0` such that `E ∩ L` is the ball in `L` with the centre `c` and the
radius `r`. -/
theorem lemma_14_4_1 {n k : ℕ} (hk : 2 * k - 1 ≤ n) (c : EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)), c ∈ L ∧ finrank ℝ L.direction = k ∧
      ∃ r > 0, (fun x ↦ c + T x) '' closedBall 0 1 ∩ L = closedBall c r ∩ L := by
  obtain ⟨L, hL, r, hr, h⟩ := exists_submodule_affineEllipsoid_inter_eq (k := k) c T
    (by rw [finrank_euclideanSpace_fin]; omega)
  exact ⟨AffineSubspace.mk' c L, AffineSubspace.self_mem_mk' c L,
    by rwa [AffineSubspace.direction_mk'], r, hr, h⟩

end LecturesOnDiscreteGeometry
