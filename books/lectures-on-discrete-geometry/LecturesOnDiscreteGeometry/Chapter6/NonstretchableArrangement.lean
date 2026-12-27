module

public import TopComb.OrientedMatroid.NonPappus

/-!
# Chapter 6: An arrangement that is not stretchable

J. Matoušek, *Lectures on Discrete Geometry*, Section 6.2, p. 134.

An arrangement of pseudolines in the projective plane is represented by an arrangement of
pseudocircles in the unit sphere `UnitSphere 2` of `ℝ^3`, which is symmetric under `x ↦ -x`: a
pseudoline corresponds to a pseudocircle, and a point to a pair of antipodal points.
`𝒜.toOrientedMatroid` is the oriented matroid of the sign vectors of the points of the sphere.
-/

public section

open TopComb TopComb.OrientedMatroid TopComb.PseudosphereArrangements

namespace LecturesOnDiscreteGeometry

/-- **An arrangement of nine pseudolines that is not stretchable** (p. 134). There is an arrangement
of nine pseudocircles in the sphere, that is, of nine pseudolines in the projective plane, that no
homeomorphism of the sphere carries to an arrangement of great circles. In its oriented matroid
exactly the eight triples of `pappusTriples` are dependent, and for vectors the theorem of Pappus
gives a ninth dependent triple. -/
theorem page_134_not_stretchable :
    ∃ 𝒜 : PseudosphereArrangement (Fin 9) (UnitSphere 2), ¬𝒜.IsStretchable ∧
      pappusTriples.length = 8 ∧ ∀ a b c : Fin 9, a < b → b < c →
        (¬𝒜.toOrientedMatroid.Indep {a, b, c} ↔ (a, b, c) ∈ pappusTriples) := by
  obtain ⟨-, 𝒜, -, h1, h2⟩ := exists_not_isStretchable_nonPappus
  refine ⟨𝒜, h2, rfl, fun a b c hab hbc => ?_⟩
  rw [h1, indep_nonPappusDelete_iff hab hbc, not_not]

end LecturesOnDiscreteGeometry
