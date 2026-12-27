module

public import LecturesOnPolytopes.Lecture7.LiftsAndTilings
public import TopComb.Polytopes.TilingFewSimpleVertices

/-!
# Lecture 7: a tiling with few simple vertices

G. M. Ziegler, *Lectures on Polytopes*, Section 7.5, pp. 223–224.

The estimates of Corollary 7.34 for regular tilings do not hold for all zonotopal tilings in
dimension three. The example of Theorem 7.35(i) has seven zones, one for each of seven vectors no
two of which are parallel.
-/

public section

open Module Set Convex TopComb TopComb.Polytopes TopComb.OrientedMatroid TopComb.AffineArrangement

namespace LecturesOnPolytopes

/-- **A tiling with few simple vertices** (Theorem 7.35(i), p. 224). There are seven vectors in
`ℝ³`, no two of them parallel, and a zonotopal tiling of rank `4` of their zonotope `Z` that has
exactly seven simple vertices. Exactly three of these lie on the boundary of `Z`, and they are
vertices of `Z`. The tiling belongs to an oriented matroid of rank `4` on eight elements by Theorem
7.32, and it is not regular. -/
theorem theorem_7_35_i : ∃ (v : Fin 7 → Fin 3 → ℝ) (L : OrientedMatroid (Option (Fin 7)))
    (h : IsZonotopalTiling v 0 {X | withSign X 1 ∈ L.covectors}),
    IsSimpleFamily ℝ v ∧ L.rank = 4 ∧ IsZonotopalTilingOfRank h.toComplex 4 ∧
    ⋃₀ h.toComplex.cells = centeredZonotope v 0 ∧
    {x | IsSimpleTilingVertex h.toComplex x}.ncard = 7 ∧
    {x | IsSimpleTilingVertex h.toComplex x ∧ x ∈ frontier (centeredZonotope v 0)}.ncard = 3 ∧
    {x | IsSimpleTilingVertex h.toComplex x ∧
      x ∈ (centeredZonotope v 0).extremePoints ℝ}.ncard = 3 ∧
    ¬IsRegularTiling v {X | withSign X 1 ∈ L.covectors} := by
  obtain ⟨h1, h2, h3, h4⟩ := ncard_isSimpleTilingVertex_sevenLift 0
  have h5 := definition_7_29 (isZonotopalTiling_affineCovectors isLift_sevenLift 0)
  rw [centeredZonotope_eq_zonotopeCell, h1] at h5
  refine ⟨sevenVectors, sevenLift, isZonotopalTiling_affineCovectors isLift_sevenLift 0,
    isSimpleFamily_sevenVectors, ?_, h5.1, ?_, h2, ?_, ?_, not_isRegularTiling_sevenLift⟩
  · rw [isLift_sevenLift.rank_eq, rank_ofVectors_seven]
  · rw [centeredZonotope_eq_zonotopeCell]
    exact h5.2.1
  · rw [centeredZonotope_eq_zonotopeCell]
    exact h4
  · rw [centeredZonotope_eq_zonotopeCell]
    exact h3

end LecturesOnPolytopes
