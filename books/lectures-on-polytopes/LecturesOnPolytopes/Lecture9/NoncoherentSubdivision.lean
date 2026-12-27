module

public import TopComb.FiberPolytopes.NoncoherentSubdivision

/-!
# Lecture 9: a tight regular subdivision that is not coherent

G. M. Ziegler, *Lectures on Polytopes*, Example 9.3, pp. 294–295.
-/

public section

open Set Convex TopComb.Subdivisions TopComb.FiberPolytopes

namespace LecturesOnPolytopes

/-- **Example 9.3, the polytope** (p. 294): the convex hull of the five points is a bipyramid over
the triangle of the second, third and fourth point, and the projection to the first coordinate maps
it to `[0, 4]`. -/
theorem example_9_3_polytope :
    bipyramidPoints = ![![0, -1, 1], ![1, 0, 0], ![2, 0, 2], ![3, 0, 0], ![4, 1, 1]] ∧
      convexHull ℝ (range bipyramidPoints) = TopComb.Polytopes.bipyramid
        (convexHull ℝ {bipyramidPoints 1, bipyramidPoints 2, bipyramidPoints 3})
          (bipyramidPoints 0) (bipyramidPoints 4) ∧
        TopComb.Polytopes.IsBipyramidPair
          (convexHull ℝ {bipyramidPoints 1, bipyramidPoints 2, bipyramidPoints 3})
            (bipyramidPoints 0) (bipyramidPoints 4) ∧
          ∀ i, firstCoordinate 2 (bipyramidPoints i) = (i : ℕ) :=
  ⟨rfl, convexHull_range_bipyramidPoints, isBipyramidPair_bipyramidPoints,
    firstCoordinate_bipyramidPoints⟩

/-- **Example 9.3** (pp. 294–295). The five vertices `v i` and the four segments `[v i, v (i + 1)]`
form an induced subdivision for the projection of the bipyramid to the first coordinate. It is tight
and regular, but for no linear functional `c` it is the coherent subdivision given by `c`. -/
theorem example_9_3 :
    let v := bipyramidPoints
    let 𝓕 := (range fun i : Fin 5 => {v i}) ∪
      range fun i : Fin 4 => segment ℝ (v i.castSucc) (v i.succ)
    IsInducedFamily (convexHull ℝ (range v)) (firstCoordinate 2) 𝓕 ∧
      (∀ F ∈ 𝓕, affineDim F = affineDim (firstCoordinate 2 '' F)) ∧
        (∃ S : Subdivision fun i => firstCoordinate 2 (v i), S.IsRegular ∧ faceFamily S v = 𝓕) ∧
          ∀ c : (Fin 3 → ℝ) →ₗ[ℝ] ℝ,
            faceFamily (regularSubdivision (fun i => firstCoordinate 2 (v i)) fun i => c (v i)) v ≠
              𝓕 := by
  intro v 𝓕
  have h𝓕 : faceFamily pathSubdivision v = 𝓕 := faceFamily_pathSubdivision
  rw [← h𝓕]
  refine ⟨isInducedFamily_faceFamily isInduced_pathSubdivision,
    isTight_iff_faceFamily.1 isTight_pathSubdivision, ⟨_, isRegular_pathSubdivision, rfl⟩,
    fun c hc => not_isCoherent_pathSubdivision ⟨c, ?_⟩⟩
  have hcoh : (regularSubdivision (fun i => firstCoordinate 2 (v i))
      fun i => c (v i)).IsCoherent v := ⟨c, rfl⟩
  exact congrArg Subtype.val ((inducedFamilyEquiv v (firstCoordinate 2)).injective
    (a₁ := ⟨_, hcoh.isInduced⟩) (a₂ := ⟨_, isInduced_pathSubdivision⟩) (Subtype.ext hc))

end LecturesOnPolytopes
