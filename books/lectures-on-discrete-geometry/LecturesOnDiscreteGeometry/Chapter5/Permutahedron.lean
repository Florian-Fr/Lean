module

public import TopComb.Polytope.Image
public import TopComb.Polytopes.PermutohedronEdges
public import TopComb.Polytopes.SimplexFaces

/-!
# Chapter 5: The permutahedron

J. Matoušek, *Lectures on Discrete Geometry*, introduction to Chapter 5, pp. 77–78.
-/

public section

open Set Convex TopComb.Polytope TopComb.Polytopes

namespace LecturesOnDiscreteGeometry

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

private theorem isFace_image_iff {P F : Set E} (hP : IsPolytope P) (hF : F ⊆ P) (g : E →ᵃ[ℝ] E')
    (hg : Function.Injective g) : IsFace (g '' P) (g '' F) ↔ IsFace P F := by
  refine ⟨fun h => ?_, fun h => isFace_image_of_injective hP h g hg⟩
  have h1 := isFace_inter_preimage hP g h
  rwa [preimage_image_eq _ hg, inter_eq_right.2 hF] at h1

/-- **The permutahedron** (pp. 77–78). The `d`-dimensional permutahedron is the convex hull of the
points of `ℝ^(d+1)` whose coordinates are the numbers `1, …, d + 1` in some order. It has dimension
`d`, these `(d + 1)!` points are its vertices, and the segment between two of them is an edge if and
only if one point is obtained from the other by the exchange of two values `i` and `i + 1`. -/
theorem page_77_permutahedron (d : ℕ) (v : Equiv.Perm (Fin (d + 1)) → Fin (d + 1) → ℝ)
    (hv : ∀ σ i, v σ i = (σ i : ℕ) + 1) :
    IsPolytope (convexHull ℝ (range v)) ∧ affineDim (convexHull ℝ (range v)) = d ∧
      (convexHull ℝ (range v)).extremePoints ℝ = range v ∧
      ((convexHull ℝ (range v)).extremePoints ℝ).ncard = (d + 1).factorial ∧
      ∀ σ τ, IsEdge (convexHull ℝ (range v)) (segment ℝ (v σ) (v τ)) ↔
        ∃ i j : Fin (d + 1), (j : ℕ) = i + 1 ∧ τ = Equiv.swap i j * σ := by
  let g : (Fin (d + 1) → ℝ) →ᵃ[ℝ] (Fin (d + 1) → ℝ) :=
    (AffineEquiv.constVAdd ℝ (Fin (d + 1) → ℝ) 1).toAffineMap
  have hg : Function.Injective g := (AffineEquiv.constVAdd ℝ (Fin (d + 1) → ℝ) 1).injective
  have h1 : ∀ σ, g (permPoint σ) = v σ := fun σ => funext fun i => by
    exact (add_comm _ _).trans (hv σ i).symm
  have h2 : convexHull ℝ (range v) = g '' permutohedron (d + 1) := by
    rw [permutohedron, g.image_convexHull, ← range_comp]
    exact congrArg _ (congrArg range (funext fun σ => (h1 σ).symm))
  have hP := isPolytope_permutohedron (d + 1)
  have h3 : ∀ σ, v σ ∈ (convexHull ℝ (range v)).extremePoints ℝ := fun σ => by
    have h4 : permPoint σ ∈ (permutohedron (d + 1)).extremePoints ℝ :=
      (extremePoints_permutohedron (d + 1)).ge ⟨σ, rfl⟩
    have h5 := isFace_image_of_injective hP ((isFace_singleton_iff hP).2 h4) g hg
    rw [image_singleton, h1, ← h2] at h5
    exact (isFace_singleton_iff (h2 ▸ isPolytope_image_affineMap hP g)).1 h5
  have h4 : (convexHull ℝ (range v)).extremePoints ℝ = range v :=
    extremePoints_convexHull_subset.antisymm (range_subset_iff.2 h3)
  have hinj : Function.Injective v := fun σ τ h => permPoint_injective (hg (by rw [h1, h1, h]))
  refine ⟨h2 ▸ isPolytope_image_affineMap hP g, ?_, h4, ?_, fun σ τ => ?_⟩
  · rw [h2, affineDim_image_of_injective g hg, affineDim_permutohedron, Nat.add_sub_cancel]
  · rw [h4, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
  · have hs : segment ℝ (permPoint σ) (permPoint τ) ⊆ permutohedron (d + 1) :=
      hP.convex.segment_subset (permPoint_mem σ) (permPoint_mem τ)
    have h5 : segment ℝ (v σ) (v τ) = g '' segment ℝ (permPoint σ) (permPoint τ) := by
      rw [image_segment, h1, h1]
    rw [← isEdge_segment_permPoint_iff, h5, h2]
    simp only [isEdge_iff, isKFace_def, isFace_image_iff hP hs g hg, image_nonempty,
      affineDim_image_of_injective g hg]

end LecturesOnDiscreteGeometry
