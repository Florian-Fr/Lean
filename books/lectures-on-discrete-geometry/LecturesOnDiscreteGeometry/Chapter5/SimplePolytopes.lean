module

public import TopComb.Polytopes.SimpleVertices

/-!
# Chapter 5: Faces at a vertex of a simple polytope

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.3, p. 90.
-/

public section

open Set Convex TopComb.Polytope TopComb.Polytopes

namespace LecturesOnDiscreteGeometry

/-- **The faces at a vertex of a simple polytope** (p. 90). Let `v` be a vertex of a simple polytope
of dimension `d`. There are `d` edges that contain `v`. For every set `T` of `k` neighbours of `v`
there is exactly one face that contains `v` and the edges from `v` to the points of `T`, but no
other edge at `v`, and it has dimension `k`. So `v` lies in `d.choose k` faces of dimension `k`. -/
theorem page_90_simple_vertex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P) (hs : IsSimple P) {v : E}
    (hv : v ∈ P.extremePoints ℝ) :
    {F | IsEdge P F ∧ v ∈ F}.ncard = affineDim P ∧
      (∀ T ⊆ neighbors P v, (∃! F, IsFace P F ∧ v ∈ F ∧ neighbors P v ∩ F = T) ∧
        ∃ F, IsKFace P T.ncard F ∧ v ∈ F ∧ neighbors P v ∩ F = T) ∧
      ∀ k, {F | IsKFace P k F ∧ v ∈ F}.ncard = (affineDim P).choose k := by
  have h := hs.isSimpleVertex hv
  have h1 : IsSimpleVertex P v ↔ {F | IsEdge P F ∧ v ∈ F}.ncard = affineDim P :=
    (isSimpleVertex_tfae hP hv).out 1 2
  refine ⟨h1.1 h, fun T hT => ⟨h.existsUnique_face hP hT, ?_⟩, h.ncard_faces hP⟩
  obtain ⟨h2, h3, h4⟩ := h.isFace_span hP hT
  have h5 : v ∈ P ∩ affineSpan ℝ (insert v T) :=
    ⟨hv.1, subset_affineSpan ℝ _ (mem_insert v T)⟩
  exact ⟨_, ⟨h2, ⟨v, h5⟩, h3⟩, h5, h4⟩

end LecturesOnDiscreteGeometry
