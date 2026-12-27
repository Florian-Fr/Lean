module

public import TopComb.Polytopes.NonregularSubdivision

/-!
# Lecture 5: a subdivision that is not regular

G. M. Ziegler, *Lectures on Polytopes*, Section 5.1, p. 132.

The points `v₁, …, v₆` are `twistedPoint 0, …, twistedPoint 5`; their coordinates are `(0, 0)`,
`(4, 0)`, `(0, 4)` and `(1, 2)`, `(1, 1)`, `(2, 1)`. The triangles are `v₄v₅v₆`, `v₁v₂v₅`, `v₂v₅v₆`,
`v₂v₃v₆`, `v₃v₄v₆`, `v₁v₃v₄`, `v₁v₄v₅`.
-/

public section

open Set Convex TopComb TopComb.Polytopes TopComb.Subdivisions

namespace LecturesOnPolytopes

/-- **A triangulation of a triangle that is not regular** (p. 132): a finite complex of simplices in
the plane whose underlying set is the triangle `v₁v₂v₃` and whose vertices are `v₁, …, v₆`. Its
cells are the nonempty faces of the seven triangles of the figure, `twistedCell 0, …,
twistedCell 6`. -/
theorem page_132 : ∃ Γ : GeometricPolyhedralComplex Plane, Γ.cells.Finite ∧
    ⋃₀ Γ.cells = convexHull ℝ {twistedPoint 0, twistedPoint 1, twistedPoint 2} ∧
    Γ.cells = {F | F.Nonempty ∧ ∃ s, IsFace (twistedCell s) F} ∧
    (∀ s, twistedCell s = convexHull ℝ (twistedPoint '' (![{3, 4, 5}, {0, 1, 4}, {1, 4, 5},
      {1, 2, 5}, {2, 3, 5}, {0, 2, 3}, {0, 3, 4}] : Fin 7 → Set (Fin 6)) s)) ∧
    (∀ P ∈ Γ.cells, IsSimplex P) ∧ Γ.vertices = range twistedPoint ∧ ¬ Γ.IsRegular := by
  refine ⟨twistedTriangulation, finite_cells_twistedTriangulation,
    sUnion_cells_twistedTriangulation,
    ?_, fun s => ?_, fun _ => isSimplex_of_mem_twistedTriangulation, vertices_twistedTriangulation,
    not_isRegular_twistedTriangulation⟩
  · ext F
    simp [twistedTriangulation, GeometricPolyhedralComplex.mem_cells_generated]
  · fin_cases s <;> simp [twistedCell, twistedTriangle]

/-- **The cyclic inequalities** (p. 132). Let the triangles `v₁v₂v₃` and `v₅v₆v₄` be homothetic. A
complex with cells that contain `v₁, v₂, v₅` but not `v₆`, `v₂, v₃, v₆` but not `v₄`, and
`v₃, v₁, v₄` but not `v₅` is not regular: a convex function `f` with `f v₄ = f v₅ = f v₆ = 0` would
satisfy `f v₁ > f v₂ > f v₃ > f v₁`. -/
theorem page_132_cycle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Γ : GeometricPolyhedralComplex E} {v₁ v₂ v₃ v₄ v₅ v₆ : E} {c : ℝ}
    (hc : 0 < c) (h₁ : v₂ - v₁ = c • (v₆ - v₅)) (h₂ : v₃ - v₂ = c • (v₄ - v₆))
    {P₁ P₂ P₃ : Set E} (hP₁ : P₁ ∈ Γ.cells) (hP₂ : P₂ ∈ Γ.cells) (hP₃ : P₃ ∈ Γ.cells)
    (H₁ : v₁ ∈ P₁ ∧ v₂ ∈ P₁ ∧ v₅ ∈ P₁ ∧ v₆ ∉ P₁) (H₂ : v₂ ∈ P₂ ∧ v₃ ∈ P₂ ∧ v₆ ∈ P₂ ∧ v₄ ∉ P₂)
    (H₃ : v₃ ∈ P₃ ∧ v₁ ∈ P₃ ∧ v₄ ∈ P₃ ∧ v₅ ∉ P₃) : ¬ Γ.IsRegular :=
  GeometricPolyhedralComplex.not_isRegular_of_cyclic hc h₁ h₂ hP₁ hP₂ hP₃
    H₁.1 H₁.2.1 H₁.2.2.1 H₁.2.2.2 H₂.1 H₂.2.1 H₂.2.2.1 H₂.2.2.2 H₃.1 H₃.2.1 H₃.2.2.1 H₃.2.2.2

/-- **A triangulation of a point configuration that is not regular** (p. 132), in terms of sets of
labels. -/
theorem page_132_labels : ∃ S : Subdivision twistedPoint, S.IsTriangulation ∧ ¬ S.IsRegular :=
  exists_isTriangulation_not_isRegular

end LecturesOnPolytopes
