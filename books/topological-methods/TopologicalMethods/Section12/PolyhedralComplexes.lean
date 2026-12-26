module

public import TopComb.PolyhedralSpheres.Subdivisions

/-!
# Section 12: subdivisions of polyhedral complexes

A. Björner, *Topological methods*, item 12.2, p. 1859.

`GeometricPolyhedralComplex E` is a set of nonempty polytopes in the finite-dimensional real normed
space `E`, for example `ℝ^d`, that contains the nonempty faces of its members and in which two
members meet in a common face, which may be empty. The underlying space is `⋃₀ Γ.cells`. The
complexes may be infinite. `ofSimplicialComplex K` is the polyhedral complex of the simplices of a
geometric simplicial complex `K`.
-/

public section

open Set TopComb TopComb.GeometricPolyhedralComplex TauCeti.AbstractSimplicialComplex

namespace TopologicalMethods

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **12.2, the definition of a subdivision** (p. 1859): the two complexes have the same underlying
space, and every cell of the first one is a subset of a cell of the second one. -/
theorem item_12_2_subdivision_iff {Γ₁ Γ₂ : GeometricPolyhedralComplex E} :
    IsSubdivision Γ₁ Γ₂ ↔
      ⋃₀ Γ₁.cells = ⋃₀ Γ₂.cells ∧ ∀ P ∈ Γ₁.cells, ∃ Q ∈ Γ₂.cells, P ⊆ Q :=
  Iff.rfl

variable [FiniteDimensional ℝ E]

/-- **12.2, subdivisions by order complexes** (p. 1859): let `Γ` be a polyhedral complex, and let
`c P` be a point in the relative interior of `P` for every cell `P`. There is a geometric simplicial
complex `K` that subdivides `Γ` and realizes the order complex of the face poset of `Γ`: the points
`c P` are different, and the simplices of `K` are spanned by the points `c P` for the cells `P` in a
nonempty finite chain of cells. -/
theorem item_12_2_subdivision [DecidableEq E] (Γ : GeometricPolyhedralComplex E) (c : Set E → E)
    (hc : ∀ P ∈ Γ.cells, c P ∈ intrinsicInterior ℝ P) :
    ∃ K : Geometry.SimplicialComplex ℝ E, IsSubdivision (ofSimplicialComplex K) Γ ∧
      InjOn c Γ.cells ∧ ∀ s, s ∈ K.faces ↔
        ∃ σ ∈ orderComplex Γ.cells, σ.image (fun P : Γ.cells => c P) = s :=
  ⟨pulledSubdivision Γ c (isPointChoice_of_mem_intrinsicInterior hc),
    isSubdivision_pulledSubdivision _, injOn_of_mem_intrinsicInterior hc,
    fun _ => mem_pulledSubdivision_iff_orderComplex hc⟩

/-- **12.2, triangulations without new vertices** (p. 1859): every polyhedral complex `Γ` has a
simplicial subdivision `K` whose vertices are the vertices of the cells of `Γ`. If `Γ` is finite,
then so is `K`. -/
theorem item_12_2_triangulation (Γ : GeometricPolyhedralComplex E) :
    ∃ K : Geometry.SimplicialComplex ℝ E, IsSubdivision (ofSimplicialComplex K) Γ ∧
      K.vertices = ⋃ P ∈ Γ.cells, P.extremePoints ℝ ∧ (Γ.cells.Finite → K.faces.Finite) := by
  obtain ⟨K, h1, h2, h3, -⟩ := exists_isSubdivision_vertices_eq Γ
  exact ⟨K, h1, h2, h3⟩

end TopologicalMethods
