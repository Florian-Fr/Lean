module

public import TopComb.Polytopes.RudinTriangulation
public import TopComb.Shelling.FacetRemoval

/-!
# Lecture 8: triangulations that are not shellable

G. M. Ziegler, *Lectures on Polytopes*, Section 8.1, Theorem 8.8, p. 237, and the notes, p. 275.

The triangulation is the one of M. E. Rudin, with explicit integral coordinates in three-dimensional
space. A finite complex is shellable if its face poset, with the empty set as an element, is
shellable in the sense of Definition 8.1.
-/

public section

open Set Convex TopComb TopComb.Polytopes TopComb.CellShelling TopComb.StrictImplications

namespace LecturesOnPolytopes

/-- **A tetrahedron has a triangulation that is not shellable** (Theorem 8.8, p. 237). This holds
for every three-dimensional simplex `P`: there is a finite complex of simplices with the support `P`
that is not shellable. -/
theorem theorem_8_8 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsSimplex P) (hd : affineDim P = 3) :
    ∃ Γ : GeometricPolyhedralComplex E, Γ.cells.Finite ∧ ⋃₀ Γ.cells = P ∧
      (∀ F ∈ Γ.cells, IsSimplex F) ∧ ¬ IsShellable (univ : Set Γ.FacePoset) :=
  let ⟨Γ, _, h1, h2, h3, _, h4, _⟩ := exists_triangulation_isSimplex_not_isShellable hP hd
  ⟨Γ, h1, h2, h3, h4⟩

/-- **Rudin's triangulation** (p. 237, after Theorem 8.8): a triangulation of a tetrahedron with
`14` vertices and `41` tetrahedra, all vertices on the boundary of the large tetrahedron, that is
not shellable. -/
theorem theorem_8_8_rudin : IsSimplex rudinTetrahedron ∧ affineDim rudinTetrahedron = 3 ∧
    rudinTriangulation.cells.Finite ∧ ⋃₀ rudinTriangulation.cells = rudinTetrahedron ∧
    (∀ F ∈ rudinTriangulation.cells, IsSimplex F) ∧ rudinTriangulation.vertices.ncard = 14 ∧
    {F ∈ rudinTriangulation.cells | affineDim F = 3}.ncard = 41 ∧
    rudinTriangulation.vertices ⊆ frontier rudinTetrahedron ∧
    ¬ IsShellable (univ : Set rudinTriangulation.FacePoset) :=
  ⟨isSimplex_rudinTetrahedron, affineDim_rudinTetrahedron, finite_cells_rudinTriangulation,
    sUnion_cells_rudinTriangulation, fun _ hF => isSimplex_of_mem_rudinTriangulation hF,
    ncard_vertices_rudinTriangulation, ncard_tetrahedra_rudinTriangulation,
    vertices_rudinTriangulation_subset_frontier, not_isShellable_rudinTriangulation⟩

/-- **A triangulation of a tetrahedron that is not a regular subdivision** (Theorem 8.8, p. 237,
with Corollary 8.14, p. 243): regular subdivisions are shellable. -/
theorem theorem_8_8_not_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsSimplex P) (hd : affineDim P = 3) :
    ∃ Γ : GeometricPolyhedralComplex E, Γ.cells.Finite ∧ ⋃₀ Γ.cells = P ∧
      (∀ F ∈ Γ.cells, IsSimplex F) ∧ Γ.vertices ⊆ intrinsicFrontier ℝ P ∧ ¬ Γ.IsRegular :=
  let ⟨Γ, _, h1, h2, h3, h4, _, h5⟩ := exists_triangulation_isSimplex_not_isShellable hP hd
  ⟨Γ, h1, h2, h3, h4, h5⟩

/-- **A stronger property** (an addition to Theorem 8.8, p. 237): the abstract complex of Rudin's
triangulation is a combinatorial ball, and the complex of any `40` of the `41` tetrahedra is not a
combinatorial ball. -/
theorem theorem_8_8_removal :
    Nonempty (LexShelling.FaceOrEmpty rudinBall ≃o rudinTriangulation.FacePoset) ∧
      rudinBall.IsCombinatorialBall 3 ∧ ∀ i, ¬ (rudinBallRemoval i).IsCombinatorialBall 3 :=
  ⟨nonempty_facePosetIso_rudinTriangulation, isCombinatorialBall_rudinBall,
    not_isCombinatorialBall_rudinBallRemoval⟩

/-- **Convex position** (notes to Lecture 8, p. 275): a complex with the same face poset as Rudin's
triangulation is a triangulation of a three-dimensional polytope whose vertices are exactly the `14`
vertices of the triangulation. It is not shellable. -/
theorem page_275_convex_position : IsPolytope convexRudinPolytope ∧
    affineDim convexRudinPolytope = 3 ∧ (convexRudinPolytope.extremePoints ℝ).ncard = 14 ∧
    convexRudinTriangulation.cells.Finite ∧
    ⋃₀ convexRudinTriangulation.cells = convexRudinPolytope ∧
    (∀ F ∈ convexRudinTriangulation.cells, IsSimplex F) ∧
    {F ∈ convexRudinTriangulation.cells | affineDim F = 3}.ncard = 41 ∧
    convexRudinTriangulation.vertices = convexRudinPolytope.extremePoints ℝ ∧
    rudinTriangulation.CombinatoriallyEquivalent convexRudinTriangulation ∧
    ¬ IsShellable (univ : Set convexRudinTriangulation.FacePoset) :=
  ⟨isPolytope_convexRudinPolytope, affineDim_convexRudinPolytope,
    vertices_convexRudinTriangulation ▸ ncard_vertices_convexRudinTriangulation,
    finite_cells_convexRudinTriangulation, sUnion_cells_convexRudinTriangulation,
    fun _ hF => isSimplex_of_mem_convexRudinTriangulation hF,
    ncard_tetrahedra_convexRudinTriangulation, vertices_convexRudinTriangulation,
    combinatoriallyEquivalent_convexRudinTriangulation, not_isShellable_convexRudinTriangulation⟩

end LecturesOnPolytopes
