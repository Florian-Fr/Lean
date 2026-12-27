module

public import TopComb.Polytopes.IntegralDiagrams
public import TopComb.Polytopes.NonpolytopalDiagrams

/-!
# A three-dimensional diagram that is not the diagram of a polytope

The diagram of C. Schulz with `8` vertices and ten cells of dimension three. The points
`v₁, …, v₆` are the vertices of a polytope `Q` with the facets `123`, `456`, `235`, `356`, `1245`,
`1346`; the point `v₇` lies in the interior of `Q`, and the point `v₈` lies beyond all facets of `Q`
except `456`. The diagram subdivides the tetrahedron `4568`: it consists of a bipyramid `23567`, of
the pyramids with the apex `v₇` over the other facets of `Q`, and of the pyramids with the apex `v₈`
over the facets of `Q` except `456`.

* `TopComb.Polytopes.schulzDiagram`: the complex, with integral coordinates.
* `TopComb.Polytopes.isDiagram_schulzDiagram`: **it is a `3`-diagram.**
* `TopComb.Polytopes.not_nonempty_schulzDiagram_latticeIso`: **its face lattice is not the face
  lattice of a polytope**, and `TopComb.Polytopes.not_isCombinatoriallySchlegel_schulzDiagram`: **it
  is not combinatorially equivalent to a Schlegel diagram.**

The point `v_{i+1}` has the index `i` below.

## References

* C. Schulz, *An invertible 3-diagram with 8 vertices*, Discrete Math. 28 (1979), 201–205.
* G. M. Ziegler, *Lectures on Polytopes*, Example 5.10.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

/-- The coordinates of the eight points. -/
def schulzCoords : Fin 8 → ℤ × ℤ × ℤ :=
  ![(0, 0, 1), (1, 0, 3), (0, 1, 4), (0, 0, 0), (3, 0, 0), (0, 4, 0), (1, 1, 1), (-2, -1, 11)]

/-- The vertices of the ten cells: a bipyramid; two tetrahedra and two square pyramids with the apex
`6`; three tetrahedra and two square pyramids with the apex `7`. -/
def schulzCells : Fin 10 → Finset (Fin 8) :=
  ![{1, 2, 4, 5, 6}, {0, 1, 2, 6}, {3, 4, 5, 6}, {0, 1, 3, 4, 6}, {0, 2, 3, 5, 6},
    {0, 1, 2, 7}, {1, 2, 4, 7}, {2, 4, 5, 7}, {0, 1, 3, 4, 7}, {0, 2, 3, 5, 7}]

/-- The vertices of the base, a tetrahedron. -/
def schulzBase : Finset (Fin 8) := {3, 4, 5, 7}

/-- Affine functions that separate the cells. -/
def schulzSeparator : Fin 10 → Fin 10 → ℤ × ℤ × ℤ × ℤ :=
  ![![0, (3, 2, 1, -6), (4, 3, 5, -12), (3, 4, 2, -9), (9, 4, 3, -16), (1, 1, 0, -1),
      (-3, -1, -2, 9), (-16, -12, -9, 48), (3, 8, 2, -9), (10, 4, 3, -16)],
    ![0, 0, (-1, 0, 2, -1), (-2, 2, 1, -1), (3, -3, 1, -1), (2, 3, -1, 1), (-2, -1, -1, 5),
      (-10, -7, -5, 27), (-2, 15, 1, -1), (7, -3, 1, -1)],
    ![0, 0, 0, (0, 1, -1, 0), (1, 0, -1, 0), (1, 1, -2, 1), (-1, 0, -1, 3), (-4, -3, -3, 12),
      (0, 2, -1, 0), (2, 0, -1, 0)],
    ![0, 0, 0, 0, (1, -1, 0, 0), (2, 0, -1, 1), (-3, -2, -2, 9), (-5, -4, -3, 15), (0, 1, 0, 0),
      (2, -1, 0, 0)],
    ![0, 0, 0, 0, 0, (0, 3, -1, 1), (-2, 0, -1, 4), (-6, -4, -3, 16), (-1, 3, 0, 0),
      (1, 0, 0, 0)],
    ![0, 0, 0, 0, 0, 0, (-9, -5, -4, 21), (-4, -3, -2, 11), (-2, 14, 1, -1), (13, -6, 2, -2)],
    ![0, 0, 0, 0, 0, 0, 0, (-15, -13, -8, 45), (3, 7, 2, -9), (5, 2, 2, -10)],
    ![0, 0, 0, 0, 0, 0, 0, 0, (5, 8, 3, -15), (13, 8, 6, -32)],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, (1, -2, 0, 0)],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem isSeparatedFamily_schulzCells :
    IsSeparatedFamily schulzCoords schulzCells schulzSeparator := by
  decide +kernel

/-- For each cell an affine function that is nonnegative on the base and whose zeros are the
vertices of the cell in the boundary of the base. -/
def schulzSupport : Fin 10 → ℤ × ℤ × ℤ × ℤ :=
  ![(-44, -33, -22, 132), (-33, -22, -19, 132), (0, 0, 1, 0), (0, 11, 2, 0), (11, 0, 3, 0),
    (-33, -22, -20, 132), (-44, -22, -22, 132), (-44, -33, -23, 132), (0, 11, 1, 0),
    (11, 0, 2, 0)]

theorem isLatticeDiagram_schulzCells :
    IsLatticeDiagram schulzCoords schulzBase schulzCells schulzSupport where
  exists_triple := by decide +kernel
  base_triple := by decide +kernel
  inside := by decide +kernel
  facets := by decide +kernel
  boundary := by decide +kernel

/-- **The diagram of Schulz**: the ten polytopes and their faces. -/
noncomputable def schulzDiagram : GeometricPolyhedralComplex (EuclideanSpace ℝ (Fin 3)) :=
  latticeComplex isSeparatedFamily_schulzCells

/-- **The complex is a `3`-diagram.** -/
theorem isDiagram_schulzDiagram : schulzDiagram.IsDiagram 3 :=
  isDiagram_latticeComplex _ isLatticeDiagram_schulzCells

/-- The complex subdivides the tetrahedron with the vertices `3`, `4`, `5`, `7`. -/
theorem sUnion_cells_schulzDiagram :
    ⋃₀ schulzDiagram.cells = latticeHull schulzCoords schulzBase :=
  sUnion_cells_latticeComplex _ isLatticeDiagram_schulzCells

theorem schulzCoords_injective : Function.Injective schulzCoords := by decide +kernel

theorem isSimplex_schulzBase : IsSimplex (latticeHull schulzCoords schulzBase) :=
  isSimplex_latticeHull isLatticeDiagram_schulzCells.affineDim_base (by decide)

/-- The vertices of the diagram are the eight points. -/
theorem vertices_schulzDiagram :
    schulzDiagram.vertices = range (latticePoint schulzCoords) :=
  vertices_latticeComplex _ ![5, 5, 5, 4, 0, 0, 4, 5]
    ![(0, 0, 1, -1), (-1, 0, 0, 1), (0, -1, 0, 1), (0, 1, 1, 0), (-1, 0, 0, 3), (0, -1, 0, 4),
      (-1, 0, 0, 1), (0, 0, -1, 11)] (by decide +kernel) (by decide +kernel)

/-- The three-dimensional cells are the ten polytopes. -/
theorem mem_cells_schulzDiagram_and_affineDim_iff {F : Set (EuclideanSpace ℝ (Fin 3))} :
    F ∈ schulzDiagram.cells ∧ affineDim F = 3 ↔ ∃ s, F = latticeHull schulzCoords (schulzCells s) :=
  mem_cells_latticeComplex_and_affineDim_iff _ isLatticeDiagram_schulzCells

theorem ncard_cells_schulzDiagram :
    {F ∈ schulzDiagram.cells | affineDim F = 3}.ncard = 10 :=
  ncard_cells_latticeComplex _ isLatticeDiagram_schulzCells (by decide +kernel)

/-- **The face lattice of the diagram is not the face lattice of a polytope.** The two
quadrilaterals `0134` and `0235` with the common edge `03` span a hyperplane of dimension three in
such a polytope. All vertices of the triangles `124` and `245` lie on the quadrilaterals. So the
hyperplane contains the facet `12456`, and the vertex `0` would lie in this facet. -/
theorem not_nonempty_schulzDiagram_latticeIso {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {P : Set V} (hP : IsPolytope P) :
    ¬ Nonempty (GeometricPolyhedralComplex.DiagramLattice schulzDiagram ≃o FaceLattice P) := by
  have hA := isLatticeDiagram_schulzCells.affineDim_cell 0
  have hAΓ : latticeHull schulzCoords (schulzCells 0) ∈ schulzDiagram.cells :=
    latticeHull_mem_cells _ 0 (by decide)
  have h₁ : latticeHull schulzCoords {0, 1, 3, 4} ∈ schulzDiagram.cells :=
    latticeHull_mem_cells_of_value _ 3 (by decide) (0, 1, 0, 0) (by decide +kernel)
      (by decide +kernel)
  have h₂ : latticeHull schulzCoords {0, 2, 3, 5} ∈ schulzDiagram.cells :=
    latticeHull_mem_cells_of_value _ 4 (by decide) (1, 0, 0, 0) (by decide +kernel)
      (by decide +kernel)
  have hL : latticeHull schulzCoords {0, 3} ∈ schulzDiagram.cells :=
    latticeHull_mem_cells_of_value _ 3 (by decide) (1, 1, 0, 0) (by decide +kernel)
      (by decide +kernel)
  have d₁ := (IsFacetTriple.isFacet_of_eq (c := schulzCoords) (V := schulzCells 3) (i := 0)
    (j := 1) (k := 3) (W := {0, 1, 3, 4}) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel)).2
  have d₂ := (IsFacetTriple.isFacet_of_eq (c := schulzCoords) (V := schulzCells 4) (i := 2)
    (j := 0) (k := 3) (W := {0, 2, 3, 5}) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel)).2
  have t₁ := (IsFacetTriple.isFacet_of_eq (c := schulzCoords) (V := schulzCells 0) (i := 1)
    (j := 2) (k := 4) (W := {1, 2, 4}) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel)).1
  have t₂ := (IsFacetTriple.isFacet_of_eq (c := schulzCoords) (V := schulzCells 0) (i := 2)
    (j := 5) (k := 4) (W := {2, 4, 5}) (by decide +kernel) (by decide) (by decide) (by decide)
    (by decide +kernel)).1
  have hv : ∀ {W : Finset (Fin 8)}, W ⊆ {0, 1, 3, 4} ∪ {0, 2, 3, 5} →
      IsFacet (latticeHull schulzCoords (schulzCells 0)) (latticeHull schulzCoords W) →
      ∀ v ∈ latticeHull schulzCoords W, {v} ∈ schulzDiagram.cells →
        v ∈ latticeHull schulzCoords {0, 1, 3, 4} ∪ latticeHull schulzCoords {0, 2, 3, 5} := by
    intro W hW hF v hv hvΓ
    obtain ⟨i, hi, rfl⟩ := exists_eq_latticePoint_of_vertex _ hvΓ
      (schulzDiagram.mem_of_isFace hAΓ hF.1 hF.2.1) hv
    exact (Finset.mem_union.1 (hW hi)).imp latticePoint_mem latticePoint_mem
  refine GeometricPolyhedralComplex.not_nonempty_latticeIso_of_two_facets hP h₁ h₂ hL hAΓ d₁ d₂
    (latticeHull_mono (by decide)) (latticeHull_mono (by decide))
    (by rw [affineDim_latticeHull_pair (by decide)]) hA t₁ t₂ (fun h => ?_) (hv (by decide) t₁)
    (hv (by decide) t₂) fun h => ?_
  · -- the point `5` lies in only one of the triangles
    exact latticePoint_notMem (c := schulzCoords) (V := {1, 2, 4}) (j := 5) (0, -1, 0, 1)
      (by decide +kernel) (by decide +kernel) (h ▸ latticePoint_mem (by decide))
  · -- the point `0` does not lie in the bipyramid
    exact latticePoint_notMem (c := schulzCoords) (V := schulzCells 0) (j := 0) (3, 2, 1, -6)
      (by decide +kernel) (by decide +kernel) (h (latticePoint_mem (by decide)))

/-- **The diagram of Schulz is not combinatorially equivalent to a Schlegel diagram.** -/
theorem not_isCombinatoriallySchlegel_schulzDiagram :
    ¬ schulzDiagram.IsCombinatoriallySchlegel := fun h => by
  obtain ⟨P, hP, -, hφ⟩ := isDiagram_schulzDiagram.isCombinatoriallySchlegel_iff.1 h
  exact not_nonempty_schulzDiagram_latticeIso hP hφ

end TopComb.Polytopes
