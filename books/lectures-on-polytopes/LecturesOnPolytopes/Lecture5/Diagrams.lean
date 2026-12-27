module

public import TopComb.Polytopes.SimplicialDiagrams
public import TopComb.Polytopes.RegularDiagrams

/-!
# Lecture 5: `d`-diagrams

G. M. Ziegler, *Lectures on Polytopes*, Section 5.3, pp. 138–139, and Exercises 5.2 and 5.7,
pp. 145–146.

A complex `Γ` in `E` is a Schlegel diagram, `Γ.IsSchlegel`, if its copy in the hyperplane `E × {0}`
of `E × ℝ` is the Schlegel diagram of a polytope in `E × ℝ`. This property is invariant under affine
maps that are injective on the underlying set. The face lattice of a diagram, with the additional
elements `|D|` and `1̂`, is `TopComb.GeometricPolyhedralComplex.DiagramLattice`.
-/

public section

open Set Convex TopComb TopComb.Polytopes TopComb.Subdivisions GeometricPolyhedralComplex
  DiagramLattice

namespace LecturesOnPolytopes

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {D : GeometricPolyhedralComplex E} {d : ℕ}

omit [FiniteDimensional ℝ E] in
/-- **Diagrams** (Definition 5.7, p. 138): a `d`-diagram is a finite nonempty complex whose
underlying set `P = |D|` is a polytope of dimension `d`, such that `G ∩ ∂P` is a face of `P` for
every cell `G`. -/
theorem definition_5_7 : D.IsDiagram d ↔ D.cells.Finite ∧ D.cells.Nonempty ∧
    IsPolytope (⋃₀ D.cells) ∧ affineDim (⋃₀ D.cells) = d ∧
      ∀ G ∈ D.cells, IsFace (⋃₀ D.cells) (G ∩ (⋃₀ D.cells \ intrinsicInterior ℝ (⋃₀ D.cells))) :=
  ⟨fun h => ⟨h.finite, h.nonempty, h.isPolytope, h.affineDim_eq, h.isFace_inter⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

omit [FiniteDimensional ℝ E] in
/-- **Simplicial diagrams** (Definition 5.7, p. 138): the underlying set and all cells are
simplices. -/
theorem definition_5_7_simplicial : D.IsSimplicialDiagram ↔
    IsSimplex (⋃₀ D.cells) ∧ ∀ G ∈ D.cells, IsSimplex G := Iff.rfl

omit [FiniteDimensional ℝ E] in
/-- **Simple diagrams** (Definition 5.7, p. 138): every vertex of `|D|` lies in exactly `d` cells of
dimension `d`, and every other vertex of `D` lies in exactly `d + 1` cells of dimension `d`. -/
theorem definition_5_7_simple : D.IsSimpleDiagram d ↔
    (∀ v ∈ (⋃₀ D.cells).extremePoints ℝ, {G ∈ D.cells | v ∈ G ∧ affineDim G = d}.ncard = d) ∧
      ∀ v ∈ D.vertices, v ∉ (⋃₀ D.cells).extremePoints ℝ →
        {G ∈ D.cells | v ∈ G ∧ affineDim G = d}.ncard = d + 1 := Iff.rfl

/-- **Every Schlegel diagram of a `(d + 1)`-polytope is a `d`-diagram** (p. 138). -/
theorem page_138_schlegel {P F : Set V} {y : V} (hP : IsPolytope P) (hF : IsFacet P F)
    (hy : IsBeyond P F y) (hd : affineDim P = d + 1) : (schlegelDiagram hP hF hy).IsDiagram d :=
  isDiagram_schlegelDiagram hP hF hy hd

/-- **The property "Schlegel" of a complex** (pp. 134 and 138). The Schlegel diagram of a polytope
in any space has this property, and the property is invariant under affine maps that are injective
on the underlying convex set. -/
theorem page_138_isSchlegel :
    (∀ {P F : Set V} {y : V} (hP : IsPolytope P) (hF : IsFacet P F) (hy : IsBeyond P F y),
      (schlegelDiagram hP hF hy).IsSchlegel) ∧
    ∀ (D : GeometricPolyhedralComplex E) (D' : GeometricPolyhedralComplex V) (A : E →ᵃ[ℝ] V),
      Convex ℝ (⋃₀ D.cells) → InjOn A (⋃₀ D.cells) → D'.cells = (A '' ·) '' D.cells →
        (D.IsSchlegel ↔ D'.IsSchlegel) :=
  ⟨isSchlegel_schlegelDiagram, fun _ _ _ hconv hA h => isSchlegel_iff_of_image hA hconv h⟩

/-- **A Schlegel diagram of `P` is simplicial if and only if `P` is simplicial** (p. 138). -/
theorem page_138_simplicial {P F : Set V} {y : V} (hP : IsPolytope P) (hF : IsFacet P F)
    (hy : IsBeyond P F y) :
    (schlegelDiagram hP hF hy).IsSimplicialDiagram ↔ Polytope.IsSimplicial P :=
  isSimplicialDiagram_schlegelDiagram_iff hP hF hy

/-- **A Schlegel diagram of `P` is simple if and only if `P` is simple** (p. 138), for polytopes of
dimension `d + 1 ≥ 2`. -/
theorem page_138_simple {P F : Set V} {y : V} (hP : IsPolytope P) (hF : IsFacet P F)
    (hy : IsBeyond P F y) (hd : 1 ≤ d) (hdP : affineDim P = d + 1) :
    (schlegelDiagram hP hF hy).IsSimpleDiagram d ↔ IsSimple P :=
  isSimpleDiagram_schlegelDiagram_iff hP hF hy hd hdP

/-- **Simplicial diagrams in terms of the face lattice** (p. 138): a `d`-diagram, `d ≥ 1`, is
simplicial if and only if all lower intervals `[∅, G]` with `G ≠ 1̂` of its face lattice are
boolean. -/
theorem page_138_simplicial_lattice (h : D.IsDiagram d) (hd : 1 ≤ d) :
    D.IsSimplicialDiagram ↔ ∀ G : DiagramLattice D, G ≠ ⊤ → IsBooleanPoset (Set.Iic G) :=
  h.isSimplicialDiagram_iff hd

/-- **Simple diagrams in terms of the face lattice** (p. 138): a `d`-diagram, `d ≥ 1`, is simple if
and only if all upper intervals `[G, 1̂]` with `G ≠ ∅` of its face lattice are boolean. -/
theorem page_138_simple_lattice (h : D.IsDiagram d) (hd : 1 ≤ d) :
    D.IsSimpleDiagram d ↔ ∀ G : DiagramLattice D, G ≠ ⊥ → IsBooleanPoset (Set.Ici G) :=
  h.isSimpleDiagram_iff hd

/-- **Subdivisions that are not diagrams** (p. 138): the complex of all faces of a polytope of
positive dimension is a regular subdivision of the polytope, but not a diagram. -/
theorem page_138_not_diagram {P : Set E} (hP : IsPolytope P) (hd : 1 ≤ affineDim P) (k : ℕ) :
    (faceComplex hP).IsRegular ∧ ⋃₀ (faceComplex hP).cells = P ∧ ¬ (faceComplex hP).IsDiagram k :=
  ⟨isRegular_faceComplex hP, sUnion_cells_faceComplex hP, not_isDiagram_faceComplex hP hd k⟩

/-- **Schlegel diagrams in terms of functions** (Exercise 5.2, p. 145, in a form without linear
inequalities). A complex is a Schlegel diagram if and only if it is finite and nonempty with a
convex underlying set `Q`, and there is a function `f` that is zero on the relative boundary of `Q`
and negative in the relative interior, such that every cell is the set on which `f` agrees with an
affine function below it. -/
theorem exercise_5_2_schlegel : D.IsSchlegel ↔ D.cells.Finite ∧ D.cells.Nonempty ∧
    Convex ℝ (⋃₀ D.cells) ∧ ∃ f : E → ℝ, (∀ x ∈ ⋃₀ D.cells, f x ≤ 0) ∧
      (∀ x ∈ ⋃₀ D.cells, f x = 0 ↔ x ∉ intrinsicInterior ℝ (⋃₀ D.cells)) ∧
      ∀ G ∈ D.cells, ∃ ℓ : E →ᵃ[ℝ] ℝ, ∀ x ∈ ⋃₀ D.cells, ℓ x ≤ f x ∧ (ℓ x = f x ↔ x ∈ G) :=
  isSchlegel_iff_exists_function.trans (and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => exists_congr fun _ =>
      ⟨fun h => ⟨h.nonpos, h.eq_zero_iff, h.exists_affineMap⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩)

/-- **Schlegel diagrams are regular** (Proposition 5.9, p. 139). -/
theorem proposition_5_9 (h : D.IsSchlegel) : D.IsRegular := h.isRegular

/-- **Regular diagrams in a simplex are Schlegel diagrams** (Proposition 5.9, p. 139): the converse
is true if the underlying set is a simplex. -/
theorem proposition_5_9_simplex (h : D.IsDiagram d) (hs : IsSimplex (⋃₀ D.cells)) :
    D.IsSchlegel ↔ D.IsRegular := h.isSchlegel_iff_isRegular hs

/-- **A regular diagram that is not a Schlegel diagram** (Proposition 5.9, p. 139): the converse is
not true in general. The example is a subdivision of a square into two quadrilaterals and two
triangles, with two vertices in the interior. Compare Exercise 5.7, where another diagram of a
square is printed. -/
theorem proposition_5_9_converse : ∃ D : GeometricPolyhedralComplex Plane, D.IsDiagram 2 ∧
    D.IsRegular ∧ ¬ D.IsSchlegel ∧
      ⋃₀ D.cells = {x | 0 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 4} :=
  ⟨squareDiagram, isDiagram_squareDiagram, isRegular_squareDiagram, not_isSchlegel_squareDiagram,
    sUnion_cells_squareDiagram⟩

/-- **Diagrams that are combinatorially equivalent to Schlegel diagrams** (pp. 138–139): a
`d`-diagram `D` in `E` has this property if and only if its reconstructed face lattice is the face
lattice of a `(d + 1)`-polytope in `E × ℝ`. -/
theorem page_139_realizable (h : D.IsDiagram d) :
    D.IsCombinatoriallySchlegel ↔ ∃ P : Set (E × ℝ), IsPolytope P ∧ affineDim P = d + 1 ∧
      Nonempty (DiagramLattice D ≃o FaceLattice P) := h.isCombinatoriallySchlegel_iff

/-- **The combinatorial information in a diagram** (p. 139): two `d`-diagrams are combinatorially
equivalent if and only if there is an isomorphism of their reconstructed face lattices that maps the
distinguished coatom `|D|` to the distinguished coatom `|D'|`. -/
theorem page_139_pair {D' : GeometricPolyhedralComplex V} (h : D.IsDiagram d)
    (h' : D'.IsDiagram d) : D.CombinatoriallyEquivalent D' ↔
      ∃ φ : DiagramLattice D ≃o DiagramLattice D', φ base = base :=
  h.combinatoriallyEquivalent_iff_lattice h'

/-- **Every Schlegel diagram is invertible** (p. 139): for every coatom `c` of the reconstructed
face lattice `L` there is a diagram that corresponds to the pair `(L, c)`. It can be chosen as a
Schlegel diagram. -/
theorem page_139_invertible (h : D.IsSchlegel) : D.IsInvertible ∧
    ∀ c : DiagramLattice D, IsCoatom c → ∃ D' : GeometricPolyhedralComplex E, D'.IsSchlegel ∧
      ∃ φ : DiagramLattice D' ≃o DiagramLattice D, φ base = c :=
  ⟨h.isInvertible, fun _ hc =>
    let ⟨D', h1, _, h2⟩ := h.isCombinatoriallySchlegel.exists_base h.isDiagram hc
    ⟨D', h1, h2⟩⟩

/-- **Every Schlegel diagram has a polar diagram** (p. 139): for every atom `a` of the reconstructed
face lattice `L`, that is, for every vertex, there is a diagram that corresponds to the pair
`(L^op, a)`. It can be chosen as a Schlegel diagram. -/
theorem page_139_polar (h : D.IsSchlegel) : D.HasPolarDiagram ∧
    ∀ a : DiagramLattice D, IsAtom a → ∃ D' : GeometricPolyhedralComplex E, D'.IsSchlegel ∧
      ∃ φ : DiagramLattice D' ≃o (DiagramLattice D)ᵒᵈ, φ base = OrderDual.toDual a :=
  ⟨h.hasPolarDiagram, fun _ ha =>
    let ⟨D', h1, _, h2⟩ := h.isCombinatoriallySchlegel.exists_polar h.isDiagram ha
    ⟨D', h1, h2⟩⟩

end LecturesOnPolytopes
