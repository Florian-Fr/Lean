module

public import TopComb.Polytopes.DiagramRealizations
public import TopComb.Polytopes.CubeSchlegelDiagrams

/-!
# Lecture 5: Schlegel diagrams

G. M. Ziegler, *Lectures on Polytopes*, Section 5.2, pp. 132–134, and Exercise 5.8, p. 146.

`P` is a polytope in a space of any finite dimension, and the point `y` beyond the facet `F` lies in
the affine hull of `P`; for a full-dimensional polytope this is no restriction. The Schlegel diagram
is `TopComb.Polytopes.schlegelDiagram hP hF hy`. Cells of complexes are nonempty by definition, and
the face posets contain the empty set as an additional element.
-/

public section

open Set Convex TopComb TopComb.Polytopes GeometricPolyhedralComplex DiagramLattice

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P F : Set E} {y : E}

/-- **Schlegel diagrams** (Definition 5.5, p. 132). Let the facet `F` of `P` be given by the valid
inequality `a x ≤ z`, and let `y` be beyond `F`. The cells of the Schlegel diagram based at `F` are
the images of the nonempty faces `G ≠ P, F` under the map
`p x = y + ((z - a y) / (a x - a y)) (x - y)`. All of them lie in the hyperplane `a x = z`. -/
theorem definition_5_5 (hP : IsPolytope P) (hF : IsFacet P F) (hy : IsBeyond P F y)
    {a : StrongDual ℝ E} {z : ℝ} (ha : ∀ x ∈ P, a x ≤ z) (hFa : F = {x ∈ P | a x = z}) :
    (schlegelDiagram hP hF hy).cells = {C | ∃ G, (IsFace P G ∧ G.Nonempty ∧ G ≠ P ∧ G ≠ F) ∧
        (fun x => y + ((z - a y) / (a x - a y)) • (x - y)) '' G = C} ∧
      ∀ C ∈ (schlegelDiagram hP hF hy).cells, C ⊆ {x | a x = z} := by
  refine ⟨Set.ext fun C => mem_cells_schlegelDiagram_iff hP hF hy ha hFa, fun C hC x hx => ?_⟩
  have h1 : x ∈ F := (sUnion_cells_schlegelDiagram hP hF hy).subset ⟨C, hC, hx⟩
  exact (hFa.subset h1).2

/-- **The Schlegel diagram is a subdivision of the facet** (Proposition 5.6, p. 133): it is a finite
complex of polytopes with the underlying set `F`, and it is combinatorially equivalent to the
complex of the proper faces `G ≠ F` of `P`. An isomorphism is given by `G ↦ p(G)`. -/
theorem proposition_5_6 (hP : IsPolytope P) (hF : IsFacet P F) (hy : IsBeyond P F y)
    {a : StrongDual ℝ E} {z : ℝ} (ha : ∀ x ∈ P, a x ≤ z) (hFa : F = {x ∈ P | a x = z}) :
    (schlegelDiagram hP hF hy).cells.Finite ∧ ⋃₀ (schlegelDiagram hP hF hy).cells = F ∧
      (deletedFaceComplex hP hF).cells = {G | IsFace P G ∧ G.Nonempty ∧ G ≠ P ∧ G ≠ F} ∧
      (deletedFaceComplex hP hF).CombinatoriallyEquivalent (schlegelDiagram hP hF hy) ∧
      ∃ e : (deletedFaceComplex hP hF).cells ≃o (schlegelDiagram hP hF hy).cells,
        ∀ G, (e G).1 = (fun x => y + ((z - a y) / (a x - a y)) • (x - y)) '' G.1 :=
  ⟨finite_cells_schlegelDiagram hP hF hy, sUnion_cells_schlegelDiagram hP hF hy, rfl,
    combinatoriallyEquivalent_schlegelDiagram hP hF hy, schlegelOrderIso hP hF hy,
    coe_schlegelOrderIso hP hF hy ha hFa⟩

omit [FiniteDimensional ℝ E] in
/-- **The central projection is a projective transformation** (p. 134 and Exercise 5.8): the map `p`
is the restriction of a projective map that is defined at all points of `P`. -/
theorem page_134_projective {a : StrongDual ℝ E} {z : ℝ} (ha : ∀ x ∈ P, a x ≤ z) (hy : z < a y) :
    ∃ A : (E × ℝ) →ₗ[ℝ] (E × ℝ), P ⊆ projectiveDomain A ∧
      ∀ x ∈ P, y + ((z - a y) / (a x - a y)) • (x - y) = projectiveMap A x :=
  ⟨centralProjectionLinear a z y,
    fun x hx => mem_projectiveDomain_centralProjectionLinear.2 ((ha x hx).trans_lt hy),
    fun x hx => centralProjection_eq_projectiveMap ((ha x hx).trans_lt hy)⟩

/-- **"Combinatorially equivalent" cannot be replaced by "affinely isomorphic"** in Proposition 5.6
(p. 133 and Exercise 5.8). An example is the cube `[-1, 1]³` with the facet `x₂ = 1`, for every
point beyond this facet. -/
theorem exercise_5_8 {F : Set (Fin 3 → ℝ)} (hF : F = {x ∈ Polytope.cube 3 | x 2 = 1}) :
    ∃ hF : IsFacet (Polytope.cube 3) F, (∃ y, IsBeyond (Polytope.cube 3) F y) ∧
      ∀ y, ∀ hy : IsBeyond (Polytope.cube 3) F y,
        ¬ (deletedFaceComplex (Polytope.isPolytope_cube 3) hF).AffinelyIsomorphic
          (schlegelDiagram (Polytope.isPolytope_cube 3) hF hy) := by
  have h : F = {x ∈ Polytope.cube 3 | signedCoord 3 1 2 x = 1} := by
    rw [hF]
    simp only [signedCoord_apply, one_mul]
  subst h
  have hF' := isFacet_cube (n := 3) (.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) 2
  obtain ⟨x, hx⟩ := hF'.2.1.intrinsicInterior (hF'.1.convex (Polytope.isPolytope_cube 3).convex)
  obtain ⟨y, -, hy⟩ := exists_isBeyond (Polytope.isPolytope_cube 3) hF'.1 hx Filter.univ_mem
  exact ⟨hF', ⟨y, hy⟩, fun y hy => not_affinelyIsomorphic_schlegelDiagram_cube hy⟩

/-- **The cells of a Schlegel diagram meet the boundary of `F` in faces** (p. 134): `G ∩ ∂F` is a
face of `F` for every cell `G`. -/
theorem page_134_boundary (hP : IsPolytope P) (hF : IsFacet P F) (hy : IsBeyond P F y) {G : Set E}
    (hG : G ∈ (schlegelDiagram hP hF hy).cells) : IsFace F (G ∩ (F \ intrinsicInterior ℝ F)) := by
  have h := (isDiagram_schlegelDiagram hP hF hy hF.2.2.2.symm).isFace_inter G hG
  rwa [sUnion_cells_schlegelDiagram hP hF hy] at h

/-- **Reconstruction of the face lattice** (p. 134). The face lattice of `P` is isomorphic to the
face poset of the diagram `D` with the elements `F = |D|` and `1̂` added. The added element `F`
corresponds to the facet `F`, and the image of a face `G ≠ P, F` corresponds to `G`. -/
theorem page_134_reconstruction (hP : IsPolytope P) (hF : IsFacet P F) (hy : IsBeyond P F y) :
    ∃ e : DiagramLattice (schlegelDiagram hP hF hy) ≃o FaceLattice P, (e base).1 = F ∧
      e top = ⊤ ∧ ∀ G : (deletedFaceComplex hP hF).cells,
        (e (ofFace (.ofCell (schlegelOrderIso hP hF hy G)))).1 = G.1 :=
  ⟨schlegelLatticeIso hP hF hy, rfl, rfl, coe_schlegelLatticeIso_face hP hF hy⟩

/-- **The order of the reconstructed lattice** (p. 134): it is inclusion on the face poset, the
element `1̂` is the greatest one, and an element `G` of the face poset is below `F` if and only if
it is a face of `F`. The dimension of `P` is at least two; for a segment the diagram is a point. -/
theorem page_134_order (hP : IsPolytope P) (hF : IsFacet P F) (hy : IsBeyond P F y)
    (hd : 2 ≤ affineDim P) (G H : (schlegelDiagram hP hF hy).FacePoset) :
    ((ofFace G : DiagramLattice (schlegelDiagram hP hF hy)) ≤ ofFace H ↔ G.1 ⊆ H.1) ∧
      ((ofFace G : DiagramLattice (schlegelDiagram hP hF hy)) ≤ base ↔ IsFace F G.1) ∧
      ∀ x : DiagramLattice (schlegelDiagram hP hF hy), x ≤ top := by
  have h1 := hF.2.2.2
  have h2 := (isDiagram_schlegelDiagram hP hF hy h1.symm).face_le_base_iff (by omega) (G := G)
  rw [sUnion_cells_schlegelDiagram hP hF hy] at h2
  exact ⟨Iff.rfl, h2, fun x => le_top⟩

/-- **The Schlegel diagram determines the combinatorial type of the polytope** (p. 134): if Schlegel
diagrams of the polytopes `P` and `Q` are combinatorially equivalent, then the face lattices of `P`
and `Q` are isomorphic, by an isomorphism that maps the facet of one diagram to the facet of the
other one. -/
theorem page_134_type {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Q H : Set V} {w : V} (hP : IsPolytope P) (hF : IsFacet P F) (hy : IsBeyond P F y)
    (hQ : IsPolytope Q) (hH : IsFacet Q H) (hw : IsBeyond Q H w)
    (h : (schlegelDiagram hP hF hy).CombinatoriallyEquivalent (schlegelDiagram hQ hH hw)) :
    ∃ e : FaceLattice P ≃o FaceLattice Q, (e ⟨F, hF.1⟩).1 = H := by
  have h1 := isDiagram_schlegelDiagram hP hF hy hF.2.2.2.symm
  have h2 := isDiagram_schlegelDiagram hQ hH hw hH.2.2.2.symm
  have h3 := h1.eq_of_combinatoriallyEquivalent h2 h
  obtain ⟨φ, hφ⟩ := (h1.combinatoriallyEquivalent_iff_lattice (h3 ▸ h2)).1 h
  refine ⟨((schlegelLatticeIso hP hF hy).symm.trans φ).trans (schlegelLatticeIso hQ hH hw), ?_⟩
  have h4 : (schlegelLatticeIso hP hF hy).symm ⟨F, hF.1⟩ = base :=
    (OrderIso.symm_apply_eq _).2 (Subtype.ext rfl)
  rw [OrderIso.trans_apply, OrderIso.trans_apply, h4, hφ]
  rfl

end LecturesOnPolytopes
