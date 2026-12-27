module

public import TopComb.Polytopes.InteriorPoints
public import TopComb.Polytopes.VertexFacetIncidence
public import TopComb.Polytopes.FacetInequalities

/-!
# Lecture 2: vertices, facets and interior points

G. M. Ziegler, *Lectures on Polytopes*, Sections 2.1–2.3, pp. 51–61.

A facet of `P` (`Convex.IsFacet P H`) is a nonempty proper face of dimension `dim P - 1`. For a
point there are no facets: the only proper face is the empty set. The set `faceVertexSets P`
consists of the vertex sets of the faces, and `facetVertexSets P` of those of the facets.
-/

public section

open Set Convex TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Proposition 2.3(iv)** (p. 53). A face of `P` is the intersection of `P` with the affine hull
of the face. This holds for every set `P`. -/
theorem proposition_2_3_iv {P F : Set E} (hF : IsFace P F) : F = P ∩ (affineSpan ℝ F : Set E) :=
  (inter_affineSpan_eq hF).symm

variable [FiniteDimensional ℝ E] {P : Set E}

/-- **Vertices as minimal faces** (Section 2.1, p. 51). The vertices of a polytope are its minimal
nonempty faces. -/
theorem page_51_vertices (hP : IsPolytope P) (F : Set E) :
    (∃ v ∈ P.extremePoints ℝ, F = {v}) ↔ Minimal (fun G => IsFace P G ∧ G.Nonempty) F :=
  exists_eq_singleton_iff_minimal hP

/-- **Facets as maximal faces** (Section 2.1, p. 51). The facets of a polytope of dimension at least
one, that is, its faces of dimension `dim P - 1`, are its maximal proper faces. (For a point the
maximal proper face is the empty set.) -/
theorem page_51_facets (hP : IsPolytope P) (hd : 1 ≤ affineDim P) (F : Set E) :
    IsFacet P F ↔ Maximal (fun G => IsFace P G ∧ G ≠ P) F :=
  isFacet_iff_maximal hP hd

/-- **Atoms and coatoms of the face lattice** (Section 2.2, p. 56). The atoms are the vertices, and
for a polytope of dimension at least one the coatoms are the facets. -/
theorem page_56_atoms_coatoms (hP : IsPolytope P) :
    (∀ F : FaceLattice P, IsAtom F ↔ ∃ v ∈ P.extremePoints ℝ, F.1 = {v}) ∧
      (1 ≤ affineDim P → ∀ F : FaceLattice P, IsCoatom F ↔ IsFacet P F.1) :=
  ⟨fun _ => isAtom_iff hP, fun hd _ => isCoatom_iff_isFacet hP hd⟩

/-- **Theorem 2.7(v)** (p. 57). The face lattice of a polytope is atomic and coatomic: every face is
a least upper bound of a set of atoms and a greatest lower bound of a set of coatoms. -/
theorem theorem_2_7_v (hP : IsPolytope P) :
    IsAtomistic (FaceLattice P) ∧ IsCoatomistic (FaceLattice P) := by
  have := Fact.mk hP
  exact ⟨inferInstance, inferInstance⟩

/-- **Faces as intersections of facets** (Section 2.2, p. 58). A subset of a polytope of dimension
at least one is a face if and only if it is an intersection of facets; the intersection of the empty
family is the polytope. Every face is the intersection of all facets that contain it. -/
theorem page_58_faces (hP : IsPolytope P) (hd : 1 ≤ affineDim P) :
    (∀ F, IsFace P F ↔ ∃ S : Set (Set E), (∀ H ∈ S, IsFacet P H) ∧ F = P ∩ ⋂₀ S) ∧
      ∀ F, IsFace P F → F = P ∩ ⋂₀ {H | IsFacet P H ∧ F ⊆ H} :=
  ⟨fun _ => isFace_iff_exists_facets hP hd, fun _ hF => eq_inter_facets hP hd hF⟩

/-- **Vertex sets of faces** (Section 2.2, p. 58). The nonempty vertex sets of faces are the
nonempty intersections of vertex sets of facets, where the intersection of the empty family is the
set of all vertices. -/
theorem page_58_vertex_sets (hP : IsPolytope P) (S : Set (P.extremePoints ℝ)) :
    S ∈ faceVertexSets P ↔ S = ∅ ∨ ∃ T ⊆ facetVertexSets P, S = ⋂₀ T :=
  mem_faceVertexSets_iff hP

/-- **Combinatorial equivalence** (Section 2.2, p. 58). For two polytopes the following are
equivalent: the face lattices are isomorphic; there is a bijection between the vertices that
respects the vertex sets of the faces; there is a bijection between the vertices that respects the
vertex sets of the facets. -/
theorem page_58_equivalence {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {Q : Set E'} (hP : IsPolytope P) (hQ : IsPolytope Q) :
    [Nonempty (FaceLattice P ≃o FaceLattice Q),
      ∃ σ : P.extremePoints ℝ ≃ Q.extremePoints ℝ,
        ∀ S, S ∈ faceVertexSets P ↔ σ '' S ∈ faceVertexSets Q,
      ∃ σ : P.extremePoints ℝ ≃ Q.extremePoints ℝ,
        ∀ S, S ∈ facetVertexSets P ↔ σ '' S ∈ facetVertexSets Q].TFAE := by
  tfae_have 1 ↔ 2 := nonempty_orderIso_iff_faceVertexSets hP hQ
  tfae_have 1 ↔ 3 := nonempty_orderIso_iff_facetVertexSets hP hQ
  tfae_finish

/-- **Lemma 2.8** (p. 59). For a polytope `P` in a space of dimension `d` and `y ∈ P` the following
are equivalent: `y` is in no face of dimension smaller than `d`; no nontrivial inequality that is
tight at `y` is valid for `P`; `y` is a combination with positive weights of `d + 1` affinely
independent points of `P`; `y` is the barycenter of `d + 1` such points; `y` is in the topological
interior of `P`. -/
theorem lemma_2_8 (hP : IsPolytope P) {y : E} (hy : y ∈ P) {d : ℕ} (hd : Module.finrank ℝ E = d) :
    [∀ F, IsFace P F → y ∈ F → ¬ affineDim F < d,
      ∀ (a : StrongDual ℝ E) (a₀ : ℝ), a y = a₀ → a ≠ 0 → ¬ ∀ x ∈ P, a x ≤ a₀,
      ∃ (x : Fin (d + 1) → E) (w : Fin (d + 1) → ℝ), AffineIndependent ℝ x ∧ (∀ i, x i ∈ P) ∧
        (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ y = ∑ i, w i • x i,
      ∃ x : Fin (d + 1) → E, AffineIndependent ℝ x ∧ (∀ i, x i ∈ P) ∧
        y = (1 / (d + 1) : ℝ) • ∑ i, x i,
      y ∈ interior P].TFAE := by
  have h := tfae_mem_interior hP hy hd
  tfae_have 5 ↔ 1 := h.out 1 2
  tfae_have 5 ↔ 2 := h.out 1 3
  tfae_have 5 ↔ 3 := h.out 1 4
  tfae_have 5 ↔ 4 := h.out 1 5
  tfae_finish

/-- **Polytopes without interior points** (p. 60). A nonempty polytope has an interior point if and
only if its dimension is the dimension of the space. -/
theorem page_60_interior (hP : IsPolytope P) (hne : P.Nonempty) :
    (interior P).Nonempty ↔ affineDim P = Module.finrank ℝ E := by
  rw [← affineSpan_eq_top_iff hne]
  exact hP.convex.interior_nonempty_iff_affineSpan_eq_top

/-- **Lemma 2.9** (p. 60). For a polytope `P` of dimension `k` and `y ∈ P` the following are
equivalent: `y` is in no proper face; every valid inequality with equality at `y` is an equation on
`P`; `y` is a combination with positive weights of `k + 1` affinely independent points of `P`; `y`
is the barycenter of `k + 1` such points; `y` is in the interior of `P` relative to its affine hull.
-/
theorem lemma_2_9 (hP : IsPolytope P) {y : E} (hy : y ∈ P) {k : ℕ} (hk : affineDim P = k) :
    [∀ F, IsFace P F → y ∈ F → F = P,
      ∀ (a : StrongDual ℝ E) (a₀ : ℝ), (∀ x ∈ P, a x ≤ a₀) → a y = a₀ → ∀ x ∈ P, a x = a₀,
      ∃ (x : Fin (k + 1) → E) (w : Fin (k + 1) → ℝ), AffineIndependent ℝ x ∧ (∀ i, x i ∈ P) ∧
        (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ y = ∑ i, w i • x i,
      ∃ x : Fin (k + 1) → E, AffineIndependent ℝ x ∧ (∀ i, x i ∈ P) ∧
        y = (1 / (k + 1) : ℝ) • ∑ i, x i,
      y ∈ intrinsicInterior ℝ P].TFAE := by
  have h := tfae_mem_intrinsicInterior hP hy hk
  tfae_have 5 ↔ 1 := h.out 1 2
  tfae_have 5 ↔ 2 := h.out 1 3
  tfae_have 5 ↔ 3 := h.out 1 4
  tfae_have 5 ↔ 4 := h.out 1 5
  tfae_finish

/-- **The barycenter of the vertices** (p. 60) of a nonempty polytope is a relative interior point.
-/
theorem page_60_barycenter (hP : IsPolytope P) (hne : P.Nonempty) [Fintype (P.extremePoints ℝ)] :
    (1 / Fintype.card (P.extremePoints ℝ) : ℝ) • ∑ v : P.extremePoints ℝ, (v : E) ∈
      intrinsicInterior ℝ P :=
  barycenter_vertices_mem_intrinsicInterior hP hne

end LecturesOnPolytopes
