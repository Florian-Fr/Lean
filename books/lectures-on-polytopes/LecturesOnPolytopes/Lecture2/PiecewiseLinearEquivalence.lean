module

public import TopComb.Polytopes.PiecewiseLinearEquivalence

/-!
# Lecture 2: combinatorial equivalence and piecewise linear homeomorphisms

G. M. Ziegler, *Lectures on Polytopes*, Section 2.2, p. 58.

Two polytopes are combinatorially equivalent if their face lattices are isomorphic. The statements
below express this by homeomorphisms of the polytopes. A piecewise linear homeomorphism is a
`TopComb.PLEquiv`: a homeomorphism `h` such that `h` and its inverse are piecewise linear in the
sense of `TauCeti.IsPLOn`. For a map on a polytope this means that the polytope is a union of
finitely many closed convex polyhedra on each of which the map is affine.
-/

public section

open Set Convex TopComb TopComb.Polytopes

namespace LecturesOnPolytopes

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Set E} {Q : Set F}

/-- **Section 2.2, p. 58.** Two polytopes `P` and `Q` are combinatorially equivalent if and only if
there is a piecewise linear homeomorphism `P ≅ Q` that restricts to homeomorphisms between the
facets of `P` and the facets of `Q`: a subset of `P` is a facet of `P` if and only if its image is a
facet of `Q`. -/
theorem page_58_piecewise_linear_facets (hP : IsPolytope P) (hQ : IsPolytope Q) :
    Nonempty (FaceLattice P ≃o FaceLattice Q) ↔
      ∃ h : PLEquiv P Q, ∀ H ⊆ P,
        IsFacet P H ↔ IsFacet Q ((fun x => (h.toHomeomorph x : F)) '' {x | x.1 ∈ H}) :=
  (nonempty_orderIso_tfae hP hQ).out 1 3

/-- **Section 2.2, p. 58.** Two polytopes `P` and `Q` are combinatorially equivalent if and only if
there is a piecewise linear homeomorphism `P ≅ Q` that restricts to homeomorphisms between all faces
of `P` and all faces of `Q`. -/
theorem page_58_piecewise_linear_faces (hP : IsPolytope P) (hQ : IsPolytope Q) :
    Nonempty (FaceLattice P ≃o FaceLattice Q) ↔
      ∃ h : PLEquiv P Q, ∀ G ⊆ P,
        IsFace P G ↔ IsFace Q ((fun x => (h.toHomeomorph x : F)) '' {x | x.1 ∈ G}) :=
  (nonempty_orderIso_tfae hP hQ).out 1 2

/-- **Section 2.2, p. 58**, without piecewise linearity. Two polytopes `P` and `Q` are
combinatorially equivalent if and only if there is a homeomorphism `P ≅ Q` that maps every facet of
`P` onto a face of `Q`. -/
theorem page_58_homeomorphism (hP : IsPolytope P) (hQ : IsPolytope Q) :
    Nonempty (FaceLattice P ≃o FaceLattice Q) ↔
      ∃ h : P ≃ₜ Q, ∀ H, IsFacet P H → IsFace Q ((fun x => (h x : F)) '' {x | x.1 ∈ H}) :=
  (nonempty_orderIso_tfae hP hQ).out 1 5

/-- **Section 2.2, p. 58**, a given isomorphism of the face lattices. Every isomorphism `e` of the
face lattices of two polytopes is induced by a piecewise linear homeomorphism `h`: the image of
every face `G` under `h` is the face `e G`. -/
theorem page_58_realization (hP : IsPolytope P) (hQ : IsPolytope Q)
    (e : FaceLattice P ≃o FaceLattice Q) :
    ∃ h : PLEquiv P Q, ∀ G : FaceLattice P,
      (fun x => (h.toHomeomorph x : F)) '' {x | x.1 ∈ G.1} = (e G).1 :=
  exists_plEquiv_of_orderIso hP hQ e

/-- **Section 2.2, p. 58**, cell complexes. The nonempty faces of a polytope form a complex of
cells, `TopComb.Polytopes.faceComplex`. Two polytopes are combinatorially equivalent if and only if
these complexes are isomorphic, that is, if there is a bijection of the cells that preserves
inclusion in both directions. -/
theorem page_58_cell_complexes (hP : IsPolytope P) (hQ : IsPolytope Q) :
    Nonempty (FaceLattice P ≃o FaceLattice Q) ↔
      Nonempty ((faceComplex hP).cells ≃o (faceComplex hQ).cells) :=
  nonempty_orderIso_iff_cells hP hQ

end LecturesOnPolytopes
