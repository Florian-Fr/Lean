module

public import TopComb.Polytopes.ShellableSubdivisions

/-!
# Lecture 8: Schlegel diagrams and regular subdivisions are shellable

G. M. Ziegler, *Lectures on Polytopes*, Section 8.2, Corollary 8.14, p. 243.

A finite complex is shellable if its face poset, with the empty set as an element, is shellable in
the sense of Definition 8.1.
-/

public section

open Set Convex TopComb TopComb.Polytopes TopComb.CellShelling GeometricPolyhedralComplex
  DiagramLattice

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Every Schlegel diagram is shellable** (Corollary 8.14, p. 243). -/
theorem corollary_8_14 {P F : Set E} {y : E} (hP : IsPolytope P) (hF : IsFacet P F)
    (hy : IsBeyond P F y) : IsShellable (univ : Set (schlegelDiagram hP hF hy).FacePoset) :=
  (isSchlegel_schlegelDiagram hP hF hy).isShellable

/-- **Every regular subdivision of a polytope is shellable** (Corollary 8.14, p. 243). -/
theorem corollary_8_14_regular {Γ : GeometricPolyhedralComplex E} (h : Γ.IsRegular) :
    IsShellable (univ : Set Γ.FacePoset) := h.isShellable

/-- **The shelling of a Schlegel diagram** (Corollary 8.14, p. 243, proof). The boundary of `P` has
a shelling with the last facet `F`, and for every such shelling the images of the other facets, in
the same order, are a shelling of the Schlegel diagram based at `F`. -/
theorem corollary_8_14_order {P F : Set E} {y : E} (hP : IsPolytope P) (hF : IsFacet P F)
    (hy : IsBeyond P F y) :
    (∃ l : List (FaceLattice P), IsShelling (Iio ⊤) (l ++ [⟨F, hF.1⟩])) ∧
      ∀ l : List (FaceLattice P), IsShelling (Iio ⊤) (l ++ [⟨F, hF.1⟩]) →
        ∃ l' : List (schlegelDiagram hP hF hy).FacePoset, IsShelling univ l' ∧
          l'.map (fun G => schlegelLatticeIso hP hF hy (ofFace G)) = l :=
  ⟨exists_isShelling_facet_last hP hF, fun _ hl => exists_isShelling_schlegelDiagram hP hF hy hl⟩

end LecturesOnPolytopes
