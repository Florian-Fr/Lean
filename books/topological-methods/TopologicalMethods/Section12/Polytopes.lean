module

public import DifferentialGeometry.Topology.PiecewiseLinear.Derived
public import TopComb.Polytope.BoundarySphere
public import TopComb.Polytope.HalfspaceDescription
public import TopComb.Polytopes.Eulerian
public import TopComb.SimplicialPolytopes.VertexTriangulation

/-!
# Section 12: polytopes and subdivisions

A. Björner, *Topological methods*, items 12.1 and 12.2, pp. 1859–1860.

`Convex.IsPolytope P` says that `P` is the convex hull of a finite set. Polytopes lie in a
finite-dimensional real normed space `E`, for example in `ℝ^d`. The PL spheres of this file are
abstract simplicial complexes: `K.IsCombinatorialSphere n` says that finitely many stellar
subdivisions and their inverses, up to a renaming of the vertices, change `K` to the boundary of the
simplex with `n + 2` vertices.
-/

public section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb
open TauCeti.AbstractSimplicialComplex

namespace TopologicalMethods

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **12.1** (p. 1859): a subset of `ℝ^d` is the convex hull of a finite set of points if and only
if it is bounded and the set of solutions of finitely many linear equations and inequalities. -/
theorem item_12_1 {P : Set E} :
    Convex.IsPolytope P ↔ Bornology.IsBounded P ∧
      ∃ (q r : ℕ) (g : Fin q → StrongDual ℝ E) (b : Fin q → ℝ) (l : Fin r → StrongDual ℝ E)
        (c : Fin r → ℝ), P = {x | (∀ i, g i x = b i) ∧ ∀ i, l i x ≤ c i} :=
  Polytope.isPolytope_iff_isBounded_and_exists_equations

/-- **12.1 with half-spaces** (p. 1859): a subset of `ℝ^d` is the convex hull of a finite set of
points if and only if it is a bounded intersection of finitely many closed half-spaces, that is, the
bounded set of solutions of finitely many linear inequalities. -/
theorem item_12_1_halfspaces {P : Set E} :
    Convex.IsPolytope P ↔ Bornology.IsBounded P ∧
      ∃ (r : ℕ) (l : Fin r → StrongDual ℝ E) (c : Fin r → ℝ), P = {x | ∀ i, l i x ≤ c i} :=
  Polytope.isPolytope_iff_isBounded_and_exists_halfspaces

end

section Subdivision

open DifferentialGeometry.Topology.PiecewiseLinear

/-- **A case of 12.2, subdivisions by order complexes** (p. 1859): let `Γ` be a geometric simplicial
complex, and let `c s` be a point in the relative interior of `s` for every simplex `s` of `Γ`.
There is a subdivision of `Γ` whose simplices are spanned by the points `c s` for the simplices `s`
in a chain of simplices of `Γ`; it is a geometric realization of the order complex of the face poset
of `Γ`. Item 12.2 states this for polyhedral complexes. -/
theorem item_12_2_subdivision_simplicial {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (Γ : Geometry.SimplicialComplex ℝ E) (c : Finset E → E)
    (hc : ∀ s ∈ Γ.faces, c s ∈ DifferentialGeometry.Analysis.Convex.openSimplex s) :
    ∃ Γ' : Geometry.SimplicialComplex ℝ E,
      (Γ'.space = Γ.space ∧ ∀ s ∈ Γ'.faces, ∃ t ∈ Γ.faces,
        convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) ∧
      ∀ s, s ∈ Γ'.faces ↔ ∃ d : Finset (Finset E), IsFlag Γ d ∧ d.Nonempty ∧ s = d.image c :=
  ⟨derived Γ hc, derived_isSubdivision Γ hc, fun _ => mem_derived_faces_iff Γ hc⟩

end Subdivision

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A case of 12.2, triangulations without new vertices** (p. 1859): every polytope has a finite
triangulation whose vertices are vertices of the polytope. Item 12.2 states this for polyhedral
complexes. -/
theorem item_12_2_triangulation_polytope {P : Set E} (hP : Convex.IsPolytope P) :
    ∃ T : Geometry.SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = P ∧
      ∀ σ ∈ T.faces, (σ : Set E) ⊆ P.extremePoints ℝ :=
  SimplicialPolytopes.exists_triangulation_extremePoints hP

/-- **12.2, boundary complexes** (p. 1860): the boundary complex of a polytope of dimension `d + 1`
is a PL `d`-sphere. The PL sphere is the order complex of the poset of the nonempty proper faces,
which is a simplicial subdivision of the boundary complex. -/
theorem item_12_2_boundary {P : Set E} (hP : Convex.IsPolytope P) {d : ℕ}
    (hd : Convex.affineDim P = d + 1) :
    (orderComplex (Polytopes.ProperFace P)).toPreAbstractSimplicialComplex.IsCombinatorialSphere
      d :=
  Polytopes.isCombinatorialSphere_properFace hP hd

/-- **12.2, boundary complexes of simplicial polytopes** (p. 1860): if all proper faces of a
polytope of dimension `d ≥ 1` are simplices, then its boundary complex itself is a simplicial PL
`(d - 1)`-sphere. -/
theorem item_12_2_boundary_simplicial [DecidableEq E] {P : Set E} (hP : Convex.IsPolytope P)
    (hsimp : Polytope.IsSimplicial P) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d) :
    (Polytope.boundaryComplex P).IsCombinatorialSphere (d - 1) :=
  Polytope.isCombinatorialSphere_boundaryComplex hP hsimp hd1 hd

end

end TopologicalMethods
