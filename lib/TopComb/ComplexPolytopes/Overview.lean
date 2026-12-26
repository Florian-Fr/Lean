module

public import TopComb.ComplexPolytopes.GeneralizedCubes
public import TopComb.ComplexPolytopes.GreatDodecahedron
public import TopComb.ComplexPolytopes.RealPolytopes

/-!
# Regular complex polytopes: overview

A complex polytope is a finite family of affine subspaces of a complex inner product space, with
conditions on the intervals of the poset of its faces, and it is regular if the unitary affine maps
that permute the faces are transitive on the flags (`TopComb.ComplexPolytopes.Basic`). The flag
complex is the order complex of the poset of the proper faces.

* The flag complex is homotopy Cohen–Macaulay
  - for all complex polytopes of dimension at most two:
    `IsComplexPolytope.isHomotopyCohenMacaulay_of_finrank_le_two`;
  - for the generalized cubes and the generalized cross polytopes of all dimensions, the two
    infinite families of regular complex polytopes:
    `isHomotopyCohenMacaulay_generalizedCube`, `isHomotopyCohenMacaulay_generalizedCrossPolytope`;
  - for the complexifications of the real convex polytopes, in particular of the regular ones:
    `isHomotopyCohenMacaulay_complexification`.
* The definition includes star polytopes, and the statement does not extend to these. The great
  dodecahedron is a regular complex polytope of dimension three, and its flag complex is not
  Cohen–Macaulay over any nontrivial commutative ring: `not_isCohenMacaulay_greatDodecahedron`.
* `GradedFamily`: complex polytopes from order embeddings of graded posets into the affine
  subspaces, with criteria for regularity.

For the regular complex polytopes that are not star polytopes the Cohen–Macaulay property was
proved by P. Orlik. In dimension at least three the polytopes that are not covered by the cases
above are the Hessian polyhedron, the two polyhedra related to it, and the Witting polytope.

## References

* A. R. Miller, *Reflection arrangements and ribbon representations*, arXiv:1108.1429.
* P. Orlik, *Milnor fiber complexes for Shephard groups*, 1990.
* P. Orlik, V. Reiner, A. V. Shepler, *The sign representation for Shephard groups*,
  arXiv:math/0011105.
-/

@[expose] public section

open Module PreAbstractSimplicialComplex

namespace TopComb.ComplexPolytopes

/-- In every dimension there is a regular complex polytope with a homotopy Cohen–Macaulay flag
complex, for instance a generalized cube. -/
theorem exists_isRegularComplexPolytope_isHomotopyCohenMacaulay (n : ℕ) :
    ∃ P : Set (AffineSubspace ℂ (EuclideanSpace ℂ (Fin n))), IsRegularComplexPolytope P ∧
      ∀ _ : DecidableEq (ProperFace P), IsHomotopyCohenMacaulay (flagComplex P) :=
  ⟨generalizedCube n 2, isRegularComplexPolytope_generalizedCube n 2,
    fun _ => isHomotopyCohenMacaulay_generalizedCube n 2⟩

/-- There is a regular complex polytope of dimension three whose flag complex is not Cohen–Macaulay
over any field. -/
theorem exists_isRegularComplexPolytope_not_isCohenMacaulay :
    ∃ P : Set (AffineSubspace ℂ (EuclideanSpace ℂ (Fin 3))), IsRegularComplexPolytope P ∧
      ∀ (_ : DecidableEq (ProperFace P)) (k : Type) [Field k],
        ¬ IsCohenMacaulay k (flagComplex P) :=
  ⟨greatDodecahedron, isRegularComplexPolytope_greatDodecahedron,
    fun _ k _ => not_isCohenMacaulay_greatDodecahedron k⟩

end TopComb.ComplexPolytopes
