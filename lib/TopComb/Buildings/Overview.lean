module

public import TopComb.Buildings.Apartments
public import TopComb.Buildings.GeneralLinear
public import TopComb.CoxeterComplex.SymmetricGroup

/-!
# Coxeter complexes and buildings

This module collects the results on Coxeter complexes and buildings.

**Coxeter groups.** Let `(W, S)` be a Coxeter system. `TopComb.CoxeterComplex.Parabolic` treats the
standard parabolic subgroups `W_J`: `W_I ∩ W_J = W_{I ∩ J}` (`TopComb.Coxeter.parabolic_inf`), the
Coxeter system of `W_J` with the restricted length function
(`TopComb.Coxeter.length_parabolicSystem`), descent sets, and the longest element
(`TopComb.Coxeter.descentSet_eq_univ_iff`, `TopComb.Coxeter.exists_isLongest`).

**The Coxeter complex** `TopComb.Coxeter.coxeterComplex` has the cosets of the proper standard
parabolic subgroups as faces, with the reverse inclusion.

* Every linear extension of the weak order of a finite Coxeter group is a shelling:
  `TopComb.Coxeter.isShellingOrder_coxeterComplex`.
* For finite `W` the complex is a sphere of dimension `|S| - 1`:
  `TopComb.Coxeter.nonempty_homeomorph_sphere_coxeterComplex`.
* For infinite `W` with finitely many simple reflections it is contractible:
  `TopComb.Coxeter.contractibleSpace_coxeterComplex`.
* For the symmetric group it is the barycentric subdivision of the boundary of a simplex:
  `TopComb.Coxeter.map_coxeterComplex_perm`, `TopComb.Coxeter.nonempty_homeomorph_simplexBoundary`.

**Buildings.** `TopComb.Building` is the definition of buildings with a Weyl distance. The set of
the chambers may be infinite.

* Every linear extension of the weak order with respect to a chamber is a shelling, if there are
  finitely many chambers: `TopComb.Building.isShellingOrder_of_linearExtension`.
* The Solomon–Tits theorem: a building with finite Coxeter group is homotopy equivalent to a wedge
  of spheres, one for every chamber opposite to a fixed chamber:
  `TopComb.Building.nonempty_homotopyEquiv_sphereWedge_of_isLongest`.
* A nonempty building with infinite Coxeter group and finitely many simple reflections is
  contractible: `TopComb.Building.contractibleSpace_realization`.
* Apartments and retractions: isometries of subsets of `W` into the building extend to apartments
  (`TopComb.Building.exists_isApartment_of_isometry`), every two chambers are contained in a common
  apartment (`TopComb.Building.exists_isApartment`), and the Coxeter complex is a retract of the
  building (`TopComb.Building.exists_retract`).

**Groups.** A group with a Bruhat decomposition, for instance a group with a Tits system, has a
building: `TopComb.BruhatDecomposition.building`, `TopComb.bruhatDecompositionOfTitsSystem`. The
structure `TopComb.BruhatDecomposition` has the properties that this construction needs; different
double cosets can have the same value, unless the condition
`TopComb.BruhatDecomposition.SeparatesDoubleCosets` holds, as it does for Tits systems and for the
general linear group. For the general linear group over a field `k` the complex of the building is
the order complex of the poset of the proper nonzero subspaces, and the Solomon–Tits theorem holds
for all fields: `TopComb.nonempty_homeomorph_glBuilding`,
`TopComb.nonempty_homotopyEquiv_sphereWedge_submodule_of_field`.

## Examples

* `TopComb.Buildings.nonempty_homeomorph_sphere_perm`, `TopComb.Buildings.ncard_facets_perm`: the
  Coxeter complex of the symmetric group on `n + 2` letters is an `n`-sphere with `(n + 2)!` facets.
  For four letters it is a 2-sphere with 24 triangles.
* `TopComb.Buildings.nonempty_homotopyEquiv_projectivePlane`: the incidence graph of the points and
  the lines of a projective plane over a field.
* `TopComb.Buildings.nonempty_homotopyEquiv_projectiveLine`: the points of a projective line.
-/

@[expose] public section

open TauCeti TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

universe u

namespace TopComb.Buildings

/-- The Coxeter complex of the symmetric group on `n + 2` letters is an `n`-dimensional sphere. -/
theorem nonempty_homeomorph_sphere_perm (n : ℕ) :
    Nonempty ((Coxeter.coxeterComplex (permCoxeterSystem (n + 2))).Realization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  Coxeter.nonempty_homeomorph_sphere_coxeterComplex _ (by simp)

/-- The Coxeter complex of the symmetric group on `n + 2` letters has `(n + 2)!` facets. -/
theorem ncard_facets_perm (n : ℕ) :
    {σ | σ ∈ Coxeter.coxeterComplex (permCoxeterSystem (n + 2)) ∧ σ.card = n + 1}.ncard =
      (n + 2).factorial := by
  have h : {σ | σ ∈ Coxeter.coxeterComplex (permCoxeterSystem (n + 2)) ∧ σ.card = n + 1} =
      Set.range fun w => Coxeter.coxeterFace (permCoxeterSystem (n + 2)) w Finset.univ := by
    ext σ
    exact (Coxeter.mem_and_card_iff _ (n := n) (by simp)).trans
      (exists_congr fun _ => eq_comm)
  rw [h, ← Set.image_univ, Set.ncard_image_of_injective _
    (Coxeter.coxeterFace_univ_injective _), Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-- **Projective planes**: the graph with the points and the lines of the projective plane over a
field `k` as vertices, and the incident pairs as edges, is homotopy equivalent to a wedge of
circles, one for every strictly upper triangular matrix of size three. -/
theorem nonempty_homotopyEquiv_projectivePlane (k : Type u) [Field k] :
    Nonempty ((orderComplex {U : Submodule k (Fin 3 → k) // U ≠ ⊥ ∧ U ≠ ⊤}).Realization ≃ₕ
      TopCat.sphereWedge.{u} fun _ : ({p : Fin 3 × Fin 3 // p.1 < p.2} → k) => 1) :=
  nonempty_homotopyEquiv_sphereWedge_submodule_of_field k (n := 1) (by simp)

/-- **Projective lines**: the poset of the one-dimensional subspaces of `k ^ 2` is homotopy
equivalent to a wedge of 0-dimensional spheres, one for every strictly upper triangular matrix of
size two, that is, for every element of `k`. -/
theorem nonempty_homotopyEquiv_projectiveLine (k : Type u) [Field k] :
    Nonempty ((orderComplex {U : Submodule k (Fin 2 → k) // U ≠ ⊥ ∧ U ≠ ⊤}).Realization ≃ₕ
      TopCat.sphereWedge.{u} fun _ : ({p : Fin 2 × Fin 2 // p.1 < p.2} → k) => 0) :=
  nonempty_homotopyEquiv_sphereWedge_submodule_of_field k (n := 0) (by simp)

end TopComb.Buildings
