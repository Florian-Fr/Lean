module

public import TopComb.CohenMacaulay.GeometricLatticeProperPart
public import TopComb.CohenMacaulay.Join
public import TopComb.CohenMacaulay.Matroid
public import TopComb.CohenMacaulay.Poset
public import TopComb.CohenMacaulay.ProductLabeling
public import TopComb.CohenMacaulay.Purity
public import TopComb.CohenMacaulay.RankSelection
public import TopComb.CohenMacaulay.Shellable
public import TopComb.CohenMacaulay.Sphere
public import TopComb.CohenMacaulay.SubspaceLattice
public import TopComb.CohenMacaulay.TopHomology

/-!
# Cohen–Macaulay complexes and posets

This module imports the main results on Cohen–Macaulay complexes and posets.

**Definitions** (`TopComb.CohenMacaulay.Basic`). A simplicial complex `K` is Cohen–Macaulay over a
commutative ring `R` (`TopComb.IsCohenMacaulay R K`) if for all faces `σ` of `K` and for `σ = ∅` the
reduced homology of the link of `σ` vanishes below the dimension of the link. It is homotopy
Cohen–Macaulay (`TopComb.IsHomotopyCohenMacaulay K`) if the links are `(d - 1)`-connected, where `d`
is the dimension of the link. A poset is Cohen–Macaulay if its order complex is.

**Complexes.**

* `TopComb.IsHomotopyCohenMacaulay.isCohenMacaulay`: homotopy Cohen–Macaulay complexes are
  Cohen–Macaulay over every ring.
* `TopComb.IsCohenMacaulay.isPure`, `TopComb.IsCohenMacaulay.facet_reachable`: Cohen–Macaulay
  complexes are pure and connected in codimension one.
* `TopComb.IsCohenMacaulay.link`, `TopComb.IsCohenMacaulay.skeleton`,
  `TopComb.IsCohenMacaulay.join`: links, skeleta and joins.
* `TopComb.isHomotopyCohenMacaulay_of_isShellable`: pure shellable complexes.
* `TopComb.isHomotopyCohenMacaulay_of_isCombinatorialSphere`,
  `TopComb.isHomotopyCohenMacaulay_of_isCombinatorialBall`: combinatorial spheres and balls.
* `TopComb.IsCohenMacaulay.finrank_redHom`: the dimension of the homology in the top degree.

**Posets.**

* `TopComb.isCohenMacaulay_orderComplex_iff`: the description by open intervals.
* `TopComb.isCohenMacaulay_orderComplex_rankSelection`: rank selection.
* `TopComb.isCohenMacaulay_orderComplex_sumLex`: ordinal sums.
* `TopComb.isELLabeling_prodLabel`, `TopComb.isHomotopyCohenMacaulay_orderComplex_prod`: products of
  finite bounded posets with EL-labelings. The proper part of the product is homotopy
  Cohen–Macaulay if its order complex is pure.

**Lattices and matroids.**

* `TopComb.isHomotopyCohenMacaulay_orderComplex_geometricLattice`,
  `TopComb.nonempty_homotopyEquiv_sphereWedge_geometricLattice`: the proper part of a finite
  geometric lattice is homotopy Cohen–Macaulay, and it is homotopy equivalent to a wedge of
  `|μ ⊥ ⊤|` spheres.
* `TopComb.nonempty_homotopyEquiv_sphereBouquet_submodule`: for the lattice of the subspaces of a
  space of dimension `n` over a field with `q` elements there are `q ^ (n choose 2)` spheres of
  dimension `n - 2`.
* `TopComb.isHomotopyCohenMacaulay_orderComplex_properPartition`: the partition lattice.
* `TopComb.isHomotopyCohenMacaulay_matroidComplex`,
  `TopComb.finrank_reducedSingularHomology_matroidComplex`: the complex of the independent sets of a
  matroid.

The module ends with two examples: the points and lines of the Fano plane, and rank selection in
geometric lattices.
-/

@[expose] public section

open TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb

/-- **The Fano plane.** The order complex of the poset of the seven points and seven lines of the
projective plane over the field with two elements is the incidence graph of points and lines. It is
homotopy equivalent to a wedge of `8` circles. -/
theorem nonempty_homotopyEquiv_sphereBouquet_fano :
    Nonempty ((orderComplex {W : Submodule (ZMod 2) (Fin 3 → ZMod 2) // W ≠ ⊥ ∧ W ≠ ⊤}).Realization
      ≃ₕ TopCat.sphereBouquet 8 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun _
  have h := nonempty_homotopyEquiv_sphereBouquet_submodule (K := ZMod 2) (Fin 3 → ZMod 2)
    (by rw [hn]; norm_num)
  rwa [hn, Nat.card_zmod] at h

/-- **Rank selection in geometric lattices.** In the proper part of a finite geometric lattice, the
elements whose height is in a set `S` form a homotopy Cohen–Macaulay poset. -/
theorem isHomotopyCohenMacaulay_rankSelection_geometricLattice {L : Type} [Lattice L]
    [BoundedOrder L] [Finite L] [IsUpperModularLattice L] [IsAtomistic L] [DecidableEq L]
    (S : Set ℕ∞) : IsHomotopyCohenMacaulay (orderComplex
      {x : {x : L // x ≠ ⊥ ∧ x ≠ ⊤} | Order.height x ∈ S}).toPreAbstractSimplicialComplex :=
  isHomotopyCohenMacaulay_orderComplex_rankSelection
    (isHomotopyCohenMacaulay_orderComplex_geometricLattice L) S

end TopComb
