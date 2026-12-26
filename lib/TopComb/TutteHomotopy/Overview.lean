module

public import TopComb.TutteHomotopy.FanoDualExample

/-!
# Tutte's homotopy theorem, overview

Let `a` be a point of a finite geometric lattice `L`. The Tutte graph has the copoints that do not
contain `a` as vertices; two of them are adjacent if they intersect in a coline and do not cover all
points different from `a`. The homotopy theorem says that any two walks with the same ends in this
graph differ by insertions of `X Y X` and of the boundaries of certain triangles and squares.

## Geometric lattices and modular cuts

* `TopComb.TutteHomotopy.Ranks`: ranks in finite geometric lattices as natural numbers (`rk`).
* `TopComb.TutteHomotopy.Indecomposable`: flats `F` such that the contraction of `F` is a connected
  matroid (`Indecomposable`), and chains of such flats.
* `TopComb.TutteHomotopy.TutteGraph`: modular cuts (`IsModularCut`), their Tutte graphs
  (`tutteGraph`), and the path theorem (`exists_walk_on`, `tutteGraph_preconnected`).
* `TopComb.TutteHomotopy.ElementaryCycles`: the elementary cycles of the four kinds
  (`ContainsElementaryCycles`), and the homotopy classes of walks (`WalkClass`).
* `TopComb.TutteHomotopy.Reduction`: a path above a flat `F` is pushed to a flat that covers `F`
  (`homotopyOn_of_covBy`).
* `TopComb.TutteHomotopy.SpecialPaths`, `TopComb.TutteHomotopy.FourthKind`: the lemma on special
  paths between two coatoms with a decomposable intersection; here the squares of the fourth kind
  occur.
* `TopComb.TutteHomotopy.HomotopyTheorem`: the homotopy theorem for modular cuts
  (`homotopic_of_elementary`, `homotopic_of_planar`).

## Geometric lattices with a point

* `TopComb.TutteHomotopy.Deletion`: the lattice of the joins of points different from `a`
  (`PointDeletion a`), and the modular cut of the flats above `a` (`pointCut a`).
* `TopComb.TutteHomotopy.FanoPlane`: the Fano matroid (`fano`), its rank function and that of its
  dual, and a criterion for an interval to be a Fano plane without one point.
* `TopComb.TutteHomotopy.TutteComplex`: the graph (`pointGraph a`) and its cells of corank at most
  three (`planarCycles a`).
* `TopComb.TutteHomotopy.FanoMinors`: the squares of corank four (`IsCorankFourSquare`) and minors
  isomorphic to the dual of the Fano matroid (`HasFanoDualMinor`).
* `TopComb.TutteHomotopy.PointTheorem`: the path theorem and the homotopy theorem for `L` and `a`
  (`connected_pointGraph`, `homotopic_pointGraph`, `isConnBelow_iff`).
* `TopComb.TutteHomotopy.FanoDualExample`: for the dual of the Fano matroid the squares of corank
  four are needed (`exists_not_homotopic_fano_dual`).

The example is the homotopy theorem for a finite matroid without a minor isomorphic to the dual of
the Fano matroid.
-/

public section

open TauCeti.AbstractSimplicialComplex Matroid TopologicalSpace TopComb.PolygonComplexes
  TopComb.MatroidGeometry

namespace TopComb.TutteHomotopy

example {α : Type*} {M : Matroid α} [M.Finite] {a : Flats M} (ha : IsAtom a)
    (hM : ¬ ∃ x : Fin 7 ↪ α, (fano✶).mapEmbedding x ≤m M) (h : ¬ IsSeparableOff a) :
    IsConnBelow 2 (orderComplex (Cell (planarCycles a))).Realization := by
  rw [← tutteCycles_eq_planarCycles ha fun h' => hM (exists_isMinor_of_hasFanoDualMinor h')]
  exact isConnBelow_iff.2 (connected_pointGraph ha h)

end TopComb.TutteHomotopy
