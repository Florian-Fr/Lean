module

public import TopComb.HigherBasisComplexes.LowDimension

/-!
# Higher basis complexes: overview

Let `F` be a greedoid of rank `r` on a finite set `E`, and let `k ≥ 1`. The *higher basis complex of
order `k`* is the order complex of the poset `basisCells F k` of the following sets `c` of bases,
ordered by inclusion: there are a feasible set `A` with at least `r - (k - 1)` elements and a
matroid on `E` whose bases are the members of `c`, such that `A` lies in all members of `c`, and
all independent sets that contain `A` are feasible.

* `isConnBelow_basisCells`: for a `k`-connected interval greedoid the complex is
  `(k - 2)`-connected. `isConnBelow_basisCells_ofMatroid` is the case of matroids, for all `k`.
* `basisCellIso`: the bases, the edges of the basis graph, and its triangles and squares are the
  cells of order `3` whose base polytope has dimension at most two. So the basis complex of
  `TopComb.Greedoids.BasisComplex` is a part of the higher basis complex of order `3`.
* `isConnBelow_basisSimplices`: the same connectivity for the simplicial complex on the set of the
  bases whose simplices are the sets of bases `B` with free intervals `[A, B]` for a common set `A`
  with at least `r - (k - 1)` elements.
* `isConnBelow_of_isCellFamily`: the general theorem, for all posets of sets of bases that contain
  the full cells.

The application to partitions of graphs is in `TopComb.ConnectedPartitions`.
-/

@[expose] public section

open TauCeti.AbstractSimplicialComplex TopologicalSpace

namespace TopComb.HigherBasisComplexes

open Greedoids

variable {E : Type*} [DecidableEq E] [Finite E]

/-- **The higher basis complexes of matroids**: for a matroid on a finite set the higher basis
complex of order `k` is `(k - 2)`-connected, for every `k ≥ 1`. -/
theorem isConnBelow_basisCells_ofMatroid (M : Matroid E) {k : ℕ} (hk : 1 ≤ k) :
    IsConnBelow (k - 1) (orderComplex (basisCells (ofMatroid M) k)).Realization :=
  isConnBelow_basisCells (isInterval_ofMatroid M) (isKConnected_ofMatroid M) hk

end TopComb.HigherBasisComplexes
