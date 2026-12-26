module

public import TopComb.ClosedCovers.CircleExample
public import TopComb.ClosedCovers.NerveTheorem

/-!
# The nerve theorem for finite closed covers

* `TopComb.ClosedCovers.nonempty_homotopyEquiv_nerve_of_triangulable` (`NerveTheorem.lean`): let `X`
  be a triangulable space, not necessarily compact, that is the union of finitely many nonempty
  closed sets such that every nonempty intersection of them is contractible. Then `X` is homotopy
  equivalent to the nerve. The closed sets are arbitrary; they need not be neighborhood retracts.
* `TopComb.ClosedCovers.exists_homotopyEquiv_nerve_of_isEuclideanNeighborhoodRetract`: the same for
  Euclidean neighborhood retracts, with a homotopy inverse that maps every point of the nerve with
  largest `i`-th coordinate into the `i`-th set.
* `TopComb.ClosedCovers.exists_isWeakHomotopyEquivalence_nerve`: the weak form for normal spaces
  with an extension property for maps from closed subsets of a compact space.
* `TopComb.ClosedCovers.not_nonempty_homotopyEquiv_nerve_arcs` (`CircleExample.lean`): a cover of
  the circle by infinitely many closed arcs, at most two through every point, whose nerve is
  contractible.
* `TopComb.ClosedCovers.not_nonempty_homotopyEquiv_nerve_halves` (`CombExample.lean`): a compact
  subset of the plane that is the union of two contractible closed sets with one common point and is
  not contractible.

The proof uses maps from the nerve to `X` that are given by chains of contractions
(`ChainContraction.lean`, `LevelSets.lean`, `NerveSection.lean`), and open neighborhoods of the
closed sets with the same nerve (`Thickening.lean`).
-/
