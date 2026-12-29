# Topological persistence and simplification

Herbert Edelsbrunner, David Letscher, Afra Zomorodian, *Topological persistence and simplification*,
Discrete Comput. Geom. 28 (2002), no. 4, 511–533 (conference version: FOCS 2000, 454–463).

Source: doi:10.1007/s00454-002-2885-2 — https://doi.org/10.1007/s00454-002-2885-2

Formalized in this collection; the authors of the paper were not involved.

In a filtration of a finite simplicial complex simplices are paired such that the persistent Betti
numbers count pairs, the pairs are computed by an algorithm, and they are used to simplify the
filtration. The k-Triangle Lemma, the pairing and the correctness of its computation by the
reduction of columns. The simplification of filtrations in Section 5 is not formalized.

Formalization: Library modules TopComb.Persistence.LeadingIndices,
TopComb.Persistence.SimplexPairing and TopComb.PersistenceModules.SimplexBars.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| k-Triangle Lemma | `TopComb.finrank_range_homologyMap_eq` | proved | For subcomplexes L ≤ M that are initial in the order of the simplices, the rank of the homology of L modulo two in the homology of M is the number of the positive k-simplices of L without a partner in M. For the complexes with the indices ℓ and ℓ + p these are the k-triangles that contain (ℓ, p), and the rank is the persistent Betti number. |
| k-Triangle Lemma for a filtration by weights | `TopComb.finrank_range_persistentHomologyDiagram_map` | proved | The formula for the sublevel complexes of a weight on the simplices, as in the time-based persistence of Section 3. |
| Section 3, positive and negative simplices | `TopComb.exists_isPersistencePair_iff` | proved | A simplex is the later simplex of a pair if and only if it is not positive. |
| Section 3, the later simplex determines the pair | `TopComb.IsPersistencePair.unique_left` | proved | Every simplex is in at most one pair as the later simplex. |
| Section 3, the earlier simplex determines the pair | `TopComb.IsPersistencePair.unique_right` | proved | Every simplex is in at most one pair as the earlier simplex. |
| Section 4, correctness of the computation | `TopComb.isPersistencePair_iff_of_reduced` | proved | If the columns of the boundary matrix are changed by adding earlier columns until the last simplices of the nonzero columns are distinct, then these last simplices are the partners. The algorithm of the paper keeps only the positive simplices of a column. |
| Section 4, existence of a reduced matrix | `TopComb.exists_reduced` | proved | The columns of a linear map can be changed by combinations of earlier columns such that the last indices of the nonzero columns are distinct. |
| Section 3, the youngest simplex | `TopComb.IsPaired.le_of_isTop` | proved | The partner comes first among the last simplices of the cycles that are homologous to the boundary in the complex before. |
| Section 3, the intervals of the pairs | `TopComb.PersistenceModules.nonempty_simplexDecomposition` | proved | The persistent homology modulo two of a filtration by weights is the direct sum of interval modules: a pair gives the interval between the two weights, a positive simplex without a partner an infinite one. The paper uses the intervals to count. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.finrank_range_homologyMap_eq` | [Lean file](../../lib/TopComb/Persistence/SimplexPairing.lean) | [Audit](../../lib/Audit/SimplexPairing.lean) |
| `TopComb.finrank_range_persistentHomologyDiagram_map` | [Lean file](../../lib/TopComb/Persistence/SimplexPairing.lean) | [Audit](../../lib/Audit/SimplexPairing.lean) |
| `TopComb.exists_isPersistencePair_iff` | [Lean file](../../lib/TopComb/Persistence/SimplexPairing.lean) | [Audit](../../lib/Audit/SimplexPairing.lean) |
| `TopComb.IsPersistencePair.unique_left` | [Lean file](../../lib/TopComb/Persistence/SimplexPairing.lean) | [Audit](../../lib/Audit/SimplexPairing.lean) |
| `TopComb.IsPersistencePair.unique_right` | [Lean file](../../lib/TopComb/Persistence/SimplexPairing.lean) | [Audit](../../lib/Audit/SimplexPairing.lean) |
| `TopComb.isPersistencePair_iff_of_reduced` | [Lean file](../../lib/TopComb/Persistence/SimplexPairing.lean) | [Audit](../../lib/Audit/SimplexPairing.lean) |
| `TopComb.exists_reduced` | [Lean file](../../lib/TopComb/Persistence/LeadingIndices.lean) | [Audit](../../lib/Audit/SimplexPairing.lean) |
| `TopComb.IsPaired.le_of_isTop` | [Lean file](../../lib/TopComb/Persistence/LeadingIndices.lean) | [Audit](../../lib/Audit/SimplexPairing.lean) |
| `TopComb.PersistenceModules.nonempty_simplexDecomposition` | [Lean file](../../lib/TopComb/PersistenceModules/SimplexBars.lean) | [Audit](../../lib/Audit/PersistenceModules.lean) |

## Differences from the paper

The complex is finite and of arbitrary dimension. In the paper it is a finite simplicial complex in
ℝ³, mainly a subcomplex of a Delaunay triangulation. Only the Conflict Lemma uses this.

The filtration is given by an injective position function on the simplices, and faces come first.
The persistent homology group is the image of the homology of one complex in that of a later one,
which the paper gives as an equivalent description.

The formula is proved by counting last simplices of cycles and boundaries, not by induction on the
persistence.

The computation is stated for a reduced boundary matrix and not for a program.


## Not formalized

- The simplification of Section 5: when the negative simplices are moved to the positions max{i, j −
  p} and the result is again a filtration, its Betti numbers are the p-persistent Betti numbers of
  the original one.
- The Conflict Lemma: for complexes in ℝ³ all conflicts are between an edge and a triangle; and the
  resolution of conflicts by subdivision.
- The Monotonicity Lemma and the Collision Lemma as separate statements.
- The running time of the algorithm and the experiments.

## Sources consulted

- https://doi.org/10.1007/s00454-002-2885-2 (the published paper, all pages)
