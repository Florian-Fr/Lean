# Non-extendably shellable skeleta of simplices

Davide Bolognini, Paolo Sentinelli, *Non-extendably shellable skeleta of simplices* (2026).

Source: arXiv:2605.24732 — https://arxiv.org/abs/2605.24732

Formalized in this collection; the authors of the paper were not involved.

For every d ≥ 3 the d-skeleton of the simplex with d + 13 vertices is not extendably shellable. This
answers a conjecture of Simon from 1994 in the negative. Theorems 3.11, 3.12 and 4.2, Proposition
4.1 and the example of Section 4.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 4.2 | `TopComb.exists_not_isShellingCompletable` | proved | For d ≥ 3 there is a contractible shellable complex of dimension d with d + 13 vertices and 175 facets such that no shelling of it can be completed to a shelling of the d-skeleton. |
| Theorem 4.2, second part | `TopComb.not_isExtendablyShellable_skeleton` | proved | For d ≥ 3 the d-skeleton of the simplex with d + 13 vertices is not extendably shellable. |
| Theorem 3.11 | `TopComb.isAustere_echo` | proved | The echo of a quiet complex is austere. |
| Theorem 3.12 | `TopComb.isShellable_echo` | proved | The echo of a contractible shellable complex of dimension two is shellable. |
| Theorem 3.12, combinatorial form | `TopComb.exists_isShellingOrder_echo` | proved | A shelling order in which no triangle is attached along its whole boundary gives a shelling order of the echo. |
| Section 3 | `TopComb.not_isShellingCompletable_of_isAustere` | proved | An austere shellable complex is not shelling completable. |
| Proposition 4.1 | `TopComb.exists_contractible_not_isShellingCompletable` | proved | An austere shellable complex contains a contractible shellable complex with the same faces of smaller dimension that is not shelling completable. |
| Section 4 | `TopComb.isQuiet_quietTriangles` | proved | The complex with 8 vertices and 21 triangles is quiet. |
| Section 4 | `TopComb.faceCount_echo_quietTriangles` | proved | Its echo has 16 vertices, 120 edges, 280 triangles and 280 facets. |
| Proof of Theorem 4.2 | `TopComb.not_isShellingCompletable_simplexJoin` | proved | If a complex is not shelling completable, then neither is its join with a simplex. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_not_isShellingCompletable` | [Lean file](../../lib/TopComb/Shelling/SkeletaNotExtendablyShellable.lean) | [Audit](../../lib/Audit/SkeletaNotExtendablyShellable.lean) |
| `TopComb.not_isExtendablyShellable_skeleton` | [Lean file](../../lib/TopComb/Shelling/SkeletaNotExtendablyShellable.lean) | [Audit](../../lib/Audit/SkeletaNotExtendablyShellable.lean) |
| `TopComb.isAustere_echo` | [Lean file](../../lib/TopComb/Shelling/EchoComplexes.lean) | [Audit](../../lib/Audit/SkeletaNotExtendablyShellable.lean) |
| `TopComb.isShellable_echo` | [Lean file](../../lib/TopComb/Shelling/SkeletaNotExtendablyShellable.lean) | [Audit](../../lib/Audit/SkeletaNotExtendablyShellable.lean) |
| `TopComb.exists_isShellingOrder_echo` | [Lean file](../../lib/TopComb/Shelling/EchoComplexes.lean) | [Audit](../../lib/Audit/SkeletaNotExtendablyShellable.lean) |
| `TopComb.not_isShellingCompletable_of_isAustere` | [Lean file](../../lib/TopComb/Shelling/ShellingCompletion.lean) | [Audit](../../lib/Audit/SkeletaNotExtendablyShellable.lean) |
| `TopComb.exists_contractible_not_isShellingCompletable` | [Lean file](../../lib/TopComb/Shelling/SkeletaNotExtendablyShellable.lean) | [Audit](../../lib/Audit/SkeletaNotExtendablyShellable.lean) |
| `TopComb.isQuiet_quietTriangles` | [Lean file](../../lib/TopComb/Shelling/SkeletaNotExtendablyShellable.lean) | [Audit](../../lib/Audit/SkeletaNotExtendablyShellable.lean) |
| `TopComb.faceCount_echo_quietTriangles` | [Lean file](../../lib/TopComb/Shelling/SkeletaNotExtendablyShellable.lean) | [Audit](../../lib/Audit/SkeletaNotExtendablyShellable.lean) |
| `TopComb.not_isShellingCompletable_simplexJoin` | [Lean file](../../lib/TopComb/Shelling/ShellingCompletion.lean) | [Audit](../../lib/Audit/SkeletaNotExtendablyShellable.lean) |

## Differences from the paper

The step to higher dimensions uses one join with a simplex in place of repeated cones.

The order of the facets of the echo is given by a function with natural numbers as values. The
position of some facets differs from the order in the paper.

Complexes contain the empty face where shellings are lists of faces.


## Not formalized

- The characterization of quiet complexes by links (Proposition 3.8), the remarks on further
  conjectures, and the explicit list of facets in the last section.

## Sources consulted

- arXiv:2605.24732v2 (full text)
