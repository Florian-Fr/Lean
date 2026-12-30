# Computing Generalized Rank Invariant for 2-Parameter Persistence Modules via Zigzag Persistence and its Applications

Tamal K. Dey, Woojin Kim, Facundo Mémoli, *Computing Generalized Rank Invariant for 2-Parameter
Persistence Modules via Zigzag Persistence and its Applications*, arXiv (2021).

Source: arXiv:2111.15058 — https://arxiv.org/abs/2111.15058

Formalized in this collection; the authors of the paper were not involved.

A persistence module on a finite interval in the integer grid has a generalized rank, the rank of
the canonical map from its limit to its colimit. This rank depends only on the restriction of the
module to a zigzag along the boundary of the interval. There it is the number of bars that cover the
whole zigzag, so that it can be computed with one-parameter methods. Theorem 3.12 with the
constructions of Section 3 that it needs.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.12 | `TopComb.BoundaryZigzag.exists_boundary_barcode` | proved | For every pointwise finite-dimensional module on a finite interval of ℤ × ℤ the boundary zigzag has a finite barcode, and the generalized rank is the number of bars that contain every point of the zigzag. |
| Theorem 3.12, every decomposition | `TopComb.BoundaryZigzag.generalizedRank_eq_boundary_fullMultiplicity` | proved | The count holds for every interval decomposition of the boundary zigzag. |
| Theorem 3.12, comparison of ranks | `TopComb.BoundaryZigzag.generalizedRank_eq_boundary` | proved | A module on the interval and its boundary zigzag have the same generalized rank. |
| Proof of Theorem 3.12, restriction | `TopComb.BoundaryZigzag.canonical_via_boundary` | proved | The limit-to-colimit map of the module factors through the one of the boundary zigzag. |
| Proof of Theorem 3.12, extension | `TopComb.BoundaryZigzag.canonical_boundary_via_interval` | proved | The limit-to-colimit map of the boundary zigzag factors through the one of the module. |
| Definition 2.5 | `TopComb.BoundaryZigzag.canonical_eq` | proved | The limit-to-colimit map is the composition through the vector space at an arbitrary point. |
| Theorem 2.6, interval decomposable modules | `TopComb.BoundaryZigzag.generalizedRank_eq_fullMultiplicity` | proved | The generalized rank of a module with an interval decomposition is the number of bars that contain every point. |
| Section 2, barcodes of zigzag modules | `TopComb.BoundaryZigzag.Path.exists_decomposition` | proved | Every pointwise finite-dimensional module on a finite zigzag is a direct sum of finitely many interval modules. |
| Section 3, boundary cap | `TopComb.BoundaryZigzag.Vertex.exists_path` | proved | The boundary cap is a zigzag path through all its vertices. |
| Section 3, joins | `TopComb.BoundaryZigzag.Interval.peak_sup` | proved | The point between two consecutive minimal points is their join in the grid. |
| Section 3, meets | `TopComb.BoundaryZigzag.Interval.peak_inf` | proved | The point between two consecutive maximal points is their meet in the grid. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.BoundaryZigzag.exists_boundary_barcode` | [Lean file](../../lib/TopComb/BoundaryZigzag/Main.lean) | [Audit](../../lib/Audit/BoundaryZigzag.lean) |
| `TopComb.BoundaryZigzag.generalizedRank_eq_boundary_fullMultiplicity` | [Lean file](../../lib/TopComb/BoundaryZigzag/Main.lean) | [Audit](../../lib/Audit/BoundaryZigzag.lean) |
| `TopComb.BoundaryZigzag.generalizedRank_eq_boundary` | [Lean file](../../lib/TopComb/BoundaryZigzag/Main.lean) | [Audit](../../lib/Audit/BoundaryZigzag.lean) |
| `TopComb.BoundaryZigzag.canonical_via_boundary` | [Lean file](../../lib/TopComb/BoundaryZigzag/Main.lean) | [Audit](../../lib/Audit/BoundaryZigzag.lean) |
| `TopComb.BoundaryZigzag.canonical_boundary_via_interval` | [Lean file](../../lib/TopComb/BoundaryZigzag/Main.lean) | [Audit](../../lib/Audit/BoundaryZigzag.lean) |
| `TopComb.BoundaryZigzag.canonical_eq` | [Lean file](../../lib/TopComb/BoundaryZigzag/Rank.lean) | [Audit](../../lib/Audit/BoundaryZigzag.lean) |
| `TopComb.BoundaryZigzag.generalizedRank_eq_fullMultiplicity` | [Lean file](../../lib/TopComb/BoundaryZigzag/Rank.lean) | [Audit](../../lib/Audit/BoundaryZigzag.lean) |
| `TopComb.BoundaryZigzag.Path.exists_decomposition` | [Lean file](../../lib/TopComb/BoundaryZigzag/Decomposition.lean) | [Audit](../../lib/Audit/BoundaryZigzag.lean) |
| `TopComb.BoundaryZigzag.Vertex.exists_path` | [Lean file](../../lib/TopComb/BoundaryZigzag/Order.lean) | [Audit](../../lib/Audit/BoundaryZigzag.lean) |
| `TopComb.BoundaryZigzag.Interval.peak_sup` | [Lean file](../../lib/TopComb/BoundaryZigzag/Order.lean) | [Audit](../../lib/Audit/BoundaryZigzag.lean) |
| `TopComb.BoundaryZigzag.Interval.peak_inf` | [Lean file](../../lib/TopComb/BoundaryZigzag/Order.lean) | [Audit](../../lib/Audit/BoundaryZigzag.lean) |

## Differences from the paper

Theorem 3.12 is new in the paper. The formal proof follows the paper: sections on the lower zigzag
extend to the interval, and dually for the upper zigzag.

The paper quotes the count of full bars for arbitrary modules from work of Chambers and Letscher and
the decomposition of zigzag modules from work of Gabriel. The formal proof shows the count for
modules with an interval decomposition and constructs a decomposition of a zigzag module by
splitting off one interval at a time.

The boundary cap has a separate vertex for every occurrence of a point of the grid. The barcode is
an indexed family of sets of vertices, so that multiplicities are numbers of indices.


## Not formalized

- The algorithm that computes the barcode of an interval decomposable module over a finite interval
  of the integer grid, with its running time.
- The algorithm that decides whether a module is interval decomposable, with its running time.
- The other results of Section 4 on maximal intervals, the dimension function and the barcode
  ensemble.
- The generalized persistence diagram in Section 2 and its relation to the barcode.
- The count of full summands for modules without an interval decomposition.
- Proposition 3.2 for arbitrary fences, Proposition 3.10 and Remark 3.13 on the lower boundary cap.

## Sources consulted

- arXiv:2111.15058v3 (full text)
