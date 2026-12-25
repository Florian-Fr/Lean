# Geodesic complexity of a tetrahedron

Donald M. Davis, *Geodesic complexity of a tetrahedron*, arXiv:2306.11059 (2023).

Source: arXiv:2306.11059 — https://arxiv.org/abs/2306.11059

Formalized in this collection; the authors of the paper were not involved.

The geodesic complexity of the surface of a regular tetrahedron with its intrinsic metric is 3 or 4.
The main theorem.

Formalization: Paper package 2508.19362 (GeodesicComplexity).

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `GeodesicComplexity.tetrahedron_GC_eq` | proved | The geodesic complexity of the regular tetrahedron is 3 or 4. |
| Theorem 1.1, upper bound | `GeodesicComplexity.tetrahedron_GC_upper` | proved | It is at most 4. |
| Theorem 1.1, lower bound | `GeodesicComplexity.tetrahedron_GC` | proved | It is at least 3. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `GeodesicComplexity.tetrahedron_GC_eq` | [Lean file](../../papers/2508.19362/GeodesicComplexity/TetraUpper.lean) | [Audit](../../papers/2508.19362/Audit.lean) |
| `GeodesicComplexity.tetrahedron_GC_upper` | [Lean file](../../papers/2508.19362/GeodesicComplexity/TetraUpper.lean) | [Audit](../../papers/2508.19362/Audit.lean) |
| `GeodesicComplexity.tetrahedron_GC` | [Lean file](../../papers/2508.19362/GeodesicComplexity/TetraBound.lean) | [Audit](../../papers/2508.19362/Audit.lean) |

## Differences from the paper

The tetrahedron is defined as a quotient of the plane, by its development.

The five locally closed sets of the upper bound are defined by the ranks of polynomial conditions (a
general statement on sections, `exists_strata_of_section`), not by the explicit description of cut
loci in the paper.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://arxiv.org/abs/2306.11059
