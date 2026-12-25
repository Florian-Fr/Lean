# Edges of the Barvinok–Novik orbitope

Cynthia Vinzant, *Edges of the Barvinok–Novik orbitope*, Discrete & Computational Geometry 46,
479–487 (2011).

Source: arXiv:1003.4528 — https://arxiv.org/abs/1003.4528

Formalized in this collection; the authors of the paper were not involved.

The segment between two points of the symmetric moment curve is an exposed edge of the
Barvinok–Novik orbitope if their arc is shorter than 2π(k − 1)/(2k − 1), and it is not an edge if
the arc is longer. Theorem 1, both parts.

Formalization: TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1 (first part, due to Barvinok and Novik) | `TopComb.CircleThickening.isExposed_segment_orbitope` | proved | For two distinct points of the circle at arc length less than 2π(k − 1)/(2k − 1) the segment is an exposed proper face. |
| Theorem 1 (second part) | `TopComb.CircleThickening.not_isExtreme_segment_orbitope` | proved | For arc length greater than 2π(k − 1)/(2k − 1) the segment is not a face. |
| Faces of the orbitope | `TopComb.CircleThickening.exists_vertices_properFace` | proved | Every proper face is a simplex whose vertices lie within 2π(k − 1)/(2k − 1) of each other on the circle. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.CircleThickening.isExposed_segment_orbitope` | [Lean file](../../lib/TopComb/MetricThickening/Circle/OrbitopeEdges.lean) | [Audit](../../lib/Audit/OrbitopeEdges.lean) |
| `TopComb.CircleThickening.not_isExtreme_segment_orbitope` | [Lean file](../../lib/TopComb/MetricThickening/Circle/OrbitopeEdges.lean) | [Audit](../../lib/Audit/OrbitopeEdges.lean) |
| `TopComb.CircleThickening.exists_vertices_properFace` | [Lean file](../../lib/TopComb/MetricThickening/Circle/FaceStructure.lean) | [Audit](../../lib/Audit/CircleThickening.lean) |

## Differences from the paper

The paper takes the first part from Barvinok and Novik. Lean proves it by an explicit odd polynomial
with a unique maximum: a rescaled polynomial of sin(nψ), n = 2k − 1, plus a small interpolation
term.

The second part follows from the spacing of the maxima and minima of raked trigonometric
polynomials, not from the projection to the cosine components in the paper.

k ≥ 1 is assumed; for k = 1 there are no edges.


## Not formalized

- The intermediate lemmas on projected curves and the pictures.

## Sources consulted

- https://arxiv.org/abs/1003.4528v2 (TeX: Theorem 1)
- https://arxiv.org/abs/1003.4528 (journal reference)
