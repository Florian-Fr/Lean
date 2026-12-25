# On Sperner's lemma

K. T. Atanassov, *On Sperner's lemma*, Studia Scientiarum Mathematicarum Hungarica 32(1), 71–74
(1996).

Source: https://real-j.mtak.hu/5475/1/StudScientMath_32.pdf — https://real-j.mtak.hu/5475/1/StudScientMath_32.pdf

Formalized in this collection; the authors of the paper were not involved.

Sperner's lemma for triangulated polygons: a Sperner labeling of a triangulated n-gon has at least n
− 2 triangles with three different labels. The paper asks for the bound n − k for k-dimensional
polytopes. Lemma 3, the Theorem and the Hypothesis.

Formalization: TopComb.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Lemma 3, p. 72, and Theorem, p. 74 | `TopComb.Polytope.atanassov` | proved | For a triangulation of a convex polygon with n vertices, given by a homeomorphism from the realization of a finite simplicial complex for which the sides are unions of edges, a Sperner labeling has at least n − 2 triangles with three different labels. |
| Hypothesis, p. 74, for topological triangulations | `TopComb.Polytope.card_le_card_rainbow_of_homeomorph` | proved | The bound n − d for a d-dimensional polytope with n vertices whose triangulation is given by a homeomorphism that sends faces to faces. |
| Hypothesis, p. 74, for geometric triangulations | `TopComb.Polytope.polytopal_sperner` | proved | For a polytope P with nonempty interior in a d-dimensional real normed space, a finite triangulation of P, and labels that send each vertex v to a vertex of P in every face that contains v: the number of vertices of P is at most d plus the number of facets on which the labelling is injective. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytope.atanassov` | [Lean file](../../lib/TopComb/Polytope/TopologicalSperner.lean) | [Audit](../../lib/Audit/TopologicalSperner.lean) |
| `TopComb.Polytope.card_le_card_rainbow_of_homeomorph` | [Lean file](../../lib/TopComb/Polytope/TopologicalSperner.lean) | [Audit](../../lib/Audit/TopologicalSperner.lean) |
| `TopComb.Polytope.polytopal_sperner` | [Lean file](../../lib/TopComb/Polytope/Sperner.lean) | [Audit](../../lib/Audit/PolytopeSperner.lean) |

## Differences from the paper

The Theorem of the paper is for simple n-gons that need not be convex. Lean states it for a
homeomorphism from a complex to a convex n-gon; a simple n-gon is homeomorphic to a convex one with
sides going to sides.

The labels are the vertices of the polygon themselves; the paper uses n distinct labels for the n
vertices.

The Hypothesis was proved by De Loera, Peterson and Su (A polytopal generalization of Sperner's
lemma, 2002); the Lean proof uses a surjective map from the triangulation to the polytope and pebble
sets.


## Not formalized

- Lemmas 1 and 2, on the parity and the existence of triangles of given types, which are steps of
  the proof.

## Sources consulted

- https://real-j.mtak.hu/5475/1/StudScientMath_32.pdf (volume 32 of the journal, pp. 71–74: Lemmas
  1–3, the Theorem and the Hypothesis)
- https://arxiv.org/abs/1708.07175 (statement of the hypothesis for polytopes)
