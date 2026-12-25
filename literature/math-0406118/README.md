# Homotopy types of box complexes

Péter Csorba, *Homotopy types of box complexes*, Combinatorica 27(6), 669–682 (2007).

Source: arXiv:math/0406118 — https://arxiv.org/abs/math/0406118

Formalized in this collection; the authors of the paper were not involved.

The box complex B₀(G) is the suspension of B(G) up to ℤ/2-homotopy, and every finite simplicial
complex with a free involution is ℤ/2-homotopy equivalent to a box complex. The suspension theorem
(Section 3), the realization theorems for neighborhood complexes and box complexes (Sections 4 and
5) and the box complex of a cone (Section 7).

Formalization: TopComb; AI coding agents under the direction of Florian Frick.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Section 3, B₀(G) and susp B(G) | `TopComb.Lovasz.nonempty_equivariantHomotopyEquiv_boxComplexZero_suspension` | proved | For a finite graph G with a vertex, B₀(G) is ℤ/2-homotopy equivalent to the join of the two-point complex ℤˣ with B(G), which is susp B(G) with the involution that also exchanges the suspension points. |
| Section 3, remark on N(G) | `TopComb.Lovasz.nonempty_homotopyEquiv_boxComplex_neighborhoodPre` | proved | For every finite graph G, B(G) is homotopy equivalent to the neighborhood complex N(G). |
| Theorem of Section 4 | `TopComb.Lovasz.exists_homotopyEquiv_neighborhoodPre` | proved | For a finite simplicial complex K with an involution that maps no face to itself there is a finite graph G with N(G) homotopy equivalent to K. |
| Main theorem, Section 5 | `TopComb.Lovasz.exists_equivariantHomotopyEquiv_boxComplex` | proved | For the same K there is a finite graph G with B(G) ℤ/2-homotopy equivalent to K. |
| Section 7, lemma on cones | `TopComb.Lovasz.nonempty_equivariantHomotopyEquiv_boxComplex_coneGraph` | proved | If G⁺ is G with a further vertex adjacent to all vertices, B(G⁺) is ℤ/2-homotopy equivalent to susp B(G). |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Lovasz.nonempty_equivariantHomotopyEquiv_boxComplexZero_suspension` | [Lean file](../../lib/TopComb/Hom/BoxComplexHomotopy.lean) | [Audit](../../lib/Audit/BoxComplexHomotopy.lean) |
| `TopComb.Lovasz.nonempty_homotopyEquiv_boxComplex_neighborhoodPre` | [Lean file](../../lib/TopComb/Hom/BoxComplexHomotopy.lean) | [Audit](../../lib/Audit/BoxComplexHomotopy.lean) |
| `TopComb.Lovasz.exists_homotopyEquiv_neighborhoodPre` | [Lean file](../../lib/TopComb/Hom/BoxComplexHomotopy.lean) | [Audit](../../lib/Audit/BoxComplexHomotopy.lean) |
| `TopComb.Lovasz.exists_equivariantHomotopyEquiv_boxComplex` | [Lean file](../../lib/TopComb/Hom/BoxComplexHomotopy.lean) | [Audit](../../lib/Audit/BoxComplexHomotopy.lean) |
| `TopComb.Lovasz.nonempty_equivariantHomotopyEquiv_boxComplex_coneGraph` | [Lean file](../../lib/TopComb/Hom/BoxComplexHomotopy.lean) | [Audit](../../lib/Audit/BoxComplexHomotopy.lean) |

## Differences from the paper

K is a finite abstract simplicial complex and the involution maps no face to itself; this is a free
simplicial action.

The graph of the realization theorem has the faces of K as vertices, as in the paper. The
equivalences are chains of equivariant monotone maps of posets with contractible fibers together
with the equivariant Whitehead theorem for free actions, in place of explicit deformation
retractions and the ℤ/2-carrier lemma.

Isolated vertices are allowed. The suspension is written as a join with two points.


## Not formalized

- The box complex B_cone(G) of Section 3 is not defined in Lean.

## Sources consulted

- https://arxiv.org/abs/math/0406118 (TeX e-print, all sections)
