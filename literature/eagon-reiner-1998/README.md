# Resolutions of Stanley–Reisner rings and Alexander duality

John A. Eagon, Victor Reiner, *Resolutions of Stanley–Reisner rings and Alexander duality*, J. Pure
Appl. Algebra 130 (1998), 265–275.

Source: doi:10.1016/S0022-4049(97)00097-2 — https://doi.org/10.1016/S0022-4049(97)00097-2

Formalized in this collection; the authors of the paper were not involved.

The face ideal of a complex has a linear resolution if and only if the Alexander dual complex is
Cohen–Macaulay. Theorem 3, the formula for the Betti numbers in Proposition 1, and the statements of
Proposition 8 on chordal graphs without vertex decomposability.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3 | `TopComb.MonomialIdeals.hasLinearResolution_faceIdeal_iff` | proved | For a complex other than the full simplex and a field k, the face ideal has a linear resolution if and only if the Alexander dual is Cohen–Macaulay over k. |
| Theorem 3, with the face ring | `TopComb.MonomialIdeals.hasLinearResolution_faceIdeal_iff_ringIsCohenMacaulay` | proved | The same with the condition that the face ring of the Alexander dual is a Cohen–Macaulay ring. |
| Proposition 1 | `TopComb.MonomialIdeals.bettiNumber_faceIdeal` | proved | The Betti number of the face ideal in homological degree i and squarefree degree W is the dimension of the reduced homology in degree i − 1 of the link of the complement of W in the Alexander dual. |
| Proposition 1, for the face ring | `TopComb.MonomialIdeals.bettiNumber_ringQuotPiece_succ` | proved | The Betti numbers of the quotient by a proper monomial ideal are those of the ideal, shifted by one homological degree. This gives the index i − 2 of the paper. |
| Hochster’s formula (cited) | `TopComb.MonomialIdeals.bettiNumber_faceRing` | proved | The Betti numbers of the face ring in the squarefree degrees are the dimensions of the reduced homology of the restrictions of the complex. |
| Proposition 8, linear resolutions and chordal graphs | `TopComb.MonomialIdeals.hasLinearResolution_edgeIdeal_iff` | proved | The theorem of R. Fröberg: the edge ideal of a graph has a 2-linear resolution over k if and only if the complement of the graph is chordal. With Theorem 3 it gives the equivalence of (ii), (iii) and (iv) of Proposition 8. |
| Remark on the projective plane, p. 269 | `TopComb.MonomialIdeals.hasLinearResolution_projectivePlaneSix_iff` | proved | The face ideal of the projective plane with six vertices has a linear resolution over k if and only if the characteristic of k is not 2. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MonomialIdeals.hasLinearResolution_faceIdeal_iff` | [Lean file](../../lib/TopComb/MonomialIdeals/EagonReiner.lean) | [Audit](../../lib/Audit/MonomialIdeals.lean) |
| `TopComb.MonomialIdeals.hasLinearResolution_faceIdeal_iff_ringIsCohenMacaulay` | [Lean file](../../lib/TopComb/MonomialIdeals/EagonReiner.lean) | [Audit](../../lib/Audit/MonomialIdeals.lean) |
| `TopComb.MonomialIdeals.bettiNumber_faceIdeal` | [Lean file](../../lib/TopComb/MonomialIdeals/Squarefree.lean) | [Audit](../../lib/Audit/MonomialIdeals.lean) |
| `TopComb.MonomialIdeals.bettiNumber_ringQuotPiece_succ` | [Lean file](../../lib/TopComb/MonomialIdeals/Monomial.lean) | [Audit](../../lib/Audit/MonomialIdeals.lean) |
| `TopComb.MonomialIdeals.bettiNumber_faceRing` | [Lean file](../../lib/TopComb/MonomialIdeals/Squarefree.lean) | [Audit](../../lib/Audit/MonomialIdeals.lean) |
| `TopComb.MonomialIdeals.hasLinearResolution_edgeIdeal_iff` | [Lean file](../../lib/TopComb/MonomialIdeals/Froberg.lean) | [Audit](../../lib/Audit/MonomialIdeals.lean) |
| `TopComb.MonomialIdeals.hasLinearResolution_projectivePlaneSix_iff` | [Lean file](../../lib/TopComb/MonomialIdeals/ProjectivePlaneSix.lean) | [Audit](../../lib/Audit/MonomialIdeals.lean) |

## Differences from the paper

The full simplex is excluded in Lean. Its face ideal is zero.

A linear resolution is defined by the Betti numbers: those in homological degree i are zero outside
the total degree i + d. The paper uses this description in its proof.

Proposition 8 is not a single statement in Lean. The equivalence of (ii), (iii) and (iv) is the
combination of Theorem 3 and the theorem of Fröberg for the complementary graph.


## Not formalized

- Theorem 4: the Betti numbers for complexes whose Alexander dual is Buchsbaum, Cohen–Macaulay, a
  homology manifold or a homology sphere.
- Corollary 5 and Theorem 6 on shellable duals and dually shellable monomial ideals.
- Proposition 7 on matroidal ideals.
- Vertex decomposability in Proposition 8 (i).

## Sources consulted

- J. Pure Appl. Algebra 130 (1998), 265–275 (full text; Propositions 1, 7 and 8, Theorems 3, 4 and
  6, Corollary 5)
