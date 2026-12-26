# The upper bound conjecture and Cohen–Macaulay rings

Richard P. Stanley, *The upper bound conjecture and Cohen–Macaulay rings*, Stud. Appl. Math. 54
(1975), 135–142.

Source: doi:10.1002/sapm1975542135 — https://doi.org/10.1002/sapm1975542135

Formalized in this collection; the authors of the paper were not involved.

The upper bound theorem for simplicial spheres, by means of the face ring. The upper bound theorem
for simplicial spheres, for Cohen–Macaulay complexes, and for manifolds, with or without boundary,
whose homology vanishes below the top dimension.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Corollary 5.3 for spheres, for the numbers of faces | `TopComb.FaceNumbers.faceCount_le_of_homeomorph_sphere` | proved | A finite simplicial complex with n vertices whose polyhedron is homeomorphic to Sᵈ has at most as many j-dimensional faces as the cyclic polytope of dimension d + 1 with n vertices. The complex has dimension d here and d − 1 in the paper. |
| Corollary 5.3 for spheres, the condition of Theorem 5.1 | `TopComb.FaceNumbers.isCohenMacaulay_of_homeomorph_sphere` | proved | Triangulated spheres are Cohen–Macaulay over every commutative ring. |
| Corollaries 4.4 and 5.2, bound for the h-numbers | `TopComb.FaceNumbers.hNumber_le_of_isCohenMacaulay` | proved | For a Cohen–Macaulay complex of dimension d with n vertices h_i ≤ C(n − d − 2 + i, i). This is inequality (3) of the paper. The complex is assumed to be Cohen–Macaulay over a commutative ring R ≠ 0; the paper has fields in Corollary 4.4 and ℚ in Corollary 5.2. |
| Corollaries 4.3 and 5.2, O-sequences | `TopComb.FaceRingLocalCohomology.exists_isMSequence_schenzelNumber` | proved | For Buchsbaum complexes the numbers h_i plus a correction by Betti numbers below the top dimension count the monomials in an order ideal. For a Cohen–Macaulay complex these Betti numbers are zero and the numbers are h_0, …, h_d. |
| Theorem 5.1 (G. Reisner) | `TopComb.FaceRing.ringIsCohenMacaulay_stanleyReisnerRing_iff` | proved | The face ring over a field is a Cohen–Macaulay ring if and only if the reduced homology of the complex and of all links vanishes below the top dimension. |
| Corollary 5.3, manifolds with boundary | `TopComb.LocalHomology.isBuchsbaum_of_chartedSpace_halfSpace` | proved | Triangulations of manifolds with boundary are Buchsbaum: the links of all nonempty faces satisfy the condition of Theorem 5.1. |
| Corollary 5.3, manifolds without boundary | `TopComb.LocalHomology.isBuchsbaum_of_chartedSpace` | proved | The same for manifolds without boundary. |
| Corollary 5.3, the condition on the homology | `TopComb.LocalHomology.isCohenMacaulay_iff_isBuchsbaum` | proved | A complex is Cohen–Macaulay if and only if it is Buchsbaum and its reduced homology vanishes below the top dimension. With the two preceding rows and the bound for the h-numbers this gives Corollary 5.3. |
| Proposition 3.4 (F. S. Macaulay) | `TopComb.SimplicialPolytopes.isMSequence_iff` | proved | A sequence counts the monomials of each degree in an order ideal if and only if g_0 = 1 and g_{i+1} ≤ g_i^{<i>} for i ≥ 1. |
| Corollary 3.3 | `TopComb.GTheorem.isMSequence_finrank` | proved | The Hilbert function of a quotient of a polynomial ring in finitely many variables counts the monomials in an order ideal. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.FaceNumbers.faceCount_le_of_homeomorph_sphere` | [Lean file](../../lib/TopComb/FaceNumbers/CohenMacaulay.lean) | [Audit](../../lib/Audit/FaceNumbers.lean) |
| `TopComb.FaceNumbers.isCohenMacaulay_of_homeomorph_sphere` | [Lean file](../../lib/TopComb/FaceNumbers/SimplicialSphere.lean) | [Audit](../../lib/Audit/FaceNumbers.lean) |
| `TopComb.FaceNumbers.hNumber_le_of_isCohenMacaulay` | [Lean file](../../lib/TopComb/FaceNumbers/CohenMacaulay.lean) | [Audit](../../lib/Audit/FaceNumbers.lean) |
| `TopComb.FaceRingLocalCohomology.exists_isMSequence_schenzelNumber` | [Lean file](../../lib/TopComb/FaceRingLocalCohomology/Schenzel.lean) | [Audit](../../lib/Audit/FaceRingLocalCohomology.lean) |
| `TopComb.FaceRing.ringIsCohenMacaulay_stanleyReisnerRing_iff` | [Lean file](../../lib/TopComb/FaceRing/CohenMacaulayRing.lean) | [Audit](../../lib/Audit/FaceRing.lean) |
| `TopComb.LocalHomology.isBuchsbaum_of_chartedSpace_halfSpace` | [Lean file](../../lib/TopComb/LocalHomology/Buchsbaum.lean) | [Audit](../../lib/Audit/LocalHomologyPolyhedra.lean) |
| `TopComb.LocalHomology.isBuchsbaum_of_chartedSpace` | [Lean file](../../lib/TopComb/LocalHomology/Buchsbaum.lean) | [Audit](../../lib/Audit/LocalHomologyPolyhedra.lean) |
| `TopComb.LocalHomology.isCohenMacaulay_iff_isBuchsbaum` | [Lean file](../../lib/TopComb/LocalHomology/Buchsbaum.lean) | [Audit](../../lib/Audit/LocalHomologyPolyhedra.lean) |
| `TopComb.SimplicialPolytopes.isMSequence_iff` | [Lean file](../../lib/TopComb/SimplicialPolytopes/Macaulay.lean) | [Audit](../../lib/Audit/SimplicialPolytopes.lean) |
| `TopComb.GTheorem.isMSequence_finrank` | [Lean file](../../lib/TopComb/GTheorem/MSequence.lean) | [Audit](../../lib/Audit/GTheorem.lean) |

## Differences from the paper

Corollary 5.3 for manifolds is not a single statement in Lean. It is the combination of the
statements in the table.

In the paper the upper bound conjecture for a complex is inequality (3) for the h-numbers. For
spheres Lean has the bound for the numbers of faces as well, by the Dehn–Sommerville equations.


## Not formalized

- Theorem 4.2 for quotients of the polynomial ring by arbitrary homogeneous ideals. Lean has the
  case of face rings.
- The remark after Corollary 4.4: every O-sequence h_0, …, h_d is the sequence of h-numbers of a
  Cohen–Macaulay complex.

## Sources consulted

- https://math.mit.edu/~rstan/pubs/pubfiles/27.pdf (full text, a scan; Section 2, Proposition 3.4,
  Theorem 4.2, Corollaries 4.3 and 4.4, Theorem 5.1, Corollaries 5.2 and 5.3)
