# The number of faces of a simplicial convex polytope

Richard P. Stanley, *The number of faces of a simplicial convex polytope*, Adv. Math. 35 (1980),
236–238.

Source: https://math.mit.edu/~rstan/pubs/pubfiles/46.pdf — https://math.mit.edu/~rstan/pubs/pubfiles/46.pdf

Formalized in this collection; the authors of the paper were not involved.

The h-numbers of every simplicial polytope satisfy McMullen’s conditions. The main theorem: the
necessity of McMullen’s conditions.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Main theorem, p. 237 | `TopComb.SimplicialPolytopes.mcMullenConditions_boundaryComplex` | proved | The h-numbers of a simplicial polytope of dimension d ≥ 1 satisfy h_{d−i} = h_i, h_0 = 1, h_i ≤ h_{i+1} and g_{i+1} ≤ g_i^{<i>} up to the middle, where g_i = h_i − h_{i−1}. |
| Main theorem, for M-vectors defined by monomials | `TopComb.GTheorem.exists_isMSequence_boundaryComplex` | proved | The numbers g_i, i ≤ d/2, of a simplicial polytope of dimension d count the monomials of each degree in an order ideal of monomials. |
| McMullen’s conjecture, p. 236 | `TopComb.SimplicialPolytopes.gTheorem_polytope` | proved | Both directions. The paper cites L. J. Billera and C. W. Lee for the sufficiency. |
| Macaulay’s theorem, p. 237 (cited) | `TopComb.GTheorem.isMSequence_finrank` | proved | The dimensions of the homogeneous pieces of a quotient of a polynomial ring are an M-sequence. The paper uses this direction. |
| Question on simplicial spheres, p. 238 | `TopComb.GTheorem.exists_isMSequence_of_homeomorph_sphere` | proved | The paper leaves open whether the numbers g_i of a triangulated sphere are an M-vector. This is a theorem of K. Adiprasito, arXiv:1812.10454. The formal proof follows the second proof, by S. A. Papadakis and V. Petrotou, arXiv:2012.09815. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.SimplicialPolytopes.mcMullenConditions_boundaryComplex` | [Lean file](../../lib/TopComb/SimplicialPolytopes/PolytopeGTheorem.lean) | [Audit](../../lib/Audit/SimplicialPolytopes.lean) |
| `TopComb.GTheorem.exists_isMSequence_boundaryComplex` | [Lean file](../../lib/TopComb/GTheorem/Necessity.lean) | [Audit](../../lib/Audit/GTheorem.lean) |
| `TopComb.SimplicialPolytopes.gTheorem_polytope` | [Lean file](../../lib/TopComb/SimplicialPolytopes/PolytopeGTheorem.lean) | [Audit](../../lib/Audit/SimplicialPolytopes.lean) |
| `TopComb.GTheorem.isMSequence_finrank` | [Lean file](../../lib/TopComb/GTheorem/MSequence.lean) | [Audit](../../lib/Audit/GTheorem.lean) |
| `TopComb.GTheorem.exists_isMSequence_of_homeomorph_sphere` | [Lean file](../../lib/TopComb/GTheorem/Necessity.lean) | [Audit](../../lib/Audit/GTheorem.lean) |

## Differences from the paper

The proof is different. The paper applies the hard Lefschetz theorem to the toric variety of a
rational polytope. Lean uses the strong Lefschetz property of the generic reduction of the face ring
in characteristic two, after S. A. Papadakis and V. Petrotou, arXiv:2012.09815.

The paper defines an M-vector by inequalities, and Lean defines an M-sequence by monomials.
Macaulay’s theorem, proved in Lean, shows that both definitions agree.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- https://math.mit.edu/~rstan/pubs/pubfiles/46.pdf (full text; the paper has no numbered statements)
