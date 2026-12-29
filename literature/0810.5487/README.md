# Remarks on missing faces and generalized lower bounds on face numbers

Eran Nevo, *Remarks on missing faces and generalized lower bounds on face numbers*, Electronic
Journal of Combinatorics 16(2), Research Paper 8 (2009).

Source: arXiv:0810.5487 — https://arxiv.org/abs/0810.5487

Formalized in this collection; the authors of the paper were not involved.

A missing face of a simplicial complex is a set of vertices that is not a face while all its proper
subsets are faces. The paper considers complexes with nonvanishing top homology whose missing faces
have bounded dimension, and proves and conjectures sharp lower bounds on their face numbers. The
extremal complexes are joins of boundaries of simplices. It also introduces generalized g-vectors
that interpolate between the g-vector and the gamma-vector. Theorem 1.1, Conjecture 1.2 and
Propositions 1.6, 3.2 and 4.1.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1(a), (b), (c) and Conjecture 1.2, the bound | `TopComb.MissingFaces.MissingFaceClass.faceNumber_boundarySphere_le` | proved | A complex of dimension d with nonvanishing homology in degree d and without missing faces of dimension larger than i has at least as many faces of each dimension as the sphere S(i, d). |
| Theorem 1.1(b) | `TopComb.MissingFaces.MissingFaceClass.le_faceNumber_zero` | proved | For d + 1 = q i + r with 1 ≤ r ≤ i such a complex has at least q (i + 1) + (r + 1) vertices. |
| Theorem 1.1(d) and Conjecture 1.2, the case of equality | `TopComb.MissingFaces.MissingFaceClass.faceNumber_eq_iff` | proved | Such a complex has the same face numbers as S(i, d) if and only if it is isomorphic to S(i, d). |
| Section 1, the sphere S(i, d) | `TopComb.MissingFaces.missingFaceClass_boundarySphere` | proved | The sphere S(i, d) has nonvanishing homology in degree d and no missing faces of dimension larger than i. |
| Theorem 1.1 for face polynomials | `TopComb.MissingFaces.IsCycleComplex.le_facePoly_and_isBoundaryJoin` | proved | The bound and the case of equality hold for the polynomials that count the faces. |
| Joins of boundaries of simplices, face polynomials | `TopComb.MissingFaces.facePoly_boundaryJoin` | proved | The face polynomial of a join of boundaries of simplices is the product of the face polynomials of the factors. |
| Joins of boundaries of simplices, homology | `TopComb.MissingFaces.isCycleComplex_boundaryJoin` | proved | A join of boundaries of simplices with at most i + 1 vertices each has nonvanishing top homology and no missing faces with more than i + 1 vertices. |
| Section 1, generalized g-vector | `TopComb.MissingFaces.IsSymmetric.sum_gVector` | proved | Every symmetric polynomial is the combination of the basis polynomials whose coefficients are the entries of its generalized g-vector. |
| Section 1, uniqueness of the g-vector | `TopComb.MissingFaces.gVector_sum` | proved | The coefficients in this expansion are unique. |
| Proposition 1.6 | `TopComb.MissingFaces.IsSymmetric.gVector_succ_nonneg` | proved | If the g-vector of a symmetric polynomial for the parameter i is nonnegative, then so is the g-vector for i + 1. |
| Proposition 4.1 | `TopComb.MissingFaces.IsSymmetric.gVector_mul_nonneg` | proved | If two symmetric polynomials have nonnegative g-vectors for the parameter i, then so does their product. |
| Section 1, the flag spheres S(1, d, n) | `TopComb.MissingFaces.faceNumber_flagSphere` | proved | The face numbers of the join of an n-gon and copies of the zero-dimensional sphere. |
| Proposition 3.2 | `TopComb.MissingFaces.faceNumber_flagSphere_le_of_edges` | proved | If the lower bound for the number of edges holds for all flag homology spheres, then the lower bounds hold for the faces of all dimensions. |
| Section 3, spheres of dimension zero | `TopComb.MissingFaces.isHomologySphere_pair` | proved | Two points form a homology sphere of dimension zero. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MissingFaces.MissingFaceClass.faceNumber_boundarySphere_le` | [Lean file](../../lib/TopComb/MissingFaces/Overview.lean) | [Audit](../../lib/Audit/MissingFaces.lean) |
| `TopComb.MissingFaces.MissingFaceClass.le_faceNumber_zero` | [Lean file](../../lib/TopComb/MissingFaces/Overview.lean) | [Audit](../../lib/Audit/MissingFaces.lean) |
| `TopComb.MissingFaces.MissingFaceClass.faceNumber_eq_iff` | [Lean file](../../lib/TopComb/MissingFaces/Overview.lean) | [Audit](../../lib/Audit/MissingFaces.lean) |
| `TopComb.MissingFaces.missingFaceClass_boundarySphere` | [Lean file](../../lib/TopComb/MissingFaces/Overview.lean) | [Audit](../../lib/Audit/MissingFaces.lean) |
| `TopComb.MissingFaces.IsCycleComplex.le_facePoly_and_isBoundaryJoin` | [Lean file](../../lib/TopComb/MissingFaces/MinimalFaceNumbers.lean) | [Audit](../../lib/Audit/MissingFaces.lean) |
| `TopComb.MissingFaces.facePoly_boundaryJoin` | [Lean file](../../lib/TopComb/MissingFaces/BoundaryJoins.lean) | [Audit](../../lib/Audit/MissingFaces.lean) |
| `TopComb.MissingFaces.isCycleComplex_boundaryJoin` | [Lean file](../../lib/TopComb/MissingFaces/BoundaryJoins.lean) | [Audit](../../lib/Audit/MissingFaces.lean) |
| `TopComb.MissingFaces.IsSymmetric.sum_gVector` | [Lean file](../../lib/TopComb/MissingFaces/SymmetricPolynomials.lean) | [Audit](../../lib/Audit/MissingFaces.lean) |
| `TopComb.MissingFaces.gVector_sum` | [Lean file](../../lib/TopComb/MissingFaces/SymmetricPolynomials.lean) | [Audit](../../lib/Audit/MissingFaces.lean) |
| `TopComb.MissingFaces.IsSymmetric.gVector_succ_nonneg` | [Lean file](../../lib/TopComb/MissingFaces/SymmetricPolynomials.lean) | [Audit](../../lib/Audit/MissingFaces.lean) |
| `TopComb.MissingFaces.IsSymmetric.gVector_mul_nonneg` | [Lean file](../../lib/TopComb/MissingFaces/SymmetricPolynomials.lean) | [Audit](../../lib/Audit/MissingFaces.lean) |
| `TopComb.MissingFaces.faceNumber_flagSphere` | [Lean file](../../lib/TopComb/MissingFaces/FlagSpheres.lean) | [Audit](../../lib/Audit/MissingFaces.lean) |
| `TopComb.MissingFaces.faceNumber_flagSphere_le_of_edges` | [Lean file](../../lib/TopComb/MissingFaces/FlagSpheres.lean) | [Audit](../../lib/Audit/MissingFaces.lean) |
| `TopComb.MissingFaces.isHomologySphere_pair` | [Lean file](../../lib/TopComb/MissingFaces/FlagSpheres.lean) | [Audit](../../lib/Audit/MissingFaces.lean) |

## Differences from the paper

The bound and the case of equality of Theorem 1.1 are proved for all i and all dimensions of faces,
as in Conjecture 1.2. This conjecture was proved by M. Goff, S. Klee and I. Novik (Balanced
complexes and complexes without large missing faces, Arkiv för Matematik 49 (2011), 335–350,
arXiv:0907.1669, Theorem 3.1). The formal proof considers the links of all facets of a missing face
and compares the face polynomials of the extremal spheres.

The homology may have coefficients in any commutative ring in place of the integers.

Propositions 1.6 and 4.1 are proved for polynomials over any ordered commutative ring.

In Proposition 3.2 the dimension is at least one, and all complexes have their vertices in one
linearly ordered set.


## Not formalized

- Lemma 4.2, a bound for the number of edges of four-dimensional homology spheres, which is printed
  with a sketch of the proof.
- Theorem 1.3, which is quoted, and Conjectures 1.4 and 1.5, which the paper states as open.

## Sources consulted

- arXiv:0810.5487v2 (full text)
