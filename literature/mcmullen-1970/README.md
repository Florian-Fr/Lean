# The maximum numbers of faces of a convex polytope

Peter McMullen, *The maximum numbers of faces of a convex polytope*, Mathematika 17 (1970), 179–184.

Source: doi:10.1112/S0025579300002850 — https://doi.org/10.1112/S0025579300002850

Formalized in this collection; the authors of the paper were not involved.

Among all convex polytopes of dimension d with v vertices the cyclic polytope has the largest number
of faces of each dimension. If the maximum is attained for one dimension j ≥ ⌊(d − 1)/2⌋, the
polytope is simplicial and neighborly and attains it in every dimension. The theorem of the paper
with the case of equality, and the inequalities for the numbers g_k in Lemma 2 and Lemma 3.

Formalization: TopComb library; book packages lectures-on-polytopes and
lectures-on-discrete-geometry.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem, inequality | `TopComb.SimplicialPolytopes.ncard_isKFace_le_cyclic` | proved | For every convex polytope of dimension D ≥ 2 with n vertices and every j < D the number of j-dimensional faces is at most that of the convex hull of any n points on the moment curve in ℝᴰ. |
| Theorem, inequality with numbers | `TopComb.SimplicialPolytopes.ncard_isKFace_le` | proved | The same bound by the explicit number of faces of the cyclic polytope. |
| Theorem, equality: neighborly | `LecturesOnPolytopes.theorem_8_23_equality` | proved | If for one k with ⌊d/2⌋ ≤ k ≤ d the polytope has as many faces of dimension k − 1 as the cyclic polytope with the same number of vertices, it is ⌊d/2⌋-neighborly. With j = k − 1 this contains the range of the paper. |
| Theorem, equality: simplicial | `LecturesOnPolytopes.page_255_equality_simplicial` | proved | If the same holds for one k with ⌊d/2⌋ < k ≤ d, the polytope is simplicial. |
| Theorem, equality: simplicial, the remaining case | `LecturesOnPolytopes.exercise_0_10` | proved | All faces of dimension at most 2k − 1 of a k-neighborly polytope are simplices. For even d and j = d/2 − 1 this shows that the neighborly polytope is simplicial. |
| Theorem, equality: all dimensions | `LecturesOnPolytopes.page_255_neighborly_fvector` | proved | A simplicial ⌊d/2⌋-neighborly polytope has in every dimension as many faces as the cyclic polytope. |
| Reduction to simplicial polytopes (quoted in the paper) | `TopComb.SimplicialPolytopes.exists_isSimplicial_faceCount_ge` | proved | For every polytope there is a simplicial polytope of the same dimension with the same number of vertices and at least as many faces of each dimension. |
| Lemma 1, Dehn–Sommerville relations | `LecturesOnDiscreteGeometry.page_103_dehn_sommerville` | proved | The symmetry h_i = h_(d − i) for simplicial polytopes of dimension d ≥ 1. The paper states that the Dehn–Sommerville equations are equivalent to this form. |
| Lemma 2 | `TopComb.FaceNumbers.hNumber_boundaryComplex_le` | proved | For a simplicial polytope of dimension d + 1 with n vertices h_i ≤ C(n − d − 2 + i, i). |
| Lemma 3 | `LecturesOnPolytopes.inequality_8_27` | proved | The recursive inequality for the numbers h_k of a simplicial polytope that comes from the vertex figures. |
| Face numbers of the cyclic polytopes | `TopComb.FaceNumbers.faceCount_cyclic` | proved | The number of faces of each dimension of a cyclic polytope of dimension D ≥ 2 as a combination of its h-numbers. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.SimplicialPolytopes.ncard_isKFace_le_cyclic` | [Lean file](../../lib/TopComb/SimplicialPolytopes/UpperBoundTheorem.lean) | [Audit](../../lib/Audit/SimplicialPolytopes.lean) |
| `TopComb.SimplicialPolytopes.ncard_isKFace_le` | [Lean file](../../lib/TopComb/SimplicialPolytopes/UpperBoundTheorem.lean) | [Audit](../../lib/Audit/SimplicialPolytopes.lean) |
| `LecturesOnPolytopes.theorem_8_23_equality` | [Lean file](../../books/lectures-on-polytopes/LecturesOnPolytopes/Lecture8/UpperBoundEquality.lean) | [Audit](../../books/lectures-on-polytopes/AuditLecture8UpperBoundEquality.lean) |
| `LecturesOnPolytopes.page_255_equality_simplicial` | [Lean file](../../books/lectures-on-polytopes/LecturesOnPolytopes/Lecture8/UpperBoundEquality.lean) | [Audit](../../books/lectures-on-polytopes/AuditLecture8UpperBoundEquality.lean) |
| `LecturesOnPolytopes.exercise_0_10` | [Lean file](../../books/lectures-on-polytopes/LecturesOnPolytopes/Lecture0/NeighborlyPolytopes.lean) | [Audit](../../books/lectures-on-polytopes/AuditLecture0NeighborlyPolytopes.lean) |
| `LecturesOnPolytopes.page_255_neighborly_fvector` | [Lean file](../../books/lectures-on-polytopes/LecturesOnPolytopes/Lecture8/UpperBoundEquality.lean) | [Audit](../../books/lectures-on-polytopes/AuditLecture8UpperBoundEquality.lean) |
| `TopComb.SimplicialPolytopes.exists_isSimplicial_faceCount_ge` | [Lean file](../../lib/TopComb/SimplicialPolytopes/UpperBoundTheorem.lean) | [Audit](../../lib/Audit/SimplicialPolytopes.lean) |
| `LecturesOnDiscreteGeometry.page_103_dehn_sommerville` | [Lean file](../../books/lectures-on-discrete-geometry/LecturesOnDiscreteGeometry/Chapter5/UpperBoundTheorem.lean) | [Audit](../../books/lectures-on-discrete-geometry/AuditChapter5UpperBoundTheorem.lean) |
| `TopComb.FaceNumbers.hNumber_boundaryComplex_le` | [Lean file](../../lib/TopComb/FaceNumbers/UpperBound.lean) | [Audit](../../lib/Audit/FaceNumbers.lean) |
| `LecturesOnPolytopes.inequality_8_27` | [Lean file](../../books/lectures-on-polytopes/LecturesOnPolytopes/Lecture8/McMullenInequality.lean) | [Audit](../../books/lectures-on-polytopes/AuditLecture8McMullenInequality.lean) |
| `TopComb.FaceNumbers.faceCount_cyclic` | [Lean file](../../lib/TopComb/FaceNumbers/Cyclic.lean) | [Audit](../../lib/Audit/FaceNumbers.lean) |

## Differences from the paper

The numbers g_k of the paper are the h-numbers in Lean, with a shift of the index.

The case of equality is given by four declarations. In dimension 1 the range 1 ≤ j ≤ d − 1 is empty,
and Lean assumes dimension at least 2.

The reduction to simplicial polytopes in TopComb.SimplicialPolytopes passes through a triangulation
of the boundary without new vertices and the g-theorem. The version by a small motion of the
vertices, which the paper quotes, is LecturesOnPolytopes.lemma_8_24.


## Not formalized

- The equality part as one single declaration.
- The alternative proof by the dual formulation, outlined in the note added in proof.

## Sources consulted

- Mathematika 17 (1970), 179–184 (the printed paper; read in full)
