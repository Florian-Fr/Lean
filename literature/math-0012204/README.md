# On the k-systems of a simple polytope

Michael Joswig, Volker Kaibel, Friederike Körner, *On the k-systems of a simple polytope*, arXiv
(2000).

Source: arXiv:math/0012204 — https://arxiv.org/abs/math/0012204

Formalized in this collection; the authors of the paper were not involved.

The graph of a simple polytope determines all of its faces, but it is not known how to find them
quickly. The paper introduces families of vertex sets that share simple properties with the faces of
dimension k, and shows that the faces are the largest such family. It also proves that an acyclic
orientation with a unique sink on every face of dimension two has a unique sink on every face.
Theorems 1 and 5, Corollaries 2, 3 and 4 and Lemma 6.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1, inequality (1) | `TopComb.Polytopes.IsFrameSystem.ncard_le_faceCount` | proved | A k-system of the graph of a simple polytope has at most as many members as the polytope has faces of dimension k. |
| Theorem 1, equality in (1) | `TopComb.Polytopes.IsFrameSystem.ncard_eq_faceCount_iff` | proved | Equality holds if and only if the k-system is the family of the vertex sets of the faces of dimension k. |
| Theorem 1, inequality (2) | `TopComb.Polytopes.faceCount_le_frameSum` | proved | For an acyclic orientation the number of the faces of dimension k is at most the sum of the binomial coefficients of the in-degrees over k. |
| Theorem 1, equality in (2) | `TopComb.Polytopes.faceCount_eq_frameSum_iff` | proved | Equality holds if and only if the orientation has exactly one sink on every face of dimension k. |
| Corollary 2 | `TopComb.Polytopes.IsFrameSystem.eq_kFaceVertexSets_iff_forall_ncard_le` | proved | A k-system is the family of the faces of dimension k if and only if it has the maximal number of members. |
| Corollary 3, the first case | `TopComb.Polytopes.IsFrameSystem.eq_kFaceVertexSets_iff_exists_frameSum_eq` | proved | A k-system is the family of the faces if and only if its number of members is the sum of Theorem 1 for some acyclic orientation. |
| Corollary 3, the second case | `TopComb.Polytopes.IsFrameSystem.ne_kFaceVertexSets_iff_exists_ncard_lt` | proved | A k-system is not the family of the faces if and only if there is a k-system with more members. |
| Corollary 4, the first case | `TopComb.Polytopes.isObjectiveOrientation_iff_exists_isFrameSystem` | proved | An acyclic orientation has exactly one sink on every face if and only if some 2-system has as many members as the sum for k = 2. |
| Corollary 4, the second case | `TopComb.Polytopes.not_isObjectiveOrientation_iff_exists_frameSum_lt` | proved | An acyclic orientation has several sinks on some face if and only if another acyclic orientation has a smaller sum for k = 2. |
| Theorem 5 | `TopComb.Polytopes.isObjectiveOrientation_of_twoFaces` | proved | An acyclic orientation with exactly one sink on every face of dimension two has exactly one sink on every nonempty face. |
| Lemma 6 | `TopComb.Polytopes.exists_isKFace_two_sinks_of_two_sinks` | proved | An acyclic orientation with more than one global sink has more than one sink on some face of dimension k, for 2 ≤ k ≤ d. |
| Lemma 6 for faces | `TopComb.Polytopes.exists_isKFace_two_sinks` | proved | The same holds inside every face of dimension at least k. |
| Lemma 6 for graphs | `TopComb.Polytopes.IsAcyclicOrientation.exists_two_sinks` | proved | The lemma for a connected graph and a family of sets of vertices that contains any two neighbors of a vertex together with this vertex. |
| Section 2, the faces | `TopComb.Polytopes.isFrameSystem_kFaceVertexSets` | proved | The vertex sets of the faces of dimension k of a simple polytope are a k-system. |
| Section 2, linear functions | `TopComb.Polytopes.isObjectiveOrientation_of_linearMap` | proved | A linear function with distinct values on the vertices induces an acyclic orientation with exactly one sink on every nonempty face. |
| Section 2, minimizers | `TopComb.Polytopes.isObjectiveOrientation_iff_forall_frameSum_two_le` | proved | The acyclic orientations with exactly one sink on every nonempty face are the ones with the least sum for k = 2. |
| Section 2, in-degrees | `TopComb.Polytopes.frameSum_eq_sum_indegreeCount` | proved | The sum of Theorem 1 in terms of the numbers of the vertices with given in-degrees. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.Polytopes.IsFrameSystem.ncard_le_faceCount` | [Lean file](../../lib/TopComb/Polytopes/ObjectiveOrientations.lean) | [Audit](../../lib/Audit/FrameSystemsOfPolytopes.lean) |
| `TopComb.Polytopes.IsFrameSystem.ncard_eq_faceCount_iff` | [Lean file](../../lib/TopComb/Polytopes/ObjectiveOrientations.lean) | [Audit](../../lib/Audit/FrameSystemsOfPolytopes.lean) |
| `TopComb.Polytopes.faceCount_le_frameSum` | [Lean file](../../lib/TopComb/Polytopes/ObjectiveOrientations.lean) | [Audit](../../lib/Audit/FrameSystemsOfPolytopes.lean) |
| `TopComb.Polytopes.faceCount_eq_frameSum_iff` | [Lean file](../../lib/TopComb/Polytopes/ObjectiveOrientations.lean) | [Audit](../../lib/Audit/FrameSystemsOfPolytopes.lean) |
| `TopComb.Polytopes.IsFrameSystem.eq_kFaceVertexSets_iff_forall_ncard_le` | [Lean file](../../lib/TopComb/Polytopes/ObjectiveOrientations.lean) | [Audit](../../lib/Audit/FrameSystemsOfPolytopes.lean) |
| `TopComb.Polytopes.IsFrameSystem.eq_kFaceVertexSets_iff_exists_frameSum_eq` | [Lean file](../../lib/TopComb/Polytopes/ObjectiveOrientations.lean) | [Audit](../../lib/Audit/FrameSystemsOfPolytopes.lean) |
| `TopComb.Polytopes.IsFrameSystem.ne_kFaceVertexSets_iff_exists_ncard_lt` | [Lean file](../../lib/TopComb/Polytopes/ObjectiveOrientations.lean) | [Audit](../../lib/Audit/FrameSystemsOfPolytopes.lean) |
| `TopComb.Polytopes.isObjectiveOrientation_iff_exists_isFrameSystem` | [Lean file](../../lib/TopComb/Polytopes/ObjectiveOrientations.lean) | [Audit](../../lib/Audit/FrameSystemsOfPolytopes.lean) |
| `TopComb.Polytopes.not_isObjectiveOrientation_iff_exists_frameSum_lt` | [Lean file](../../lib/TopComb/Polytopes/ObjectiveOrientations.lean) | [Audit](../../lib/Audit/FrameSystemsOfPolytopes.lean) |
| `TopComb.Polytopes.isObjectiveOrientation_of_twoFaces` | [Lean file](../../lib/TopComb/Polytopes/ObjectiveOrientations.lean) | [Audit](../../lib/Audit/FrameSystemsOfPolytopes.lean) |
| `TopComb.Polytopes.exists_isKFace_two_sinks_of_two_sinks` | [Lean file](../../lib/TopComb/Polytopes/ObjectiveOrientations.lean) | [Audit](../../lib/Audit/FrameSystemsOfPolytopes.lean) |
| `TopComb.Polytopes.exists_isKFace_two_sinks` | [Lean file](../../lib/TopComb/Polytopes/ObjectiveOrientations.lean) | [Audit](../../lib/Audit/FrameSystemsOfPolytopes.lean) |
| `TopComb.Polytopes.IsAcyclicOrientation.exists_two_sinks` | [Lean file](../../lib/TopComb/Polytopes/AcyclicOrientations.lean) | [Audit](../../lib/Audit/FrameSystemsOfPolytopes.lean) |
| `TopComb.Polytopes.isFrameSystem_kFaceVertexSets` | [Lean file](../../lib/TopComb/Polytopes/ObjectiveOrientations.lean) | [Audit](../../lib/Audit/FrameSystemsOfPolytopes.lean) |
| `TopComb.Polytopes.isObjectiveOrientation_of_linearMap` | [Lean file](../../lib/TopComb/Polytopes/ObjectiveOrientations.lean) | [Audit](../../lib/Audit/FrameSystemsOfPolytopes.lean) |
| `TopComb.Polytopes.isObjectiveOrientation_iff_forall_frameSum_two_le` | [Lean file](../../lib/TopComb/Polytopes/ObjectiveOrientations.lean) | [Audit](../../lib/Audit/FrameSystemsOfPolytopes.lean) |
| `TopComb.Polytopes.frameSum_eq_sum_indegreeCount` | [Lean file](../../lib/TopComb/Polytopes/FrameSystems.lean) | [Audit](../../lib/Audit/FrameSystemsOfPolytopes.lean) |

## Differences from the paper

The members of a k-system are nonempty by definition.

Theorem 1 and Corollaries 2 and 3 are proved for all k, and Lemma 6 includes k = d.

The combinatorial part is proved for families of vertex sets with the properties of the faces of a
simple polytope.


## Not formalized

- The remarks on certificates and on the complexity of the reconstruction problem.
- The example of a 2-system that does not consist of faces, and the remark that Theorem 5 has no
  analogue for faces of larger dimension.
- The remark that the in-degrees of the orientation give the h-vector.

## Sources consulted

- arXiv:math/0012204v2 (full text)
