# Socles of Buchsbaum modules, complexes and posets

Isabella Novik, Ed Swartz, *Socles of Buchsbaum modules, complexes and posets*, arXiv preprint
(2007).

Source: arXiv:0711.0783 — https://arxiv.org/abs/0711.0783

Formalized in this collection; the authors of the paper were not involved.

The socle of a Buchsbaum module and new conditions on the face numbers of manifolds. The results on
simplicial complexes: the bound for the socle (Theorem 3.5), the conditions on the face numbers
(Theorem 4.3), Kühnel’s inequality (Theorem 4.4), and the bound for the number of edges in
characteristic two (Theorem 5.2).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 3.5, socle | `TopComb.ManifoldFaceNumbers.choose_mul_finrank_le_paramSocle` | proved | A lower bound for the dimension of the socle of the reduced face ring of a pure Buchsbaum complex in each degree by a Betti number. |
| Theorem 3.5, face numbers | `TopComb.FaceRingLocalCohomology.choose_mul_sum_le_hNumber` | proved | The resulting lower bound for the h-numbers by an alternating sum of Betti numbers. |
| Theorem 4.3 | `TopComb.ManifoldFaceNumbers.schenzelNumber_succ_le_pseudopower` | proved | The upper bound for h′ in degree s + 1 by Macaulay’s function of the number in degree s, reduced by the contribution of the homology. |
| Theorem 4.4, inequality | `TopComb.ManifoldFaceNumbers.IsHomologyManifold.choose_mul_eulerChar_le` | proved | Kühnel’s inequality for the Euler characteristic of a closed homology manifold of dimension 2m ≥ 2 that satisfies the equations of Poincaré duality. |
| Theorem 4.4, inequality for topological manifolds | `TopComb.ManifoldFaceNumbers.choose_mul_eulerChar_le_of_chartedSpace` | proved | The inequality for the triangulations of all closed topological manifolds of dimension 2m ≥ 2. |
| Theorem 5.2, inequality (compare) | `TopComb.ManifoldFaceNumbers.choose_two_mul_le` | proved-weaker | For closed homology manifolds of dimension d ≥ 3 with vanishing reduced homology in degree zero, over a field of characteristic two, h₂ − h₁ is at least binom(d + 2, 2) times the first Betti number. |
| Theorem 3.4 (P. Schenzel) | `TopComb.FaceRingLocalCohomology.finrank_gradedPiece_of_isBuchsbaum` | proved | The dimensions of the graded pieces of the reduced face ring of a pure Buchsbaum complex. |
| Theorem 5.1 (V. Klee) | `TopComb.ManifoldFaceNumbers.IsSemiEulerian.hNumber_sub_sub` | proved | The Dehn–Sommerville relations for semi-Eulerian complexes. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ManifoldFaceNumbers.choose_mul_finrank_le_paramSocle` | [Lean file](../../lib/TopComb/ManifoldFaceNumbers/Socle.lean) | [Audit](../../lib/Audit/ManifoldFaceNumbers.lean) |
| `TopComb.FaceRingLocalCohomology.choose_mul_sum_le_hNumber` | [Lean file](../../lib/TopComb/FaceRingLocalCohomology/Schenzel.lean) | [Audit](../../lib/Audit/FaceRingLocalCohomology.lean) |
| `TopComb.ManifoldFaceNumbers.schenzelNumber_succ_le_pseudopower` | [Lean file](../../lib/TopComb/ManifoldFaceNumbers/Numbers.lean) | [Audit](../../lib/Audit/ManifoldFaceNumbers.lean) |
| `TopComb.ManifoldFaceNumbers.IsHomologyManifold.choose_mul_eulerChar_le` | [Lean file](../../lib/TopComb/ManifoldFaceNumbers/EulerBound.lean) | [Audit](../../lib/Audit/ManifoldFaceNumbers.lean) |
| `TopComb.ManifoldFaceNumbers.choose_mul_eulerChar_le_of_chartedSpace` | [Lean file](../../lib/TopComb/ManifoldFaceNumbers/EulerBound.lean) | [Audit](../../lib/Audit/ManifoldFaceNumbers.lean) |
| `TopComb.ManifoldFaceNumbers.choose_two_mul_le` | [Lean file](../../lib/TopComb/ManifoldFaceNumbers/LowerBound.lean) | [Audit](../../lib/Audit/ManifoldFaceNumbers.lean) |
| `TopComb.FaceRingLocalCohomology.finrank_gradedPiece_of_isBuchsbaum` | [Lean file](../../lib/TopComb/FaceRingLocalCohomology/Schenzel.lean) | [Audit](../../lib/Audit/FaceRingLocalCohomology.lean) |
| `TopComb.ManifoldFaceNumbers.IsSemiEulerian.hNumber_sub_sub` | [Lean file](../../lib/TopComb/ManifoldFaceNumbers/KleeFormula.lean) | [Audit](../../lib/Audit/ManifoldFaceNumbers.lean) |

## Differences from the paper

The dimension d in Lean is the dimension of the complex. In the paper it is larger by one.

Theorem 5.2 of the paper is for manifolds that are orientable over a field of any characteristic.
Lean has the case of characteristic two, where every closed homology manifold is orientable.

Theorem 4.4 assumes in Lean the equations between the Betti numbers that follow from orientability.


## Not formalized

- Theorems 2.2 and 2.4: the socle of the reduction of a general Buchsbaum module in terms of its
  local cohomology.
- Theorem 4.4, equality: it holds if and only if every m + 1 vertices span a face.
- Theorem 4.5 on centrally symmetric complexes.
- Theorem 5.2 in other characteristics, and the case of equality.
- Theorem 6.4 and Proposition 7.5 on simplicial posets.

## Sources consulted

- https://arxiv.org/abs/0711.0783v1 (full text; Theorems 2.2, 2.4, 3.5, 4.3, 4.4, 4.5, 5.2 and 6.4,
  Proposition 7.5)
