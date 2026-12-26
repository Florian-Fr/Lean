# Applications of Klee’s Dehn–Sommerville relations

Isabella Novik, Ed Swartz, *Applications of Klee’s Dehn–Sommerville relations*, arXiv preprint
(2008).

Source: arXiv:0805.2773 — https://arxiv.org/abs/0805.2773

Formalized in this collection; the authors of the paper were not involved.

Bounds for the Betti numbers and the face numbers of triangulated manifolds, with and without
boundary. Kühnel’s bound for the middle Betti number with the case of equality (Theorem 4.1), the
bounds for the other Betti numbers over fields of characteristic two (Theorem 4.3), and the symmetry
of the numbers h″ (Proposition 2.4).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 4.1 | `TopComb.ManifoldFaceNumbers.IsHomologyManifold.choose_mul_middle_le` | proved | For a closed homology manifold of dimension 2m ≥ 2 with n vertices whose Betti numbers satisfy the equations of Poincaré duality, the middle Betti number is at most binom(n − m − 2, m + 1) divided by binom(2m + 1, m + 1). |
| Theorem 4.1, equality | `TopComb.ManifoldFaceNumbers.IsHomologyManifold.homology_eq_zero_of_middle_eq` | proved | If equality holds and n ≥ 2m + 3, the lower reduced Betti numbers vanish. |
| Theorem 4.1 for oriented topological manifolds | `TopComb.ManifoldFaceNumbers.choose_mul_finrank_homology_le_of_orientation` | proved | The bound for triangulations of closed oriented topological manifolds and singular homology over every field. |
| Theorem 4.1 in characteristic two | `TopComb.ManifoldFaceNumbers.IsHomologyManifold.choose_mul_middle_le_of_charTwo` | proved | The bound for all closed homology manifolds over a field of characteristic two. |
| Theorem 4.3 (compare) | `TopComb.KuehnelBounds.choose_mul_finrank_le` | proved-weaker | The bound for the lower Betti numbers over fields of characteristic two. No assumption on the links is needed there, by later theorems of S. Papadakis and V. Petrotou and of K. Adiprasito. |
| Proposition 2.4, symmetry | `TopComb.ManifoldFaceNumbers.IsSemiEulerian.novikSwartzNumber_sub_of_connected` | proved | For connected complexes with the equations of Poincaré duality the numbers h″ are symmetric. |
| Proposition 2.4, sign | `TopComb.ManifoldFaceNumbers.novikSwartzNumber_nonneg` | proved | The numbers h″ of a pure Buchsbaum complex are not negative. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.ManifoldFaceNumbers.IsHomologyManifold.choose_mul_middle_le` | [Lean file](../../lib/TopComb/ManifoldFaceNumbers/UpperBound.lean) | [Audit](../../lib/Audit/ManifoldFaceNumbers.lean) |
| `TopComb.ManifoldFaceNumbers.IsHomologyManifold.homology_eq_zero_of_middle_eq` | [Lean file](../../lib/TopComb/ManifoldFaceNumbers/KuehnelEquality.lean) | [Audit](../../lib/Audit/ManifoldFaceNumbers.lean) |
| `TopComb.ManifoldFaceNumbers.choose_mul_finrank_homology_le_of_orientation` | [Lean file](../../lib/TopComb/ManifoldFaceNumbers/Manifolds.lean) | [Audit](../../lib/Audit/ManifoldFaceNumbers.lean) |
| `TopComb.ManifoldFaceNumbers.IsHomologyManifold.choose_mul_middle_le_of_charTwo` | [Lean file](../../lib/TopComb/ManifoldFaceNumbers/UpperBound.lean) | [Audit](../../lib/Audit/ManifoldFaceNumbers.lean) |
| `TopComb.KuehnelBounds.choose_mul_finrank_le` | [Lean file](../../lib/TopComb/KuehnelBounds/Bounds.lean) | [Audit](../../lib/Audit/KuehnelBounds.lean) |
| `TopComb.ManifoldFaceNumbers.IsSemiEulerian.novikSwartzNumber_sub_of_connected` | [Lean file](../../lib/TopComb/ManifoldFaceNumbers/DehnSommerville.lean) | [Audit](../../lib/Audit/ManifoldFaceNumbers.lean) |
| `TopComb.ManifoldFaceNumbers.novikSwartzNumber_nonneg` | [Lean file](../../lib/TopComb/ManifoldFaceNumbers/Numbers.lean) | [Audit](../../lib/Audit/ManifoldFaceNumbers.lean) |

## Differences from the paper

Lean assumes the equations between the Betti numbers that follow from Poincaré duality. Orientable
manifolds satisfy them.

Theorem 4.3 of the paper is over a field for which the links of the vertices have the hard Lefschetz
property. Lean has the case of characteristic two without this assumption.


## Not formalized

- Theorem 4.3 over other fields.
- Theorem 4.2: lower bounds for the face numbers if the middle Betti number is the only one that
  does not vanish (conjectured by G. Kalai).
- Theorems 3.1 and 3.2: the Dehn–Sommerville relations for manifolds with boundary.
- Theorem 5.1: a lower bound for the number of edges of a manifold with boundary.

## Sources consulted

- https://arxiv.org/abs/0805.2773v1 (full text; Theorems 3.1, 3.2, 4.1, 4.2, 4.3 and 5.1,
  Proposition 2.4)
