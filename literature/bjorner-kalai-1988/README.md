# An extended Euler–Poincaré theorem

Anders Björner, Gil Kalai, *An extended Euler–Poincaré theorem*, Acta Math. 161 (1988), 279–303.

Source: doi:10.1007/BF02392300 — https://doi.org/10.1007/BF02392300

Formalized in this collection; the authors of the paper were not involved.

The pairs of sequences that occur as the face numbers and the Betti numbers of a simplicial complex.
The equivalence of (a) and (b) in Theorem 1.1, the wedge of spheres in part (c), algebraic shifting
(Theorem 3.1) and near-cones (Theorem 4.3).

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1, (a) ⇔ (b) | `TopComb.AlgebraicShifting.exists_complex_iff` | proved | Two finite sequences f and β are the face numbers and the reduced Betti numbers over a field k of a nonempty finite complex if and only if χ_0 = 1 and, for d ≥ 0, the lower bound of J. B. Kruskal and G. O. H. Katona for the shadow of χ_{d+1} + β_d sets with d + 1 elements is at most χ_d. Here χ_d is the alternating sum of f_j − β_j for j ≥ d. |
| Theorem 1.1, (a) ⇒ (b) | `TopComb.AlgebraicShifting.exists_apexNumbers` | proved | The numbers χ_d are the numbers of the faces of the shifted complex that contain the smallest vertex. They satisfy the inequalities. |
| Theorem 1.1, (a) ⇒ (c), homotopy type | `TopComb.AlgebraicShifting.nonempty_homotopyEquiv_sphereWedge_algebraicShift` | proved | The shifted complex is homotopy equivalent to a wedge of spheres. |
| Theorem 1.1, (a) ⇒ (c), number of spheres | `TopComb.AlgebraicShifting.finrank_redHom_eq_ncard_apexFreeFacets` | proved | The number of the spheres of dimension d is the Betti number β_d of the given complex. |
| Theorem 3.1, shifted complex | `TopComb.AlgebraicShifting.isShifted_algebraicShift` | proved | The result of algebraic shifting is a shifted complex. |
| Theorem 3.1, face numbers | `TopComb.AlgebraicShifting.faceCount_algebraicShift` | proved | Algebraic shifting preserves the numbers of faces. |
| Theorem 3.1, Betti numbers | `TopComb.AlgebraicShifting.finrank_redHom_algebraicShift` | proved | Algebraic shifting preserves the reduced Betti numbers over the field. |
| Theorem 4.3, homotopy type | `TopComb.AlgebraicShifting.IsNearCone.nonempty_homotopyEquiv_sphereWedge` | proved | A near-cone with apex v is homotopy equivalent to a wedge of spheres, with one sphere for each face S that does not contain v and for which S ∪ {v} is not a face. |
| Theorem 4.3, Betti numbers | `TopComb.AlgebraicShifting.IsNearCone.finrank_redHom` | proved | The Betti number β_d of a near-cone is the number of these faces of dimension d. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.AlgebraicShifting.exists_complex_iff` | [Lean file](../../lib/TopComb/AlgebraicShifting/BjornerKalai.lean) | [Audit](../../lib/Audit/AlgebraicShifting.lean) |
| `TopComb.AlgebraicShifting.exists_apexNumbers` | [Lean file](../../lib/TopComb/AlgebraicShifting/BjornerKalai.lean) | [Audit](../../lib/Audit/AlgebraicShifting.lean) |
| `TopComb.AlgebraicShifting.nonempty_homotopyEquiv_sphereWedge_algebraicShift` | [Lean file](../../lib/TopComb/AlgebraicShifting/Betti.lean) | [Audit](../../lib/Audit/AlgebraicShifting.lean) |
| `TopComb.AlgebraicShifting.finrank_redHom_eq_ncard_apexFreeFacets` | [Lean file](../../lib/TopComb/AlgebraicShifting/Betti.lean) | [Audit](../../lib/Audit/AlgebraicShifting.lean) |
| `TopComb.AlgebraicShifting.isShifted_algebraicShift` | [Lean file](../../lib/TopComb/AlgebraicShifting/GenericShift.lean) | [Audit](../../lib/Audit/AlgebraicShifting.lean) |
| `TopComb.AlgebraicShifting.faceCount_algebraicShift` | [Lean file](../../lib/TopComb/AlgebraicShifting/GenericShift.lean) | [Audit](../../lib/Audit/AlgebraicShifting.lean) |
| `TopComb.AlgebraicShifting.finrank_redHom_algebraicShift` | [Lean file](../../lib/TopComb/AlgebraicShifting/Betti.lean) | [Audit](../../lib/Audit/AlgebraicShifting.lean) |
| `TopComb.AlgebraicShifting.IsNearCone.nonempty_homotopyEquiv_sphereWedge` | [Lean file](../../lib/TopComb/AlgebraicShifting/NearCone.lean) | [Audit](../../lib/Audit/AlgebraicShifting.lean) |
| `TopComb.AlgebraicShifting.IsNearCone.finrank_redHom` | [Lean file](../../lib/TopComb/AlgebraicShifting/NearCone.lean) | [Audit](../../lib/Audit/AlgebraicShifting.lean) |

## Differences from the paper

The index of χ is shifted by one: χ_d in Lean is χ_{d−1} in the paper.

The complex is assumed to be nonempty, as in the paper. The inequality for d = 0 is part of the Lean
condition and is automatic.

Part (c) of Theorem 1.1 is not a single statement in Lean. The implication (a) ⇒ (c) is the
combination of the statements on the shifted complex.


## Not formalized

- Theorem 1.2: for a given f-vector the largest Betti sequence, and for a given Betti sequence the
  smallest f-vector.
- Theorem 1.3: the Betti sequences of the complexes with at most n + 1 vertices are the f-vectors of
  the Sperner families of subsets of an n-element set.
- Theorem 1.4: the bounds for the Euler characteristic and for the sum of the Betti numbers of a
  complex with n + 1 vertices, with the cases of equality.
- Theorem 6.1: the corresponding characterization for cell complexes and for regular cell complexes.

## Sources consulted

- Acta Math. 161 (1988), 279–303 (full text; Theorems 1.1–1.4, 3.1, 4.3 and 6.1)
