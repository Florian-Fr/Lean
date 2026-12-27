# Envy-free division using mapping degree

Sergey Avvakumov, Roman Karasev, *Envy-free division using mapping degree*, Mathematika 67 (2020),
no. 1, 36–53.

Source: arXiv:1907.11183 — https://arxiv.org/abs/1907.11183

Formalized in this collection; the authors of the paper were not involved.

A segment is divided into n parts for n persons, who may prefer an empty part to a nonempty one. An
envy-free division exists for all closed preferences if and only if n is a prime power. Corollary
3.1, Theorems 3.3, 4.1, 4.2, 4.3 and 5.1, Lemma 5.2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Corollary 3.1 | `TopComb.SegmentDivision.exists_perm_forall_mem_or_exists_eq_zero` | proved | A division in which every person prefers a nonempty part that is assigned to this person, or prefers an empty part. |
| Theorem 3.3 | `TopComb.SegmentDivision.exists_forall_mem_of_isBoundaryEquivariantPreference` | proved | The theorem of Knaster, Kuratowski and Mazurkiewicz for coverings that are equivariant on the boundary, n a prime power. |
| Theorem 3.3, several coverings | `TopComb.SegmentDivision.hasEnvyFreeDivision_of_isBoundaryEquivariantPreference` | proved | The form of Gale for n coverings. |
| Theorem 4.1 | `TopComb.SegmentDivision.exists_apply_eq_barycenter_of_isPseudoEquivariantOn` | proved | For a prime power n every continuous pseudo-equivariant self-map of the simplex takes the barycenter as a value. |
| Section 4, prime powers | `TopComb.SegmentDivision.hasEnvyFreeDivision_of_isPrimePow` | proved | An envy-free division exists for all closed preferences if n is a prime power. |
| Theorem 4.2 | `TopComb.SegmentDivision.exists_nullhomotopic_equivariant_simplexBoundary_map` | proved | For odd n that is not a prime power there is a null-homotopic equivariant self-map of the boundary of the simplex. |
| Theorem 4.3 | `TopComb.SegmentDivision.exists_nullhomotopic_pseudoEquivariant_simplexBoundary_map` | proved | The same with pseudo-equivariant maps for all n ≥ 2 that are not prime powers. |
| Section 4, other numbers | `TopComb.SegmentDivision.exists_isSegmentPreference_not_hasEnvyFreeDivision` | proved | Preferences without an envy-free division for n ≥ 2 that is not a prime power. |
| Section 4, characterization | `TopComb.SegmentDivision.forall_hasEnvyFreeDivision_iff_isPrimePow` | proved | For n ≥ 2 an envy-free division exists for all closed preferences if and only if n is a prime power. |
| Theorem 5.1 | `TopComb.SegmentDivision.exists_equivariant_map_forall_not_diagonal_of_odd` | proved | For odd n that is not a prime power every compact Hausdorff space with a free action of the symmetric group has an equivariant map to ℝⁿ that avoids the diagonal. |
| Lemma 5.2 | `TopComb.exists_equivariant_map_sphere_of_sphereDegree_eq_zero` | proved | An equivariant self-map of degree zero of a sphere gives equivariant maps from all compact Hausdorff spaces with a free action. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.SegmentDivision.exists_perm_forall_mem_or_exists_eq_zero` | [Lean file](../../lib/TopComb/SegmentDivision/DroppedParts.lean) | [Audit](../../lib/Audit/SegmentDivision.lean) |
| `TopComb.SegmentDivision.exists_forall_mem_of_isBoundaryEquivariantPreference` | [Lean file](../../lib/TopComb/SegmentDivision/EnvyFree.lean) | [Audit](../../lib/Audit/SegmentDivision.lean) |
| `TopComb.SegmentDivision.hasEnvyFreeDivision_of_isBoundaryEquivariantPreference` | [Lean file](../../lib/TopComb/SegmentDivision/EnvyFree.lean) | [Audit](../../lib/Audit/SegmentDivision.lean) |
| `TopComb.SegmentDivision.exists_apply_eq_barycenter_of_isPseudoEquivariantOn` | [Lean file](../../lib/TopComb/SegmentDivision/PrimePower.lean) | [Audit](../../lib/Audit/SegmentDivision.lean) |
| `TopComb.SegmentDivision.hasEnvyFreeDivision_of_isPrimePow` | [Lean file](../../lib/TopComb/SegmentDivision/EnvyFree.lean) | [Audit](../../lib/Audit/SegmentDivision.lean) |
| `TopComb.SegmentDivision.exists_nullhomotopic_equivariant_simplexBoundary_map` | [Lean file](../../lib/TopComb/SegmentDivision/EquivariantDegreeZero.lean) | [Audit](../../lib/Audit/SegmentDivision.lean) |
| `TopComb.SegmentDivision.exists_nullhomotopic_pseudoEquivariant_simplexBoundary_map` | [Lean file](../../lib/TopComb/SegmentDivision/PseudoDegreeZero.lean) | [Audit](../../lib/Audit/SegmentDivision.lean) |
| `TopComb.SegmentDivision.exists_isSegmentPreference_not_hasEnvyFreeDivision` | [Lean file](../../lib/TopComb/SegmentDivision/NoDivision.lean) | [Audit](../../lib/Audit/SegmentDivision.lean) |
| `TopComb.SegmentDivision.forall_hasEnvyFreeDivision_iff_isPrimePow` | [Lean file](../../lib/TopComb/SegmentDivision/Characterization.lean) | [Audit](../../lib/Audit/SegmentDivision.lean) |
| `TopComb.SegmentDivision.exists_equivariant_map_forall_not_diagonal_of_odd` | [Lean file](../../lib/TopComb/SegmentDivision/FreeActionOdd.lean) | [Audit](../../lib/Audit/SegmentDivision.lean) |
| `TopComb.exists_equivariant_map_sphere_of_sphereDegree_eq_zero` | [Lean file](../../lib/TopComb/SegmentDivision/FreeActionMaps.lean) | [Audit](../../lib/Audit/SegmentDivision.lean) |

## Differences from the paper

Theorem 4.1 is proved with chessboard complexes and a theorem of Volovikov, in place of mapping
degrees.

In Theorems 4.2 and 4.3 one explicit map of the sphere replaces a sequence of modifications.

Zero linking number with the center is stated as: null-homotopic as a self-map of the boundary.


## Not formalized

- Lemma 3.4, which serves the count of degrees in the paper.
- Example 3.2 and the remark on divisions parametrized by a free polyhedron after Theorem 5.1.

## Sources consulted

- arXiv:1907.11183v8 (full text)
