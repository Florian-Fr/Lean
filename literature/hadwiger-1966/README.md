# Simultane Vierteilung zweier Körper

Hugo Hadwiger, *Simultane Vierteilung zweier Körper*, Archiv der Mathematik 17(3), 274–278 (1966).

Source: doi:10.1007/BF01899586 — https://doi.org/10.1007/BF01899586

Formalized in this collection; the authors of the paper were not involved.

Two bodies in three-dimensional space can be divided into quarters of equal volume by the same two
planes. Two consequences: one body can be quartered by two orthogonal planes through a given point,
and one body can be divided into eight parts of equal volume by three planes. The theorem on the
common quartering of two compact sets and both corollaries, with the prescribed direction in the
second one.

Formalization: papers/1502.02975; TopComb.MassPartition.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Main theorem, closed wedges | `TopComb.MassPartition.exists_common_quartering` | proved | For compact sets A and B in ℝ³ there are two planes such that each of the four closed wedges contains a quarter of the volume of A and a quarter of the volume of B. The volumes may be zero. |
| First corollary | `TopComb.MassPartition.exists_orthogonal_quartering` | proved | For a compact set A in ℝ³ and a point p there are two orthogonal planes through p such that each of the four closed parts contains a quarter of the volume of A. |
| Second corollary | `TopComb.MassPartition.exists_division_into_eight` | proved | For a compact set A in ℝ³ and a direction w ≠ 0 there are a plane with normal w and two further planes such that each of the eight closed parts contains an eighth of the volume of A. |
| First corollary, for masses | `TopComb.MassPartition.exists_orthogonal_equipartition` | proved | If any j + 1 masses on ℝᵈ have a common equipartition by two hyperplanes, then any j masses have one by two orthogonal hyperplanes through a given point (open parts). |
| Second corollary, for masses | `TopComb.MassPartition.exists_equipartition_prescribed_normal` | proved | If any two masses on ℝᵈ have a common equipartition by k hyperplanes, then every mass can be divided into 2ᵏ⁺¹ equal parts by a hyperplane with given normal and k further hyperplanes. |
| Main theorem, open wedges | `GHRTopology.theorem_4_1` | proved | For two compact sets of positive volume in R³ there are two planes such that each of the four open wedges contains a quarter of each set. Planes have measure zero, so the same holds for the closed wedges of the paper. |
| Main theorem, for masses | `GHRTopology.theorem_4_4` | proved | Δ(2,2) = 3: any two finite measures on R³ for which planes have measure zero can be quartered by two planes, and dimension 3 is the least one with this property. The paper has compact sets and does not discuss the lower bound. |
| Second corollary, division into eight parts | `GHRTopology.corollary_4_5` | proved | Δ(1,3) = 3: every such measure on R³ can be divided into eight equal parts by three planes. The paper has a body and does not discuss the lower bound. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.MassPartition.exists_common_quartering` | [Lean file](../../lib/TopComb/MassPartition/Quartering.lean) | [Audit](../../lib/Audit/Quartering.lean) |
| `TopComb.MassPartition.exists_orthogonal_quartering` | [Lean file](../../lib/TopComb/MassPartition/Quartering.lean) | [Audit](../../lib/Audit/Quartering.lean) |
| `TopComb.MassPartition.exists_division_into_eight` | [Lean file](../../lib/TopComb/MassPartition/Quartering.lean) | [Audit](../../lib/Audit/Quartering.lean) |
| `TopComb.MassPartition.exists_orthogonal_equipartition` | [Lean file](../../lib/TopComb/MassPartition/Quartering.lean) | [Audit](../../lib/Audit/Quartering.lean) |
| `TopComb.MassPartition.exists_equipartition_prescribed_normal` | [Lean file](../../lib/TopComb/MassPartition/Quartering.lean) | [Audit](../../lib/Audit/Quartering.lean) |
| `GHRTopology.theorem_4_1` | [Lean file](../../papers/1502.02975/GHRTopology/TwoTwo.lean) | [Audit](../../papers/1502.02975/Audit.lean) |
| `GHRTopology.theorem_4_4` | [Lean file](../../papers/1502.02975/GHRTopology/TwoTwo.lean) | [Audit](../../papers/1502.02975/Audit.lean) |
| `GHRTopology.corollary_4_5` | [Lean file](../../papers/1502.02975/GHRTopology/TwoTwo.lean) | [Audit](../../papers/1502.02975/Audit.lean) |

## Differences from the paper

The theorem and the corollaries for bodies are formalized for the closed parts, as in the paper; the
results for masses in the paper package 1502.02975 and the first corollary for masses are about the
open parts. The boundary planes have measure zero.

The proof in Lean uses an equivariant theorem for the dihedral group of order 8. The paper
approximates the sets by polyhedra and uses a combinatorial argument for antipodal triangulations of
the sphere.

The first corollary is derived from the theorem for the body and a ball with center at the given
point, the second one from the theorem for the two halves of the body.


## Not formalized

No omissions identified among the main results compared.

## Sources consulted

- Arch. Math. (Basel) 17 (1966), 274–278 (the printed paper, received October 6, 1964; read in full)
