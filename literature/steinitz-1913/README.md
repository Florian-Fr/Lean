# Bedingt konvergente Reihen und konvexe Systeme

Ernst Steinitz, *Bedingt konvergente Reihen und konvexe Systeme*, Journal für die reine und
angewandte Mathematik 143, 128–175 (1913).

Source: https://doi.org/10.1515/crll.1913.143.128 — https://doi.org/10.1515/crll.1913.143.128

Formalized in this collection; the authors of the paper were not involved.

For a sequence of vectors in a finite-dimensional space, the paper decides when some order of the
terms gives a convergent series and shows that the sums of all convergent rearrangements form an
affine subspace. A main tool is the lemma that vectors of bounded length with sum zero can be
ordered such that all partial sums stay bounded. The theorem on the set of sums announced in the
introduction, the theorem of § 13, Theorem A and Claim B of § 14, Theorems I, 1, 3, 4 and II of §
15, and the remark at the end of § 16.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Introduction and Satz A (§ 14), the set of sums is a linear manifold | `TopComb.exists_affineSubspace_rearrangement` | proved | For every sequence of vectors in a finite-dimensional real normed space the set of the sums of its convergent rearrangements is empty or an affine subspace. |
| Introduction and Satz A (§ 14), direction of the linear manifold | `TopComb.levy_steinitz` | proved | For a convergent series with sum S the set of sums is S + V, where V is the common kernel of the linear functionals with absolutely convergent series. The description of the paper by centers of symmetry is `TopComb.exists_affineSubspace_eq_rearrangementSums`. |
| Satz A (§ 14), existence of a convergent rearrangement | `TopComb.exists_perm_tendsto_iff_forall_dual` | proved-weaker | A convergent rearrangement exists if and only if one exists for the image under every linear functional. The criterion in the form of the paper is `TopComb.rearrangementSums_nonempty_iff`. |
| Behauptung B (§ 14) | `TopComb.exists_perm_tendsto_of_forall_not_summable` | proved-weaker | If the series converges and no nonzero functional gives an absolutely convergent series, every vector is the sum of a rearrangement. The statement of the paper is `TopComb.rearrangementSums_eq_univ`. |
| Satz I (§ 15) | `TopComb.exists_subset_norm_sum_sub_le` | proved-weaker | A combination of finitely many vectors of norm at most r with coefficients in [0, 1] differs from a sum over a subset by at most d·r in dimension d. The statement of the paper is `TopComb.exists_mem_finiteSubsums_norm_sub_le`. |
| Satz 1 (§ 15) | `TopComb.exists_few_fractional` | proved | A combination with coefficients in [0, 1] can be written with coefficients in [0, 1] of which at most d differ from 0 and 1. |
| Satz 4 (§ 15), Steinitz' lemma | `TopComb.exists_list_norm_sum_take_le` | proved | Finitely many vectors of norm at most r with sum zero can be ordered such that all partial sums have norm at most d·r. The constant of the paper is 2d. |
| Satz II (§ 15) | `TopComb.exists_list_norm_sum_take_le_add` | proved | Finitely many vectors of norm at most r can be ordered such that all partial sums have norm at most 2d·r plus the norm of the sum. With sum of norm at most q·r this is the bound (2n + q)·r of the paper. |
| Satz A (§ 14), complete | `TopComb.exists_affineSubspace_eq_rearrangementSums` | proved | Let the terms tend to zero and let the set Σ of the finite partial sums be bounded in a direction exactly if it is bounded in the opposite direction. The centers of symmetry of the closed convex hull of 2Σ form a nonempty affine subspace, its dimension is the class of Σ (the dimension of the space minus that of the span of the functionals that are bounded above on Σ), and it is the set of the sums of the convergent rearrangements. |
| Satz A (§ 14), criterion | `TopComb.rearrangementSums_nonempty_iff` | proved | A convergent rearrangement exists if and only if the terms tend to zero and Σ is bounded in a direction exactly if it is bounded in the opposite direction. |
| Satz A (§ 14), centers of symmetry | `TopComb.rearrangementSums_eq_symmetryCenters` | proved | If a convergent rearrangement exists, the set of sums is the set of the centers of symmetry of the closed convex hull of 2Σ. |
| Satz A (§ 14), centers of the hull of Σ | `TopComb.isSymmetryCenter_iff_two_smul_mem_rearrangementSums` | proved | The centers of symmetry of the closed convex hull of Σ itself are the halves of the sums of the convergent rearrangements. |
| Behauptung B (§ 14) | `TopComb.rearrangementSums_eq_univ` | proved | If the terms tend to zero and no nonzero functional is bounded above on Σ, every vector is the sum of a rearrangement. |
| Theorem of § 13, convergence of all rearrangements | `TopComb.forall_perm_exists_tendsto_iff_isBounded` | proved | All rearrangements converge if and only if Σ is bounded. |
| Theorem of § 13, the sum as a center of symmetry | `TopComb.exists_unique_symmetryCenter_of_isBounded` | proved | If Σ is bounded, all rearrangements have the same sum, and it is the only center of symmetry of the closed convex hull of 2Σ. |
| § 13, real series | `TopComb.tendsto_sSup_add_sInf_of_isBounded` | proved | If Σ is bounded, the sum of a real series is the supremum plus the infimum of Σ, in every order. |
| Satz 3 (§ 15) | `TopComb.mem_convexHull_finiteSubsums_iff` | proved | The points of the convex hull of the finite partial sums of a finite or infinite family are the combinations of finitely many of its members with coefficients in [0, 1]. |
| Satz I (§ 15) | `TopComb.exists_mem_finiteSubsums_norm_sub_le` | proved | Let the members of a finite or infinite family have norm at most m in dimension n. Every point of the convex hull of the finite partial sums has distance at most n·m from one of these sums. |
| Remark on Satz I (§ 15), Euclidean norm | `TopComb.exists_mem_finiteSubsums_norm_sub_le_sqrt` | proved | For the Euclidean norm the distance is at most ½√n·m. |
| Remark on Satz I (§ 15), orthonormal vectors | `TopComb.sqrt_div_two_le_norm_sub_of_orthonormal` | proved | For the sums of the vectors of an orthonormal basis one point of the convex hull has distance at least ½√n from every sum, so the constant is the best one. |
| End of § 16 | `TopComb.exists_rearrangementSums_eq_affineSubspace` | proved | Every nonempty affine subspace of a finite-dimensional real normed space is the set of the sums of the convergent rearrangements of some sequence. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_affineSubspace_rearrangement` | [Lean file](../../lib/TopComb/Convex/LevySteinitz.lean) | [Audit](../../lib/Audit/SteinitzTheorems.lean) |
| `TopComb.levy_steinitz` | [Lean file](../../lib/TopComb/Convex/LevySteinitz.lean) | [Audit](../../lib/Audit/SteinitzTheorems.lean) |
| `TopComb.exists_perm_tendsto_iff_forall_dual` | [Lean file](../../lib/TopComb/Convex/LevySteinitz.lean) | [Audit](../../lib/Audit/SteinitzTheorems.lean) |
| `TopComb.exists_perm_tendsto_of_forall_not_summable` | [Lean file](../../lib/TopComb/Convex/LevySteinitz.lean) | [Audit](../../lib/Audit/SteinitzTheorems.lean) |
| `TopComb.exists_subset_norm_sum_sub_le` | [Lean file](../../lib/TopComb/Convex/SteinitzConfinement.lean) | [Audit](../../lib/Audit/SteinitzTheorems.lean) |
| `TopComb.exists_few_fractional` | [Lean file](../../lib/TopComb/Convex/SteinitzConfinement.lean) | [Audit](../../lib/Audit/SteinitzTheorems.lean) |
| `TopComb.exists_list_norm_sum_take_le` | [Lean file](../../lib/TopComb/Convex/SteinitzConfinement.lean) | [Audit](../../lib/Audit/SteinitzTheorems.lean) |
| `TopComb.exists_list_norm_sum_take_le_add` | [Lean file](../../lib/TopComb/Convex/SteinitzConfinement.lean) | [Audit](../../lib/Audit/SteinitzTheorems.lean) |
| `TopComb.exists_affineSubspace_eq_rearrangementSums` | [Lean file](../../lib/TopComb/Convex/RearrangementCenters.lean) | [Audit](../../lib/Audit/SteinitzRearrangements.lean) |
| `TopComb.rearrangementSums_nonempty_iff` | [Lean file](../../lib/TopComb/Convex/RearrangementCenters.lean) | [Audit](../../lib/Audit/SteinitzRearrangements.lean) |
| `TopComb.rearrangementSums_eq_symmetryCenters` | [Lean file](../../lib/TopComb/Convex/RearrangementCenters.lean) | [Audit](../../lib/Audit/SteinitzRearrangements.lean) |
| `TopComb.isSymmetryCenter_iff_two_smul_mem_rearrangementSums` | [Lean file](../../lib/TopComb/Convex/RearrangementCenters.lean) | [Audit](../../lib/Audit/SteinitzRearrangements.lean) |
| `TopComb.rearrangementSums_eq_univ` | [Lean file](../../lib/TopComb/Convex/RearrangementCenters.lean) | [Audit](../../lib/Audit/SteinitzRearrangements.lean) |
| `TopComb.forall_perm_exists_tendsto_iff_isBounded` | [Lean file](../../lib/TopComb/Convex/RearrangementCenters.lean) | [Audit](../../lib/Audit/SteinitzRearrangements.lean) |
| `TopComb.exists_unique_symmetryCenter_of_isBounded` | [Lean file](../../lib/TopComb/Convex/RearrangementCenters.lean) | [Audit](../../lib/Audit/SteinitzRearrangements.lean) |
| `TopComb.tendsto_sSup_add_sInf_of_isBounded` | [Lean file](../../lib/TopComb/Convex/RearrangementCenters.lean) | [Audit](../../lib/Audit/SteinitzRearrangements.lean) |
| `TopComb.mem_convexHull_finiteSubsums_iff` | [Lean file](../../lib/TopComb/Convex/SubsetSumsHull.lean) | [Audit](../../lib/Audit/SteinitzRearrangements.lean) |
| `TopComb.exists_mem_finiteSubsums_norm_sub_le` | [Lean file](../../lib/TopComb/Convex/SubsetSumsHull.lean) | [Audit](../../lib/Audit/SteinitzRearrangements.lean) |
| `TopComb.exists_mem_finiteSubsums_norm_sub_le_sqrt` | [Lean file](../../lib/TopComb/Convex/SubsetSumsHull.lean) | [Audit](../../lib/Audit/SteinitzRearrangements.lean) |
| `TopComb.sqrt_div_two_le_norm_sub_of_orthonormal` | [Lean file](../../lib/TopComb/Convex/SubsetSumsHull.lean) | [Audit](../../lib/Audit/SteinitzRearrangements.lean) |
| `TopComb.exists_rearrangementSums_eq_affineSubspace` | [Lean file](../../lib/TopComb/Convex/RearrangementCenters.lean) | [Audit](../../lib/Audit/SteinitzRearrangements.lean) |

## Differences from the paper

The paper works with the Euclidean norm on n-dimensional space; Lean allows every norm on a
finite-dimensional real vector space, except in the remark with the constant ½√n·m.

Directions of the paper, given by vectors and inner products, are linear functionals in Lean.

The paper speaks of countable systems and all their orders, Lean of a sequence and the permutations
of the natural numbers.

The constant d in place of 2d in Satz 4 is that of V. S. Grinberg and S. V. Sevastyanov, whose
argument the Lean proof follows.

The theorem of Carathéodory for convex hulls (§ 10, Satz 4) is `convexHull_eq_union` in Mathlib.

The paper is the first part of a treatise that continues in volumes 144 and 146 of the journal. The
theorem on interior points of convex hulls (at most 2d points suffice), formalized in
lib/TopComb/Convex/SteinitzInterior.lean, is not in this part.


## Not formalized

- Theorem 2 of § 15, an auxiliary statement on the elimination of vectors in a combination with sum
  zero.
- The foundations in Sections I–III (linear manifolds, limits, convex sets) are not listed; they are
  standard facts of Mathlib.

## Sources consulted

- J. Reine Angew. Math. 143 (1913), 128–175 (the printed paper, Sections I–IV, §§ 1–16; read in
  full)
