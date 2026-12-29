# Non-representability of finite projective planes by convex sets

Martin Tancer, *Non-representability of finite projective planes by convex sets*, Proc. Amer. Math.
Soc. 138 (2010), 3285–3291.

Source: arXiv:0908.4038 — https://arxiv.org/abs/0908.4038

Formalized in this collection; the authors of the paper were not involved.

For every d the lines of a finite projective plane of large order are not representable by convex
sets in ℝ^d. So there are 2-collapsible complexes that are not d-representable, for every d. Theorem
1.1, Corollary 1.2 and Theorem 2.2.

Formalization: TopComb library.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 1.1 | `TopComb.exists_forall_not_isRepresentableByConvexSets` | proved | For every d there is a number q₀ such that no finite projective plane of order at least q₀ is representable by convex sets in ℝ^d. |
| Corollary 1.2, first part | `TopComb.isCollapsible_two_collinearComplex` | proved | The complex of the collinear sets of points of a finite projective plane is 2-collapsible. |
| Corollary 1.2, second part | `TopComb.exists_forall_not_isRepresentable_collinearComplex` | proved | For every d this complex is not d-representable if the order of the plane is large. |
| Introduction, existence | `TopComb.exists_isCollapsible_two_not_isRepresentable` | proved | For every d there is a finite 2-collapsible complex that is not d-representable. |
| Introduction, question of Alon et al. | `TopComb.not_exists_forall_isCollapsible_isRepresentable` | proved | For d ≥ 2 there is no number m such that all finite d-collapsible complexes are m-representable. |
| Theorem 2.2 | `TopComb.card_filter_forall_notMem_le_div` | proved | At most n^(3/2) / \|A\| lines of a projective plane with n points are disjoint from the nonempty set A of points. |
| Theorem 2.2, bound of the proof | `TopComb.card_filter_forall_notMem_mul_le` | proved | At most q (n - \|A\|) / (\|A\| + q) lines are disjoint from A. |
| Introduction, remark | `TopComb.isRepresentableByConvexSets_card` | proved | Every family of subsets of a set with n elements is representable by convex sets in ℝ^n. |
| Section 3, collapses | `TopComb.Leray.isCollapsible_of_union_mem` | proved | If the union of any two faces with at least k common vertices is a face, then a finite complex is k-collapsible. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `TopComb.exists_forall_not_isRepresentableByConvexSets` | [Lean file](../../lib/TopComb/Convex/ProjectivePlaneRepresentations.lean) | [Audit](../../lib/Audit/ProjectivePlaneRepresentations.lean) |
| `TopComb.isCollapsible_two_collinearComplex` | [Lean file](../../lib/TopComb/Convex/ProjectivePlaneRepresentations.lean) | [Audit](../../lib/Audit/ProjectivePlaneRepresentations.lean) |
| `TopComb.exists_forall_not_isRepresentable_collinearComplex` | [Lean file](../../lib/TopComb/Convex/ProjectivePlaneRepresentations.lean) | [Audit](../../lib/Audit/ProjectivePlaneRepresentations.lean) |
| `TopComb.exists_isCollapsible_two_not_isRepresentable` | [Lean file](../../lib/TopComb/Convex/ProjectivePlaneRepresentations.lean) | [Audit](../../lib/Audit/ProjectivePlaneRepresentations.lean) |
| `TopComb.not_exists_forall_isCollapsible_isRepresentable` | [Lean file](../../lib/TopComb/Convex/ProjectivePlaneRepresentations.lean) | [Audit](../../lib/Audit/ProjectivePlaneRepresentations.lean) |
| `TopComb.card_filter_forall_notMem_le_div` | [Lean file](../../lib/TopComb/Combinatorics/ProjectivePlaneExpansion.lean) | [Audit](../../lib/Audit/ProjectivePlaneRepresentations.lean) |
| `TopComb.card_filter_forall_notMem_mul_le` | [Lean file](../../lib/TopComb/Combinatorics/ProjectivePlaneExpansion.lean) | [Audit](../../lib/Audit/ProjectivePlaneRepresentations.lean) |
| `TopComb.isRepresentableByConvexSets_card` | [Lean file](../../lib/TopComb/Convex/ProjectivePlaneRepresentations.lean) | [Audit](../../lib/Audit/ProjectivePlaneRepresentations.lean) |
| `TopComb.Leray.isCollapsible_of_union_mem` | [Lean file](../../lib/TopComb/Leray/UnionClosedFaces.lean) | [Audit](../../lib/Audit/ProjectivePlaneRepresentations.lean) |

## Differences from the paper

Theorem 2.2 is proved by counting pairs of points of A on the lines and the inequality of Cauchy and
Schwarz, without the theorem of Tanner on eigenvalues.

The selection lemma of the library holds for points in arbitrary position, so the convex sets are
not replaced by open sets.

The complex is 2-collapsible by an induction with the deletion and the link of a vertex, in place of
the explicit collapses of Lemma 3.1.

The remark on representations is proved in dimension n = q² + q + 1, one more than in the paper.


## Not formalized

- Lemma 3.1 in its explicit form is not stated.

## Sources consulted

- arXiv:0908.4038v1 (full text)
