# A generalization of Carathéodory's theorem

I. Bárány, *A generalization of Carathéodory's theorem*, Discrete Mathematics 40(2–3), 141–152
(1982).

Source: doi:10.1016/0012-365X(82)90115-7 — https://doi.org/10.1016/0012-365X(82)90115-7

Formalized in this collection; the authors of the paper were not involved.

Colorful Carathéodory theorem, with additional consequences in convex geometry. Theorem 2.1, its
versions with a prescribed point and for convex cones, and a point in many simplices.

Formalization: papers/1710.07722 and lib/TopComb/Convex.

**Review status:** Statement-level comparison; the differences listed here are the formalizers'
reading and have not yet been confirmed by the maintainer.

Each listed declaration is proved without `sorry`; its audit file checks that it depends only on the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Results

| Paper | Lean | Status | Note |
| --- | --- | --- | --- |
| Theorem 2.1 | `ColorfulKomiya.theorem_3_1` | proved | For k+1 finite sets X_i in ℝᵏ with 0 in every convex hull, selects one x_i from each with 0 in the hull of the selections. The printed sets can be arbitrary and the point a arbitrary; ordinary Carathéodory reduces each set to finite and translation sends a to 0. |
| Version with a prescribed point | `TopComb.exists_mem_convexHull_insert_range` | proved | For at least d sets with x in every convex hull and any point v, points z_i of the sets with x in the convex hull of v and the z_i. |
| Version for convex cones | `TopComb.exists_mem_span_nnreal_range` | proved | For at least d nonempty sets in dimension d whose convex cones contain x, points z_i of the sets whose convex cone contains x. |
| Number of rainbow simplices | `TopComb.card_le_card_filter_mem_convexHull_range` | proved | If x lies in the convex hulls of all sets but A_i, at least \|A_i\| choices of one point from each set have x in their convex hull. |
| A point in many simplices | `TopComb.exists_choose_sub_le_card_filter_mem_convexHull` | proved | For n points in dimension d, some point lies in at least (d+1)^(-d) (C(n,d+1) - (d^2/d!) n^d) simplices; the error term is explicit. |

## Proof locations and audits

| Lean | Source | Audit |
| --- | --- | --- |
| `ColorfulKomiya.theorem_3_1` | [Lean file](../../papers/1710.07722/ColorfulKomiya/ColorfulCaratheodory.lean) | [Audit](../../papers/1710.07722/Audit.lean) |
| `TopComb.exists_mem_convexHull_insert_range` | [Lean file](../../lib/TopComb/Convex/VeryColorfulCaratheodory.lean) | [Audit](../../lib/Audit/VeryColorfulCaratheodory.lean) |
| `TopComb.exists_mem_span_nnreal_range` | [Lean file](../../lib/TopComb/Convex/VeryColorfulCaratheodory.lean) | [Audit](../../lib/Audit/VeryColorfulCaratheodory.lean) |
| `TopComb.card_le_card_filter_mem_convexHull_range` | [Lean file](../../lib/TopComb/Convex/VeryColorfulCaratheodory.lean) | [Audit](../../lib/Audit/VeryColorfulCaratheodory.lean) |
| `TopComb.exists_choose_sub_le_card_filter_mem_convexHull` | [Lean file](../../lib/TopComb/Convex/FirstSelection.lean) | [Audit](../../lib/Audit/VeryColorfulCaratheodory.lean) |

## Differences from the paper

The Lean statement has finite input sets and normalizes a=0. Generality in the paper is recovered by
translation and ordinary Carathéodory; no separate wrapper was located.

The finite-set form is the one stated in Theorem 3.1 of arXiv:1710.07722, where it is derived from
the colorful polytopal KKMS theorem of that paper; the introduction there states the theorem for
arbitrary subsets.

The results other than Theorem 2.1 are compared with their restatements in arXiv:2108.08804,
arXiv:math/0506003 and arXiv:1107.3380; their numbers in the paper are not confirmed.


## Not formalized

- The upper bound for the number of simplices containing a point, the sharpness example, and the
  bounds for Tverberg type problems.

## Sources consulted

- https://www.sciencedirect.com/science/article/pii/0012365X82901157/pdf#page=1 (Theorem 2.1, p.
  141)
- https://www.sciencedirect.com/science/article/pii/0012365X82901157
- https://arxiv.org/abs/1710.07722 (Theorem 3.1 and introduction, restatement attributed to the
  paper)
- https://arxiv.org/abs/2108.08804
- https://arxiv.org/abs/math/0506003
